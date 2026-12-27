import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2398499 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 778319) (lf 13651140118577370775602) (lf 9518817198302440767492)) (node (lf 117110136283269) (lf 14564384921) (lf 70927023841393) (lf 117110136283269)) (node (lf 6715398561535624495238) (lf 106390194929471083827036192) (lf 3162443) (lf 6715398561535624495238)) (node (lf 1417373) (lf 15906726115) (lf 3539325) (lf 1417373))) (node (node (lf 188423) (lf 15101206673) (lf 7986667575) (lf 188423)) (node (lf 32437673631771) (lf 53332555817045) (lf 3227913) (lf 32437673631771)) (node (lf 1417261) (lf 15369789603) (lf 3473751) (lf 1417261)) (node (lf 1728707) (lf 132507057873125) (lf 12080873500) (lf 1728707))) (node (node (lf 24740957921293) (lf 12544200349672429731908) (lf 8389615707) (lf 24740957921293)) (node (lf 53328528777241) (lf 123709890928845) (lf 3195163) (lf 53328528777241)) (node (lf 3959840803) (lf 1062977070777794724) (lf 3424613) (lf 3959840803)) (node (lf 12027736546106338197510) (lf 69826572574767) (lf 15436513382) (lf 12027736546106338197510))) (node (node (lf 82814444134824463330082835) (lf 103367511432038939215052822) (lf 1711438235534573660) (lf 82814444134824463330082835)) (node (lf 125905692565667) (lf 140202833862875) (lf 3359031) (lf 125905692565667)) (node (lf 1482921) (lf 62129454227497) (lf 3375473) (lf 1482921)) (node (lf 1925339) (lf 111225898279995991998988336) (lf 16644882534) (lf 1925339)))) (node (node (node (lf 1597587) (lf 1827023) (lf 2023603) (lf 1597587)) (node (lf 47832447000599) (lf 16711950553) (lf 1729453183866896480) (lf 47832447000599)) (node (lf 57727112241189) (lf 123709958095064) (lf 3342667) (lf 57727112241189)) (node (lf 34638576148527) (lf 1941613) (lf 3441023) (lf 34638576148527))) (node (node (lf 1237127) (lf 6107603027) (lf 16712130743) (lf 1237127)) (node (lf 10404368998033204142098) (lf 53332555767885) (lf 3244303) (lf 10404368998033204142098)) (node (lf 7449600047) (lf 57731139264581) (lf 3211615) (lf 7449600047)) (node (lf 55531042021381) (lf 139104396091621) (lf 12081004588) (lf 55531042021381))) (node (node (lf 112711552966797) (lf 119311307530437) (lf 8523833403) (lf 112711552966797)) (node (lf 6644097059) (lf 9298167940976811278492) (lf 3178785) (lf 6644097059)) (node (lf 12148170899) (lf 108203214782563297027211302) (lf 3359079) (lf 12148170899)) (node (lf 14564253893) (lf 110621361574202983892762670) (lf 17047126142) (lf 14564253893))) (node (node (lf 15944596496403) (lf 9076798002144061571222) (lf 2089087) (lf 15944596496403)) (node (lf 125906229436549) (lf 140202833862815) (lf 3506487) (lf 125906229436549)) (node (lf 2039961) (lf 15638257893) (lf 3391859) (lf 2039961)) (node (lf 6241787981) (lf 132507124990184) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 4630683653) (lf 53331750395921) (lf 1859763) (lf 4630683653)) (node (lf 118209782145171) (lf 104576584825608357357961242) (lf 3252619) (lf 118209782145171)) (node (lf 10920940888539839889416) (lf 1859683) (lf 3375445) (lf 10920940888539839889416)) (node (lf 69823216705567) (lf 68727060930661) (lf 1597575) (lf 69823216705567))) (node (node (lf 22541666164741) (lf 14430150867) (lf 16577781975) (lf 22541666164741)) (node (lf 10478164982626875768844) (lf 68725987057693) (lf 3358995) (lf 10478164982626875768844)) (node (lf 62125695688745) (lf 13134550210374361710628) (lf 3375457) (lf 62125695688745)) (node (lf 15369674949) (lf 139104127590605) (lf 1474627) (lf 15369674949))) (node (node (lf 1433745) (lf 972894631594852500) (lf 17114816747) (lf 1433745)) (node (lf 12013854883) (lf 69825498701915) (lf 3457321) (lf 12013854883)) (node (lf 34638307581975) (lf 8781695141208057757862) (lf 3178857) (lf 34638307581975)) (node (lf 1044949476048404616) (lf 140203907735727) (lf 2031683) (lf 1044949476048404616))) (node (node (lf 46730922074117) (lf 53332287348821) (lf 115457138711704186634747966) (lf 46730922074117)) (node (lf 56627600613411) (lf 140202699579551) (lf 3350935) (lf 56627600613411)) (node (lf 1532085) (lf 16175145189) (lf 3187075) (lf 1532085)) (node (lf 14832771277) (lf 974947) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 11074183301) (lf 15101206733) (lf 8523800663) (lf 11074183301)) (node (lf 10330573015638421454868) (lf 14832853147) (lf 3449251) (lf 10330573015638421454868)) (node (lf 32438613270563) (lf 7181492323) (lf 3539285) (lf 32438613270563)) (node (lf 581699) (lf 68726792429645) (lf 12080840728) (lf 581699))) (node (node (lf 11342520453) (lf 14430134419) (lf 136905708339416) (lf 11342520453)) (node (lf 6375596055) (lf 139103322218715) (lf 3424537) (lf 6375596055)) (node (lf 1466419) (lf 1062977070778040516) (lf 3514795) (lf 1466419)) (node (lf 125908377182341) (lf 1957999) (lf 14228553812) (lf 125908377182341))) (node (node (lf 5435957257) (lf 52232775721031) (lf 16846119099) (lf 5435957257)) (node (lf 55528088969251) (lf 69825364451415) (lf 3326251) (lf 55528088969251)) (node (lf 11437512780695877238806) (lf 1908841) (lf 3211631) (lf 11437512780695877238806)) (node (lf 12175328519692063703106) (lf 9372022478413690945710) (lf 16644735060) (lf 12175328519692063703106))) (node (node (lf 117108257235077) (lf 123709622509781) (lf 140204511772910) (lf 117108257235077)) (node (lf 56628540203047) (lf 53332555735073) (lf 3162439) (lf 56628540203047)) (node (lf 12550840493) (lf 16175145129) (lf 3416479) (lf 12550840493)) (node (lf 15906611405) (lf 1007667) (lf 15906611405) (lf 15906611405))))) (node (node (node (node (lf 1335429) (lf 909391) (lf 2056439) (lf 1335429)) (node (lf 1237015) (lf 15101272277) (lf 70927023841377) (lf 1237015)) (node (lf 8486322024707362447494) (lf 106390194929469984315408416) (lf 3195211) (lf 8486322024707362447494)) (node (lf 2072749) (lf 16846266603) (lf 3359103) (lf 2072749))) (node (node (lf 319495) (lf 16174948497) (lf 17114800375) (lf 319495)) (node (lf 32437539397651) (lf 68725987057755) (lf 3178765) (lf 32437539397651)) (node (lf 11068532859376786292772) (lf 15772475619) (lf 3490135) (lf 11068532859376786292772)) (node (lf 1859779) (lf 132507057873069) (lf 16644276252) (lf 1859779))) (node (node (lf 24740957888517) (lf 12544200349672429731860) (lf 8389615675) (lf 24740957888517)) (node (lf 53328528744465) (lf 139103322218701) (lf 3277083) (lf 53328528744465)) (node (lf 12282405043) (lf 1892455) (lf 3457381) (lf 12282405043)) (node (lf 15503909063) (lf 69826438324327) (lf 16107602032) (lf 15503909063))) (node (node (lf 10134659219) (lf 103367511432038389123694614) (lf 1711436586065690716) (lf 10134659219)) (node (lf 125906229436579) (lf 123710025195679) (lf 3408183) (lf 125906229436579)) (node (lf 1482905) (lf 1621357445551800420) (lf 3408241) (lf 1482905)) (node (lf 1053962173398220994) (lf 111225898279994892218925104) (lf 16644964464) (lf 1053962173398220994)))) (node (node (node (lf 1597603) (lf 1958095) (lf 2056419) (lf 1597603)) (node (lf 47832446984211) (lf 15101272217) (lf 3187075) (lf 47832446984211)) (node (lf 57727649128487) (lf 123709958095056) (lf 3178833) (lf 57727649128487)) (node (lf 34638576148511) (lf 62129722712165) (lf 3211649) (lf 34638576148511))) (node (node (lf 1368199) (lf 5704933395) (lf 17114783975) (lf 1368199)) (node (lf 10404369013426501148690) (lf 68725987057749) (lf 3260687) (lf 10404369013426501148690)) (node (lf 11745452199) (lf 59930430971973) (lf 3244383) (lf 11745452199)) (node (lf 11953868503918561476612) (lf 132507057823949) (lf 16644407340) (lf 11953868503918561476612))) (node (node (lf 918828892453707908) (lf 121510330785941) (lf 17114833147) (lf 918828892453707908)) (node (lf 87650737709102135901454371) (lf 9298154428528259072156) (lf 3359011) (lf 87650737709102135901454371)) (node (lf 6863008549520194945170) (lf 128108608413863) (lf 3408231) (lf 6863008549520194945170)) (node (lf 14564335815) (lf 132507192090855) (lf 16644489270) (lf 14564335815))) (node (node (lf 46730922074131) (lf 9076770979996205891734) (lf 70927023726655) (lf 46730922074131)) (node (lf 6641602578041397330052) (lf 140202699612375) (lf 3522871) (lf 6641602578041397330052)) (node (lf 11585104751532957909034) (lf 16175145191) (lf 3539315) (lf 11585104751532957909034)) (node (lf 6241755205) (lf 1085498367919587536) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 10000343173) (lf 62128917192721) (lf 1126035161941164210) (lf 10000343173)) (node (lf 6715326495144419672198) (lf 14967087323) (lf 3260675) (lf 6715326495144419672198)) (node (lf 10920940892388331929608) (lf 6913040483) (lf 3391829) (lf 10920940892388331929608)) (node (lf 69823216672815) (lf 62129722662957) (lf 1695879) (lf 69823216672815))) (node (node (lf 22541666230281) (lf 14698586323) (lf 16577781943) (lf 22541666230281)) (node (lf 4228128799) (lf 68725718556749) (lf 3522835) (lf 4228128799)) (node (lf 26941055115281) (lf 13134568224772871192612) (lf 3408225) (lf 26941055115281)) (node (lf 14295801989) (lf 130307497500845) (lf 1597620) (lf 14295801989))) (node (node (lf 927837191354318982) (lf 990909030104334484) (lf 17114816731) (lf 927837191354318982)) (node (lf 8338730055520019054755) (lf 69825498701911) (lf 3522857) (lf 8338730055520019054755)) (node (lf 11437260579116744491030) (lf 9076843046387410583718) (lf 3211625) (lf 11437260579116744491030)) (node (lf 1044953874094915720) (lf 140203773485287) (lf 2031811) (lf 1044953874094915720))) (node (node (lf 117108257235091) (lf 48934106603545) (lf 115457138711704186634616894) (lf 117108257235091)) (node (lf 30239724216359) (lf 9371954918371161129118) (lf 3547567) (lf 30239724216359)) (node (lf 1532077) (lf 16712016101) (lf 3219847) (lf 1532077)) (node (lf 15906513101) (lf 974899) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 13221666949) (lf 16174948557) (lf 8523800631) (lf 13221666949)) (node (lf 10330573011789929414664) (lf 14967070931) (lf 3482023) (lf 10330573011789929414664)) (node (lf 58827831877675) (lf 6913024035) (lf 3359063) (lf 58827831877675)) (node (lf 680003) (lf 68726792429613) (lf 102264782405656) (lf 680003))) (node (node (lf 10268844169) (lf 14698569875) (lf 2056315) (lf 10268844169)) (node (lf 14966579351) (lf 123709890977949) (lf 3473689) (lf 14966579351)) (node (lf 3959873587) (lf 1062977070778040484) (lf 3539297) (lf 3959873587)) (node (lf 8412670172895966150788) (lf 69826572574827) (lf 14362771542) (lf 8412670172895966150788))) (node (node (lf 5436088337) (lf 103367511432038939215151174) (lf 2072701) (lf 5436088337)) (node (lf 24741763391493) (lf 69825364418591) (lf 3375405) (lf 24741763391493)) (node (lf 11437512784544503480342) (lf 62129454243941) (lf 3244399) (lf 11437512784544503480342)) (node (lf 1679555) (lf 1974385) (lf 16644751446) (lf 1679555))) (node (node (lf 117110136316053) (lf 14564384981) (lf 140204511772894) (lf 117110136316053)) (node (lf 127005338427555) (lf 106390194929471084095537232) (lf 3211591) (lf 127005338427555)) (node (lf 1482925) (lf 1925227) (lf 3441021) (lf 1482925)) (node (lf 8707854109071898083468) (lf 811091) (lf 8707854109071898083468) (lf 8707854109071898083468))))) (node (node (node (node (lf 1597573) (lf 1712335) (lf 2023651) (lf 1597573)) (node (lf 30238247673875) (lf 16711885013) (lf 70927023743073) (lf 30238247673875)) (node (lf 1384489) (lf 123710025212113) (lf 3244363) (lf 1384489)) (node (lf 2072733) (lf 15906726059) (lf 3383707) (lf 2072733))) (node (node (lf 581639) (lf 1728595) (lf 16712130791) (lf 581639)) (node (lf 50031738724379) (lf 68725718605909) (lf 3162383) (lf 50031738724379)) (node (lf 11068532859376786243596) (lf 15504007331) (lf 3539287) (lf 11068532859376786243596)) (node (lf 1613893) (lf 139104127639781) (lf 12080971816) (lf 1613893))) (node (node (lf 42334217805837) (lf 12544182333624451366932) (lf 8523833451) (lf 42334217805837)) (node (lf 10625756950164884652048) (lf 139103053717709) (lf 3326235) (lf 10625756950164884652048)) (node (lf 12550840499) (lf 108203214782563847118798886) (lf 3506533) (lf 12550840499)) (node (lf 8486466157489704943750) (lf 69826438291503) (lf 2031796) (lf 8486466157489704943750))) (node (node (lf 7748434236364146507923) (lf 9076798002144061571270) (lf 1711438235534458972) (lf 7748434236364146507923)) (node (lf 125906229469349) (lf 140202833862871) (lf 3424567) (lf 125906229469349)) (node (lf 2039989) (lf 132506789404901) (lf 3457393) (lf 2039989)) (node (lf 1679437) (lf 132507192107217) (lf 16913465468) (lf 1679437)))) (node (node (node (lf 873787397950718084) (lf 1712209) (lf 2056403) (lf 873787397950718084)) (node (lf 118208171548823) (lf 16711884953) (lf 3195139) (lf 118208171548823)) (node (lf 57727112241161) (lf 123709958062288) (lf 3244369) (lf 57727112241161)) (node (lf 69823216705591) (lf 68726792478821) (lf 1474567) (lf 69823216705591))) (node (node (lf 1630343) (lf 6107619411) (lf 17114783959) (lf 1630343)) (node (lf 1286173) (lf 53332555767837) (lf 3293455) (lf 1286173)) (node (lf 16040452263) (lf 13134568226422340206660) (lf 3277151) (lf 16040452263)) (node (lf 14295867589) (lf 132507057823917) (lf 12215287862) (lf 14295867589))) (node (node (lf 9961593105864873607174) (lf 990910679573217476) (lf 16980599019) (lf 9961593105864873607174)) (node (lf 11208532131) (lf 1826911) (lf 3375401) (lf 11208532131)) (node (lf 34638307680295) (lf 9076870068535266394310) (lf 3424615) (lf 34638307680295)) (node (lf 1044953874766020804) (lf 140203907735783) (lf 117660227125306) (lf 1044953874766020804))) (node (node (lf 15944596496389) (lf 9076798002144061472918) (lf 69826438225983) (lf 15944596496389)) (node (lf 1368103) (lf 122610245099679) (lf 3359035) (lf 1368103)) (node (lf 11585104751532957909018) (lf 16712016103) (lf 3252619) (lf 11585104751532957909018)) (node (lf 5167947789) (lf 132507124957392) (lf 5167947789) (lf 5167947789)))) (node (node (node (lf 11074084997) (lf 12396644407632502292496) (lf 2023543) (lf 11074084997)) (node (lf 7896026205551489900678) (lf 14832853203) (lf 3326211) (lf 7896026205551489900678)) (node (lf 10920940892388331913224) (lf 7181475939) (lf 3424597) (lf 10920940892388331913224)) (node (lf 69823216672799) (lf 68727060930637) (lf 2031623) (lf 69823216672799))) (node (node (lf 9739988966106397196292) (lf 14295916691) (lf 9372063017957162926262) (lf 9739988966106397196292)) (node (lf 6375596059) (lf 68725718556701) (lf 3375385) (lf 6375596059)) (node (lf 62125695672361) (lf 13134568226422339960868) (lf 3440993) (lf 62125695672361)) (node (lf 15369543813) (lf 9298240007368015970476) (lf 1474639) (lf 15369543813))) (node (node (lf 5435957261) (lf 990910679573102740) (lf 17114816699) (lf 5435957261)) (node (lf 1351717) (lf 53332690001951) (lf 3244331) (lf 1351717)) (node (lf 11437512784544503578662) (lf 9076870068535266164902) (lf 3228009) (lf 11437512784544503578662)) (node (lf 1044953874766020744) (lf 140203773452463) (lf 2031695) (lf 1044953874766020744))) (node (node (lf 117108525670547) (lf 53332287348761) (lf 140204578824415) (lf 117108525670547)) (node (lf 56628540153895) (lf 9371950412022486253726) (lf 3227973) (lf 56628540153895)) (node (lf 1532061) (lf 15638241449) (lf 3375485) (lf 1532061)) (node (lf 14832738501) (lf 1007715) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 13221798021) (lf 132506252353741) (lf 7986798679) (lf 13221798021)) (node (lf 10330573015638421454856) (lf 16846151899) (lf 3514795) (lf 10330573015638421454856)) (node (lf 10994736881380318601250) (lf 15504023779) (lf 3408215) (lf 10994736881380318601250)) (node (lf 1614019) (lf 59930162339885) (lf 16644243480) (lf 1614019))) (node (node (lf 11342585993) (lf 1744981) (lf 8523849851) (lf 11342585993)) (node (lf 18144022470681) (lf 139103053766869) (lf 3490073) (lf 18144022470681)) (node (lf 3691405347) (lf 1044961022799544484) (lf 3375461) (lf 3691405347)) (node (lf 1630279) (lf 69826572574823) (lf 15033860192) (lf 1630279))) (node (node (lf 14026940553) (lf 103367511432038939215151126) (lf 14020102025499227553884) (lf 14026940553)) (node (lf 55528357437477) (lf 105785658223678075989245982) (lf 3457325) (lf 55528357437477)) (node (lf 1499317) (lf 57731273498665) (lf 3285391) (lf 1499317)) (node (lf 1794253) (lf 111225898279995991999184976) (lf 16644833376) (lf 1794253))) (node (node (lf 117108525670533) (lf 15101272279) (lf 140204511707358) (lf 117108525670533)) (node (lf 127005875298467) (lf 106389051217826615441096736) (lf 3227975) (lf 127005875298467)) (node (lf 1482909) (lf 109412288176133265261609002) (lf 3473789) (lf 1482909)) (node (lf 663631) (lf 811059) (lf 663631) (lf 663631))))) (node (node (node (node (lf 1335443) (lf 1695943) (lf 2023635) (lf 1335443)) (node (lf 30238650343447) (lf 14564368537) (lf 70926889525345) (lf 30238650343447)) (node (lf 22542605918217) (lf 1013431976714764496) (lf 3293515) (lf 22542605918217)) (node (lf 16980025517) (lf 9224444023324234498218) (lf 3408255) (lf 16980025517))) (node (node (lf 1122439) (lf 5839167571) (lf 16712130775) (lf 1122439)) (node (lf 50029859659795) (lf 68725718605853) (lf 3211535) (lf 50029859659795)) (node (lf 7449468971) (lf 1876069) (lf 3359067) (lf 7449468971)) (node (lf 55531042086981) (lf 130307900350637) (lf 16644374568) (lf 55531042086981))) (node (node (lf 9887797112474236461060) (lf 12544200349672429617172) (lf 8523833435) (lf 9887797112474236461060)) (node (lf 1335331) (lf 121510330736797) (lf 3522845) (lf 1335331)) (node (lf 12148170915) (lf 108203214755541699262988326) (lf 3539301) (lf 12148170915)) (node (lf 14027382981) (lf 110620845065368920025317422) (lf 16912908412) (lf 14027382981))) (node (node (lf 1220629) (lf 8191327264458147414166) (lf 139105000063196) (lf 1220629)) (node (lf 125906229502117) (lf 123710025162911) (lf 3473719) (lf 125906229502117)) (node (lf 2039977) (lf 136904835916005) (lf 3482023) (lf 2039977)) (node (lf 5436448837) (lf 1085498367919587536) (lf 17047683198) (lf 5436448837)))) (node (node (node (lf 4630618117) (lf 62128917192781) (lf 1859795) (lf 4630618117)) (node (lf 118209782161559) (lf 1794139) (lf 3227907) (lf 118209782161559)) (node (lf 10920940892388331929636) (lf 123709823844560) (lf 3293521) (lf 10920940892388331929636)) (node (lf 69823216705583) (lf 59930565189677) (lf 1474695) (lf 69823216705583))) (node (node (lf 1122313) (lf 5839151123) (lf 17114783927) (lf 1122313)) (node (lf 10478164982626875818004) (lf 68725987057741) (lf 3326223) (lf 10478164982626875818004)) (node (lf 26941189365801) (lf 13134568226422340206628) (lf 3318163) (lf 26941189365801)) (node (lf 15369609413) (lf 132507057627309) (lf 12483723322) (lf 15369609413))) (node (node (lf 1302673) (lf 990910679573217428) (lf 16980599003) (lf 1302673)) (node (lf 11476983971) (lf 53332690034775) (lf 3408169) (lf 11476983971)) (node (lf 34638307680279) (lf 9076870068535266394278) (lf 3457383) (lf 34638307680279)) (node (lf 972891882010476680) (lf 132507192058031) (lf 16644522042) (lf 972891882010476680))) (node (node (lf 46731190542357) (lf 1777753) (lf 115457138711704186634747998) (lf 46731190542357)) (node (lf 30239321546787) (lf 140202699612319) (lf 3391803) (lf 30239321546787)) (node (lf 94905178124557991190806554) (lf 15638257833) (lf 3449251) (lf 94905178124557991190806554)) (node (lf 7315628109) (lf 132506990739664) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 13221568645) (lf 12396716465226540220432) (lf 8523800679) (lf 13221568645)) (node (lf 1253401) (lf 16846135515) (lf 3350935) (lf 1253401)) (node (lf 32438747504683) (lf 6778806307) (lf 3490133) (lf 32438747504683)) (node (lf 565315) (lf 68727060930605) (lf 2031751) (lf 565315))) (node (node (lf 9731907717) (lf 14698602707) (lf 16712016089) (lf 9731907717)) (node (lf 4228112407) (lf 123709890978005) (lf 3408153) (lf 4228112407)) (node (lf 62125695639569) (lf 130307497681061) (lf 3490145) (lf 62125695639569)) (node (lf 125908377247941) (lf 9298226494919463764140) (lf 1695924) (lf 125908377247941))) (node (node (lf 2214731785) (lf 1761367) (lf 16846250171) (lf 2214731785)) (node (lf 24741763391523) (lf 69825498701855) (lf 3309867) (lf 24741763391523)) (node (lf 11437512784544503578646) (lf 9076870067985174806694) (lf 3359083) (lf 11437512784544503578646)) (node (lf 1044953874766004360) (lf 9372026984762365821102) (lf 2031823) (lf 1044953874766004360))) (node (node (lf 117110136283283) (lf 53332287332377) (lf 1148555360443678942) (lf 117110136283283)) (node (lf 56628540137507) (lf 1843297) (lf 3342661) (lf 56628540137507)) (node (lf 2072763) (lf 16712081641) (lf 3391869) (lf 2072763)) (node (lf 15906480325) (lf 1007699) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 73735) (lf 16175079633) (lf 7986798647) (lf 73735)) (node (lf 10330573015638421438472) (lf 1810525) (lf 3547567) (lf 10330573015638421438472)) (node (lf 129205167038635) (lf 15772459235) (lf 3424599) (lf 129205167038635)) (node (lf 1630403) (lf 68726792233005) (lf 94568469331996) (lf 1630403))) (node (node (lf 6198790635083801870468) (lf 51132995624981) (lf 8389615723) (lf 6198790635083801870468)) (node (lf 53328528793625) (lf 121510733455517) (lf 3522841) (lf 53328528793625)) (node (lf 3691405331) (lf 1062975421309026468) (lf 3391845) (lf 3691405331)) (node (lf 12027664488512300269574) (lf 62129856897071) (lf 15302295652) (lf 12027664488512300269574))) (node (node (lf 114358941221000) (lf 103367511405016791359471638) (lf 1711438235534573676) (lf 114358941221000)) (node (lf 55528088969221) (lf 123710025195735) (lf 3522861) (lf 55528088969221)) (node (lf 2039991) (lf 62129454243881) (lf 3342703) (lf 2039991)) (node (lf 1925325) (lf 111225898279995991999184944) (lf 16644866148) (lf 1925325))) (node (node (lf 117110136348821) (lf 16711885015) (lf 140204243271902) (lf 117110136348821)) (node (lf 127005875364007) (lf 106390194929471084095537184) (lf 3342663) (lf 127005875364007)) (node (lf 2072757) (lf 16040960235) (lf 3506557) (lf 2072757)) (node (lf 647239) (lf 679987) (lf 647239) (lf 647239))))))
set_option maxRecDepth 524288 in
private def p2398499 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x64c25340d981b20cba1a3c31b068d16f60f481e7048d07ae0d081a30825066e12181eb0489065e0cd819704890a8621883690b7909b611482a105a20a42062c26d01891a2622482d70d11063e224818f078211c2346c3b9069d1a2e1de841708dd0e2e1c58315065d1a260c884728ce706bc339468782ba172a342c1af06d20ce2331c4190bb5122e10b848b0a1518be1d883a503c716dc0f1462981ba0cba313c51b0969186e13b806f055a090a2e9c4490b6516f60e1831d0c9a0d34096820b02020dfc066833a85530a8415485088b6710643134593892613e40cc4591883e03d41ae8313068d161613f86528abb00142ae4579830a168a2b9c0330186027a2b8c1190636032a088c031022112961158085094915b60998041024915ae115824283c7002c004800503c515a620d80f30782055430284708acf083c3064555831a106c09d83c902aa03cc2aa4565840e0b3423d455d801600240064557822e12422aac0ef0b99153e0b285ae8a7313a4259825e8a5f05942e4452782ca170a291c1650b79143e20d815489e310ac1e9834c87af0c7c209435583f207dc129435186a210141aa420788420f5a006c5970019078e2c784f0838b164c0f1419f805a067a081c2070205070610381c4833307fc0cc41bf83fe06fa0ccc199038106fe0cc81be83c716440f1400b8016078a002c00503c5002600481e2801b174c00644f18b6600320cfc19f001906860d0800c83b7076c006419d833a00320d1c1a3001911fe278847e89b313c426c44c589e213120ecc52f03b10136297804c8a0f14bc28740018aba000227ec56d0aa913e62b684fc89e715cc314448d8ae6123224ac571092913be2b884f880c313cc03044d389e6134a26fc4f309bd12a62bc84a8899715e427744b38a72148a258c5670ac912b62b3854e86fb16141be42918b0a0a42065c585019512962c284a4880315ac20044a98ad210021bec55706f90a46293829083b3141c0ec40cb8996032a030c4b300c112962588060809b12b40264495894a0132249c4a900990006249800088ff12540004205840a11fa2e6c0210cc5140e101850280e7068c03943d784e617321dfc41f077d0f2609d862e842f07f410b43c784060f1a179c20307910b7610082dc8357065c0d54035803e00d20e0c025038106fe01281be842b07f410a4103833e186a01fc027007d024e0148092812b00a404a402b8056040a080c02b0201082610482f28417082c1eb42f584120bd20e2c19f03890f6610583d88d070ef4340c313068919fe33284608cfb10c40e1834c8b9b089c044825c895712ac026455981121732246c48d000113b62c284ec81a70c84069450383b20f1c28185730ab119ee149847a8cf3197c23044c985b60b64306426d809a12942b884c884cf099c203826c8c2710f423044ab8aba12aa23fc47f0c2506ee0ce81ba8c830dac32042cb815a0b2a33bc2270485184e1f683ef03f20dfc0f14295852a0a4c13241f183ea07c40e6447f833a067c0e6447d88fe100c23e4205841608141f645178a2e184c2324675844e097a339c3710671147e18e851e8ce308b4167825a8cdf10f4241847289eb15b427a44a18ada128228fc42b079a0d3224cc2ff0932147a336c4430caf0ac423045098a120762323c31306ba191c32b832e8cd7101c1264669846209ec12746678556090a332c3f70485198e043808509211986231865f8c62090a32ec45f0cb7182c1f14619811210840ab456f81820c0a2a1c6190a8512fe1c8845e897315bc25c449f893e12fa253c4a7009913461b684388937126c268465982ca179a282c50503b1195e29f84ce8cab0cc41fd82448ca70dcc21c40db81b60452328c0f30312055225ec5390979193e0da833c8c9b0c7421881c306d20d4a325c41f01ea0552312c4430902063420d862508bd192619783f508bd191e1ae80f5021d191615e86448a37161428d46458466094a321c31d03620da419e4641879a0fb231fc3cb06460d3231ec4e10ae918ee1d0831f0671140620584788917122c28081d88c7310f422f4637844e097231ac44902d518ce1f983f908e518c62bd85158ade1452317c41b031a055a316c1b1067118ae190833a8c53140c0ec462785a611ca312c4730b0615d2311c31d067118860fb81f508cd187e0e1843104d5187621e839b08bd186e21284270389137609284dd08bd18662b3857c8c2f06c419e4615885e11e2309c5390afd131e24f84c689bb15f42b384dc8a7f15e429f4499893214d2039c40f064201cc12844c18ae61302032c07700c9184614682870bb101ce039800c80cb08d403245418ade1502307c28d0502176a306c04d03b2129c2b985028493103c124833c8a6f14e429b457785fe15dc2bc85328c1717cc2b1454d8ade1532275c49f09d5160e2c285828c130b4c17f4607846209a2302c58909cb15bc27246038b1218062b7851e8bff03d41a245fd846209922fdc2b508c117e620f834507fa0562257c0890276056224bc04d092e12ba2fbc2b105fd17d61d680e70675127624e85168be715e42bb45498b0a1522270c58509c117c605880af0086028c0508491800201342468573094d123e0008491091d17be2b385428a2715e428945ed80020764247856d0a0917ae210808904ea097a1dfc0f9077e0d122f4c1b10499) (q (ReplayFast.packedGroup 6 0xef4305449589c2160c287849508e118ae071862a8c07180c31946278cea189c04d444786e60cea02cc0590139084622382d108e501e60d886430dae0942039c07900e507f60fe83c70a06157c1088496836b06d41a0468181ea1a02352c0f50a1d0cc606f83308753038c074800c8543070c2188369063a0a8406683a8804300840118152819b0d4c1a680cd0d490cc60d483308e230c7c1c3470f84460752354c31306ba1aa22c9c1b106e2073201dc05b0bc9009e013803a87530ea41b8833a83ff07fc2c9446f8d1a140c23746df887a1b7a0f5c077010207aa331c6630bcd0ebe228845300150e9e1d3833e874716ac1d783a309451c361d583a109451c2e1d983a709451a7e0d7833c807700ec029407d8d3e184a03ac07500f91c2615582ad0af11c1e2ed841d0bc11c1615f84a287af11441eb41c5849e072412940eb800a03aa0dcc2af08b906de0dc81b7038a1c0e004800b033915e62bc85e48e030c84209450b83860f341b5850a8dff19cc25146fd8446081237dc2bf058e128a37cc0cd02011bde22584768db30f341a74093812609921f9c2310ded0b161f986d882970fcc0a5400587e60012004c3f30011002e1f9800a80a70fcc029401b849a006c12742bd857a0b1425144578b0a0dac0e185fd03e20a4c251429d853a104a08fc32308ae047a37bc27b0bd11bd6226844f094518a61f886288d7b0d84197462987260d8431445d3834a174a17fc5e10bb619342ef41e985fe07a418045d785a61af21f9c3f30bad1b6e24881588d0703d434146d781c603a411a81a08c6318c422e40cf819e040200bc017007d16de07a81528a1f04ec28743f382ca16da09fc13f010a05620adc36101be06a436b415382b60fcc0a945b3887a16ca36cc3a70766002a36bc3910669143e0c6850e8cab01c432a456b80d615aa368c3ed03e60fa235fc39b01ba1372346c473025211ba31bc0c30066027230ac1650b95159e1cc82af08c9142e2158351069a102c19286150db60402252c4550a9d1256076868c823f047c1d183cb070d0f8e297843886b700cc1f141e789020d6a05bc06b0949016e1558483087a11842ba85830d5609c428d822708320b4c12d857b0a2a09042bf85370b6604a431b80b70406008417f82fb00b6124c27c819903ce125428583bd042d0f8e10983e2803f007c36843bb84060eea0fec1fd0acd124601184908993108435f420184021322305c4810c15018e20780628dab0da436a4571828215c2252c13f094900e61ba803884db111c1364685863a1a12339c3ab0ce516161b586d6872b0ea436c4239872a08e22aec4270b0913c619184f08947175c2ae402d805a128a081c02d0205070601681c08da300cc01886d08de71864275840085eb0a4c17a46f180ba00fa377c48708c91ad604482750d6914be211852e8a87150c23146ed83620942371c5d90462176a03ec07d00191a860d283890d41018e126824f0036018c0d146c58dc6161a1bec3c302360df222fc45f0d890f661f783d907d91bae11382b500de198201cc039036a07422e9c3890671145e0c685d2848701bc15a851704851ba603782b50cf11b9e127824d00ee0672372c3d108f10d6e1c8843d08ba105c1ad43d986fe0f62371c5f30c390d6e1de85750a920d16189835b068906ee00b81ba8dc30ad433346df856215da32bc43d0cad1b762eb83a5076215720a5c00b001200140e2814b03d5041e08381588ccb199422e445f887e0e3422f46db88560f5423c46d986ca188a36bc3cb064619f236ac31d0c9a1a9433e451f86ca147a2e7c3cd085611e202cc05900ae0c022a7c54f0b9d12ee044849f09d60274059861887c7030c09b809d07c612c425d449181e603bc2484107820e026a049c0bb01251b4e13b82ab05fd1b4635884a68d9f0a4c102425f87fe097a366c09b0d9701ac038848c8d931ac40ac46c7880e0942362c46108be07bc15185048cb7196c23243bb87820eec30645778aee11822fbc0c10bed1a0e1ad86828d87109421c46c184d6099405d806301251af627484e50966162435e44a384fe0702023c4950946011a2b3c2130acd1afe04482750c320ffc12e46bd84ba0fdc2d946bb87260f7a268c425050a134235cc5130a391ade19080e30c2d1ad6060809883eb07d41a0465f86e60ce231ec63d02b117ee03782b50cbe17ea0fdc21b03f51a8e30c86a3040d1ace018806d013d1a761c7869c8c8f037409a83930c8d1ac609e813f09191abe0d8833d081e094224cc2770932081a356c40d04c918e61dc84788c1718e429ac60b07bd12e625c85348bdf1aa41cd85ef0afa117a355c41905a611ba354c39b0c511a9e2128353069a1a9609681008cbb0e5c09a865c8d4712cc27442398b4206042d44091812208e430f46a184ee0aac350845c8cef05240a3800c8ccf09cc33b4605831a04ec2e986050c310db61b685c0831709dc333418983160624249423b8476052420946a18af61454123469f8af61454120469d862a18a22fdc4430bf5194609d86508d2304ec04386908d3710cc19280fd069d195629f85130352037c32a4699831a11c20b7c18d02dd1a5e05f80870139167e1dd8470872b05f40bd859e85670acc1ca845c81b30c5c06c4695863a0da419d40db8062036a349c321067d1a460c58156826704cc08a468f832a) (ReplayFast.packedGroup 6 0x16d430641d98b6a0762279c5b509e514262da8508892f16d424b44ab8b6a12aa253c5b5094d01362da804c8a0b16d428244938b6a124a2aac5b50aa9111e2da85cc843b05fc2e2419b843a0c3a0cbc197044e066c100429d889a113c0ce83b1001218bc0b283a8833b113c226840b0b36111c1d88009001600140ce829c888f166c20584468b37113c20586dd0dea06bc19f45598a1e05642ac859a8dab038c03b81da8d8b160c28b40eb801603aa361c2e3060d0a761b9833c85370a6c14e42e7838609f40e6428185020b9c029802704420752360c2c1061d0e7610f828305be070c2c2839d0399074e1b482830bba06c42af807903a6073407280e900f61bc234cc369063a18b22ebc1c304c9175610f83ee8b6b16d40b285d488330a2c18741fd890607f207bc41f01ed100620f8400878f0e441e340b5889202d20dbc1dd036d0176210805c832310640c8452388361a6217bc4810bad0b2617b82c884130bdc104430d861a148a185c30b0a450c261848522860f0c1c291430f861e148a16fc2df0a450aee15d852285730ae429142b7856e148a13cc2790a4509f613e852285170a2c29142218442148a10fc21f0a450c16182852285cf0b9c29142e985d2148a171c2e30a450b86170852285cb0b94291421d843a148a160c2c10a450b0e16185228433086429142838506148a0fac1f903e91a9e1d2862c8d370ec42e044958862070c1a942898512148a1b3c18d09290c0e18e836702be0c0a10bc453042d1a5621881c30d811a161b8861683470c840d1463186ca0c74097462b856a18c41774249846a198412445dd8c5601dc03c45238a461772340c27b0a05085e10b805280bf017c050465f835e197a33ec1770a9d195e16986568cf308c4218841287e305942f1407387e201ca330c3f10cf10e761f8839c803b0fc400e401b87e2006a03cc3f100f107ae1f881ea8c9b0fc4373419d87e206720d1c3f1034506861f881a083b70fc40ed405387e2014a1a3c31d06ce0cf2135c1bf068d099613d82648127024c13543d987f20ffc330434386860f62181c681060518ae3158302825f04bc18140f181e20c0a24ac495060518fe31f830280f301e418140cd819a0c0a150c2a1060519261a187068a17142c181411f823e0c0a016c3430059190e33e83028c47188c18146418daa0c0a2c2c585060513462688302872b0e5418145cf8b9e0c0a30fc6c30605147e28f83028bc31a9c181409181220c0a2e0c6850605165e34a83028b1f1a6c18144f189e20c0a2b7c6410605157e32183028a8b193418145038c3e0c0a07dc0fb060503fe07f830286970d2c18140fd81fa0c0a0e1c1c306050f3e1e7830287ab0f5418143d387a60c0a1e5c3cb06050c96192830286cf0d9c181442b88560c0a218c43106051096212830286df0dbc181436986d20c0a1b5c36b060500ae1a1802a86af0d5c181435186a20c0a1a7c34f06050d4e1a98302869b0d3418143cd879a0c0a191c32306050c7618e830283830d0c0e0436586ca0c0a21ac34308690fc62cb81650b1d0e861d083e6874f039c18f83a680b3030c02c43c78afe15141f84229888208a2181c3030b8101ce0d8828700e505261b8862c80cb0524032430382ca1782168c4410546117206dc13501b507f61e3855f05a20b5c0fe8503055e0c0c0618496816f028c05b40bd810e02f404c42ad855a15ba08bc0dd022d0b1616286928aaf17cc29f80dd0c91150e1588487086513de27b86a8814311240b686350142028c2ab406389061b1403144f78736150a26cc1730a9d0e760d981ad0e0507b60d5811d09b213da09bc39d024a07b419a4113826e044a34cc4490d31100618980f50801126624184988db704ec34886da8dbf089c35784b70a26186a200c40109d605621ecc05104460f621a0c3410d5d1266155841b087a0b4c113805d0112126410381950326030c292851d094e13ac289818b019301c406446578182195a36cc43f071a117233fc5130be619fa0c8c2d304c102d60c8816d016a11ca357c06f0d6917c614280150206194a097c42b0db1045e06082b10736110c2318581098e137c2b685f1022e04bc09143b783ba07841db46838a9213841de835f01ea17e2324c39b0c911a0621580cc8cf303a407181a08c57190c07180e9033d18861b8870e8c13110c2a741b7836e1a022b8c1f907690fc622e83f50d790d0625b851305df01bc370425f8842097a10bc2ef08f503c631083b10c45035e06b80f10ae102be15680ae81931b2c35884a907e203240ac405f8282046431a403d807a017a07cc1af068103de0aa815701f203dc2e641e983d2085a301c2750c11115e22b85e0899301dc1d441b58c560ea40da800c80bb022413a82d3099100561428373002706c40e981cd00ba00fc00a80130d5d175e21e84be8993175c30c860309910d061d58340854b020403b800c84530a9411486788d030eac19c425f8112097a24ac41b0929097e270851b04be186200dc01b0dcd01ce30b80730d5d007600e819c88670e5c2324429885210ca32bc4830dbd115e13d84568b67107c2d9420388421bca0fec20303f9115e21884568ad3064c2b445b386ba1a020ffc4830cad04ae20b8682804b00940ff4063890616ca014c02900c5033e09580ce886710cc2f047138d62055a36bc3970c67))) (q (ReplayFast.packedGroup 6 0x3540c285c6802b16942dd85b9044e108c05a85af002a16fc32f80010b86022409d84010c8e110c17b81830b8d005621180b50b5e169420e8227012e00042e1837302be16b404480f50276056427184e90966005406a82cd0dee171a06ac5f30a26121c15584430952090422e83110ba502d622a84788117059c18183468003005c0b385a505120004045855d0b7d000614281690b32057c2d685bb011210840b385a50512022c2df80b5086e09bc2d8858d0b720aac11383410b4205d42d784430276035401680f502b2138c27484cb0a2612a425e84b30cce15ac18d8637002a01c4000848f059e0b542618189015205b206ac51f079a072c1f6408b82d2166405a815f0b5a0a1413f85b90b76089c044808b0876115422884530b5e078c09d821b080215ba05ac0b50512005a05ac5c7002e0a1413f85b90b76057c2d686df014306142d0408782e60bda00bc08706ee005c21c408b8b621634044822709320d042e485a102ea16bc221813b0802173a00bc15f0b5a059c2d281690b320ddc2d8858d082a109c21284230a5e040c2dd80170112083410f827505a6028404585bf0be200542dc8525093e13ac31b80fa811716c42c680b509ce022c1a140b586ba0b4c13a808901ea05642db814f0a4a127c269863701be1ac42e6408b87860d741698275011203d42d8858d09c6139c27484e5099614fc24d84bd096614dc2c480df0c6e097404583ff045a02d40ca85cd08d6166c24682fb03de036205ac5b10b1a19bc2e38183030a0bdc2d0805f0cf902862cc80890b4a064c1e285b709ce13a425684b30b6600542df40878b6216342e1815f0b5a05a40b385990b4a130420f80f506be021c2df837307c60ef4329855d0be2101408185bb0b7202241398683096a133428880b501f6139c27484ad096617fc00a83fd07ea0c6c18c82cd05a602840988569021e120418480d50b8e0ae4317833a81f703d420f81590b6e04f40c981950b9a007c36640a185b609cc0cb86cb094d021e0b385a50b8613040af85ad010e171c0c1864705ed021e26081670b4a057c2d685c3010e109c29780a10b75021e2e181670b4a13040af85ad0c8e0bdc1c8831306be107c0b4859901f616e4043853f065a069426c85f3088604ec2548225049a0a7c231408786260d7c07a841f0b621634271854b099e04fc09583bf016a037c2e480870c1a12942b040fb8b86059c2d284c102be16b4323831306be03d420f81690b3216c42c6854d03ce03ec2e484e30a96133c09f83bf016a037c2b0808708aa18342d740fb8be60e4407a81e70b9203ec21d846281f7069c13b827301f616ea2b0c54b0c7216ca2a6c2b50471069e1af8391062614fc19681a701b219542f985130b6216342b5848f087e118a285c39106c209cc24381110a3a1592088c2ab0a2614fc2f9856b05a20442260c36d0c3d00562cc8015040e16e2050c12b0a9a16241de843d0142120435544938726060c17b448584f217f2236c1630b89119e2488158889f138428d814f02b10a56118850b0d2a070c05d8431052a19a2128c2c1049906ce0d9808104a10a46184830f05d20a4205dc43101750a76141829c88831b6422e83990a1110fe21f84410a0902ee118827b01750a1e143825481fb03f4192836b0929082610f828303a607042c940bb8386140c2fe80bb0411111e0ba854e85ef16ac0b285a8814303d41c88361087a120409581e70a92153414f85610b120282007c2f70aea16042bd84df0a82003a1f3c043008204ec02f43dd82c2169a0ebc1d704f6070201ec22300790eee13a8656874309cc1cd86ea86630ad433f43078bce12042f242c38bc612142f342a7858217a2055c4c10155068611a81a0852308840294287846a06cc0d0426b8506087c18741db843e0f9a045c22f011609720c7c2870bd1055618e833a829f0ffc0a7825c822701dc04081da80af026402b809a810f02240438493088e13e413540858d621c4c0aa808501de1232088c6d901b211741fa832d0662069c2f640df81be044205ac033022502961ba861681430ef434583dd059a083418340478586119a007c58309da10f4240839301ba04d41b0865d0bde1afc314869d01b204dc19a860b07fa0fec02a818f001e02d41dd804701420294153846d0521029605180a50bd90e760738596868712b42d942e78862070c14a428184fa0c1a133c4e10a9217e20e6c1650bb1005e0e681d50686005a07fc3790ba903ee21682e508f5023e07d828b011e15140e1826701fe0a020f8c44309ed03ee1b5828b043e161421881c305ce151432081d5035e03ec0058027052a1b0a0ddc21f06d609f40e182e7061e07540f881ba853b08cc15b85e884cb08c421881c304ca0dac1ce4143828610a4209419d87960e82008c011013503ae0d886a70c8a0022062c4310462175a02bc0570189007610e8167033a03ac071801c81d7067407580e1003b087414e819d089e113420583730b6a0ce4004801c81d70674227844d0b6a03aa347c1690b31197e0af85ac8b6b087414e840b0cbd017e2da805e83fb16d40fe44998b6a1262306c5b50db5045e2da8116814316d4050448b8b6a122a2f6c5b50bd903de2da80f6803f16d400f445f8b6a117a154c5b5055112462da8490808f16d402341898b6a0622062c5b5018917362da868e8b37) (q (ReplayFast.packedGroup 6 0x4842b8414f82420eda025c1210095053609083b48093012417b413982f20bda099c18105ed00ce0198132802b18dc248801502a504c6222859e825f087c1b883ee82570b1417b411b830e0bda088c1350d75043e072869e821b0e241cb833f01cf039c17b410981d20da432740fb850617a2079c3a705ed03b61d682f681c3100c2048405084a19e42ed40d5843e0c3204fc6cb09f50026059800881370224139809a801300242e2405b843e0a2c07086cf06190026004804182f60bda011c227011218641398538801301042ef83610bc60024086810b02120d6407a80ed0046016c04f4063831a018a04fc5c50bbe179c2e880d50b4605fc0b885e50a9e0e6c04f859d01c2120c15880f281c3087c20c409f8bbe03842ed8495005217640dd806f04ee0aac24180c10cfe12dc04f40e1887a0e842ec83bb04d503560be85c480b7171402d80d480fb0f2c251405b853e01042ef80090bce17440858109004601f42a7818d043a17941cd805b087a0e6c2314029864a103c13d868108ae00a2020c0090bce042c084835901ea03b40118327063a01040ee81e1008a116c07d85e3060e0bfc0878121072e0ed431685d901c203542e240e18ba20ad407980e0821f178c22d83070bce10f417b85c5073a039c0c083890abe168c08785d881f7038400485e701ea03b407d84e1079204442e240fb8012179c0c6813b07b60114020828f01ea0c7419385d1021604241ac80ed0046136c2e285f505ee04441e484e3099618d408d812b01f60492095c18d0ba20f9c06a4111822215142ed41118112041a07dc39f0a0a13f41b140f3831a119402dc5750b0213b426f83e70249010607a805b0082179436e86988083010402d80f50b8a1a640d8831d06b2185c22d80e301d20684152825306aa05f4164405b81ea00242f380410bb201141558483087a0c741ac805b08c2176c2ba843106ce03862a7807d82e21712022c21d0bc90106004810b021203d407980e10bb203ec2e2835901da0c9c17f811109460dec11385e70ba20114311839d034a0bdc0bf817102fa1794183854f0b460e5c31282b50082096403e404586f6179c2e8835901da0e2436e870b06fe179418382f706a206f406a8041887a089c20d8023056a10cc26e8575008a010428d85830402098c0a884728223179c0d7869b0bca0c1c21e85c50c460e240be85a3021f18ac083c1630b3903ee18e83590bc61bfc10f819c81c303d40e985c4819303a433b406781c20bda004c0b300cd001600580050012067a033c06700f311b42ce406781da032419380f505fe10841ac842b063a0d3c1ea83d306a606f4086808900ce01e42ec82730c4e171403780d582fa168a03cc69905060a7414881f90945019e07680c9064e03d431885e305fe0224210835908560c741a783d306a606f4086827500f217ac33a822507ee176434c86170712019c25b85f301aa0714077c4c90b89035614f82bd0bca121c22e4067813a026c06080670b4607141aa870480f303b4064832701ea18c42f182ff04ea01e40a680890ba20d64215831d069e0ee4086810b01de03cc01185250a3a148424f84bb0be612c404e809b0c6e129c06086cb0b4617640c286990bca0e2424383e105f21bba03cc0d501da032419380f505fe022421085d106b210ac18e834f07a60d4c0de810d01de03cc01182cd08ea03ec13a825f04c212d42928697013618dc27584a700ce186436585c50272176403c8249082503ee16682e1094603ec29284eb0c32171409d810382e2153a07dc0890842081c13082630bb209bc11282a681ab03d40648359085603b418e834f06a606f419382ff011210842e883d308f610ec22a84530a9e128c09d81e50b8207cc0fc83b302ae0bdc27184e9099612f4259816b02360c2c0448421021a03cc01182750d2e19c431b859a81a3094425140c981a203d405a80ed06b20d8406485e281a303b407a8359016a03241b08526819310ac09783cd0a0102d62ef80b382ca0002050c1350dad022e16a80b3060100b600085c4802f0aac22e4015883606542e684910d91000601685c7002e0a142dc827f0b76089c14480010b920b4c00a859902be16b4103851d0a26186c050402d802e09fc2dd82850b7200542cc8289000217242d8858d0932197a00ac28d002d00063478017051209bc2d8858d050a09fc2dc85bb044e00540af85ad0112108401681bd039217ac292851d0a36127c27585130be614c40b385a5000218dc21d8455089616bc2e386910ca2062c06484a6800316b4210808906da089c00085c3084616c42c685a50d5e18dc2d0847b059a06142e3850b0b7e16c418e8339071206142e384870556062c22e86d30ad601c41fc80bf08cd00b61b6842309e200b40b3831d01160d4c2f081af001603441d7829b08f500b61b685ad0b7200042e184230b6216342df802d0b8e112c0b384930b4a05dc2d780b50a4a159205ac089093e13ac31b813b08420224348865102b2159425380ed01de149428e83530d96127c29f8311020e1af2016c4210112089c00085c3084616c42c684870722059c2d283610a1604441ad845509c614742d786910ca200942f5401584fe0a14137802d02ce16ec20e85b9044e169400a83b902be16b404480f50dbe168422380010b8604ec0ac84e309ce12b41a285bf06e6) (ReplayFast.packedGroup 6 0x179401d8017023501562418664806f17cc28984cb031a04ec20d8277089216542e8806f00e201ac0b48037095208fc01d84830cde1a2429186d900f6049c0fe403b830a179201bc3fb062e0c54194847f05520902013c16b0a9e112401680070166177c1b085e306ba00442ec85950ba206ec33185db044e05742e58009027606340118203004e066418b809e804f09cc11380970ab2080c271851302e5005e02f8168800f00441ac8017016617640a180070bc606042ce8027044e09cc016817f02fa05c42f2830702d217ec2a7400d8cee0ea40064027863a0c9c2ed82ff0c8604b4105837f020a1be40aa40078166050c00b831d064e00440b58359020a001c01b85db05fe183c0e186430b0a04b437c80f9094608dc281808d004e188402940378bb2016c016817f0075007e2238168800f005c19383db06c6154427781990aa605ac05981430b96106c00480110bb216542e883590b3a001c2ed8273011200b433a817f0a4a14742f2849f09d6144c24c815902a60bbc09e819503261b2c02b40078b3a16542e8831d02d6041421881c30c820a8406680070006031c2f280590d9610f4241802d036a1a8419e400d81a6003200bc0b306be05ac00885d10bb2178c016817f0bca007c01b838901da1c34147810704ee120c21e80170afe14dc2bd85150b02131c2ba82ab02fa05c40b4854f018201bc37482ad016216f41fd805506fa122a024c0ab0b9900de016835906be178c008801f02d600a40bf85e5090610f420b81ff0aea160c1f483b908e205c40ae854f031a172a00fc01f005305f40b4401f8bb205fc2f2812f056a087c0b5843d07121c34231857b0a2a00942ed82ef003e1674145816c804b09f416f830c8037153c00d8462803f0ad410f83890e1a118c171857b061a145414582ef0b39006e2ba84e10d4900560ba816880230d64059801106ba0d7c2ef85e302d60054016401983ae074200ac1b10c7604140b1817f0d6e16742f282a502f607042ed82090026092412980150df605a200ac5950ba2055c343401181660d6408280110506060400d8015043e006200dc29d056e177c1b0826b0bc50056059818100220a0c1ac8105002a00662f183610bbe004c2ee802c802b0a0c102826a8023060400c808701660d640828015046600440e1827b018a00a4321849505da0f3c029822303aa00dc00d80070122040200dc1c3012603f40064011802a02cc2ce80110035005603180b30b3a006409585e5010e05ac1ac80bb0cc6176c008801f0a6214cc2c185f3087a120c35583b907d6086c251837b05a6023c2ef83db0ba20054116846f073206e200fc27505a6120c2fb8169003e128c1e5811f0c7e0fac2a781cb038e083430282fb0b960a7c2c7807504a9007e0d68048802b005413a82d3011e177c24185d104b6066427c815e802b09d41698483087a16542e8851b0c0214c42c484730d1a1aac1dc83eb041a086c18082fb0116128c06182a3055e0dec2cd40118166176c13a816b05a6198c09585e50032023c2ef83db090610f42ca85d107360374016815d0b96002402e80890326065422784b50a6214f42ba8637004a117416884970a4a0abc28484eb062a04fc0ac80150666007c0084063816604ac2f2816b0032023c03f80bb0bb600b42f285df0746040c031868680ff05ac059812b0bca0064047814f003700b4059812b0bca04140b58019011e01fc00d854e80ff00641ed80b3025617940b5814508b203840ae86630266176a00dc2330b3a006c22b82bf031e176a00dc59d090601fc0b483bb0bb609ec14a80fd003501fe03f815d0cd2172c30285da811f120c0d8855f0d320e24386808f00590066059812b0bc60d842ef855f0d3203bc2068383003207740a680e700590066251835500321b5401640ef8166178c1b085df010e157c18e80ef082608d4330802c81df0c7401681090ced03860148678810f02cc0b5835901de060c2ef83610bc6062c02285df0852172c07085950ba2021c031854f02ea05a40ab80788323088c1f7408781c210a42e582390906021c0ff41578562120c16982750112055c02e85f700da01a40ca85310a76138424f80148267177c241843d05a6172c2e8828f026605a40c8838d073211bc2c385f303fd0646241843d05621174043c5750b06145c043854e831f0eec0b4418b8506087c13582b70409060e0c181d30059060e0d884290b960384203840502d6060c2f283950d4e0b0c15e818f0b3a18142a7818782e200b20c1c4290b960384241802d02c61674302810281df02cc1ac835d01de177a0c0c163005903be2028617080e060407786ec830309ec21a814382ba00b205fc0cf070d023e119831d01d2038c0b88677054a153c129829f052e119420981430aea038436285ca80b3087c0e1827d011e0754187803f05ce1bf2012c2d3032201640cc802509f202fc045850d03d10126163804903f505be16f8280825705fc01640a9862a0e3c197407b887a04ec0c6816f042202a4262844080e701ec376812b00e505ee118827b0dd9019e0d8829d00cd05e60b285a682e70fec194824482db0c3c17a830c82d719642e441698166168a0a3c1470e0104ae11a866080cf019c09540b981720b720b3c6b9040d057e22f8567087d055e060860309721ad20a8c287049d047e08f82f68243)))) (q (q (ReplayFast.packedGroup 6 0xee4209805d01f900de00480e70abd007e004802903a6172c2ca8097047a055c04a80090b2a172c0ab817b0bb5005e00b8008802b002418e8365006e0422007c06501020542004c0b7005a059400f80b500120e4c00a85d10b2a011421e8481097e16042bd857d09be1504258804d047a03bc06e813506c2003c06c80730d7e048c34e8335026e0f0402181ec809b011400a843d001202d400f8481097e15f4258857b0a82160426f85750b2a17441c985d901de037409a8361001e19742b6815b01b201cc091813701520f0408e84d509ae123c283804d03b2029c1368214803f02cc0048015009e02d42e8859501de003c00f40578a46153a027c0b30af100ee321811b092a04b4069400980120fc40164009801202cc02785d9050600ec13580eb00d20adc03e403b82260024059804f0bb200b401d8179002a10f405a80a309ed013e004811f012e02cc00a8113087a02d41cd845b005a04cc15a810100ea13dc05d403b813e002601681390302013c08981330196015c01d802d020602d400a84830c3a160426f839b01ba15b42bd85410aea1384004855500da045a051c29f04d5027e07f801b04d502562ec85db0dc609ec34a4015802a02da030c08b011e02ac0634035812a0fa2019c091064602c41a74015819600cc09a80b506c20e4c06e801500c2044c24381330562150c2ab865b078e16042bd84cf0ac6084c107849d09be15040398123024a1af41c58335024e010c1fd82f30ab613d425081ab0c3600d408a4033805a0fc408c8015825600b40c08061016a02cc02785e501961aa429e854709a600540518102802b13841ae80dd00ae00ec0ae809f083e03d4019813f01be00542a780d7091e04ec0c480f6819700b405dc16102f1028e15881f0813f02cc2e5406182560182049c08b0215018603f8060811b0254087407f82c200b203cc091011a02c406240698582066a030c13300f202cc2f280b7023e035405a85950ba2169c03f802d00c20c4c20f86470d5203d41ae853d0a8e1384269815901be0fe435885ef0b161222030c0b50506024c14180cb0bb601fc1cd80dd0ba20d840308335034a01a4206808f011a0342034c28301220314063809f016202ec02a8053094608843604061884214f42a384e109be134c2b680db02e2153c09d860d00d208bc051806081ab050c2e5407f8106022403f85da819709e406a82c1056e128c04680b10195047e08f802c81ab00441844079826602d405985a70bca00b408380b70d0e0e6c03c8102816f010401640798886176415a807908c6176c2ba857b0022152405b8541027a178c13e80d4827b176c008808b0b2a17441b0815b01b211fc13e84ff037e164406381c30d59021604280c68273057430a411986d60462099c0290059024e2f1809301d5047e0b2810681d7087c075801b061d046e1c0837f0c85046604986d10211044604680c68213024404980fd0211042e00880c6817f0244058808d017e0d5a084c0930189032e008808b01950096008808b0909006e016812b016617940fc80250212042c08781110b4e05742e5801b059600a200dc389053e0a4c0a780c3027210f400d4111804a087c1b883ec821700940848017021e0a7c09580b3008205e40b885e50bbe182427b410986d6042c012c1f901660dfc088837f03f202cc25183e502120094049410985260f94084826f0619042607081cd02c6058405985a702ba172c08983e507120a7c08c4025804a042208cc0f5083e013c03780b3004a176c04482ef0a2213841ec8158822704ac05985e482230adc251410f86f2042e10f83ec821307340b1812b00520e240598100820b02cc2ed8273009d04062f285db009e10f403c40fd8122102c047808d000a0d3207cc08f011a128a077c3dd005901fe045801100fd03ae1b581da81d302ec02940ad815a0b22025c0ad0095038615d816881a711a410540cb88ee05aa063c47b02d5031623c816a818711f40b540bb85d205aa058c3d302d502ae175816a81430bc40b5409f87aa05aa04ac3d102d5024e1e6816a812310ac0b5408f88a605aa046c45102d5022e216816a810f10bc0b5408588aa05aa03fc27b0c0d0086010808480f70d7c05040238842008a03cc2730dd501d613281ba80e70d840884071863a0422035c365033901960d0864c80b7113402d406381661c3202fc375021d0176089835480b70e9438840578166165202ac2e102d5013e059859c807702cc2e84007805a00ec0038359020a015402b8149009e1c3202bc055000e0d6408284050816103c2088321063e07ac0d8825300ae07d433d84a280af102c20286e503620c7c18e80e9066e064410b803f0946086c00c404f8d6e0a940d8823304a60a64149845302f6052434283a901d208ec032842f08560254027803f00320f9423e4055800e0d642f1835f0abe1adc18e842b02121a641d480e703420a9433b835501d60f5c0a6403b86b208f43088072806f077c0db402783ee053200bc29d050606c410f83710b2618ec00281b7081e0a9a008c2e502d5002606e83170232050406c80cb0216048a003c0b300f200b40b8802d01661a1c05980110bb2001c2ef8361004e1c2413b854f06ba05ac004813b031a143c27184e909ca132c28985f3097a14dc2c480370ae6153c01685950ba2091c19581a900aa) (q (ReplayFast.packedGroup 5 0x4099806f04ee0304158843d0662118437482290aee138c25b858107fe08ac16b86a50ae6131c3258049015d009e0168133002a08c403a80dd04f606cc03b8009054a01f405b809503f202b40f081210081008e01480a48007000c07c401d80ba00da003c03500a5000e20580708003000c0b28001000700b40ae800702fe009c0038003008e00740488057006600ec2514007805a058c01380070bb2172c00185e50b3a04cc02a804d00460b2c0fc809e80ab0b3400885db02ce0bba011c003004e008c185821901f1013601380030122023c01dc055018d008e0018091018d000e095802d02c6172c0c3854f031a04ec03f859d000e1764001804d07b6008c01d85db05b21a8a001c5cb030e153c0c6813b00fe16742f280070bb2009c14780230bc6000c10f85db0d46186416684e30616144c17780e08047172c0c3854f031a04ec03f859d0bca10f420d80070bb217441ed84810076176c30c802309c613940cc85f30b1213ec159813109e501362f18027016a087c0358071094500ce03680cb069602c401980cf00b5011e00e804d008d015e00e836f015605dc048801d018e01e402a814a8007029c051800300b100de10f803707dd009e09585e500fe00b402b8041000e176408c85e3090e0e5c01385db044e09c40998243020d009e05380b50146190c05480650162009c0344057805a001c2ec85e50b9602fc2ed80070bb20aac24185cb0c2615d42c180b5014e190c0b883b900ad02fe2f285d10b2a1264083403b815202d4053803a815310c405a80a703860334054406d816a01b405f40cb814e00ca003c4d1000d01ce00b85e2800f1744003802d002a032c05380df00e60a9432240078166050c003400983460022071c2a70011016602c800880b7016c004400d801a002206fc6b7001103760bd800880cf019c00440db828e0022031c06300110366097800880bf017c00440d781e6002206ac10d0011034e07d800881a31bb400440cb8d32002200ec01d0011032614e8008814b0294004406b80d6002205dc149001102de3428008816b0c7400440ab81e20022054c5970011029e1b4800881471904004409f8b82002204bc6610011025634980088027004c004407d8752002203ac3f3001101ce36e8008807300e400440718ce60022036c3a5001101a619e800880cb038c004405d86e20022027c3ab001101361d88008808b0cfc0044043863e002201bc0ed001100a60728008803f06bc004401583620022003c02d020e1794077802d0052007c00480150bc6074c0048091000e0c742438037072e04d42a1857d09621a642af83690d6e01c41ef80c90342) (ReplayFast.packedGroup 4 0x1f406d8045010e0e141bf800d0056014401f80c3060a073a004c043002a03443638235012e0024022400b8506032400a80d30cd6003c2068235012e0254004830f0432002a004c37f0189001e00080ef000a07040018283005a05840098359002e032400a800700120a7c16085e3077a00641cb80208013000400180ef000a0704141802d02c2004c1ac801501a6003c207806700e6035409a8632800b00040018283002e032400a823100ea0374071829f000a001c01681b300ee0024011817900e60ef41af80d50032008621981350a69006606b84a2800f12042f14005850608c407180c9004a004404581110009000e05981810bca00b40018133000e16742ec85db06821a1a003c00100fe00b40018649026616742d385db0d0e000413a80c10ba2165400a82b101ea02240ab8007090e178c02e81710a9e04ec0ac84e9097a14dc04e802f0032083410d82fd01f20b3406380c3080a0f9405d40078002022407a81710a9e19b409d863c80071794016815d005a009c03f859d0b96169c010848709060fc4045805d00c2018c0c880070142000c0634021800204cc2ec806f04ee03d420f80c10ba2165412b8029066208a4271854b096e14cc09f85730d66026405e85f7017214ac294852d09f2123c01084ab037e0c6c09483488053))) (q (ReplayFast.packedGroup 3 0x153c04980c30886102c20680f9077209a402f801f0106169c06a815d06be118c2e5857501ea099a004c001026600b40028003000e07342ce806f0ba216541f8800b0c9207042ed810500120bbc11385a70a221464270849f001a12242c5815d0b96000407a80890136056401886b0801b17ec0814009800603fc00d8008800f00b40038041000201ec1ee4007800a00b42ec800302660fc400580070201002e02e821f07de006c0b780628013000c10f801d0266023407f8039009e012c185803d01d1001e1c480d8800b0004001801501920a0c00281c1005a0584003800b058203e425180430012020403b824b054a) (q (ReplayFast.packedGroup 1 0x1401681cd0b3a05c42a780030c92176c177851102c213842d3815d0b9603d4257400380020024002802d000e04cc00181cd056a09f4008808b010a) (ReplayFast.packedGroup 0 0x12b016617940c080010266)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398499 : (runProg 5 (evenMask 217) (s2398499,get4 s2398499 0) p2398499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h32 h58 h60 h92 h94 h96 h100 h122 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u95 := (R u96 (R u94 (R u92 Z1633 92) 94) 96)
  have u88 := (R u96 (R u94 (R u92 Z1643 92) 94) 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398499 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u7 Z1973 7) 37),(R (R u57 Z2929 57) u58 58),(R (R u1 Z18 1) u5 5)⟩,⟨Z486,(R u100 Z2258 100),Z3266,Z486⟩,⟨Z964,Z2460,Z3661,Z964⟩,⟨(R u96 (R u94 Z1540 94) 96),(R u101 Z2732 101),Z3879,(R u96 (R u94 Z1540 94) 96)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u100 Z2055 100),(R u57 Z3015 57),(R u7 (R u1 Z99 1) 7)⟩,⟨Z602,Z2330,Z3353,Z602⟩,⟨Z1076,(R u121 Z2523 121),Z3721,Z1076⟩,⟨(R u101 (R u65 Z1703 65) 101),Z2780,(R Z3962 u26 26),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z261,(R Z2138 u58 58),(R u57 Z3111 57),Z261⟩,⟨Z771,Z2366,Z3443,Z771⟩,⟨(R u57 Z1253 57),(R Z2593 u122 122),Z3778,(R u57 Z1253 57)⟩,⟨(R Z1788 u36 36),Z2815,(R Z4029 u26 26),(R Z1788 u36 36)⟩⟩,⟨⟨Z410,Z2195,(R (R Z3181 u30 30) u58 58),Z410⟩,⟨Z897,Z2411,Z3572,Z897⟩,⟨(R u96 (R u92 Z1431 92) 96),Z2660,Z3826,(R u96 (R u92 Z1431 92) 96)⟩,⟨(R u101 Z1901 101),Z2883,(R Z4159 u60 60),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 (R u71 Z1999 71) 101),(R u121 Z2938 121),(R u65 Z32 65)⟩,⟨Z503,(R u100 Z2266 100),(R (R Z3289 u32 32) u60 60),Z503⟩,⟨Z974,(R (R Z2484 u80 80) u128 128),Z3670,Z974⟩,⟨Z1564,Z2753,Z3883,Z1564⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2070 57),(R u121 Z3029 121),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z621 u5 5),Z2340,Z3385,(R Z621 u5 5)⟩,⟨(R u7 Z1149 7),Z2544,Z3752,(R u7 Z1149 7)⟩,⟨Z1732,Z2790,(R Z3999 u26 26),Z1732⟩⟩,⟨⟨Z293,Z2145,(R u57 Z3118 57),Z293⟩,⟨(R u1 Z827 1),Z2379,Z3469,(R u1 Z827 1)⟩,⟨(R u121 Z1271 121),Z2620,Z3784,(R u121 Z1271 121)⟩,⟨(R u100 Z1846 100),Z2832,(R Z4033 u26 26),(R u100 Z1846 100)⟩⟩,⟨⟨Z441,Z2219,Z3211,Z441⟩,⟨Z910,Z2418,Z3578,Z910⟩,⟨(R u96 (R u92 Z1439 92) 96),(R u100 Z2676 100),Z3835,(R u96 (R u92 Z1439 92) 96)⟩,⟨(R u37 Z1907 37),(R (R Z2907 u88 88) u128 128),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2026,(R u121 Z2943 121),(R u1 Z44 1)⟩,⟨Z535,Z2299,Z3322,Z535⟩,⟨(R Z994 u28 28),Z2488,Z3707,(R Z994 u28 28)⟩,⟨Z1569,Z2764,Z3914,Z1569⟩⟩,⟨⟨Z155,(R u121 Z2093 121),(R u121 Z3039 121),Z155⟩,⟨(R Z678 u30 30),Z2345,Z3401,(R Z678 u30 30)⟩,⟨Z1189,(R Z2565 u58 58),Z3758,Z1189⟩,⟨(R u100 Z1752 100),Z2796,(R Z4020 u26 26),(R u100 Z1752 100)⟩⟩,⟨⟨(R u71 Z321 71),(R Z2167 u122 122),(R u121 Z3142 121),(R u71 Z321 71)⟩,⟨(R u65 Z851 65),Z2385,Z3512,(R u65 Z851 65)⟩,⟨Z1358,Z2643,Z3793,Z1358⟩,⟨(R u100 Z1867 100),Z2841,(R Z4097 u60 60),(R u100 Z1867 100)⟩⟩,⟨⟨Z455,Z2224,Z3233,Z455⟩,⟨Z921,Z2427,Z3613,Z921⟩,⟨(R u96 (R u94 Z1527 94) 96),(R u100 Z2685 100),Z3866,(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u101 Z1933 101),(R u57 Z2920 57),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u100 Z2048 100),(R u57 Z3011 57),(R u65 Z69 65)⟩,⟨(R Z569 u28 28),(R u101 Z2311 101),Z3333,(R Z569 u28 28)⟩,⟨Z1028,(R u57 Z2499 57),Z3715,Z1028⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2770,(R Z3942 u26 26),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z2106 121),(R (R Z3099 u122 122) u128 128),(R u100 Z183 100)⟩,⟨(R u7 Z723 7),Z2358,Z3434,(R u7 Z723 7)⟩,⟨Z1235,(R Z2588 u122 122),Z3763,Z1235⟩,⟨Z1758,Z2806,(R Z4025 u26 26),Z1758⟩⟩,⟨⟨(R u7 Z341 7),Z2175,(R u121 Z3150 121),(R u7 Z341 7)⟩,⟨Z868,Z2394,Z3525,Z868⟩,⟨(R Z1365 u28 28),Z2647,Z3820,(R Z1365 u28 28)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z2858,(R Z4137 u60 60),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z481,Z2250,(R (R Z3259 u95 95) u128 128),Z481⟩,⟨Z935,Z2450,Z3642,Z935⟩,⟨(R u94 Z1531 94),(R u100 Z2692 100),Z3875,(R u94 Z1531 94)⟩,⟨(R u101 Z1939 101),(R u57 Z2925 57),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u37 (R u7 Z1974 7) 37),(R u121 Z2935 121),(R u65 Z22 65)⟩,⟨Z493,(R u100 Z2260 100),Z3267,Z493⟩,⟨Z968,Z2461,Z3663,Z968⟩,⟨(R u96 (R u94 Z1541 94) 96),(R u101 Z2734 101),Z3880,(R u96 (R u94 Z1541 94) 96)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u100 Z2056 100),(R u121 Z3026 121),(R u7 (R u1 Z100 1) 7)⟩,⟨Z605,Z2332,Z3372,Z605⟩,⟨(R Z1098 u30 30),(R u121 Z2525 121),Z3722,(R Z1098 u30 30)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z2783,(R Z3977 u60 60),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z264,(R Z2140 u58 58),(R u57 Z3112 57),Z264⟩,⟨Z776,Z2369,Z3446,Z776⟩,⟨(R u121 Z1265 121),Z2594,Z3780,(R u121 Z1265 121)⟩,⟨(R u100 Z1799 100),Z2817,(R Z4030 u26 26),(R u100 Z1799 100)⟩⟩,⟨⟨(R u65 Z415 65),Z2196,(R (R Z3183 u30 30) u58 58),(R u65 Z415 65)⟩,⟨Z899,Z2412,Z3574,Z899⟩,⟨(R u96 (R u92 Z1432 92) 96),(R (R Z2668 u36 36) u60 60),Z3827,(R u96 (R u92 Z1432 92) 96)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z2885,(R Z4162 u60 60),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121),(R u65 Z33 65)⟩,⟨Z509,(R u100 Z2267 100),Z3318,Z509⟩,⟨Z977,(R (R Z2485 u80 80) u128 128),Z3689,Z977⟩,⟨Z1565,Z2754,Z3888,Z1565⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2074 57),(R u121 Z3036 121),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z625 u5 5),Z2341,Z3386,(R Z625 u5 5)⟩,⟨(R u71 Z1167 71),Z2553,Z3753,(R u71 Z1167 71)⟩,⟨(R Z1734 u36 36),Z2791,(R Z4014 u60 60),(R Z1734 u36 36)⟩⟩,⟨⟨(R Z298 u69 69),Z2150,(R u121 Z3132 121),(R Z298 u69 69)⟩,⟨Z833,Z2380,Z3477,Z833⟩,⟨Z1282,Z2630,Z3786,Z1282⟩,⟨(R u100 Z1849 100),Z2833,(R Z4047 u60 60),(R u100 Z1849 100)⟩⟩,⟨⟨Z444,Z2220,Z3220,Z444⟩,⟨Z911,Z2420,Z3579,Z911⟩,⟨(R Z1469 u30 30),(R u100 Z2679 100),Z3841,(R Z1469 u30 30)⟩,⟨(R u37 Z1910 37),(R Z2908 u88 88),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2031,(R (R u121 Z2945 121) u122 122),(R u65 Z63 65)⟩,⟨Z540,(R u101 Z2304 101),Z3323,Z540⟩,⟨(R Z995 u28 28),(R u57 Z2490 57),Z3708,(R Z995 u28 28)⟩,⟨Z1571,Z2766,Z3920,Z1571⟩⟩,⟨⟨Z158,(R u121 Z2096 121),(R u121 Z3040 121),Z158⟩,⟨(R u7 Z713 7),Z2346,Z3410,(R u7 Z713 7)⟩,⟨Z1194,(R Z2566 u58 58),Z3759,Z1194⟩,⟨(R u100 Z1753 100),Z2798,(R Z4021 u26 26),(R u100 Z1753 100)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z2168 u122 122),(R u121 Z3143 121),(R u71 (R Z333 u69 69) 71)⟩,⟨Z859,Z2388,Z3515,Z859⟩,⟨(R Z1362 u28 28),Z2644,Z3794,(R Z1362 u28 28)⟩,⟨(R u100 Z1868 100),Z2843,(R Z4098 u60 60),(R u100 Z1868 100)⟩⟩,⟨⟨Z470,Z2227,Z3234,Z470⟩,⟨Z922,Z2432,Z3620,Z922⟩,⟨(R u96 (R u94 Z1528 94) 96),(R u100 Z2687 100),Z3868,(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u101 Z1934 101),(R u57 Z2922 57),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u100 Z2049 100),(R u57 Z3012 57),(R u65 Z70 65)⟩,⟨(R Z570 u28 28),(R u101 Z2313 101),Z3335,(R Z570 u28 28)⟩,⟨Z1032,(R u57 Z2503 57),Z3716,Z1032⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2771,Z3944,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u100 Z185 100),(R u121 Z2109 121),Z3105,(R u100 Z185 100)⟩,⟨(R u71 Z749 71),Z2359,Z3436,(R u71 Z749 71)⟩,⟨(R u57 Z1248 57),(R Z2589 u122 122),Z3764,(R u57 Z1248 57)⟩,⟨Z1763,Z2808,(R Z4026 u26 26),Z1763⟩⟩,⟨⟨(R u7 Z343 7),Z2191,Z3158,(R u7 Z343 7)⟩,⟨Z876,Z2401,Z3527,Z876⟩,⟨(R Z1366 u28 28),Z2648,Z3821,(R Z1366 u28 28)⟩,⟨(R u101 Z1890 101),Z2859,(R Z4144 u60 60),(R u101 Z1890 101)⟩⟩,⟨⟨Z482,(R u100 Z2251 100),(R (R Z3260 u95 95) u128 128),Z482⟩,⟨Z956,Z2456,Z3644,Z956⟩,⟨(R u96 (R u94 Z1537 94) 96),Z2700,Z3876,(R u96 (R u94 Z1537 94) 96)⟩,⟨Z1957,(R u57 Z2926 57),Z1957,Z1957⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 (R u71 Z1988 71) 101),(R u121 Z2936 121),(R u65 Z23 65)⟩,⟨Z496,(R u100 Z2263 100),Z3272,Z496⟩,⟨Z970,Z2463,Z3665,Z970⟩,⟨(R u96 (R u94 Z1542 94) 96),(R u101 Z2736 101),Z3881,(R u96 (R u94 Z1542 94) 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z2064,(R u121 Z3027 121),(R u7 (R u1 Z101 1) 7)⟩,⟨Z609,Z2335,Z3382,Z609⟩,⟨(R Z1102 u30 30),(R u121 Z2529 121),Z3724,(R Z1102 u30 30)⟩,⟨Z1712,Z2784,(R Z3981 u26 26),Z1712⟩⟩,⟨⟨Z267,(R Z2141 u58 58),(R u57 Z3116 57),Z267⟩,⟨(R Z782 u32 32),Z2372,Z3449,(R Z782 u32 32)⟩,⟨(R u121 Z1268 121),Z2616,Z3782,(R u121 Z1268 121)⟩,⟨Z1817,Z2824,(R (R Z4031 u26 26) u60 60),Z1817⟩⟩,⟨⟨Z436,Z2217,(R (R Z3184 u30 30) u58 58),Z436⟩,⟨Z905,Z2414,Z3575,Z905⟩,⟨(R u96 (R u92 Z1433 92) 96),Z2674,Z3829,(R u96 (R u92 Z1433 92) 96)⟩,⟨Z1905,Z2888,(R Z4165 u60 60),Z1905⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2011,(R u121 Z2940 121),(R (R u65 Z34 65) u69 69)⟩,⟨Z526,(R u100 Z2269 100),Z3319,Z526⟩,⟨Z980,(R (R Z2486 u80 80) u128 128),Z3691,Z980⟩,⟨Z1566,Z2758,(R Z3903 u26 26),Z1566⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2076 57),(R u121 Z3037 121),(R u71 (R u65 Z127 65) 71)⟩,⟨Z652,Z2342,Z3388,Z652⟩,⟨(R u71 Z1174 71),(R Z2562 u58 58),Z3754,(R u71 Z1174 71)⟩,⟨(R u100 Z1749 100),Z2792,(R Z4017 u26 26),(R u100 Z1749 100)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z2164 u122 122),(R u121 Z3136 121),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u65 Z840 65),Z2382,Z3508,(R u65 Z840 65)⟩,⟨Z1352,Z2641,Z3787,Z1352⟩,⟨(R u100 Z1865 100),Z2837,Z4057,(R u100 Z1865 100)⟩⟩,⟨⟨Z451,Z2221,Z3231,Z451⟩,⟨Z917,Z2421,Z3589,Z917⟩,⟨(R Z1470 u30 30),(R u100 Z2681 100),Z3854,(R Z1470 u30 30)⟩,⟨(R u37 Z1912 37),(R (R Z2910 u88 88) u128 128),(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2033 u36 36),Z2999,(R u65 Z64 65)⟩,⟨Z544,(R u101 Z2307 101),Z3327,Z544⟩,⟨(R Z996 u28 28),(R u57 Z2493 57),Z3710,(R Z996 u28 28)⟩,⟨Z1572,Z2767,(R Z3933 u60 60),Z1572⟩⟩,⟨⟨(R Z163 u36 36),(R u121 Z2100 121),Z3050,(R Z163 u36 36)⟩,⟨(R u7 Z720 7),Z2348,Z3432,(R u7 Z720 7)⟩,⟨Z1195,(R Z2567 u58 58),Z3760,Z1195⟩,⟨(R u100 Z1754 100),Z2803,(R Z4023 u26 26),(R u100 Z1754 100)⟩⟩,⟨⟨(R u7 Z338 7),(R Z2169 u122 122),(R u121 Z3144 121),(R u7 Z338 7)⟩,⟨Z864,Z2389,Z3521,Z864⟩,⟨(R Z1363 u28 28),Z2645,Z3795,(R Z1363 u28 28)⟩,⟨(R u100 Z1869 100),Z2850,(R Z4126 u60 60),(R u100 Z1869 100)⟩⟩,⟨⟨Z473,Z2230,Z3251,Z473⟩,⟨Z926,Z2434,Z3635,Z926⟩,⟨(R u96 (R u94 Z1529 94) 96),(R u100 Z2689 100),Z3873,(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u101 Z1936 101),(R u57 Z2923 57),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2051,(R u57 Z3013 57),(R u65 Z71 65)⟩,⟨(R Z571 u28 28),(R u101 Z2316 101),Z3337,(R Z571 u28 28)⟩,⟨(R Z1049 u5 5),(R u121 Z2516 121),Z3718,(R Z1049 u5 5)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2772,(R Z3957 u60 60),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u100 Z186 100),Z2117,(R u57 Z3106 57),(R u100 Z186 100)⟩,⟨Z759,Z2361,Z3437,Z759⟩,⟨(R u57 Z1250 57),(R Z2591 u122 122),Z3775,(R u57 Z1250 57)⟩,⟨Z1765,Z2811,(R Z4027 u26 26),Z1765⟩⟩,⟨⟨(R u71 Z367 71),Z2193,(R Z3179 u58 58),(R u71 Z367 71)⟩,⟨Z877,Z2408,Z3531,Z877⟩,⟨(R u96 (R u92 Z1421 92) 96),Z2651,Z3823,(R u96 (R u92 Z1421 92) 96)⟩,⟨(R u101 Z1891 101),Z2880,(R Z4150 u60 60),(R u101 Z1891 101)⟩⟩,⟨⟨Z484,(R u100 Z2254 100),(R (R Z3261 u95 95) u128 128),Z484⟩,⟨Z958,Z2457,Z3645,Z958⟩,⟨(R u96 (R u94 Z1538 94) 96),Z2722,Z3877,(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u101 (R u71 Z1997 71) 101),(R u121 Z2937 121),(R u65 Z31 65)⟩,⟨Z499,(R u100 Z2264 100),Z3278,Z499⟩,⟨Z973,(R Z2482 u128 128),Z3668,Z973⟩,⟨(R u94 Z1544 94),Z2748,Z3882,(R u94 Z1544 94)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2067 57),(R u121 Z3028 121),(R u71 (R u65 Z115 65) 71)⟩,⟨Z612,Z2339,Z3384,Z612⟩,⟨(R u7 Z1145 7),Z2541,Z3733,(R u7 Z1145 7)⟩,⟨Z1729,Z2786,(R Z3996 u60 60),Z1729⟩⟩,⟨⟨(R Z269 u5 5),(R Z2143 u58 58),(R u57 Z3117 57),(R Z269 u5 5)⟩,⟨Z811,Z2373,Z3458,Z811⟩,⟨(R u121 Z1270 121),Z2618,Z3783,(R u121 Z1270 121)⟩,⟨(R u100 Z1845 100),Z2829,(R Z4032 u26 26),(R u100 Z1845 100)⟩⟩,⟨⟨Z440,Z2218,(R (R Z3205 u122 122) u128 128),Z440⟩,⟨Z908,Z2415,Z3577,Z908⟩,⟨(R u96 (R u92 Z1438 92) 96),Z2675,Z3830,(R u96 (R u92 Z1438 92) 96)⟩,⟨(R u37 Z1906 37),(R Z2906 u128 128),(R Z4166 u60 60),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2025,(R u121 Z2942 121),(R u1 Z42 1)⟩,⟨Z529,Z2276,Z3321,Z529⟩,⟨(R Z992 u28 28),(R (R Z2487 u80 80) u128 128),Z3694,(R Z992 u28 28)⟩,⟨Z1568,Z2760,(R Z3904 u26 26),Z1568⟩⟩,⟨⟨Z141,(R u57 Z2080 57),(R u121 Z3038 121),Z141⟩,⟨(R Z675 u30 30),Z2343,Z3390,(R Z675 u30 30)⟩,⟨Z1183,(R Z2563 u58 58),Z3756,Z1183⟩,⟨(R u100 Z1750 100),Z2795,(R Z4018 u26 26),(R u100 Z1750 100)⟩⟩,⟨⟨(R u71 Z320 71),(R Z2166 u122 122),(R u121 Z3137 121),(R u71 Z320 71)⟩,⟨(R u65 Z849 65),Z2383,Z3509,(R u65 Z849 65)⟩,⟨Z1353,Z2642,Z3789,Z1353⟩,⟨(R u100 Z1866 100),Z2839,(R Z4062 u60 60),(R u100 Z1866 100)⟩⟩,⟨⟨Z453,Z2223,Z3232,Z453⟩,⟨Z919,Z2424,Z3591,Z919⟩,⟨Z1473,(R u100 Z2683 100),Z3861,Z1473⟩,⟨(R u37 Z1913 37),(R (R Z2911 u88 88) u128 128),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2034 u36 36),(R u57 Z3010 57),(R u65 Z65 65)⟩,⟨Z546,(R u101 Z2310 101),Z3328,Z546⟩,⟨Z1025,(R u57 Z2497 57),Z3713,Z1025⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2768,(R Z3934 u60 60),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z2102 121),(R u92 Z3098 92),(R u100 Z180 100)⟩,⟨(R u7 Z722 7),Z2356,Z3433,(R u7 Z722 7)⟩,⟨Z1201,Z2574,Z3762,Z1201⟩,⟨Z1755,Z2804,(R Z4024 u26 26),Z1755⟩⟩,⟨⟨(R u7 Z339 7),Z2170,(R u121 Z3149 121),(R u7 Z339 7)⟩,⟨Z865,Z2392,Z3524,Z865⟩,⟨(R Z1364 u28 28),Z2646,Z3801,(R Z1364 u28 28)⟩,⟨(R u100 Z1870 100),Z2856,(R Z4127 u60 60),(R u100 Z1870 100)⟩⟩,⟨⟨Z476,Z2236,(R Z3258 u128 128),Z476⟩,⟨Z932,Z2435,Z3641,Z932⟩,⟨(R u96 (R u94 Z1530 94) 96),(R u100 Z2690 100),Z3874,(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u101 Z1937 101),(R u57 Z2924 57),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u100 Z2054 100),(R u57 Z3014 57),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z572 u28 28),Z2329,Z3339,(R Z572 u28 28)⟩,⟨Z1058,(R u121 Z2519 121),Z3719,Z1058⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2773,Z3961,(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z188,Z2124,(R u57 Z3110 57),Z188⟩,⟨Z765,Z2362,Z3439,Z765⟩,⟨(R u57 Z1251 57),(R Z2592 u122 122),Z3776,(R u57 Z1251 57)⟩,⟨(R Z1787 u36 36),Z2813,(R Z4028 u26 26),(R Z1787 u36 36)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z2194,(R (R Z3180 u30 30) u58 58),(R (R Z386 u80 80) u88 88)⟩,⟨Z880,Z2409,Z3534,Z880⟩,⟨(R u96 (R u92 Z1427 92) 96),Z2654,Z3825,(R u96 (R u92 Z1427 92) 96)⟩,⟨(R u101 Z1892 101),Z2881,(R Z4155 u60 60),(R u101 Z1892 101)⟩⟩,⟨⟨Z485,(R u100 Z2257 100),(R (R Z3262 u95 95) u128 128),Z485⟩,⟨Z961,Z2458,Z3651,Z961⟩,⟨(R u96 (R u94 Z1539 94) 96),(R u101 Z2729 101),Z3878,(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2398499 ok2398499)
