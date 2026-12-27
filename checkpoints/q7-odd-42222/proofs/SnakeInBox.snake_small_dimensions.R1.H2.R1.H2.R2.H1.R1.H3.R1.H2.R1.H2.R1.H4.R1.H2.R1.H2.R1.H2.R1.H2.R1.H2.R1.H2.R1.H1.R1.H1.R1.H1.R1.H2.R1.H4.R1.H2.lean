import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (lf 123708011454621) (lf 35738356211759) (lf 57731273498697)) (node (node (lf 95117487743109) (lf 102265050841116) (lf 95117487743109) (lf 95117487743109)) (lf 127005338443943) (lf 8412634141899923931268) (lf 1657385143260282928)) (node (node (lf 86321931657363) (lf 12214460470) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 1712335) (lf 3211529)) (node (node (lf 102815008776339) (lf 16913129596) (lf 102815008776339) (lf 102815008776339)) (lf 11437512784544503578646) (lf 139103053766869) (lf 3211583))) (node (node (node (lf 1409359877) (lf 12214255623) (lf 1409359877) (lf 1409359877)) (lf 93469629776035) (lf 140200551866543) (lf 7047028777)) (node (node (lf 1187975) (lf 102265856147496) (lf 1187975) (lf 1187975)) (lf 10920940892388331929608) (lf 57729796874309) (lf 1876181)) (node (node (lf 1237015) (lf 117660227125306) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 51132995624981) (lf 3227927)) (node (node (lf 121506840682651) (lf 138553498501216) (lf 121506840682651) (lf 121506840682651)) (lf 101717107875993) (lf 9298167940976408625308) (lf 3244363))) (node (node (node (lf 1105927) (lf 14362402902) (lf 1105927) (lf 1105927)) (lf 88255274378863047984037892) (lf 106115691389089) (lf 59930565189677)) (node (node (lf 10805715085) (lf 102266124582956) (lf 10805715085) (lf 10805715085)) (lf 1400875) (lf 876623) (lf 2072701)) (node (node (lf 7896026205551422750854) (lf 138551351017536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362477585) (lf 794711) (lf 3326245)) (node (lf 4228112411) (lf 104466222637226) (lf 7181492323) (lf 3375461))) (node (node (node (lf 92918464454789) (lf 10201096216) (lf 92918464454789) (lf 92918464454789)) (lf 125906229436549) (lf 55531042054213) (lf 1957999)) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (lf 11068532859376786243596) (lf 7315497029) (lf 17114710206)) (node (node (lf 828750302635278484) (lf 13422420040) (lf 828750302635278484) (lf 828750302635278484)) (lf 3691405347) (lf 14832853147) (lf 3522861)) (node (lf 35736342700049) (lf 106115557138589) (lf 130307766132933) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (lf 123708011454609) (lf 106115691405495) (lf 7047274569)) (node (node (lf 112710479093893) (lf 109961632350236) (lf 112710479093893) (lf 112710479093893)) (lf 127005875298467) (lf 56630687899719) (lf 974947)) (node (node (lf 117108525670547) (lf 123157516910646) (lf 117108525670547) (lf 117108525670547)) (lf 4228243499) (lf 5436448841) (lf 3244301)) (node (node (lf 981886983952621714) (lf 123159530176596) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642742935) (lf 139103322218709) (lf 3408193))) (node (node (node (lf 2483134469) (lf 12885426183) (lf 2483134469) (lf 2483134469)) (lf 29140078338083) (lf 7084410014100092207262) (lf 128108474212521)) (node (node (lf 1433735) (lf 109962437656616) (lf 1433735) (lf 1433735)) (lf 128104447402149) (lf 114912455614661) (lf 974951)) (node (node (lf 47832446984211) (lf 138550948364346) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622125) (lf 121510330671253) (lf 3522841)) (node (node (lf 121506572181645) (lf 17047519332) (lf 121506572181645) (lf 121506572181645)) (lf 106115288604825) (lf 53332555735073) (lf 3178833))) (node (node (node (lf 581639) (lf 15301927012) (lf 581639) (lf 581639)) (lf 125905424130211) (lf 869299194305052832) (lf 7315693613)) (node (node (lf 14026940553) (lf 109962706092076) (lf 14026940553) (lf 14026940553)) (lf 96218878664867) (lf 1695949) (lf 208915598884956)) (node (node (lf 18143619768329) (lf 14227767363) (lf 18143619768329) (lf 18143619768329)) (lf 106114751766697) (lf 794709) (lf 3326247)) (node (lf 12819112095) (lf 104466155389082) (lf 59930430972003) (lf 3539301))) (node (node (node (lf 110512261111941) (lf 13892780056) (lf 110512261111941) (lf 110512261111941)) (lf 30239321546787) (lf 97926090784102505085681668) (lf 13503516619794991923246)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 103915460059301) (lf 14832771277) (lf 3252619)) (node (node (lf 1269787) (lf 123158724870216) (lf 1269787) (lf 1269787)) (lf 29140480991253) (lf 68725718605909) (lf 3473717)) (node (lf 87046201075363972919787536) (lf 139101174472861) (lf 108203214782563847118798918) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 10469212167) (lf 1204359) (lf 1204359)) (lf 2617548835) (lf 106115691372719) (lf 7047258185)) (node (node (lf 918828892453707908) (lf 123155772080156) (lf 918828892453707908) (lf 918828892453707908)) (lf 8486322024707362447494) (lf 8486430125394151096454) (lf 1007667)) (node (node (lf 99516071190661) (lf 17047142454) (lf 99516071190661) (lf 99516071190661)) (lf 11879702699) (lf 101553310987325458780586000) (lf 3244303)) (node (node (lf 51129237069845) (lf 17047388244) (lf 51129237069845) (lf 51129237069845)) (lf 101167352037526) (lf 139103322218653) (lf 3547567))) (node (node (node (lf 10000343173) (lf 1597575) (lf 10000343173) (lf 10000343173)) (lf 55528357437477) (lf 175926223028272) (lf 7315742819)) (node (node (lf 1140957193) (lf 117659019165736) (lf 1140957193) (lf 1140957193)) (lf 97318121808009) (lf 1044949476249747652) (lf 7986798647)) (node (node (lf 100615582834835) (lf 109964048269376) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605737) (lf 47834326425623) (lf 3522845)) (node (lf 8117414157133615939732) (lf 864792845361676440) (lf 123709823778976) (lf 3342675))) (node (node (node (lf 1630343) (lf 2080903) (lf 1630343) (lf 1630343)) (lf 99517413531813) (lf 565315) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 123156845821996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102266259734699) (lf 1794243) (lf 16980484285)) (node (node (lf 2214797321) (lf 15033172035) (lf 2214797321) (lf 2214797321)) (lf 797232803100295312) (lf 696345) (lf 3457321)) (node (lf 855771900802187414) (lf 139101174472891) (lf 59930430971973) (lf 3211631))) (node (node (node (lf 110512261243017) (lf 125354526933016) (lf 110512261243017) (lf 110512261243017)) (lf 56628540203047) (lf 125908377215173) (lf 139654017433774)) (node (node (lf 29139004497941) (lf 126455917625396) (lf 29139004497941) (lf 29139004497941)) (lf 6936768500368374268044) (lf 13758931085) (lf 3326211)) (node (node (lf 10404368998033204142098) (lf 17047289928) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387137825643986964) (lf 68725987057693) (lf 3408183)) (node (lf 106113677910169) (lf 139100905906333) (lf 130857454854342) (lf 3424633)))) (node (node (node (node (lf 1597603) (lf 11543085063) (lf 1597603) (lf 1597603)) (lf 6644129827) (lf 140200686117023) (lf 57731139051561)) (node (node (lf 385055) (lf 17046929436) (lf 385055) (lf 385055)) (lf 57727649128487) (lf 4899528773) (lf 13651140118577370775602)) (node (node (lf 117108525670533) (lf 109963645616186) (lf 117108525670533) (lf 117108525670533)) (lf 11745452199) (lf 1008921229322190992) (lf 3178773)) (node (node (lf 10478164982626875817996) (lf 138552827412566) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 101717107974313) (lf 139103053652125) (lf 3227975))) (node (node (node (lf 11074183301) (lf 1695879) (lf 11074183301) (lf 11074183301)) (lf 29140078338053) (lf 175926222913568) (lf 7315742821)) (node (node (lf 3288473609) (lf 138549740404776) (lf 3288473609) (lf 3288473609)) (lf 8560081976655523119240) (lf 1044949476249747592) (lf 8389615707)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 3288702993) (lf 14430027926) (lf 3277089)) (node (lf 2214846491) (lf 11585104751532957843482) (lf 123709823778976) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 98966247473176) (lf 40134926082057) (lf 40134926082057)) (lf 125905424130181) (lf 1614019) (lf 130307497500845)) (node (node (lf 3422724115) (lf 100067638165556) (lf 3422724115) (lf 3422724115)) (lf 59926403964965) (lf 6241787981) (lf 17114710206)) (node (node (lf 88520954929289) (lf 16912449603) (lf 88520954929289) (lf 88520954929289)) (lf 3959857203) (lf 1794139) (lf 3326251)) (node (lf 53330676293663) (lf 103916399599773) (lf 13134568226422340206628) (lf 3342703))) (node (node (node (lf 24740957888517) (lf 92369446043676) (lf 24740957888517) (lf 24740957888517)) (lf 96218610196643) (lf 117111747289221) (lf 7315726385)) (node (node (lf 46732801187861) (lf 105565330604086) (lf 46732801187861) (lf 46732801187861)) (lf 8707709974640019669132) (lf 8707854109071898083468) (lf 3482023)) (node (node (lf 120407194837147) (lf 15033172047) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 105180088500219139439820828) (lf 3359035)) (node (lf 106113677893785) (lf 1564735) (lf 130857387475110) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (lf 106113677861009) (lf 35738356211743) (lf 57731273498665)) (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (lf 127005875314855) (lf 8412670170696942895236) (lf 1657385142991847472)) (node (node (lf 99516071190675) (lf 13893025846) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 1695943) (lf 3227913)) (node (node (lf 120409073868947) (lf 2080847) (lf 120409073868947) (lf 120409073868947)) (lf 11437512780695877238806) (lf 121510733455517) (lf 3277119))) (node (node (node (lf 2483101701) (lf 12214919222) (lf 2483101701) (lf 2483101701)) (lf 1351717) (lf 140200551866527) (lf 128108608659657)) (node (node (lf 1302673) (lf 105564391079976) (lf 1302673) (lf 1302673)) (lf 10920940892388331913224) (lf 44535120437257) (lf 1876149)) (node (node (lf 30238247673875) (lf 123157785346106) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 6241820741) (lf 3277079)) (node (node (lf 121506572230805) (lf 17047486560) (lf 121506572230805) (lf 121506572230805)) (lf 106115288703145) (lf 1843297) (lf 3260747))) (node (node (node (lf 73735) (lf 15033171975) (lf 73735) (lf 73735)) (lf 88255274414894044026257412) (lf 7121298999747529801888) (lf 68726792478765)) (node (node (lf 14026940557) (lf 105564659515436) (lf 14026940557) (lf 14026940557)) (lf 58827831894059) (lf 745539) (lf 68727732019293)) (node (node (lf 1253401) (lf 17047224384) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 712777) (lf 3211559)) (node (lf 4228112407) (lf 104466222637210) (lf 6913024035) (lf 3391845))) (node (node (node (lf 110510650499205) (lf 13087473688) (lf 110510650499205) (lf 110510650499205)) (lf 8412490009117514285188) (lf 55530236715013) (lf 7449960551)) (node (node (lf 10403094675) (lf 109963242962996) (lf 10403094675) (lf 10403094675)) (lf 97318390292645) (lf 5167947789) (lf 3162371)) (node (node (lf 828746454143238280) (lf 13893173320) (lf 828746454143238280) (lf 828746454143238280)) (lf 3691405331) (lf 14765744282) (lf 3375413)) (node (lf 53330676293657) (lf 139101174472885) (lf 1062977070777794724) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (lf 7084274890716363292816) (lf 106115691405487) (lf 7047274537)) (node (node (lf 112711552835717) (lf 13892812828) (lf 112711552835717) (lf 112711552835717)) (lf 127005875364007) (lf 98530627489893313900199942) (lf 974899)) (node (node (lf 86321931657349) (lf 125356540198966) (lf 86321931657349) (lf 86321931657349)) (lf 4228243495) (lf 6510223437) (lf 3326221)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (lf 855785096552431766) (lf 123709890928797) (lf 3440961))) (node (node (node (lf 2483200005) (lf 12886007872) (lf 2483200005) (lf 2483200005)) (lf 55528357404707) (lf 9371810785588751483038) (lf 128108541542600)) (node (node (lf 1433759) (lf 11274936360) (lf 1433759) (lf 1433759)) (lf 101716705222823) (lf 114912455614601) (lf 974935)) (node (node (lf 47832447049751) (lf 17047175226) (lf 47832447049751) (lf 47832447049751)) (lf 35737416622121) (lf 120960574849172) (lf 3244315)) (node (node (lf 121508719730837) (lf 138553901154406) (lf 121508719730837) (lf 121508719730837)) (lf 864792845495992488) (lf 6510223393) (lf 3211601))) (node (node (node (lf 1122439) (lf 16912449543) (lf 1122439) (lf 1122439)) (lf 99517413499043) (lf 869299194036617376) (lf 8389501005)) (node (node (lf 11879587985) (lf 13892943916) (lf 11879587985) (lf 11879587985)) (lf 102816082665643) (lf 1679555) (lf 1711436586065690716)) (node (node (lf 2214797335) (lf 14228676692) (lf 2214797335) (lf 2214797335)) (lf 97318390276241) (lf 6510256153) (lf 3375401)) (node (lf 10671579287) (lf 106115557187765) (lf 57731139264549) (lf 3359079))) (node (node (node (lf 92919001391241) (lf 116558433779736) (lf 92919001391241) (lf 92919001391241)) (lf 30239724216359) (lf 117111747322053) (lf 140203773452463)) (node (node (lf 29138736029715) (lf 117659824472116) (lf 29138736029715) (lf 29138736029715)) (lf 130303739125925) (lf 15906513101) (lf 3260675)) (node (node (lf 32437673631771) (lf 125357748158536) (lf 32437673631771) (lf 32437673631771)) (lf 169328347856932) (lf 68725718605853) (lf 3506485)) (node (lf 88521357631641) (lf 103915996946589) (lf 108203214782563847118798886) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 10470088732) (lf 1335431) (lf 1335431)) (lf 2885984291) (lf 106115691372703) (lf 7047258153)) (node (node (lf 253969) (lf 125354795368476) (lf 253969) (lf 253969)) (lf 8486322024707295297670) (lf 8486466157489704943750) (lf 811091)) (node (node (lf 117108257235077) (lf 105565599039546) (lf 117108257235077) (lf 117108257235077)) (lf 11879702695) (lf 123709085556937) (lf 3260687)) (node (node (lf 51129505521685) (lf 123159664394326) (lf 51129505521685) (lf 51129505521685)) (lf 855785096552431766) (lf 139103053717709) (lf 3178821))) (node (node (node (lf 11074084997) (lf 13422362631) (lf 11074084997) (lf 11074084997)) (lf 29139809902597) (lf 175926223028256) (lf 7315742763)) (node (node (lf 2214731789) (lf 123156577386536) (lf 2214731789) (lf 2214731789)) (lf 128104984289445) (lf 936859236700815496) (lf 7986667575)) (node (node (lf 118207768879251) (lf 12885549120) (lf 118207768879251) (lf 118207768879251)) (lf 3288703017) (lf 1761478) (lf 3178785)) (node (lf 8117414157133615939724) (lf 1531963) (lf 15101296800) (lf 3424597))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 95119098552453) (lf 581699) (lf 68726792429613)) (node (node (lf 1204243) (lf 125355869110316) (lf 1204243) (lf 1204243)) (lf 102266259726498) (lf 119860593524930) (lf 16980353213)) (node (node (lf 10330320810210796666888) (lf 15033983072) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 864788446912544912) (lf 794697) (lf 3522857)) (node (lf 1318945) (lf 103916399665325) (lf 59930430971941) (lf 3244399))) (node (node (node (lf 7379454313395251101828) (lf 126454038577176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 88858040197222780681601030) (lf 117111478853765) (lf 7449976913)) (node (node (lf 29138736029701) (lf 138550545711156) (lf 29138736029701) (lf 29138736029701)) (lf 8707709976289488486564) (lf 15906611405) (lf 3350935)) (node (node (lf 10404369013426501148690) (lf 14227767375) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 169328347742228) (lf 68725718556749) (lf 3424567)) (node (lf 123705863954585) (lf 9298023808194401697948) (lf 130857454854310) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 11543830572) (lf 873787397950718084) (lf 873787397950718084)) (lf 11208532131) (lf 105015911309487) (lf 860233)) (node (node (lf 647199) (lf 94569274638376) (lf 647199) (lf 647199)) (lf 26940786647049) (lf 44535120453641) (lf 2072805)) (node (node (lf 117110136348821) (lf 12482895930) (lf 117110136348821) (lf 117110136348821)) (lf 12819226795) (lf 102157552558725185994768402) (lf 3227925)) (node (node (lf 10478164982626875768844) (lf 17047404630) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 101717107974297) (lf 9298167940976811344076) (lf 3342663))) (node (node (node (lf 13221666949) (lf 14227767303) (lf 13221666949) (lf 13221666949)) (lf 55528894341157) (lf 106115691421873) (lf 8389501035)) (node (node (lf 5435957257) (lf 17047027752) (lf 5435957257) (lf 5435957257)) (lf 8560118005452542083208) (lf 1044949476249731208) (lf 8389615675)) (node (node (lf 100615985488019) (lf 123158187999296) (lf 100615985488019) (lf 100615985488019)) (lf 35737416572945) (lf 14430027926) (lf 3178789)) (node (lf 2214846487) (lf 11585104749883086422042) (lf 6913040483) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 100065759117336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 99517413499013) (lf 1630403) (lf 139104127393965)) (node (node (lf 5570207763) (lf 102266661453876) (lf 5570207763) (lf 5570207763)) (lf 11068262641749675245580) (lf 7315529805) (lf 2089150)) (node (node (lf 101715094446217) (lf 16913031292) (lf 101715094446217) (lf 101715094446217)) (lf 3557187619) (lf 6241869907) (lf 3391789)) (node (lf 35736342732825) (lf 139100906021037) (lf 13134550210374361710628) (lf 3375473))) (node (node (node (lf 42334217805837) (lf 94568469331996) (lf 42334217805837) (lf 42334217805837)) (lf 100616656707747) (lf 125907840311429) (lf 1657385143260479568)) (node (node (lf 46732801122309) (lf 12214362166) (lf 46732801122309) (lf 46732801122309)) (lf 8707709976289488437388) (lf 663631) (lf 3514795)) (node (node (lf 102814874558611) (lf 15034081376) (lf 102814874558611) (lf 102814874558611)) (lf 1499191) (lf 123709890978005) (lf 3391803)) (node (lf 123705863938201) (lf 35738356244535) (lf 1908841) (lf 3187075))))) (node (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (lf 123705863905425) (lf 34638576148527) (lf 860263)) (node (node (lf 112711552868493) (lf 10469531676) (lf 112711552868493) (lf 112711552868493)) (lf 100617059360931) (lf 8412670172895966150788) (lf 1657384043480219696)) (node (node (lf 117108257235091) (lf 116560447045686) (lf 117108257235091) (lf 117108257235091)) (lf 7449485359) (lf 1958095) (lf 3326217)) (node (node (lf 981871590655615122) (lf 2080975) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437512784544503480342) (lf 139103053766813) (lf 3350935))) (node (node (node (lf 4630585349) (lf 12482723847) (lf 4630585349) (lf 4630585349)) (lf 29139809902627) (lf 140200551833775) (lf 128108608659625)) (node (node (lf 1433745) (lf 11274838056) (lf 1433745) (lf 1433745)) (lf 97318121824421) (lf 5436416009) (lf 1745077)) (node (node (lf 30238650343447) (lf 125356808634426) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 6241820693) (lf 3408153)) (node (node (lf 121508719730843) (lf 126459138850916) (lf 121508719730843) (lf 121508719730843)) (lf 106115288703129) (lf 6510321745) (lf 3293515))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (lf 95119098552483) (lf 869299194305118384) (lf 8389501029)) (node (node (lf 10805715081) (lf 11543273516) (lf 10805715081) (lf 10805715081)) (lf 10994736874783114616866) (lf 876635) (lf 1711436586065690716)) (node (node (lf 18143619768341) (lf 13422362691) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783085) (lf 712729) (lf 3227943)) (node (lf 10805829787) (lf 855787295844155546) (lf 106993846205060452603936802) (lf 3424613))) (node (node (node (lf 92919001325701) (lf 109961363914776) (lf 92919001325701) (lf 92919001325701)) (lf 8412526037914533249156) (lf 55531042086981) (lf 7449960495)) (node (node (lf 10403111059) (lf 12080242740) (lf 10403111059) (lf 10403111059)) (lf 103915728511147) (lf 7315628109) (lf 3195139)) (node (node (lf 828750302635278472) (lf 116561655005256) (lf 828750302635278472) (lf 828750302635278472)) (lf 3959840787) (lf 1810525) (lf 3391797)) (node (lf 53330676293649) (lf 106115557073053) (lf 1892455) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 10200743943) (lf 1335429) (lf 1335429)) (lf 8264866511433774596240) (lf 106115691405471) (lf 57731273269289)) (node (node (lf 112711552966797) (lf 116558702215196) (lf 112711552966797) (lf 112711552966797)) (lf 6715398561535624495238) (lf 127008023060679) (lf 1007715)) (node (node (lf 99516339658901) (lf 126456051843126) (lf 99516339658901) (lf 99516339658901)) (lf 7449468967) (lf 6510223433) (lf 3162383)) (node (node (lf 18143888236565) (lf 126458065109076) (lf 18143888236565) (lf 18143888236565)) (lf 104465954168998) (lf 139103322218701) (lf 3473729))) (node (node (node (lf 4630683653) (lf 1597447) (lf 4630683653) (lf 4630683653)) (lf 55528894275619) (lf 9371810785588483047582) (lf 128108541313192)) (node (node (lf 927837191354318982) (lf 13892911144) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318121824393) (lf 128107132035269) (lf 974903)) (node (node (lf 84023517438318590189256710) (lf 12885450816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3288719401) (lf 1761367) (lf 3326235)) (node (node (lf 6936696433977169445004) (lf 17047535718) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 833265998702641304) (lf 123709890896033) (lf 3244369))) (node (node (node (lf 1237127) (lf 16912539772) (lf 1237127) (lf 1237127)) (lf 125905692565667) (lf 869298094524989600) (lf 8389500973)) (node (node (lf 14027071633) (lf 116559775957036) (lf 14027071633) (lf 14027071633)) (lf 102815948431523) (lf 1794253) (lf 208915598770268)) (node (node (lf 18143619751945) (lf 14362001475) (lf 18143619751945) (lf 18143619751945)) (lf 106114751766673) (lf 696393) (lf 3408169)) (node (lf 12819095707) (lf 106115557187757) (lf 59930162520133) (lf 3539303))) (node (node (node (lf 110511187435657) (lf 117657945423896) (lf 110511187435657) (lf 110511187435657)) (lf 56628540153895) (lf 125907840344261) (lf 139654017630414)) (node (node (lf 29139004465171) (lf 123157382692916) (lf 29139004465171) (lf 29139004465171)) (lf 130304007577765) (lf 14832738501) (lf 3285391)) (node (node (lf 32437539397651) (lf 126457259802696) (lf 32437539397651) (lf 32437539397651)) (lf 169328347856916) (lf 68725987057749) (lf 3522869)) (node (lf 106113677910173) (lf 139100905971885) (lf 108203214755541699262988326) (lf 3375481)))) (node (node (node (node (lf 1335443) (lf 11274616839) (lf 1335443) (lf 1335443)) (lf 6644080675) (lf 140200686117047) (lf 7047258185)) (node (node (lf 385041) (lf 126454307012636) (lf 385041) (lf 385041)) (lf 1384489) (lf 1646665) (lf 811059)) (node (node (lf 117110136316053) (lf 12482797626) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 123709085524113) (lf 3326223)) (node (node (lf 10477894764999764770828) (lf 125358687682646) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 104465886920854) (lf 121510330736797) (lf 3227973))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 13221568645) (lf 13221568645)) (lf 55528894308389) (lf 1441187619047604256) (lf 7449960491)) (node (node (lf 3288473613) (lf 125355600674856) (lf 3288473613) (lf 3288473613)) (lf 6789194545579406164104) (lf 8560226109437932765320) (lf 25233899624)) (node (node (lf 100615985504407) (lf 13893107776) (lf 100615985504407) (lf 100615985504407)) (lf 35737416605713) (lf 1761430) (lf 3211553)) (node (lf 8117414155484147122316) (lf 11585104751532957909034) (lf 123709823778976) (lf 3490133))) (node (node (node (lf 22541666164741) (lf 92369177608216) (lf 22541666164741) (lf 22541666164741)) (lf 125905692598437) (lf 680003) (lf 68726792233005)) (node (node (lf 1543675923) (lf 138550008840236) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 1679437) (lf 139104060407996)) (node (node (lf 88520954929301) (lf 15301640259) (lf 88520954929301) (lf 88520954929301)) (lf 864788446912512144) (lf 794649) (lf 3195179)) (node (lf 35736342749213) (lf 103916399665309) (lf 59930162274341) (lf 3285391))) (node (node (node (lf 1155085) (lf 138548666662936) (lf 1155085) (lf 1155085)) (lf 88859811084653856798556166) (lf 125907571875973) (lf 7449976881)) (node (node (lf 46732801155093) (lf 17047126068) (lf 46732801155093) (lf 46732801155093)) (lf 8707655931444491223180) (lf 14832738445) (lf 3416479)) (node (node (lf 87421711769747) (lf 14228774996) (lf 87421711769747) (lf 87421711769747)) (lf 12416622741) (lf 68725718556701) (lf 3473719)) (node (lf 123708011454623) (lf 9298023808194401632412) (lf 127558852591782) (lf 3473785)))) (node (node (node (node (lf 1089541) (lf 12080021511) (lf 1089541) (lf 1089541)) (lf 11476967587) (lf 105015911309471) (lf 860201)) (node (node (lf 647215) (lf 98967321215016) (lf 647215) (lf 647215)) (lf 10920940892388331929636) (lf 4899528713) (lf 2072789)) (node (node (lf 7822230218758660702340) (lf 13893058618) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452267) (lf 1744981) (lf 3326229)) (node (node (lf 88521223397525) (lf 125359358771296) (lf 88521223397525) (lf 88521223397525)) (lf 106115288719529) (lf 9298167940976811344028) (lf 3490121))) (node (node (node (lf 13221798021) (lf 14228185172) (lf 13221798021) (lf 13221798021)) (lf 55528357404677) (lf 106115691421857) (lf 7315742765)) (node (node (lf 3288604689) (lf 98967589650476) (lf 3288604689) (lf 3288604689)) (lf 8560118009301034123400) (lf 647245) (lf 8255266875)) (node (node (lf 118209782145171) (lf 125357211287616) (lf 118209782145171) (lf 118209782145171)) (lf 4362477609) (lf 5839167561) (lf 3195173)) (node (lf 4228128799) (lf 94905178124557991190806554) (lf 7181475939) (lf 3309923))) (node (node (node (lf 79791760605864921497911300) (lf 102264782405656) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 125906229502117) (lf 1613893) (lf 138554371768524)) (node (node (lf 1812127763) (lf 105565196386356) (lf 1812127763) (lf 1812127763)) (lf 11068532859376786292772) (lf 5436448781) (lf 17114710206)) (node (node (lf 6789122479188201341064) (lf 2080835) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187603) (lf 6241869851) (lf 3440941)) (node (lf 35736342732817) (lf 139100906021021) (lf 13134568224772871192612) (lf 3408241))) (node (node (node (lf 9887797112474236461060) (lf 98966515908636) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127004935774371) (lf 125908377182341) (lf 1657385143260479536)) (node (node (lf 83418980732527781374738436) (lf 13087719478) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1433647) (lf 647239) (lf 3547567)) (node (node (lf 120407060603027) (lf 15301640271) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579116744491030) (lf 139103322218715) (lf 3440955)) (node (lf 106113677893777) (lf 35738356244527) (lf 7047274597) (lf 3219847))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454617) (lf 11732412989545260630046) (lf 7047274537)) (node (node (lf 95118293049477) (lf 13087506460) (lf 95118293049477) (lf 95118293049477)) (lf 127005338427555) (lf 1630279) (lf 1007735)) (node (node (lf 99516339626131) (lf 117659958689846) (lf 99516339626131) (lf 99516339626131)) (lf 3154468903) (lf 1712209) (lf 3178765)) (node (node (lf 981886983952629915) (lf 117661971955796) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015777091751) (lf 123709890928845) (lf 3375425))) (node (node (node (lf 1409392645) (lf 12483354682) (lf 1409392645) (lf 1409392645)) (lf 55528088969251) (lf 140200551833759) (lf 128108608430249)) (node (node (lf 1302663) (lf 13087604776) (lf 1302663) (lf 1302663)) (lf 92919941079177) (lf 99135754491495030974873608) (lf 138553767657652)) (node (node (lf 47832447000599) (lf 126456320278586) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 12544200348022960848916) (lf 3490073)) (node (node (lf 88521223348365) (lf 138553766936676) (lf 88521223348365) (lf 88521223348365)) (lf 101716973658265) (lf 6510321697) (lf 3342667))) (node (node (node (lf 319495) (lf 15301640199) (lf 319495) (lf 319495)) (lf 99517145063587) (lf 869299194305118368) (lf 7315693645)) (node (node (lf 11879456905) (lf 13087637548) (lf 11879456905) (lf 11879456905)) (lf 10994736881380318601250) (lf 12175328519692063703106) (lf 208915598884972)) (node (node (lf 1677910037) (lf 13423370312) (lf 1677910037) (lf 1677910037)) (lf 106114751783081) (lf 6510256201) (lf 3309863)) (node (lf 10805829783) (lf 103366643761306) (lf 1876069) (lf 3457381))) (node (node (node (lf 110511187370117) (lf 10201194520) (lf 110511187370117) (lf 110511187370117)) (lf 1368103) (lf 55531042021381) (lf 7449927727)) (node (node (lf 84672462880915) (lf 13893009460) (lf 84672462880915) (lf 84672462880915)) (lf 97318390292621) (lf 6241755149) (lf 3227907)) (node (node (lf 828750302635262088) (lf 117661166649416) (lf 828750302635262088) (lf 828750302635262088)) (lf 1482805) (lf 68725987057755) (lf 3424565)) (node (lf 87046200935750735069642768) (lf 139101174472877) (lf 61029808136231) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 10201653272) (lf 1597573) (lf 1597573)) (lf 1335331) (lf 140200686117051) (lf 860261)) (node (node (lf 918828891648401540) (lf 117658213859356) (lf 918828891648401540) (lf 918828891648401540)) (lf 8486285992611741450374) (lf 7896134315035445444742) (lf 1007699)) (node (node (lf 117108525703317) (lf 138550679928886) (lf 117108525703317) (lf 117108525703317)) (lf 7449600047) (lf 5436416017) (lf 3211535)) (node (node (lf 51129505521691) (lf 138552693194836) (lf 51129505521691) (lf 51129505521691)) (lf 104465954168982) (lf 123709890863261) (lf 3522881))) (node (node (node (lf 4630814725) (lf 1105987) (lf 4630814725) (lf 4630814725)) (lf 29140078370853) (lf 1581121) (lf 128108407095464)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (lf 101716168335497) (lf 114912455598217) (lf 7986798679)) (node (node (lf 87421443301523) (lf 13087801408) (lf 87421443301523) (lf 87421443301523)) (lf 4362477615) (lf 5839052823) (lf 3490077)) (node (node (lf 8117288054694580748428) (lf 17047715964) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 864792845495894168) (lf 15101296848) (lf 3342673))) (node (node (node (lf 1368199) (lf 2080775) (lf 1368199) (lf 1368199)) (lf 125906229436579) (lf 1597507) (lf 7315497005)) (node (node (lf 14027202705) (lf 117659287601196) (lf 14027202705) (lf 14027202705)) (lf 95669055742114) (lf 1794255) (lf 16980484317)) (node (node (lf 2214797333) (lf 14362894422) (lf 2214797333) (lf 2214797333)) (lf 106114751733905) (lf 5704851481) (lf 3424553)) (node (lf 12819095703) (lf 106115557187741) (lf 59930162520101) (lf 3162479))) (node (node (node (lf 110512261177481) (lf 123155503644696) (lf 110512261177481) (lf 110512261177481)) (lf 56628540137507) (lf 112713432342661) (lf 131407076245678)) (node (node (lf 46732801122323) (lf 125356405981236) (lf 46732801122323) (lf 46732801122323)) (lf 130304007577741) (lf 15906480325) (lf 3293443)) (node (node (lf 50031738724379) (lf 138551887888456) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 68725987057741) (lf 3359031)) (node (lf 123705863954589) (lf 139100905971869) (lf 108203214782563847118569510) (lf 3408249)))) (node (node (node (node (lf 1597587) (lf 11275395112) (lf 1597587) (lf 1597587)) (lf 2886000675) (lf 140200686117039) (lf 7047258153)) (node (node (lf 647185) (lf 138548935098396) (lf 647185) (lf 647185)) (lf 26940786663461) (lf 44535120453701) (lf 679987)) (node (node (lf 99516339626117) (lf 13087752250) (lf 99516339626117) (lf 99516339626117)) (lf 16040468655) (lf 941365585509941392) (lf 3358995)) (node (node (lf 10478164982626875818004) (lf 126458199326806) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115288719541) (lf 139103053717661) (lf 3211591))) (node (node (node (lf 13221601413) (lf 1105999) (lf 13221601413) (lf 13221601413)) (lf 55528088969221) (lf 1441187619047604256) (lf 1941613)) (node (node (lf 2214731785) (lf 126455112319016) (lf 2214731785) (lf 2214731785)) (lf 8560118009301034123428) (lf 1044945627757707400) (lf 8389615723)) (node (node (lf 118208171548823) (lf 116561118134336) (lf 118208171548823) (lf 118208171548823)) (lf 4362477613) (lf 14430027926) (lf 3244321)) (node (lf 8117414157133615890572) (lf 11585104751532957909018) (lf 15101198496) (lf 3277149))) (node (node (node (lf 22541666230281) (lf 94568200896536) (lf 22541666230281) (lf 22541666230281)) (lf 99517145063557) (lf 811075) (lf 139104127590573)) (node (node (lf 1812111379) (lf 17047060524) (lf 1812111379) (lf 1812111379)) (lf 59926672416811) (lf 5436448837) (lf 2089198)) (node (node (lf 84122774184073) (lf 15302418532) (lf 84122774184073) (lf 84122774184073)) (lf 3691421747) (lf 598041) (lf 3309867)) (node (lf 35736342749209) (lf 139100906021045) (lf 13134568226422340206660) (lf 3309935))) (node (node (node (lf 24740957921293) (lf 17046896664) (lf 24740957921293) (lf 24740957921293)) (lf 88859811120685952352403462) (lf 125908377247941) (lf 7449944145)) (node (node (lf 29139004465157) (lf 102266795671606) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488486540) (lf 15906480269) (lf 3449251)) (node (node (lf 102815008792731) (lf 14362001487) (lf 102815008792731) (lf 102815008792731)) (lf 12148056213) (lf 68725718491165) (lf 3522871)) (node (lf 88521223381137) (lf 9298010295745849426076) (lf 1071984270166769830) (lf 3506553)))) (node (node (node (node (lf 872488965) (lf 12080701492) (lf 872488965) (lf 872488965)) (lf 11476983971) (lf 140200551866551) (lf 7047028777)) (node (node (lf 9961593105864873607174) (lf 100066832859176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10920940888539839889416) (lf 5436416069) (lf 2072757)) (node (node (lf 7822230220957683957892) (lf 116560715481146) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226791) (lf 5704933445) (lf 3211543)) (node (node (lf 88521223397517) (lf 126458870415456) (lf 88521223397517) (lf 88521223397517)) (lf 106115288719513) (lf 9298154428528259072156) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 14362001415) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894275589) (lf 106115691389105) (lf 68726792478821)) (node (node (lf 5436088337) (lf 100067101294636) (lf 5436088337) (lf 5436088337)) (lf 8560118009301034107016) (lf 745551) (lf 8255135803)) (node (node (lf 118209782210711) (lf 126456722931776) (lf 118209782210711) (lf 118209782210711)) (lf 3288670225) (lf 712789) (lf 3227941)) (node (lf 2080595991) (lf 105015911211163) (lf 6778806307) (lf 3342691))) (node (node (node (lf 84122371432581) (lf 105563317338136) (lf 84122371432581) (lf 84122371432581)) (lf 125905692565637) (lf 55530505183301) (lf 130307430383788)) (node (node (lf 82814444134824463330082835) (lf 12080144436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11068532859376786292748) (lf 6241755205) (lf 17114710206)) (node (node (lf 720660063086346376) (lf 2080963) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959873587) (lf 6107586587) (lf 3457325)) (node (lf 53330676293661) (lf 106115557138605) (lf 13134568226422339960868) (lf 3441009))) (node (node (node (lf 9887797121270329483268) (lf 100066027552796) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 100617059377319) (lf 8412670172896167502018) (lf 13577299093589848621104)) (node (node (lf 83418980840616371656237060) (lf 109963377180726) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 3288719403) (lf 909391) (lf 3383707)) (node (node (lf 120409073885339) (lf 16912449615) (lf 120409073885339) (lf 120409073885339)) (lf 11437512784544503578662) (lf 123709890977949) (lf 3522875)) (node (lf 123705863938193) (lf 35738356244511) (lf 7047274597) (lf 3375485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfec4d8c3370861 0x183c30289a49367 0x26de302899e936b 0x26e64c385411311) (w 0x26ee2a0855510d9 0x26f64c9854312d1 0x26f42a0855312cd 0x9c433385ea937b)) (q (w 0xf941008448937f 0x7fc0f780ac9383 0xf641df82f69387 0x271e4018764938b) (w 0x200c3f749c98fde 0x1ad44e6c8011397 0x1b1a4e8c6c7139f 0x1bdc3b349d38d76))) (q (q (w 0x1b9c3f587a093ab 0x10a24ebc007098e 0xe024ecc0a3014a 0x1bf43c749db8242) (w 0x277e1ab836c93bb 0x1f1a4f0c35906d5 0x27963b489e38fc6 0x1ba437349e78bb2)) (q (w 0x1c3a374c0070dcf 0x1c04f86e50ffa 0x1fc43f9878a93d3 0x1dba4f6c43313d7) (w 0x27c63c389ef9016 0x1fb23e5c80b0f95 0x200c40049f393de 0x10cc4fbc78913eb)))) (q (q (q (w 0xbdc10e82d293f3 0x14c06849fb85f6 0x27fe1ac836c93fb 0xdaa500c9d51009) (w 0xb5c2184a03846a 0x1fe216bc3b50d8e 0x8240564a058dfa 0x87c1494a0783ea)) (q (w 0x282e11d836a9413 0x1c52506c22f06d5 0xbea379c09f0de6 0x159436247158106) (w 0x17ac34a8382941f 0x1f9434c4a118d62 0x284e10280ac8fcb 0x1ffa50ac53f12cd))) (q (q (w 0x105436d4a179016 0x1d9440187249433 0x286e37e876c8e4b 0x28762c7857f09a5) (w 0x1dca50fc26d0bd5 0x18942f94a218fe6 0x28963f987f09447 0xe3a3bbc6fd0eed)) (q (w 0x27d43ee4a278262 0x28ae4fb84389453 0x1e7a516c3f90db5 0x27c263870f0ffa) (w 0x1d2e4f7874a945f 0x28c634f86a5131d 0x28ce1d283a71145 0x28d645182071165))))) (q (q (q (q (w 0x267251bc20702c9 0x6a51cc93d040e 0x1f1251dc917104e 0x25d405647c58fe6) (w 0x181435a4a3d907a 0x252e4a5801a947f 0x1d52520c5ff0d69 0x4140b147558ffa)) (q (w 0x29164e387889487 0x291e12a86290571 0x1f0c37a87ef0d69 0x1d9c3f9875c8deb) (w 0x1d6e401875a8ebb 0x1ad2524c48d0be9 0x281435a4a4b8c1e 0x183c21b878f8f1e))) (q (q (w 0x293624684b8940b 0x1b6a527c5750d99 0x200c3e14a51881e 0x29561a380ac94a7) (w 0x28fc4e5c9cb0f85 0x1d7e3f1875e94af 0x1bf43984a59900e 0x296e37c87688e63)) (q (w 0x29761a3827f0579 0x2b252fc27b0721 0x298e18a8a618392 0xe4a532c27b0715) (w 0x2b2533c27f0822 0xd5c1bf440d881a 0x29ae4f285da94d3 0x6c22c845b096d)))) (q (q (q (w 0x29be3548a3e94db 0x1f1c37c876906e1 0x16ec2ff85da86e3 0x29ce1ab836e94e3) (w 0x201a52bca5714e1 0x29643634a758fc6 0x1a3c3644a5985c2 0x1aec3644a778a4e)) (q (w 0x10e253dc57514f3 0x278c5384a7d8f1e 0x123429b4a718fea 0x2a0636d89a294ff) (w 0xe3a541c2830575 0x12344584a85884e 0x2a1e35486ab116e 0x2a2635a89c914e5))) (q (q (w 0x1f1c37c876906e5 0x2a364e486b49517 0xaea544c6ad1511 0xc6c0564a8f8492) (w 0x2a4e16682f29523 0xe3a54ac27f0159 0x86c15f4a978812 0x10640564a99857a)) (q (w 0x2a762238a9b882e 0xe2a54fc10f02bd 0xf02550c27f0836 0x107c1c74aa38842) (w 0x2a9e1a180ac954b 0xf0c1e381c91521 0xb2c20583c09523 0x2aae1a384449553)))))) (q (q (q (q (q (w 0xe3a206c40b0819 0x1b744c24aad883a 0xb341e346dd8a0a 0x1bfc3bc83b6955f) (w 0x2ac612282b48dff 0x250a559c6db1285 0x108c0564ab5883e 0x7245404ab78842)) (q (w 0x1bec3974a8183e6 0x2ae620d83c08e5f 0xeda55dc3d30785 0x131a55ec35f07f6) (w 0xb2c55c479f8f3e 0x5dc20e83c29573 0x2b0655c80ad157f 0xf02561c6910d91))) (q (q (w 0x81c2264ac5859a 0x2ac61a48ab0958f 0x1bec40287b514ed 0x1bee3b3876b0dee) (w 0xaf23d9c7f30f65 0x24ea3dac321062e 0xdaa53bc1f903f6 0x1a44564c5db13ca)) (q (w 0x2dc21b4acb8d1a 0x1fcc4024acd8172 0x2b4650086c6959f 0x2b4e2498627091d) (w 0x29fa56ac5bb0bb1 0xc5c0564ad78272 0x123429943178196 0x2b6e2ab888915b3)))) (q (q (q (w 0x214c56ec1390a69 0x2254447887f15b6 0x1ad435486ab0d5a 0x19c23984b695b7) (w 0x2b8614185f495bf 0x1de244ac6051129 0x74c2194a17942e 0x2b9609a80ac95c7)) (q (w 0x223430786a11125 0x2b644474ae78a7e 0x225656d889515ce 0x2222573c1370a69) (w 0x225656d88950c36 0x2b6e12f824d0035 0x3f437187fb0e31 0x32c0564719800e))) (q (q (w 0x2bae4e686c695d3 0x101c38987d50f05 0xea42254783813e 0x2bbe101834f15db) (w 0x2bc607185610309 0xdca579c4090785 0x27241b54af581ea 0xa7257cc89515ef)) (q (w 0x1b1a57dc60304da 0x200457ec5d90d1a 0x11c1c14aff8f86 0x27dc2184b01808a) (w 0x1aec1fd8b038d8e 0x2c1e4e4836c960b 0x2c2619b864d1609 0x2c2e358826d06fd))))) (q (q (q (q (w 0x2c3624686230be9 0x284a587c1390721 0xd6450641f383e6 0x1b2c34685d89427) (w 0x1be440287c71623 0x1bde3b387690dee 0x622393c7bb0e4d 0x87c1694b138396)) (q (w 0x10141bf4b158632 0x23417d440584d6 0x26b40908a7e962f 0x131c37687a29633) (w 0xe323d1c7b70ddb 0x2b5c48847b784f6 0x2c6e35486ad135a 0x6da58ec1590569))) (q (q (w 0xfa40fc86d509ee 0x29ae53589e089ef 0xe3a58fc0e9036d 0x26b2590c1390742) (w 0x27244f04b238d52 0x2c9e09c838e964b 0x10e2594c3370871 0x3945894b2b867a)) (q (w 0x2cb602982a29627 0x175a597c1390a6d 0x294c3a64b318b76 0x131a59ac5df1667) (w 0x1ab448847a18f42 0x1d3e3f9874e966f 0xb4259cc2830719 0x1fec3864b3b8622)))) (q (q (q (w 0x1d423d4c09f0f52 0x1ab435a46f98df2 0x2cfe04682f8967b 0x27a5a0c5bb0bd1) (w 0x1bf4394470f8e1e 0x1ca632286c68dfb 0x175c3e3ca750f8d 0xd140564a758d8e)) (q (w 0x12242f64b43869a 0x2d1e0fe840c968b 0x2d2609386b30701 0x1b1c5a5ca290d09) (w 0x1d4652d8750969b 0x29ca52dc4611661 0x48c4f44b31846a 0xd5c1b54b4f824a))) (q (q (w 0x2d4e59e891096a3 0x17625aac071096d 0x1a543658b578f8e 0x40400d4b598d22) (w 0xf841bc4b5b8216 0x2d7e34e89ae96bb 0x2d862ca858309a5 0x26ba5b1c6a31351)) (q (w 0x26145b04b658d3e 0x1a9447a4b6192be 0x2da629a899a96cf 0x29825b5ca791255) (w 0x29861c8838f063e 0x26425b6c58b0a55 0x3c41b64b6f8d3a 0x2dce30e88ba96e3))))))) (q (q (q (q (q (q (w 0x2dba5bac54916dd 0xd5c1c14b778aa2 0x2bfe4018afe96f3 0x180c57d8b330bb1) (w 0x184c1514b338b76 0x152c4c84b7b846a 0xdb4392815296fb 0x2dfe35289908e4b)) (q (w 0xde23d3c7a7098d 0x15c43644b818746 0x11125c2c6bb1707 0xe745334b878692) (w 0x1c0e3f5870294cf 0xa0c5c4c0710579 0x1e563f587949717 0x2e363fd86e3000d))) (q (q (w 0x2e3e04181f7036d 0xbc25c8c2cd0441 0x14d25c9c245059a 0x107c36d4b958242) (w 0x1d9c56786c8972f 0x2e6e41380ac9733 0x14ee02680510a75 0x16725cecb9906d9)) (q (w 0x264a2cec5a1099a 0x74409b85a18a7e 0x111c1a381a5015a 0x25ec4228aef0896) (w 0x1b0428e859d03f2 0xb645a841a58752 0x20143b183b50d96 0x1dbc3f9880b0efa)))) (q (q (q (w 0x57409083810ee6 0xd3c035844d0356 0x106449180ad0d76 0x6941fc840f082e) (w 0x286448486ad06ae 0x25ec42285650752 0x1b0428e859d03f2 0x1aec5cc8a12834b)) (q (w 0x103c3b9c92303a3 0x111c1e787729733 0x1b0428e859d03f2 0x15940d288b31732) (w 0x2e6630e86b48ee7 0x2e7e3b288030fde 0x24245d0c6ad16a2 0x22cc1178773073e))) (q (q (w 0x154449d886f034a 0xa0433585f2834b 0x2e8e28686848ee7 0x166a5d2c9cd0d99) (w 0x1b32268c4cb09a2 0x15240d24ba78c9a 0x134025815c834b 0x10641fb80ad0356)) (q (w 0x112c226840f082e 0x1ac0684ba98752 0x2eb610385b69757 0x24e449f80711499) (w 0x14fc2fd86051262 0x200c3f786b50a9a 0x193435686cd1002 0x2a6c36d4a4d91f2))))) (q (q (q (q (w 0x15945d68a4c975f 0x80444a4a4d834a 0x1db41b685b701f2 0x202440187910fde) (w 0x19341ab86cd1002 0x1594526885f10b6 0x2eba526c1a50aa2 0x203c4328bad8a2a)) (q (w 0x2b25d7c50110be 0x1c451b804d026e 0x14045d48517068e 0x2ea61d484e90b5a) (w 0x59c20781ab07ed 0xd3c0358aef089a 0x2ea62d683a91752 0x1db40af80e906d9))) (q (q (w 0x20240568791026e 0x1b6c36b86cd0646 0x19341ab80710a2a 0x2ea441588f91262) (w 0xb542b286c106ce 0x259a2d6c5ad0a02 0x16b449c8841175a 0x15442a6853f175e)) (q (w 0x16b652681a50a02 0x24e2526c13902c9 0x2ebe29f8ba995ba 0x2b25d8c5150b6d) (w 0x2eba5d9c425084e 0xd3c52a4bb59432 0x2ed450c885e94ab 0x244a2d6c5510b5a)))) (q (q (q (w 0x159436d841f03a2 0x7462d68a191146 0x1db435a868b1419 0x202440187910fde) (w 0x193430e86cd1002 0x2e861178ba0976b 0x7442d688a311f2 0x229c50e8878976f)) (q (w 0x2ed65da889e9773 0x22a45ddcbad0b6d 0x215440b8a350a9a 0x2edc5da8ba1115a) (w 0x6942d185ad03a2 0x22ea0d2c5510aca 0x1fbc35681d19732 0x193436688011006))) (q (q (w 0x102445045ad8aca 0x27fc1b9838f045e 0xe7c09c816101d2 0x1e443b685ad176a) (w 0x159432686cd1012 0x104405645ad840e 0x4e44884a358826 0x277c1d48071146e)) (q (w 0x1c41d4816701d2 0x1e443b681a50b5a 0x159432686cd1012 0x14fc4cd45ad840e) (w 0x250c0d285ad1743 0x16b60d2855110ee 0x16b45dac5491345 0x73c05645ad834a)))))) (q (q (q (q (q (w 0x2ef62a68970976f 0x47a0d2c1a50b5a 0x81c2ce45ad8072 0x4c40ae4bbf83f2) (w 0xe3409a8a949783 0x181449f4a95871e 0x2f0e29f893915b2 0x1ad25e2c2550bc5)) (q (w 0x4cc29a4ba5974a 0x2f262a4893a978f 0x277a5e5ca1d1105 0x1ad43fc87910eda) (w 0x3e45e54bcd8d5a 0x24d44978bc9179a 0x2e925e1c8f91786 0xd5c57b4bcb8c8a))) (q (q (w 0x2f461d4844c979f 0x245e48b8a1d1101 0x2f4e1e6840f0891 0x12125eac3f90891) (w 0x20c2cf448588b2 0x24aa5ebc0d109ea 0x21da5ecc851081a 0x20c0d64bdb8aa2)) (q (w 0x1aac356890697bb 0x1324267859a97bf 0x2f8e2b083c297c3 0x1682567cacf14f1) (w 0xd5c58545a18a92 0x2f9e2a8886e97cb 0x189c5044be98a92 0x91454c8ab105e2)))) (q (q (q (w 0x2c344cf4a098752 0xbc44ce8b0b043e 0x202c11182350ede 0x2e6430e87ed1512) (w 0x168448488b306ae 0x2432558c0e90a92 0x1ab43548bdf15b2 0x42c00d8a091562)) (q (w 0x166c2b081ad0202 0x1b404180d109d2 0x134405080a5069a 0x14742ce83e5177e) (w 0x29e45ec4a098d82 0x2ac63f887f3100a 0x15242d08ad9136d 0x2a6c59b8ab10d6a))) (q (q (w 0x1b0428e8be10aca 0x2ac62a48844936f 0x26de1fc8a09136e 0xf945df834d0891) (w 0x26dc360851d0b3a 0x2f662a489089413 0x1122389c7d50e25 0x16741f28beb977e)) (q (w 0x2f0c360851d136e 0xb9c5ad81ac97db 0x2d6e0bb83c5059a 0x2d6c3f88acf1245) (w 0x211445980ad1732 0x13442ce85650a92 0x1346360851d17c2 0xd1426886ad17b1))))) (q (q (q (q (w 0x26dc5048bed0692 0x2f0c5df859d07ca 0x2342268c6c10a3a 0x13460d284d10a92) (w 0x2fa24dbca9b1255 0x2efc5d844d189a2 0x2b3e28085b69413 0x132626484cf0b3d)) (q (w 0x133e20789850819 0x26da5f6c6c11412 0x249a5f7ca79123a 0x1cf25f8c92115b2) (w 0x9d412087430ffa 0xdac109830701f6 0x2fc435d83b513fe 0x1ad45cc860f0c0a))) (q (q (w 0x1fbc3b6837f1602 0x200c3c8876f0ef2 0x1ffc40088091016 0xfe42b2835717de) (w 0x2a6c488473d8a7e 0x28245f6873d1206 0x134a39ec6c10a3a 0x15fc39e88311072)) (q (w 0x15945b5473d8b1e 0x27fc1ab88f68edf 0x1db444a80f906da 0x202440187910fde) (w 0x2a6c206876f1002 0x2dae360851d0992 0x24025811f02bd 0x1cf45b58011009a)))) (q (q (q (w 0x14745df83671412 0x2fb64e0873d8d82 0x200440187ef03a1 0x20c441c8a1c83a3) (w 0x3e45838b989073 0x2faa583c8991176 0x2bb25f5c6c10a3a 0x1dba576c6c1177e)) (q (w 0x3e44ff41d183a2 0x1fbc3b688950edf 0x200440488030f22 0x209c5dd4bef94f2) (w 0x2bb40e88bef17e3 0x2fb42648beb079a 0x14745df85650e7a 0x12c51b473d8d82))) (q (q (w 0x29e448b4aed809a 0x15943f887f3100a 0x14fc30e88b08fe3 0x12ac3f885390d6a) (w 0x2b40e785b7146e 0x10fc5768acf081a 0x12ae360851d177e 0x1fc6056895f16b5)) (q (w 0x14e2418c8311439 0x1b6c3f84917826e 0x1b0428e8bbf1062 0xd340c584ab07ca) (w 0x12ae39e8349068a 0x1fc63f78b991771 0x200c4008a7917e1 0x62c25581d10fe2)))))))) (q (q (q (q (q (q (q (w 0x2efc39e8349159e 0x7462b286c10a3a 0x10fe21f8aed16d5 0x2c1a255c0f91739) (w 0x1b6c3f8c91106ae 0xd340e8843f0692 0x240c5dd41d18e7a 0x7443568b371046)) (q (w 0x746360851d177e 0x206c4658bbb11ad 0x14743608bbf03a2 0x14540378bd683a3) (w 0x1cf62a88868887f 0x2704400ca9b17b5 0x1474360843f0e7a 0x113221fc2010afe))) (q (q (w 0x8041b3843f075a 0x47221fc83907ca 0x28740d68017001e 0x10340bb83c505ce) (w 0xd141f28201015a 0x20042234839869a 0x1cf41a683e50402 0xd241d6873d1062)) (q (w 0x2f6a21fc367087e 0x154442e873d94a2 0x10fe2b2843f17de 0x10fc400c55110ad) (w 0x6945e184d103a2 0x1c343fd873283a3 0x15342a48968887f 0x1cce29c884089a3)))) (q (q (q (w 0x2f4251bc0e902bd 0x10fc04f4acf87ca 0x2bb633086e0887f 0x24c2583c1d109a1) (w 0x2dae0e88b5b8a9a 0x17625ceca511131 0x29444b84bb98c1e 0x28745f74bbb8a9a)) (q (w 0x258c4a38bbb1232 0x2c1c0e885650a9a 0x153447f41d196d6 0x2c1e20786de92c7) (w 0x2b025b5c54d1191 0x1b451a4ac187b2 0x29dc1cf844302ca 0x16845f484d10272))) (q (q (w 0x14745f081d10a92 0x2eee5e483e50d82 0x2eea5e1c4150725 0x8d44384bbb9562) (w 0xe7c2234bd790aa 0x28d40f68be917d7 0x1b0428e8be1015a 0x2ac41a6834507ca)) (q (w 0x2ac60e88bc91776 0x28725ddc07102cd 0x2876558892f126a 0x24aa589cb1302c1) (w 0x11325e4c409082a 0x203c51a4be1873e 0x6b40418be110d2 0x27fc0b480e901ea))))) (q (q (q (q (w 0x1e443bc876d076e 0x29e43ff88091016 0x15945e483590d76 0x27041fc83e50402) (w 0x270648e8b9a90d3 0x105442889851469 0x134027838a9737 0x2e6c223438b815a)) (q (w 0xf941008869069a 0x20e436d892a9793 0x2f241cf851d06ce 0x20c4434834d1736) (w 0x21a41a68b9b0dba 0x20c61008bea8dbb 0x27fc07a86db10ed 0x29e440487910eda))) (q (q (w 0x2e6c36e85651062 0x28741f28869069a 0x74236ec1d11562 0x1aec2554831956a) (w 0x1594418891306b2 0x244a418c6dd1106 0x20c45594839956a 0x16745048bbc9063)) (q (w 0x21a620a86c10a3a 0x24025811f02b9 0x28d2504c011009a 0xe7c50484c910d2) (w 0xd9c28e86c1177e 0x47e098811e90d3 0x112a504cbef1255 0x14745df839f10d2)))) (q (q (q (w 0x102450448698d82 0xe5250ec565082a 0x1122558c04d009e 0xbdc1658ab1140e) (w 0x2f8c2cf84f309ea 0x1474264859d079a 0x2172264ca1d0d82 0x28765f7859d8aa2)) (q (w 0x132643485650992 0x21a627984f505ed 0x2ac61cf83cd088d 0x2ac436d85651411) (w 0x13245df834d1736 0x1cf4264c51d0d82 0x2ac609f838e9413 0x2ace29f855110d9))) (q (q (w 0x20c42648a091439 0x13260e885650dba 0x13244618a1911ad 0xbc20d2c1a503a2) (w 0x7461ec81b3077e 0x744074822314e5 0x13261ec8083171e 0x152449d8a770b65)) (q (w 0x1b9c39546dd834a 0xf02373c171000e 0x202c3f248318596 0x28260bd83c28fcb) (w 0x217a50ec34b0159 0x1b7636e8ab58aa2 0x178c12a8b991145 0x174422e85fb127a)))))) (q (q (q (q (q (w 0x1b3437d86b50c6e 0x200c3f785750d5a 0x1d9c3f988050eca 0x220c07c835706da) (w 0x17465d788f90dba 0x90437187fb0e75 0x174455a46dd800e 0x1b8e34a85d88ba3)) (q (w 0x22d23b3c0cb14c5 0x229c5448adb0c1e 0x242a531c223113e 0x1a5456d861d0bb2) (w 0x1f0c264836f11fa 0x1fbc3c888030eda 0x20c0e882230ff2 0x20c0e88a631732))) (q (q (w 0x4044e2863717a2 0x20c5c781b301d2 0xf94207840d166e 0x1326405877883a3) (w 0x1f0e4ff83b70ec6 0x242449183570d76 0x3a40b485490b66 0xf940418b8f0366)) (q (w 0xdfa56dc1d107f2 0x1e443bf4baf93e6 0x5a440483b70eff 0x14940d88bbd94f2) (w 0x1db44ff8bbf81d2 0x1aec36388090f22 0xf9431b892b06b2 0x2b6c54d81d107f2)))) (q (q (q (w 0x74456d89b69793 0x4045cc8a6283a3 0x5a416081b105e6 0x1de43f783b7076a) (w 0x1d8c3b2880b1006 0x2efc35d835913fe 0x2f240e883590d76 0x2b6c54d8b37159e)) (q (w 0x17441f281a507f2 0x1d960ad80d083a3 0x17441f281d10891 0x7462e883e517c2) (w 0x14042a485b112f5 0xad20e8c1a503a2 0x7445f4477980c2 0x1b96372800683a3))) (q (q (w 0x7460e881a50b65 0xd741ad82330dd1 0x2f445e987f092f7 0x1fc62e883cd03a2) (w 0x21fc255c5750955 0x26de34586870d5a 0x1c8c389c713013d 0x2b3e2468b5494c7)) (q (w 0x1fc60e889b70fe1 0x1fc41cf84090885 0x17c23f8c5d1079a 0x1cf42e849b7891a) (w 0x1db44ff45d18fe2 0x1fe45f787910a4a 0x248a39ec8951102 0x1cf42ba8bef0b66))))) (q (q (q (q (w 0x16ec2f5473d8a92 0x7442e8873c8edb 0x68c57841d1834a 0x124622d84908347) (w 0x124a247c45b091d 0x1414338449388b6 0x19b6282866c8ba3 0x1202241c4590905)) (q (w 0x116423f448188b2 0x19c62d089b888ff 0xa32149c04f0525 0x1414337428d809e) (w 0xa3e027828e8cdf 0x502148c04f0521 0x140428c4141809a 0x140628085168a33))) (q (q (w 0xc5a039c04b00e5 0x107c37043178a0a 0x4b6022812c8a2f 0x122a288c4fb0a21) (w 0x10c02d448b8092 0x176021805c80b7 0x19a2234c45108d1 0x115c2e2466989fe)) (q (w 0x146e22a851a8b8b 0x9ca13ac04704e9 0x11c13b4273808e 0x1cf61ce8a5c84ef) (w 0x2b523f8c45b15a5 0x18945e249b98bfe 0x26fe35889be94bb 0x13da520c6a91481)))) (q (q (q (w 0x109c36d44f78b32 0x2b6e0228b4e95a7 0x1a54ac3a11529 0x1bac00346f18de2) (w 0x1e37780068dd7 0x27a377c711013d 0x1c5c06f409f8e1a 0x131e3d284c681bf)) (q (w 0x171228dc7b10a35 0x1ef42e2470d8f7e 0x1c463f386988b8b 0x37a34cc7e90d31) (w 0x1f8c3f040df9016 0x1e763dd879c8e2f 0x1c423bdc8030ef5 0x1fcc34c47119006))) (q (q (w 0x1d863c887608d33 0x1f3a3a9c7910ea5 0x1fec04f47918ff6 0x1b963fe86e4813f) (w 0x1e623cfc7fd0f3d 0x1fac38d47998fd6 0x1c863f587208e37 0x1d1239fc7eb0e7d)) (q (w 0x1f5437547458fd6 0x1e3dc80068dd7 0x1c12263c7b9098d 0x1e1438547058f0a) (w 0x1c763c2871c8e17 0x1d02396c7850e59 0x1e143a447418f0a 0x1d663c287588e93))))))) (q (q (q (q (q (q (w 0x6a378c7850de1 0x132c00d445988b2 0x113e227801a8997 0x6a22dc45b0035) (w 0x251c00d4785905a 0x1ec6463801a8f4b 0x6a3dcc8a70035 0x255c00d47bb92be)) (q (w 0x1efe443801a8f7b 0x6a3e7c94f0035 0x24bc00d47d591c2 0x1f8e47e801a8fc3) (w 0x6a3f3c8630035 0x254c00d47e992b6 0x5e00b84d28037 0x134a007c00f09a5))) (q (q (w 0x114c24540198032 0x140c248448b89fa 0x123e281848e8923 0x113a249c5030925) (w 0x14422d444f905e 0x134e020878488b7 0x1e9227ec5030fe1 0x206c3d84503906a)) (q (w 0x1e9640b87b88f0b 0x1ef23d8c8510f75 0x204c3df47b99092 0x1ef642087ce8f77) (w 0x1f523dfc83d1295 0x20ac3f047cf903e 0x1f8641187e28fab 0x1fa23f1c80f0fcd)))) (q (q (q (w 0x211400d47e7909a 0x1fa648e8bf08037 0x1f523f5c3d917c5 0x3c49a82cd002e) (w 0x194412047f1926a 0x2e34374873b0f42 0x1fce00b87be8e77 0x1fee4ba82cd001e)) (q (w 0x224a3fec3570701 0x1e82401c879046a 0x1b1c2b585770d6e 0x5dc1e2480b8d9a) (w 0x22d2409c40d015a 0xd34409481b8c8a 0x342416c3cd068a 0x107c1e0483d80c2))) (q (q (w 0x5dc20e83c4908b 0x2c8c14487b0883b 0xd6c1ae86e890c7 0x15542a98864910f) (w 0x21bc2ab8968914f 0x60c2b148c7914e 0x21dc2ab89708307 0x23fc2ab885a91c3)) (q (w 0x24be2a0899a91fb 0x271c3b849479346 0x252e1ab87fd06da 0x26ec4c9854510dd) (w 0x24242aa885a929f 0x1f8c2a287bc92a7 0xf432e82fa92af 0x4d41c7495b88fa))))) (q (q (q (q (w 0xf341cf84431686 0xd0c1c5495f8812 0x48451b438b8696 0x27bc50d87fd06da) (w 0x26ee1ab87ed0ff2 0xabe0af82af02c1 0x28de13383830242 0x2bc6197863b145d)) (q (w 0x2d3e0e580e50281 0x2d564ce86171165 0x65e2b881df032d 0x1a121a8c0a306a1) (w 0x9a456d4bbf8666 0x643f94bc584d6 0x6400b87ba8fe7 0x6400b8a3a9793))) (q (q (w 0x2f8e198843097c3 0x2fae00b80190f09 0x1d5e00387570589 0x10c25f6c4870a71) (w 0x3d41b64bef867a 0x5c00787d497e3 0x3c3e74bf38032 0x2faa5fac019002e)) (q (w 0x1b6c46b4beb801e 0x15602a829e97ef 0x2fe602c861f0545 0x2a725fdc6370da9) (w 0x2f8254ec44d069a 0x16ec2f64be1801e 0x2ffe330867c97fb 0x275a600c4610bb5)))) (q (q (q (w 0x1742601c0ef01f6 0x123458685f10642 0x3c00b87e08be3 0x1b5a481c9030032) (w 0x8c42ec4c058cc2 0x239e4738bf4980f 0x2f225facbff0db1 0x29142184bc9801e)) (q (w 0x24d649a8bf297ff 0x113422384131685 0x30260c481ae97e7 0xfe4605c6db1321) (w 0x303e1fc8aec981b 0x3c3f94c118cfa 0x304e522836a8fe7 0x305605580a306a9))) (q (q (w 0x18e631c85bd0bb1 0x1e925f9c3e717e5 0x305e0078019002e 0x305a60cc25b06f1) (w 0x11943cf48ad915a 0x1f9260bc6390bbe 0x10c222ac45508ae 0x10ca60dc32b07fa)) (q (w 0xa7260ec1d707fe 0x188c2f84c1f864e 0xa742ea867c8be3 0x1756196830b061e) (w 0x308627d84ff0d05 0x308e1f183ef1105 0x309622a835f11f5 0x309e468825d1339)))))) (q (q (q (q (q (w 0x1ba438786650f41 0x8c15046658dca 0x77c2194c29853a 0x89e11385d89857) (w 0x30b6199833d1185 0x2fa2617c6ad11b1 0x1a6c4384c318b66 0x1fce4ba87f29867)) (q (w 0x21ac2aa85b31311 0x5c3f349759862 0x26064c08019001e 0x1a1418687a90a21) (w 0xd9437447a98cfa 0x30c620a838e86cb 0x19a261ac4150719 0x191c3cf4c378fa2))) (q (q (w 0xa82323c639182e 0x8441504c1784ee 0x1a8c4d34c398546 0x30f60eb84329877) (w 0x17b261fc087007d 0x7843774c418916 0xdfc5e283809887 0x31164f58430978b)) (q (w 0x19ea113c5bf044d 0x2082623c4fb09fe 0x6fc1de4b019602 0x192c36243bd8386) (w 0x45c00d4c498ae6 0xeda625c891020e 0x1e8c2bc4c4d837e 0x1e8e2ab89648af3)))) (q (q (q (w 0x10e2627c3270cf9 0x314e19d8c5183c2 0x31564218951145d 0x1c3a62bc35f1615) (w 0x16fc3744c598eaa 0xd7c2024c5b8f42 0x31762de85d6880b 0xa7262fc1b9076d)) (q (w 0x16e2630c30d060a 0x41c3df4c638a0e 0x1a8c4c54c65822e 0x21c2634c64518cf) (w 0x317c2194c6b8d46 0x16f46034c5f87fe 0x1c561a6871498db 0x31be4b4848d1325))) (q (q (w 0x1e1262ac97918a9 0xf7c54e426184c2 0x19341998b4c953b 0x5c439687a698e3) (w 0x5c61da83b70c66 0xa32396c3b701ba 0x194c60343218642 0x31d65008a7898e7)) (q (w 0x31de3638a0106d5 0x19ea63cc645046a 0x1b1a63dc6c71452 0x194c63ec9e3100e) (w 0x9b41504c7398e6 0x28a6514867c98ff 0x1b32640c3e11101 0xd8c3724a2b9456))))) (q (q (q (q (w 0x1924599436186c2 0xe42641c2310666 0x19046364c858736 0xe3c1458ae48c83) (w 0x2b961cf8a35071a 0xdb2636c57b0b65 0x286c1b94c87951a 0x322e20c86da9913)) (q (w 0xdba167c21f059d 0xc641674c8d847e 0x1b943cb848a859f 0x10d44fb86c68f2f) (w 0x1e324fbc3370c9a 0x7642194c8f8e2e 0x2012649c4031923 0x1aec4874c958d32))) (q (q (w 0xcf45fc4c9791ee 0x44c0828a3a9933 0x32763f287629937 0x24742c6857d17c1) (w 0x1b5c191866e97c3 0xd3c2264c9f8db6 0x19ba651c1fd1943 0x329636b86db084a)) (q (w 0x280a653c30f0f05 0x192433e4ca986ae 0x236c11a89249957 0x27c383807c995b) (w 0x1c1e5a18444813f 0x12cc657c45d0bad 0x32ce34886c49963 0x32d601880390575)))) (q (q (q (w 0x25ee1b9897b06d9 0x28bc65bc6b70d8d 0x32da65cc32f15e2 0x8d414e4cb78c76) (w 0x32f619e8cbb8c26 0x8d42ef8acb18f9 0x32fe29989209597 0x1b12660c63f0f41)) (q (w 0x33162eb8cc38d1a 0x1c1a5a5cb4b0d99 0x1c1e0fe81ed146a 0x2b56322823515a9) (w 0xdb2663c6e306d5 0x1bbc372888701d6 0x162c2d94cc98e1e 0xdac07988869997))) (q (q (w 0x1a342eb4ccd86e6 0x33462b285b2999f 0x334e19d81e50871 0x28ba66ac6450bbd) (w 0x10e4649840103ca 0xcf414e4cd78862 0xdfc14b836a99b3 0x13942b387a0852f)) (q (w 0x1b2266dc6c90d8e 0x337e2b38cdd8d72 0x14aa670c5670d99 0xa5c2184ce3821e) (w 0xd5c4ee8a1b0eee 0x339634886c6852f 0x2fb2673c9dd0861 0x9a44f44bed8242))))))))) (q (q (q (q (q (q (q (q (w 0x15bc3cf4ce984d6 0x192c5784ceb8ace 0x194c4924af18682 0x78c21c4ced9182) (w 0x1adc32186c683c7 0x9b434a85ea99df 0x5e42b14cf19616 0x1aa430586b499e7)) (q (w 0x33de2ab885c99eb 0x14d424681391232 0x23dc35589210a66 0x249c67cc6b50d5a) (w 0x1b1a67eccf519f7 0x7e45e84cff999e 0x2e405d868497a3 0x281c20b86da8173))) (q (q (w 0x16d2503c91d104e 0x24744138a07175a 0x2c3419089b6940f 0x7f40f680ac8643) (w 0x340611a85de975b 0x176a681c22d0dd1 0xdb2682c36b0d2a 0x221c3728d0781da)) (q (w 0x33fa684c22d047e 0x294c4fa836b0b9e 0x33e43fc87ef1436 0x33fe2dd89270d2a) (w 0x28941b585cb0d69 0x1a5440488051436 0x173467f45cb8d12 0x1a342e586c70b92)))) (q (q (q (w 0x172e34e891e8b93 0x33fe1b685cd81f2 0x1a5435a87f91436 0x183c2e489290d12) (w 0x8d457b86b48b93 0x2bde34486950c2e 0x23da2e5c54d0b95 0x1aac356892115ba)) (q (w 0xa0c1d0838c9a17 0x343e1ab88f71a1b 0x64c31f8cdd0e75 0x27744fa84391016) (w 0x1ba467c87f90fde 0x209448a891b01da 0x8d411d823f045a 0x76c687885c8327))) (q (q (w 0x10c421c836d07f2 0x217267cc9dd1436 0x344635a85571a16 0x24a40c98cf90ff2) (w 0x8d445086150b96 0x270417e86ee8327 0x4d403581d503ba 0xfe41c882b50866)) (q (w 0x209448d8d0f0742 0x33dc1ab88f70506 0x209448a836d110e 0x34443fc8a1b13ba) (w 0x344e1a086ee99f3 0x246c68688f70806 0xc0c1fc885d104a 0x1c3a68ac9271142))))) (q (q (q (q (w 0x10cc0ea81dd065e 0x3c437486e51a2a 0x1fe44ee8cf901da 0x249c0c983271a22) (w 0x185441289151236 0x8fc11682231232 0x17aa0c9c2351142 0x341a67cc3050602)) (q (w 0x33e437786e9110e 0x286c21981d503ba 0x1fb43fc87cb13ba 0x5ca688c6a90d6a) (w 0x2d40ca819b0aba 0x32fa049c09303ba 0x1d1437740b58a86 0x179424880b482e7))) (q (q (w 0x2d648c88270326 0x15942c48ac31251 0x1aa467d41938a56 0x271c54687ef032b) (w 0x64e22e8192997f 0x1fbc52989f50bb6 0xdcc34580e90d6a 0x247c4918cbf06d6)) (q (w 0x185405a854d0aa6 0x11a205ac5c91232 0x294c2ed85d909c2 0x1a2c28e86b50fde) (w 0x3dc5c687930c1e 0xdac1b9835b06ba 0x12542e48825122a 0x1d9c0b34cfb816a)))) (q (q (q (w 0x23dc1d08283057a 0x247441383571a1e 0x59c0e381629a1f 0x248456b88f69a2b) (w 0x59268bc6ab0d5a 0x32fa68cc3a1026a 0x28ea65fccfb0c1e 0x58c5218a650226)) (q (w 0x28ee03883a10272 0xdb407686e91a25 0x28ec47b83571926 0x155442e85411242) (w 0x10cc21c83f90606 0x29043fc89dd1436 0x209448a891b03be 0x228411f822d016a))) (q (q (w 0x10e2532ccbf046a 0x346e0ee8cfb8682 0xdb407686e90dde 0x246c1ab84030802) (w 0x59a68ec825122a 0x9fc13d81f31936 0x326e1d0891d104e 0xd0c1c581f31a31)) (q (w 0x23dc1d08c9b056a 0x247441383f91a3a 0x3444218438b80e2 0x1aa435a87f913ba) (w 0x33240e181529937 0x1cac380809300ba 0xd744438cf90dca 0x3c40ed836d0872)))))) (q (q (q (q (q (w 0x1cc464d838b10ba 0x1f2c4ee8a1b0dfa 0x248c35a87ed0ff2 0x246c35485ff14ca) (w 0x12542e48825122a 0x8fc1168223016a 0x8ec46082351142 0x1fdc525405d997e)) (q (w 0x48402981530e4e 0x23dc14183950572 0x2d4313822306ae 0x10e419383f901e2) (w 0x17449381db0866 0x24e65f82351142 0x271c393c7ef1495 0x24c532c36d0e57))) (q (q (w 0x2b64490409381e2 0x28945254d118d56 0x3444049878b1a3b 0x24e02e8927016a) (w 0x1caa541c3a11505 0x2b8c4dd4d1f9a2e 0x1ad43fc89dd0716 0x230468f8d170c1e)) (q (w 0x1c454188f70476 0x2d4313809310ba 0x8d4450805d124e 0x32fc116823f0446) (w 0x10e42008d128717 0x1fe44ee8c930866 0x2a0c47b88251236 0xe2c49181df1496)))) (q (q (q (w 0x347c1b680ed0dd2 0x345c54188f706ae 0x189c049885d00e2 0x8fc450805d124e) (w 0x32fc1118235045a 0x17605a8825122a 0xa0c1c88cb5023d 0xd5c68788f70742)) (q (w 0x3e40c5836714ca 0x1c4313805d123e 0x12345704093816a 0x1aac356892111ee) (w 0x167405a86270126 0x23da049c05d123e 0x21742468a89165e 0x8d429f85511242))) (q (q (w 0x2d404988a10c2e 0x24e02e891f01f2 0x15444908b2110b9 0x326c47b83f90a7e) (w 0x8b411f83571142 0x286c1b9836d046a 0x245448d86b50ff2 0x17fc07c85c9104a)) (q (w 0x247c04989270d52 0x1fa4495405d80ba 0x19ac20b86d88127 0x47e4e585d8816b) (w 0x27d41c5cac306d5 0x33f43fc87ef1436 0x244c10380928b3b 0x15c42ce409380ba))))) (q (q (q (q (w 0x2e343c984688b3b 0x3dc1ad84e10b93 0xdac2ec85db01da 0x294c2a48af706e6) (w 0x24543fc87ef1436 0x24c4918495104a 0x249a049c617046a 0x24c35a8cf51a2e)) (q (w 0x172c48c40938c2e 0x3a40c945cb8126 0x27d41b583730bb6 0x1fbc4918a1b14a6) (w 0x33f42ce8af70ff2 0x153448f85cb1252 0x8d430b80931232 0x32243fc40939142))) (q (q (w 0x16760498cf68327 0x1ad467a8d11124d 0x185c2ce89190326 0x217407888a1046a) (w 0x281c49540938126 0x17448985571232 0xd24563459d97c2 0xdca2e5c3a907ce)) (q (w 0x172c460823b0b9a 0x244c3fc8a1b0126 0x167442e45cb80ba 0x33941b5459d8b96) (w 0x33022e5c23b0ca6 0x1736363856b0aee 0x1a441ad8ac30dd2 0xdcc1b580ed01ee)))) (q (q (q (w 0x2b0c44385cc8fd3 0x15ac66e45cd8d22 0x194431f87a11377 0xdb407686e91016) (w 0x1fa4116823f0b9a 0x286c4fa859d1252 0x245448d87f90fde 0x65435a459d904a)) (q (w 0x16762ce860f032b 0x28ec0b282031469 0x8fc076873a8b9b 0x28940ca4825845a) (w 0x15c432286cd100a 0x6562ce89230c1e 0x248403881390b99 0x15242a08919123e))) (q (q (w 0x173648e88270aa6 0x24ac14181391785 0x1aa435589271242 0x24a41ab8cfe904f) (w 0x1ad43fc8a1b032a 0x4c452141958c1e 0x6542e688f6922b 0x24c2ce89230752)) (q (w 0xe4a0cac05d1226 0x28d405685cd826a 0x246e1d4834f068e 0x65448ec55510b9) (w 0x24720cac59d1246 0x1ab447b839d104e 0x24c02e8913032a 0x316a02ec59d1246))))))) (q (q (q (q (q (q (w 0x99c15a40938b7a 0x1adc31f86c6832b 0xc6c18f82208b3b 0x189c24685f6904f) (w 0x7160e28ae88bef 0xdaa445c88b1791 0x24764e389f51966 0x964124845b0be9)) (q (w 0x281e18a8a1c924f 0x287607c80f110d5 0x28ee15b80c70575 0x996005801504c9) (w 0x29960b0803102c9 0xb0e3d082c30ddd 0x17aa563c071057d 0xde2574c5bb0bfa))) (q (q (w 0x19144dc4b8d87d6 0x2f2620484449787 0x2eb25f0ca191131 0x233262dc443064a) (w 0x233a644c937066e 0x121264dc939066e 0x96415f4cb389de 0xa0c1c84cb580d2)) (q (w 0x1a423a84b4997f 0x330612982be896b 0x2f0a66ec34b00c2 0xe3263ec64518fa) (w 0xe42672c27f084a 0x1b6267bc04d009e 0xdc44dc4cfd8cde 0x1b5a1b8c6490476)))) (q (q (q (w 0xd415a4cff8cde 0xe440e7838c9a1f 0x117c23189d69a23 0x345e2ce8cda9a27) (w 0x2d1630085bb1689 0x347e1ec817b0369 0x2ff2690c9f50d99 0xd1c5d64bfd8c02)) (q (w 0x2e1a691c445088e 0x19244dc4b8787ce 0x166436a4d258476 0x9fc20d838c9a4f) (w 0x123e028848e8837 0x1b12694c64d134d 0x18942fa4d2b8c8a 0x348c6518a349a5b))) (q (q (w 0x29263138a48946b 0x18dc6574ca38506 0x1de61298778995f 0x34b2697c4090719) (w 0x2f43404d318506 0x6840c24d33817e 0xbac1e180d109f2 0xf401982e905c6)) (q (w 0x2b2a174c0810016 0x5c3d842eb8c8a 0x176a565c9850032 0x62231c463047e) (w 0x59269ac57b0b0e 0x34de051806b0282 0x12e269cca010d99 0xfec4a54d3b819a))))) (q (q (q (q (w 0x34fe01087189a7b 0x33623a8c75106d5 0x87c1474cd98c0e 0x26140078aca851f) (w 0xff40f286ee9597 0x1ec26a0c4310872 0x6dc0d8808702f6 0x1442484d4387b2)) (q (w 0x124e02884928923 0x2faa27ec05109f9 0x46c63248cb9196 0x218e4318b3697d7) (w 0x32d238ac3e50e29 0x18a425a4c658c52 0x18063008a5a896b 0x2dc23bcc34b0ef1))) (q (q (w 0x188c1904a5b86b2 0x249e31289268643 0x204a530ccf714c1 0x11442e44813879e) (w 0x2b563038ad48b93 0x33c251ac39d1469 0x11c6744b718d62 0x1c1e1f28706996b)) (q (w 0x256a674c4511a25 0x184c2ea495b806e 0x199627f86648bab 0x32e23d4cc210f51) (w 0x11e44ad4c218682 0x32e6052866e92b7 0x158a3d4c0470f51 0x5fc0da4cf182fe)))) (q (q (q (w 0x35163bb87c89a27 0x2e426a3c3d90785 0x10fc0f34b91848a 0x35261cf838e887f) (w 0x352e11982250dd1 0x19446a6c56f0d99 0x354611a873a9a9f 0x111c18a80c7176d)) (q (w 0xf0a5dbc04b089a 0xb2c1784d5382fe 0x1bfe0b486fe9aab 0x29626abc08705f5) (w 0x6ca52cc6530462 0x278c4dc4d5982fe 0x357616482f09ab7 0xf126afc7df0cf9))) (q (q (w 0x103c1e04d618816 0x17643448b989ac7 0x18743e28a251acb 0xf640bf8aae9acf) (w 0x35a607b8886955f 0x271c4fa8ac306d9 0x1b9419e8c289ad7 0x1b1a6b6c4ff0e1e)) (q (w 0x29146544d6f8d0e 0x159448e4d718862 0x191459a8bf89ae7 0x250449e88a30c32) (w 0x23ba59ac85f1262 0x271c5298cd506e6 0x238c175896a97f3 0x2fe65fc874d1932)))))) (q (q (q (q (q (w 0x2fe442c82eb10e1 0x184c30f896a97f3 0x2a2c66a461f97f2 0x227445488b50c22) (w 0xf6456246118c3e 0x2a2e2ca80188c3f 0x2c2a5fcc82d0859 0x22da64cc3571a8a)) (q (w 0x26926a2c8b50bfa 0x181e6a286130c0e 0x625fcc31517f1 0x196c00c4d458cb2) (w 0x35de55780189aeb 0x2e4c6bcc08d0031 0x35e26bdcaaf07b2 0xd5c5a44d79955e))) (q (q (w 0x24246b8893a9693 0x35c64ce88b311da 0x6ca6beca8b036d 0x2a2e55783d91516) (w 0x22ca6bfc0e91af9 0x2ccc4d54d81867a 0x360e45c890f134e 0x2476218891d0f11)) (q (w 0x236444e8b3311e1 0x24766c1891d11de 0x242a6c2c33d1139 0x286c1b5835716b2) (w 0x22e26c3c6cd1012 0x24746c28d87067a 0x2b544d4491d8c0e 0x36165f7878914a6)))) (q (q (q (w 0x9361268d4505f1 0x35164a0833d1b05 0x24f447c8c9915a9 0x323c2184c9991ba) (w 0x326419e8685191f 0x362664c893e9b07 0x21d26c5c33d1409 0x363e4d08d8d8aaa)) (q (w 0x250c47a8d851359 0x364645d83f9135e 0xcf448e85a51ae1 0x363c3038c991b06) (w 0x24343568d8a9933 0x326664c89a5127e 0x3264459855510a9 0x2adc20f89c303ee))) (q (q (w 0x74c1fc8d910842 0xbc431b8223168e 0x1a943b38d7b05ee 0x2abc1668d79049a) (w 0x26a25a3c3d90026 0x27d4362868d0bb2 0x326635a87ef14a6 0x35ee53789cb1371)) (q (w 0x2c8c64c89a71356 0xeb40878b8f0aca 0x10246b1840d089a 0x360e30383d90d3a) (w 0x250c6c5cd8511e9 0x2fbc6b3878a9b1f 0x36466c789a5127e 0x22e26c9c8bb135e))))) (q (q (q (q (w 0x27745f74d459a8a 0x365e67a8d958ff2 0x365c4788a891219 0x24742b281b701d2) (w 0x24766a28d890c0e 0x227c4dc89cb1679 0x181c48e88b5116e 0x24761fc8d93083e)) (q (w 0x1a7448e8b431b05 0x165427c491d87b2 0x176c22e80191a8b 0x33d42dd87ef14a6) (w 0x181c32288b91356 0x73418a80ad019e 0x2d1c545863705ee 0x2abc1668d79049a))) (q (q (w 0x26926c1c3d90026 0x22d46c9c93d1b2e 0xbdc41683f91b06 0xb346bc824d0c6e) (w 0x24741ec8013155e 0x4c55782cd049a 0x1a745a38a8b039a 0x24763528d7907b2)) (q (w 0x35b26c1c2351b25 0x9b41b183850376 0x23645858b71137e 0x107c4f787cb0ea6) (w 0x23d450287ed0ff2 0x23c43548cf50b76 0x207446f88ef11ba 0x10c26b6c3f91b06)))) (q (q (q (w 0x22dc45186a90f1e 0x2b405783f91ada 0xbc41938315105a 0x83c303891d0446) (w 0x4c55782cd049a 0x1a745a38a8b039a 0x1e3e3528d7907b2 0x7343c78a071725)) (q (w 0x4c34e8b471516 0x17623c7cd7907b2 0xbdc17886370446 0x2e4c1a58aa6923b) (w 0x1e3c5624a078026 0x311459e478f87b2 0x21141e0889f07f2 0x20b4451860f1176))) (q (q (w 0x2a9e45a83d9064e 0x227c5a3cbcf1679 0x88c30788bb108a 0xb3412688b505e2) (w 0x1a9444e83d9155e 0x2abc166824d154e 0x2e42553c3d90026 0x43c5c74b9184fa)) (q (w 0x52436288590aca 0xdfc1c282a10d22 0x1fbc4f7875313ea 0x1ad450287ed0ff2) (w 0x236446e86170d5a 0x1fd46b2414991de 0xa743a686f914a6 0x1fe25e7c617046a)))))))) (q (q (q (q (q (q (q (w 0x18743568b3d052e 0x5245e7893d1216 0x32ec3a58a688293 0x23cc4d3890f0d5a) (w 0x2a2c0e680ad0292 0xc9c41687670c6e 0xa1c14482f105f2 0xb3412682670436)) (q (w 0x1a941ec8013155e 0x2e446bc8aa70d3a 0x52630f83f90f1e 0x88c4878d7f1511) (w 0x1a9447981490442 0x2abc12689a70c2e 0x1e3c5c88aa707b2 0x4c30f8d790ece))) (q (q (w 0x26ba143c69d059a 0x1a741ec8287108a 0x184459a4287859a 0x6427c845d08d6) (w 0x88c074810f0346 0x18466be81cd0442 0x184c5f78aff0f11 0x33c30882868e97)) (q (w 0xc5454581cd015a 0xc9c41682ed0ece 0xf640098aaf049a 0x2e446bc869d0d4a) (w 0x1e3c0a482210c3e 0x15940db4287859a 0x3264544861181d2 0x103459b891103fa)))) (q (q (q (w 0x250a545cd630812 0x1c6257fc9a90e96 0x340406a802d178a 0x1fbc4f78a530ffa) (w 0xd5c5448b990fda 0x24cc49688f90d5a 0x2cf259ac74b1052 0x242c5e2cbef13d6)) (q (w 0x2adc0578b35127a 0x62c5458aff108a 0x18741fc851d041e 0x88c14382f70c6e) (w 0x93430f81490442 0x4c1ec82cd155e 0x1e3c5c88d79154e 0x1d4c59680d09517))) (q (q (w 0x28143fc850703a6 0x1ab459e87df0d0a 0x237446c8d67067a 0x23d46b18845156e) (w 0x18741fc8a8b11de 0x88411182f70c6e 0x1a94143861f0292 0x9343c78b91154e)) (q (w 0x4c55782cd1af2 0x51469f428787b2 0x1d4c3fe82a301aa 0x28143f687f913de) (w 0xcf43568b3d1512 0x358c4228941121e 0x26bc30b89591096 0x88c14388f3134e))))) (q (q (q (q (w 0x187c1fc81490442 0x1a743c78b91154e 0x83c0c5851d0d4a 0x2abc1668d79049a) (w 0x35d44d7414987b2 0x20b43c7c2f7050f 0x4c55782cd1af2 0xa1c17c4a8b87b2)) (q (w 0xf6455782cd1af2 0xa1c12288ba850f 0x3bc0dd8cb4954f 0x29c44d64aff81f6) (w 0x266c58d8ad70d6a 0x47422e84830a7e 0x542cc81b709f2 0x2fe40678019001a))) (q (q (w 0x1d9c18a81cd06aa 0x2a2c4d783c1078e 0x92c17682450446 0xb346bc824d050e) (w 0x5241ec8013155e 0x5244c88aa70c3a 0xb346bc824d1352 0x35e43c783d9155e)) (q (w 0xa1e1ec8aaf059a 0x1a14151850713f9 0xbdc17886370446 0xa7413382208907) (w 0x22e45e2890e89f3 0x339a3c7c60f1282 0x16442dc49fd87f2 0x2cf448285491212)))) (q (q (q (w 0x27f630789fd0ff2 0x3a407a816710bd 0x24dc47c88dd1512 0x33c1d5860f13fa) (w 0x92c1938767018e 0x35d417c82f70446 0x358c0a48aaf0f1e 0x108c50383f9108a)) (q (w 0xf641e08ab71af2 0x1e3e0098287059a 0x29a421b8aff1511 0x27bc4ee88ef0ffa) (w 0x1fb43fc82230496 0xcf43568b3d05f2 0x262c4858d750c3a 0x22d44be8955127a))) (q (q (w 0x281c057878f134e 0xf041fc8423156e 0x9341438d63108a 0x4c55782cd1af2) (w 0x24c2143c14907b2 0xfe4562454f8a9e 0x1a54344837e8f1f 0x29c627981b293fb)) (q (w 0x23d2545c8690031 0x300c5984aa78496 0x20a4499892d11f2 0x1f243a58a1b126e) (w 0x1adc1e085d907f2 0x184c322868d0d72 0x2cb63c7874a95ff 0x4c5d6840b1589)))))) (q (q (q (q (q (w 0x185c4c54b3587b2 0x1d942064bc5915e 0x6da3b2c449089a 0x20b459a80e91516) (w 0x35e41ec8013155e 0x18745444a8b859a 0x88c6b188f51222 0x4c41682f10496)) (q (w 0x2a2c1668d7907b2 0xf645c88d631176 0x21a40db4a8b859a 0x2a2c4af8019023a) (w 0x20b4178824b166a 0x3455783d9002a 0x5246bc82cd0026 0x52412686a69517))) (q (q (w 0x92c6bc82870d82 0x2abc16682890442 0x35bc1bf4b3587b2 0x1e1c3c489ef13ea) (w 0x88419382670862 0x6ec5174bcf85e2 0xcbc35c85730ffa 0x1b1c3668cb71ade)) (q (w 0x1e2c40284310866 0xdac3b189d513de 0x2adc0578bcf0446 0x206c45d83c107f2) (w 0x229445582cd0026 0x227c1ab8b91102a 0x93414388af1146 0xf6455782cd1af2)))) (q (q (q (w 0x2a2c5c88b350292 0x300e0d289369157 0x1b9431c8c61186d 0x2bfc3634c378cfa) (w 0x361c6b384df100a 0x2d1c48582eb0c8a 0x201457e42eb8c3a 0x2bfe3b489d513c6)) (q (w 0x2a2c59a82eb1155 0x35e41268149050e 0x83c1ec82cd155e 0xd5c3c78bce85d7) (w 0xbe449e890b0c6e 0x22ac1758223046a 0x2abc1668d79049a 0x2cd4545828707b2))) (q (q (w 0x1ab45d78b3c85d7 0x18dc5e748ab8c3a 0xf041fc824b05f2 0x15a43324baf859a) (w 0x312433e81bb0ccb 0xe1421b8c290d8a 0x27743a989f50e2e 0x1fe43f787f513de)) (q (w 0xd8c30e8b990fda 0xfe45d7868b0d22 0x211c4aa820f0782 0x18dc17883271316) (w 0x88413383d905f2 0xd5405782cd0496 0x92c17882210626 0x35e412688ef1216))))) (q (q (q (q (w 0x5241ec8aaf059a 0x2cd45458b91050e 0x10b45624baf85d6 0x2cd454580a50146) (w 0xc4c1aa442d87b2 0x2a9c5e7c2f10442 0x35e416683d9085a 0x10b61758a8b1722)) (q (w 0x434553c55110b5 0x6448284f3036e 0x236412582f10196 0x35e40a482eb166a) (w 0xf641e08ab7155e 0x172264cc013059a 0x114426b84a30cca 0x175c02281bb0d8a))) (q (q (w 0xe14150869106c6 0x99c11b88ab13fa 0x19f4176822109f2 0x27d438b84830d0a) (w 0x74c4f7875314a6 0x1fb43fc87ef0fea 0x83c3568b3d140a 0x2bc322833d0c26)) (q (w 0xe14345837c85db 0x8dc2338cd486fb 0x68c2dc43858c26 0x6dc27980188347) (w 0x151c47644838346 0x3262241c8e90906 0xbe45e7842d05da 0xf641668d790496)))) (q (q (q (w 0xa1c5d78a8b1722 0x363c3a589a485db 0x8d4478442d885e 0x19966c584f9934a) (w 0x209c14888451175 0xdaa3a5c2cd0442 0x1f2450d8c7d0d22 0x88c1258bc3113a)) (q (w 0x1d2e45a88b70e96 0x2152455c56913ad 0x22de457810d0aa2 0x20b449e823511b9) (w 0x2f0e1ec822305e2 0x2f3e1bc810d1569 0x27d4362869106fd 0x1fb43f7856513de))) (q (q (w 0x1ab40868b99036e 0x2cca1d7c8f9075e 0x23bc47888d90c8a 0xdcc3088ac29933) (w 0x1e244e389f506d6 0xfe43b38d8917de 0x2692308c3271932 0x10b66c2842d0c8a)) (q (w 0x93414386111589 0x4c55782cd1af2 0x1e3c6c4461187b2 0xd5c3a88cd8996b) (w 0x2cb448589a504da 0x18dc65a833d1932 0x934143861105ee 0xf6455782cd1af2))))))) (q (q (q (q (q (q (w 0x2fbc4f88be48c23 0x23bc48583c107f2 0x10dc2d58684965b 0x1f343e589dd0fb6) (w 0x238c25984870bda 0x31c0d18d710906 0xfe43b38ab7036e 0xcf430383c1078e)) (q (w 0x18dc14a82f1182a 0xbe427584f31966 0x5242dd8d770446 0x8d446c86b104da) (w 0x184427c8bc3165a 0x2abc1668d79049a 0x23d41ec8013001a 0x2f0c27c8b2d046a))) (q (q (w 0xb346bc824d0c22 0x68e1ec8013155e 0xf0418a8cff17f1 0x68c12582f1182a) (w 0xf6400982cd1af2 0x2e4c3a541a3852a 0x120e52289de862b 0xa1c0d183d90e95)) (q (w 0x35e455782cd049a 0x29c227cc61f07b2 0x91450382f902ee 0x187c18a876709f2) (w 0xb346bc824d0346 0xa1c1ec8013155e 0x56c08e41a39aee 0x204c5d680d1036e)))) (q (q (q (w 0x3400a8c5b064a 0xbdc27588690292 0xbc4125821b1aee 0xf646bc8013105a) (w 0x1d9408e415b859a 0x56c20681fd036e 0x21a4275824b0cda 0x20b46b182f705e2)) (q (w 0xb346bc80150346 0x5241ec8013001a 0x10240ad411d9aee 0x68e6c888ba82b7) (w 0xc5645d86651785 0x250c322842d11dd 0x68e18a88bb0346 0x6dc2da810d17d1))) (q (q (w 0x26445918a0503a6 0x13cc27589431352 0x92c17882f9064e 0x934336815b0346) (w 0xa1c0a48013155e 0x107450388451aee 0xf646bc82cd023a 0x6da08ec3d90f1e)) (q (w 0xbe43b384f3116e 0x4c44e824b05e2 0x99c1d78bce82b7 0xbc411089370ece) (w 0x56c1fc824b05da 0x2a2c59a82eb0782 0x5246bb811d1722 0xf6400982cd1af2))))) (q (q (q (q (w 0x1b0435382870c8a 0xb346bc8149049a 0x68e14383d9155e 0x35e41268baf1279) (w 0x2a2c1ec8aaf059a 0xf040ad81a3023a 0x35dc08e8b9105d6 0xf641668d790292)) (q (w 0x526286867a823b 0x56e688841b0159 0x68e28286d71309 0x181435486f51a49) (w 0xa1e1338d2e849b 0x2782175caeb19e9 0x48c1c142ed93ca 0x356c3b4412386c6))) (q (q (w 0xebe1d38ac6862b 0xe0a206c335145d 0x286c4f0441d81aa 0x13e6180829e885b) (w 0x355a282c2511701 0x9b41be45ab84a6 0x181e0f286f28b6b 0x184602d87030ddd)) (q (w 0x2d7230fc1310721 0x1c0c02d4665821a 0x1bd61af837e8d4f 0x110a3a5cd6906e5) (w 0x1934363476583f2 0x1f3618487568f1f 0x1f6e32585770d99 0x1b32409c22513ad)))) (q (q (q (w 0x192c6a648b78c96 0x279610889e8930b 0x2cf24f4c6a913a1 0x15746104a058c1e) (w 0xedc2188c5f0d92 0x281e26489dd13ea 0x33ea538c34903a1 0x2ec3414a8b83ca)) (q (w 0x2b1e1fd8430955f 0x165c2c085931115 0x16542c18980965b 0x14aa59ac98f112e) (w 0x1a2c63c4b5d88e2 0x304c21c4b818d0e 0x2cd25d7c68b1727 0x1d441514bc38b02))) (q (q (w 0x184c60347518d16 0x184c2ec4bcf8c92 0x2f3e3448bce97f3 0xaf2603c57f19e1) (w 0x14aa609c0c9019e 0x17762ee8c1588ba 0x196412f847b0bc5 0x21a401c81b698b7)) (q (w 0x622434c08d05e2 0x32660d681b70ac2 0x270a4f3c9e706d5 0x68c05649c38346) (w 0x2b060d18ac0815b 0x7ca548c1a31521 0x68c53041f38346 0x2a560d18a9494c3)))))) (q (q (q (q (q (w 0x2ada54dc1a31535 0x68c5d94ab78346 0x1d9e0d187669767 0x624afc1a312bd) (w 0x68c41640198346 0x2d0e0d18b42905b 0x3a00bc1a3002d 0x68c5f9400f8346)) (q (w 0x2b960d18ae497e7 0x2eb254ec1a31539 0x68c3834bad8346 0x28d60d18a348e0f) (w 0x246a659c1a31a45 0x68c0e2491b8346 0x32d60d18d34838b 0x2eda52ac1a314a9))) (q (q (w 0x68c08e4bb78346 0x56e0d1815a823b 0x10ca0d1c6871705 0x643de4b83945a) (w 0x339e2b2852a99b3 0x2eca67dc69b131d 0x14436d86d71972 0x339e22e8ce69973)) (q (w 0x226267fc5850fe5 0x2232691c9a30b22 0x1ca269ac9890b22 0x1a844d44d3f8d0e) (w 0x356e2a889909aaf 0x359623981190a55 0x1e826b4c0190a05 0x14aa6b6cd4b196e)))) (q (q (q (w 0x155449d4d7188e6 0x35de30d88a89aeb 0x33fe446859919fd 0x262265ec2671979) (w 0x2bfc1b54d798aa2 0x35f634d893c95ff 0x26ae4d58ad91331 0x26326bfc69d130d)) (q (w 0x26ac6bf8ad90d3a 0x35fe2a886ab0d52 0x25946c1c69d12dd 0x35fe2ab85511afe) (w 0x1a846c2cb811329 0x362635589871b0f 0x2b644c686a11349 0x15443548d891702))) (q (q (w 0x1a844b549a59afe 0x35fc4d289651702 0x22a24d2c5570aa2 0x22c42998a870aae) (w 0x26824d2c9a50d56 0x200c57c4a878aaa 0x3c00c801a9007 0x1a6c4d74af9802e)) (q (w 0x3c00b8cd89aff 0x2dde5bb89ae99b3 0x2c3428a828b0159 0x356e3508d5a9b13) (w 0x5c6c5c45b0a65 0x32d62c38cb5001e 0x16546c7c583002d 0x14745968b349b23))))) (q (q (q (q (w 0x186c307896a965b 0x364e20f8394966b 0x2be26cbc69d121d 0x1a744d045938b26) (w 0x366e34e89409b33 0x231a6cec143129d 0x36740a18d9f95b2 0x3686350890a9b3b)) (q (w 0x1aa46ce8555133d 0x36763308516933f 0x265e35486ab132d 0x261a6d1c69b1329) (w 0x369e3558da58aa2 0x29243d1c5510f45 0xa0c34e8da79b4e 0x29244704da9934a))) (q (q (w 0x266c4d282830286 0x13f42f94dab8d56 0x2db444a45f98bf2 0x175c07480f108ba) (w 0x286c3e28a2506da 0x34fc3228809100a 0x1a2c4cc89950c1e 0x267e355899f0d12)) (q (w 0x25ba5b6c6d71b55 0x155c4b54dab8aae 0x8b426b85c89b5b 0xdac2eb80f301d6) (w 0x20cc50d87c506da 0x155c404880518f6 0x1a1c3458d3f0c8a 0x2cd46d58dad0d12)))) (q (q (w 0x267c56c8b6d0cc2 0x267e350851d1b52 0x267c4d282831b4d 0x14cc24688fc933f) (w 0x267c0a186ad17be 0x24346528b2291fb 0x23f647e86a90d5a 0x1f524cfcb8f1581)) (q (w 0x186460049a58202 0xe8465f46198d12 0x30060ef8bae96db 0x215443a8b8110e1) (w 0x28a43634ca591fa 0x1453 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(7,14631403653),(11,14631403667),(12,14631403683),(13,1008895386771816544),(42,89464347758918368374235141),(45,9740205143287027277828),(46,837725059920863261),(57,900812294115631236),(73,2048768509300306193827614299308036),(79,1582216129874555527191914881269764),(86,95668115996806),(90,140203236270255),(92,1657384043479703561),(111,124824616366432827151122451),(142,102815948365981),(143,13909331477518141374500),(145,11437512780695071825939),(150,10256777031044749778962),(160,963870386419851410),(164,13577299093589848760393),(173,56524071293054690715107462),(184,28683330126454147512456834814838538996538088325138),(185,10883930309550351187974),(193,120960977428627),(201,207261498900500),(202,6789194545579271716903),(203,85838345315541998721253396),(209,1711436585864273949),(210,995364242830393397),(226,797232802361991302),(232,435807185773713844138603446325),(241,1441205211434975257),(249,1013405584475758726),(275,13134568226422339739683),(294,56631627259949),(304,69217681669002059599462444),(306,1026919682362613907),(313,10846928735012546469922),(314,10847144907794660253730),(315,10847144912193109418018),(323,869297544769232935),(326,819750800968704162),(327,1035923583283822759),(328,1035927981531660455),(329,1035927981531652258),(331,130870573697653067947089961),(343,6235751686022798426260),(353,65798611401359282513404559324264660998),(359,11544125607),(363,63144820948320800601846590331817443373),(372,296760788041313190439944448717391366594693),(373,563017030879207465),(374,196266785415204),(394,1391671665398423588),(395,1076457628526428294),(400,69823915659915026832359586),(424,797232803100295327),(432,14499438109751106387972),(434,119988322832710093093519364),(440,3800484171886946000916),(446,1396149973036613654),(450,13134644785965663854597),(453,14020912673430140526628),(471,70125113944014424292753561),(478,94905178111042243969409047),(514,11437512782895236112425),(518,144294678971646624732516993322805295824902),(525,842274297670394025),(526,93696104699460626340290579),(534,238048227270692),(543,1947304454500553425822304321011718),(551,89070240825411),(554,1860053724232704050),(556,887298196832829572),(557,109412279795844),(561,107598235323386771469148165),(564,11953868503918762827780),(575,1026937276964864197),(576,1026932878649892996),(577,176475307679764),(578,1026937276964839556),(581,179226167279687),(583,14362935495),(584,15436677319),(585,15436792007),(597,4612235504314728464413),(602,8449545644995675234437),(611,14942340130748496445506),(612,3383611),(613,923326993851793540),(615,869299743993495686),(616,15034024021),(617,89070240825351),(635,9334975845334053494932),(636,89464347794952113531158536),(638,128107467563177),(640,114912656949392),(641,900808995714924616),(642,7121289988699246108820),(648,12396644407632368042000),(651,140203705983159),(652,123159329734800),(653,15052948535398095282194),(669,1761415),(679,900825484295143449),(700,2150173130585465956269840052797468),(713,9335061429124230455392),(718,208915598762085),(720,15034138709),(725,71333560125763489614766213),(726,7822230225905956069522),(730,11437445230550092947478),(738,14905446649199623692322),(740,207996898847158477818741964804),(741,14020912673430744506413),(742,7010591510957521100953),(744,17047609518),(746,111232096331939019871346729),(750,881479806750249127858311807012),(760,1144041314314805449),(763,8781690628810659405990),(764,1071983719269867686),(768,13134568225872584286281),(771,1012664271464551554390421651462),(776,1582206226354241226135316910358532),(780,107598788725701835930017828),(783,828762947891437715),(796,1603340298196131876),(800,13134563722822712401961),(803,7971868418978875625020946746196004),(818,7121271974300132548761),(820,1648378493627318318),(822,17047609574),(823,16040902830),(824,15034138836),(844,15532708014095745040434),(851,14647039066893768007684),(878,2028404381750012634529708617285636),(881,13134568226422339821604),(882,14499438098204019703812),(883,1825580282690812405835944039596036),(884,14647012050793696116740),(885,14794586003383372529668),(886,14794766178158820032578),(887,14610172612439680614406),(888,15089733908562725355524),(889,15089787958356128956422),(890,11437512784544772055078),(891,93394131737694472273362980),(892,3481897),(893,11400650838089163898900),(894,3547417),(895,15237708729900702588978),(897,3252489),(898,3350793),(899,58337460022478833164984454),(901,3350797),(902,15053020601789300105250),(903,14462598659850004201478),(904,15385134061506068627506),(905,14794640053176776130566),(906,8707732492637753811089),(907,3481969),(908,1703885825068828578298268649308164),(909,3252501),(910,3350805),(912,3252503),(914,16020111928430140967780360),(915,27918254181),(916,208915598884965),(917,20737605733),(918,28683330126454147512456834814838538996538088325143),(919,3514653),(920,3547421),(921,108861718585430),(925,11419197076555677939049360733958707010131013451780),(926,8560158545546373832840),(927,3252517),(928,3350821),(930,3252519),(932,3350823),(933,983017480915911201266231123974),(935,3449129),(936,35969380295019720815706120),(937,3547433),(938,3219755),(939,2150098839976533167854894152990724),(940,3350827),(941,3416365),(942,2531629),(943,3481901),(944,3547437),(946,58337681405931764137042073),(947,105015240040582),(950,108203214782563847118823462),(951,1387155418434150429),(953,1148545463831879849),(955,3547447),(956,6789181034780523896965),(957,3416379),(959,3547451),(961,193137688850243785514731831302),(962,774708206148550700),(967,208915598884909),(968,3187055),(970,3252549),(971,212947450041573385342862540804),(972,3252551),(974,3514697),(975,14499618272979467206722),(976,14610298737421724516418),(977,14228717593),(978,756693807639068712),(979,15053020595190753755202),(980,61146678563863869729240144123164606480),(984,139648849559684),(985,3449173),(986,8818588603513530818696),(987,855785096552456355),(988,1026909785281298532),(989,729668911339962396),(990,963859390498111574),(991,954852191243370580),(993,36874525160252848241590292),(994,3449189),(995,3121509),(997,3383655),(998,2150098845114467901217068145491972),(999,810737003167514676),(1002,864780198695960640),(1005,208915598516253),(1008,819744202422255670),(1009,729666712316706840),(1010,15237560108916392214578),(1011,1134996176338190460),(1012,63144577091456966753701091441725644806),(1013,8154447273364171366557),(1016,65893984305373307922112576),(1017,119860996178004),(1021,65894279507321682803384404),(1022,11437512784544503603222),(1024,94568201232428),(1025,8412471988114417926172),(1029,119697676230353639839383581),(1033,144294678971646624732074235431289633161220),(1037,1026913082406707240),(1042,93546062451159088094922321490890741462446934415548422),(1043,105015105847459),(1046,58337570675921678262050950),(1048,855787295844196525),(1052,864796144097034298),(1054,62870636635070970534658181),(1058,1148521271623344298),(1073,1144006124372000887),(1076,507612242114560930430376452229),(1091,14647012061241271173124),(1093,119860458913820),(1098,25234210844),(1107,13423018081),(1109,170158797617887948390144828074001111760900),(1110,119860459012136),(1115,208915598639181),(1123,15034024088),(1125,119860459044908),(1136,17047290008),(1139,119860459110452),(1150,7986389017),(1153,119860459126838),(1162,7859141738347287961736),(1163,118210788843673),(1165,58337423101966889293914246),(1166,7221003337553885376090680167538786),(1171,8523427179288354660498),(1175,17047404641),(1178,119860459208768),(1187,17047486678),(1189,4353710854812477866004),(1191,15034138776),(1193,123157517369398),(1195,963859390900879492),(1197,76170185836009530773053573),(1199,58337570702943275355152518),(1201,109963377287222),(1210,120960507445400),(1213,119997251088368065889599494),(1216,138553096503420),(1218,208915598680141),(1227,15436791927),(1231,4462595634782173150775706433781894),(1234,58034416793731346417614912),(1237,1135017615338291286),(1240,175926223028269),(1241,1441187618846335021),(1242,15436906601),(1243,1071984270166909129),(1244,1603340847884836900),(1245,208915598630941),(1246,15034138824),(1247,13208337187768711438383),(1248,837765198806908986),(1249,1013405584475791494),(1250,584365431650461100515561529484),(1251,3416373),(1252,3088693),(1253,3088741),(1254,3121529),(1255,25569443944),(1256,563017031550337128),(1257,208915598770235),(1258,3449141),(1259,2150158270771006118228631549427716),(1260,864796144299327633),(1261,11437661434119002185778),(1262,3547457),(1263,169328482099220),(1264,169328750534692),(1265,3481957),(1266,12961311711839042777250506621497425924),(1267,32644834507279761295163428),(1268,563017030879215719),(1269,3088705),(1270,207262304419872),(1271,3383607),(1272,2629943),(1273,3088695),(1274,3416445),(1275,4612235493320216125472),(1276,209461327675424),(1277,71333560170801135491588236),(1278,1396170314471628838),(1279,169328750534676),(1280,3121461),(1281,1387164214124494889),(1282,25233760311),(1283,39556538327808695674283825198311376573608136949766),(1284,855787295844049043),(1285,1387164214124494893),(1286,1387137825644060713),(1287,1711489362825265260),(1288,886458763938104537794700689430),(1289,1387141124380270633),(1290,117661166641224),(1291,3121467),(1292,17114341559),(1293,3547445),(1294,954846687443263509),(1295,886400735498763035597200613417),(1296,3449143),(1297,1071983720276500646),(1298,3449209),(1299,855785096552325267),(1300,4612235518062315241520),(1301,4612172457769041264672),(1302,2089023),(1303,2150158270771006118235229424582662),(1304,12147720276),(1305,833265447134036008),(1306,7121289989798489202822),(1307,6287965451343852906103033670590514),(1308,8412440461270913384512),(1309,8560118005452542083217),(1310,954858789118541908),(1311,25233899623),(1312,25233776741),(1313,7859141721854412218504),(1314,2629941),(1315,69218419556783805007446152),(1316,1040449724912836774),(1317,25233899621),(1318,7932928714642595979400),(1319,1711436585125978141),(1320,17114341563),(1321,3416421),(1322,869292046204256390),(1323,531481387657101348),(1324,37783433323401100503883788),(1325,1387141124380139545),(1326,8707903660212067082409),(1327,828762948092846230),(1328,828762947555868816),(1329,10293634499191645536262),(1330,828750302635278469),(1331,869295345141883030),(1332,11437512784544503603238),(1333,31435797993673398709297188),(1334,70125113858429536483459204),(1335,3080295),(1336,3914933431841384573769679532195893),(1337,1387138925356941332),(1338,37783433354957087979618372),(1339,725165861937872960),(1340,208915598639163),(1341,1711436583582261277),(1342,531481934996832288),(1343,127008023060630),(1344,88521357598816),(1345,70126220757662197494259848),(1346,1148519072331456662),(1347,138553498501145),(1348,468404601373360148),(1349,175928370536465),(1350,20737605736),(1351,70126146975189502417723528),(1352,6936818033366131671174),(1353,71333560175304735051776163),(1354,7010586999660439797894),(1355,869297544769233046),(1356,8560118009301034098824),(1357,1148524020670529670),(1358,77076142272406910624071814),(1359,7859033637662579933320),(1360,6899911046515867852950),(1361,1148521271623278762),(1362,1148520721666203798),(1363,100065759371318),(1364,869298094726308013),(1365,7121298999747529793705),(1366,842274297670262934),(1367,13577299091387066753033),(1368,968378385838825631),(1369,14362542165),(1370,105563317510208),(1371,1148522920890466438),(1372,846779546565206189),(1373,855786745685713050),(1374,11585104753182225391642),(1375,846779546565075101),(1376,6899906537417474179206),(1377,208915598639155),(1378,855787295844180131),(1379,1441187618846335024),(1380,31435797993673398306619428),(1381,17047437516),(1382,1441187619047350281),(1383,70126220901794979903774873),(1384,169882936098924),(1385,17114259615),(1386,13134644787066249322537),(1387,1040449724912951449),(1388,15503909065),(1389,1582191373794443236556237485244420),(1390,14429905049),(1391,8560248627436069265541),(1392,1044962120432017577),(1393,175932665503806),(1394,8523265057397478129798),(1395,14429708441),(1396,13208400242012121243686),(1397,207266331443308),(1398,17114316911),(1399,869299193029795985),(1400,2535571098588731946571302363709446),(1401,869298094726373530),(1402,1387155418031357977),(1403,55531981414441),(1404,123159933714528),(1405,89464311135655545251635236),(1406,114861087508179586827198500),(1407,37782916828106973113630756),(1408,1396215947962236935),(1409,4612235516959917588528),(1410,4612172442925231693872),(1411,140203706032315),(1412,562985691509088301),(1413,11437445230550093021225),(1414,1040457422434017446),(1415,968375087236694169),(1416,940942028867007175288410570788),(1417,65893320186543012744208532),(1418,12483649703),(1419,71334187369106840803901597),(1420,1144032516341809175),(1421,1144032516342227063),(1422,455615133428830169469295992983),(1423,8117414157133615824917),(1424,968378385771602073),(1425,17047535735),(1426,207261901692964),(1427,968378385838825625),(1428,175926222888992),(1429,175926222856224),(1430,121510330073116),(1431,118210789040281),(1432,11363649243207575085076),(1433,32644797613767974040444964),(1434,15302459497),(1435,17047142519),(1436,1040435979876753577),(1437,102266461061291),(1438,25233784887),(1439,71334187369105191335133341),(1440,108203214782563847118823494),(1441,869292046472691846),(1442,108203214751036999385817126),(1443,57178296066084),(1444,11437373172956055117849),(1445,4612172464367923232816),(1446,4612235516962534981680),(1447,117659959255191),(1448,169328482099236),(1449,206725233164392),(1450,1026943871617933408),(1451,14056905430107817787428),(1452,37782916828106975730884644),(1453,109964048375872),(1454,1031445275242733716),(1455,17047396476),(1456,139652809531549),(1457,17047134308),(1458,17047134332),(1459,17047396404),(1460,17046880342),(1461,109962706198572),(1462,1040432130579177622),(1463,17047724116),(1464,886458763938104537795170590761),(1465,17047027817),(1466,17047724129),(1467,17046667289),(1468,11437512780696078565398),(1469,10920927384338698674184),(1470,139652204601369),(1471,17047134292),(1472,563015381141594153),(1473,175938973736992),(1474,1711436584387567645),(1475,9334921800491069710505),(1476,70125113957525223174881433),(1477,574474001110919072967835328665),(1478,6789217065776431997076),(1479,66497856833785376866992273),(1480,1040434329870999715),(1481,2398315447853504561184),(1482,1761303),(1483,17114292407),(1484,25233899561),(1485,106115691372688),(1486,106115422715932),(1487,20737605673),(1488,17047404629),(1489,13577290084191100805168),(1490,563014831855960156),(1491,208915598639149),(1492,864791744037437504),(1493,62870636635070971071570060),(1494,869290396399935622),(1495,4390617852658932023328),(1496,123708548317329),(1497,1148522920622030982),(1498,17047486549),(1499,7121289990347640987785),(1500,1603340847750594596),(1501,7416419872882147139732),(1502,46850487745575044143079474),(1503,13577290084189959725097),(1504,55617339931263982684496008),(1505,8154447286004326498332),(1506,1026937274548166740),(1507,14429659283),(1508,7121289991998519304368),(1509,563014831587500124),(1510,57178296066068),(1511,1603346895064113193),(1512,7121289985950198505625),(1513,9408708775136103604384),(1514,869298093987987519),(1515,8412471985915394564120),(1516,123157516820534),(1517,17046896725),(1518,56825896815999337094086801),(1519,14362787959),(1520,106115154280476),(1521,1441187619047579689),(1522,11437445230550093045801),(1523,123155503644757),(1524,15033630805),(1525,815240603533221972),(1526,14428987415),(1527,175926223028265),(1528,1387155418031472665),(1529,76471679362600695548346502),(1530,13577952160616062713904),(1531,12752093228),(1532,13134568224772870971428),(1533,139102986403949),(1534,108203214751036998446268454),(1535,169878909075504),(1536,35969122094648633659260957),(1537,8154415749262129758261),(1538,2089071),(1539,123709756498077),(1540,4462669910881450200907157702066316),(1541,14228635732),(1542,14227767359),(1543,17113669695),(1544,13577952115535817203760),(1545,8560230603689764896913),(1546,120960574455877),(1547,49187399129987718660769329979488223240),(1548,6936804533563640938629),(1549,1441187618846269481),(1550,1441187618846138393),(1551,10921269685947455553572),(1552,63140865323836744350787136037151031302),(1553,1139514621720789020),(1554,15237830327094399754299),(1555,8264956587270854148140),(1556,10920940892388331929605),(1557,1441205211435089949),(1558,105564659392553),(1559,100067638698036),(1560,1148524020201087126),(1561,139098422280216),(1562,1148524020201087142),(1563,2256099854020012650277032631168347355433675373613796081668),(1564,10920940892388331905032),(1565,138550612820068),(1566,1441187619047464985),(1567,59243748473242993550229637),(1568,7261909810680061145035885890830374),(1569,980472087565787576298069237766),(1570,207262304419888),(1571,202317388120143),(1572,1711436586065502285),(1573,8264956585624875040796),(1574,94905178124557991190716439),(1575,1657421977034260584),(1576,1441187618107891729),(1577,1441187617638129681),(1578,554629177676250378731163729936),(1579,11437445230550361497641),(1580,11031504262140027600902),(1581,1044961021390069893),(1582,13134568228071808999492),(1583,96725650673923516201844767),(1584,10920972448372451778596),(1585,123709823385681),(1586,8449514110450958409861),(1587,116560380067924),(1588,954862635194359892),(1589,99516003680280),(1590,123709756711072),(1591,8523404677778193956936),(1592,4612235514761900826665),(1593,37783433336941040000933929),(1594,169882935853115),(1595,4612235516959112183844),(1596,4612235513110821486633),(1597,4612235518062315241552),(1598,563017030543646756),(1599,89464348038150891925479432),(1600,7121294495048188510236),(1601,463926290647719977),(1602,824258248752439446),(1603,531481934191542292),(1604,954868685662224433),(1605,17114341535),(1606,11363649242107861958661),(1607,202864257908784),(1608,1441205211435089951),(1609,1441205211435032607),(1610,14056968488198980911154),(1611,1135009372893569078),(1612,465521675725584822268471689356),(1613,963875884916981809),(1614,11400637341584805478450),(1615,2089190),(1616,7121289990348245041297),(1617,1040449724912951465),(1618,9298185926233832742965),(1619,274846265099387898051130687494),(1620,1387164214258737193),(1621,13577299091390623776813),(1622,8412553066102185599013),(1623,13135149241901763043426),(1624,7221052862712165347956814435360866),(1625,58337681405931763667280006),(1626,1013431426824724693),(1627,25502392427),(1628,140203169210551),(1629,10920927384338698674214),(1630,10921224648303525142569),(1631,1040432681274646678),(1632,70124486732196270763475077),(1633,1711436585126092892),(1634,940942028867007175288410570820),(1635,107605761626497342771732516),(1636,419240837358325359305714266051415610802180),(1637,123709353623709),(1638,119997251088368065554096134),(1639,13134635782615975370820),(1640,15100805213),(1641,1441205211434917905),(1642,13134644787616005259300),(1643,435579043897361967706576557386363226685446),(1644,119861130395734),(1645,980563363679120083354257047618),(1646,8560118007651766509701),(1647,208915598680155),(1648,1711436585126076507),(1649,990909029164490905),(1650,1148519072331587753),(1651,117107921231941),(1652,2150185509078721673959301611405318),(1653,118781573940590636859768898),(1654,8412553061708635938874),(1655,208915598762029),(1656,120960977428637),(1657,120960977199261),(1658,25233776681),(1659,12349530247),(1660,108203214755541699262816303),(1661,125908309475412),(1662,140203169136814),(1663,1139532215987372060),(1664,107598382910851808959569961),(1665,982954919004746136508650536964),(1666,107605761608481292780216356),(1667,1387137825643929619),(1668,8053089726611606117099180201844742),(1669,102264850014266),(1670,1040435979809530009),(1671,59546385810566066260443269),(1672,101167352037535),(1673,66499000599488434212601996),(1674,828749752879448200),(1675,980563363679120080605477978178),(1676,6752269527286323290248),(1677,175926222757905),(1678,28253798501),(1679,66497819940297229112336524),(1680,229256563884124),(1681,1144053408404865052),(1682,1603338098971156525),(1683,1139540461855670429),(1684,1135032457738616877),(1685,1711436586065633372),(1686,1040457421292904614),(1687,869297544769233062),(1688,1040457421293019305),(1689,1657385143259897873),(1690,9335047913369357680668),(1691,529893954117221069737363128465),(1692,169882935984220),(1693,8560194582588790284424),(1694,35665710021103761037115412),(1695,208915598860389),(1696,8032626513990533241755717719015430),(1697,628940037776913479627451900052),(1698,71334482607099957166186636),(1699,855786745148711066),(1700,869299193969320086),(1701,119988322805682997972582406),(1702,1711436585126076493),(1703,1711436584656314445),(1704,93546062451159088094922321490890741448934485527674884),(1705,986392784616775837),(1706,56826413396900891879309452),(1707,17047396452),(1708,66499000599488434414002316),(1709,17047527449),(1710,56826007564026570526187660),(1711,1891572323883745328),(1712,7121289991997915218074),(1713,1148524020469555370),(1714,990909029500035205),(1715,1896074823529209892),(1716,8043699260422309838920),(1717,1878069770264682516),(1718,517249968732870609721648164368748143329286),(1719,208915598860396),(1720,990909029499961477),(1721,15385579921718139854884),(1722,123158187737113),(1723,109962437926952),(1724,123159530176537),(1725,59380540940324),(1726,139101106634816),(1727,17047527548),(1728,1008898681950707761),(1729,117111411146824),(1730,68916667487512790781304873),(1731,64685390225373441250730025),(1732,4685803662991538966735140351623302),(1733,118208372818052),(1734,138548666663009),(1735,995412629328732307),(1736,121510330343571),(1737,1148520721598955670),(1738,207262304419881),(1739,117110203187254),(1740,123159597514848),(1741,117110874275904),(1742,140200283398255),(1743,127008627155096),(1744,117110202990646),(1745,139102583029846),(1746,117661971955737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b226d3c06d0159 0x2a3a564c6890d16 0x2ecc54a4a8f84f6 0xf644cf4da999ee) (w 0x6f42ea8610933f 0x23f45d78bef016e 0x1e2c3b487170df2 0x2b24345836b13aa)) (q (w 0x1756309833d0ea2 0x14e609c8cb90a71 0x36a22cbc59719c5 0xe841c846118742) (w 0x5ac37482c28ea3 0xedc1da816d02de 0x33c20b5c6870d16 0x643dc42c38fd6))) (q (q (w 0x2b23f5c00f002e 0xcbc2184baf83ee 0x1ac0564cb98802 0x36a60b08167026e) (w 0x30fa6d5c0170fc5 0x7c40564c3f8216 0x13b42cd4dad8406 0x2d5e5ab86c68b37)) (q (w 0x2a126d7c0831931 0x2b744cd4db1826a 0x2cdc47e88770d56 0x36d635089909b67) (w 0x21aa6dbc56d14f1 0x36ee3508db997d2 0x1a844354dbd91fa 0x14d44364dbf91fa)))) (q (q (q (w 0x1f8a6e0c8fd0d56 0xa2425c80ad00c6 0x188c5868d890516 0x4fc09e804d091a) (w 0x4fe2a6886480c7 0x1aac4368dc100c6 0x36f447e86ad10b6 0x1a7465240639b7e)) (q (w 0x107c65e838c994b 0x286c3a989e110ba 0xd9c1d8885f1b66 0x23f4356885b052a) (w 0x175623385d48763 0x217c40688670c32 0x2f5c1d887c90bb6 0x18c4388617052a))) (q (q (w 0x21aa1d8c8fd0d12 0x23f403183b1194a 0x1a844c34063852a 0x241230cc6ab0763) (w 0x1ab430c86a115ba 0x2b7447c461980c6 0x2b5c2684ca59272 0x2f6430c85a100c6)) (q (w 0x30022d0c6190d5a 0x11742cb888f067a 0x8d430b86ab1592 0x18662b28ce28b2f) (w 0x20140d186c9111e 0xdac56489d508ba 0x1a1c34585971332 0x8d430b86ab1326))))) (q (q (q (q (w 0x18c35589950ce2 0x1a7448245978b42 0x18c3568add17b3 0xfe40b54c018b2e) (w 0x1864401416b80ba 0x117440281a30d92 0x8d41b58ac913aa 0x2414484890f0c2e)) (q (w 0x1a2c6008add1216 0x18c14a86ad0d0e 0x17520d1c5970b42 0x165e11a8ac908c2) (w 0x2d544bc8843133a 0x68c2d082950a92 0x17562a489368347 0x18660d1893b0d3a))) (q (q (w 0x15c449b8ce31105 0x201436485650ada 0xdac56489d508ba 0x185c11a86191282) (w 0x16840d1893b127a 0x68e03186870d16 0x1a6c4ca86170b2d 0x20fc4bb869d130e)) (q (w 0x163448145978d56 0x7cc2d0c5b30afa 0x19ac29a804d0272 0x36cc35685970dae) (w 0x361a0f9c1a300c6 0x334436445978d56 0x1a2c1b589d5100a 0x318c5a646198d0e)))) (q (q (q (w 0x1ef2401c6870c6e 0x17d4144856302fa 0x11d466c85b10952 0x187440185e308da) (w 0x188c0fd86ab067a 0x163c66c456397be 0x158e35585630afe 0x88c2b1854d12cd)) (q (w 0x12ac44781fb0c32 0x1a1c3458597130e 0x1aac4cc8d850d56 0x24122cbcadd0ac7) (w 0x23fc35085b18a9a 0x158c2cb861995b2 0x1ab403181f30346 0x200e5c0890a8ac7))) (q (q (w 0x7cc2b18597121e 0x32940d180630d5a 0x18e35686ab00c6 0x68e00780191b55) (w 0x7ce6d98a1900c5 0x24242b1c54917b1 0x21c22cbc6ad03e6 0x1a1c3458c791b76)) (q (w 0x2b2647e859710ea 0x26625c0c6a11329 0x19c435585971b0e 0x2f6409c8d4897b3) (w 0x2b240318db3082a 0x241435088029593 0x2b24484890f0a92 0x16822cbc5970d5a)))))) (q (q (q (q (q (w 0x23f40f9885b040e 0x168603185970d5a 0x6944828c6d1969 0x216c48782070b66) (w 0x10bc35688fd17be 0x7cc2d080630b2e 0x18c68688b080c7 0x2ffc4f041f38d56)) (q (w 0x2a0c15e8223064e 0xa0c1d080710c4e 0x107c49089bd0b2f 0x22a22d0c1f307f2) (w 0x22ba401cad70aa6 0x154c48449bd8a92 0x2b265ef8ad911fe 0x23f435581f310d9))) (q (q (w 0x36cc2d0893883e7 0x18c45888fd10da 0xe841418c350d56 0x1aac47e886d1162) (w 0x21522d0c0631b66 0x22cc03188fd1006 0x1682401c5a100c6 0x4e43a84bd99b3e)) (q (w 0x200c14185a117b2 0x22c22d0c6ad1592 0x1aac47e885515ba 0x15344c3406380c6) (w 0x342c2cb89670d3a 0x7cc1fc8db3083e 0x18c49c88fd10da 0x63438c48038d56)))) (q (q (q (w 0x278423180d70426 0xedc1da843313fe 0x13244ee8a1b0f8a 0x1ffc40488050a9a) (w 0x265440189991a7e 0x123c4b38d2d0c36 0xfe420f8d0b0b2e 0x1a24343868b03e6)) (q (w 0x23f443680630506 0x1aac49c894d107e 0x2bbc308418d9b66 0x23f4436818d082a) (w 0x6360318db30d56 0x1a840f9c54d10d5 0xa0c0c68a4910ca 0x7ca2cbc8fd00c6))) (q (q (w 0x63452488650d3a 0x7ce47e80630506 0x214c370851702d5 0x31ec2c583410cc2) (w 0x117c24f852b169a 0x175c074822d08ba 0x21ac1b6836b08c6 0x15342648a1b0f8a)) (q (w 0x34fc3ff8809100a 0x21c40f988750c8a 0x1a1c345861b0b2e 0x203443088670d12) (w 0x6346d98a4910ca 0x217c03182830b42 0x2b746d98a1911fa 0x18645ef4063831a))))) (q (q (q (q (w 0x240a0b5c6ad00c6 0x117429585870af6 0x1f141b685d701d2 0x34fc40488051436) (w 0x1a2c34e890f0c8a 0x23fc30d85a10d12 0x5ac4858bdf15b2 0x23fc2d880630d5a)) (q (w 0x1ab40318bdf15b2 0x21cc29c890c80c7 0x1ab403189971646 0x14d2031c8fd0d52) (w 0x3134396413d827a 0x63619382f082d7 0x1efa0f9c47b007d 0x1ef223dc1010216))) (q (q (w 0x6da29cc1010216 0x11ea2cbc5990112 0x21c3df447b821e 0x16c63a5836a8b43) (w 0x77437746199a96 0x35438c468b83aa 0xff462c82c48e5b 0x1f941db83bb0b7a)) (q (w 0x183c477474b8992 0x21ce19884389007 0x23f608181110fa9 0x2b2486c5850361) (w 0x265e008817b17ba 0x2b2a524c04b1b4d 0x10fa564c5850b32 0x7ac0d64b23816e)))) (q (q (q (w 0x10cc19d843e97b3 0xc641474bff8862 0x2be2147c3c1071a 0x32744f043198b0a) (w 0x2ebe0f58bae9803 0x30d603581f702b9 0x30d40ae81eb0159 0x1efa626c0650216)) (q (w 0x1ef262cc1030222 0x1efa631c24704ae 0x6a636c24704ae 0x1d0c1394c7b8202) (w 0x42c63d4c9d8dca 0x329613f82b498f7 0xad41a1834b0159 0x19146904cb5848a))) (q (q (w 0x5d40734cbd8fde 0x334619d86ee82eb 0x278266cc473007d 0x13842e44d0b846a) (w 0x2982696c35b09c3 0x3160b18161018a 0xd746834d3f8272 0x5dc5ec46198c32)) (q (w 0x341e160822097b3 0x279a6c2c3db1179 0x30024f3c6910d1a 0x3345304c0186b2) (w 0x11d4536813102ca 0x18a454784b9096e 0x2592547c0710742 0x12c0b14d878912))))))) (q (q (q (q (q (q (w 0x11c431484b69b13 0x249c5414d9f80e2 0x1f526d3c2830c4a 0x44c22d4dab8226) (w 0x4c40b14a439486 0x97c61f4db38206 0xdca6ddc475187f 0x1aec6004dbd8476)) (q (w 0xd6c1ae87189803 0x251a231c37308c6 0x33ac3874dbf95ba 0x370611d8d0499d7) (w 0x290a6e1c55312e1 0x4e45978d3f14be 0x166a521c0710742 0x6dc0d6803f0ac2))) (q (q (w 0x119c2ed4561810e 0x371605f843e8b37 0x2692486c17f1219 0xdc24049a58216) (w 0x47e346811e806f 0x181a240c33d158d 0x3e44ef460783b2 0x16062c085929b8f)) (q (w 0xdfa2c9c0671b75 0x30a402d4dbb861a 0x166e11b859a9b93 0x10ca6e5c335086d) (w 0x92c5494dcd8906 0x1db6136876c9527 0x182c2f78bed1421 0x44460c4bed84da)))) (q (q (q (w 0x6160e681849833 0x1f526e7c067007d 0x185c35a4dd184be 0xf040c283c69ba7) (w 0xf1e4f98be4830b 0x33d26d5c1051b55 0x1c8409643c7878e 0x221c114836a9bab)) (q (w 0x91c12b87e09baf 0x35561a18d549bb3 0x376e12982450fc1 0x4b2486c3dd1219) (w 0x17fc5a04a6394c6 0x377612883789683 0x1c3c3778d090b61 0x146e378851a9a13))) (q (q (w 0x33426efc1d51a11 0x277450d84390c32 0x2f418089e499a3 0x2796218843314d2) (w 0x11be038846f007d 0x1a844d68a411351 0x25c43fe812114fe 0x251c2a989ef144a)) (q (w 0x268c61587870f16 0x2ed65da8b6e9bc3 0x378e08181110f61 0x26426f2c69f11e9) (w 0x37a64d18de78a92 0x37ae11a8617168d 0xac3fe80d513c9 0x33bc2068cd693cb))))) (q (q (q (q (w 0x194c69c440d9926 0x34c3d84d399416 0x1b342e986b49bdb 0x271c4fa87ed16a2) (w 0x2a7a6f7c77113de 0x1ff444c81d30242 0xfa54fcde10866 0x94c23980ad0102)) (q (w 0x14d43d881370226 0xf0456282cb178e 0x21441fc83fb1256 0x29044d64de180e2) (w 0x4843c58a7f144a 0x378454fc7fd153e 0x235c4b880711bde 0xd5c69c89470aa6))) (q (q (w 0x1a844d48deb1176 0x290458c4de19346 0x1e2c4f78a250ffa 0x2b2a58cc4330f0e) (w 0xfec49583c302fe 0x25c42358b1907f2 0x251c2a985a70a56 0x15942b88899021e)) (q (w 0x268c35089a91bc2 0x16744dd88249bc3 0x27d46b58b510d9a 0x37ac3fc87ef1436) (w 0x1ec2412c3571a72 0x2b3c53f813308e6 0x29042fd89ad1722 0xf6444c88250d6a)))) (q (q (q (w 0x1c454f83fb1256 0x34e46f788bb11ae 0x25c435089a91bd6 0x257442789470aa6) (w 0x37841ab89a31306 0x1e2c402840c904b 0xf6446b8a0b13aa 0x2c6420083fb1256)) (q (w 0x169c35089711352 0x159c44c89470aa6 0x378441285710ade 0x260c4ae884f06ae) (w 0x24444d18bb5135e 0x2d9c6f489431b7e 0x4345c6440d9bd2 0x251e2aa8db8904b))) (q (q (w 0x356254fc88706d5 0x1e542344b198b0a 0x1c1638287ae96cf 0x1f8a5c6c30b0bd5) (w 0x27a5dac24704ae 0x854388409f803e 0x35660f0870e9a73 0x1e926dcc6a31339)) (q (w 0x1e9644d825b0496 0x94412382570f09 0xf5443c47a58f4a 0x15a43644dbf9142) (w 0x114c22b85e89bc3 0x37ae12888249bd3 0x259a6f7c89311a6 0x372a6f8c491165e)))))) (q (q (q (q (q (w 0x91c3f34dcb83ba 0x32ae19b8caa9be7 0x5d26fac06b02cd 0x163c00b413b8276) (w 0x20c54841758afe 0xb2c1aa4df78362 0x37e602c82a086ab 0x175a6fdc9c30365)) (q (w 0x9d26fec45108ae 0x30e460b4dff842e 0x310e0eb8c42982f 0x347e68f808d002d) (w 0x35a600b800f1ad1 0x10cc1a0832f1bbd 0x377e4ee8a1b0862 0x3562700c35717e1))) (q (q (w 0x5f45894d5983ae 0x2c4e0218b2282fb 0x2b2591c3a71bd5 0x77421c4deb8686) (w 0x1a0c26d85109c07 0x187415044db8cfa 0x11c40a833d1c0b 0xd741b64e078086)) (q (w 0x3612705c0ef1c13 0x1ac15a43d787ae 0x26d45c58b349b0b 0xda5c5c3a10bf6) (w 0xe94332403789e2 0x14161ef850489e3 0x1602332c51d1785 0x168c4a345818b12)))) (q (q (q (w 0x251e0318b988b13 0x1ff2534c06314d1 0xf4c54947fd80c6 0x2f0e1cd8db29527) (w 0x289a357c6af1689 0xf7458c4a278736 0x2d160318d3c9633 0x1db265ac0131969)) (q (w 0x2462646038c06 0x31361d38dee8edb 0x350a4a5c0631295 0x33dc0ad4d3d823a) (w 0x265e1ec899682b7 0x27a049c4570125 0x13ec6e2409f8162 0xa5e031829699ef))) (q (q (w 0x1b52174c0a305d1 0x2b3a6a1c4e909d6 0x1ac43014acf8c4e 0x10e021809e8c07) (w 0x300204fc6451acd 0x1ac45f64c0180c6 0xba626682e88d63 0x2fb64788ad711c5)) (q (w 0xf6c43d4d6791d6 0x1a7c46c4db387ba 0x37be67b86849b8b 0x383634d869f11dd) (w 0x2ce265fc399197d 0x183c2ed4e0f8732 0x176e228845712aa 0x37ca3ecc7490fb1))))) (q (q (q (q (w 0xfe45f14df384ae 0x5c627281709c23 0x384e08481190fc5 0x1162522ca450c31) (w 0x44c6b84e15807a 0x385e08e8bea9ae3 0x386608481190035 0x373270dc119036d)) (q (w 0x252a6e6c1db01e2 0x3ac4bd4e1d81e2 0x17a270fcccd1a96 0x2346fd45c18b82) (w 0x195432187a69bf7 0x21ea710c5670c87 0x22f2711c3d507a6 0x388e711887d07b2))) (q (q (w 0x389643c83eb1135 0x1f82713c9f50e51 0x38a645f811d002e 0xe04138826f15b5) (w 0xe6c5934e2b86fe 0x25b468688a89c5b 0x25b62ff86170c2a 0x2e3a231c46306d5)) (q (w 0x2ae45628a3d08f6 0x12344754abf957e 0x375c37448f191e2 0x3ec11c83729a1b) (w 0x6d2717cd0d1baf 0x237c5174df79bee 0x378635c8de09c63 0x2fda45bc573116d)))) (q (q (q (w 0x19543664abb9576 0x19f425085108cab 0x128604a830f0d02 0xb7c16e802900f9) (w 0x2fde38587ae8053 0x28ba32ac5730ca9 0x1b82719c94d107e 0x314271ac3c1063a)) (q (w 0x38ca628ca2f1842 0x23947184e3392ee 0x1adc6284e319602 0x37844eb4c518d72) (w 0x38e604082f49c6f 0x38ee44b858f1341 0x38f630982310539 0x243a18ec31d0cdd))) (q (q (w 0x1f7c6554e3f87f6 0x248c1fd89089c83 0x27e64fc86c69c87 0x2fba722c41f0719) (w 0x39264f78e478f0e 0x10a267ec41f19f9 0xd6447b41c98392 0x19145154e4b86ae)) (q (w 0x393e34f89989c9b 0x30ec4794e5191d6 0x17943374c3b9c1a 0x184129803e8cdf) (w 0x5c2108dfa80c3 0x5d60bd81751412 0x2c4652989f51621 0x6c26fdc4211c69)))))))) (q (q (q (q (q (q (q (w 0xc620dac1b50182 0x20c05643198b32 0x41c3d8459993f6 0xe646ee49fb822e) (w 0x340e11f8d029bbb 0x10cc706c9f10ff9 0x32ac694867c9c6b 0x38344d84d29866e)) (q (w 0x2d4411c8cc89c1b 0x39565168e0c9ca7 0x1dec4fa878705ad 0xb5e35d877113de) (w 0x394e5a882291ca5 0xb7c1708213058d 0x1b343638c5109ce 0x120a163ccef0c9a))) (q (q (w 0x51670689b1028a 0x31463c489c71ca5 0x1e3a706c6a5115d 0x84436e478f8d76) (w 0x396611d8b509caf 0x336a72dc4d90af1 0x2be266dc7a10d72 0x349272ec5950b06)) (q (w 0x269a176c23b05da 0x3341054e5f8d42 0x29e450089fe8417 0x28ec6f582b69403) (w 0x398607889de9bd7 0x38e266cc06919b1 0x1d40cd4e3984a6 0x256c01f40758aca)))) (q (q (q (w 0x33620cdc3d9010e 0x3366129895b810e 0x33f2689c5831a25 0x33f620f841b1672) (w 0x2b6459e86051319 0x15143d18a25130e 0x154448284390f16 0x28f45d887a2931b)) (q (w 0x154436d8dfb0846 0x74c0ed888d07aa 0x3224584891f131a 0x10bc48285551312) (w 0x2ec62a8898f119a 0x32244c68a2d0289 0x154448288cd085e 0x26362a88bb111d2))) (q (q (w 0x322432683f91605 0x1aec466842f0db6 0x15444c78b97123e 0x53c4ef498d931a) (w 0x20244ee8a1b0872 0x394c3ae82c69607 0x356420181e10eaa 0x2c2465c89b10872)) (q (w 0x22540ed8b82858f 0x202440289dd144a 0x16bc0e3820a8eab 0x2e0a105c5350b66) (w 0x1d523aec5b303a6 0x20244ee875d0b16 0x1b5c19189c28eab 0x15942d9820b0db6))))) (q (q (q (q (w 0x14ec19b864d1456 0x15945d3420b885e 0x1d5410581d30b66 0x74c665420b8286) (w 0x4846e68e3510f6 0x22fc45e8a2d0a6a 0x10c2105c6a50416 0x26523aac4010652)) (q (w 0x1d762a286a1140a 0x1d743fc89dd1651 0x270e352898c8ebb 0x514163840118a1) (w 0x25dc4a688eb1606 0x75c217883f1936 0x5163ae854503c2 0x5160a28545120d))) (q (q (w 0x270c0a28545119d 0x26620a2c98d0416 0x48472a420b8a8a 0x270c479820b0a6a) (w 0x5160a288d5121e 0x2672105c0db0fc9 0x51c241475d8d42 0x252a241ce350866)) (q (w 0x52e241814b029e 0x1a844e38e591339 0xcdc58182c70f12 0x23b44a889791086) (w 0x26344e1855511a2 0x100c61e414f828a 0x50c0a78952858f 0x5160a28a87028a)))) (q (q (q (w 0xa8a0a7c8f111c5 0xe5c1c64483846a 0x122430485ec92a7 0x36b420644898d56) (w 0x86c1c64609840a 0x1fe450387ee9387 0x281e35d86b50fda 0x1b2436686bb19d9)) (q (w 0x47e08f89d0950f 0x228a581c3fb18ad 0x2ca649e88c30462 0x2bf25c1c04d1b11) (w 0x194c4e94bb18ca6 0x314635689d0987b 0x1f5262bc27b1969 0x38f2665c1190212))) (q (q (w 0x2f3c35a4ced8666 0x2f3e30987c5144a 0x11a43c987910cd1 0x1e4e266865e8f23) (w 0x27420c9c193128d 0x3626031860f13ce 0x2bea6fdc0631495 0x19146c44e358cea)) (q (w 0xddc46e82231c7b 0x1a744a086a1127a 0x394e3248d7a86ef 0xfe420f8be511f1) (w 0x1c642e7820a97cb 0x2e14363823f045a 0x1aec2a489e113fe 0x335272ac06306b2)))))) (q (q (q (q (q (w 0x77c21c4cd58c1e 0x2eb41658d609cc7 0xd645054d6187b2 0x8b4374880a9ccb) (w 0x27443f789e713ea 0x18c30786450d6a 0x3082733c0f701da 0x26ec218843303aa)) (q (w 0x170633185c09cd3 0x19f4342866719ed 0xd04197843e8cc7 0xed41338d069cd7) (w 0xd7c3bf877706fe 0x39b60de8b129a0f 0x1772737cb3513a1 0xdcc1b580e90d2a))) (q (q (w 0x39c608e88568bbb 0x39ce1e0831d0db1 0x1eb273ac5e5193d 0x18fc3624e778f2a) (w 0xcb45174e798d6e 0x32543654e7b867e 0x39f61ea8882992b 0xf2273fc0e30785)) (q (w 0x37e2172c3c305ca 0x2784489460d8c1a 0x3a0635d87e49bf3 0x24d2741c22f0539) (w 0xcfc1504e858cb2 0x279c34a8b569d0f 0x1aac47549e795fe 0x49c70e4aff80c6)))) (q (q (q (w 0x2d5e725836a824f 0x380a70ec4210db5 0x26ec3ed8a2f1842 0x100c7344e03996e) (w 0x3a2665c87db1c06 0x4b2745c23513cd 0x3a361c1837f0386 0x321a6fbc17f1bed)) (q (w 0x3a3e1ac8c8780c6 0x11342228203099d 0x3a4e2b88ba69d23 0x14da74ac4151c59) (w 0xcfc38941338266 0x37843d04e97865a 0x35aa32accef0caa 0x1ad439d87ef01da))) (q (q (w 0x18c2e9823f045a 0x194c36486b71376 0x156c3f245d38d9a 0x1b1c27285790b9e) (w 0xd640318a790b3a 0x1fbc4fa87ed0d76 0x1fe450d835917e2 0x1c431382ba9d33)) (q (w 0x194c1ec88c29d37 0x162c49b4e9d93ce 0x5ec3ea4e9f834a 0x4740db81b1010e) (w 0xcc0c684829d43 0x21c1d5816700a6 0x363c3f887d5108a 0x24dc20685950b06))))) (q (q (q (q (w 0xa5475081a51d3e 0x269430b806306ce 0x18dc680418d823a 0x2ebc70e840c908b) (w 0x1d4c415818d03f6 0x27d42e588c31d3a 0x1fe450d8df90fde 0x250403186170d6a)) (q (w 0x286c57a418d846a 0x363e03186b50ff2 0x294c3228c150bbd 0x24dc03186b50fde) (w 0x305630b82351b1e 0x332c60a8e9f1ae9 0x47411a8d8f126e 0x1fe450d85cb1186))) (q (q (w 0x185c35a87ef13ea 0x37e40c6885f00c6 0x250435a87f91436 0x63611a861700c6) (w 0x4744d283d91d41 0xdac34889d0934b 0x26944618c158c9a 0x2e643fc8a1b1bf2)) (q (w 0x29dc4a08e9f00c6 0x38da665c61d0b46 0x11dc49a4d759c16 0x24dc2bc852b0ab2) (w 0x27fc36480e91aea 0x192c31d8a1b13ea 0x18744e887f90fde 0x269448986bb1732)))) (q (q (q (w 0x8bc11982251186 0x24b442f8a771996 0x18c0c588291266 0x3a7c2d1818d127a) (w 0x3ac70444779282 0xeec3e683b69267 0x274432585790aba 0xd640318cb71266)) (q (w 0x30523e6ca790d76 0x269630e8063045e 0x24f460ac6a1126d 0x37442f14ccb831a) (w 0x20ac6038e8502ea 0x244c4a1811d07b2 0x2e643fc8a1b13fe 0x1b6a0bac0f500c6))) (q (q (w 0x188c49f894317ca 0x230c3f689ef02ea 0x286c4ff8913134a 0x63449e8b990ff2) (w 0x332c07a894100c6 0x60c00b417588ee 0x5d423684750faa 0x3a7c4d288c3023a)) (q (w 0x1fe450d89ff1226 0x18c0c6893d1732 0x11dc66580f51282 0x5d623b8ccb0a9e) (w 0x60e3fc8a1b1349 0x24f223bc6310fc9 0xfe43fe454f8d42 0x24ec2a48c148c63))))))) (q (q (q (q (q (q (w 0x5d60c6893d02ea 0x6362ca846b19c5 0x5d4415c6a511b9 0x1a9e35387d282eb) (w 0x281a0bac1750ba9 0x18c35d89d10c96 0x8c45d845d586b2 0x2c4a49fc9f514a6)) (q (w 0xa7415181bd0616 0x26963a989dd0862 0x2c4e3648e210d8d 0x1a1435c85a91cb5) (w 0x193465b89d10d9a 0x1fd438b87ef13ea 0x148423b45a98d6a 0x13943f680631aea))) (q (q (w 0xd643f789f50d92 0x11de3fc8a1b13fe 0x2f961ec8d610365 0x1b1a603c0871c35) (w 0x103250bc3b7142e 0x27941b64ccb8db6 0x277450d8c5f16a2 0x1fb43fc89ef0992)) (q (w 0x5cc6ff4d8f86be 0x317c18080bd0532 0x2b1c219837f076a 0x1ab44ee87770efe) (w 0x2b1a0b9c3fb06be 0xa6635d86c70cf2 0x1e7c3a18b9904e9 0x157418382170c66)))) (q (q (q (w 0x1e1c26483b7076a 0xfec1af837f0532 0x202436386c909ca 0x1aec35686b502e6) (w 0x169c0c78578842f 0xed4219855d0c66 0x27bc3bd8787076e 0x1b1c27282170ee2)) (q (w 0x1ad40b988090d92 0x1aec1fd835f0d5a 0x15740c781708533 0x10cc4e886c901ba) (w 0x27d41c083b718be 0x27bc26489dd02e6 0x1ab43f687f90fde 0x5c635d83fb06be))) (q (q (w 0xe840988c350c21 0x19e66c28610860f 0x26b23bbc3a104f6 0x11742ef49ad993e) (w 0x36165168430993f 0x29525e0c1031781 0x374622684470826 0x2efa019c03301a1)) (q (w 0xfe41c04df98c9a 0x1fe44ee8e889bff 0x21ca704c7ef13ea 0xd641dd4e1b8b52) (w 0xb2c0cf82f69c3b 0x6c2710cbad1ac2 0xfa45e84e379b22 0x3a161d48e909cb7))))) (q (q (q (q (w 0x133a744c33d03c5 0x3a762268447069a 0xafa0cec19d1ac1 0x195274fc0710752) (w 0x8bc5a34ea19a1a 0x398e19e8e629d47 0xffc1fe8ceb14f1 0x131c10a85c499d7)) (q (w 0x15bc2b38cb70fca 0xd6453c86bb13c2 0x94c6aa4ea580c6 0x3aa6142838c9d4f) (w 0x59a755c6b90f41 0x192437145298a52 0x36b2756ca0b0476 0x1c409c8a4d14ce))) (q (q (w 0x3ac630c87a09d5f 0x1fbc50d8a531d59 0x271c7584eb38ff2 0x1e244dd8cb70fb6) (w 0xa5e14b8bef1012 0x174c116857713ad 0x277c5a880f701da 0x33da2e9c59d1376)) (q (w 0x269421c4eb18806 0x3ad635a87f913ba 0x194c37b8b591419 0x2d6632289d08def) (w 0x11da3ecc7d90cd1 0x1aec4f086c7044a 0x1fbc4fa87f91436 0x3a867058ea09d6f)))) (q (q (q (w 0x3a44223834f099d 0xdaa75cc3a907a2 0x1fe475b8a1b0466 0x60c4a34ebb928e) (w 0x3af630289e88307 0xb4a75fc6bb13a1 0x364c42842d38032 0x284027804d1382)) (q (w 0x270641180a9014e 0x3a4424856516b9 0x27d44ff8d0b0d92 0x251c3fc87ef1436) (w 0x3b0635d8543106a 0x28f47608611102d 0x134642881f0a7e 0x21044e0804f1046))) (q (q (w 0x2a4053884d0a76 0x255a027c8510142 0x13c00980110012 0x28643d8404f8a76) (w 0x13e34e804e8143 0x203c29f8b2f1081 0x14402787bf0aa2 0x4c00480111046)) (q (w 0x29e29b8956809f 0x2a608a83a71705 0x12dc238860f1091 0x14de2fd80510096) (w 0x14ee00d85410e65 0x203e41a85430e65 0x1cce3df853f0e65 0x2402680110d3a)))))) (q (q (q (q (q (w 0x1cca411c0510026 0x4c004804d0022 0x1874643473380a2 0x3a41d4881710a3) (w 0x134103815f02ca 0x270602783570096 0xeac5c180e910a1 0x13c1ab837b102e)) (q (w 0x203a428c81f1382 0x14de028804d0a6e 0x174c41a8d9f1091 0x7ec42087bb0a86) (w 0x286c4fa815f0a66 0x321c3fc87ef01d2 0x214414a85370d6a 0x134008881f06ae))) (q (q (w 0x20dc02080130012 0x1ab4028804b105e 0x1ccc411884d009e 0x20dc0208e088a6f) (w 0xe943ea804f105e 0x57c0fd87bb1706 0x1343998537022a 0x2400880130096)) (q (w 0x205c5cc8823109a 0x13c35685370152 0x13400880a70e66 0x14ec02880130012) (w 0x4c004804d0022 0x3cc646400980a2 0x4e30786828023 0x1ff4020c1bb0865)))) (q (q (q (w 0x143c341404b93ca 0x282c11d8314809b 0x1794316404f86ae 0x29e2f2849080a3) (w 0x124a054c5e50c55 0x17944da43158bca 0x124e2f2866c8923 0x26b229bc5f51359)) (q (w 0x1794149453b8be6 0xa462f282908527 0x26b22e9c6231359 0x18944d645f38c4e) (w 0xa0e14189ac8beb 0x26b2311c66b1359 0xa244d6448d891a 0x9f613e89ac8513))) (q (q (w 0x26b2140c2811359 0x29fc4d6428b8516 0x189e58689ac8c4b 0x26b2315cae11359) (w 0x1dcc4d6462d94ba 0x17c62f889ac8cd7 0x26b2336cc6f1359 0x2a0c4d6473395ca)) (q (w 0xc8619089ac8ee7 0x26b23ddc9b71359 0x249c4d640b5816a 0x17de2fb89ac901f) (w 0x26b240bcad71359 0x328c4d6481f9722 0x17e62fc89ac9047 0x26b2417cb6d1359))))) (q (q (q (q (w 0x2b644d64835959e 0x210651189ac906f 0xa3a424cda71359 0x17946f8428f8bca) (w 0x214669889ac909b 0x26b2493cb391359 0x32fc4d649b59c1e 0x26b674d89ac936f)) (q (w 0xc724e0c5e51ce5 0xccc33e431d8bca 0x1ae41168d508bcb 0x1b24366836b0022) (w 0x167449985cb1586 0x255e6c589568b97 0x2b223cc4791a89 0xbec4e282cb05d2))) (q (q (w 0x5dc0d08b4310d2 0xf6427484f3010e 0x3b468641a18012 0x2d444ef880b0472) (w 0x1fe43f78a1b13ea 0x2b600480ac85d3 0x2b02267c009099d 0x2454849c58012)) (q (w 0xc5e00483169447 0x2a6a51ec0091529 0x2455b4a5d8012 0x2a0e0048bb294ff) (w 0x7423b3c0090ecd 0x244af41d18012 0x132e00484ca92bf 0x29b2416c0091059)))) (q (q (q (w 0x2422c4a6d8012 0x2a460048b4288b3 0x1cca54ac00917e5 0x2454e47338012) (w 0x2a760048bac9537 0x28d2383c0090e0d 0x246594a358012 0x246e004891a956f)) (q (w 0x29520e2c0090389 0x246d44a558012 0x2b3e0048dac9583 0x2a3a4cfc009133d) (w 0x246f54a8f8012 0x1666004859895af 0x3a42538c00914e1 0x2470a4ad98012))) (q (q (w 0x2b960048bae95c3 0x37da586c0091ac1 0x243044b398012 0x2d0e0048be48c13) (w 0x3a125b6c0091c41 0x2474e4b838012 0x676004819c9723 0x3ae25d6c0091d5d)) (q (w 0x246e84baf8012 0x2ece11d8d7a8013 0x54166811d0309 0x6161a78baa802b) (w 0x2e4456c81f11521 0x71c06580ac83e3 0x37e2189c4470626 0x18643454ad98a0e))))))))) (q (q (q (q (q (q (q (q (w 0x1e825c8ca1b19a2 0x26ec3ed8e03148a 0x10045c88809196e 0x145a14bc2970806) (w 0x1044f24a458cde 0x27963338b8c8083 0x184457280a31b5d 0x2e361d0830719ca)) (q (w 0x1db45c8c1350159 0x2424721804a97cb 0x18c421895112f2 0x1fe44ee87ed13de) (w 0x12c5c688908097 0x278407480f91166 0x21bc4918e8f1a16 0x1fe450d89a30aa2))) (q (q (w 0xe8414189ac8097 0x249e1d0892697e7 0x4cc23a827d0035 0x19c433688350c4e) (w 0x19b64b489890a7e 0x3a0a637c17714a9 0x1eac26d4c858666 0x328e09a8a90991b)) (q (w 0x29dc27b890d15f1 0x29cc07480f91122 0x13de2178a191212 0x286c27b89e11245) (w 0x18c3fc86b489ef 0x21bc30e898909ee 0x267227bc9a11346 0x13dc486c2350d36)))) (q (q (q (w 0x2eb426844f79342 0x112a53bc3a90ce2 0xf445c14cb39736 0x29de53b8988997f) (w 0x2974567806b02c9 0xfe44a58121082e 0x1ed436c4d318752 0x26744b480710c52)) (q (w 0x2b3c05a8d250a9a 0x34c45c3844b11a2 0x371c3b489e31346 0x224407c8a771212) (w 0x2d61d489891cb6 0x2d452a8c8b1345 0x268443784f71166 0x2f2418881c4816b))) (q (q (w 0x10241e08af30012 0x35e405a41c587a2 0xc4626783c2816b 0xf464d0890d0325) (w 0x1a6c4ce8b9f1a15 0xc6436a44f780c6 0x30da3dac3dd0633 0x1d4c5298717044e)) (q (w 0x35ec3fc87ef0fea 0x210c4a88d811732 0x8d43da8637052a 0x18c49d899d16aa) (w 0x13dc491869b052a 0x3ec07c80ef1122 0x268405a898907a2 0x18c3958e6487a3))))) (q (q (q (q (w 0x292c307804a89ef 0xecc27b88d107e2 0x2ce2025c98900c6 0xf7432d8af90d9e) (w 0x20d433844f79342 0x154443784ef1af6 0x18dc11d854d12d2 0x13dc468865f1312)) (q (w 0x1a6c4ce804b1246 0x22cc05a893b1342 0x3e444880e907a2 0x208c484404b9312) (w 0x35ec33884d1016b 0x26243078649168e 0x234434d899d0476 0x13dc1f8831889ef))) (q (q (w 0x268407c88910096 0x12e1e888b31312 0x248c18cc41f1641 0x13de1ab83591212) (w 0x28fc4ce854d0cd9 0x26242a8886f1496 0xdb44e387ef0cbf 0x268c2a8886f09ee)) (q (w 0x12c338898900c6 0x268a025c3d11166 0x26c21e8c909172e 0x10ca27bc3371822) (w 0x1d72367c3ff03aa 0x294c2ee47b59496 0x17763fc87ef1436 0x10c2025cd990095)))) (q (q (q (w 0x1b3c68483fd19f2 0x1fe43e589dd1436 0x16ec03186b50fda 0x17fc5468dbc921b) (w 0x29c59749e380c6 0x592546ca4314ef 0x2b846874af9959e 0x7161ce81c49643)) (q (w 0x281259cc0e9190d 0x2f3c3c549eb93d6 0x12340994b9f9366 0x12c34f88ec8267) (w 0x19846af404b9342 0x30de1fc8e2c9343 0x2a4417381771685 0x1a844c44c8b905a))) (q (q (w 0x25444218ea119f3 0x27d4687c04b12f2 0xdac11c8a0b133a 0xd5c4688771138e) (w 0x34c60c188b29a4b 0x19c26a2c04b11a2 0x4b42968d518d42 0x9d404c80d5028e)) (q (w 0x1bac00387230e8e 0x1e4a8884301aa 0x2664b486271aa1 0x26740038c870c36) (w 0xd5c11d82390452 0x2672003c29504ce 0x1ad4307861b0132 0x1c5a889c70fde)))))) (q (q (q (q (q (w 0x28fa003c26700c6 0xea45c4409980c6 0x271c3f78098825b 0x29a46a2800716a2) (w 0x18c1ab8d250702 0xce4715414791a2 0x1b3426c87190d0a 0x27d438b89d71d42)) (q (w 0x1adc35c80d51436 0x1fe43f787f505d2 0x181404c8ebd190e 0x18c1ab83810c9a) (w 0x51c11c8a6904de 0xe045348d45000e 0x25e44a888431a4a 0xd5c02588d100c6))) (q (q (w 0x51e3da865e800f 0xfe4031842f1995 0x186c350866c8673 0x201451284d98d6a) (w 0x12c0c188b300c6 0x2d4411c8d0e8cdb 0x1fbc26c46eb91a2 0x18c33686eb138e)) (q (w 0x12c46881831166 0x110c63781b089b3 0x1b340fc83cf0aca 0x3a44fa88911246) (w 0x321c3f782e90d76 0x136430280991d7a 0x210c19c893b0752 0xfe41ab897912a2)))) (q (q (q (w 0x60c459864d000e 0x3622003c04b11a2 0x1934003899d0476 0x38f2003c04b11a2) (w 0x154467c43398476 0xce44ce886f09b3 0x1c336c04b11a2 0x1844577893a800f)) (q (w 0x277438b841f09ee 0x1aec3fc87f51246 0x22cc3268ebd0132 0x279a27bc04b0306) (w 0x1bae329823b0bfe 0x2424468860509ed 0x34c227bc66d000e 0x12c09c8747905e))) (q (q (w 0x23443a3804a8f6b 0x13dc33680071212 0x2e26038848e8e8f 0x2122637c3390095) (w 0x31bc4ce88511712 0x1d1c0988d310f6a 0x242402588d109ee 0x1e4d1866d000e)) (q (w 0x23b41cd8c311345 0x24fc3f744f7800e 0x4e435286708cdb 0x1c47684f70e8f) (w 0x1ed6101873289ef 0x1aec2068b971245 0x2e2627b804b0d0e 0x264c61bcc3717c5))))) (q (q (q (q (w 0x274440486ab13ba 0x2e2402588d10d8e 0x13dc49d800711da 0x13de468804b0c9a) (w 0x13dc5aac6a316a9 0x13de459800711da 0x12cc33880cd1499 0x117424c89690d4a)) (q (w 0xe6c2f685d7090e 0x17fc2dd86a900d6 0x1ffc40287cb0f8a 0x1a8c4ce86530d8e) (w 0x99c27b82830c22 0x1c476804b11a2 0x1d1c1c844999712 0x1c476839b0932))) (q (q (w 0xb046b144999346 0x1aec3b0892305ba 0xccc5cc89d10ff2 0x13c4111864d0c3a) (w 0x1ab4468804b07c2 0x23b424c89091346 0x2d5475a42dd800e 0x22cc4bc83790446)) (q (w 0x289410b44f78316 0x2b1c16b878b1616 0x210c4918e4306be 0x1264484897912a2) (w 0xb5e46883310096 0x22cc3a3c6ad1731 0xb6c1188db896ab 0x10fc1e080b30582)))) (q (q (q (w 0x21cc3aa83f90806 0x1fe44ee876117c6 0xcc416b83d516aa 0x210c0c582dd1276) (w 0x22cc0a188d112f2 0x1c47684991212 0xb6e352898885af 0x12c36682dd8aea)) (q (w 0x23443f789f50c9a 0x23b416b88910096 0x22cc3568b99000e 0x12a16bc4991212) (w 0x80c52e4b898d9a 0xde41118bb898df 0xf5416e88909773 0x1a341d38a531772))) (q (q (w 0x1c9c02586bb1246 0x12c3568b890d8e 0xb7468e880485bb 0xb5c24c89090d5a) (w 0x37d216bc00711da 0xd7c74042dd8406 0x2e2635188ec8e4f 0x194c16b4bb9800e)) (q (w 0x23440258bb9133a 0xc7618e86e085af 0x1ad25dcc27d1359 0x183c5d24ccb944a) (w 0x242435688d10ca6 0x43444885750932 0x23b416b81151312 0x23b46dc804b000e))))))) (q (q (q (q (q (q (w 0x289451f42d7800e 0xbc2ba8b668933 0x176436687db1016 0x1a3452989f50bae) (w 0x183c35a89d10fde 0x18742a88e1a91a3 0x2e643fc89dd0666 0x343e35288ec96cf)) (q (w 0x144216bc2d717cd 0x2f9e26b84691cee 0x1c47682d705b5 0xb5e24c878a800f) (w 0x157416dc2131c39 0x34760a188c68933 0x172c692c4df0b91 0x294c4fa85d71266))) (q (q (w 0x8fc116868d1436 0x38f44e887f90fde 0x19142a880631bf6 0x125468785cb8c1e) (w 0x25e44a888431a3a 0x267402585511312 0x3a6421644d989b2 0x1ca4025442d8ff2)) (q (w 0x27844ea88051a3b 0x94412a88ed133a 0x248c35d80070446 0x2c5417a4d318096) (w 0x17543088e4285eb 0x1a8c4768063081a 0x254442182bf00d6 0x12c491842f12f2)))) (q (q (q (w 0x23b472185d4962b 0x254442186a30c22 0x3516025892312f2 0x248c4848e430de9) (w 0x35166a2840c8deb 0x30226a8c42f0d52 0x15645728083060e 0xff47018c551122)) (q (w 0x3a3c2ea8c5f01d2 0x2bc05188ed06b2 0x1bd413f8d510d46 0x25e44a8884304ce) (w 0x159436384e5000e 0x34744ce8cb70d92 0x21bc20689230d76 0x13244f7842f09b2))) (q (q (w 0x28fc3fc89dd0fda 0x35422eac6a90096 0x17d42ea82b500d6 0x34744ce8d31162a) (w 0x136443789230d76 0x10bc6a245d58096 0x1c1a584d910de 0x2c560318b888deb)) (q (w 0x267458a86f50ba9 0x12c49186bb1a3a 0x1c43b989088bab 0x186c0a3896902e2) (w 0x2c542ea85fb0c0a 0x25444218d1d133a 0x1aec26c886f12f2 0x17560258d311246))))) (q (q (q (q (w 0x26da37ac6a10cbd 0x23b44c989090272 0x18c35486ab0d5a 0x271c29289fe8ee7) (w 0xa6440487710d92 0xa6635d8173042e 0x13644378773028d 0x24247218d8e828f)) (q (w 0x17541d383a111da 0x1dcc0a387ef13ea 0x21bc4bc89511086 0x12c49186bb09b2) (w 0x17560358610828f 0x285c4fc81b91cd5 0x2a924dbc6bb160a 0x1041c04b158262))) (q (q (w 0x1fb43fc89ef13ba 0x18c35a8b47190e 0xe8458a404186ae 0x267465e865e9813) (w 0x224435187730aea 0x1c3528b231312 0x315602584d910de 0x19143078d0313cd)) (q (w 0x15846aa8ae4997b 0x282400d8065010e 0xf6463d8b8f14fe 0x293c2b28891023a) (w 0x1c02586c10d9a 0x34e412045619312 0x277c5a880fb0a42 0x1b0c4cf890906ae)))) (q (q (q (w 0x18c02582d50aca 0x1486003811d18f6 0x264c74683191211 0xdac4eb82110a7e) (w 0x51c6b58ac301f6 0x10bc26c886f081a 0x22dc3d0872100c6 0x25e44fa8cb71bc2)) (q (w 0x12c62a88ed1c16 0x224218cc84312a2 0x158418c85750a42 0x1cfc65e899d04aa) (w 0x32dc6f088b70f42 0x27bc50d89f51c16 0x197c3f687f90fde 0x1c4bc89511086))) (q (q (w 0x10340258147052a 0x18c21784d910de 0xc664c48c5511da 0x399c4e88691190d) (w 0x148603186450c1e 0x382448483a119f9 0x2244290899d0dea 0x51c4bc89511086)) (q (w 0x1364437840d0096 0x31544768063085e 0x148620f89c0881b 0x6d60da8a230361) (w 0x47400d817b1b22 0x2b22b0c00707b2 0x66c5ec8d550696 0x15841298065010e)))))) (q (q (q (q (q (w 0xc64206810f07b2 0x1b0426c886f028e 0x2ef20a3c0070096 0x1aec0db81ad0aca) (w 0x29744d1419b86b2 0xf940cd83198106 0x66e02583f9000e 0x24ec1f2834917a1)) (q (w 0x3572206c007028e 0x69e1f28a9d034e 0x110c18cc31905e1 0x14140c58c4b034e) (w 0xf941a483a304a2 0x69e00381471276 0x27544ff80e90335 0xe8c47683b50efa))) (q (q (w 0xb0418d8a9d089a 0xd7c02586bb0692 0x1c1f28a351212 0x66e1fc81471276) (w 0x1c1f283490631 0xc660cd81471276 0x88c12a8e3d1339 0x12c0cd81a711da)) (q (w 0x253a0cdc0070632 0x12642bc41a7881a 0x3cc4f08a790f9a 0x18ec50d89f501ea) (w 0x1fe43f78c870c96 0x1aec04c86051d7a 0x188c2fb88c68633 0x1dfc3fc431b8502)))) (q (q (q (w 0x69c18d80990632 0xe8c54e88ed1346 0xd7c0cd8ab70892 0x25444218a351212) (w 0xd2416a804b12f2 0x51c49d83e50316 0x66e206886f000e 0x301a0d3c17b1c6d)) (q (w 0x69c18cc01b1cba 0xd240e889891c32 0x1c08e893b07ca 0x3a9c00d41a78096) (w 0x2a74586817b033e 0x67e003811d07ca 0xc6e0038c4b0a09 0x67c18d81a711d9))) (q (q (w 0x62c0cd8923023a 0x66e00381471276 0x1c1a48bd31345 0x34ea0cfc1471276) (w 0x71c392820d00a6 0x264312848d0242 0x321c463894f0bf6 0x271c3f7835703a6)) (q (w 0x224443780f113be 0x2e0c0cf89090336 0x24ec00383cd0692 0x103c4d1419f828e) (w 0xd245e441a7888a 0x24ec00383cd073a 0x69a0cfc19f028e 0xf340cf88ed0746))))) (q (q (q (q (w 0x51c49d80070692 0x69e50d8a5a833f 0x3dc0c882db0481 0x64635d89e113fe) (w 0x64447681150a09 0x26ec4c487a10e7e 0x286c4fa86c914f6 0x1914325863b0992)) (q (w 0x27443f687f90fde 0x25e44a887730d6a 0x24ec14a800705aa 0x67c49186bb028e) (w 0x51e025819b1122 0x186c0a3855710dd 0x12ac67c419192d2 0x1aec35188ed06b2))) (q (q (w 0x66c448819f1246 0x1ab405a41c78096 0x3af44688147129e 0x71c4ce86450c1e) (w 0x25e44a88191092a 0x12c0cf89230d76 0x299a05ac19b1122 0x51e567827f163a)) (q (w 0x2b20c8c06b1965 0x11120cdc34b0686 0x1134101819f9736 0x71e49d800707be) (w 0x1fbc2688cf5102d 0x22cc29f8d6b1326 0x3e40258575016a 0x3adc07d8c86841b)))) (q (q (q (w 0x5c414c42db8d6a 0x18c16d42998082 0x5c45aa42db86b2 0x12c4bc89511086) (w 0x34fc4c9431b816a 0xfac08684f70d56 0x21bc1cd80b5000e 0x38b4338440d8aa2)) (q (w 0x20244ee8bef07f2 0x2424206889114f6 0x15446c0831b10de 0x2d4459804b1312) (w 0x1c65181c68637 0x30c45f4893b072e 0xc6c49d8989072e 0x10365f48988838f))) (q (q (w 0x34c11388ab0d89 0x18e400d8645070a 0x2094111824b184e 0x224420683a51832) (w 0x294c4fa8c4914f6 0x242435686b50fde 0xc6c49d83df038e 0xb544bc89511086)) (q (w 0x12c35d8989000e 0x71e05a88b30c3a 0x22cc67a8e270fdd 0x36e402586bb016a) (w 0xd6475d41c7838e 0x25e44a888430637 0x12c4c480b51166 0x71e4d181c711da)))))))) (q (q (q (q (q (q (q (w 0x268a171c2e31059 0x71c206c92314a2 0x12ae1d28c188933 0x39e436286e91d55) (w 0x294c4fa8227070a 0x329c33e44d18c8a 0x289438b8431167a 0x2024402880713ba)) (q (w 0x28ac36680bf03aa 0x251c5c444d99696 0x2e2227bc0b51166 0x13dc7048909041a) (w 0x210c26c8645133a 0x12c0e3897912a2 0x24ec2a8886f1b02 0x22cc30e89890932))) (q (q (w 0x3ec409420d816a 0x22dc65b8de11d6a 0x27d40318d6b1c16 0x1fe43f788ed1436) (w 0x254442184f70d46 0x18746c0804b12f2 0x154410680b51166 0x13664c484991276)) (q (w 0x34c00d80871b9d 0x1184232896909a2 0x2fe42eb822308ba 0x294c4fa86c50d1a) (w 0x22cc4bc89511086 0x248c08e8c7b016a 0x15444378007038e 0x134602586451312)))) (q (q (q (w 0x2cf433085171211 0x13443ee87ef0cfa 0x224426c899d0c8a 0x268c0e38923041a) (w 0x22cc30e893b1b02 0x8360258499016a 0x27740db81d30871 0x2cf400d87f9010e)) (q (w 0x267c53f89091412 0x4741ec8c7b171e 0x8342b285751122 0x268c45980070c3a) (w 0x360402581c71246 0x24ec2a8886f016a 0x2a7a00dc9890932 0x71e4bd8d4b01f6))) (q (q (w 0x2d446f088b71ad9 0x8364e389f51c16 0x4741ec8a090631 0x10e449183f903a6) (w 0x6c003848117de 0x12c14b88911b02 0x254442180b51166 0x28944a3400792f2)) (q (w 0x2d445980070f16 0x1e1e8801b1a1e 0x1d7214bc6a50035 0xc6635d835918f2) (w 0x22cc14b88ed0036 0x12c0038923016a 0x2d418c88b2800f 0x24ec206801b0096))))) (q (q (q (q (w 0x184c7454007800e 0x20c454e404b8c8a 0x1c68740b5980e 0x8d43f440078036) (w 0x7c61e681f08037 0x27d43fc8a1b0035 0x12c4d7401b8fde 0xc6673a8982852f)) (q (w 0x25f4322869d12fd 0x311c2a689730d42 0x18c35a87f50e2e 0x332c3ef43d18c36) (w 0x258418c8836881b 0x25cc29f897707a2 0x123429b44818d3a 0x4e19e80128933))) (q (q (w 0x1a100c201000d 0x7fc00344d18b22 0x7ee0fd800683ff 0x1a26cc58b000d) (w 0x163400344f78a26 0x144e2c780068a0b 0x1a29bc587000d 0x81c00345158a2a)) (q (w 0x15862bd8006840f 0x1a2bdc57d000d 0x7d4003457d8afe 0x7be0f7800683eb) (w 0x1a104c209000d 0x16e40034205840a 0x161e2d780068aff 0x1a2c5c5b3000d)))) (q (q (q (w 0x168c28c40078b6e 0x16062c08d348a33 0x222c6c0a50c11 0xe7c5d64009873a) (w 0x6161018184873b 0x51a16ec3a905b9 0x11c64e41478752 0x16462178a708b1f)) (q (w 0x1bda2d1c6bb142d 0xc0c25045af845e 0x128632288d08607 0x23922d9c2070afd) (w 0x19ba240c4810d3e 0x3342c345b78646 0x103433d40cd8b16 0x2394322860f00c6))) (q (q (w 0x13ec35086a512fa 0x1036240897f09fe 0x13ec322860f0cf5 0x1206240897f09fe) (w 0x25dc206853f12e5 0x1a8c47244fb906e 0xf4627d896107a2 0x2402258c48d0961)) (q (w 0x25842468b2f140a 0x15442a68e3310ce 0x27404d80970a7e 0x25cc26084bf097a) (w 0x12043ef8a25081a 0x25e18c83d112fa 0x145404dc209000d 0x112c09b8a54813b)))))) (q (q (q (q (q (w 0xc66038820702ca 0x11141a3866f0dbd 0x391a1e8c3a307c6 0x1662206c3b50992) (w 0xb240d482d319e6 0xfac17982fb162e 0x41c3f1811d0496 0xb4e0868551022e)) (q (w 0xd7c1fd82c10819 0x1a7c43a42f38d76 0x341c3fc8b3c881b 0x21d443886bb0c2e) (w 0x1ab41fd869f0d46 0x120642a824b10b6 0x32c0f782c90159 0x159414489750442))) (q (q (w 0x28943648db719ea 0x14743c4878b13ea 0x154408e885d0d76 0x12f61ba838c8197) (w 0x25d40d482f9043e 0x10c421c83f903a6 0x1f8c12583eb0196 0xb4c1938117020e)) (q (w 0x1544086851d10aa 0x21d408e885d0902 0x45c08387e30d3e 0x1eda065c551021a) (w 0x2774563885b084e 0xdd443887291012 0x1aec065819b0d46 0xb4c193869f10ea)))) (q (q (q (w 0x1f8c08e885d10ee 0x4342a88117020e 0x153403788648197 0x1edc6888a8318ae) (w 0x10fa0d4c39904f6 0x27e462f80bd0602 0xd7c563854906fe 0x6a442d86ad07f6)) (q (w 0x20244f784c913ba 0x21dc40686c70ffe 0x2f604b86bb0aa2 0x37419d832b14c5) (w 0xfec2d18b05037e 0xdf4359809706be 0x2034110826706fe 0x392442d835f07f6))) (q (q (w 0x92c42d83fb05e6 0x2ffa0d4c8550c6e 0x27e41dc81b90a92 0x306c3ff84c90aa2) (w 0x1aec363880913ba 0xfe425e41b9812e 0xa2411082c10372 0x2f442a81a905d6)) (q (w 0x92c406818b0d76 0x41c3f1811d10ba 0x18dc0868551022e 0x20042a8840d0196) (w 0x104c54840bd821a 0x1c1c065c447089a 0x6e604184ce8353 0xd420dfc5150965))))) (q (q (q (q (w 0x2fc442940ab8156 0x22544e4821f911a 0x81c2c542d3943a 0xbce04b878285d7) (w 0x202a17cc09715b5 0x25c5784301812e 0xdd604b873a86a3 0x1e821bec0970ddd)) (q (w 0x25c38743b9812e 0x120604b8712881b 0x1e9a25ec0970de5 0x25c3cf44bf812e) (w 0x13ee04b86ec8983 0x191a263c097098d 0x25c2bc44ff812e 0x166604b8a2e8af3))) (q (q (w 0x335a0b5c09702d5 0x25c66445b9812e 0x182604b8c208bef 0x33a2323c0970fd1) (w 0x25c68b465f812e 0x1b0e04b8d408ce3 0x1a2a21fc097087d 0x25c3a5468b812e)) (q (w 0x181e04b86068ddb 0x3342049c0970125 0x25c02146ef812e 0x1bce04b8d088087) (w 0x356237ac0971885 0x25c6ef46f7812e 0x1c3e04b89d68e0f 0x281a321c0970c85)))) (q (q (q (w 0x25c7344713812e 0x1c9604b8e028e43 0x39ea39dc0971cd9 0x25c32a474b812e) (w 0x1d7604b8e6a8cab 0x35d23b9c0971d2d 0x25c675477f812e 0x1e7e04b8eb48f07)) (q (w 0x16a2174c09705d1 0x25c23b45a9812e 0x5c604b817088ef 0x85a3d0c0971d49) (w 0x25c4d24217812e 0x1f3604b8e088f4f 0x2c4a0b9c09702e5 0x25c48647e9812e))) (q (q (w 0x128604b84a09017 0x172a409c09716cd 0x25c21645cb812e 0x209604b89b6885b) (w 0xa62020c0970081 0x25c16d4299812e 0xc6e04b831a85b7 0x6a106c0970419)) (q (w 0x25c66d401b812e 0x20b62828934812f 0x20c6289857d0fe5 0x1aac421c7f50d69) (w 0x1a1426e804290cf 0x1d7c38b82a305c2 0x10c41ff88670df2 0x10e30e83311836))))))) (q (q (q (q (q (w 0x150403e8bf70a21 0x2c400f84dd0a86 0x1c5c17082a30d0a 0x1e2c3c6875b0e9e) (w 0x187419880430f12 0x10e74788e8803f 0x19f42d4830f0e49 0x1fd44fa87171ade)) (q (w 0x10e40de864d0fde 0x11a43ca83b880fb 0x137641b88fe8163 0x50c47088371335) (w 0x218a2d4ccf50a8a 0x4e469f8a650206 0x1d3e59b839b161e 0x1aac4cd8b1b1b85))) (q (q (w 0x355a431c5a910ee 0x15244c886b50c2e 0x2cdc5cc486390c6 0x4541d2816090cf) (w 0x224635586b490df 0x1aac47a874f1335 0x4e4530474f80c6 0x23d44cd82050736)) (q (w 0x1d3e03186ab0e9e 0x11c4455c4d919c5 0x219c3a786b488e3 0x18742d4887710c6) (w 0x6d60bf81b48b53 0x261a431c3ef1119 0x9ec11048b38a8a 0x6dc0bd85a0918f)))) (q (q (q (w 0x82a2d0c11d0362 0x221c263870f0b8a 0x82e03183b912f6 0xd743f280db06d9) (w 0x17160318d030b9e 0x263a2e7c9cf1709 0x194c6bd48d187c6 0x1ab408f8b3c91cb)) (q (w 0x23b620f8990823f 0x2812480ca7f0db5 0x272c5fc49098f9a 0x1b14343868d1496) (w 0x2436322809f100a 0x248e0fa82090159 0x2cf249acbeb17b9 0x107c49b89050f9a))) (q (q (w 0x28c441d8949081e 0x1b6c351898b0c1e 0xefc3d282f09277 0xc9c19e8935132e) (w 0x385c219843103a6 0x24ec446811d0106 0x262c50287f913ba 0x107c49b89050d46)) (q (w 0x108c2108a7f081e 0xf4c16a86db07f2 0x24d64f686b4877f 0x264249dc3a503e1) (w 0xe5c0d443bf877e 0x133432e494f87d6 0x254636087f30cbb 0xa244b0c66f0dad))))) (q (q (q (q (w 0xc7c08181110f7e 0xe6c5878d3f1c5a 0x25a42c4858692d3 0x28144828891130e) (w 0x254427984eb0c1e 0x1b1c4028a251316 0x26441df891f0d76 0x1aec30e8c508b0f)) (q (w 0x254635d8c509123 0x2fbc4c88c0f1451 0x1b1c40489dd067a 0x1a8c2c349698d76) (w 0x154c4b245879462 0x25de3078c6692e7 0x1e8c4c38b0f10d5 0x2b5c2f989650a86))) (q (q (w 0x9441cc82831a22 0x1ad4356890492f3 0x2b4c4c8497b872e 0x262c37183b492fb) (w 0xbdc111825d0582 0x29744c842f785f6 0x13243e282f70182 0x1aec36387ff100a)) (q (w 0x263c1ef83bf123e 0xfe42c389770d3e 0x25ec1ef8445089a 0x25f448240c192ee) (w 0x25dc0608a91167a 0xbde36c89908183 0x247c35d8aeb0181 0x30634f898f077e)))) (q (w 0x3af44bc8969115d 0x28944bb8b3d120a 0x30449b86c7100a 0x247c34f898f0d76) (w 0xc1877e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,13959954528),(4,869298094457823392),(7,14631403653),(8,11363649242107861999621),(9,13577299089739947188265),(10,981888085410554019),(11,14631403667),(12,14631403683),(13,933444572279579254040194949126),(15,267421345020561224264780644380),(20,6085386449600359341903236829511696),(25,62870636617056572025176197),(27,125357748953229),(32,31434506572966152534138886),(33,7822230192366018846740),(37,68726255165481),(38,13577299091388744728593),(39,3984960646211910934573),(40,128106527785063),(42,89464347758918368374235141),(45,9740205143287027277828),(46,837725059920863261),(48,59243748495756043683463301),(49,974901),(57,900812294115631236),(58,10478746006902391676948),(62,513198980972165316912192697273659051843590),(73,30529029805961730265759748),(75,119697676230352541602906178),(76,25233776693),(77,114362162487392),(78,110513871790176),(79,1896084169378045988),(80,869295344269279364),(83,13423403111),(84,128108407095399),(85,97318323159199),(86,11678236816),(88,262470492258837264976979705860),(90,4462657533597784471198915513000069),(92,1657384043479703561),(94,6678428501743675908140),(96,954862638415577172),(98,828762947018997908),(101,7121289990349184671904),(102,14765138016),(111,124824616366432827151122451),(142,102815948365981),(143,4612172464368527007780),(145,11437512780695071825939),(147,3210012722242485723161),(150,70125113998057619821215897),(153,968384431072108646),(157,824246153520513171),(158,14429905043),(159,109961364021272),(160,963870386419851410),(162,9408974484765070073881),(163,58337423097463289532391577),(164,13577299093589848760393),(165,292768064330965017),(167,7342614845350193201204),(173,6899911046515465175184),(181,427414925790639929054189556803002207272983),(184,933444572316472748785891991558),(185,1072092950132913222631555522566),(186,9298023790596242014249),(190,460569311105528989155484401811),(193,68723033874473),(194,7674714822310257369228),(198,959379434061930649),(200,477900472504160116484682752137),(201,29139809894420),(202,6789194545579271716903),(203,85838345315541998721253396),(205,97318390276254),(206,7121285480700766822549),(207,7121289990349184696464),(208,547231461933678811951114969221),(209,119860458881048),(210,995364242830393397),(211,1950091077801451545),(212,7121289990349184671901),(218,8117553784117240504468),(220,7121303502796663005325),(223,7416482938119330529376),(226,1139516821147672745),(227,983017481616946023962196983814),(228,7084410014100092207265),(232,53199119357137852752724021),(241,1441205211434975257),(247,88521357631584),(248,869297544769151129),(249,69218567076679453313663109),(250,106113677910112),(253,88521223381088),(255,88521223315552),(256,106113677893728),(258,88520954880096),(259,106113677860960),(260,106113677795424),(261,309071425490451781136481700532293059833587602141790212),(262,1032479774832113866773736267782),(267,7626953571580080311196115892887558),(271,93095110232458807612948508),(275,13134568226422339739683),(294,56631627259949),(304,69217681669002059599462444),(306,1026919682362613907),(313,10846928735012546469922),(314,10847144907794660253730),(315,10847144912193109418018),(318,92919941062758),(320,96218610196582),(321,100616656707686),(323,869297544769232935),(324,100616522457190),(325,100617059360870),(326,819750800968704162),(327,57430913249740898260287591),(328,819750800968704103),(329,819750800901554279),(331,1144052850595635241),(332,2535553760174147400196065637867526),(343,6235751686022798426260),(353,986392784549552285),(355,1441187618577702937),(359,11544125607),(361,7822122132361160572949),(363,21542912103),(365,309516445028898811628503769094),(366,869287647083921553),(369,7121285482900595450013),(370,855786745417277594),(372,7646777938229933442436675477413894),(373,120959232319584),(374,463926290916220973),(377,19042721724462630468452358),(378,71333486338787194642399372),(379,130856112341076),(380,163424709612943488351884935172),(384,14611532742963090702365),(385,911225422667816618447994347567),(387,77075773269958246540673171),(392,869298094726135952),(393,58337681405931764204232855),(394,14362927207),(395,131403519107230),(396,532374972536448150870152126560),(397,37782068106719706889920518),(398,140200484626535),(400,69218936178212807294337126),(412,68726255165485),(424,309517956370640773950334025734),(426,58035339221018021035573392),(432,14499438109751106387972),(434,119988322832710093093519364),(440,3800484171886946000916),(442,1393944955634237999951901235275096629882961924),(443,959372284820365376),(446,1783450743219552262),(450,13134644785965663854597),(453,14020912673430140526628),(462,7933005281335363051673),(471,70125113944014424292753561),(472,125908443381844),(476,1783483732595408962),(478,94905178111042243969409047),(483,463904850171043881),(488,77078355922233100755869799),(491,1139514622123343916),(514,11437512782895236112425),(518,1765436344710070278),(525,842274297670394025),(526,93696104699460626340290579),(534,7646777936115420112298391967596569),(543,237698391407338813264566026246),(551,89070240825411),(554,1860053724232704050),(556,108312768168068),(557,109412279795844),(561,32521845886947411776437106542005594619067152662534),(564,11953868503918762827780),(567,507616170865179719199959908485),(568,8449568162991060492384),(571,513166580978933210479459937384032987299844),(572,71334482607099954548801669),(573,729669461565677652),(575,1026937276964864197),(576,1805968741356404742),(577,89464348029142593159110664),(578,1026937276964839556),(580,13208332681419566948390),(581,179226167279687),(582,118210990497894),(583,14362935495),(584,15301681255),(585,17047609447),(588,1044953324540182630),(592,4612217498713587204125),(597,7121289988699245977733),(600,8560257638483816382566),(602,8449545644995675234437),(606,1841997538375368710),(607,1837526928123854914),(608,1769972933713297474),(611,1824016129241743426),(612,3383611),(613,112710814679172),(615,106115691405456),(616,139103053258848),(617,89070240825351),(620,121510330343520),(621,911225422741639634535168999440),(622,968373982288478262),(624,269896318663066720822047588356),(632,869294244891959449),(635,114912724066400),(636,89464347794952113531158536),(637,1806001730732261442),(638,128107467563177),(639,973128469113632278444939690020),(640,114912656949392),(641,900808995714924616),(642,139103053652064),(648,12396644407632368042000),(649,121509793472608),(650,114912455172192),(651,140203705983159),(652,114912656490593),(653,1825629815405912092242252031639556),(656,1148521271623344231),(660,66801010733993954571919496),(667,121510330736736),(668,7895936133009253769302),(669,130857454321766),(679,117110874079296),(688,121510733455456),(689,139100435521590),(700,262472305979671137239836409884),(701,139103053766752),(702,121510732996704),(703,120960239009888),(704,1139532208202743836),(708,14228324449),(709,14765260896),(710,1144002826306986102),(711,163424407381515613989675089924),(712,58337054131051667529572405),(713,8449514104402369257605),(715,76472122102460217629507717),(716,262470491963644309505084358662),(717,107598235323386772274356229),(718,208915598762085),(720,4462655056206437877886798097711188),(721,4612172441275964211226),(724,25235013673),(725,71333560125763489614766213),(726,7822230225905956069522),(727,37782769240638636752740393),(728,119997251088368065554128902),(729,990906280184062048),(730,11437445230550092947478),(731,16040583271),(732,53171270007002193249724695823788670982),(736,13208400240362920927302),(738,68629448161616872110954949991909859334),(740,207996898847158477818741964804),(741,37782658429555511650361350),(742,7010591510957521100953),(743,4612217500364532310045),(744,17047609518),(745,128108474212454),(746,1148518521636069513),(749,195728371114020),(750,113949376025397332955013156),(754,13577299093589848334377),(760,1144040213863538790),(761,128106594902118),(762,128108473950310),(763,51176616607988650182734148460234194948),(764,1071974370401108070),(768,13134568225872584286281),(769,13208364209366676987945),(771,15089873537195483340806),(772,7707625161601091249870353375412230),(774,89464311009550906924777497),(776,1148518521636069520),(780,119997251088368065889673222),(783,828762947891437715),(785,140203772993638),(786,118210990096486),(787,1031442525658071142),(789,1044943977483411558),(790,8707894634869326946406),(792,1396220891536728086),(796,1603340298196131876),(800,13134563722822712401961),(801,15053106174029839482925),(803,7708078258234492957876059268947974),(810,14611532742961547198509),(814,138554371768539),(815,262473817026188621641226010630),(817,500913590795190158026228842779478512041990),(818,995415928467324956),(820,1648378493627318318),(821,1148545460073734246),(822,13909408038711806238761),(823,16040444007),(824,119697676230361337964535874),(828,631405037375547270572576899225),(837,14610114065644726231046),(844,15532708014095745040434),(851,13540234422471194910724),(855,13208332683068834390054),(856,108210298805169410995052585),(865,980545228758551464768329465862),(871,1441187618846138397),(878,2028404381750012634529708617285636),(882,14499438098204019703812),(883,1825580282690812405835944039596036),(884,14647012050793696116740),(885,563006585048571949),(886,309054435489309510021877967085213273018297121681571846),(887,71945804071840637702660987189910020102),(888,15089733908562725355524),(889,6247232241761881723086555094056966),(890,14610114065644726198278),(891,14462540113055049785350),(892,3481897),(893,11400650838089163898900),(894,3547417),(895,15237708729900702588978),(897,3252489),(898,2760969),(899,1072086601833347573243160272902),(901,3350797),(902,15053020601789300105250),(903,262470491963644302907209203716),(904,15385134061506068627506),(905,20771581015987041608426772020129579014),(906,8707732492637753811089),(907,3481969),(908,1703885825068828578298268649308164),(909,3252501),(910,3350805),(912,7708107968794513469805570184945670),(914,7708107968794144530410048858595334),(915,124826203092707527279206455),(916,208915598884965),(917,20737605733),(918,1703885825068828578299368362262532),(919,3514653),(920,3547421),(921,869295343665283174),(925,29016544167688114276597769),(926,8560158545546373832840),(927,3252517),(928,3350821),(930,3252519),(931,25233383465),(932,3350823),(933,262470491963644311155090112518),(935,1144014920934678624),(936,824251651682672790),(937,3547433),(938,1441187618577834029),(939,2150098839976533167854894152990724),(940,3350827),(941,3416365),(942,237704134395291305010513772550),(943,3481901),(944,3547437),(946,58337681405931764137042073),(947,12819243169),(950,55617007930405251917725829),(951,1387155418434150429),(953,1805970391362158598),(955,77075773301490041740353689),(956,6789181034780523896965),(957,3416379),(959,517280375533227853162701372656582060457988),(961,63140865363456567636623088149843804166),(962,774708206148550700),(967,208915598368813),(968,2251609940124371713167009396408324),(969,130307430506668),(970,3252549),(971,212947450041573385342862540804),(972,3252551),(974,3514697),(975,2393581853775686432798961622548504),(976,562209614730481798911291803839156705517621),(977,14228717593),(978,815242252061605928),(979,71946574880161485753076496610791489560),(980,61146678563863869729240144123164606480),(984,139648849559684),(985,3449173),(986,869295344202227814),(987,855785096552456355),(988,1026909785281298532),(989,1071984269093052518),(990,963859390498111574),(991,954852191243370580),(993,36874525160252848241590292),(994,3449189),(995,3121509),(997,3383655),(998,113945870481970540329541638),(999,810737003167514676),(1002,864780198695960640),(1004,1328622920084013102),(1005,208915598516253),(1008,819744202422255670),(1009,729666712316706840),(1010,15237560108916392214578),(1011,1134996176338190460),(1012,123324453689205225219964973),(1013,125358956970084),(1016,65893984305373307922112576),(1017,119860996178004),(1021,65894279507321682803384404),(1022,1396149973036736534),(1024,94568201232428),(1025,125356406022196),(1029,17282053283476920079816086360793677830),(1031,8449369985366539518054),(1033,309520675568286676732638101529),(1035,968384433085423718),(1037,1026913082406707240),(1039,842268249416818790),(1041,968384433085554790),(1042,170159129985684600992166132798790010339334),(1043,105015105847459),(1045,117110873784372),(1046,9335047916674335113280),(1047,824251650810232934),(1048,995412076418302036),(1050,7933005282983690838118),(1051,14430052454),(1052,864796144097034298),(1054,62870636635070970534658181),(1056,1071982616738316390),(1057,28455125096),(1058,107603142170822826023886889),(1060,69217755442460957411967078),(1062,7379521872335181889608),(1064,1031433178601300070),(1073,9335007368334031880220),(1075,206725233164329),(1076,507612242114560930430376452229),(1079,7859182269644892479638),(1081,1441187617906696224),(1091,14647012061241271173124),(1093,119860458913820),(1096,563009331009085481),(1098,25234210844),(1107,13423018081),(1109,959374483306782816),(1110,119860459012136),(1113,117661971939353),(1115,208915598581837),(1123,824252201639903395),(1125,119860459044908),(1128,7822288785896928936020),(1136,17047290008),(1138,563006585048506404),(1139,119860459110452),(1142,954868136913854548),(1144,7416487432919978786868),(1150,7084364964907732607040),(1152,17114292368),(1153,119860459126838),(1156,37782658402533364264574982),(1158,563005484932866084),(1162,7859141738347287961736),(1163,118210788843673),(1165,7121267468501817540761),(1166,7221003337553885376090680167538786),(1169,106114550341728),(1171,855784545856987238),(1175,17047404641),(1177,169328347652115),(1178,531481934996946976),(1181,869297544567824537),(1183,15385147564608570368041),(1187,25233367081),(1189,279253417023684628),(1191,869295345544568989),(1192,563009334029017143),(1193,869299193969549478),(1195,89070643593348),(1197,527423211641342280234077159557),(1199,7121285486199130292377),(1200,17114185831),(1201,109963377287222),(1206,7379553414028603498597),(1209,116561655111764),(1210,120960507445400),(1216,138553096503420),(1218,208915598680141),(1222,9408974501257744490521),(1227,463042169349179571497212215443),(1232,1891643242383736880),(1237,1135017615338291286),(1238,60755311598653848641806438),(1240,175926223028269),(1241,1441187618846335021),(1242,855784546662424678),(1244,1603340847884836900),(1245,208915598630941),(1246,116559507628072),(1247,13208337187768711438383),(1248,1148522371202113639),(1249,855785096552423587),(1250,842273747243344016),(1251,3416373),(1252,3088693),(1254,3121529),(1255,25569443944),(1256,563017031550337128),(1257,208915598770235),(1258,3449141),(1260,864796144299327633),(1261,11437661434119002185778),(1262,3547457),(1263,169328482099220),(1264,169328750534692),(1265,463926290513502228),(1266,108203214755541699262930991),(1267,4612172464368526991396),(1268,563017030879215719),(1269,21542772791),(1271,3383607),(1272,2629943),(1273,3088695),(1274,3416445),(1275,4612235493320216125472),(1277,1144013822027341973),(1278,1396170314471628838),(1279,169328750534676),(1280,563000534916046868),(1281,1387164214124494889),(1282,25233760311),(1284,855787295844049043),(1285,1387164214124494893),(1286,1387137825644060713),(1287,1711489362825265260),(1288,886458763938104537794700689430),(1289,1387141124380270633),(1290,117661166641224),(1292,17114341559),(1293,3547445),(1294,954846687443263509),(1295,886400735498763035597200613417),(1296,3449143),(1298,3449209),(1299,855784546662293651),(1300,4612235518062315241520),(1301,4612172457769041264672),(1302,2089023),(1304,12147720276),(1305,833265447134036008),(1307,6287965451343852906103033670590514),(1308,8412440461270913384512),(1309,8560118005452542083217),(1310,855784545856987280),(1311,25233899623),(1312,25233776741),(1313,7933059328928938008729),(1314,1148520721599021159),(1315,69218419556783805007446152),(1316,905319193217540233),(1317,25233899621),(1318,7932928714642595979400),(1319,1711436585125978141),(1320,17114341563),(1321,3416421),(1322,106114751733918),(1323,531481387657101348),(1324,37783433323401100503883788),(1325,1387141124380139545),(1326,140200686117008),(1327,828762948092846230),(1328,828762947555868816),(1331,869295345141883030),(1332,1396149973036736550),(1333,31435797993673398709297188),(1334,8560194562796574277764),(1335,3080295),(1337,1387138925356941332),(1338,37783433354957087979618372),(1339,968383883329609831),(1340,208915598639163),(1341,1711436583582261277),(1342,531481934996832288),(1343,140200551866512),(1344,88521357598816),(1345,140200551833744),(1346,1148519072331456662),(1347,14020552419000424833116),(1348,468404601373360148),(1349,175928370536465),(1350,7933059319032393703527),(1351,8449514118148009566361),(1352,106114751766686),(1353,8707705475438841536675),(1354,9334921797192467718304),(1355,869297544769233046),(1356,8560118009301034098824),(1357,9408708773487171707040),(1358,106114550341789),(1360,6899911046515867852950),(1361,1148521271623278762),(1362,1148520721666203798),(1363,100065759371318),(1364,869298094726308013),(1365,7121298999747529793705),(1366,842274297670262934),(1367,13577299091387066753033),(1368,968378385838825631),(1369,14362542165),(1370,105563317510208),(1372,846779546565206189),(1373,855786745685557292),(1374,11585104753182225391642),(1375,36558070225395202000857500425334759508),(1376,64986551989824697889136788),(1377,208915598639155),(1378,855787295844180131),(1379,1441187618846335024),(1380,139654957080733),(1381,17047437516),(1382,1441187619047350281),(1383,106114550341785),(1384,169882936098924),(1385,17114259615),(1386,13134644787066249322537),(1388,13577744959298806849577),(1390,14429905049),(1391,8560248627436069265541),(1392,108312969625746),(1393,175932665503806),(1394,95668317429913),(1395,14429708441),(1396,13208400242012121243686),(1398,17114316911),(1399,869299193029795985),(1401,869298094726373530),(1402,1387155418031357977),(1403,55531981414441),(1404,7121271970451103596680),(1405,89464311135655545251635236),(1406,114861087508179586827198500),(1407,14362771575),(1408,1396215947962236935),(1409,11437445232199628939305),(1410,4612172442925231693872),(1411,140203706032315),(1412,562985691509088301),(1413,11437445230550093021225),(1414,7121285480700766822554),(1415,968375087236694169),(1416,126035128867289459990429732),(1418,9408681751889541537939),(1419,71334187369106840803901597),(1420,9335038892430503157900),(1423,8117414157133615824917),(1424,487803992560157214805417148549),(1425,815246651652546713),(1426,207261901692964),(1427,968378385838825625),(1428,8412580083309285474341),(1429,175926222856224),(1430,121510330073116),(1431,118210789040281),(1432,11363649243207575085076),(1433,32644797613767974040444964),(1434,15302459497),(1435,17047142519),(1436,81920596025394),(1437,102266461061291),(1438,25233784887),(1439,71334187369105191335133341),(1440,13208400242012121243718),(1441,66498041364285305107202188),(1442,2398342472200383283220),(1443,57178296066084),(1444,11437373172956055117849),(1445,4612172464367923232816),(1446,4612235516962534981680),(1447,117659959255191),(1448,169328482099236),(1449,206725233164392),(1451,1387210952025743396),(1452,563017031550304357),(1453,109964048375872),(1454,1031445275242733716),(1455,17047396476),(1456,139652809531549),(1457,17047134308),(1458,17047134332),(1460,17046880342),(1461,109962706198572),(1462,584366036150313937223810293917),(1463,17047724116),(1464,886458763938104537795170590761),(1465,17047027817),(1466,17047724129),(1467,17046667289),(1468,11437512780696078565398),(1469,10920927384338698674184),(1470,139652204601369),(1471,17047134292),(1472,117662039179350),(1474,1711436584387567645),(1475,9334921800491069710505),(1477,8412539553111730233449),(1478,5172479970607750160716800273358996),(1480,824254399589310608),(1481,2398315447853504561184),(1482,1761303),(1483,17114292407),(1484,25233899561),(1485,106115691372688),(1486,106115422715932),(1487,3726535069304392884265),(1488,17047404629),(1489,13577290084191100805168),(1490,563014831855960156),(1491,208915598639149),(1492,864791744037437504),(1493,62870636635070971071570060),(1495,9334921798840795529369),(1496,114861087508177387602157604),(1497,486445391383273517),(1498,6678482553739794333720),(1499,7121289990347640987785),(1500,60755311598652749063069798),(1501,7416419872882147139732),(1503,13577290084189959725097),(1504,55617340025843423485517960),(1505,824258247879975048),(1506,1026937274548166740),(1507,14429659283),(1509,563014831587500124),(1510,57178296066068),(1511,231453976010793),(1514,869298093987987519),(1515,8412471985915394564120),(1516,56826413320329801267052684),(1517,17046896725),(1519,14362787959),(1520,106115154280476),(1521,1441187619047579689),(1522,455617249233495442757501714565),(1523,29017319088586640263872516),(1526,64986515123349348248256564),(1527,175926223028265),(1529,7416415369282788204646),(1530,13577952160616062713904),(1532,13134568224772870971428),(1533,139102986403949),(1534,108203214751036998446268454),(1536,4612127416274806808612),(1537,8154415749262129758261),(1538,2089071),(1539,66498779238551853317988485),(1540,9408681751338846199955),(1541,14228635732),(1542,14227767359),(1543,17113669695),(1544,13577952115535817203760),(1545,8560230603689764896913),(1546,125906966970432),(1547,6004321182859828938082193601011720),(1548,6936804533563640979589),(1549,1441187618846269481),(1550,1441187618846138393),(1551,10921269685947455553572),(1553,1139514621720789020),(1554,15237830327094399754299),(1556,10920940892388331929605),(1557,1441205211435089949),(1558,105564659392553),(1559,100067638698036),(1560,1148524020201087126),(1561,139098422280216),(1562,55616823408919120069165201),(1563,792346611657771228880831881257),(1564,10920940892388331905032),(1565,8322318388),(1566,1711436584656003117),(1567,69218235075823471862808709),(1568,7261909810680061145035885890830374),(1570,207262304419888),(1574,68915450200581002192322588),(1575,1657421977034260584),(1576,563017030879215671),(1577,1441187617638129681),(1579,55617339989819574940057736),(1580,7822234727856114671700),(1581,1044961021390069893),(1582,13134568228071808999492),(1583,96725650673923516201844767),(1584,10920972448372451778596),(1585,7896021708000048857174),(1586,8449514110450958409861),(1588,954862635194359892),(1589,99516003680280),(1590,7822234731705210650708),(1591,1148524020670668953),(1592,4612235514761900826665),(1593,37783433336941040000933929),(1594,169882935853115),(1595,4612235516959112183844),(1598,563017030543646756),(1599,89464348038150891925479432),(1600,7121294495048188510236),(1601,463926290647719977),(1602,10920940895137379459110),(1603,57178161823764),(1604,954868685662224433),(1605,8117436689976502100125),(1606,970656216033894804763724611600),(1607,202864257908784),(1608,1441205211435089951),(1609,1441205211435032607),(1610,309521886412761358952064237618),(1611,1135009372893569078),(1612,465521675725584822268471689356),(1613,963875884916981809),(1615,13134969048988400787492),(1616,7121289990348245041297),(1618,55617340003333672759754888),(1620,1387164214258737193),(1621,13577299091390623916077),(1622,8412553066102185599013),(1623,13135149241901763043426),(1624,7221052862712165347956814435360866),(1625,7121271975400449507472),(1626,55616971036922052972101768),(1627,25502392427),(1628,175926222970927),(1629,10920927384338698674214),(1631,9334921798841265365145),(1632,70124486732196270763475077),(1633,1711436585126092892),(1634,940942028867007175288410570820),(1635,107605761626497342771732516),(1638,119997251088368065554096134),(1639,13134635782615975370820),(1641,1441205211434917905),(1642,1603350193599184932),(1644,64382716264812289597800581),(1646,8560118007651766509701),(1647,208915598680155),(1648,1711436585126076507),(1650,1148519072331587753),(1651,117107921231941),(1654,1333121018059104294),(1655,208915598762029),(1656,120960977428637),(1658,25233776681),(1659,237708969987889299084955287558),(1661,125908309475412),(1663,1139532215987372060),(1664,107598382910851808959569961),(1665,119989614136321549866778630),(1666,107605761608481292780216356),(1669,1387164214527172649),(1670,983017480915911197966488092676),(1672,101167352037535),(1673,66196547783655892404306060),(1674,828749752879448200),(1676,6752269527286323290248),(1677,175926222757905),(1679,66498963701488990584733843),(1680,229256563884124),(1681,1144053408404865052),(1682,230282237405934552025275613188),(1683,1139540461855670429),(1684,111230473590440228846837805),(1685,1711436586065633372),(1686,2210990642487842662560749511032836),(1687,869297544769233062),(1689,1657385143259897873),(1691,529893954117221069737363128465),(1694,76774906955189633609343124),(1695,968375087236587668),(1697,139102248345788),(1699,855786745148711066),(1700,869299193969320086),(1701,119988322805682997972582406),(1702,1711436585126076493),(1703,1711436584656314445),(1705,986392784616775837),(1706,56826413392396192471875724),(1707,17047396452),(1709,17047527449),(1714,990909029500035205),(1715,55314997764342644034043956),(1716,119860459274312),(1717,1878069770264682516),(1719,208915598860396),(1720,990909029500002437),(1721,15385579921718139854884),(1723,109962437926952),(1725,59380540940324),(1726,139101106634816),(1727,17047527548),(1729,117111411146824),(1730,175938973737008),(1731,7822320263809011974215),(1734,138548666663009),(1737,1148520721598955670),(1738,207262304419881),(1739,117110203187254),(1741,117110874275904),(1742,140200283398255),(1743,8449568162993812086937),(1744,117110202990646),(1745,139102583029846),(1746,117661971955737),(1749,7859177755599434850368),(1752,1148519072331456665),(1753,1139514622123278364),(1754,17047527508),(1757,93696104951668803683893295),(1758,1387164214124453908),(1759,6973684503757633945628),(1760,107605761608481292780216365),(1761,17047289953),(1762,139100435169332),(1763,1387155418165714973),(1764,49186790657690541945617043362045624329),(1765,11806208975237772714001),(1766,2398355982999265452057),(1767,60755754297986471634763909),(1769,206716105695273),(1770,14647102120587623063570),(1771,1387155418031431685),(1772,6715430087282637553718),(1773,6715394058485618589750),(1774,6936800029964013740180),(1776,208915598630997),(1777,1144013822027309205),(1778,17047724084),(1779,17047388257),(1780,13208400242012188368963),(1782,139648849444883),(1783,500913590795172812358495225103784989622278),(1785,9297974257601974780028),(1786,6789163015433339699345),(1788,13577366645383625023529),(1789,25233760309),(1790,1603340847951945795),(1791,11437841578103627202582),(1792,1387155418165714969),(1794,1333091880732508168),(1795,162738995732487),(1797,169330495365139),(1798,99517077291048),(1800,1441256888481456169),(1801,7859042644861767557144),(1806,11585104749883287748634),(1807,119997251088368065889640454),(1809,851283137400242204),(1810,6973684503756694421532),(1812,539803519245128170964003504172),(1814,968378385771700377),(1815,983017481616946023962465419270),(1816,3456863261245388522103767670001652303042691088),(1818,732894054970293563059209576484),(1820,71333117390393272435875973),(1821,9298154421375527026716),(1822,68726255165476),(1823,9297978736455878959163),(1824,15495760475056417284141),(1826,1148520721666203814),(1829,102266795630643),(1830,4612140932571649671200),(1831,117659891892310),(1832,117656066375732),(1833,56631627194404),(1834,562209614730481798608949528846823449624582),(1835,2028404381750012643538557139468292),(1836,1387164214258737197),(1837,9334921792793481552025),(1839,138552760303716),(1840,1387138925356883993),(1841,1441205211434917917),(1842,1387164214527172653),(1847,8412616086264694620268),(1848,6899816456628497383448),(1852,1711436585059000412),(1854,7084401007450525270044),(1855,855787295843983507),(1859,10920940888539839733768),(1860,1441205211434917913),(1862,6288235307460345269194200354848786),(1863,57178564501524),(1865,1711436584387452957),(1866,9408807857626910466201),(1871,70125113998057619821199513),(1873,468404601373433897),(1876,855785096552505507),(1878,13135468946347813937197),(1880,15952378985548133978257422431836897286),(1881,1697914240901750829),(1886,68727664902247),(1887,563014831855960123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18cc2d3818f0af1 0xedc21984e50aba 0x1dec3c386c9076a 0x5cc3b889ef1012) (w 0xfec0b886b5042e 0x63e356835f0d76 0xb5a060cc690181 0xffc64842d78d5a)) (q (w 0x161e54186da877f 0x28c22d3c4ed0b3d 0x1e3c51840c18182 0x261a371c9f50c67) (w 0x31442a089051d2a 0x19244c88a310d76 0x262c30780c1119a 0xc1c482477b8b12))) (q (q (w 0xde41118c6d023e 0x43434f83a7131e 0x24143c58c3692d3 0x7c5cf8bcf130e) (w 0x22344b488af0462 0x27da00fc60f0c92 0x28c435d8a29181e 0x32244c8801f03be)) (q (w 0x19242c4877b126e 0x262c30780c1119a 0x32ac6028990803f 0x76c21c878d0e2e) (w 0x38b44c3477b8c1e 0x2334371878892d3 0x1aa44da46e38182 0x28945e786b5115e)))) (q (q (q (w 0x201431949778c1e 0x10c448283f912ee 0x24dc64486e31366 0x18ce4c580c1119a) (w 0x2e401284a317cd 0xccc15185df0d0a 0x2952251c6490462 0xe8c222844703ea)) (q (w 0x1d4c52984a28dc7 0x2f3c3fc87ef0fbe 0x1e3c04f88048947 0x1b8c45782311462) (w 0x1ad24bbc0c1119a 0x1c3a251c60f0946 0x28c20b7c16d02de 0x264420a890512a2))) (q (q (w 0x23344bb860f0c92 0x262c00f86330182 0x10546288904803f 0x264435d860f0c92) (w 0x30446683e3131e 0x1dec431898c8c67 0x261a3bdc0c1119a 0x1aa43558283161e)) (q (w 0x289459e86b5120a 0x218e1d384310f16 0x2ff405482671475 0x8f45f38497092a) (w 0x26e42eb86850446 0x1fd43e58a530e2e 0x183c32487ed0fde 0x125e2dd86a9015e))))) (q (q (q (q (w 0x26443bd886310d5 0xfe431989371912 0x7c4c5860f0182 0x125c51f4633915e) (w 0x24144da86110d52 0x21ac1d3886307f6 0x24dc64489910ef6 0x262c30780c1119a)) (q (w 0x125e31988af003e 0x31423bdc507000d 0xbda431c6bb0c1e 0xbde3078a290cc2) (w 0x8240568ce51321 0xbdc193844b03ea 0x263c35d8863120a 0x18cc24b83e30746))) (q (q (w 0x262c06088cd0c92 0x25a217bc8af003e 0x316224bc5890a82 0x162409c8d3f14be) (w 0x22bc2a089870732 0x234449b42f785ee 0x27d44d9878f0c67 0x292c3fc87ef13ba)) (q (w 0x233417b89050d5a 0xbde00f898b0182 0x19245cf89510c65 0x125c5f346338c1e) (w 0x177c2d1849f07f2 0x16f42df87c502de 0x1ec03b80790d2a 0x29646398c71100a)))) (q (q (q (w 0x22344c786bb0f1e 0x20ec4a483e107c6 0xccc118860f0c92 0x2f8a03bc633120a) (w 0x26443c587df1822 0xccc03b8937179e 0x2334324801f05ee 0x7e4c5860f0182)) (q (w 0x7c48f88ed1815 0x142c012879080ef 0x318432085df0a1a 0x294c342867d0546) (w 0x1fe43f787df0ea6 0x192459e8bcf0946 0xccc11886ad0c1e 0x27746c240259906))) (q (q (w 0x233419b8b3d0ff2 0x24da060c9050182 0x264430780c114a2 0x262c00f891f00ee) (w 0x162c2748006803f 0x3060a1858880ef 0x353217bc1fb02cd 0x1a8c00f44978c86)) (q (w 0x127e0ff80ac803f 0x1fe44ee807d0861 0x3034389407d8d6a 0x27d44e98a7909ca) (w 0x18c4a48a3f0fde 0x181400f88e906b2 0x1032272c91f1076 0x1b9470e83b70612)))))) (q (q (q (q (q (w 0x317c38880db0dce 0x1a12286c35900c6 0x30742fb84d7065e 0x1ff226bc7190e1e) (w 0x2e34319c90507f6 0x135c49980d510d6 0x1fcc2ac850d0d7a 0x1b5431b865b0bae)) (q (w 0x2524405888d07e2 0x13244f780e91076 0x1c5c3f78a5313ba 0x1814643802b0fea) (w 0x2644272898f06b2 0x233411685bb0fda 0x278411a88af0476 0x18c51f87f91436))) (q (q (w 0x135e00f88e9123e 0x7844828b8d10d5 0x223453e8ac707e2 0x3a40318d1b0682) (w 0x23a448f8359190e 0x354319450d803e 0x25244358719171a 0x2234074891f1076)) (q (w 0x22342c083f10182 0x22bc286880b09ae 0x8ec11a822d119a 0x27744f7883b1292) (w 0x1fe450d89e10056 0x263c1ac8605190e 0x28fc3f6899109ca 0x247c00f88e900c6)))) (q (q (q (w 0x135e67d898a8183 0x202a060c4e50182 0xfec02044e58bfe 0xa661fd82988a1b) (w 0x21222c0c4750f7d 0x1ba2319c82f0262 0xbfc10986f50056 0x10cc4f089ff1266)) (q (w 0x277450d83b50862 0xd643f687f90992 0x262c31389868427 0xbfe6fd87a30a8a) (w 0xcbc37a8d031315 0x1aec218843319f6 0x277441d89490426 0x1fe450d893313c2))) (q (q (w 0x29f21dac01f11d2 0x340c37a837d0682 0xed2321c0630c1e 0x23a414182ff145a) (w 0xfec0a542ff803e 0x7c47482ff120a 0x241414c8cfa8297 0x25944c580710c66)) (q (w 0x252435a861b0c1e 0x135a17fc0631076 0x252402082990c1e 0xe8433c43b59076) (w 0x88c1da89050506 0x286c21889e1064e 0xbfe17f87f913ba 0xfe41fd89271209))))) (q (q (q (q (w 0x23a40a5886b05fe 0x1e8421f414b803e 0x352c30c80db19f6 0x23a441d894906fa) (w 0x1f9217fc98b003e 0x32dc06d87490e1a 0x33ec38c8c170d76 0x252417f8d1b016e)) (q (w 0x1fb40218a7d1076 0x306c3f789f50ea6 0x10c41ff8359158e 0x894119833d13ba) (w 0x286c685898b13c2 0x18c30e86b50ff2 0x7c474814b115e 0x10c0f085f68087))) (q (q (w 0x27841ff8233044a 0x277450d8c1b0862 0x187453e86b50ff2 0x26440a588af067a) (w 0x18c41d89490182 0x10e00f891f11d2 0x266c060c53f1321 0x42c08087b08297)) (q (w 0xed67058e2e85ff 0x135e017802d06e5 0x40461a813b0159 0x2c3c4cd413b8262) (w 0x1aa43558b370506 0x15344c84679874e 0x26a2373c6a50d7b 0x2982388c6a30c1e)))) (q (q (q (w 0x1d2652681390b1a 0x273a17bc10d05ed 0x15d436687110cf2 0x1c42a482f71132) (w 0x26441d386e712e2 0x1a8c4d486450d4a 0x19cc65842f796ca 0xbdc5ed46738a0e)) (q (w 0x18140b842f796fe 0x286c4fa86468cf3 0x1722373c7f90fde 0x293c07684df0cbe) (w 0x27d464385d70d9a 0x1a3435b86b914a6 0x1ad44e887ef0d22 0x8fc30785c980c6))) (q (q (w 0x197e3228e3d045a 0x183c7564711909e 0x1e860fd857e8f23 0x2de202bc0571d0d) (w 0x8ec4f3480b80c6 0x15611b8054905f 0x21c424ca090f61 0x1ec2431c11d05f6)) (q (w 0x68608e817b0342 0xf341718b6d0891 0x5fc0d08aca85c7 0x27bc5a48b688343) (w 0x38443b8a730ec6 0xe447a87b10202 0x24440d680e913f6 0xfe426784090106))))))) (q (q (q (q (q (q (w 0x4741e6822305c6 0x144a171c1a1161a 0xb0c56548d18a96 0x6b417f887711a2) (w 0x133c43183c505ce 0x4741e682e30e2a 0x6845868b611322 0xbfc2a5887685c7)) (q (w 0x15f45b08991023a 0xb9e17184f31596 0xb9c16181b90359 0x2c3417184f31596) (w 0x2df20d0c3cd0342 0x5ec20587b1016a 0x2c341008a9d10ee 0x4741e68d3d03f2))) (q (q (w 0x34405640b58342 0xc417d82cb09d6 0x5dc3d8803910d2 0x47404681b302f6) (w 0x2d0c04183108063 0x6740188acb02fe 0xf340d08c8b016a 0x2d6232870e8063)) (q (w 0x1b1434685d70b36 0x19fa0cece79044e 0x194c41741a18cd2 0x118445589908373) (w 0xcec63f42e388ba 0x526330814885cf 0x244a19dc347159d 0xf2c73e43479902)))) (q (q (q (w 0xe943b24347868e 0x102e352886a878b 0x384a0bac1751105 0x118642e88531ce2) (w 0x99c267c1211015 0x152e24c84eb8c4a 0x265a24cc27d0931 0x29fc210842303ee)) (q (w 0x18961ec81011412 0x1bba33fc6450b91 0x3241aa46ef8d16 0x196423c8b3f162e) (w 0x21c01f8d13001e 0xdf21aac3d908fa 0x15fa194c3350652 0x145400343358a2a))) (q (q (w 0x161c38ac20508f3 0x29fc19181c88b0f 0x162c36b86db1506 0x145459a4765819a) (w 0x218e10280ac905f 0x8a437483290d85 0x1952434c9e1077e 0x286c1dac9f5076a)) (q (w 0x15fa455c7f90fde 0x8b433f48d18aca 0x1fe450d8647047e 0x18ca323c0630d6a) (w 0x1c45218d9f062a 0x81454080ac8cff 0x25a61ec81b491db 0xe8415a81470321))))) (q (q (q (q (w 0x24943c788d292ef 0x17442fc4979934e 0x249c20a8733014a 0x174614183a1161e) (w 0x2e6c1d081470895 0xab448d473380d6 0x44c3f342ad8e66 0x346452a4733931e)) (q (w 0x51a48dc3a10896 0x2bbc05641478676 0x17324bdc1350712 0xe844bb8a550876) (w 0x25ea21dc1470012 0x59221dc43b04fe 0x10ec0b2497780e2 0x51e15683a1028e))) (q (q (w 0xab608281130f79 0xa9c0358b9b0725 0x2a2153c1470742 0x2e6c48d443b8492) (w 0x299c567815c92f7 0x299c57c497d8742 0x260e05485d092ff 0x2626098810512f9)) (q (w 0x260e0a382491305 0x2a24c9c20702cd 0x17440a3899d84b2 0x267c4c180a0933f) (w 0x30c44c849839312 0x268e1d0899f8262 0x51c2e8843b0f7d 0x17444c189a3133a)))) (q (q (q (w 0x13a428c443b828e 0x35c44c982dd0966 0x15041038bba8a33 0xf401c8519130e) (w 0x28644c8403d862a 0x14a6294857e8a33 0x25ea1b8c35906e1 0x2eec0878091030a)) (q (w 0x124c19249838742 0x260c1018acf1736 0x10543db43258ba2 0x11ac10e8245064a) (w 0xaa41598ae1095a 0x8761d08915028e 0x25ea159c3a112fd 0xc5425982070a2a))) (q (q (w 0x24ba192c5d1073a 0x146410e83251432 0xe8421d839d007a 0x2bba01ec5d1028e) (w 0x295405682bd0712 0x2864c480a0843b 0x2954192c4130b99 0x51c1d0821b1532)) (q (w 0x25f409a821c8437 0xe84050821d8072 0x28610d873d028e 0x1cf40a383a10439) (w 0x267c3df421d807a 0xf410d80a1043a 0x9fc57c403d8742 0xe2422540a18742)))))) (q (q (q (q (q (w 0x9fc1528acf0142 0xdc2050c1470742 0x223c4ca88cf01f2 0x32ca10dc8eb1242) (w 0x14f428184b30a2a 0x295401e8ae10f7a 0x174418a80a1064a 0x59c01c82b30262)) (q (w 0xe60a383a1040e 0x245cd81ab0669 0xe8410381671236 0x147401c82470b5a) (w 0x59c1598131007a 0x2a41d08147040e 0x51c2e880390492 0xe841928a55057a))) (q (q (w 0x2c3c01e85490142 0x642004c3a10142 0xac41d082a702b2 0x3302004c1470012) (w 0x91c15d403980ca 0xe840b1403d84f6 0x345443181668143 0x14fc2a089650226)) (q (w 0x51e03283a1109a 0x2a94444876f1231 0x34b20acc3a10eda 0x282c6e089b901b2) (w 0x1fe450d823b13c6 0x1aa435a87ef14a6 0xaec35080a881b3 0xd2c59d41918742)))) (q (q (q (w 0x87611086111c8a 0x140a152cad30159 0x64413f827b028e 0x25ac06c88c88323) (w 0x95c12c825311c6 0x232206cc833003a 0x914153c96b1ca6 0x36428182b18492)) (q (w 0x181428e81910446 0xac206cc9710baa 0x94c15341918446 0x88c0c8850304b2) (w 0xaec13f81468323 0x25c42ea83a10152 0x145c1f941478322 0x178432b866f187e))) (q (q (w 0xe2418e8e3905e2 0x66c3bc8cdd0102 0xe840ac8135015a 0x51c0c889710baa) (w 0x28fc3fc8a1b06ce 0x3644b286a90012 0x9661a18ca482b3 0x25bc0ac88ab1191)) (q (w 0x20cc1d0869b19ca 0x238c51f8971128a 0x259435481470d46 0x8743bb40d981b2) (w 0x64406c850304f6 0x222206cc3a112e2 0x51e07480f9060e 0x734056806b0141))))) (q (q (q (q (w 0x187c1c780e704fe 0x28609883a10206 0x2c540a389ff1231 0x51e4b289710742) (w 0x5661fc8ae302b9 0x25c4308838f00d6 0x277450d8147020a 0x4c41d086b50ff2)) (q (w 0x2449880a111c6 0x28630286a901b2 0x4c41d08159071d 0x27fc2a6891e81b3) (w 0x286c06c80e9020a 0x2c5435a87f913ba 0x5920a3c06b0742 0x4c41d081470b1a))) (q (q (w 0x28430286a900d6 0x56635086bc828f 0x286c0508e651352 0x51c30886b50ff2) (w 0x2b20c8c6050d52 0x24ac10ecaa1155a 0x184409883a10322 0x41435e4191828e)) (q (w 0x1abc2e186dc854f 0xbf421542b18912 0x8441c9858f039a 0x39c4cd82b104ce) (w 0x3e407b8991151a 0x241d0837b052a 0x2574427813101a6 0x2c3c13f813a839b)))) (q (q (q (w 0x150c4cd413b8742 0x27840e688990276 0xa9c10e892b13fe 0x1fe43e58a1b0322) (w 0x51c30886b50fda 0x181435483a10262 0x96464d413b8142 0x74c1028a7d015a)) (q (w 0x175400483a102ce 0x6463f686b4828f 0x99c6ce85eb0f96 0xd6449081cd9c8a) (w 0x87635483a10d2a 0x2a9409a8553028d 0x13945c042a78742 0x24844a6883f015e))) (q (q (w 0x286c1b58223054e 0x3e44c386b50ff2 0xac63548c8701d2 0x21a446782590549) (w 0x17544a6883f0742 0x24844ee80ed01ee 0x286c1b58223054e 0x321c07486b50ff2)) (q (w 0x181405082b10d52 0xe8468a8146854b 0xdac11182a50baa 0x3a435a87f91436) (w 0x87430286a9190e 0x51e0538b2f0c0a 0x106c10ecae502cd 0x107c3db85390baa)))))))) (q (q (q (q (q (q (q (w 0x24e2152c99b0742 0x23ac4cd8009028e 0x33c25a41478d46 0x223c0a382a798ca) (w 0x1edc18a87bd054a 0x107c6048611124e 0x59a152c99b0742 0x51c4478ae50a72)) (q (w 0x123c42883a1014a 0xe845f2414780ca 0x266c0a386108563 0xace29c8306828f) (w 0x1a8c15dc13b11d5 0x2449c81470f7a 0xb420a3c48f10a2 0x33946888221196a))) (q (q (w 0x51c13d82490baa 0x51e152899b0742 0x1c43198315151d 0x12da0a3c147054b) (w 0x12ea168c071062a 0xe8416882831826 0xb464cd861100e2 0x23aa17ec48f0c55)) (q (w 0xc1e074811113c6 0x154c18ec20502cd 0xbb44904325860e 0x9ec01e8e4511d6) (w 0x1ac0a389950742 0x23aa01ec99b0c22 0x4c409d815d0206 0xc942a987bd040a)))) (q (q (q (w 0x259c00489390742 0x18444ca88cf00d6 0x51c467803d1336 0x94415d403d85fa) (w 0xd2c66e82bf0f7a 0x1ac17e803d18ae 0xe8416886110146 0x4ee4cd80091272)) (q (w 0x18420aec2b31335 0x13f44cd84b30a2a 0x51c09d80a900e2 0xab42a489868567) (w 0x1ef40408060855b 0x28c62b82ad01b2 0x1fe44ee82b30c22 0x24e44cd83a1147e))) (q (q (w 0x2a403886a90012 0x1ef2030c13b028e 0x1844688877918ae 0x266c1d0861f0baa) (w 0x186030828301b3 0x17e43308c8f1955 0xa0c49382ad87f2 0x51c4ca813b0bf6)) (q (w 0x18464d88cf1272 0x33c25942b38012 0xbb44758c63056a 0x26543088e451242) (w 0x1c403088cf09fa 0x4ec0a382b30152 0xaee1d0899b0c3e 0x1ef40618307007d))))) (q (q (q (q (w 0x2ecc4758bc30966 0x184415d827b0552 0x192415980a900e2 0x13f44cd8061119e) (w 0x1860a389950276 0x29f209dc23b1ca1 0xd0403184e503ba 0x20fc34f88eb09ca)) (q (w 0x17f40048939129a 0x29d2154c147132a 0x17f42dd86450d76 0xacc15489988567) (w 0x11740a389951242 0x2ba2154c28300c2 0x175c3e087cb1b3a 0x23ac4cc80630c8a))) (q (q (w 0xaa429083d307b6 0x16ec133806108ba 0x233c4cd82830bfa 0x223a154c147132a) (w 0xe8412c82a9043a 0x266c2ea80610076 0x2a0c2e6421d919e 0x87415a87790336)) (q (w 0xe842ea8ae108b2 0x87646780611336 0x216277808505e9 0x2e00589150909) (w 0x9444758b8b14d5 0x16ec00580850446 0x2484141806b0696 0x87458a861f0c22)))) (q (q (q (w 0x26544cd83a1119e 0x216030845d028e 0x86a073c10501cd 0x39c4c382b31c9e) (w 0x1ac00584cd030e 0x5743088a851242 0x266c1d08131162a 0x18422e8147132a)) (q (w 0x2e141808505aa 0x266434f82ed11d5 0x18c52b40e78566 0x266409d869f11d6) (w 0x21422e8147132a 0x310209dc0610506 0x4ec32a8d6f0f32 0x1f043e287cb100a))) (q (q (w 0x261c2fe86490bae 0x11744a6849508e6 0xa0c2dd8267010a 0x2c22c8147132a) (w 0x2a401e400b80c2 0x21416a81470016 0x1d9c1c6400b8506 0x175457082b502ce)) (q (w 0x2c30f84590076 0x2e03083a11336 0x24e419b860f0559 0x1edc0a389950012) (w 0x9ec06c88cf0742 0x1174073403b8016 0x391449080d9119e 0x266c030800b04f6)))))) (q (q (q (q (q (w 0x51c4ca803b0742 0xee10281648017 0x25dc53b403d80d6 0x2c3c141803d14c2) (w 0x18600581390742 0x2582005cadd0015 0x1d4447a828304fe 0x3662a0800a810b)) (q (w 0x12e43e7827b1825 0x39e03583a115be 0x2a09cc54311c5 0x1a84474413b8a7e) (w 0x23d20aec13b028f 0x59c10281878c22 0x3392102c0d90742 0x58210dc8f50742))) (q (q (w 0x86c05681351502 0x3641d0820500d6 0x86e0358186840b 0x26b425d8223193d) (w 0x150c47185150be6 0x192465587dd14a6 0x14b42fc86610c1e 0x3640ae88ef0016)) (q (w 0x4d462b88bd04f6 0x44c08287cf010a 0x61c10d83a1040a 0x4140738138843b) (w 0x87418a8187040a 0x2a2073c00b0a5a 0x14a425941058a2a 0x39c08283150152)))) (q (q (q (w 0x2140aa8187043a 0x14b41d082050436 0x2160ae80d90016 0x2c042853f11d1) (w 0x2c2a180a0810b 0x4d429a8ba08143 0x36c45bf839b1b62 0xe6c06240e78736)) (q (w 0x1d2418f8a48818b 0x4161cd8e2d161e 0xc7c0568a490075 0x4145d0403b8712) (w 0x39c3a7854d12e2 0xe6c69f41058a92 0x4160828b7e8273 0xafa0aac5650b15))) (q (q (w 0x156c365415d8c52 0x1df426486990ffe 0x15742af8c94830f 0x202a0c3c187076e) (w 0x39c01d420584da 0x232410dcb27161e 0xe6c29f854d119e 0x1aec394421d9002)) (q (w 0x22f42a4821c8553 0xab672288d6843b 0x98215dc5f30931 0x1a94466424f849e) (w 0x22f210ec8bd043a 0x208c46742618d4a 0x18c35a85ff0a8a 0x69c21642d1843a))))) (q (q (q (q (w 0x234c2aa82d10ff2 0x230410e88c50d42 0x231440c85ca834f 0x155c0d388c885a3) (w 0x234a0d3c89b11aa 0x1a740d342ed8d42 0xbd61fe86f2834f 0x18c17ec60f16b1)) (q (w 0xc1e46086bb043a 0x234c33f85431191 0x2c34e88d5060e 0x69e44d81a710ae) (w 0x69c466813b1001 0xa0c15641a79136 0x87403181cc860f 0x16ec2ff83a1034e))) (q (q (w 0x135c27041cd9136 0x3414663835b06ba 0x73446b431f86d6 0x226c1d081a7060e) (w 0x56c4078a3a839b 0xe842fa82830c3e 0x69c1d082ac82b7 0xa9c05042ad9136)) (q (w 0xe8458a86110f0a 0x734469815b062a 0x9ec005852d034e 0x28646b889b055a) (w 0x20040d3c6a11199 0x9ca153c0a1039b 0xab62f485ed061a 0xc1618783050861)))) (q (q (q (w 0x28442b82d10439 0xa9e24a82a711a6 0x2352168c69d1199 0x233415383078d3a) (w 0x2322153c0a11002 0x28442b82a70aae 0x2dc18582f28143 0x32ec5958bef037a)) (q (w 0x1d4c6858c2d0906 0x1ad43fc89dd1436 0x18c1bd88190c2e 0xa9e05088c3043a) (w 0x1c0c02d85530e75 0x8cc6a5814d01da 0x306c4f08e8f06fa 0x2fbc0de8a1b0c3a))) (q (q (w 0x1fe44ee8b2b016e 0x87405080631732 0x53640c88c51186 0x352c186ce0b034d) (w 0xc3c2528682862b 0x53417987f50e2e 0x2dc0de837b1032 0x18744ee8bef1656)) (q (w 0x18c5cc87f9185a 0xc9610e80a11186 0x16c380830d0dc9 0xa9c46988c5064a) (w 0xa741128c291436 0x53417987530616 0x2dc0de837b1032 0x1fe44ee8bef1656))))))) (q (q (q (q (q (q (w 0x2845cc8c2d0c3a 0xc9610e88c300c6 0x3a2402c86e51919 0x30a411283251266) (w 0xbcc185830f053a 0xdec4628819029a 0x1d4c50d8c2d0c3a 0x2fbc0de87f50e2e)) (q (w 0x1fe44ee8b2b016e 0x87446180631732 0xc3446940598142 0x2e643fc8a1b054e) (w 0x53610e80630142 0x179c2f1845d094d 0x198c02886830c6e 0x1a2c13b81e5017e))) (q (q (w 0x1b943748743081a 0x231440c8495029a 0xa9c469829506f6 0x1fd438b87f70f3a) (w 0xc2c61c8b2b037a 0x88c4ee8bef0542 0x187402c82a30466 0x2e643fc8753185a)) (q (w 0x87405088c300c6 0x235418d840680a3 0x382c372869b0f02 0x77443d8471119a) (w 0x286c462881903ca 0x27745f78b2b037a 0x2fe0318b990ff2 0x232405f831506f9)))) (q (q (q (w 0x231440c885700a2 0x286c15388d306f6 0xc2c61c8b2b037a 0x8cc4ee8bef0542) (w 0x30b430e80590546 0x18c5cc87f90ea6 0x14610e80a11186 0x14405fcc530bed)) (q (w 0xa8c61c830b0466 0x2fbc0de80590542 0x187446288191656 0x1d4c50d89dd185a) (w 0x18c0508b990ff2 0x14650c821d1186 0x26ec30c8cb70771 0x1d5a050c7db00b3))) (q (q (w 0x14446b414d9266 0x876189844480a3 0xa9e356860b143d 0x1fb44f78b0302e1) (w 0xc361b1841c82e3 0x86010802b053d 0xc4e35b86b90771 0xc565cc820d0fdd)) (q (w 0x162c29b85611195 0x29c36b862311da 0x215c2a984950a66 0x23342a188cf0aae) (w 0xd0646b83258a9a 0x19a21b1c0ed06e9 0xdd62eb8c5d0b76 0x202a1c4c74506f9))))) (q (q (q (q (w 0xe761368cf513e6 0x1fbc50d8a53063d 0x5c435a43f38ff2 0x2b1c45f41718d5a) (w 0x183c286440780a2 0x1a6c34f88d3117a 0x14445f88c51032 0x107634f88bc8827)) (q (w 0xe9c4f789db12ed 0x226c3f681d3117a 0x281430784330082 0x1ab44628819067a) (w 0x14445f83fb06be 0xcf444d442b880e 0xa64302850c885b 0x104c46a88c51032))) (q (q (w 0x57221dc051117e 0x93c21683a700e2 0x10ec45e8407064e 0x20045e3854d1192) (w 0x576466853f119e 0x23240ae842b11a5 0x576466854d1002 0x93e08a83a71775)) (q (w 0x235a0b8c61702e1 0x74c1278857028a 0x22f40ae83fb0866 0x23540b8889b0876) (w 0x231402888bf0826 0xd0446441459032 0x192c3894145828a 0xfec1af86ad13a2)))) (q (q (q (w 0x514176424f8d76 0xb5c10b414582ba 0x1e1c4f7878b144a 0x57434d88d482bb) (w 0x28144698819118a 0x22fc0a2878b144a 0x100c379414580a2 0x27743838d1b1972)) (q (w 0x371c6d942d79436 0x134436a42ed87ae 0x3724702434190f6 0x101e201838087af) (w 0x26fc138840113f9 0xb42138c7cb13de 0x198462744138a92 0xbb46e383408857))) (q (q (w 0x5144608051117e 0xd061688413083a 0x104e502869b11a5 0x22fc1a089c70fde) (w 0x104c45f434180a2 0x1e8443d441380a2 0x350c34f88bd1b8e 0x286c17688010a0a)) (q (w 0x230416884130ff2 0x232c02888bf028a 0xbb61a0869b0f26 0xbb21a0c4011b75) (w 0x69a168c2d10a92 0x15f467841a78a92 0x231440c87cd10f6 0x5144608051117e)))))) (q (q (q (q (q (w 0x233a176c2d111aa 0x1a84466853f106e 0x1ad451f861b1192 0x22fc35681a705da) (w 0x1c5453f42ed80a2 0x10763e68b988827 0x1ad451f85fb0961 0x167c2d384e90f9a)) (q (w 0x1ab4462881910f6 0x23241768051117e 0x233429f88cf0a9a 0x10b616888d50d42) (w 0xcf413687531c09 0x1c451f889b0ff2 0x1ab425d84b100a6 0x232a21dc051117e))) (q (q (w 0xbb421684718a26 0x1f3435a442d834e 0x10ec0fd85fb10f6 0x206427b846d0afe) (w 0x14445f86ad118a 0x69c216854d1192 0x1a84466853f119e 0xbb446582d111aa)) (q (w 0x242443d41a7839a 0x234c16888d5118a 0x206402888bf034e 0x22f43078040839b) (w 0x20642a488cd0d4a 0x234c02888bf118a 0x15f423841a7834e 0x69c0ff85150afe)))) (q (q (q (w 0x51446083f914fe 0x1b6c19288c9039a 0x27445298cce828b 0x292c322860f0fde) (w 0x5160a288d6834f 0x19140d38ce70d99 0x2f343f780e913ea 0x234c0e6c60f0d6a)) (q (w 0x14445f86ad0d42 0x2972028c261060e 0x1524130c6db013a 0x5144618051119a) (w 0x235c02888cd16d6 0x516140812c80a3 0x2c82168c33b175d 0x30c2bf400d801a))) (q (q (w 0xbb621584488187 0x20b2183c1ef093d 0xc2c13943258af6 0xf341f3892884e7) (w 0x2e1c637844c8677 0x21f473280510692 0x2232216c3a90d3e 0x10b4429869d0aa2)) (q (w 0x22543fc8a1b1132 0x113420c8a54885b 0x1a7c43e443b888e 0x10b6216889288e3) (w 0xf9c43e8e6500a1 0x1fe450d842d1846 0x10b6449842f112a 0x1ca44028a251129))))) (q (q (q (q (w 0x10b444b86bb1126 0x120e1f38050885b 0xf8c1d28207088d 0x2b3c20b8aaa87c7) (w 0x67221dc3a90876 0xdf20cec6c50d72 0xf3455444858f32 0x104e20986da8913)) (q (w 0x124e2b881df1455 0x1fe03f870b097d 0x15fa1bac3750cf9 0x14cc47544998a0e) (w 0xf361e68050893f 0x129619383330892 0x142258c55110b1 0x7fc19a44b3952a))) (q (q (w 0x12d653f86e0866b 0xcd425a82a911b5 0x1f2c4fa85e90cc2 0x16ec35a87ed0fde) (w 0x136435088ef0bfe 0x1aa4299848711e6 0x1a8425088ee8553 0x21f435488f311be)) (q (w 0x14cc47888e30552 0x23ac2ab88e30aaa 0x23d42a888e90a8a 0xaa62a888e90d3a) (w 0x200a19ac7ed1679 0x2074474807d0d42 0x53a25ac33711be 0x34ca0a7ca3f0a9a)))) (q (q (q (w 0x100c37085990cc2 0x33bc45b8de107f2 0x1c5c3aa84310872 0x1fbc3fa89dd13ea) (w 0x12de19b864d0ff2 0x12dc29f814f093d 0x237c40e84b511ea 0xca20a7c8dd0d5a)) (q (w 0x2e8c6f743299baa 0xcdc30d87cd0872 0x1d543fa87170c9a 0x112a24fc7f913ba) (w 0x134444544b5840e 0x141471d44b79302 0x95402844b7896e 0xcb4333867c84ab))) (q (q (w 0x15c322822705f2 0x156136861300aa 0x16e225dcda510d9 0x33bc3f486b9092e) (w 0x26a43138970892f 0x154443844cd9336 0x13f663a89e089c3 0x12da28bc64d18ed)) (q (w 0x15ec3f545198afa 0x1ee40848d1e8a53 0x14e608e84d9180e 0x14f608c81090f71) (w 0x7a6240873903d1 0x2362240c679049d 0x1aa45a0455f810a 0x167e40287248b1b))))))))) (q (q (q (q (q (q (q (q (w 0x1aac2d3c83710d9 0x2f3c72045ad8d52 0x174635285888b9b 0x216420585ad027d) (w 0x974028440b80c6 0xa0c2f98a3a84bb 0xb940e58d928b5b 0xaae20f82ab0336)) (q (w 0x21da17ac6cf05e9 0x20c58f45d59432 0x3a3c1f884d1060e 0x107c383885d10a6) (w 0x21841fc8a83084a 0x3ab40288877101a 0x1fe450d87ef14a6 0x1b6c30780630d6a))) (q (q (w 0x21c42ea885f10ee 0x68a2eac8590d36 0x134436a865b19e2 0x39644298db300a2) (w 0x1fe442e8a1b05ae 0x20344308a050a1a 0x134634d88710c1e 0x21ac2a6826110c9)) (q (w 0x21dc268885f0d3a 0x1a7c42c85d510b6 0xcdc3078a7c89a3 0x1b0c197837c8bab) (w 0x2efa197ca8b077e 0x13e45bd45e18c92 0x13e6380805b081a 0x2e621f6c3ed00a1)))) (q (q (q (w 0x1ab430187cb0fda 0x1eba2fbcc6b0bcf 0x30ca2fcc511097a 0x29bc3f687cb0c06) (w 0xc3618687188c57 0x15cc3bf46558042 0x1a342e187190d92 0x27d41538021196e)) (q (w 0x3543e58a1b0ea6 0x321c3f687f90fde 0x182c3568b99073a 0x2034430835704da) (w 0x17dc315887510b2 0x2864fa80a08043 0x195e3fc87ef1436 0x218435680211732))) (q (q (w 0x21d42fb8859101a 0x30a43cb40218c56 0x1a944c545f78c1a 0x18ae3e583348c1b) (w 0x1e8a333c69d1315 0x154434e899104c2 0x19e434e89368cf3 0x1f2c358467f8aa2)) (q (w 0x49419684848d17 0x170c02485f70916 0x37a415385ef1422 0x1ab44f787cb0246) (w 0x15e305826d00ae 0x48e1be8d4b1875 0x1fb43fc875300ad 0x151401085570e8e))))) (q (q (q (q (w 0x88c60f40218042 0x15e1f084f1078a 0x263a092c6a3028d 0x27bc0c841478d42) (w 0xdf20c8c60b0d5a 0x18ac5b843c58e06 0xcd2242c1910c16 0xec44ca43358c16)) (q (w 0x1f2c2a086030a92 0xcd43e586b1066a 0x7c47443358322 0x126c1e283d68763) (w 0xcf434182a10176 0x30522fbc0490802 0x24e4301c93d0a7e 0x28440e185f70bce))) (q (q (w 0x1fb43e585ef0322 0x1fe43a987f50e2e 0x50c24286ad1732 0x17de305826d0042) (w 0x49447783a50969 0x840948d4b0a7e 0x37a41fc85e7066a 0xdf4193829f0bee)) (q (w 0x64450881c3067e 0x1d4c150832d090a 0x1f2c2f780490ff2 0x182c1368b990fda) (w 0x277c12141258d5a 0x494746800101aa 0xcb41be87230e7e 0xa84199833f0ee6)))) (q (q (q (w 0x1a5450d85e7053e 0x70c02482a70b86 0x1f2c2f781911422 0x2e643fc87530fda) (w 0x9b40a184850d5a 0x2aba000c0210c16 0x1c141eb4125867e 0x1a0c325849b0a22)) (q (w 0x122a153c1250cfa 0xcb425e879b0a5e 0xcd43fc8753054e 0x17bc02480210286) (w 0x70c3fa8717024a 0x2e643f687cb1422 0x644136860b0d5a 0x17bc000849d090a))) (q (q (w 0x1ab45cc87ed0f96 0x2662000c26d0c16 0x2f5424242a79b46 0x8419a8207064e) (w 0x23cc5928b3c893b 0x12741f383df0676 0xccc02880010c16 0xcec6be89408677)) (q (w 0x179c000833d0536 0x1ab437c88428537 0x182c59e433b8c16 0xf5c38284da87cf) (w 0x17bc09286830936 0x1fb43fa87cb0e2e 0x182c356829b07ce 0xcd4010814304da)))))) (q (q (q (q (q (w 0x4a409140218676 0x17bc50880490386 0x1ab43f687cb1bd2 0xcfc14f84850322) (w 0x8415082a7065a 0x179c19d860b04da 0x182c35686b50002 0x861d28a9a8003)) (q (w 0x1260b280e102cd 0x64459e868b0fd9 0x250a000c0010c16 0xc6c47a412387f6) (w 0x182c091889900ae 0x2c0413687f90ea6 0xd7c4f78b0b07f2 0xdec35d87ed184a))) (q (q (w 0x1fbc4fa8a7b0d5a 0x2c2c1fc86df024b 0x19841af87ed13de 0x1b7c5ed41918002) (w 0xfe400086610322 0x1fb41af89ef1616 0x27bc6078b0a8323 0x355a0e1c7ed06be)) (q (w 0x70c43b899100aa 0x294c3fc87530002 0xe0c3fa87170fde 0x30941af89ef04da) (w 0x1ab41bd86bb0fda 0x89418640558322 0x286c4ff89e10466 0x1fb44f78b010ff2)))) (q (q (q (w 0x1ca0e1c35f06f6 0x57c25780c9006a 0x1364087857f0a56 0xd4437887c806b) (w 0xd2039c3b1040e 0x1cc49b888303f6 0xe0c09082950386 0x50c1af87ed13de)) (q (w 0x17b429887e4806b 0x90c00282151d1a 0xa74614871f0e82 0x19d402c84c1097e) (w 0x1b1c65b878f0fb6 0x50c01a89bb0e52 0x1aec612819100aa 0x286c3e580010c16))) (q (q (w 0x1fbc4fa87f90ea6 0x2c0413683831606 0x1ab41bd87ed13de 0x5bc1dd403586be) (w 0x202ac2d90c9e 0x27bc58583f915da 0x23d202cc35f0fda 0x16409189af07c6)) (q (w 0x1fb44f78b0b07f2 0x26ba039c03506be 0x371c1fc86df16de 0x286c000866100e6) (w 0x1fb44f78b0b0ff2 0x48a039c03506be 0x26a2064c3f90dbe 0x112434d83271976))))) (q (q (q (q (w 0x22641f183e911ea 0x3241038059135e 0x1d4c000866100e6 0x27bc58583f90ff2) (w 0xd4136835f0fda 0x80434e897480e7 0x1b7c4d788991a46 0xfe436d81228193)) (q (w 0x26bc52d8de48323 0x64406486df10ee 0x4330803500e6 0x2c2c1fc87f91436) (w 0x1ce1af87ed13de 0x32622984570bd9 0x1640c8c55510ed 0x15c47a424380e6))) (q (q (w 0x4942e781c31132 0x1cc1fc87f90ea6 0x182c13687cb0192 0x48c12181430d5a) (w 0xd7c3f689ef1616 0x26bc5ba807280af 0x216202bc05900ae 0x15c35a40598552)) (q (w 0x15e202bc60b0d5a 0x137c35c822d0efe 0x2bf442788f509ae 0x69c39484a10d9a) (w 0x228a039c6450b3a 0x142064c8f90016 0xbc4028412383e2 0x241c2a984dc824b)))) (q (q (q (w 0x294c56a41c38a82 0x33d46d081f18fde 0x365c0e18549120a 0x1ad2121c549120a) (w 0xa6e03185ff0dce 0x6342c18e2916ad 0x23ec410829b10fe 0x1fe450d890f0dd6)) (q (w 0x1a8448585ff0d6a 0x160c714429f80c6 0x26ec1b142a7831a 0xa9c43f85c91ad6) (w 0x29e4116823f11ee 0x20842b2829f1cf2 0x27d448786eb11f6 0x242c2ff86b50fde))) (q (q (w 0xd8a14fc0630d42 0x1b344dd822d047e 0x15c414d8e791ad6 0x1ad43f789f50dd6) (w 0x38a214dc0630bfe 0x63472a88f712d2 0xa7c14d887f021e 0x1fe43f78a1b13ea)) (q (w 0x1bac35a80510fda 0x243c350890b0bfe 0x216c03182430ac6 0x23fc2a489050aaa) (w 0x70c47d88210aa6 0x94c4ad887e831b 0x7c4028889f0536 0x243c2ff86b50dd6))))))) (q (q (q (q (q (q (w 0x44c350869d1216 0x208447d81c3031a 0x18c42d890511fe 0x6362aa85530a92) (w 0x2a20e1c71d01f9 0x7c615a82b700e2 0x142121c2d1197d 0x1644028429b8596)) (q (w 0xa9e5498050853f 0x1a15bc2e90d69 0x102414742cb8a02 0xb464a78050851f) (w 0x1420dac5850369 0x273459e42d99276 0xf2c10e42e994f6 0xbc62048d2f152e))) (q (q (w 0x142186c3df00a1 0xf64028432d87d6 0xcee1f28050866b 0x14219fc34d00a1) (w 0xd2c028425184a2 0x97e12f80508697 0x14212dc25b00a1 0x914028424b8496)) (q (w 0x94e1298050848b 0x1421a6c3d300a1 0xb541fb436387b6 0xf6616a83f487a7) (w 0x14217dc2fb00a1 0x196402843db8cb6 0x22e045805087bf 0xd4a046c08d00a1)))) (q (q (q (w 0xb54047435385aa 0x98e16a8262811f 0x1421a4c34900a1 0xb3402843e387e2) (w 0x21e0438050859b 0x142048c2d50121 0xd1402843438686 0xbbe1778050868b)) (q (w 0x142164c2c900a1 0x20c02840818102 0xf9652380508107 0x1421f3c9c500a1) (w 0x2c5c02843eb9572 0x7460e8805087e3 0x1421fac95f00a1 0x1fc402843f79522))) (q (q (w 0x115e3fd80508813 0xb3a242ca9b00a1 0x337402842cf85aa 0x12763bc80508937) (w 0x142257cac500a1 0x247402844b59a7a 0x135e62d8050897b 0x14208ec11d00a1)) (q (w 0x32d4028452f932e 0x158e2c980508a63 0x1422c2cddb00a1 0x2c8c02845918b56) (w 0x16ae55f80508b27 0x1422e1cd5500a1 0xb5459445c99bba 0x17be62b80508bcf))))) (q (q (q (q (w 0x1422fbc2d5150d 0x351c02844898912 0x193e40f80508c57 0x142316c62d00a1) (w 0x32c02841a98352 0x66e0cd80508197 0x14232cc2d51911 0xb9402842c38586)) (q (w 0x5600a805085cb 0x142255c4ab00a1 0xb54055465b9832 0x1a2e16a898c8157) (w 0x1421aac35500a1 0x336402846af9a3e 0x16862d080508d63 0x142312c62500a1))) (q (q (w 0xb544bc40318062 0x96612c80508d87 0x14216ac2d50f25 0x14e402840398072) (w 0xaae15580508a73 0x3932010c02100a1 0x16543f54051867a 0x255a365c8930b06)) (q (w 0x3312007c017001e 0x94445a40178c8a 0x13844c5425d84ba 0x1bce55389048dbf) (w 0x1c0e1a6830d1225 0x3a382c55710bd 0x15444b2400f8032 0xc1c2bf401990ca)))) (q (q (q (w 0x15444c7470b89b2 0x97c3df471390ea 0x1c7e00589068e3b 0x1d5424bc607092d) (w 0x101a303c33110e6 0x353c18944078256 0x15ec25b46718ce2 0xcd46a9800e896f)) (q (w 0x8bc018892a8e47 0xfd239ec37313fe 0x1f1c5fc43f58f6a 0x22023a0c6450e52) (w 0xc8c4764747973a 0x1d3e50c887e8e93 0x2b3c20883450889 0x10461cf84830966))) (q (q (w 0x12ce0008e351371 0x294c259823508e1 0x22543fc87ef0ea6 0x12ce4498be110fe) (w 0x103c1e88e0110f9 0x214c44a87f91436 0x22040e2887f0486 0x21e421688791132)) (q (w 0x22620e2c69b0966 0x284c1e988790876 0x286c1b3821f0766 0x14741ac88950ff2) (w 0x11dc112887887a3 0x221440889d3053e 0x278435d87ef13ea 0x1fe450d89ff01f6)))))) (q (q (q (q (q (w 0x152410383d1112a 0x225c28e8359043e 0x22543fc8a1b038a 0x103c223421f8e8e) (w 0x19344a88881068e 0x225c2178207090a 0x181410f887d038a 0xd1c2a88852868f)) (q (w 0x198458343478e9e 0x21fc01a80011102 0xe8c1cb889510f2 0x21f40e28897068e) (w 0xd644c8549043e 0x15242a684131111 0x7162a888531132 0x27d44ff852514f1))) (q (q (w 0x22543fc87ef1436 0x86e1cd821a843f 0x86c43f8605049d 0x714440821f10fa) (w 0x14fc2a6888f1112 0x214c44288110a92 0x71601a88830aa2 0x15fa10fc54d1111)) (q (w 0x161c429434789ee 0x21fc10f88990aa2 0xe6c5e0421f8a92 0x71434d889687a3) (w 0xfe41b189c0885b 0x204428680411102 0x224c2ff8a0b110a 0x1fe450d8357085a)))) (q (q (q (w 0x220c44c821f112a 0x11c40e28897006a 0x79a01ac1c5112e 0x10dc56681bb0a92) (w 0xd8439a85b50aa2 0x182c61482a11616 0x1b0425b41c584da 0x223c41b8888843f)) (q (w 0xd601a853f0a9a 0xd86088806502cd 0x22dc65b81c70771 0x29b20e3ce0b1bc2) (w 0x17cc03882bb0266 0x2543348d32885b 0x6f439c87d703ce 0x10e42a484fb098e))) (q (q (w 0x378445b8cb70862 0x82238c64d066e 0x27ac5634021840e 0x337c669859888ef) (w 0xd4352888c890b 0x1fbc52983748967 0x1f21bac7f50e2e 0x1a8444644b78c36)) (q (w 0x154c05844f7806a 0x1b3435c84df0af2 0x1914394859d034e 0x27d40318035110a) (w 0x224c11f88950fde 0x223434e86a1112e 0x137e259887d006a 0x224c34e8e3d112d))))) (q (q (q (q (w 0xd444684df09ee 0x1f201ac4b310fa 0x1aa430284b3866e 0x90400280fc89bf) (w 0x3f65458598800b 0x8cc32a8c5305f1 0x1041028401044a 0x1aa44ef8b5104da)) (q (w 0x307405f42058c16 0x278411982251836 0xea4519889c817f 0x342c02e42f9885e) (w 0x89c3ec827689ef 0x294c6768c610c82 0x8c43fc87ef0ea6 0x1f7c33e85a90c92))) (q (q (w 0x19241998bcf1af6 0xd213bc2310c2e 0x27d432282d1149e 0x16a430b866d0fde) (w 0x22ea168cb63135e 0x119c3534525804a 0x17342ef80b90cd2 0x190411885510c92)) (q (w 0x2bec151826b0c2e 0x1d4c5298717053a 0x2d4c3fc87ef0fea 0x41448884950c2e) (w 0x1a944c8855110ee 0xbdc45d83310462 0x2814488426b9352 0xa762a88877020a)))) (q (q (q (w 0x257442787cd16c9 0x154443b81051222 0x26a43528991053a 0x21dc2a487a08b0f) (w 0x373a2dac5070aa2 0x117406987b1010e 0x2434662819d0446 0x24ac08e85b50aca)) (q (w 0x26bc322824f0d0a 0x161c01a80bd0d3e 0x294c4fa8717067a 0x9ac14e87ef0fea) (w 0x154443b81051222 0x257442786a51322 0xbdc45d89a90c2e 0x41635d8d2a817b))) (q (q (w 0x27d4018819d9256 0xbdc45d85a90fde 0x9ac250803484d7 0x26bc24a895d0d5a) (w 0xb445bf426b8aca 0xd214ec2f71176 0x2f6c4c842d18402 0x67435282d90b0f)) (q (w 0x16a43f789f50aea 0x1a944c882f71176 0x5f40d8419d935e 0x67401a803103f2) (w 0x12ac1d28de30f62 0x244413586a50b0e 0x412018c30d053a 0x22ec2d487ef13ea)))))))) (q (q (q (q (q (q (w 0xa4441b410585ee 0x24ac16684890442 0x15d429f899b020a 0xc412584f1006a) (w 0xa7435289910b0e 0x250c34f82f7135e 0x264c5db81608063 0xf841d2810d020b)) (q (w 0x250c2a48bdb0402 0x67617b852482fb 0x26a4018891102fa 0xdec13b417d817a) (w 0xc417b88bb02fa 0x1fba0bec9a9017a 0x194c2d485751622 0xbdc45d82310c2e))) (q (q (w 0xc40be803516ca 0x9da0bec9a9017a 0xc417b88bb033a 0xc60be89a9017a) (w 0x1a9401886bd12e1 0x15246da40318d46 0x213c32b85a8817b 0x5f601888f512ba)) (q (w 0x3e45b7419d9afe 0x6744d4823506e6 0x1fe450d817d135e 0x23d4031861d0d6a) (w 0x271c050417d8062 0x67619d81a88143 0x3d44c8804b1aad 0x16a43fc8a1b0e7a)))) (q (q (q (w 0x3d601a803111ea 0x21dc1cf81830339 0xc447a803501ea 0x5f44a18b7701eb) (w 0x250a0cec8771222 0xa1c49541a98822 0xe7c0d48a13190a 0x1fe450d8753033a)) (q (w 0x3d44d7861d0d6a 0xc447a80631286 0x26a207ac17d1222 0x26ba0cec69b04ee) (w 0x67401888f50306 0x6a634e8296833b 0x13e2100c03111ea 0x166c1ad826b8dca))) (q (q (w 0x382c2a38cd303b2 0x1d4c3d38a5306d6 0x1fe43f789dd1436 0x18c5cc8af714fa) (w 0x264411a8613067a 0x50c4ae884f0402 0x5f401888f501ea 0x26440e38d7e8403)) (q (w 0x97c02f803f08fa 0xc447a895d109e 0x6f41be42778106 0x306c53e8bef1a96) (w 0x34c297892b13c2 0x277419e895d109e 0x18c5cc87f91436 0x10fa143c03111ea))))) (q (q (q (q (w 0x26bc0de8cb70f06 0x306c1f18a7d17de 0x1ec408e892b1932 0x7dc0418277050e) (w 0x213c05780a50146 0xcf40a1803512ba 0x27d43fc8a1b13ba 0x23d40318b990fde)) (q (w 0xb2411040a58062 0x14c0af4221850a 0x4d41ca82671c0a 0x2943a98221015a) (w 0xcf430e8bef07f2 0x286c4f0822313ba 0x23d40318b990ff2 0xb6c6bf40a58062))) (q (q (w 0x2943d880d30e32 0x27847478233044a 0x286c0a1895d109e 0x23d40318b990ff2) (w 0x2122052c61d0062 0x2944958335023a 0x277401a8bef07f2 0x23d40318b990ff2)) (q (w 0x71c4c840a58062 0x1a6c1aa89af0443 0xc447a895d109e 0x36d212fc25f052a) (w 0x23d44ae884f0636 0x29412f892b0062 0x26bc0e38991021e 0x27d453e81d30d36)))) (q (q (q (w 0x2e643fc87ef1436 0x10bc031895d109e 0x187419e803111ea 0x27d40e340a5806a) (w 0x80405289a8838f 0x3d40be8911033a 0x32dc4c28096814b 0x1e244e389f51c3e)) (q (w 0x26a204bc33d03c6 0xc447a8d5b0352 0x29443b85511322 0xd6435d8516814b) (w 0x5f6273857881eb 0x1a5c3478ad106d9 0x5840358b90833b 0xa920d4c8ed02ce))) (q (q (w 0x25c20f1c0610a5a 0x22ec48880610a86 0x136401a4201814a 0x8040f1891084bf) (w 0x30213bc0a51176 0xd40fd8bbb021e 0x80413b89a90e22 0x22ec48883a100c2)) (q (w 0xc447a89af014a 0x257442785ca8403 0x26a213bc03111ea 0x125413b82859ab6) (w 0x23844d7820110ee 0x16ec15642018402 0x266c2458533091a 0x1d0c2ab854511c2)))))) (q (q (q (q (w 0x24cc37886e50f36 0x50c031895d109e 0x1f2c307823f045a 0x23d40528dfb0fda) (w 0x2dba143c9a90062 0xc447a820115ea 0x18434e80c08523 0xa1c14840c190ee)) (q (w 0x29445d89110182 0x1fbc6fd40c18402 0xc447a80c1138e 0x306100869b1352) (w 0x22ec48880d90321 0x26a2052c0c1014a 0x20dc4b840bd817a 0x1bac0dc899b0c2a))) (q (q (w 0x2f401888f50a82 0x1c6408e8dec8183 0x93c11f822d1256 0x25744278b47190e) (w 0x23d4388803506ae 0x1ac430780a50062 0x1474087855312e2 0x2f438880350286)) (q (w 0x306060803111ea 0xea40fc8bbb1b85 0x264408780c11286 0x2f438880350a92) (w 0x2f65af803111ea 0xd2472d8dc70069 0x23d4121892b1cca 0x379a060c0a50062)))) (q (q (w 0x47401a40bd817a 0x286c16b8e590323 0x281428687f91256 0xc447a895d109e) (w 0xc62100c60f014a 0x25dc4cd81210c62 0x27bc2a689710a7e 0x81c1d480c10ec6)) (w 0x29401888f51286 0x264434d89a9017a 0xc18d3a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,60480052191273),(2,397495664957959652514263631040191796518916),(3,13959954528),(4,106115154387097),(5,100616656592982),(6,59546385810566066260295813),(7,14631403672),(8,11363649242107861999621),(9,13577299089739947188265),(10,981888085410471980),(11,114861087508177387602542660),(12,116561655562312),(13,933444572279579254040194949126),(15,14228562004),(16,9408708771836024586284),(18,454909745544142889),(20,6085386449600359341903236829511696),(24,2080949),(25,62870636617056572025176197),(26,1277980),(27,125357748953229),(28,70124486732194070666453036),(29,497709628789835538729289326688),(30,6789163011584847650912),(32,31434506572966152534138886),(33,116560715481153),(36,828750302635253896),(37,68726255165481),(38,13577299091388744728593),(39,3984960646211910934573),(40,4612140932571649613856),(42,28683330126456805725017394605098031748934277316612),(43,56628808704041),(44,12080840756),(45,9740205143287027277828),(46,837725059920863261),(48,824251650809790550),(49,974901),(57,4237626200991743828718544376828313360564551746),(58,10478746006902391676948),(59,13758627936),(62,2535593385740900812996337107050502),(63,262470491963644308404633182212),(64,79724056453164),(65,86321394720812),(66,6752319071829623316532),(67,86321126219820),(69,112709405286444),(70,112710479093804),(71,918813498284212269),(72,918820095353978925),(73,30529029805961730265759748),(75,309514328707733704327517380614),(76,25233776693),(77,114362162487392),(78,110513871790176),(79,1896084169378045988),(80,126035128678110234067312646),(82,2080822),(83,13423403111),(84,128108407095399),(85,97318054649901),(86,11678236816),(88,262470492258837264976979705860),(90,17614319690375003425671461013129576452),(92,1657384043479703561),(94,139649319379041),(95,6491133664182408696024939721072646),(96,1144053404915671104),(97,990879888683671648),(98,824258247879999636),(100,7084238822330750910504),(101,7121289990349184565292),(102,14765138016),(108,100616656592993),(111,124824616366432827151122451),(115,100617461948569),(122,562982392571469860),(126,53171270007002193249724695823184543750),(130,58337607600927875106242656),(142,102815277228076),(143,4612172464368527007780),(145,869297544768987180),(146,6936768498718703976492),(147,3210012722242485723161),(150,70125113998057619821215897),(153,968384431072108646),(156,968374537346556052),(157,100616656592981),(158,14429905043),(159,109961364021272),(160,963870386419851410),(162,574464933872088024874136838246),(163,138553834045524),(164,13577880057941779554377),(165,17047404756),(166,419245489656310606511638422809344345161732),(167,7084360440960562659373),(170,10738204765),(172,17047527497),(173,8449451059505949515878),(174,97020909007365732152303622),(181,427414925790639929054189556803002207272983),(183,2150123604822501335320604474130436),(184,309515537633553322256166625286),(185,1072092950132913222631555522566),(186,9298023757608678400028),(190,262472305979671137239165009933),(193,68723033874473),(194,7674714822310257369228),(195,2535603293493341052534759136649266),(198,100062068129845),(199,2535571102215730766344075073740806),(200,102815276302364),(201,29139809894420),(202,6789194545579271716903),(203,85838345315541998721253396),(205,97318121750572),(206,563009332619681812),(207,7121289990349184696464),(208,7464832938897479922142870482845742),(209,119860458881048),(210,995364242830393397),(211,68727396409412),(212,55617339994323173896257632),(218,9335038892982070911124),(220,563007134804385837),(223,7416482938119330529376),(225,123615764234714201433718788),(226,29233489765035268579665750266066961563304402845702),(227,1032535084664186336395477196806),(228,7084410014100092207265),(230,7858875990231654785077),(232,53198639584143957704482860),(241,8449514109900732702816),(244,237703832053155936910694285318),(247,88521357631584),(248,564556274995850791849297125479),(249,69218567076679453313663109),(250,106113677910112),(253,88521223381088),(255,88521223315552),(256,139648916299841),(258,29233489781400890182397046617229223757153761984518),(259,106113677860960),(260,106113677795424),(261,309071425490451781136481700532293059833587602141790212),(262,1032479774832113866773736267782),(265,7646770497895939762241768792465414),(267,7626953571580080311196115892887558),(269,7933005275837670563936),(270,7121298999747529728151),(271,139103052759068),(272,7708078297226446083351739655069702),(275,13134568226422339739683),(290,92919806844972),(293,99516876611628),(294,56631627259949),(295,37782769082997806790533126),(296,99517145063468),(297,92919806599212),(298,125905424130092),(300,55617339998826774261727276),(301,99516876365868),(302,815242248974598184),(303,121510329843740),(304,140201223004256),(305,8412471993069535789101),(306,1026919682362613907),(309,1814552551650929006536694997817559473934467972803221045252),(312,15237479035874547523631),(313,10846969271807239315490),(314,10847144907794660253730),(315,1143983031607427097),(318,92919941062758),(320,96218610196582),(321,100616656707686),(322,17046470681),(324,100616522457190),(325,100617059360870),(326,819750800968704162),(327,58337607614451870141317223),(329,819750800901554279),(332,309515839865008225913460400134),(333,102816082649132),(335,58336906516547437068722220),(339,8707705475438841454636),(340,12080021529),(341,77075920915982725516959788),(343,6235751686022798426260),(344,55314776475501594624000133),(345,563006585048694843),(347,20771581025899024403402075678529789958),(349,968384432145981542),(353,986392784549421100),(355,1441187618577702937),(357,918844285884956768),(358,102815814148140),(359,11476983853),(360,106113677393948),(361,7822122132361160572949),(362,130307430506541),(363,1072086601833347569394869575686),(366,869287647083921553),(369,76772582512274372160987205),(370,855786745417121836),(371,732891939128577146498091982856),(372,4612154439521838489629),(373,120959232319584),(374,911196109353060856164862754920),(375,130304007315500),(376,869297544769233077),(377,19042721724462630468452358),(378,435612606985325750195599801331971679977478),(380,869296443176157224),(381,8707709976288884260908),(382,68727664984165),(383,1144003376331301013),(384,14611532742963090702365),(385,911225422667816618447994347567),(386,175929310060591),(387,95668317429856),(390,106115557138476),(392,869298094726135952),(393,1783494180170465346),(394,309520676269267460631591985158),(395,131403519107230),(396,532374972536448150870152126560),(397,37782068106719706889920518),(398,6789090951241695035488),(399,7221300421399992395799761864916998),(400,69218936178212807294337126),(402,1139532214645293120),(404,1744448172930152388262226250842118),(406,103915996815404),(407,14611262511589399945222),(410,103916399468588),(412,68726255165485),(413,106115556941868),(415,106114751537196),(416,93696104951670452951334959),(417,97318524493868),(418,106114751782956),(419,990904631453548640),(420,106114751733804),(421,97318121644076),(422,103916399665196),(424,309517956370640773950334025734),(425,864788446912315437),(432,6789217063577140273285),(433,139100906020908),(434,119988322832710093093519364),(440,3800484175185682210836),(442,933517410318636615655835959342),(443,959372284820365376),(446,1783450743219552262),(450,13134644785965663854597),(452,1328587180855132166),(453,14020912673430140526628),(462,463901001746030614),(471,70125113944014424292753561),(472,14227767348),(474,1032535084664186336395477229574),(476,1783483732595408962),(478,94905178111042243969409047),(479,1441205211435065375),(482,1193479192034017286),(483,463904850171043881),(486,106115557187628),(488,6752323570481449033864),(489,9298010295745849294893),(491,6004246906456364983595830488530960),(492,9298023808194401501229),(493,139104127393836),(495,130307497500716),(497,139100905775148),(498,69218419556781605782618156),(499,842273746169495596),(501,846779546565206060),(502,139100905971756),(504,71334187369106840199864364),(505,933438225419107352476486238214),(506,7121285486197787639852),(507,106114751643692),(514,11437512782895236112425),(515,93696104843584061894443039),(516,65893984305373307787018284),(517,10201522200),(518,1765436344710070278),(520,1139516820878991404),(521,1148528418448679008),(525,842274297670394025),(526,309520675568286682230196248582),(533,1657456066391015528),(534,7933005268139209949286),(541,1148524020469407897),(543,237698391407338813264566026246),(551,89070240825411),(554,1860053724232704050),(555,65894279507321682668453932),(556,108312768168068),(557,109412279795844),(560,64380908375745644525223960),(561,32521845886947411776437106542005594619067152662534),(564,11953868503918762827780),(567,507616170865179719199959908485),(568,517290348698313159603583503091792903110680),(571,454899300452196400),(572,110511657197664),(573,729669461565677652),(575,1026937276964864197),(576,113945870481970540598190086),(577,139101174472748),(578,4237577169921814807865656829687053356672204806),(582,118210990497894),(583,14362935495),(584,15301681255),(585,4612172460517820334109),(587,4237577169921632189423616577050789742427512838),(588,120957017260113),(589,8560118005451132543020),(590,6789163018731337588780),(591,62642404783323812379408514941548953606),(592,4612217498713587204125),(593,4353886517740014247977),(594,7121298999196162334761),(599,855787295844098092),(600,98966247743540),(601,309520676970324806273966907398),(602,76774906955182486582362156),(603,2535593379695865886553569623384070),(605,117661972496470),(606,7221003337553774560498457678463020),(607,1837526928123854914),(608,1769972933713297474),(611,1824016129241743426),(612,3383611),(613,112710814679172),(614,9371693643064400330824),(615,1396198901304172582),(616,139098422247448),(617,89070240825351),(619,1044961021389742124),(620,121510330343520),(621,911225422741639634535168999440),(622,968373982288478262),(623,37782732270575002822483974),(624,125354526933077),(626,2089338273013732066594577149198342),(629,93699684025400797314867253),(635,11364032074464669016093),(637,1806001730732261442),(638,563000534916046884),(639,973128469113632278444939690020),(640,114912656949392),(641,900808995714924616),(642,139103053652064),(646,31434506572964503266697222),(648,12396644407632368042000),(649,121509793472608),(650,114912455172192),(651,4612235486722341052452),(652,995381837633945628),(653,1825629815405912092242252031639556),(656,1148521271623344231),(660,9335079443521799487584),(664,55616823449457014810411052),(667,121510330736736),(668,37887419972582981590807752223134318636),(669,130857454321766),(670,8412674653403164614756),(677,93700311277768389920481333),(679,117110874079296),(687,6641589058989466239028),(688,121510733455456),(689,8449514095606007636012),(700,262472305979671137239836409884),(701,139103053766752),(702,121510732996704),(703,120960239009888),(704,69218825497756610971451476),(706,6715376041886810030124),(708,14228324449),(709,14765260896),(710,1612349146651205702),(711,163424407381515613989675089924),(712,71333560125761289786007596),(713,815244451823951916),(715,76472122102460217629507717),(716,262470491963644309505084358662),(718,208915598762085),(719,8519404352940211347367938910035974),(720,4462655056206437819338353069948972),(721,4612172441275964211226),(723,905307094830989336),(725,36558070225395202000857491628972736556),(726,60755311661705892692369510),(727,37782769240638636752740393),(728,119997251088368065554128902),(729,990906280184062048),(731,16040583271),(732,53171270007002193249724695823788670982),(736,13208400240362920927302),(737,56826413392393993112879148),(738,68629448161616872110954949991909859334),(740,6936800029963745132588),(741,37782658429555511650361350),(743,4612217500364532310045),(744,12147949665),(745,128108474212454),(746,531480285729366048),(749,195728371114020),(750,113949376025397332955013156),(752,13577272068142182801449),(754,13577299093589848334377),(755,8412580081103282741285),(759,55617339971801877559967788),(760,1144040213863538790),(761,128106594902118),(762,128108473950310),(763,14020552418997270446125),(764,237708971094869592689223008262),(768,13134568225872584286281),(769,105559827865664),(771,63144820480371001205200203911025467398),(772,7707625161601091249870353375412230),(774,125356473090132),(776,1148518521636069520),(780,119997251088368065889673222),(783,828762947891437715),(785,140203772993638),(786,9408681737044121247788),(787,1031442525658071142),(789,855786744074944556),(790,8707894634869057962028),(793,8449433037409784758374),(796,1603340298196131876),(800,13134563722822712401961),(801,16782842246766628977134978689918976006),(803,940872212626129633266435858438),(807,842266049990410284),(811,113945870481963942320250886),(812,954868679756357677),(813,6936804533562298638380),(814,138554371768539),(815,563005482315522054),(817,500913590795190158026228842779478512041990),(818,995415928467324956),(819,139103522553940),(820,1648378493627318318),(821,1148545460073734246),(823,16040444007),(824,14611532742962621194306),(825,7221035530642633479064664073322577),(828,139101173710873),(831,139094663888921),(837,9408974501250563678233),(844,15532708014095745040434),(855,66498963701480193887723564),(865,14020660528482165227565),(869,1026942225370349596),(871,1441187618846138397),(878,2028404381750012634529708617285636),(879,125358553890916),(881,7121298999747328417888),(882,14499438098204019703812),(883,933444572279579254039859404806),(884,14647012050793696116740),(886,309054435489309510021877967085213273018297121681571846),(887,71952497269489349868207434198029672454),(889,116560447602742),(890,14610114065644726198278),(891,14462540113055049785350),(892,3481897),(893,11400650838089163898900),(894,3547417),(895,15237708729900702588978),(897,851279839670779948),(898,105563317411904),(899,1072086601833347573243160272902),(901,959381081517432928),(902,15053020601789300105250),(903,262470491963644302907209203716),(904,1143983031607271453),(905,138552693424252),(906,110511187435616),(907,3481969),(908,1703885825068828578298268649308164),(909,3252501),(910,69218825335607781858377772),(911,963863239258193974),(912,7708107968794513469805570184945670),(913,7527127368817571987500),(914,7708107968794144530410048858595334),(915,124826203092707527279206455),(917,20737605733),(918,1703885825068828578299368362262532),(919,3514653),(920,3547421),(921,76168304069934186304077908),(925,29016544167688114276597769),(927,3252517),(928,4612235513113841311780),(930,3252519),(932,1076465325107781728),(933,262470491963644311155090112518),(937,3547433),(938,1441187618577834029),(940,3350827),(941,3416365),(942,237704134395291305010513772550),(943,3481901),(944,3547437),(946,140202498064480),(947,12819243169),(950,55617007930405251917725829),(955,77075773301490041740353689),(957,10738204753),(959,517280375533227853162701372656582060457988),(961,63140865363456567636623088149843804166),(967,208915598368813),(968,1603450798913003565),(970,3252549),(974,3514697),(975,2393581853775686432798961622548504),(977,14228717593),(978,815242252061605928),(979,71946574880161485753076496610791489560),(980,61146678563863869729240144123164606480),(984,139648849559684),(985,3449173),(987,855785096552456355),(988,1026909785281298532),(989,1071984269093052518),(990,963859390498111574),(991,954852191243370580),(993,36874525160252848241590292),(994,3449189),(997,3383655),(998,113945870481970540329541638),(999,810737003167514676),(1002,864780198695960640),(1005,208915598516253),(1008,819744202422255670),(1009,729666712316706840),(1010,15237560108916392214578),(1011,1134996176338190460),(1013,125358956970084),(1017,119860996178004),(1022,1396149973036736534),(1029,1396146124611698710),(1033,309520675568286676732638101529),(1035,968384433085423718),(1037,1026913082406707240),(1041,968384433085554790),(1042,170159129985684600992166132798790010339334),(1043,105015105847459),(1045,117110873784372),(1047,1026935623737221216),(1048,995412076418302036),(1050,7933005282983690838118),(1051,14430052454),(1052,864796144097034298),(1054,62870636635070970534658181),(1056,1071982616738316390),(1058,107603142170822826023886889),(1064,1031433178601300070),(1075,206725233164329),(1081,1441187617906696224),(1091,14647012061241271173124),(1096,563009331009085481),(1107,13423018081),(1109,113945870567539482871308294),(1110,119860459012136),(1113,117661971939353),(1115,208915598581837),(1123,824252201639903395),(1128,114359947493469),(1138,563006585048506404),(1139,119860459110452),(1142,95668317397088),(1144,7416487432919978786868),(1150,7084364964907732607040),(1152,17114292368),(1153,119860459126838),(1156,37782658402533364264574982),(1158,563005484932866084),(1162,7859141738347287961736),(1163,118210788843673),(1169,106114550341728),(1171,855784545856987238),(1177,169328347652115),(1178,531481934996946976),(1183,15385147564608570368041),(1187,25233367081),(1189,279253417023684628),(1193,869299193969549478),(1195,89070643593348),(1201,109963377287222),(1206,7379553414028603498597),(1209,116561655111764),(1211,7416419872882147139734),(1216,138553096503420),(1218,208915598680141),(1225,7121271958905895845984),(1232,1891643242383736880),(1237,1135017615338291286),(1240,175926223028269),(1244,1603340847884836900),(1245,208915598630941),(1246,116559507628072),(1249,855785096552423587),(1251,3416373),(1252,3088693),(1256,563017031550337128),(1257,208915598770235),(1258,3449141),(1260,864796144299327633),(1262,3547457),(1263,169328482099220),(1264,169328750534692),(1266,108203214755541699262930991),(1267,4612172464368526991396),(1268,563017030879215719),(1271,3383607),(1272,2629943),(1274,3416445),(1279,169328750534676),(1280,563000534916046868),(1281,1387164214124494889),(1282,25233760311),(1284,855787295844049043),(1285,1387164214124494893),(1286,1387137825644060713),(1287,1711489362825265260),(1290,117661166641224),(1292,17114341559),(1293,3547445),(1294,954846687443263509),(1296,3449143),(1298,3449209),(1299,855784546662293651),(1300,4612235518062315241520),(1302,2089023),(1304,12147720276),(1305,833265447134036008),(1307,6287965451343852906103033670590514),(1308,8412440461270913384512),(1310,855784545856987280),(1312,25233776741),(1314,1148520721599021159),(1316,905319193217540233),(1317,25233899621),(1319,1711436585125978141),(1320,17114341563),(1321,3416421),(1322,106114751733918),(1324,37783433323401100503883788),(1332,1396149973036736550),(1334,8560194562796574277764),(1335,3080295),(1340,208915598639163),(1341,1711436583582261277),(1342,531481934996832288),(1343,140200551866512),(1348,468404601373360148),(1349,175928370536465),(1361,1148521271623278762),(1362,1148520721666203798),(1368,968378385838825631),(1369,14362542165),(1370,105563317510208),(1373,855786745685557292),(1374,11585104753182225391642),(1376,64986551989824697889136788),(1377,208915598639155),(1379,1441187618846335024),(1380,139654957080733),(1381,17047437516),(1383,106114550341785),(1388,13577744959298806849577),(1390,14429905049),(1394,95668317429913),(1395,14429708441),(1401,869298094726373530),(1403,55531981414441),(1406,114861087508179586827198500),(1407,14362771575),(1410,4612172442925231693872),(1411,140203706032315),(1412,562985691509088301),(1415,968375087236694169),(1420,9335038892430503157900),(1427,968378385838825625),(1429,175926222856224),(1430,121510330073116),(1431,118210789040281),(1432,11363649243207575085076),(1433,32644797613767974040444964),(1434,15302459497),(1436,81920596025394),(1438,25233784887),(1442,2398342472200383283220),(1443,57178296066084),(1445,4612172464367923232816),(1446,4612235516962534981680),(1447,117659959255191),(1448,169328482099236),(1449,206725233164392),(1453,109964048375872),(1454,1031445275242733716),(1465,17047027817),(1474,1711436584387567645),(1481,2398315447853504561184),(1482,1761303),(1483,17114292407),(1484,25233899561),(1490,563014831855960156),(1491,208915598639149),(1492,864791744037437504),(1493,62870636635070971071570060),(1496,114861087508177387602157604),(1498,6678482553739794333720),(1500,60755311598652749063069798),(1501,7416419872882147139732),(1506,1026937274548166740),(1507,14429659283),(1509,563014831587500124),(1510,57178296066068),(1511,231453976010793),(1515,8412471985915394564120),(1516,56826413320329801267052684),(1519,14362787959),(1526,64986515123349348248256564),(1527,175926223028265),(1529,7416415369282788204646),(1530,13577952160616062713904),(1533,139102986403949),(1536,4612127416274806808612),(1537,8154415749262129758261),(1540,9408681751338846199955),(1547,6004321182859828938082193601011720),(1549,1441187618846269481),(1557,1441205211435089949),(1559,100067638698036),(1565,8322318388),(1566,1711436584656003117),(1570,207262304419888),(1574,68915450200581002192322588),(1576,563017030879215671),(1582,13134568228071808999492),(1583,96725650673923516201844767),(1598,563017030543646756),(1601,463926290647719977),(1602,10920940895137379459110),(1603,57178161823764),(1609,1441205211435032607),(1611,1135009372893569078),(1616,7121289990348245041297),(1620,1387164214258737193),(1622,8412553066102185599013),(1623,13135149241901763043426),(1627,25502392427),(1628,175926222970927),(1629,10920927384338698674214),(1633,1711436585126092892),(1634,940942028867007175288410570820),(1635,107605761626497342771732516),(1638,119997251088368065554096134),(1641,1441205211434917905),(1642,1603350193599184932),(1647,208915598680155),(1648,1711436585126076507),(1658,25233776681),(1659,237708969987889299084955287558),(1663,1139532215987372060),(1664,107598382910851808959569961),(1665,119989614136321549866778630),(1666,107605761608481292780216356),(1669,1387164214527172649),(1670,983017480915911197966488092676),(1672,101167352037535),(1674,828749752879448200),(1676,6752269527286323290248),(1677,175926222757905),(1680,229256563884124),(1681,1144053408404865052),(1682,230282237405934552025275613188),(1683,1139540461855670429),(1684,111230473590440228846837805),(1689,1657385143259897873),(1691,529893954117221069737363128465),(1695,968375087236587668),(1700,869299193969320086),(1701,119988322805682997972582406),(1703,1711436584656314445),(1705,986392784616775837),(1707,17047396452),(1714,990909029500035205),(1715,55314997764342644034043956),(1716,119860459274312),(1717,1878069770264682516),(1720,990909029500002437),(1721,15385579921718139854884),(1723,109962437926952),(1725,59380540940324),(1726,139101106634816),(1727,17047527548),(1729,117111411146824),(1731,7822320263809011974215),(1734,138548666663009),(1737,1148520721598955670),(1738,207262304419881),(1741,117110874275904),(1749,7859177755599434850368),(1754,17047527508),(1758,1387164214124453908),(1759,6973684503757633945628),(1762,139100435169332),(1763,1387155418165714973),(1765,11806208975237772714001),(1766,2398355982999265452057),(1769,206716105695273),(1771,1387155418031431685),(1772,6715430087282637553718),(1776,208915598630997),(1785,9297974257601974780028),(1786,6789163015433339699345),(1788,13577366645383625023529),(1789,25233760309),(1790,1603340847951945795),(1791,11437841578103627202582),(1794,1333091880732508168),(1795,162738995732487),(1797,169330495365139),(1798,99517077291048),(1800,1441256888481456169),(1809,851283137400242204),(1810,6973684503756694421532),(1814,968378385771700377),(1816,3456863261245388522103767670001652303042691088),(1822,68726255165476),(1823,9297978736455878959163),(1826,1148520721666203814),(1829,102266795630643),(1832,117656066375732),(1835,2028404381750012643538557139468292),(1836,1387164214258737197),(1839,138552760303716),(1840,1387138925356883993),(1841,1441205211434917917),(1847,8412616086264694620268),(1852,1711436585059000412),(1855,855787295843983507),(1863,57178564501524),(1865,1711436584387452957),(1866,9408807857626910466201),(1871,70125113998057619821199513),(1873,468404601373433897),(1876,855785096552505507),(1880,15952378985548133978257422431836897286),(1881,1697914240901750829),(1886,68727664902247),(1887,563014831855960123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x348c0fd82ff0969 0x286c16b8e59006a 0x143410087f91256 0x213c30780c1140a) (w 0x29401888f512ba 0x30634d89a9017a 0x186c266853f1b69 0x1f3404c86b50502)) (q (w 0x81c47680351286 0x18c4ae884f03f6 0x2f4052803111ea 0x8062e380c1135e) (w 0x57c0cd812f0f61 0x28dc2b183e5023a 0x24ac01a88ab01d2 0x1f344c88c8713de))) (q (q (w 0x1a8430287ed0902 0x18c4ae884f0132 0xc447a80a506ae 0x4be10080c1135e) (w 0x90e21684751069 0x1a844c8853f1336 0x52a097c971025e 0x252c1fc83190d42)) (q (w 0x264c4bb80e90242 0x25c409789430752 0xc447a80bd014a 0x13644c8412f8402) (w 0x127c36e84b501de 0x100c108892b006a 0xe04405850d0f9a 0xea4090802b1286)))) (q (q (q (w 0x286c0b3815f06d6 0x1fb43fc80e913de 0x4bc30d86b5190e 0xd5c031895d109e) (w 0x23d405e8143014a 0x171c06089af0062 0x25c2097c2950402 0x4be097807102b2)) (q (w 0x286c52989f500e5 0xd43fc87ef05c6 0x1c44525860f034e 0x18c4ae812f1352) (w 0x23d406089af017a 0x32a46ab40738062 0xdec43387f91436 0x22ec01888f5014a))) (q (q (w 0x213c11080bd80e6 0x286c3f789f512ba 0x2941bd88670ff2 0xc447a80731176) (w 0xdec30b8b528183 0xd5c1b589c70fde 0x1cc45d822f014a 0x3212097c03111ea)) (q (w 0x14fc4cd85f104da 0x15344b887690df2 0x8bc052835706d6 0xc447a80731176) (w 0x2dca0a5c0bd1322 0x4bc4d4415980e6 0x3402097c1590296 0x294c31c8227016a))))) (q (q (q (q (w 0x2d4c07d80ef0fde 0xdec4ae884f1512 0x56405e8991014a 0x22ec01888f5046a) (w 0xf6c565855900e6 0x2b244d486d50c6e 0x3044d783e30d36 0x8d454440b5825e)) (q (w 0x56403988bb014a 0x23d405a803501f2 0x1ce05e89910062 0x26a205ac0c11afd) (w 0x21da039c0b500e6 0x1c3a05ac073050a 0x1ae435b822d01d6 0x38f4643802f08be))) (q (q (w 0x9dc32281a713a2 0x18c4ae884f135e 0x29401888f506ae 0x1cc43b80b50c1e) (w 0x21dc2a889910d3a 0xcec01a402f80e6 0x10043c5859e8063 0x39846e689d50806)) (q (w 0x1c94201872080e7 0x1e2c4028cb90fb6 0x2d60878034814b 0x2f62b285710a56) (w 0x30603580491a6d 0x36f2075c1fb0069 0x2a9401740ef81f2 0x153413088a8825f)))) (q (q (q (w 0x52e2a488a3005e 0x85a0acc575174d 0x86c44f8b3d0c0a 0x28942a4854d1152) (w 0x29ec3ff880513de 0x2054452834d1142 0x14fc458855110aa 0x104c45441fb8296)) (q (w 0x154442a85490a9a 0x10bc45c81fb07b2 0x7ee0c5814b005e 0x1d942bd85051159) (w 0xbc21781fb0a92 0x4e444f41fb8296 0xfbc08688b91612 0x7ec01a8e251b7e))) (q (q (w 0x154442a853f1162 0x12820a5ce0d0296 0x46c01a41fb8d5a 0x80612985c28237) (w 0x30ba0bac1751145 0x53c479421780c6 0x2240f9414f91b2 0x7ce2a089868113)) (q (w 0x49210dc901005d 0xba092c19b04a6 0x1b6c01742218db2 0x9de0c58518845f) (w 0xa1646e8c031281 0x24e4143c53f126d 0xa5e4e383b48523 0x34cc14eca6f0cd1)))))) (q (q (q (q (q (w 0x1ce43eb81e7012a 0x293c27d84c70ada 0x32dc36688b71bc2 0x6f43ee88ab0c9a) (w 0xa5c3c484310872 0xa9619b880d10c2 0x2cc16f86350539 0x22ac32680951a66)) (q (w 0xa5c3c484390fba 0x34343e98761066e 0x375c430880d1c16 0xa7615288091436) (w 0x149c16f84e30605 0x15d450e8309033a 0x147414e81e706fa 0x10e40de87dd0c9a))) (q (q (w 0xcdc14b87890862 0x1cdc40287b30ec2 0x20347058d0d0f5a 0x202450d8dd710c2) (w 0x142c340419d854a 0xdf4184830f0052 0x1c240ce84931516 0x1d846eb8e0b1a1a)) (q (w 0x6f415288091436 0x1e243ee84310872 0xcdc430880d052e 0x24da014c8750c9a) (w 0x1544457419d8086 0x1fcc2a68d68853b 0xab629f8906854b 0x22ca164c8ed1581)))) (q (q (q (w 0x153447142d98aa2 0xb8e3078e5e85b7 0x1ad42a2860f1329 0xaec2a2899485ef) (w 0x183c3028b35116a 0x3cc36e42ff8c3a 0x2fc74789e10607 0x2fe50d893313ba)) (q (w 0xc6648f86a11249 0x211c41d8b5d1065 0x154474780bf01d2 0x155c03186b50ff2) (w 0x2fe10785510632 0x2fc295847308b5 0x1fb432280e908aa 0x18145378ebd1d1e))) (q (q (w 0x1aec1d98063091a 0x1a9402c853306b2 0x8c44340bf8286 0x3c46668c8702a6) (w 0x15542bc83b903b6 0x359422d40238aa2 0x8c2b58035023a 0x211c4aa89250c96)) (q (w 0xbf475e86c9127a 0x27d43fc86fd1436 0x1fb43e585c10fde 0x121c35486050132) (w 0x12a4413870a82a7 0xd4370847308b2 0x3c411186610a56 0x321c1b585e901d2))))) (q (q (q (q (w 0x121c2aa86910d1a 0x50c35280590d52 0xbf405f893c841f 0x14d4090820f02a6) (w 0x1f2c35086050d52 0x2643fc8a1b0fda 0x1a9402c8533091a 0x2fe2aa82610286)) (q (w 0x2d1c1c1826f0605 0x74c595835713be 0x24f442389551216 0x117425481a70afe) (w 0x2fc09e80e10a56 0x14d409082611266 0x27bc35086050d52 0x1fe450d89dd0fda))) (q (q (w 0x1554299848d0132 0x2fe0a186a500b2 0x136401a80f11ad5 0x2643f780bf0aca) (w 0x12340a186a500b2 0x265205fc5550a66 0x20fc4a686a10b96 0x3862a2855705b2)) (q (w 0x251441985cb00b1 0x50c3d186a112d6 0x1e8c6c187a30d4a 0x83e516802e82a7) (w 0xba130c6bb05f9 0x160c01a426f8c46 0x9de13b80348607 0x35aa18cc1310f71)))) (q (q (q (w 0x50219dc0f90aea 0x12e40b28049091a 0x506051851500da 0x5962dc832b0b31) (w 0xd2036c06d0639 0x107c01741b7836e 0xd563128034863b 0xa9a010c021005d)) (q (w 0x2fd401742a78cba 0x2aea1dac7dd072b 0x60653f80ad0302 0x181a1eccd530069) (w 0x2e621f7c78b100a 0x11563568413944a 0x37e4052881319ed 0x10c43aa84030c3a))) (q (q (w 0x11543c587df10e6 0xcc4356884712aa 0x104c1f74455934e 0x211c4aa89a708aa) (w 0x3a8c61d43ef8d5a 0xfbe1f786c10c3a 0x2f32209c5050a51 0x162a22ac8ef01f2)) (q (w 0x1b6c36b8323060e 0x262c22a80350826 0x14fc4ca44558c3a 0x115622a802e88b3) (w 0x18c42389550629 0x116e583802e862b 0x242a22fca51005d 0x23bc01789951d2a))))))) (q (q (q (q (q (q (w 0x11d603186ab0d5a 0x58e0b189ef099d 0x39ba21dc43b005d 0x43c4928bbb0d76) (w 0x2652087c3a9079e 0x2cd4248847d906e 0x211c4aa82b70a82 0x43a244c64d00c6)) (q (w 0x262c244803503f2 0x18c004890b0a92 0x43e21d88ef0c9a 0xd42244c19b0b21) (w 0x1b244e9875d0ace 0x1e1c3ff84330862 0x20dc59a448b8d76 0x124e04c86b505ee))) (q (q (w 0x18c42389550426 0x11f459a42138d76 0xcdc26f807d0a8a 0x1544031884712aa) (w 0x12a605f8994893f 0x3cc6438545166a 0x127c0a186df06b2 0x2643ac870c81e7)) (q (w 0x30041848219058a 0x15742ad83bb076e 0x132440287ef0d92 0x145c3b189d5138e) (w 0x13141ac86bb13c2 0xc2603184928433 0x286c1dd82150299 0x1fb43fc84c90fca)))) (q (q (q (w 0x15742ad80f30612 0x18c42389550d92 0xff426283590d76 0xc22079c02f093e) (w 0x3cc0a6c805144a 0x14e2079c2130432 0x74c0ed8035066a 0x25c30e818314fa)) (q (w 0x130c2ac8063067a 0x24940a186df108e 0x12243dc409781e6 0x14f429c86af03de) (w 0x159401a811d066a 0x27d43648cdf1376 0x27443f786370c9a 0x1ae42ac80630d6a))) (q (q (w 0x14f435787b883b7 0x2cd426c8d6505fe 0x1b1a109c1430dbe 0x1564109864d029a) (w 0x25c45a81db0d72 0x50c36f80f3124a 0x15144118994829b 0x53401a80731216)) (q (w 0x22d40ed8b350922 0x1b7c0798097124a 0x15542618143108e 0x2414246885080e7) (w 0x152c04bc8af130e 0x2642fd86a1130e 0x20144f78a250d6a 0x15142a880630ffe))))) (q (q (q (q (w 0x3a04cc55702a6 0x18a412a85e308da 0x18dc32686a1115e 0x15440a180990d8e) (w 0x155c0a986b90ab2 0x352c185837c8133 0xa845f789331c0e 0x277450d87530546)) (q (w 0x1fe40f081d702a2 0xcf430e894714fa 0x130c0318099052a 0x3ce19a85a08133) (w 0x18c17e809900e5 0x11440d340738d72 0x20fc05f802e8133 0x38f42e5823b1076))) (q (q (w 0x155c0a985450aa2 0x349a04cc0630132 0xcd41f840bf87b6 0x2641d8414d8e46) (w 0x28c447441d79316 0x20c58c87f283b7 0x1c1c01a80bf03fe 0x1fe411783f914fe)) (q (w 0xd8c2aa83b11bf6 0xbc4a4883b0086 0x2fe4c581d7131e 0x252a0ebc6d7005d) (w 0x115a0f0c12101d2 0x2b9409281ad02fe 0x94c1008bd908de 0x189419a87bf010e)))) (q (q (q (w 0x247c01a864f08f6 0x252441d850d05ae 0x28143fc860f005e 0x242434f898e824b) (w 0x23a4109c593006a 0x252441d81250433 0x18441a582bc824b 0x49448283a10506)) (q (w 0x49601780710be6 0x1ac24e85ef0f7d 0xa0c308861f0146 0x2d1c47442a18742) (w 0xaf615a822304a2 0xd5448f42ff8696 0x252441d850d05ae 0xc2650287f9005e))) (q (q (w 0x23a40c08ac7123d 0x28143fc89dd0612 0xbfc15e83270686 0x185401782a1120a) (w 0x263a0c0c12512ca 0x196c01a83ed1212 0xaf64a4883b0b26 0xd421181770c55)) (q (w 0x23a428682d7123e 0x66c50287f9057a 0x252441d8253056a 0x241409289650c2a) (w 0x76a17fc02f0542 0x193c48f824f0a1a 0x60417f81db8f7e 0x259430a89491076)))))) (q (q (q (q (q (w 0xbc1508905024a 0xa8415e89048303 0x4843b642bd805e 0x27bc16b880b006a) (w 0x23a450287ed0ff2 0x24144a4883b057a 0xa04133802f0542 0xc2410c42bd8302)) (q (w 0x18544a4883b0433 0xa84482812512ca 0xaf43df82ff805e 0x76a0c0c18104fa) (w 0x20ec0c0806505fe 0x4944b286151292 0x60601782a1120a 0xfc24484ef08fd))) (q (q (w 0x21c032825317b2 0xd43df847b066a 0x1fe448f82d70c9e 0x252441d8a050a1a) (w 0x241409289650c2a 0xe9c474802f0542 0x2fc435898b0302 0x6041d388e90612)) (q (w 0x259430a82a1120a 0x21ac4c5802f024a 0x30240ce4125817e 0x24120c0c42f005e) (w 0x252441d81810432 0x20ec10941818bfe 0x66c00641db9292 0x8045ec803f0526)))) (q (q (q (w 0x11ec0328253010e 0xd419a811d0f7e 0x23a428682d7123e 0x17fc4a4883b03b6) (w 0x28143fc837b0302 0xfc6578488801b 0x194129808717b2 0xcd408e87bf08f6)) (q (w 0x143416b891f006a 0x294c00683a711d2 0x20ec50287f90fde 0x6042dd85ff1292) (w 0x20f425680a8801b 0xac4572834b0936 0x94c0438259007e 0xe843df847b00ca))) (q (q (w 0x1ddc688819a8153 0x76e1d0824504f6 0x139448f83630a41 0x27d4323898f1a36) (w 0x1ad43fc87ef13ba 0x1aa401789491076 0x2a41d880350bfe 0xbc006890503b6)) (q (w 0x2fc43581250302 0xefc242400d9316 0x274c328863f1836 0x16746a7807e8153) (w 0xc2c65d407f9376 0x7543a9870705e6 0x2d1c53e87f903ba 0x23a403182351732))))) (q (q (q (q (w 0x252441d83b3003e 0x2f144c5819d067a 0x49600688af085e 0x1fca0c0c29b1545) (w 0x6d40c08ae50b2e 0x189408e87bf08f6 0x21ac01783e30086 0x263c02583b0836b)) (q (w 0x22bc0928035036a 0x364c580bf001a 0x183c0318eb30d69 0x344c583b1017f) (w 0x398c0508788801b 0x189408e87be824b 0xf5401a41b58ac6 0x1a6c0c1898e83b7))) (q (q (w 0x84e00686a311d2 0x8664d889f114d1 0x277c01a89d50149 0x5f2149c0e908f6) (w 0x1b1c36682df0d72 0x27d405282c1196e 0x1dc451083c90eb6 0xa4c1578a37169e)) (q (w 0x99c13e821907f2 0x5f6326835700c6 0x26c421c87551d61 0x1c5c3c380a50d02) (w 0x19343ba89ef1442 0x1d5467b86808433 0x1e2c3ef80a50872 0xe2413a429b8c9a)))) (q (q (q (w 0x1ff440580af0802 0x57c15c812106a6 0x2d4407482230452 0x101c14d89d513be) (w 0x5f442086610432 0x261c0f988ed0cb2 0x263c4a4883b085e 0x1c42e9866b00c6)) (q (w 0x21ac0ad890506ae 0x22bc34d802f0d16 0x3435188e90426 0x4cc15d858082b7) (w 0x1a2c435815b106a 0x1a6c0178213115e 0x4ce217819d001a 0x4cc4b28659096d))) (q (q (w 0x263c4a4883b085e 0x1a8c47480630d36 0x31c17d4133801a 0x22c1ef80ad0112) (w 0x28243f981770f7e 0xcd4161862b0302 0xfe40748035023a 0x2f343e6891f0446)) (q (w 0x20ec2868b470082 0x1ad4099802f1292 0x263c35188e900c6 0xfc2045c00d0d36) (w 0x1efc1ef8089018e 0xb0c1f38a090fe6 0x22620f811d066a 0x284063c2a1115d)))))))) (q (q (q (q (q (q (q (w 0xda4044803505a6 0x88c4a4883b01d2 0xa842ab886a82b7 0x16ac435417d915e) (w 0x82c01a8073066a 0x192c0be80a10466 0x1a441ad856513a2 0x20ec0ad8c871ad6)) (q (w 0x1fb409985c71292 0x27d465b87f91436 0x23a403186b50fde 0x3434d898f0d46) (w 0x186c0458905083e 0x282438e415b805e 0x107c08e83350112 0x2840638a1c8113))) (q (q (w 0xdcc0748089006a 0xbc4a4883b02b6 0x1fe450d87ef0266 0x1a8c47480630d6a) (w 0x2414006869b131e 0x10bc0ce861b0116 0x90c4c3408b92ca 0x1554457886b0a82)) (q (w 0x263c4a4883b024a 0x3435188e90d36 0xfe417240c78116 0x4845a783e50ffa) (w 0xa4c510815f146e 0x23b44828357014a 0xb6443582a100e2 0x22bc335864f106e)))) (q (q (q (w 0xbc4a4883b128e 0x23a4031869b131e 0x22c2e981330d46 0x21aa063c0c7001a) (w 0x25c45782a10a8a 0x1fbc3e680a1120a 0x23a401789491076 0x3434d898f0d46)) (q (w 0x21aa04bc08b0266 0xa6416c89050542 0x31c457891f106e 0x252441d8097128e) (w 0x23a434d898f005e 0x22c099800d0d46 0x21ac41b80e0812f 0x2840da819c8143))) (q (q (w 0x1a8c474802f085e 0x22c099869b131e 0x22e04b8035001a 0x10a04bc3350069) (w 0x812050c02f172e 0x286c3a98d4b0dde 0x100406a89ef13ba 0x2f343f687f90806)) (q (w 0x1ad41e38b47073a 0x182c35489491076 0x22bc05089050116 0x1a6c00640c78762) (w 0x252441d84de81c3 0x496070898f0116 0x170c183883101e5 0x47450487bf010e))))) (q (q (q (q (w 0xd407483f9066a 0x29bc3e68bcd0082 0x20ec09282550c0a 0x10c045800d1292) (w 0x3844c783b1018e 0x22423d872281e7 0x3cc482841f001a 0x361a044c02f0086)) (q (w 0xb4c2f6806103c6 0x9046438211042a 0x171c4a4883b110e 0x18639f82950d52) (w 0x279437b86750871 0x1a5443586c70bd6 0x9cc1b68c090d22 0x7400180f70f7e))) (q (q (w 0x13043a285b100c2 0x1f6c4dd87210772 0x1aa40068089006a 0x241406382950086) (w 0x137c302802f01e6 0x1fb43e5883b1292 0x32dc3fc8a1b13ba 0x22c53787ef13ea)) (q (w 0xe1d880e1131e 0x7612a82cd118d 0xd450e80231ad5 0x484435814d00e6) (w 0x39146c983a10556 0x954302802f083e 0x32dc3fc86fd1436 0x135453787ef13ea)))) (q (q (q (w 0x241400e800307be 0x3402180c701e6 0xec4045894909be 0xe070898f1076) (w 0x22c001827f1489 0x10c0798905018e 0x2e5c0174003805e 0x337c64980fc803b)) (q (w 0x20ec4c78985196e 0x18143f682711292 0x1fbc4fa87f913ba 0x2414001808b14de) (w 0xe006869b0142 0x604017400d8a92 0x20412982fa8047 0xdfa021c0a30336))) (q (q (w 0x202c410406187f6 0xba022c045008e 0x8741c740479432 0x1c3a039c39712a6) (w 0x592044c0f701da 0x2b2045cd4f19be 0x12a44d340a18046 0x163c16386428147)) (q (w 0x16342f68933060a 0x1fe43e589dd1436 0x8d4116823f0fda 0x25640318a6f1af6) (w 0x16ec2ff80991096 0x3862b08980818f 0x19d468186f50871 0x1634499831f060a)))))) (q (q (q (q (q (w 0x1f2c4ee8a1b14a6 0x29bc3f687f90fde 0x20dc24385ff018e 0x256442589990a66) (w 0x54c051851d0132 0x26635085570a8a 0x28e2a8869d0005 0xc0518099005d)) (q (w 0x137c41b40998aa2 0x1f459a8955108e 0x18c4ca869d134e 0x255442385510006) (w 0x1f62a28099066e 0x25544238b350965 0x26405f807c8147 0x1544350800280fb))) (q (q (w 0x1984110407d80fa 0x31e29b80e08133 0x22e2ce8c930115 0x16e2070c3070069) (w 0x261465b80f38c12 0x71a07ecc931bc2 0xac002411d938e 0xdb41b5871b0e7e)) (q (w 0x1f44ee8a1b065e 0x1144052400586b2 0x3e46e389d50df6 0x2c2472b402b8aea) (w 0x14b4247412580c2 0x5aa099c00b10a2 0x274c1c0855d0c96 0xfec35d84fd157a)))) (q (q (q (w 0x13244f7835700c6 0x2d444ea88050ec6 0x2cc24b843e829b 0x26c41708b930806) (w 0x1d7c1ab807d066e 0x1e2c65c88050ed2 0x2af2059cb5113aa 0x1324092838101ba)) (q (w 0xfec1ab806313de 0x28841c040dd8d76 0x10cc62f81bb0efa 0x1aec06e87870916) (w 0xd5c03e806307f6 0xe0439689de81bb 0x1e244f789c7052e 0x18c11489b10f0e))) (q (q (w 0x17e2092c35700fa 0x1a140ea815b88ca 0xcdc2ea86010bae 0x28120b2c5bb0c92) (w 0x22820bec337188a 0x22e440a88a5049e 0x67600189368303 0xbc20a9c55702a5)) (q (w 0xe9c1b041b5872e 0x71e30985e08377 0x6a2058c4510161 0x1acc20341a98742) (w 0x1861af806083c7 0x179201dc3870075 0x1ae40c342058c3a 0x82e33b8672830f))))) (q (q (q (q (w 0x152109c61d07ad 0x105401740558c7a 0x866207802e842b 0xba10ec427005d) (w 0x105c0174241884a 0x9d620c802e84e7 0xba149c423005d 0x5ec01a402f8842)) (q (w 0x5de0bb803482f7 0xd20bcc1790069 0x165401a417f82fe 0x23604680348533) (w 0xd2086c10d0069 0x42401a4107820e 0x40608080348213 0xd2150c3e10069))) (q (q (w 0xf3c01a42ab87d2 0xac61ee8034855f 0xd20fcc1f90069 0x7f401a41f783ee) (w 0x6ae0d5803483fb 0xd208bc1170069 0x42c01a41198232 0x21e04380348217)) (q (w 0xd2041c0830069 0x7ac01a41ed83da 0xae62be803483d7 0xd215ec5130069) (w 0x7bc01a41ff83fe 0xb061f1803483df 0xd2161c32d0069 0x6bc01a41b18362)))) (q (q (q (w 0x6ce0d98034835f 0x24201ac1ad0069 0x62c1e940918316 0x19ec33081d68317) (w 0x7bc05641ad8e2e 0x1f520f7c58b019a 0x8ba163c10b0202 0x342166c1d70b6e)) (q (w 0x80405681ff0a2a 0x543ea8069010e 0x5dc0bd817f0336 0x20c0684069812e) (w 0x7fc100c06f0a2a 0x19c085816685a7 0xb7e1208ea880cf 0xb8633083f90441))) (q (q (w 0x19ea172c69d0339 0xc7411042f18132 0x656193819485ff 0xc1605a825f0a55) (w 0x180a183c53f0339 0x35f20c9c193046a 0x64c5d44309846a 0x64c5e688f88327)) (q (w 0x12c2a741938c3a 0x672185c69d1282 0xcb6185831f8a92 0x18c5cc811d0fdd) (w 0x64404387d4823b 0x1a6c0bd893d0f22 0x244c15881b1036e 0x286c529836b06b2))))))) (q (q (q (q (q (q (w 0x18c35a87f90fde 0x250410f83090c3a 0x3e419680eb023a 0x64c074830b033a) (w 0x1c140c9c92d1052 0x151441b89388563 0x64c42f82b11262 0x6ce04181b28327)) (q (w 0x4d468c87670725 0x9ec0388531056a 0x4d40ab85ee8563 0x24f41b8883882af) (w 0xddc07486a117e6 0x322184c11511ba 0xc2e1bd82950a86 0xc2c49883090f6d))) (q (q (w 0xe42184cdab0742 0x36ac13d830902ae 0x9940c441578742 0x1132132c03505f6) (w 0x2b213dc3a903f2 0x1132184c27504e6 0xc22185c2d10542 0x15344b7406b80d6)) (q (w 0x4fe3d1813e865b 0xcbe48583ef1279 0x6da0c9c1931145 0x205c4584037806e) (w 0xcd65208dd30a82 0x2b3a01bc0370609 0x15440a34145828a 0x15244c7414790ea)))) (q (q (q (w 0xd4e29f89988687 0x1a844c786050486 0x183c4d3861d1172 0x26aa1aac61b12de) (w 0x25bc1aa88750a8a 0x51a1aac6050c36 0x263a0a3c9a70486 0x51c4cc86a10a7e)) (q (w 0x51e4d388b912de 0x25ba1adc3a90245 0x42c0db43618aa6 0x27246e94369810e) (w 0xbea1b8c06309ee 0x20427984e90066 0x207446f84808067 0x2554127890a8103))) (q (q (w 0x38fc4944377934e 0xdfe35288f286fb 0x6721c3c10d06f1 0x2c48743898d4a) (w 0x263a1c7c6ab0d5a 0x13d42bf4391865a 0x2b428a81850122 0x1a8c52a81f104f2)) (q (w 0xe9c4bb82bb026e 0x8541104091840e 0x61604180ac826f 0x9e604b81770785) (w 0x255442383510d99 0x182215dc1d919be 0x255442382bb0ade 0x1b7a0ecccdf03b2))))) (q (q (q (q (w 0x30ea08dc10d0236 0x11f423f42bb86ce 0x17c01f84ed0a7e 0xd40bd87b904b6) (w 0x96e1a68083036e 0x1cea1a8c29304f1 0x7141388e0501fa 0x211c0e9825b04da)) (q (w 0x46c001855112aa 0x1fb44f7833d0c3a 0x27d43fc875313ba 0x313445a8b990fde) (w 0x2b435682bb0dbe 0x3f61a6802306a2 0x96c21b82e10001 0xd4405680fd03ee))) (q (q (w 0xcf45cc87f913ba 0xc08d8c4d116a 0x1b7c356834d0046 0x14fc23e896a8003) (w 0x3f6001854d14de 0x3f43e681910001 0x615d8955108e 0x196c2578a270f71)) (q (w 0x4485839b063a 0x1162000c6df069a 0x1b7c001825b9c5a 0x4ec5f788b485c3) (w 0x15d453c880913ba 0xd361fc86df0006 0xd43dc80e502c1 0x46c04181f70cb6)))) (q (q (q (w 0x904056834d0586 0x449282e1043a 0x39636f839b0576 0xb86161811b06f1) (w 0x92c170834d04b5 0xc15d839b01ca 0x39600089250dbe 0x22d412e8327075d)) (q (w 0x17ec59a861d0862 0x242c1bb83fb02ba 0x211c000892501ca 0x1b7c15d86c112aa) (w 0x63c40489d28003 0x1aec1bb805702e6 0x242c3608955108e 0x6352800080af))) (q (q (w 0x98c52482411385 0xc62072c06702ce 0x5ce1cd80c500ce 0x187c1e8828b1491) (w 0xb3c1c6418f8736 0x9760ed831d0782 0xe320b9c0eb02e5 0xb7c05642638482)) (q (w 0x15241cd806d02e6 0x22d4000832f01ce 0x1b6306842f0236 0xe6c69f85431329) (w 0x10bc08d8001065e 0x1b645a806d12d6 0x5ce5dd854d12d5 0xe9c08d854901d6)))))) (q (q (q (q (q (w 0x1ee2036c00300da 0x1b208dc257048e 0x1a9436f406d8d4a 0xc7412d406d80da) (w 0x10bc36f8001065e 0xa123c6a50006 0x1b7c12388b50276 0x1f3407e42478d4a)) (q (w 0x1a7c4d382471216 0x1a94423895500da 0xe040b6832881fb 0x14fc55e8ac70d9e) (w 0x154435683fb06be 0x384445a42478d76 0x1b7c4ca800b1c5a 0x20244ee82471216))) (q (q (w 0x17dc3ff89ef0992 0x269c07e89250aea 0x1b435280030d3e 0xc29f88470002) (w 0xd3c18440018d4a 0x2ac18b822080db 0x24f2055c445088e 0x24f40398001042a)) (q (w 0x82465040fd8002 0x449e8309048f 0x2494326889084af 0x24f412b88b50432) (w 0x3f607e890b0002 0x24f407e86e30155 0xd1449140ab8002 0x248a07ec445088e)))) (q (q (q (w 0x95e000893d04e6 0x113412dc33f0611 0x24f405580fd04ae 0xfdc0cf40ab8002) (w 0x32e06581ed03fa 0x2aa039c21500e5 0x11c48540ab8aaa 0x95e023893c833f)) (q (w 0x54a145c64d1d79 0xa2c2a28995106e 0xf2c49286bb061a 0x2ae000893d0156) (w 0x5de18881770159 0x6da145c0870f71 0x1faa046c299011a 0x262a167c2b9057a))) (q (q (w 0x2e541c042df8aa2 0x22d45cc87ed13de 0x15144ca86ad0746 0xfe410c892506be) (w 0x2ac1cb890b045e 0x412055c001127a 0xe941508105840e 0x21c40868001127a)) (q (w 0xe944c942e18156 0x2ac4388001127a 0xa8c193844c8623 0x81c59e87f90ea6) (w 0x18741d283790446 0x449e843b116a 0xc4402980ab10e2 0x265429f898a80a7))))) (q (q (q (q (w 0x242c09cc1390d4a 0x14e055887100a6 0x4e6055813910e1 0x2eec4b5854d0c19) (w 0x4e44858891116a 0xc341e5864d124a 0x21c410383a500a6 0x14e000893d0156)) (q (w 0x449e811b0121 0x265408881030f72 0x14c08a898b0a7e 0xc3417080ab10e2) (w 0x25ac5cc88b50876 0x449e84750a9a 0x21c402981151316 0xfdc15340918156))) (q (q (w 0x24941868ae7002a 0x14fc53d8ba7132a 0x449e86c113ea 0x15d408881030f72) (w 0x21c402981151316 0x242000c2e10156 0x18342a480010fde 0x10f42c540018576)) (q (w 0x14e2bd86d5045e 0x14c34e85491315 0x81c1a3896a80a7 0x14142a888710a9a) (w 0x14c3f585490123 0x20dc4b540538cce 0x8ba055ca6f0aa6 0xc2422441038612)))) (q (q (q (w 0x4e62bd82ea8237 0x1044485854908a9 0x434e898b116a 0xa9e34e898b09c2) (w 0xa9c0008ea311dd 0x67e0cf88b50c3a 0xb7a153c4830875 0x67c21d88710d3a)) (q (w 0xb5404887ea8577 0x199c15d80530906 0x14c368843a8123 0x8641ec4053833e) (w 0x21c42aa8090833f 0x87c2c5405380a6 0x1f4438809181d6 0x14c49e800111de))) (q (q (w 0xb5634e800c8577 0xb7e029893d0576 0x19842098bfb0cf9 0x1c5c49282ff06c6) (w 0x11543fa8e8f1216 0x18c5cc861d067a 0x3e428e8053127a 0xb8616f800111de)) (q (w 0x14fc4f7854b1329 0x17ec59a86050ec6 0x23bc07c8bcd1b8e 0x249a175c2df0002) (w 0xc7417f83eb0cde 0x21c41b182eb1216 0x24f400088ef00fa 0xb8617088b500a6))))))))) (q (q (q (q (q (q (q (q (w 0x2cd4302853f08f9 0x3e417089251d1e 0x199c00082df11de 0xb7e029893d05aa) (w 0x162a170c0eb0b15 0x27543c5843903a6 0x199c00088ef1b8e 0x24f416f83370826)) (q (w 0x242a15dc2bb00a6 0x166200ec2bb003a 0x33dc31e80550d7e 0x19f44b585090a1e) (w 0xe843308bbb0d06 0x22d411c82290442 0x27841fc83fd07fe 0x286c38b89b1141a))) (q (q (w 0x1fd407484c913ba 0x3a3c0e987ed0ff2 0x25544238a7d0d6a 0xcdc03e887100c6) (w 0x74492835905be 0xaec485800111de 0x249a02ac053127a 0x27543c589b107f2)) (q (w 0x22d45f9822306d6 0x15430e8b350c0a 0x24941ac82bb1216 0x24f403e8871003a) (w 0xb7c00088ef00a6 0x76029893d05aa 0x14e5f7820d0f11 0x5aa02ac25f0b15)))) (q (q (q (w 0x28043b185690992 0x192c07d89ff168a 0x14c0a6882501ba 0xfec03e86bb06b2) (w 0xcfc1a2817680a7 0x24f401882190892 0x1f0a06ec93d05a2 0x6cc0db816901d2)) (q (w 0xd6401883090106 0x269c00088ef0d76 0x22d207dc3f9003a 0x2554423829f0636) (w 0x744d3800111de 0x2d401b414d927a 0x97c07d403784be 0x374492814d1316))) (q (q (w 0x7ba07dc93d05a2 0x97c07d8449068a 0x374492814d1316 0x37649e803105a2) (w 0x22d41a5882f1755 0x242c04183150082 0xa4c017831d015a 0x744d38955108e)) (q (w 0x23bc03e887101d6 0xbe1fc80030002 0x269c4aa884700a5 0xc00088ef003a) (w 0x53609d88b481f7 0x21c44aa88470636 0x269c00088ef00fa 0x249407d890b003a))))) (q (q (q (q (w 0xa2a017c003005e 0x25c0d881b702f6 0x39fc08587b882d7 0x5dc167816a82ef) (w 0x5de0758097095e 0x23bc03e814d10e1 0x3ec485831b0002 0xc0178177124a)) (q (w 0x744d38955108e 0x23bc06e807d10e2 0x21c407580550002 0x447780dd00fa) (w 0x42408c87b88007 0x36544a3402f82d6 0xe846fa8a3c81bb 0x42612d844681f7))) (q (q (w 0x5364c585490005 0xbe0a686cb005d 0x5ae0fe81ed0141 0xc410c84af005e) (w 0xc0c3f54177927a 0x24f4018808d036e 0x1bfc0d9414d829a 0x28044ff85650ec6)) (q (w 0xc24041814d01d2 0x249435d835907f2 0x269c00088ef02ee 0x8bc49e8031003a) (w 0x5340fe8102829b 0x25c011414d927a 0x5de0fb81eb015a 0x282017c191005d)))) (q (q (q (w 0x25c01781f703d6 0x4477807d10e2 0x20240ec402f829a 0x57456380050866) (w 0x211c485805707f6 0x23bc00e89a712aa 0x4001800d0a3a 0x160178925029a)) (q (w 0x27d431d81e50f05 0x18743f789d114fa 0x22d45cc833d01ba 0x255442380050742) (w 0x1f4438800300c6 0x1aec00088ef029a 0x744d3802f124a 0x150469f8994805f))) (q (q (w 0x3405a8005005e 0x53403e88710006 0x5ca001c00111de 0x269c18a88b50752) (w 0x4477890b003a 0x1649e81f91316 0x22d436182af0875 0x2754402893d062a)) (q (w 0x269c00180e913be 0x1400088ef003a 0x1ff2002c98b1216 0x57c090802f841e) (w 0x15343b8896b00e2 0x3ac19788b5052e 0x269c0018955108e 0x4477890b003a)))))) (q (q (q (q (q (w 0x15e002842f1316 0x100c11086610535 0x211c19b89b107f2 0x1e2c00e89a712aa) (w 0x15c07489df13aa 0x23bc0018005001a 0x160a1890b0002 0x22d202ac1f900a9)) (q (w 0x744d38183021e 0xc02a800111de 0x1412f82e080ab 0x137c41b80a280af) (w 0x23bc0318955108e 0x147400e89a70002 0x15c2a089950143 0xc0028055127a))) (q (q (w 0x156168858a800b 0x1f449e805784be 0x21c436f800111de 0x1600288710aaa) (w 0x447781831169 0xe001801d134e 0xc002813b0dbd 0x90407d40a39316)) (q (w 0x3ee07580b50352 0x24f4051807d10e2 0x44778003008e 0x2c2a080a3800a) (w 0xc002807d10e2 0x53600088ef127a 0x534004855510e1 0xe00280a30006)))) (q (q (q (w 0x211c002c657128d 0x23bc00e89a712aa 0x28e45a80030002 0x269c00188470055) (w 0xae00088ef003a 0x57c110826f11d9 0xe0c534812107f2 0x3dc03886dd0422)) (q (w 0x2d4459a80e901da 0x275451086b513be 0x211c05287cd14de 0xa54001806312aa) (w 0x744d383570146 0x4477807d10e2 0x346c65c840c829b 0x1b94180880913ba))) (q (q (w 0x3b407b82290dd2 0x26544ef8b5103c6 0x29405089d51442 0xc4aa88470c9a) (w 0x23bc00e89a706ae 0xac4c5814d0002 0x112c16e83088057 0x3c443883a91472)) (q (w 0xc00088ef01d2 0x1ee2050c93d0146 0x1c401c804904fa 0xd241d48a39025a) (w 0x20dc17b4039927a 0x2cd4248803910e2 0xd5c0318c870bf6 0x2844ef89c70fde))))) (q (q (q (q (w 0xac49e80a30692 0xada01cc00111de 0x2554423864d166a 0xc00e89a700c6) (w 0x28601c800111de 0xc21d845f0315 0x24f4051801d0002 0xae48580390056)) (q (w 0xac438854508f9 0x211c32682b70922 0x269c001806312aa 0xe400088ef003a) (w 0x2a015c90b0142 0x25ac03e88710a86 0xac051800111de 0x240a988708073))) (q (q (w 0xac0518039127a 0x91412987b88073 0x1ee408981a88143 0x245405082b104b2) (w 0x1c4005853f1316 0x23bc03e88710742 0xe401580a30002 0x249418e838c8143)) (q (w 0xa0c5f9822301ea 0xe844aa884709be 0x1f4438800b0a7e 0x744d3800111de) (w 0xe401580a30142 0x2652015c02b04ae 0x211c3e680ab0a82 0xc00e89a712aa)))) (q (q (q (w 0x36449e890b0056 0x23bc49e807d10e2 0xe6051802b0002 0x154c1118e9f12d5) (w 0x24942e784fd0bf6 0x15c40318349079a 0xac2aa88710876 0x269c47780030146)) (q (w 0x21c40878001003a 0x744d380010aaa 0x601c80a30056 0x10e2001c2930159) (w 0x200ec9dd0f4e 0xe6451802b8096 0xde4098824b0fa9 0x2861cd80c50cb6))) (q (q (w 0x6dc01183510309 0x1aec2b289130147 0x1fbc4fa8c510d9a 0x191405088f9167a) (w 0xb0c08680010c2e 0x228c01c80eb11ba 0x1f7c24c81c68073 0x3ac486809f0aca)) (q (w 0x228c01c85e70002 0x402582da8073 0x8c1a880ac8143 0x20c2a68919014b) (w 0x159440281b713a6 0xb0c322890d013e 0x84c20183c48157 0x14ec1368271038a))))))) (q (q (q (q (q (q (w 0xa340568661015e 0x8c1a881910cfa 0x27bc4ee87530e2e 0x1fb43fc87f51232) (w 0x251447f8a05160a 0xde41cd854d1066 0x43416180ab0446 0x185c0a1862f0142)) (q (w 0x2860008645067a 0x15943ef84990d09 0xcf430b890d013e 0x1aac6b340ab8c8a) (w 0x239a076cebd018b 0x12c078c2b9057a 0x8c52440f58002 0xeac656816706a2))) (q (q (w 0x191419e837b160a 0x5ec3e7410f8002 0x3144e841138322 0x44c46d86bb1d7a) (w 0x6c4043810f11b2 0x185c07580f5036e 0x432280390096 0x3b417e40f5892a)) (q (w 0x5c435d88d901db 0x237c322809711b6 0x32b2087c04b103a 0x191419e8b050322) (w 0x1aec076412d8002 0x4b446c819111b6 0x3d408581010f9e 0x191402580ab021e)))) (q (q (q (w 0xe405084950002 0x37fc11040ed81d6 0x6dc2b286c50d22 0x2b40af80830242) (w 0x3ac01183511492 0xb9a07ac10d0586 0x1f4428886690172 0x1ae41a084c10f56)) (q (w 0x39e436284650d22 0x1a1433e8dfd198a 0x141c468833d0c8a 0x294c4fa87170d0a) (w 0x1fbc3fa89ef0ea6 0x281435687ed0ff2 0x1254322833d0c2e 0xaf448140b981d6))) (q (q (w 0xb0c1bc839b0572 0xb0c052410b821a 0x325c24c8b4c821f 0x42c0db8083021e) (w 0x88c1bc839b0172 0x3b408682c30156 0x3ac19e86450142 0x430b80390d82)) (q (w 0x2ae2a688a88143 0x27d43bf40b98142 0x1fbc2b986b71436 0x292c5d289d10ff2) (w 0x18c71e822d047e 0x183c40a88a5113a 0x1a3450781b681db 0x27d408785d90106))))) (q (q (q (q (w 0x28140c087ef14a6 0x42e161860f0d82 0x39c1bc818f0f49 0x35ec085889f0736) (w 0x342085c2c3021a 0x20c28a80f50856 0x27d438b83511492 0x1fd4011810f13de)) (q (w 0x1ab40c087ed0fde 0xde41cd889f140a 0x434161810b0446 0x1b04075860f01da) (w 0x405080b91036 0x2b7410b40a18072 0x11740d380b995fe 0x2840ce83050d4a))) (q (q (w 0x20245d840a18002 0x8c4198801d0f92 0x39c0728378803b 0x194c08f889f0736) (w 0x6e444e814b021a 0x198c23840e58002 0x100c4ee89f50e2e 0x1fe43f787f50baa)) (q (w 0x227c50286ad02fa 0x39411183790736 0x3ac19b854d1152 0x43440a88a50ca6) (w 0x740dc889d0296 0x50c01c80a10c1e 0x7444e83890002 0xe4050860f0372)))) (q (q (q (w 0x162a01cc1430002 0xe4050c0eb04ee 0x39619e879e8073 0x75c28386610025) (w 0x2ad41c44013800e 0xe401588dd01cf 0xe442f867f1282 0x185c20586b48057)) (q (w 0xae415e800e81db 0x38c08b8956801f 0x3c0c881b3036e 0x2174087808303fe) (w 0x3b43f789f513a6 0x191402588590586 0x14742a884d10e26 0x38e3528858801f))) (q (q (w 0x12c15440ed8096 0x3c0ce80ed0d4a 0x392076c0010072 0x185c031823500fa) (w 0x42e268887481eb 0x3b407a8a3111e5 0xac007819d0d3a 0x118a007c0010072)) (q (w 0x1fbc1f98a1b14a6 0x2bdc430880d0ff2 0x18c11a807d0d6a 0x54415140ed8c2e) (w 0x24fc3c4874d10e6 0xcc430b8231003a 0x3d603e82a8803b 0x15440ce812d8d4a)))))) (q (q (q (q (q (w 0x4007801d0216 0x2272007c02b0072 0x215403e829d0d4a 0xe400788a3003b) (w 0x24b44148004801f 0x1d24117402b91ba 0xc9401cc1d70b16 0x536015807d9282)) (q (w 0x534268855105c9 0x8ba015c02b1282 0x1c0c38a80230006 0xba42f389311226) (w 0xac30b890d0a9a 0x67400785750002 0xa2401d80a68007 0x38b459788fd043a))) (q (q (w 0x23e41cd8b0f1a7e 0xe007802b0006 0xc01dc53f1271 0x3c01586a5033a) (w 0x29e22e81a68007 0x3c015800301cd 0x25405d81a08007 0x16e38087d100b6)) (q (w 0xac001869f1281 0x14fc4754003801e 0x175c187815a8057 0x1d4c3e28bef1c0e) (w 0x20244028a2913ba 0x7740ea86870d12 0x1445d286cd1696 0x185c2a6833d0c8a)))) (q (q (q (w 0x1c5c00940518aea 0xc8c21888ed0f1a 0xcf40eb822f07f2 0x42a009c0030002) (w 0x674009855100a2 0x146001800f0002 0x236441088fb0035 0x15dc3288ba48037)) (q (w 0x75420189348177 0x12c02c40e78d5a 0x53407a810a829b 0x14400080130d4a) (w 0x98442e40038006 0x2422028c40b0027 0x128207ac815114a 0x53635588a50a86))) (q (q (w 0x1c3c044835d190d 0x8b411f89bb0b3a 0x2ec3f786e713ea 0x53445840898d6a) (w 0x3c07a889f15ba 0x3d600080031146 0x1ad43fc820f0e0d 0x183c34f889d00c6)) (q (w 0x229400780f51172 0x400188a3102a 0xe00188a3003a 0x2ad407582c70361) (w 0x244c04b819100d2 0x292c3f789f513a6 0x1b0446e828500c6 0x2eea007c645033a))))) (q (q (q (q (w 0xa54075810d1466 0x24c40078ab5003b 0x67400180010a9a 0x14fc0fd80c8801f) (w 0x153455a892d052a 0x67400780030002 0x1aac35680c8801f 0x4053830480d3)) (q (w 0x3260078063014f 0x7fc3ea8119036d 0xf0c056817b0106 0x97c1f5831d06a2) (w 0x349207ac191012e 0x69c5d28933045a 0xd5c00885571c7a 0x274c48980f511f2))) (q (q (w 0x1fe43f78a1b13ea 0x20a4322860f1496 0x217c46e80630a3a 0x3c46e80010192) (w 0x32613f82628023 0x207ac0630111 0x4446e88290cbe 0x44352800e8023)) (q (w 0x67455a807d001f 0x3e00789410d3a 0x24c400e833911b9 0x1282008c0010a9a) (w 0x24b400080110a9a 0xc14a8069001e 0x7634f88dc8023 0x17cc4f7854b1271)))) (q (q (q (w 0x3bc02787630a7e 0x10a40e78976809f 0x75c11783230392 0x24c4027801c80fb) (w 0x250432480910a9a 0xc00780010022 0x2a008c8f9033a 0x460018011050e)) (q (w 0xafc0dd8917062d 0x17cc216848d0f76 0x2764165401d80e2 0x8bc28283230392) (w 0xba027c03903ae 0xd5c505876313de 0x24e429a812111ba 0xbc3528010805f))) (q (q (w 0xbe00088f9001e 0x23a048c9310a86 0x11ac5a781af0186 0x2d41828d7102be) (w 0x23e038825f01d6 0x20ac6cd88290cbd 0x244017852d011e 0x44001800f0002)) (q (w 0x6a4120822e805f 0xc008802f02ae 0x217c2a8819c8023 0x6e441540118022) (w 0x2504008802f8c1e 0x4434e8001001e 0x4610e8ab0801f 0x23e414865f11b9)))))))) (q (q (q (q (q (w 0xbf445b8d030625 0x27bc0228e0b198e 0x27d43fc8a1b0fda 0x292c3f78a531bfa) (w 0x2eaa048c6450c1e 0x66c05680830a2a 0x25c07583510046 0x2f7c048802a8047)) (q (w 0xe9c16183868187 0x15cc18940ef84a2 0x331c5d289d11a06 0x382c3f78a531bfa) (w 0x46635a87f91436 0x30a052c0970149 0x183c5e540c381de 0x2f7c0618575029b))) (q (q (w 0x15d45ef814c8187 0x11dc0ca806082a3 0x30c1a940619252 0x183c32281188187) (w 0x67409d80c28233 0x7fc1a582008187 0xc1c25d410f821e 0xb4a061c0c302af)) (q (w 0x56e13c80a50336 0x162c10b85650299 0x720aec0eb01de 0x29bc10b801d874e) (w 0x28142c288ff1496 0x15d43668805144a 0x2f1c296800b02ba 0x30c0ce854d0c8a)))) (q (q (q (w 0x1c5410d806082bb 0xe9c2a6896f00e2 0x28416b88f304a2 0x28143f687f913de) (w 0x243c4ac884b071e 0x6740ae852d0016 0x4001800f0186 0x4fc087885c80c3)) (q (w 0x244484824f10b2 0x2034430810b0c1e 0x6742a8885b0d5a 0x203408c88588123) (w 0x121c0df40a18aa2 0x175c133845d0bda 0x1f2c3e282b50b76 0x1ffc402806f0b5a))) (q (q (w 0x183c2ba86cd027e 0x102c05083990c8a 0x6ca087c5510216 0x68c0c882bd0312) (w 0x45c083865d0fc6 0x38404185c905f6 0x66c056810f0586 0x9441cc80110192)) (q (w 0x244205810b0142 0x154400080030186 0x186030800f033a 0x2852048c1db06f1) (w 0x4345dd80a18a9a 0x53c1d3815101d6 0xc000813b017e 0x41e05f814e8187))))) (q (q (q (w 0x2eea061c0c306a5 0x1ea2087c0eb021a 0x17b421a8dcb03aa 0x82c110848707f2) (w 0x175c69484650cc2 0x1f2c4ee87c50e2e 0x1ffc4048805100e 0xcdc2fe8ba71696)) (q (w 0x15d400085bb0ca6 0x14b40058106822f 0x246408680908233 0x47c12789090446) (w 0x183c47f8833128a 0x7435481168123 0x20145128a051bb2 0x1c40878575174e))) (q (q (w 0x2f1c296800b0122 0x30c08c83a70ca6 0x4007854d0006 0x32e468d81648123) (w 0x294c38b810f003a 0x1fd41d38df313ba 0x28140a787f90fde 0x15344b780bf0c1e)) (w 0x2441c7884b121e 0x30c296800b178e 0x67400780030002 0x2460ab801d80c2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1867876),(1,125357211844704),(2,4611983285142604193798),(3,13959954528),(4,106115154387097),(5,100616656592982),(6,14227873857),(7,125357211254848),(8,118209849516191),(9,6862873411290709925912),(10,981888085410471980),(11,114861087508177387602542660),(12,116561655562312),(13,933461802387360064919210106909),(14,9298185950425773187168),(15,14228562004),(16,869294244153262124),(17,60755422279111139509239836),(18,454909745544142889),(20,76167934828761751721713688),(21,117659824463924),(23,7859177735254979379245),(24,106115556016156),(25,547231461749161824470487310380),(26,6936696432327499284508),(27,564565040593572278542518714396),(28,14765203552),(29,117660629770304),(30,6789163011584847650912),(32,31434506572966152534138886),(33,8707709972439318437932),(34,170436516552711),(35,1581239),(36,828750302635253896),(37,68726255165481),(38,13577299091388744728593),(39,76471937653048174372397152),(40,837753101964058648),(41,170157800757738334887011842763388350595078),(42,120959231852572),(43,117110941155356),(44,12080840756),(45,533623898010600328759268636039325555957764),(46,837725059920863261),(48,9298185950425772720172),(49,974901),(51,7416419867933874888732),(52,864775249081139240),(53,869299742785609865),(54,106115691323561),(57,106115490046133),(58,10478746006902391676948),(59,13758627936),(62,60755606823130118472671385),(63,63140865351077167243674691114094403588),(64,113947899889531026663727156),(65,79724055724060),(66,6752319071829623316532),(67,77524495597596),(68,309520676970401367466826768390),(69,517282369375209154762526394024337176920070),(70,64382863906313925277614108),(71,7084360440963649765405),(72,9298185951526627311712),(73,30529029805961730265759748),(75,103916398542876),(76,1556591),(77,114362162487392),(78,110513871790176),(79,1896084169378045988),(80,14362935381),(81,66497856896837420581224476),(82,102814001233948),(83,68916630720128733611294748),(84,63144820480372211274722460208317407238),(85,109962437763112),(86,11678236816),(88,32039855012065095822385156),(89,20771378097804237154147269260521734150),(90,117108257234972),(92,12080849015),(93,4612217500364800892957),(94,7859195765048262533213),(95,6778429485),(96,64684320570949837614424209),(98,55314997764351990956621876),(99,1135028616427438176),(100,101167352111273),(101,7121289990349183615004),(102,14765138016),(108,100616656592993),(110,35738289086505),(111,124824616366432827151122451),(112,95668316930076),(113,117108189331480),(114,292185284884727343905153187864),(115,468410099065675805),(117,88520954478620),(118,45942907765996904352391196),(119,815244451554623516),(120,995394480138256412),(121,4237577169921814807869888438995100078902067206),(122,37782769240624343101448198),(125,7859137227051078778908),(126,7121298999747529146412),(128,84122639949852),(129,1581200),(130,7121289990347171201120),(131,9298023804345707700269),(132,7121289990348781912108),(133,83571205996568),(134,99516071190556),(137,56523923592980962855976988),(139,23021193346523975868702424820669254090650221387805),(141,869298093987987600),(142,4612068860683155218438),(145,869297544768987180),(146,170152150909944602714554302090080684130308),(147,3210012722242485723161),(150,14294720537),(151,102816686727318),(153,8449509606301105332326),(155,15973490871),(156,1139531115201241184),(157,100616656592981),(158,14429905043),(159,116561655562325),(160,4706016735560283299002106809991264),(162,574464933872088021575065084006),(163,9297717515585212448808),(164,13577880057941779554377),(165,103915996905512),(166,68727396409436),(167,9298023804345707298861),(169,1638425),(170,10738204765),(172,1711436583582146589),(173,60755533040649171152240668),(177,1022594088682796674079168831526),(181,7121289991996974661660),(183,2150123604822501335320604474130436),(186,9298023796643555967004),(187,842261651272335388),(188,120407194820636),(189,102814740275228),(190,454899300653522989),(191,120409073868828),(193,68723033874473),(195,309520677117961823002120642610),(198,100062068129845),(200,102815276302364),(201,864783494277496885),(203,85838345315541998721253396),(205,97318121750572),(206,14228652116),(207,986394433884217372),(209,119860458881048),(210,995364242830393397),(211,68727396409412),(212,6752292050231859773536),(213,121508719665180),(214,233653469511760),(216,8117414157133414563868),(218,106115422937269),(219,8117414157133011845148),(220,563007134804385837),(225,123615764234714201433718788),(230,7858875990231654785077),(232,53198639584143957704482860),(235,238),(240,680125461510414389),(244,237703832053155936910694285318),(246,106113677910044),(247,120957956784156),(248,564556274995850791849297125479),(249,117661972045908),(250,106113677910112),(252,106113677860892),(254,106113677795356),(255,88520417607708),(256,497705094764506066768378560540),(258,1657385143259996201),(259,106113677860960),(260,106113677795424),(262,1032479774832113866773736267782),(266,12953575607),(267,12215287927),(268,12953575611),(269,1532048),(271,139103052759068),(272,1949886),(275,13134568226422339739683),(279,190),(289,8449577170191120539750),(291,7121289990348244918368),(294,56631627259949),(295,37782769082997806790533126),(298,125905424130092),(302,6899911046516269490204),(303,121510329843740),(306,176616994671336776666936687901183828524805379934486556),(309,1814552551650929006536694997817559473934467972803221045252),(311,16040452198),(313,12953575599),(314,12953575583),(315,121504357154844),(317,7121289985950198472732),(320,96218610196582),(327,58337607614451870141317223),(328,117661972824128),(331,126035128763685774618370054),(332,121510330736668),(336,106115557138460),(338,119860996178120),(339,1139516819939467308),(341,139101174472732),(342,117659958681654),(345,563006585048694843),(347,20771581025899024403402075678529789958),(348,121510732496924),(350,121509792972828),(352,139100904849436),(356,64986551989824697419333728),(358,103),(360,106113677393948),(362,16979337281),(363,1072086601833347569394869575686),(364,14363033625),(365,109963243069492),(369,138552760303721),(370,16980115540),(372,4612154439521838489629),(374,911196109353060856164862754920),(375,130304007315500),(376,1657429123725590608),(377,19042721724462630468452358),(378,435612606985325750195599801331971679977478),(380,869296443176157224),(382,68727664984165),(383,15973441719),(385,121510733455388),(388,12953575568),(389,7121271974300937355292),(390,106115557138476),(395,131403519107230),(398,12819325111),(399,14228652129),(400,69218936178212807294337126),(406,138551887888469),(410,930991664817306621675823734881),(412,68726255165485),(413,1878069769794920477),(415,106114751537196),(417,138552693194849),(420,106114751733804),(421,97318121644076),(426,16912449641),(429,869297543762354220),(432,138551887888481),(433,139100906020908),(434,119988322832710093093519364),(436,66497856775236381344890908),(440,837725059585220637),(442,933517410318636615655835959342),(446,9297996782744185086015),(447,138552760303668),(450,13134644785965663854597),(453,14020912673430140526628),(456,138552693817468),(458,1657429123725590576),(474,1873601905839374384),(476,1783483732595408962),(478,94905178111042243969409047),(486,106115557187628),(492,986392784616775708),(505,933438225419107352476486238214),(506,7121285486197787639852),(507,106114751643692),(514,11437512782895236112425),(516,65893984305373307787018284),(517,10201522200),(520,1139516820878991404),(525,842274297670394025),(526,309520675568286682230196248582),(534,7933005268139209949286),(551,89070240825411),(557,15973490875),(559,1581243),(560,64380908375745644525223960),(564,11953868503918762827780),(572,110511657197664),(593,4353886517740014247977),(594,7121298999196162334761),(599,855787295844098092),(600,98966247743540),(606,7221003337553774560498457678463020),(607,1837526928123854914),(608,1769972933713297474),(612,3383611),(613,112710814679172),(616,139098422247448),(617,89070240825351),(619,1044961021389742124),(621,911225422741639634535168999440),(622,968373982288478262),(629,93699684025400797314867253),(635,11364032074464669016093),(639,973128469113632278444939690020),(640,114912656949392),(641,900808995714924616),(642,139103053652064),(646,31434506572964503266697222),(648,12396644407632368042000),(650,114912455172192),(653,1825629815405912092242252031639556),(677,93700311277768389920481333),(687,6641589058989466239028),(701,139103053766752),(703,120960239009888),(708,14228324449),(709,14765260896),(710,1612349146651205702),(716,262470491963644309505084358662),(721,4612172441275964211226),(723,905307094830989336),(726,60755311661705892692369510),(727,37782769240638636752740393),(729,990906280184062048),(738,68629448161616872110954949991909859334),(743,4612217500364532310045),(744,12147949665),(745,128108474212454),(749,195728371114020),(750,113949376025397332955013156),(761,128106594902118),(762,128108473950310),(772,7707625161601091249870353375412230),(780,119997251088368065889673222),(787,1031442525658071142),(790,8707894634869057962028),(793,8449433037409784758374),(796,1603340298196131876),(800,13134563722822712401961),(807,842266049990410284),(815,563005482315522054),(818,995415928467324956),(820,1648378493627318318),(824,14611532742962621194306),(828,139101173710873),(844,15532708014095745040434),(882,14499438098204019703812),(886,309054435489309510021877967085213273018297121681571846),(889,116560447602742),(892,3481897),(893,11400650838089163898900),(899,1072086601833347573243160272902),(905,138552693424252),(906,110511187435616),(907,3481969),(908,1703885825068828578298268649308164),(909,3252501),(911,963863239258193974),(915,124826203092707527279206455),(917,20737605733),(919,3514653),(920,3547421),(921,76168304069934186304077908),(925,29016544167688114276597769),(928,4612235513113841311780),(933,262470491963644311155090112518),(937,3547433),(938,1441187618577834029),(940,3350827),(957,10738204753),(967,208915598368813),(970,3252549),(974,3514697),(987,855785096552456355),(990,963859390498111574),(994,3449189),(997,3383655),(999,810737003167514676),(1008,819744202422255670),(1011,1134996176338190460),(1017,119860996178004),(1022,1396149973036736534),(1035,968384433085423718),(1037,1026913082406707240),(1045,117110873784372),(1051,14430052454),(1056,1071982616738316390),(1058,107603142170822826023886889),(1096,563009331009085481),(1107,13423018081),(1110,119860459012136),(1115,208915598581837),(1138,563006585048506404),(1139,119860459110452),(1142,95668317397088),(1144,7416487432919978786868),(1156,37782658402533364264574982),(1158,563005484932866084),(1163,118210788843673),(1169,106114550341728),(1183,15385147564608570368041),(1187,25233367081),(1201,109963377287222),(1206,7379553414028603498597),(1209,116561655111764),(1216,138553096503420),(1232,1891643242383736880),(1237,1135017615338291286),(1244,1603340847884836900),(1245,208915598630941),(1246,116559507628072),(1251,3416373),(1256,563017031550337128),(1257,208915598770235),(1258,3449141),(1262,3547457),(1263,169328482099220),(1264,169328750534692),(1267,4612172464368526991396),(1268,563017030879215719),(1271,3383607),(1274,3416445),(1279,169328750534676),(1280,563000534916046868),(1281,1387164214124494889),(1282,25233760311),(1293,3547445),(1294,954846687443263509),(1300,4612235518062315241520),(1304,12147720276),(1316,905319193217540233),(1317,25233899621),(1319,1711436585125978141),(1321,3416421),(1322,106114751733918),(1324,37783433323401100503883788),(1332,1396149973036736550),(1334,8560194562796574277764),(1342,531481934996832288),(1348,468404601373360148),(1349,175928370536465),(1369,14362542165),(1377,208915598639155),(1388,13577744959298806849577),(1395,14429708441),(1401,869298094726373530),(1406,114861087508179586827198500),(1407,14362771575),(1427,968378385838825625),(1429,175926222856224),(1430,121510330073116),(1432,11363649243207575085076),(1433,32644797613767974040444964),(1436,81920596025394),(1443,57178296066084),(1445,4612172464367923232816),(1453,109964048375872),(1474,1711436584387567645),(1484,25233899561),(1491,208915598639149),(1498,6678482553739794333720),(1500,60755311598652749063069798),(1501,7416419872882147139732),(1507,14429659283),(1510,57178296066068),(1511,231453976010793),(1515,8412471985915394564120),(1519,14362787959),(1526,64986515123349348248256564),(1527,175926223028265),(1547,6004321182859828938082193601011720),(1557,1441205211435089949),(1566,1711436584656003117),(1582,13134568228071808999492),(1583,96725650673923516201844767),(1598,563017030543646756),(1601,463926290647719977),(1603,57178161823764),(1611,1135009372893569078),(1620,1387164214258737193),(1627,25502392427),(1628,175926222970927),(1633,1711436585126092892),(1641,1441205211434917905),(1642,1603350193599184932),(1647,208915598680155),(1648,1711436585126076507),(1658,25233776681),(1659,237708969987889299084955287558),(1663,1139532215987372060),(1666,107605761608481292780216356),(1669,1387164214527172649),(1674,828749752879448200),(1677,175926222757905),(1680,229256563884124),(1700,869299193969320086),(1701,119988322805682997972582406),(1703,1711436584656314445),(1715,55314997764342644034043956),(1716,119860459274312),(1721,15385579921718139854884),(1723,109962437926952),(1725,59380540940324),(1734,138548666663009),(1762,139100435169332),(1763,1387155418165714973),(1769,206716105695273),(1776,208915598630997),(1788,13577366645383625023529),(1795,162738995732487),(1797,169330495365139),(1798,99517077291048),(1809,851283137400242204),(1816,3456863261245388522103767670001652303042691088),(1829,102266795630643),(1832,117656066375732),(1852,1711436585059000412),(1863,57178564501524),(1865,1711436584387452957),(1871,70125113998057619821199513),(1873,468404601373433897),(1887,563014831855960123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1ab40a68523034d 0x30e2a8810b10b6 0x8ac34c83650f59 0x1194233851f0a22) (w 0xacc5a5880518fa 0x21742b28c3d0d76 0x2184070825d0afe 0x42c2a68653101a)) (q (w 0x16ec2ff85510816 0x16b40378117066e 0x2ed405680af0a2a 0xe6409e80c90022) (w 0x6404880c30816 0xa408588590a9a 0xc0008061003a 0x46007819d0aa2))) (q (q (w 0x12bc043817b0f79 0xfe449081b70362 0xb04075821f01d2 0x371c5e680410a1a) (w 0x15442688907129a 0x27bc02287f91436 0x14fc5ef86b50fda 0x1b0472840198c1e)) (q (w 0x674008801d8a7e 0x3c0ce80110032 0x23ec38340198002 0x1ad45e687f91042) (w 0xa6307806301f2 0x1a7c00a80430f9d 0x2f1c027850106c6 0x1c01c85050af6)))) (q (q (q (w 0x75c117832311da 0x121c2c688f0802b 0x2b403e8917074e 0x18dc00a87150436) (w 0x1fd43e587170cf6 0x1984296860f0fda 0xc8c47680070a0e 0x371200ac1d7045e)) (q (w 0x87c0148015140a 0x64117803907f2 0x40ce855109a2 0x4ec0018011001e) (w 0x440ce855109a2 0x2fc00e40158006 0x440008015033a 0xfe40be8dc48033))) (q (q (w 0x64296800b045e 0x442688015017e 0xc000819d0aa2 0x7fc0db4011801e) (w 0x1ab40538010802b 0x435681cc8033 0x2074484401d8022 0x64000801d11be)) (q (w 0x25c01b4019801e 0x1041fc837d02b6 0x4400180eb05c6 0x3c4ac884b06f6) (w 0x281416b87f8803b 0x2564479801d0053 0x3c00080191096 0x661bd8001020e))))) (q (q (q (q (w 0x14aa00ec6a50021 0x117434885651672 0x183c0d382fd029a 0x10e0088001006f) (w 0x4bc0d481310e65 0x1edc17a89290836 0x286c3838d1b07f2 0x183c35a87f913ba)) (q (w 0x3ec1d089591096 0x428e8043121e 0x642af80110172 0xe0078003003a) (w 0x25c05280830029 0x5612f885d08c2 0x197c00a83b300a1 0x21d405f80e3101a))) (q (q (w 0x38c00080110006 0x3a001c0110006 0x1a740018011025a 0xe7c06540038022) (w 0x4602b8002801f 0xa8408683a50209 0x66023889e802b 0x1ca00ec047121d)) (q (w 0x15940f74043861a 0x2e643f782731a42 0xe52027c6450d5a 0x1c5c0278449064e) (w 0x1ab45cc86450fea 0x13e30b803105a2 0x152028c27303dd 0x13c457889d034a)))) (q (q (q (w 0xc0088001085e 0x4e1d280128023 0x1ab413a83f70616 0x4c07e404f88be) (w 0x117c01886ad009e 0x4600180010022 0x4e40a865f1139 0x1a12027c37111b5)) (q (w 0xeb410384a50ef6 0x13c10c83cd01fa 0x1fd44fa871713a6 0x1ab45cc86450fde) (w 0xc000861706f6 0x4400080130022 0x1aec35682fc8023 0x4422f802110ba))) (q (q (w 0x142008c0030002 0x4e001822f04ee 0x3dc2d9807501a1 0x9ac0f485151492) (w 0x150c095812912de 0x9a409085351332 0x1be42028a690ffa 0x1dac3b489ef0e5e)) (q (w 0x13dc1fb80af0ec6 0x9d418482731252 0x1ab421783f90432 0x81c30b89591096) (w 0x42c01088f3046a 0x146063858a809f 0x22e4009804f045d 0x4600180010022)))))) (q (q (q (q (q (w 0x194c00a889111b5 0x185c00182190372 0x224442e40138002 0x432982190026) (w 0x5542d740138006 0x2b642d9404f8c2e 0x243404f85650fbe 0x400182310c2e)) (q (w 0x19041c2805a80af 0x1d4c52984ff0546 0x1fe43f785690fbe 0x194c5cc890d013e) (w 0xc9c59982310c2e 0x153442c82a10892 0x194c356886b009e 0x13e43082d10462))) (q (q (w 0x15c027818301c5 0x400880030026 0x8c42ba890c8027 0x4435680130946) (w 0xce444e40138002 0xc240678006809f 0xe940a58447089a 0x4c42a8207009e)) (q (w 0x4e00880030002 0x263c196853f1355 0x22e400080111906 0xc10380510026) (w 0xbf2008c0130216 0x85464b8013842e 0x11c46c404f8432 0x28a2010c0210096)))) (q (q (q (w 0x2025c6bb0132 0x2682010c0030042 0xc9c1108645013e 0xc422440518c2e) (w 0x14432f805785a2 0x8540218859046a 0x4010880d10b6 0x3522010c0110006)) (q (w 0xe7c22583f7026a 0x42c4878207042a 0x4400180190042 0x4e10a80128043) (w 0x1e403d816f0b45 0x296434a85bd0b7e 0x4c00a83330e82 0x23dc64b882111f6))) (q (q (w 0xc1fc8219042a 0x8411886530022 0x24fc1da40138002 0x4c30b86530666) (w 0xc00c80210002 0x12c42e40138022 0x60c1998859036a 0x216c10a86170ca6)) (q (w 0xc000801310aa 0x4400e80210022 0x2740a940118006 0xc11783090027) (w 0xea406040118022 0xc5a00cc209002b 0x76223844503ea 0x8616481ab03dd))))) (q (q (q (q (w 0x141c36681ad100d 0x191406680070aca 0xc2410480010c1e 0x17446d40078006) (w 0x1e003822e8087 0xea4025c01310e9 0xc18480070022 0x155c23c896e80a3)) (q (w 0xd2402b405b90ea 0x146028822e80af 0x9cc02d80210029 0x8618482470412) (w 0x266409380190215 0x78401e4019921e 0x23cc00c804b0592 0xc2413983f9121e))) (q (q (w 0x4400380510042 0x1a941c840118006 0xc24008804b0e2a 0x11c1178003000e) (w 0x183c00040078006 0x4e403b82a48023 0x1a7422083090e2a 0xeb200cc0070006)) (q (w 0x8bc00380190d3e 0x134200cc003008e 0xc00c83a90cf2 0x26c0014019800e) (w 0x82400c844d019e 0x882010c0030612 0x640018021003a 0x7629f88b08033)))) (q (q (q (w 0x4c26886d30071 0x1c00180190612 0x1e2a48003845e 0x3d44154013833a) (w 0x430b892d1052 0xc0ba89411146 0x22c3f040198026 0x59c02f84d3089e)) (q (w 0x2bc041803502f6 0x27d43fc89dd014a 0x1fbc49f80970322 0x2d430b82170d6a) (w 0x39c2008e308043 0x334c4dd8ac31406 0x6c6158e790176 0x27743f689ef0ae2))) (q (q (w 0x1fbc4fa87f91436 0x6e30b82170d6a 0x1fbc49f81770041 0x6c30b82170d6a) (w 0x236468588f68043 0x32a404088da806b 0xd63fc8a1b006a 0xd401080ed10b1)) (q (w 0x85c1d586b50036 0x70a00dc51d0c2e 0xb422884bf0ae2 0x341466f835d1586) (w 0x294c4fa8a0306e6 0x1fbc31f86511436 0x8d435a89e70ff2 0x239a010c61700c6))))))) (q (q (q (q (q (q (w 0x5dc1e1808d02fe 0xd605a831d1c46 0x23942a085531acd 0x31435a40398462) (w 0x1fa01eccf50aa6 0x7040cb8199004e 0x334c6a7832b0b32 0x30ac4dd8e790872)) (q (w 0x236a013c57103be 0x27d401380350152 0x1fe43f789dd0e62 0x237c40e8039007a) (w 0x428e86170042 0x8442c40278006 0xc000801b004e 0x1a9400c80130a3a))) (q (q (w 0x154c1f9401b8026 0x18c11a86171ba6 0x1474001800111e6 0x4c00d86a51096) (w 0x5dc04688ac8037 0x35c3764021816a 0x2a2c1b6871901b6 0x13244ee8a1b18be)) (q (w 0x1aec4e987ff1012 0x82013c06306b2 0x8b40134021812e 0x3ca013c9e7047e) (w 0x15bc20189dd13ea 0x1fe43f786b90d6e 0x292c17e814d0082 0x205401ac0630c1e)))) (q (q (q (w 0xe644e889f114a 0xc7404b83d90041 0x19c42e289d28043 0x286c4fa803d93c2) (w 0xcd43f687f90fde 0x22942a986bb1152 0x1772025c063102a 0x25b419a87ef1ae6)) (q (w 0x8411d86530372 0xe402588a1063a 0x222010c89d00c6 0x227403180210022) (w 0x215440a88a50026 0xc00d88b90002 0x4e00986a50032 0x4c00cc5550005))) (q (q (w 0x6e0bb80a28027 0x86001854905c9 0x330c25e40138026 0x20c2b283030812) (w 0x29400d808d0696 0x274c489809702ee 0x292c3f78a5313ea 0x1914307829500d2)) (q (w 0x2504047885f016a 0xf201cc549033a 0x1a9401c403d8d76 0x4c00c8549033a) (w 0x6a01cc0030002 0x32025c097016a 0x239a01bc063006e 0x236c02582990606))))) (q (q (q (q (w 0x237c40e855f049e 0x137438f404b81de 0x1aa435586ad0016 0x154c0258571029a) (w 0x2e01b860f063e 0x52417f40378b12 0x216c42e87170162 0x1fd435c86b70ade)) (q (w 0x53401a8027047e 0x279c35a81a713a2 0x183c322806301ea 0x1474071880d10c2) (w 0x4c000800b006e 0xe2005c0390006 0x25ba013c003001a 0x1942a9803f08e6))) (q (q (w 0x64406987e7010e 0x8fc11689290e32 0x2d1c5e6850d0446 0x212c07780b511e6) (w 0x183c28e887512b2 0xd4014837e806b 0x243a014c9591096 0x9c43a802901b2)) (q (w 0x4c00180010016 0x8400185550072 0x860bc81b08017 0x25042a4802f0339) (w 0x2140a740278002 0xbe352831e8053 0x4c01380bf0052 0x4e001800b0002)))) (q (q (q (w 0x4c05f85d100b1 0xb54000800b0006 0xbc46e40138006 0x150449c4027849a) (w 0xc0008027106e 0x24c2005c0130016 0xc009800b0aa6 0x111c036827a8017)) (q (w 0x4e0fc83a90556 0x23a2013c0b51775 0xbe12680298a92 0x9c017810d02cd) (w 0x9e03883a903f2 0x9342a4869d11d1 0x52017c0010006 0x146a00ac0090406))) (q (q (w 0x1c9c0c385a302da 0xfe410c804306be 0x26e4115823d045e 0x20142a485410f8a) (w 0xbc4798e930ffe 0x16ec40e88df11b2 0x192400580270012 0x4001824d0d52)) (q (w 0x7e2a4801e804f 0x9c3528003004e 0xbe1558446804f 0x227401ac2311af5) (w 0x9c0008649049a 0xe62a48e0c806f 0xd401380370006 0x238a013c0010c92)))))) (q (q (q (q (q (w 0xc12680358aa6 0x259201bc001004e 0x9c00185490d4a 0x9e0018553006e) (w 0x4013824d00b1 0x11340fe8308806f 0x174401b403f888a 0x40a013c003004e)) (q (w 0xba00ac837002a 0x512017c30903da 0x17cc5dd8d1514aa 0xbb422d403780e2) (w 0x14605f80008097 0x24343ef85a51bf1 0x16e30b8231179e 0x22742a9801511c5))) (q (q (w 0x9c005800300b2 0x1524012401580a2 0x814330813711b2 0x543248bcf0fbe) (w 0x144000800b0006 0x962a48a30802b 0x454088842d130d 0x25ca01bc3a3006e)) (q (w 0x15042a480370d4a 0x2c01380150006 0x15042aa85a6806f 0x9c0018037114e) (w 0x9e00180150072 0x16c00180250029 0x560008003004e 0x2c00180131379)))) (q (q (q (w 0x992009c0030b12 0x9d418483f70106 0x5400580310432 0x9e0c688d8804b) (w 0x6dc04182ef0235 0x3a467f80310daa 0x1c47489051662 0x85c52587f91436)) (q (w 0x5400081f90822 0xfda01bc0130016 0xc401f833f005e 0xbc02383ac805f) (w 0x2c0098295006e 0xd2413d4013802a 0xc4007402f8062 0xc0098342801f))) (q (q (w 0xa9c4de80028027 0xdc201bc00b002a 0xdc005803988be 0x4c00180290002) (w 0xc1a180030b12 0x260401083f68027 0x7e40468449165a 0x92010c0b50062)) (q (w 0x1c64332802d108a 0x20c13480d5036e 0xfe41848a690ffa 0x1fbc4f78a530042) (w 0x243c5258a890fda 0x2564425851d001e 0x7e40a1803100c6 0xbc45c82350c2e))))) (q (q (q (q (w 0x23cc0058015016a 0x363400080130d3a 0x3e009869d0006 0x48c494872b13c1) (w 0x5445c83a900c6 0x1a74479800b0002 0x3a40b140218026 0x99c5258bcd0fda)) (q (w 0xd840318071056a 0x2448783490bfe 0x22e443a83a90446 0x17cc74f402591e6) (w 0x21d41a4802506c2 0x21d401082231172 0x4c34e80010006 0x6600c800b002a))) (q (q (w 0xfd2010c03911e5 0x8400c4025851e 0x4009869d001e 0x7e4084400f8016) (w 0x1a941a14013807e 0x3e007869f0006 0x4c01f834910a9 0xc402540198062)) (q (w 0x206c4e988a10432 0x1fbc3fa89f50e2e 0xbe40fc80630d6a 0x3c00a800b0752) (w 0x3a44ff84608043 0xe6018816a806f 0xfe018819f0345 0x12e1e1817f0345)))) (q (q (q (w 0x217401c808d007d 0x286c4fa8037007a 0x1ad43f687f90fde 0x2164430880d00c6) (w 0x4008802110d6 0x2c00a80070062 0x110a003c003001e 0x8601882190072)) (q (w 0x5400580070031 0x229440a80f4800f 0x3d200cc3a905f2 0x6442c8861101a) (w 0x1c00580010022 0x18c0a64019801e 0x14ca01cc571006f 0x7c413385ed090e))) (q (q (w 0x20dc2dd8c7d0446 0x150447187cb11d6 0x1aec5c285530ffe 0x4400482170692) (w 0x2c00a8039113a 0x2600780010006 0x2274004835b0085 0x2c00180010072)) (q (w 0x2162004c00f002a 0x15c400c8009006e 0x3c0018001000e 0x260188012800f) (w 0x1e54016855308d1 0x15bc34a83b906de 0x18e42ed85d919c2 0x15243228cd5121a)))))))) (q (q (q (q (q (q (q (w 0x294c3fc8a1b046a 0x85c35a87ef13ea 0x185c001800b073e 0x46000800f000e) (w 0x15b40db80b511d1 0x294c57e40138aca 0x1ad43f789f50c8a 0xef406f40198c2e)) (q (w 0xdd407f82c50e96 0x12fc3e8871b0eb2 0x1a4c04984c10772 0x1fb426485d718ba) (w 0xb63f78a53044e 0x1014016845d0179 0x44c46d86bb06be 0x21c05a81b102d2))) (q (q (w 0x15b42b7801311d2 0x6411b814d0aca 0x237c46c864519c2 0xc40fc8011103a) (w 0x27d43f689ef002a 0xe7c10b86b50fde 0x1c30b80030016 0xe2a008c001001e)) (q (w 0x142c1784019846a 0x152401a84950162 0x5c6708237005b 0x86400c8645121a) (w 0x15c42e78e790086 0x294c4fa87170022 0x1fe43f787f51436 0x2c1cf82170d6a)))) (q (q (q (w 0x430b8003001e 0x11840db4011800e 0x132c0e8803310d6 0x5ec19f808303fa) (w 0x64457980a50096 0x1fe450d89e110ba 0x3d410a86b50062 0x20345eb83ad00c6)) (q (w 0x10bc008885910c2 0x3c14a80150016 0x4600380010c2e 0x2174010833f0149) (w 0x1fe450d89e10012 0x8d430b80630d6a 0x242b8838a8013 0x1fe43f78a1b13ea))) (q (q (w 0x185c03182350d6a 0x85c0278b268013 0x1b040a686ad15fe 0xfdc0e581608033) (w 0x2d418481b10886 0x15b400988e90106 0x640fc80310aca 0x85c2a98bec8027)) (q (w 0x1aec2e789e915fe 0xb400b40198c8a 0x27d438b8ce11cf2 0x1ad43f787f514a6) (w 0x243411b8645042e 0xf3401286170ae2 0xa5400c88db0432 0x2442c80130c2e))))) (q (q (q (q (w 0xc00080070022 0x155400780150016 0x21c08940018006 0xa003c1b70362) (w 0x43528001003e 0x236a001c5c70003 0x1a84000400988be 0xafc035844a8017)) (q (w 0x17d412a83490752 0x1a8c000400f8002 0x4e34d80008023 0x200ac2490001) (w 0x189c000401789ae 0x7e19080008033 0x2010c5d30001 0x17d400040259082))) (q (q (w 0xc63198000805b 0x2019c62d0001 0xc02940358266 0xe0018146806f) (w 0x35da000c2430001 0x3a8c45c40398c3a 0x246201fc355007b 0x1fbc3c786b50c36)) (q (w 0x10e4ea89c7100a 0x25ca012c2810049 0x2c2aa886b0002 0x92025c00b03e6) (w 0xa54001402584de 0x12e2a4804a809f 0x261a014c00b0051 0x27bc01085410a96)))) (q (q (q (w 0x85c0148b990fda 0x25cc025800b115e 0x62014c5490016 0xa4013401989d6) (w 0x26434040278022 0x7e0c8801e8053 0x19c53680151771 0xb41d480710092)) (q (w 0x804184401585a2 0x152a024c34900ae 0x1e3c16c87ff13de 0x12e005891f10d6) (w 0x2412028c1a50b15 0x12402c80510096 0x10bc00a804f08be 0x38424a802d0016))) (q (q (w 0xaa00ac027004a 0x1262a888590002 0x2aca025c00b033a 0x14e005819d106e) (w 0xfe42018cf70051 0x1f7409287550872 0x2cc14b82390f12 0x14fc41f894d0053)) (q (w 0xab419b864d0286 0xc005819d0522 0xa5402980010046 0x2172011c04b092a) (w 0x217c430880d006e 0x1c4c005819d0aa2 0x248202bc00b0de6 0x14fc41f894d006e)))))) (q (q (q (q (q (w 0xab4005819d0076 0x4001800b033a 0x54025802300ae 0x614a8027092a) (w 0x23a2001c15310d5 0x144001401585b6 0x15340274003885e 0x540018023931e)) (q (w 0x9407080010016 0x186c75f4003804e 0x282025c965123e 0x10c1b680e90592) (w 0x392c1d4864d0096 0xc01780150046 0x4005821708be 0x672001c027004a))) (q (q (w 0xc000800b027e 0x2c16d819c802b 0xda415c8d68805f 0x259c5e38503002e) (w 0x25c005819d0a7e 0x1664334804c802f 0x130420187d10c12 0x10e65b861b0082)) (q (w 0x5a00dc0970035 0x94070802d0a9a 0x5e005864f033a 0x74401d8ae70335) (w 0x24644a28036805b 0xb42a688ff1066 0x67401280e1002e 0x6a00bc00b005e)))) (q (q (q (w 0x321c49480e904ee 0x25041aa850d06ae 0x5c4258959121e 0x25140144017805e) (w 0x153419b864d1066 0x2c0ce8b5b12c6 0x50c0178017065a 0x4001819d002a)) (q (w 0x162a000c00b004e 0xe01382d101e2 0x2e6404080a511b5 0x236410b80210282) (w 0x23a425880eb11ba 0x4043e740158016 0x64404b800706d2 0x188412788db01e2))) (q (q (w 0x12c4075801511c6 0xc1d588dd029e 0x237c40e88f3113a 0x9c00588e911b2) (w 0x6943f940038002 0x15415c82bd04ee 0x1e013842f0016 0x22c200ac183115d)) (q (w 0xa5c29f87710a96 0x844528815113e 0x560c1800b002a 0x22c2003c0070005) (w 0xdc450853f003e 0x228c4528815113e 0x253200bc00b033a 0x1fbc106801b8a7e))))) (q (q (q (q (w 0x2c0ce854b1732 0x2e643f689ef0042 0xa647d811c803f 0x1fb44f78045003e) (w 0x67410b80171732 0x2941be40178016 0xd5402080eb0282 0x256448789410e26)) (q (w 0x2c01080171096 0x22dc6f08042802f 0x229444f88a91972 0x7e005819d1146) (w 0x251439d8cf7094d 0x32e4201845308a2 0x154406e820d1656 0xa4005819d0326))) (q (q (w 0x1e7438b8045003e 0x1fd44f789dd13ea 0x1fb43fc87ef0fee 0xe40ce82170d6a) (w 0x5c196801f8016 0x243a00bc00b033a 0x243a00ac015007e 0x5401c801f007a)) (q (w 0xc00383ab002e 0x23a2000c0270002 0x23a416d800b0092 0xba400440038016) (w 0x1e00588e90c3a 0x2274003841d11b9 0x237c40e88f30006 0xe000821711b2)))) (q (q (q (w 0x252441d8005115d 0x28740aa8a00800b 0x248c22f800f123e 0x1e005819d004a) (w 0x3a450e83a91775 0x20140aa8ba68013 0x259400489df13aa 0x1c32682b70c36)) (q (w 0x252441d819d1246 0xca003c0250016 0x1bec527845d0c6e 0x2754402857501f2) (w 0x275440281588013 0x1c6e380091b8e 0x153426e8906800f 0x1c00589050a7e))) (q (q (w 0x8a003c217004e 0xc00080070016 0x160058004800f 0x22c445485fb0a95) (w 0x3e45cc854d179a 0x1fbc3b189ef0a7e 0x260028dc7138e 0x208447d811d113d)) (q (w 0x25ba002c0050012 0x14fc2a689990032 0x263c6e3876313de 0x1c002890f0016) (w 0x4410b80010006 0xe02380018026 0xc0ce813f00a6 0x1c401840058016))))))) (q (q (q (w 0x205c0154007806a 0x26005819d05b6 0x472007c00d02e9 0x1fe43a98e070036) (w 0x1c40b801d128e 0x4742a68944802b 0x1fe43a98e070156 0x1c00a80390d6a)) (q (w 0x2dc60b401580c6 0x1cdc3a181e7012a 0x382c0de8d4b0dca 0x277450d875317de) (w 0x1fe453e8233044a 0x22e435a833d01ca 0x541aa884b12b2 0x24031800f0326))) (q (q (w 0xc0ce814306f6 0x400280070016 0x22a440b801c801f 0xcec2a687ef1732) (w 0x136a00ac063000e 0xbcc3d6830f0a9a 0x7740ea8bef0c32 0x29f44ee8a1b0e2e)) (q (w 0xcf474787f90fea 0x256445c83551732 0x64c00680151096 0x3c004806301f2) (w 0x14001819d000e 0x44000837b0016 0x2cd0026 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h60 h63 h64 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,Z800,Z1558,Z2650⟩,⟨⟨Z285,Z3964,Z285,Z285⟩,Z950,Z1761,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z467,Z4039,Z467,Z467⟩,(R u7 Z1135 7),(R u101 (R u71 Z1988 71) 101),Z3352⟩,⟨⟨Z637,Z4129,Z637,Z637⟩,(R Z1364 u28 28),Z2361,Z3608⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3905,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z859 u89 89) u113 113),Z1594,(R u60 Z2667 60)⟩,⟨⟨(R u71 Z319 71),Z3983,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z995 u28 28),Z1830,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z493,Z4057,Z493,Z493⟩,(R u71 Z1174 71),Z2124,Z3425⟩,⟨⟨Z682,Z4151,Z682,Z682⟩,Z1428,Z2381,Z3665⟩⟩,⟨⟨⟨Z88,Z3924,Z88,Z88⟩,Z887,Z1638,Z2760⟩,⟨⟨(R u71 Z362 71),Z4001,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1023,(R u37 Z1880 37),Z3158⟩,⟨⟨Z545,Z4077,Z545,Z545⟩,(R u56 Z1202 56),(R u60 (R u44 Z2229 44) 60),Z3496⟩,⟨(R u7 Z719 7),(R (R Z1495 u89 89) u125 125),(R u57 Z2499 57),Z3775⟩⟩,⟨⟨⟨Z179,Z3946,Z179,Z179⟩,Z910,Z1726,Z2806⟩,⟨⟨(R u65 Z415 65),Z4021,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1102 u30 30),(R u37 Z1911 37),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R Z595 u108 108),Z4103,(R Z595 u108 108),(R Z595 u108 108)⟩,(R u57 Z1250 57),(R u101 Z2311 101),Z3534⟩,⟨Z775,Z1538,Z2579,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,Z804,Z1580,(R u60 Z2655 60)⟩,⟨⟨Z291,Z3968,Z291,Z291⟩,Z958,Z1773,(R u57 Z2920 57)⟩,⟨⟨Z473,Z4043,Z473,Z473⟩,(R u7 Z1143 7),(R u56 Z2023 56),Z3375⟩,⟨⟨(R Z651 u69 69),Z4133,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1384,Z2367,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3909,(R u1 Z41 1),(R u1 Z41 1)⟩,Z869,Z1600,Z2689⟩,⟨⟨(R u71 Z328 71),Z3987,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1000,Z1845,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z509,Z4063,Z509,Z509⟩,Z1184,Z2161,Z3439⟩,⟨⟨Z696,(R Z4157 u63 63),Z696,Z696⟩,Z1437,Z2450,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3928,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z894,(R Z1656 u128 128),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z367 71),Z4005,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1050,(R u101 Z1889 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z551,Z4085,Z551,Z551⟩,Z1219,(R u60 (R u44 Z2235 44) 60),Z3506⟩,⟨(R u71 Z739 71),(R (R Z1499 u89 89) u125 125),Z2542,Z3783⟩⟩,⟨⟨⟨Z183,Z3950,Z183,Z183⟩,Z919,Z1734,(R Z2832 u63 63)⟩,⟨⟨Z440,Z4025,Z440,Z440⟩,Z1107,(R u101 Z1933 101),Z3322⟩,⟨⟨Z599,Z4107,Z599,Z599⟩,Z1296,Z2335,Z3568⟩,⟨Z783,Z1542,Z2615,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z814 1),Z1584,(R u56 Z2659 56)⟩,⟨⟨(R Z298 u69 69),Z3973,(R Z298 u69 69),(R Z298 u69 69)⟩,Z968,Z1814,(R u57 Z2925 57)⟩,⟨⟨Z480,(R Z4049 u63 63),Z480,Z480⟩,(R u71 Z1158 71),Z2033,Z3385⟩,⟨⟨Z659,(R Z4139 u63 63),Z659,Z659⟩,(R (R Z1391 u89 89) u123 123),Z2371,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3914,(R u65 Z63 65),(R u65 Z63 65)⟩,Z877,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z335 7),Z3991,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1008,(R Z1865 u108 108),(R u57 Z3014 57)⟩,⟨⟨Z522,Z4067,Z522,Z522⟩,Z1193,Z2185,Z3458⟩,⟨Z701,(R Z1446 u124 124),(R (R Z2483 u108 108) u111 111),Z3706⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3938 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z901,(R u37 (R u1 Z1666 1) 37),Z2770⟩,⟨⟨Z386,Z4010,Z386,Z386⟩,(R (R Z1073 u69 69) u117 117),(R u101 Z1898 101),(R u122 Z3202 122)⟩,⟨⟨(R u44 Z564 44),Z4089,(R u44 Z564 44),(R u44 Z564 44)⟩,(R Z1231 u120 120),(R u60 (R u44 Z2239 44) 60),Z3512⟩,⟨(R Z754 u111 111),Z1530,Z2553,Z3820⟩⟩,⟨⟨⟨Z187,Z3954,Z187,Z187⟩,Z935,Z1752,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z452,Z4029,Z452,Z452⟩,Z1123,(R u101 Z1938 101),Z3327⟩,⟨⟨(R Z621 u5 5),(R Z4113 u63 63),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1313 u30 30) u58 58),Z2345,Z3574⟩,⟨Z790,Z1546,(R (R Z2641 u113 113) u123 123),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3901,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z830 1),Z1589,Z2663⟩,⟨⟨(R u7 Z314 7),(R Z3979 u63 63),(R u7 Z314 7),(R u7 Z314 7)⟩,Z977,(R u44 Z1820 44),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z484,Z4053,Z484,Z484⟩,(R u71 Z1167 71),(R Z2061 u120 120),Z3412⟩,⟨⟨(R Z676 u30 30),Z4145,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1422,Z2375,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3920,(R u65 Z69 65),(R u65 Z69 65)⟩,Z881,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z340 7),Z3997,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1019,(R Z1869 u108 108),(R u57 Z3111 57)⟩,⟨⟨Z529,Z4071,Z529,Z529⟩,(R u56 Z1198 56),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3472⟩,⟨(R u7 Z707 7),(R Z1471 u30 30),(R (R Z2487 u108 108) u128 128),Z3756⟩⟩,⟨⟨⟨Z161,Z3942,Z161,Z161⟩,Z906,(R u101 (R u65 Z1692 65) 101),Z2798⟩,⟨⟨(R u1 Z395 1),Z4017,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1083,(R u37 Z1907 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z577,Z4099,Z577,Z577⟩,(R u57 Z1242 57),Z2276,Z3525⟩,⟨Z768,Z1534,(R Z2563 u58 58),Z3825⟩⟩,⟨⟨⟨Z264,Z3960,Z264,Z264⟩,Z944,Z1756,(R u56 Z2872 56)⟩,⟨⟨Z459,Z4035,Z459,Z459⟩,Z1127,Z1957,Z3335⟩,⟨⟨Z629,Z4118,Z629,Z629⟩,(R Z1335 u89 89),Z2351,Z3589⟩,⟨Z796,Z1553,(R (R Z2646 u113 113) u123 123),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,Z801,Z1559,Z2651⟩,⟨⟨Z287,Z3965,Z287,Z287⟩,Z952,Z1762,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z469,Z4040,Z469,Z469⟩,(R u7 Z1137 7),(R u101 (R u71 Z1997 71) 101),Z3353⟩,⟨⟨Z644,(R Z4130 u63 63),Z644,Z644⟩,(R Z1365 u28 28),Z2362,Z3610⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3906,(R u1 Z38 1),(R u1 Z38 1)⟩,Z864,Z1595,Z2676⟩,⟨⟨(R u71 Z320 71),Z3984,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z996 u28 28),Z1831,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z496,Z4058,Z496,Z496⟩,(R u71 Z1175 71),(R u44 Z2128 44),Z3427⟩,⟨⟨Z685,(R Z4152 u63 63),Z685,Z685⟩,Z1431,Z2435,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3925,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z889,Z1653,Z2762⟩,⟨⟨(R u71 Z364 71),Z4002,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1038,(R u37 Z1882 37),Z3166⟩,⟨⟨Z546,(R Z4078 u63 63),Z546,Z546⟩,Z1209,(R u60 (R u44 Z2231 44) 60),Z3500⟩,⟨(R u7 Z722 7),(R (R Z1496 u89 89) u125 125),(R u57 Z2503 57),Z3776⟩⟩,⟨⟨⟨Z180,Z3947,Z180,Z180⟩,Z913,Z1728,(R u56 Z2807 56)⟩,⟨⟨(R u65 Z418 65),Z4022,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1103,(R u37 Z1912 37),Z3317⟩,⟨⟨(R Z596 u108 108),Z4104,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u57 Z1251 57),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3563⟩,⟨Z777,Z1539,(R Z2590 u113 113),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,Z805,Z1581,(R u60 Z2656 60)⟩,⟨⟨Z292,Z3970,Z292,Z292⟩,Z961,Z1787,(R u57 Z2922 57)⟩,⟨⟨Z477,Z4044,Z477,Z477⟩,(R u7 Z1146 7),(R u56 Z2025 56),Z3380⟩,⟨⟨Z652,Z4134,Z652,Z652⟩,(R Z1388 u89 89),Z2368,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,Z871,Z1603,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u71 Z330 71),Z3988,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1001,Z1851,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z512,(R Z4064 u63 63),Z512,Z512⟩,Z1187,(R (R Z2165 u105 105) u108 108),Z3445⟩,⟨⟨Z697,Z4160,Z697,Z697⟩,(R Z1442 u124 124),(R u44 Z2453 44),Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3935,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z895,(R Z1657 u128 128),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z368 71),Z4007,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1051,(R u101 Z1890 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u44 Z553 44),Z4086,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1220,(R u44 Z2236 44),Z3508⟩,⟨(R u71 Z742 71),Z1527,Z2545,Z3784⟩⟩,⟨⟨⟨Z184,Z3951,Z184,Z184⟩,Z922,Z1749,Z2850⟩,⟨⟨Z443,Z4026,Z443,Z443⟩,Z1109,(R u101 Z1934 101),Z3323⟩,⟨⟨Z602,Z4108,Z602,Z602⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2339,Z3569⟩,⟨Z785,Z1543,Z2616,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3898,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z817 1),Z1585,(R u56 Z2660 56)⟩,⟨⟨(R u7 Z304 7),Z3974,(R u7 Z304 7),(R u7 Z304 7)⟩,Z969,Z1817,(R u57 Z2926 57)⟩,⟨⟨Z481,Z4050,Z481,Z481⟩,(R u71 Z1161 71),Z2048,Z3386⟩,⟨⟨Z665,Z4140,Z665,Z665⟩,(R Z1392 u123 123),Z2372,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3915,(R u65 Z64 65),(R u65 Z64 65)⟩,Z878,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z336 7),Z3992,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1009,(R Z1866 u108 108),(R u57 Z3015 57)⟩,⟨⟨Z523,Z4068,Z523,Z523⟩,(R u56 Z1195 56),(R (R (R (R Z2217 u105 105) u108 108) u111 111) u123 123),Z3469⟩,⟨Z702,Z1447,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3710⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,Z902,(R u37 (R u1 Z1672 1) 37),Z2771⟩,⟨⟨Z387,Z4011,Z387,Z387⟩,(R (R Z1075 u69 69) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u122 Z3203 122)⟩,⟨⟨(R Z567 u28 28),Z4090,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1232 u120 120),(R u60 (R u44 Z2240 44) 60),Z3515⟩,⟨Z758,Z1531,Z2554,Z3821⟩⟩,⟨⟨⟨Z190,Z3955,Z190,Z190⟩,Z938,Z1753,(R u56 Z2862 56)⟩,⟨⟨Z454,Z4032,Z454,Z454⟩,Z1124,(R u101 Z1939 101),Z3328⟩,⟨⟨(R Z625 u5 5),Z4114,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2346,Z3575⟩,⟨Z791,Z1549,(R (R Z2642 u113 113) u123 123),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z840 65),Z1590,(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R u7 Z315 7),Z3980,(R u7 Z315 7),(R u7 Z315 7)⟩,Z982,Z1825,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z485,Z4054,Z485,Z485⟩,(R u71 Z1169 71),Z2086,Z3415⟩,⟨⟨(R Z678 u30 30),(R Z4146 u63 63),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1423,Z2376,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3921,(R u65 Z70 65),(R u65 Z70 65)⟩,Z882,Z1634,(R u56 Z2755 56)⟩,⟨⟨(R u7 Z341 7),(R Z3998 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1020,(R Z1870 u108 108),(R u57 Z3112 57)⟩,⟨⟨Z531,Z4072,Z531,Z531⟩,Z1199,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3488⟩,⟨(R u7 Z710 7),(R Z1472 u30 30),(R u57 Z2490 57),Z3763⟩⟩,⟨⟨⟨Z163,Z3943,Z163,Z163⟩,Z907,(R u101 (R u65 Z1698 65) 101),Z2799⟩,⟨⟨(R u1 Z396 1),Z4018,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1097 u30 30),(R u37 Z1908 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z586,Z4100,Z586,Z586⟩,(R u57 Z1244 57),(R u37 Z2281 37),Z3528⟩,⟨Z770,Z1535,(R Z2565 u58 58),Z3826⟩⟩,⟨⟨⟨Z267,Z3961,Z267,Z267⟩,Z945,Z1757,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z460,Z4036,Z460,Z460⟩,Z1128,(R u37 (R u7 Z1962 7) 37),Z3337⟩,⟨⟨Z631,Z4119,Z631,Z631⟩,Z1341,Z2356,Z3591⟩,⟨Z797,Z1554,Z2647,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,Z802,Z1564,(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨Z289,Z3966,Z289,Z289⟩,Z954,Z1763,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z470,Z4041,Z470,Z470⟩,(R u7 Z1139 7),(R u101 (R u71 Z2000 71) 101),Z3359⟩,⟨⟨(R Z647 u69 69),(R Z4131 u63 63),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1366 u28 28),Z2365,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3907,(R u1 Z39 1),(R u1 Z39 1)⟩,Z866,Z1597,Z2677⟩,⟨⟨(R u71 Z321 71),Z3985,(R u71 Z321 71),(R u71 Z321 71)⟩,Z997,(R u44 Z1836 44),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z499,Z4059,Z499,Z499⟩,Z1177,(R u44 Z2130 44),Z3433⟩,⟨⟨Z688,Z4153,Z688,Z688⟩,Z1432,(R u44 Z2446 44),Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3926,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z891,(R Z1654 u128 128),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z365 71),Z4003,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1046 u5 5),(R u37 Z1885 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z547,Z4079,Z547,Z547⟩,Z1210,(R u60 (R u44 Z2233 44) 60),Z3501⟩,⟨(R u71 Z733 71),(R Z1497 u125 125),Z2511,Z3778⟩⟩,⟨⟨⟨Z181,Z3948,Z181,Z181⟩,Z914,Z1729,(R u56 Z2810 56)⟩,⟨⟨(R u65 Z424 65),Z4023,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1104,(R u37 Z1913 37),Z3319⟩,⟨⟨(R Z597 u108 108),Z4105,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u57 Z1254 57),Z2329,Z3564⟩,⟨Z778,Z1540,Z2594,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,Z806,Z1582,Z2657⟩,⟨⟨Z293,Z3971,Z293,Z293⟩,Z964,Z1799,(R u57 Z2923 57)⟩,⟨⟨Z478,Z4045,Z478,Z478⟩,(R u7 Z1148 7),(R u56 Z2028 56),Z3382⟩,⟨⟨Z653,Z4135,Z653,Z653⟩,(R (R Z1389 u89 89) u123 123),Z2369,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3912,(R u1 Z44 1),(R u1 Z44 1)⟩,Z873,Z1604,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3989,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1002,Z1856,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z515,Z4065,Z515,Z515⟩,(R u56 Z1189 56),Z2170,Z3449⟩,⟨⟨Z699,(R Z4161 u63 63),Z699,Z699⟩,(R Z1444 u124 124),Z2476,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3936,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z897,(R Z1658 u128 128),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z369 71),Z4008,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1054,(R u101 Z1891 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z557,Z4087,Z557,Z557⟩,Z1222,(R u60 (R u44 Z2237 44) 60),Z3509⟩,⟨(R u71 Z745 71),Z1528,Z2547,Z3792⟩⟩,⟨⟨⟨Z185,Z3952,Z185,Z185⟩,Z926,Z1750,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z446,Z4027,Z446,Z446⟩,Z1115,(R u101 Z1936 101),Z3324⟩,⟨⟨Z605,Z4109,Z605,Z605⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2341,Z3570⟩,⟨Z787,Z1544,Z2618,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z821 1),Z1586,(R u60 Z2661 60)⟩,⟨⟨(R u7 Z305 7),Z3975,(R u7 Z305 7),(R u7 Z305 7)⟩,Z970,Z1818,(R u57 Z2927 57)⟩,⟨⟨Z482,Z4051,Z482,Z482⟩,(R u71 Z1163 71),Z2055,Z3390⟩,⟨⟨(R Z673 u30 30),Z4141,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R Z1393 u89 89) u123 123),Z2373,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3916,(R u65 Z65 65),(R u65 Z65 65)⟩,Z879,(R (R Z1630 u30 30) u64 64),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z337 7),Z3993,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1017,Z1867,(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z525,Z4069,Z525,Z525⟩,Z1196,(R (R (R (R Z2219 u105 105) u108 108) u111 111) u123 123),Z3470⟩,⟨Z703,(R Z1469 u30 30),(R (R Z2485 u111 111) u128 128),Z3713⟩⟩,⟨⟨⟨Z155,Z3940,Z155,Z155⟩,Z903,(R u37 (R u1 Z1677 1) 37),Z2773⟩,⟨⟨(R u1 Z389 1),Z4015,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1076,Z1905,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z573,Z4091,Z573,Z573⟩,(R Z1233 u120 120),(R u60 (R u44 Z2242 44) 60),Z3519⟩,⟨Z761,Z1532,Z2560,Z3823⟩⟩,⟨⟨⟨Z247,Z3958,Z247,Z247⟩,Z940,Z1754,(R u56 Z2863 56)⟩,⟨⟨Z456,(R Z4033 u63 63),Z456,Z456⟩,Z1125,(R u101 Z1940 101),Z3331⟩,⟨⟨Z626,Z4115,Z626,Z626⟩,(R u122 Z1330 122),Z2348,Z3577⟩,⟨Z794,Z1550,(R (R Z2644 u113 113) u123 123),Z3862⟩⟩⟩,⟨⟨⟨⟨Z35,Z3903,Z35,Z35⟩,(R u65 Z843 65),Z1591,(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R u7 Z316 7),Z3981,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z992 u28 28),(R u44 Z1827 44),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z490,Z4055,Z490,Z490⟩,(R u71 Z1171 71),Z2117,Z3420⟩,⟨⟨Z679,Z4147,Z679,Z679⟩,Z1425,Z2378,Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3922,(R u65 Z71 65),(R u65 Z71 65)⟩,Z883,Z1635,(R u56 Z2757 56)⟩,⟨⟨(R u7 Z342 7),Z3999,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1021,(R u37 Z1873 37),(R u57 Z3123 57)⟩,⟨⟨Z535,Z4073,Z535,Z535⟩,(R u56 Z1200 56),(R u44 Z2225 44),Z3489⟩,⟨(R u7 Z713 7),Z1473,(R u57 Z2493 57),Z3773⟩⟩,⟨⟨⟨Z164,Z3944,Z164,Z164⟩,Z908,Z1712,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u1 Z398 1),Z4019,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1098 u30 30),(R u37 Z1909 37),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z593,(R Z4101 u63 63),Z593,Z593⟩,(R u57 Z1245 57),(R u37 Z2285 37),Z3530⟩,⟨Z772,Z1536,(R Z2566 u58 58),Z3827⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3962,(R Z269 u5 5),(R Z269 u5 5)⟩,Z947,Z1758,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z462,Z4037,Z462,Z462⟩,Z1129,(R u37 (R u7 Z1971 7) 37),Z3339⟩,⟨⟨Z632,Z4120,Z632,Z632⟩,(R Z1362 u28 28),Z2358,Z3593⟩,⟨Z798,Z1555,(R u56 Z2648 56),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3877,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z803,(R Z1579 u63 63),(R u56 Z2654 56)⟩,⟨⟨Z290,Z3967,Z290,Z290⟩,Z956,Z1765,(R u57 Z2919 57)⟩,⟨⟨Z472,Z4042,Z472,Z472⟩,(R u7 Z1141 7),Z2011,Z3372⟩,⟨⟨(R Z649 u69 69),Z4132,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1372,Z2366,Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3908,(R u1 Z40 1),(R u1 Z40 1)⟩,Z868,Z1598,Z2683⟩,⟨⟨(R u71 Z327 71),Z3986,(R u71 Z327 71),(R u71 Z327 71)⟩,Z999,Z1841,(R (R u122 Z2998 122) u124 124)⟩,⟨⟨Z503,Z4060,Z503,Z503⟩,Z1182,(R Z2142 u58 58),Z3437⟩,⟨⟨Z689,Z4156,Z689,Z689⟩,Z1434,(R u44 Z2448 44),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z892,(R Z1655 u128 128),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z366 71),Z4004,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1049 u5 5),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u44 Z550 44),Z4080,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1213,(R u44 Z2234 44),Z3505⟩,⟨(R u71 Z736 71),(R (R Z1498 u89 89) u125 125),Z2541,Z3780⟩⟩,⟨⟨⟨Z182,Z3949,Z182,Z182⟩,Z917,Z1732,(R u56 Z2813 56)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4024,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1105,(R u37 Z1914 37),Z3321⟩,⟨⟨(R Z598 u108 108),Z4106,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1288,Z2332,Z3566⟩,⟨Z780,Z1541,Z2613,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,Z811,Z1583,(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨(R Z296 u69 69),Z3972,(R Z296 u69 69),(R Z296 u69 69)⟩,Z966,Z1813,(R u57 Z2924 57)⟩,⟨⟨Z479,Z4048,Z479,Z479⟩,(R u7 Z1149 7),(R u56 Z2030 56),Z3384⟩,⟨⟨Z656,Z4138,Z656,Z656⟩,(R (R Z1390 u89 89) u123 123),Z2370,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3913,(R u1 Z45 1),(R u1 Z45 1)⟩,Z875,Z1606,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z334,Z3990,Z334,Z334⟩,Z1004,Z1857,(R u57 Z3013 57)⟩,⟨⟨Z520,Z4066,Z520,Z520⟩,(R u56 Z1191 56),(R u44 Z2179 44),Z3456⟩,⟨⟨Z700,(R Z4167 u63 63),Z700,Z700⟩,(R Z1445 u124 124),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3937 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z899,Z1659,(R u56 Z2769 56)⟩,⟨⟨(R u71 Z370 71),Z4009,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1072 u69 69) u117 117),(R u101 Z1895 101),(R u122 Z3201 122)⟩,⟨⟨(R u44 Z559 44),Z4088,(R u44 Z559 44),(R u44 Z559 44)⟩,Z1225,(R u44 Z2238 44),Z3510⟩,⟨(R u71 Z748 71),Z1529,Z2548,Z3818⟩⟩,⟨⟨⟨Z186,Z3953,Z186,Z186⟩,Z932,Z1751,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z450,Z4028,Z450,Z450⟩,Z1118,(R u101 Z1937 101),Z3325⟩,⟨⟨Z609,Z4112,Z609,Z609⟩,(R (R Z1312 u28 28) u58 58),Z2343,Z3572⟩,⟨Z788,Z1545,Z2619,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z823 1),Z1588,(R u60 Z2662 60)⟩,⟨⟨(R u7 Z306 7),Z3978,(R u7 Z306 7),(R u7 Z306 7)⟩,Z971,Z1819,(R u57 Z2928 57)⟩,⟨⟨Z483,Z4052,Z483,Z483⟩,(R u71 Z1165 71),(R Z2060 u120 120),Z3401⟩,⟨⟨(R Z675 u30 30),Z4142,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1421,Z2374,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3919,(R u65 Z68 65),(R u65 Z68 65)⟩,Z880,(R (R Z1631 u28 28) u64 64),Z2753⟩,⟨⟨(R u7 Z339 7),Z3994,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1018,(R Z1868 u108 108),(R u57 Z3110 57)⟩,⟨⟨Z526,Z4070,Z526,Z526⟩,(R u56 Z1197 56),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3471⟩,⟨Z704,(R Z1470 u30 30),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3746⟩⟩,⟨⟨⟨Z158,Z3941,Z158,Z158⟩,Z904,(R u37 (R u1 Z1678 1) 37),Z2797⟩,⟨⟨(R u1 Z392 1),(R Z4016 u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1080,(R u37 Z1906 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z574,Z4092,Z574,Z574⟩,(R u57 Z1239 57),(R u60 (R u44 Z2243 44) 60),Z3524⟩,⟨Z764,Z1533,(R Z2562 u58 58),Z3824⟩⟩,⟨⟨⟨Z261,(R Z3959 u63 63),Z261,Z261⟩,Z943,Z1755,(R u56 Z2865 56)⟩,⟨⟨Z457,Z4034,Z457,Z457⟩,Z1126,(R u101 Z1941 101),Z3333⟩,⟨⟨Z628,Z4116,Z628,Z628⟩,(R u122 Z1334 122),Z2349,Z3579⟩,⟨Z795,Z1551,(R Z2645 u123 123),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3904,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z849 65),Z1592,(R u56 Z2666 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3982,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z994 u28 28),(R u44 Z1829 44),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z491,Z4056,Z491,Z491⟩,(R u71 Z1172 71),(R u44 Z2119 44),Z3424⟩,⟨⟨Z680,Z4148,Z680,Z680⟩,Z1426,Z2380,Z3663⟩⟩,⟨⟨⟨Z87,Z3923,Z87,Z87⟩,Z884,Z1637,Z2758⟩,⟨⟨(R u7 Z343 7),Z4000,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1022,(R u37 Z1879 37),(R u57 Z3124 57)⟩,⟨⟨Z538,Z4074,Z538,Z538⟩,(R u56 Z1201 56),(R u60 (R u44 Z2226 44) 60),Z3491⟩,⟨(R u7 Z716 7),Z1487,(R u57 Z2497 57),Z3774⟩⟩,⟨⟨⟨Z178,Z3945,Z178,Z178⟩,Z909,Z1724,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z410,Z4020,Z410,Z410⟩,(R Z1100 u30 30),(R u37 Z1910 37),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R Z594 u108 108),(R Z4102 u63 63),(R Z594 u108 108),(R Z594 u108 108)⟩,(R u57 Z1248 57),(R u37 Z2294 37),Z3531⟩,⟨Z774,Z1537,(R Z2567 u58 58),Z3828⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3963,(R Z270 u5 5),(R Z270 u5 5)⟩,Z948,Z1759,(R u56 Z2882 56)⟩,⟨⟨Z466,Z4038,Z466,Z466⟩,(R u7 Z1132 7),(R u37 (R u7 Z1974 7) 37),Z3341⟩,⟨⟨Z635,Z4128,Z635,Z635⟩,(R Z1363 u28 28),Z2359,Z3596⟩,⟨Z799,Z1556,(R u60 Z2649 60),Z3873⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
