import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2369363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302557780) (lf 57349) (lf 57349)) (lf 99517413499043) (lf 114912455614661) (lf 3309863)) (node (lf 1302663) (lf 8707709976289488486540) (lf 48934106603545) (lf 3285391)) (node (lf 30238247673875) (lf 846777897163456660) (lf 15504023779) (lf 100065759117336)) (node (lf 2214846491) (lf 9298023808194401632412) (lf 16980476092) (lf 116560312827956))) (node (node (node (lf 2483134469) (lf 16913318012) (lf 2483134469) (lf 2483134469)) (lf 96218610196643) (lf 5167947789) (lf 3506487)) (node (lf 11879587985) (lf 12819226795) (lf 1810643) (lf 3187075)) (node (lf 7896026205551489900678) (lf 101717107974297) (lf 7315742819) (lf 100066027552796)) (node (lf 14966841503) (lf 140200686117051) (lf 3195139) (lf 15436529718))) (node (node (lf 581639) (lf 828755251310133384) (lf 14295916691) (lf 3195205)) (node (lf 29139004465171) (lf 97318390276241) (lf 14832803997) (lf 11543830572)) (node (lf 6789122479188201341064) (lf 11585104749883086422042) (lf 140203773452463) (lf 12483625018)) (node (lf 123705863954585) (lf 35738356162593) (lf 3178765) (lf 12885549120))) (node (node (lf 7379382255801213173892) (lf 11068532859376786292772) (lf 990910679573217428) (lf 3539285)) (node (lf 117110136283283) (lf 12550856883) (lf 17114587351) (lf 14362001415)) (node (lf 1286173) (lf 103916399665309) (lf 974935) (lf 11543273516)) (node (lf 2885984291) (lf 581699) (lf 3490073) (lf 1638479)))) (node (node (node (node (lf 548899) (lf 15034138710) (lf 548899) (lf 548899)) (lf 95119098552453) (lf 119311039013061) (lf 3440941)) (node (lf 1187857) (lf 3288719403) (lf 119311441764553) (lf 3457393)) (node (lf 84023517438318590189256710) (lf 11437512784544503578646) (lf 129757741859012) (lf 13423018008)) (node (lf 2080595991) (lf 35738356244535) (lf 140203773386943) (lf 15436513332))) (node (node (lf 10000343173) (lf 127005338443943) (lf 647239) (lf 3440955)) (node (lf 1812127763) (lf 16040583343) (lf 1728667) (lf 3416479)) (node (lf 48929945346069) (lf 106115288703145) (lf 1941613) (lf 13423050780)) (node (lf 35736342749213) (lf 140200686117039) (lf 3285391) (lf 12482797626))) (node (node (lf 1630343) (lf 32438613270563) (lf 1744981) (lf 3227975)) (node (lf 29138736029701) (lf 864788446912544912) (lf 139103322218653) (lf 12214919222)) (node (lf 7969822190145161576584) (lf 105015911211163) (lf 13577380159482921353264) (lf 1376335)) (node (lf 123705863938201) (lf 11806492703664705503264) (lf 3211535) (lf 15302393920))) (node (node (lf 94567664820356) (lf 130304007577771) (lf 1761367) (lf 3539287)) (node (lf 99516071190661) (lf 12550824083) (lf 123710025212113) (lf 1867783)) (node (lf 121506840682651) (lf 139100906021021) (lf 8389615723) (lf 117659287601196)) (node (lf 11476967587) (lf 1459208065340948484) (lf 3277083) (lf 1867976)))) (node (node (node (node (lf 1335429) (lf 17047404630) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 972891882211819656) (lf 3391797)) (node (lf 3288473609) (lf 4228243499) (lf 123709622493385) (lf 3252619)) (node (lf 118207768879251) (lf 105015642742935) (lf 1062975421309026468) (lf 15033630744)) (node (lf 10805829787) (lf 35738356211743) (lf 140203706269886) (lf 105565330604086))) (node (node (lf 11074183301) (lf 6715398561535624495238) (lf 1513254010252525584) (lf 3350935)) (node (lf 14161191059) (lf 4362477615) (lf 68725718556701) (lf 3383707)) (node (lf 10330573015638421454868) (lf 864792845495992472) (lf 8389500973) (lf 15033663516)) (node (lf 35736342732817) (lf 140200551866551) (lf 3416479) (lf 117660227125306))) (node (node (lf 92919001325701) (lf 102816082665643) (lf 12544200349672429731860) (lf 3260747)) (node (lf 46732801187861) (lf 3557187619) (lf 192420910841886) (lf 12886007872)) (node (lf 1270031589472165906) (lf 855787295844155546) (lf 1007699) (lf 1867944)) (node (lf 106113677861009) (lf 106115691421857) (lf 3178773) (lf 1638467))) (node (node (lf 647185) (lf 97318390243469) (lf 103367511432038939215052822) (lf 3342685)) (node (lf 117108525670533) (lf 1387137825643986964) (lf 123709890896033) (lf 16912449543)) (node (lf 121508719730837) (lf 106115557073053) (lf 68727732019293) (lf 138550008840236)) (node (lf 8338730055520019054755) (lf 125908377182341) (lf 3244321) (lf 14362001487)))) (node (node (node (node (lf 89070240841860) (lf 2080992) (lf 89070240841860) (lf 89070240841860)) (lf 125906229436549) (lf 1486246156383649858) (lf 3522869)) (node (lf 14026940557) (lf 11879702695) (lf 1008925627905638600) (lf 3449251)) (node (lf 118209782145171) (lf 855785096552431766) (lf 131407143297191) (lf 17046896664)) (node (lf 10671579287) (lf 11732412989545260630046) (lf 8658067521) (lf 116560447045686))) (node (node (lf 1105927) (lf 101716168335497) (lf 5839167571) (lf 3473729)) (node (lf 7748434236364146507923) (lf 97318524526761) (lf 15101305045) (lf 10470088732)) (node (lf 88520954929301) (lf 11584834533905444192282) (lf 15906668716) (lf 17046929436)) (node (lf 88521357631641) (lf 140200551833759) (lf 3383707) (lf 138550948364346))) (node (node (lf 110511187435657) (lf 102266259726498) (lf 119311307530437) (lf 3375445)) (node (lf 99516071190675) (lf 12282405043) (lf 15101321375) (lf 1638535)) (node (lf 10537361555) (lf 106115557187757) (lf 1859795) (lf 98967589650476)) (node (lf 7084274890716363292816) (lf 869299194305052832) (lf 3326231) (lf 1867843))) (node (node (lf 9961593105864873607174) (lf 130303739076749) (lf 999917878962077846) (lf 3342687)) (node (lf 7822122132367603810436) (lf 846777897163571364) (lf 1013431976714698912) (lf 85772107743256)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 1711436586065690716) (lf 105565196386356)) (node (lf 1315075282931302404) (lf 1630279) (lf 3227941) (lf 16912449615))))) (node (node (node (node (node (lf 548869) (lf 15436775508) (lf 548869) (lf 548869)) (lf 125905692565667) (lf 119310502125765) (lf 3195179)) (node (lf 1433735) (lf 8707709974640019669132) (lf 5973401625) (lf 3309935)) (node (lf 30238650343447) (lf 1499191) (lf 15369789603) (lf 102264782405656)) (node (lf 2214846487) (lf 9298010295745849426076) (lf 16980345020) (lf 117659824472116))) (node (node (node (lf 2483200005) (lf 2080998) (lf 2483200005) (lf 2483200005)) (lf 100616656707747) (lf 7315628109) (lf 3522871)) (node (lf 14027071633) (lf 16040452267) (lf 1810587) (lf 3219847)) (node (lf 7896026205551422750854) (lf 106115288719529) (lf 7315742763) (lf 102265050841116)) (node (lf 8191210140627843104918) (lf 106115691372719) (lf 3227907) (lf 138550679928886))) (node (node (lf 1122439) (lf 828759099802173576) (lf 1761491) (lf 3227973)) (node (lf 46732801122323) (lf 106114751766673) (lf 16980353181) (lf 12080021511)) (node (lf 7969714099905612644488) (lf 105016045559987) (lf 16040902830) (lf 12886278208)) (node (lf 123708011454623) (lf 70922862583841) (lf 3195149) (lf 116561118134336))) (node (node (lf 9887797112474236461060) (lf 11068532859376786292748) (lf 972894631594852500) (lf 3359063)) (node (lf 86321931657349) (lf 12282388643) (lf 17114587295) (lf 14362402902)) (node (lf 51129505521691) (lf 139100906021045) (lf 974903) (lf 13423181868)) (node (lf 6644080675) (lf 680003) (lf 3522841) (lf 14228717652)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302574166) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692598437) (lf 972891882211819716) (lf 3457325)) (node (lf 1140957193) (lf 3288719399) (lf 123709622509769) (lf 3482023)) (node (lf 84023517546408279781031942) (lf 11437512780695877238806) (lf 129757741858980) (lf 10201194520)) (node (lf 4228112407) (lf 35738356244527) (lf 17114710238) (lf 138550545711156))) (node (node (lf 11074084997) (lf 127005875314855) (lf 778319) (lf 3522875)) (node (lf 10134659219) (lf 1450033) (lf 122060556353690) (lf 3441021)) (node (lf 48930482233367) (lf 106115288703129) (lf 8389501035) (lf 10469629980)) (node (lf 35736342749209) (lf 140200686117023) (lf 3293443) (lf 13423296570))) (node (node (lf 1122313) (lf 58827831877675) (lf 51132995624981) (lf 3162443)) (node (lf 46730922074117) (lf 1466419) (lf 139103053717661) (lf 12482723847)) (node (lf 7969822190145161560200) (lf 7010609527555859234970) (lf 1007735) (lf 14228455508)) (node (lf 106113677893777) (lf 1441222253865205792) (lf 3244303) (lf 15436611648))) (node (node (lf 94568470126724) (lf 95119232770189) (lf 103367511432038939215151174) (lf 3178845)) (node (lf 117108257235077) (lf 1482805) (lf 123710025212065) (lf 1867911)) (node (lf 121508719730843) (lf 106115557138605) (lf 8389615675) (lf 15033794604)) (node (lf 11476983971) (lf 125908377215173) (lf 3326235) (lf 16913072252)))) (node (node (node (node (lf 1204359) (lf 1868000) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 972891882211803272) (lf 3424565)) (node (lf 3288604689) (lf 4228243495) (lf 123709622493337) (lf 3375481)) (node (lf 100615985504407) (lf 855785096552530086) (lf 129757741613220) (lf 15302066200)) (node (lf 10805829783) (lf 34638576148527) (lf 140203706269886) (lf 12214362166))) (node (node (lf 13221666949) (lf 8486285992611741450374) (lf 123709085524113) (lf 3375425)) (node (lf 10403111059) (lf 35737416605713) (lf 68725718491165) (lf 10200743943)) (node (lf 10330573011789929414664) (lf 833265998702641304) (lf 68726792233005) (lf 15302098972)) (node (lf 35736342700049) (lf 140200551866543) (lf 3449251) (lf 15033909306))) (node (node (lf 110511187370117) (lf 102815948431523) (lf 12544182333624451366932) (lf 3293515)) (node (lf 46732801122309) (lf 3557187603) (lf 1576312102153994270) (lf 548871)) (node (lf 102815008792731) (lf 846779546229620890) (lf 1007667) (lf 1884328)) (node (lf 123705863905425) (lf 106115691389105) (lf 3162391) (lf 14227767363))) (node (node (lf 385055) (lf 130304812916909) (lf 999917878962176198) (lf 3211615)) (node (lf 117110136348821) (lf 1387137825643986964) (lf 1013431976714764496) (lf 16912539772)) (node (lf 121508719730829) (lf 139101174472877) (lf 14020102025499227553884) (lf 17047060524)) (node (lf 1351717) (lf 125358554284229) (lf 3277089) (lf 1835087)))) (node (node (node (node (lf 1089541) (lf 1884388) (lf 1089541) (lf 1089541)) (lf 6641602578041397330052) (lf 6241787981) (lf 3359031)) (node (lf 10805715081) (lf 12819243183) (lf 977398781112287384) (lf 3473785)) (node (lf 118209782210711) (lf 855784546461073558) (lf 130857387704518) (lf 11275567132)) (node (lf 12819095707) (lf 106115691405495) (lf 1056833) (lf 117659958689846))) (node (node (lf 73735) (lf 6789194545579406164104) (lf 5704933395) (lf 3522881)) (node (lf 1220629) (lf 106114751783085) (lf 16980386013) (lf 1376263)) (node (lf 88520954929289) (lf 11585104751532957909034) (lf 16913375404) (lf 11544100908)) (node (lf 106113677910173) (lf 7084410014100092207262) (lf 3178761) (lf 17047175226))) (node (node (lf 110512261177481) (lf 1417261) (lf 117112149942421) (lf 3391829)) (node (lf 117108257235091) (lf 12550840499) (lf 140202833862871) (lf 1105999)) (node (lf 12550643867) (lf 106115557187741) (lf 1859763) (lf 100067101294636)) (node (lf 8264866511433774596240) (lf 869299194036617376) (lf 3375385) (lf 1884227))) (node (node (lf 1187975) (lf 6936768500368374268044) (lf 999917328870719638) (lf 3514795)) (node (lf 7822230218758660702340) (lf 846777897163571348) (lf 1013431976446263456) (lf 11275534360)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 1711438235534458972) (lf 12080144436)) (node (lf 95119098552483) (lf 1468216364241534982) (lf 3162407) (lf 2080847))))) (node (node (node (node (node (lf 155655) (lf 138552693194836) (lf 155655) (lf 155655)) (lf 125906229436579) (lf 110514274869385) (lf 3260715)) (node (lf 1433759) (lf 8707709976289488437388) (lf 5973385241) (lf 3408241)) (node (lf 47832447000599) (lf 11437260579116744491030) (lf 15504007331) (lf 105563317338136)) (node (lf 4228128799) (lf 9298023808193998979228) (lf 139104060407996) (lf 15033860148))) (node (node (node (lf 4630683653) (lf 17047715964) (lf 4630683653) (lf 4630683653)) (lf 127004935774371) (lf 6241755149) (lf 3359035)) (node (lf 7674638256168252833928) (lf 12819226791) (lf 1827027) (lf 3375485)) (node (lf 1253401) (lf 106115288719513) (lf 7449960491) (lf 105563585773596)) (node (lf 1318945) (lf 106115691372703) (lf 3252619) (lf 17047142454))) (node (node (lf 1237127) (lf 828759099802157192) (lf 14430134419) (lf 3342661)) (node (lf 29139004497941) (lf 106114751733905) (lf 139103322218709) (lf 12080701492)) (node (lf 7969822190145161576596) (lf 105016045559979) (lf 17047609518) (lf 1376323)) (node (lf 88521223381137) (lf 1441222253865320496) (lf 3326221) (lf 117660629778496))) (node (node (lf 95118293082253) (lf 11068532859376786243596) (lf 990909030104334484) (lf 3408215)) (node (lf 99516339658901) (lf 12282388627) (lf 140202699579551) (lf 1835015)) (node (lf 10477894764999764770828) (lf 103916399599773) (lf 7986667575) (lf 11543371820)) (node (lf 2886000675) (lf 811075) (lf 3195163) (lf 14362935382)))) (node (node (node (node (lf 1106053) (lf 15436791894) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 7969930299079227113608) (lf 3522861)) (node (lf 2214731789) (lf 4228259887) (lf 123709622509721) (lf 3359091)) (node (lf 87421443301523) (lf 11437512784544503480342) (lf 1062975421309026468) (lf 116558433779736)) (node (lf 6375596055) (lf 35738356244511) (lf 17114710206) (lf 17047126068))) (node (node (lf 13221568645) (lf 127005875298467) (lf 909391) (lf 3277119)) (node (lf 10403094675) (lf 35737416622125) (lf 1810525) (lf 3506557)) (node (lf 48930482233365) (lf 101716973658265) (lf 68726792478765) (lf 116558702215196)) (node (lf 18143888220177) (lf 105015911309487) (lf 3326211) (lf 12482895930))) (node (node (lf 1188959098322862084) (lf 10994736874783114616866) (lf 51133264076821) (lf 3195211)) (node (lf 46732801155093) (lf 3691421747) (lf 1135030266232471708) (lf 12483354682)) (node (lf 1269787) (lf 855787295844221098) (lf 974931) (lf 14362673238)) (node (lf 123705863938193) (lf 106115691421881) (lf 3260687) (lf 138551351017536))) (node (node (lf 253969) (lf 130303739125901) (lf 103367511432038939215151126) (lf 3244381)) (node (lf 117110136316053) (lf 169328347856932) (lf 123710025179297) (lf 1884167)) (node (lf 103914654638229) (lf 106115557138589) (lf 8255266875) (lf 15302230060)) (node (lf 12013854883) (lf 117111478853765) (lf 3391773) (lf 2080968)))) (node (node (node (node (lf 1335431) (lf 1884384) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 647245) (lf 3473717)) (node (lf 5436088337) (lf 7449600047) (lf 119311307448473) (lf 3408249)) (node (lf 118208171548823) (lf 855785096552530070) (lf 131407143526567) (lf 15436283928)) (node (lf 12819112095) (lf 34638576148511) (lf 1056893) (lf 13423263798))) (node (node (lf 13221798021) (lf 8486322024707295297670) (lf 14027391120) (lf 3408193)) (node (lf 12013723795) (lf 4362477613) (lf 1567303803253391388) (lf 10201653272)) (node (lf 10330573015638421454856) (lf 864792845495894168) (lf 139104127590573) (lf 15436316700)) (node (lf 10625473221738958618640) (lf 140200551866527) (lf 3514795) (lf 15302344762))) (node (node (lf 110512261111941) (lf 95669055742114) (lf 12544200348022960848916) (lf 3342667)) (node (lf 83418980732527781374738436) (lf 3959873587) (lf 15101321431) (lf 1105987)) (node (lf 10671595675) (lf 855786745484361882) (lf 679987) (lf 16912810108)) (node (lf 123708011454617) (lf 869299194305118384) (lf 3227927) (lf 14362001475))) (node (node (lf 647199) (lf 130304007577741) (lf 999917878962176150) (lf 3277151)) (node (lf 117110136283269) (lf 169328347742228) (lf 8302034753247350751392) (lf 2080775)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 1711438235534573676) (lf 100067638165556)) (node (lf 29140078338083) (lf 116561655931012) (lf 3178789) (lf 1867855)))) (node (node (node (node (lf 2483101701) (lf 16913301628) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 6241755205) (lf 3408183)) (node (lf 11879456905) (lf 16040468655) (lf 1008925627905540248) (lf 3506553)) (node (lf 6715326495144419672198) (lf 106115288719541) (lf 130857387704486) (lf 94568469331996)) (node (lf 12819095703) (lf 106115691405487) (lf 3162371) (lf 15033876534))) (node (node (lf 188423) (lf 828759099802173604) (lf 14430150867) (lf 3547567)) (node (lf 29138736029715) (lf 106114751783081) (lf 15101304989) (lf 1376391)) (node (lf 119307817394327) (lf 11585104751532957909018) (lf 1957999) (lf 12080971828)) (node (lf 123705863954589) (lf 9371810785588751483038) (lf 3211529) (lf 12885450816))) (node (node (lf 110512261243017) (lf 59926672416811) (lf 119311307415701) (lf 3424597)) (node (lf 99516339626131) (lf 12148170915) (lf 123710025162911) (lf 14227767303)) (node (lf 12550627475) (lf 139101174472891) (lf 1728691) (lf 102266124582956)) (node (lf 1335331) (lf 869298094524989600) (lf 3408153) (lf 16912449603))) (node (node (lf 1302673) (lf 8707709976289488486564) (lf 1777753) (lf 3342691)) (node (lf 7822230220957683957892) (lf 828761849185206420) (lf 1013430876934635680) (lf 94568200896536)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 139104127525053) (lf 13423247412)) (node (lf 99517145063587) (lf 127008023060679) (lf 3211559) (lf 117661971955796))))) (node (node (node (node (node (lf 286727) (lf 17047388244) (lf 286727) (lf 286727)) (lf 99517413531813) (lf 114912455614601) (lf 3326251)) (node (lf 95668115996806) (lf 1433647) (lf 123709622509781) (lf 3441009)) (node (lf 47832447049751) (lf 11437512784544503578662) (lf 130307497435301) (lf 10201096216)) (node (lf 6375612447) (lf 1564735) (lf 139104060407996) (lf 15302295604))) (node (node (lf 4630814725) (lf 100617059377319) (lf 663631) (lf 3391803)) (node (lf 1543675923) (lf 16040452263) (lf 1826971) (lf 3391869)) (node (lf 18143619768341) (lf 101717107875993) (lf 7181459499) (lf 10469531676)) (node (lf 18144022470681) (lf 140200686117047) (lf 3260675) (lf 105565599039546))) (node (node (lf 1368199) (lf 1400875) (lf 1728659) (lf 3211591)) (node (lf 46731190542357) (lf 797232803100295312) (lf 123709890928797) (lf 12214255623)) (node (lf 7969822186296669536392) (lf 105016045559963) (lf 892977) (lf 1638568)) (node (lf 106113677893785) (lf 1441222253865320480) (lf 3162383) (lf 15033958464))) (node (node (lf 95118293049477) (lf 97318390292621) (lf 990910679573102740) (lf 3490135)) (node (lf 117108525703317) (lf 12550824099) (lf 123710025212121) (lf 1835143)) (node (lf 88521223397517) (lf 139100906021037) (lf 206716776923224) (lf 116559775957036)) (node (lf 11208532131) (lf 1613893) (lf 3244315) (lf 1835208)))) (node (node (node (node (lf 1204357) (lf 138552827412566) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 972888033719779464) (lf 3375413)) (node (lf 2214731785) (lf 3154468903) (lf 119311441666201) (lf 3391859)) (node (lf 100615582834835) (lf 101717107859607) (lf 125909249589412) (lf 117657945423896)) (node (lf 6375858207) (lf 35738356211759) (lf 17114579134) (lf 102266795671606))) (node (node (lf 13221601413) (lf 127005875364007) (lf 1712209) (lf 3326271)) (node (lf 12013707411) (lf 3288719405) (lf 68725718556749) (lf 3539325)) (node (lf 10330320810210796666888) (lf 106115288604825) (lf 8389501005) (lf 117658213859356)) (node (lf 35736342732825) (lf 105015911309471) (lf 3350935) (lf 116560715481146))) (node (node (lf 92918464454789) (lf 10994736881380318601250) (lf 12544200349672429731908) (lf 3244363)) (node (lf 29139004465157) (lf 3959857203) (lf 1826911) (lf 12885426183)) (node (lf 32437539397651) (lf 855787295844221082) (lf 974899) (lf 1835176)) (node (lf 123708011454621) (lf 106115691421873) (lf 3326223) (lf 17047224384))) (node (node (lf 385041) (lf 103915728511141) (lf 103367511405016791359471638) (lf 3277149)) (node (lf 99516339626117) (lf 169328347856916) (lf 123709890961617) (lf 1884295)) (node (lf 121506572181645) (lf 139101174472885) (lf 2072701) (lf 15436447788)) (node (lf 12013887651) (lf 125907571875973) (lf 3178785) (lf 14227767375)))) (node (node (node (node (lf 1335443) (lf 16913268860) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 876623) (lf 3506485)) (node (lf 10805715085) (lf 11879702699) (lf 123709622395033) (lf 3424633)) (node (lf 118209782161559) (lf 828762948696850582) (lf 127008828350631) (lf 138548666662936)) (node (lf 14966595743) (lf 11732417495893935505438) (lf 8658067521) (lf 12214460470))) (node (node (lf 7231862348606289805445) (lf 92919941079177) (lf 1728595) (lf 3440961)) (node (lf 12013756563) (lf 4362477585) (lf 1567320846287601692) (lf 10469212167)) (node (lf 10330573015638421438472) (lf 1531963) (lf 16913375460) (lf 138548935098396)) (node (lf 10625612834976808796176) (lf 140200551833775) (lf 3547567) (lf 15436562490))) (node (node (lf 92919001391241) (lf 102266259734699) (lf 12544200349672429617172) (lf 3244369)) (node (lf 86321931657363) (lf 3691405347) (lf 17114603743) (lf 1638407)) (node (lf 102814874558611) (lf 106115557187765) (lf 13651140118577370775602) (lf 2080936)) (node (lf 123708011454609) (lf 869299194305118368) (lf 3277079) (lf 1835075))) (node (node (lf 647215) (lf 130304812884133) (lf 972895731106496662) (lf 3318163)) (node (lf 6641530511650192507012) (lf 103915996881045) (lf 1013431976714764448) (lf 2080903)) (node (lf 8117288054694580748428) (lf 103915996946589) (lf 1711438235534573660) (lf 102266661453876)) (node (lf 29140078338053) (lf 125357748953220) (lf 3195173) (lf 1884239)))) (node (node (node (node (lf 4630585349) (lf 2080996) (lf 4630585349) (lf 4630585349)) (lf 1324083581831888902) (lf 7315497029) (lf 3424567)) (node (lf 14026940553) (lf 11745452199) (lf 1827037) (lf 3539321)) (node (lf 7895918115861830975622) (lf 101717107974313) (lf 127008761233574) (lf 98966515908636)) (node (lf 14966579351) (lf 106115691405471) (lf 3187075) (lf 15302311990))) (node (node (lf 319495) (lf 792726454291169416) (lf 1745107) (lf 3178821)) (node (lf 46730922074131) (lf 106114751766697) (lf 16980353237) (lf 11543085063)) (node (lf 119309428007061) (lf 11585104751532957843482) (lf 1648378493627121710) (lf 12215189558)) (node (lf 106113677910169) (lf 1581121) (lf 3326217) (lf 13423345728))) (node (node (lf 6198790635083801870468) (lf 59926403964965) (lf 990910679573217476) (lf 3490133)) (node (lf 117108525670547) (lf 12148170899) (lf 140202833862815) (lf 14228185172)) (node (lf 837756402579759250) (lf 103916399665325) (lf 15168323762) (lf 105564659515436)) (node (lf 2617548835) (lf 565315) (lf 3424537) (lf 2080835))) (node (node (lf 1433745) (lf 8707655931444491223180) (lf 5973401685) (lf 3244399)) (node (lf 1237015) (lf 846776247694688404) (lf 1594332548849745954) (lf 98966247473176)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 16980476124) (lf 12080242740)) (node (lf 125905424130211) (lf 117661167575174) (lf 3227943) (lf 15034122324))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117a413c2b50789 0x1554184482987d6 0x7a412a482b88da 0x7f4106801883d3) (w 0xdc40e783d8905b 0x7340de8086905f 0xd941a482809063 0x20d635486109067)) (q (w 0x1aa434a48378d2a 0x15d241dc6a71073 0x16cc309483d8ad6 0x2106262857e907f) (w 0x10642d186910c9d 0x1fc1dd48438016 0x1aa432d484580fa 0xe9c1d8837e908f))) (q (q (w 0x18ee2db863a9093 0x11ea425c2cd05dd 0x16942d1447b8886 0x1722426c00b0b4b) (w 0x2c03c85a10d46 0x1a5c34c8636909f 0x186a429c3c710a3 0x215e31988558d62)) (q (w 0xf5242cc4470abd 0x1aa4353485b8652 0xf1c42fc63510bb 0x218e16782ee90c3) (w 0x1aaa432c5b50cbd 0xf9c2294867907e 0x15d412e83c490d3 0x1a9c31b886b8676)))) (q (q (q (w 0x16e42d885b30c4a 0x70c0eb80868b73 0x6fc0e8808690db 0x1e42d785ce837f) (w 0x21be03282848b9f 0x16ea438c0f305fd 0x1e402685c70d42 0x21ce34685568b77)) (q (w 0x15da43ac1d3010d 0xfd428748778962 0x118243dc50310f3 0x185a43ec0db0882) (w 0x1ac4352487f90ca 0x220e35485dc9103 0x221e09988858c22 0x1862444c43d08e5))) (q (q (w 0x120c3f2488b8b6e 0x1a542dc8696911b 0x157a2dcc5670d26 0x1a6430f488f887e) (w 0x224e21e84749123 0x6244ac2e50031 0x47244bc0e101ea 0x147244cc1990166)) (q (w 0x1a6434b489b8a02 0x227e0188018913b 0x62311c5b70c45 0x38417d48a181c2) (w 0x10f423b48a385be 0x229e42f83ca914b 0x160a454c4c508c1 0x12fc2c148ab8996))))) (q (q (q (q (w 0x22be2638460915b 0x22c62ac84590a1d 0xc4c18b819d023d 0x1724351864c9167) (w 0x176a45ac0790832 0x157a45bc61b0d62 0x1a842e948b98a06 0xcb410782408ba7)) (q (w 0x22f626b858a9177 0x22fe195832d0e85 0x23063a181d50e9d 0x230e24b81d50291) (w 0x1812462c36f0b05 0x204a2f4c5e90d02 0x62302c7c903aa 0x110405c48c78d9a))) (q (q (w 0x232e06d80189193 0x159a466c6df010d 0x23462cd88cf88fe 0x234e196832f0ef1) (w 0x1a5246ac2070ed9 0x1a8c30148d7908e 0x125406d81468c07 0x236e41a863491b3)) (q (w 0x8ea2c0c5350b01 0x237615f82070652 0xbea304c6990c11 0x238616f88df81b2) (w 0x1792304c6090c25 0xff428f45e58d46 0x23961fe841091c7 0x114a473c4b10af5)))) (q (q (q (w 0x118a474c47f0872 0x232e2ac85031196 0x1182475c1d50285 0xb7417c48ed887e) (w 0x23c61d0834e91df 0x21a479c1fd05f1 0x232c28748f5857a 0x1a2c30548f787d6)) (q (w 0x88c17183168c17 0x23ee0ca808691f3 0x19ec35648fd8536 0x89c1d183188d5b) (w 0xe7e1cf808691ff 0x197c2da861705e9 0xe9c2c6490188a6 0x241616682f09207))) (q (q (w 0x164a483c3eb0a1d 0x15442bb49098a32 0x15ac2bb490b88aa 0x243e1c487b2921b) (w 0x6406d844108c5 0x12541f588f703fe 0x244642883ca91ef 0x22b2489c3fd08ed)) (q (w 0x65c2c7491586ce 0x24661bc82f8922f 0xc5248dc22b0481 0x1aa42f6491d8772) (w 0x1d4c1fe874c8bdb 0x14d4285491f8ac2 0xbfa491c2151243 0x20dc48249258402)))))) (q (q (q (q (q (w 0x24a62808508924f 0xf2a495c3730b05 0xa84043492d91b6 0xba41738018925f) (w 0x125c0e481489263 0x24d626b84f69267 0x21a49bc87f08a5 0x79c1224939844e)) (q (w 0xeac043493b8486 0x9441a8493d8752 0x7243e3493f810e 0x250e2b088089283) (w 0x13244a2c37b0b05 0x25263888717128f 0xc524a5c4c90b05 0xda42c1494d8762))) (q (q (w 0x254615c8086929f 0xd3c1a98195125d 0xe7e1ce839e925f 0x50a2d7c5af0ca9) (w 0x94c1a949538392 0x255e26d84f692ab 0x22524acc153010d 0x136c2c7489585c6)) (q (w 0x257626d87ce92b7 0x257e1d983b5010d 0x20624b0c1530345 0x7040cb81950b1e) (w 0x258e4888566832f 0x196c22949658ac6 0x258c31a854d0b62 0x83c17e45b18796)))) (q (q (q (w 0x25060e3894092cf 0xd324b4c4df0b1d 0xe2419e496b875a 0x193420c496d85aa) (w 0x25be0d084aa8c9b 0x161a4b8c5030a15 0xfac28445878a52 0x25d6128895892e7)) (q (w 0xd3a4b5c25112d5 0x25ac0438153075e 0x25de272808692d7 0xd324bcc5530aed) (w 0x125c4a9497b84a6 0x1aac32f890a92fb 0x184c30b85b30b6a 0x16d634c865c8b67))) (q (q (w 0x6e4043465d8d56 0x11b24bfc1c51217 0x156428f49818872 0x1aaa4c1c3fd1226) (w 0x219c2ba49858d32 0x262616782ec930f 0x10624c5c1171225 0x21a2cfc59f0c96)) (q (w 0x163a325c0a1053a 0x165439b498d874e 0x14c1f6840e931f 0x264e07584629323) (w 0x21a440c8810c49 0x84428749958226 0x1c6c28083eb11ee 0x11fc37c872d0e66))))) (q (q (q (q (w 0x23de39a86b90906 0xfac22f84e90815 0x11ca4cbc43d1112 0x21c00c84dd088a) (w 0x1044207843307de 0x1cb424286f900ba 0x147c1128229132e 0x1ae4399871b0a02)) (q (w 0x11ca4cbc3fd08fa 0x266e26a89998886 0x1cd447b89970e5d 0xf442c148f78e62) (w 0x12ec26b84f70b1e 0x16543928737132f 0x1c842b185670b36 0x147c153822b0a8a))) (q (q (w 0x1ccc38d85010a36 0x151639a88f70e62 0x1c9439b89970e71 0x15842b3859b0b2a) (w 0x151439a83fd0e5e 0x13e22a2c8f70e62 0xeac1e880870866 0x1c942c5858f0a82)) (q (w 0x160c26b88d10e6a 0x1584248872d0d72 0x1cc42a2848b0e5e 0x263c39884bb0e72) (w 0x122c39785610ace 0x151639888f70a8a 0x23de10883f10a1d 0x241a2a2c5450e51)))) (q (q (q (w 0x10fc232498f8a02 0x80c00c4997897e 0x1a842e8499d842e 0x35600580d50b3a) (w 0x9022e8c0a1010d 0x20ec2ba499f8422 0x1734340862c9343 0xf6a4d1c0790732)) (q (w 0x74416289a5865e 0xb841cd834e934f 0x198e35886629353 0xc2a4d5c0cd05e9) (w 0xf124d6c03d007e 0xe244d7c57510be 0x20dc17749b18ad6 0x14c42cc89b09367))) (q (q (w 0x140447149b5856a 0x26e608b8316936f 0x5140a480291129 0x21d24ddc117062e) (w 0xb41fa48758382 0x844016c2410a1e 0xfbc28749bd91ee 0x270633d85e0937f)) (q (w 0x270e14f81eb04b1 0x16a620c85a90ca1 0x88c18946518cde 0x26ce4d98566938b) (w 0xc524e3c0cd08a5 0xc524e4c117064e 0xad41e549cb822e 0x273e08b8476939b))))))) (q (q (q (q (q (q (w 0xf1a441c8830cb5 0x193c20c49d1835e 0x274e2b187a48c9f 0xbfa4eac119062d) (w 0xca417c49d7842a 0x8ac18949d9841e 0x277607982fa93b7 0x178a2e4c5c900f1)) (q (w 0x1a642ef45b78b6e 0x178635685e08bbf 0x21a2f1c36b05f1 0xc224efc2c30576) (w 0x22ca4f0c1050aca 0x197422848b38446 0x11424f1c5790cbb 0x196c17889e58aaa))) (q (q (w 0xb3417649e78c22 0x27ae2a8845093d3 0x103a4f6c3fd1335 0xd8417c49ef80ba) (w 0x27ce066813693e3 0x159a4fac36d0601 0x20e42b349f790a6 0xa9447d49f98d4e)) (q (w 0x12aa47dc317062a 0xb3418549fb897e 0xb6c1af82fe93fb 0xbbc442812e93ff) (w 0x280e32a84189403 0x26ca502c3290601 0x1aa432d80d113ca 0x1142503c5670d2a)))) (q (q (q (w 0x23fa43fc2ef10fe 0x14142af48ff8646 0x235e46b844e9413 0x8ac505c05d0485) (w 0x283e1458306941b 0x2a321c6910c85 0x5fa508c6a10b3a 0x26ca509c065038a)) (q (w 0x16c1214a1592f2 0x28660ab8178942f 0x9ea50dc25303e1 0x26142bb4a1d84a6) (w 0xbbc2a58a1f8c26 0x15342ca8a149443 0x114430986990d56 0x33430b867b0cbe))) (q (q (w 0x278a511c4ad090a 0xbbc2a985550a62 0x12b424280cd1446 0x288e366808693c7) (w 0x2852512c9f90aed 0xbba50ac5671076 0x153c5104a1f943e 0x153443f4a15942a)) (q (w 0x165450a4a218a9e 0x28a611589b6944f 0xffc02ac055133d 0xc6428f8895022e) (w 0x267e11585010626 0xe9c515c49f0b1d 0x139402e8498945b 0x68e0d181450282))))) (q (q (q (q (w 0x45434a88cf1011 0x243435381a30d52 0x5c404387b30b2a 0xf5c15e835b02d6) (w 0x1b9c25689a707b6 0x15bc22484cd038e 0x97c4f4416b865e 0x1aac307833b0af2)) (q (w 0x186c34c86b10c52 0x50407f83090c3e 0xb1402b83dd02e2 0xeac3d980870ad6) (w 0x5ac1c383a10752 0x28b43ce8563059a 0x71c37384ad065e 0x1d3c2b78449099a))) (q (q (w 0x5ae4f187c70e22 0x8a40d1c5410a39 0x126621c846e84bf 0x13962bb8551089d) (w 0x1a6435486ab0cb6 0x15ea2bcc6970d2a 0x50230fc65f0d5a 0x21c0b880450086)) (q (w 0xe841d483ab0706 0x1ab619783db07ba 0x2432517c0570149 0x1ab241dc5671076) (w 0xe841c18173145e 0x75419783db07ba 0x23920b9c56f05d6 0x1efc3e287cb00ba)))) (q (q (q (w 0x1a542b3847d08fe 0x158c2bd86a70d52 0x23963c885950a62 0x136c26f86e3010d) (w 0x28c623e847f09f6 0x21c02280430291 0x15ea519c4fb09be 0x28d62ca853113f2)) (q (w 0x163a51bc6630d25 0x158c51a4a39927a 0x139c36c8a389477 0xb1415e8a33092e) (w 0x23940ea832f02e6 0x5ce0b5825b095a 0x13ec06881cf0a89 0x1a5430c84db05de))) (q (q (w 0x11fc354863d0e1e 0x28d435386af08fa 0x14c42b182cd0af6 0x5cc38287010b2a) (w 0x5ce0b589e3095a 0x1c24472c4331471 0x21a51cc7050d6a 0x1744618045022a)) (q (w 0x13c43568435057a 0x5c41c146ad865e 0x269c1ee814b0742 0xcbc35682c500ae) (w 0xbba356c4ef09e2 0x45430c81430176 0xaa435780870c7a 0x10cc2c7858b0af6)))))) (q (q (q (q (q (w 0x165429882cd00ba 0x1ab436887910f7e 0x96c256856f05d6 0x13be27484ef09e2) (w 0x1f1437188e50fc9 0x278c23f8a3909de 0x13be0b9816b09d2 0x28d251cca3b0f35)) (q (w 0x28e62568a390ac2 0x28e251eca3b0f21 0x96c2b782eb0d5a 0x1c02356c4ad147a) (w 0x5cc27786ad1476 0x5ce0b589e3095a 0x1f143e5822b1375 0x13be19386d10ac2))) (q (q (w 0x13ea356c1170291 0x162416489bb8866 0x97c28e824310ea 0x8ac4cf805d092e) (w 0x1f243e587bf0a02 0x267e368832704b6 0x28e61db83b9010d 0x28ee23a855d062d)) (q (w 0x163c27484e71465 0xe9c4d383db057a 0x267e193899f03aa 0xf6c47ac2c511e9) (w 0xc8c2c784eb09be 0x267c38286b5074e 0x5ce0b589e302e6 0x13ae4f18a2d0e09)))) (q (q (q (w 0xb841aa801104a9 0x2ac1c184a301fa 0x2740a5814902e2 0x13a4273829d1466) (w 0xf5c1ed858f0b1a 0x5c61d3832503aa 0x96c224856f05d6 0x5cc0b584eb0e86)) (q (w 0x13ae0b9874289cf 0x13ea274c4e90b1d 0x1d34472c4db11ca 0x28d423e847f0e8e) (w 0x158c37d86bd1182 0x5cc27384eb0e7e 0x5ae4f184ad02d6 0x5ce1d283a3010d))) (q (q (w 0x17446181170f49 0x52c05d884b065e 0x5ac3ab805d065e 0x15ec357863d0c32) (w 0x75425685950a62 0x11fc51a44e7892e 0x5ac27388110ac2 0x125c4f644e7895a)) (q (w 0x1c6427387ce89d7 0x11b2273c16b13c6 0x127c239499f81fe 0x278e24783fd0942) (w 0x139e0b584e71031 0x1fb2516c19d010d 0x13320b5c16b09ce 0x502273c1c703aa))))) (q (q (q (q (w 0x44c49c4a33821e 0x114251ac3150626 0x13ac3e54a3d8872 0x12143e387c50e0a) (w 0x140428644eb88fe 0x12f43e3450d8416 0x10e422880d10e4a 0x1f2c25689e30f8a)) (q (w 0x159c34a86a90cb6 0x28fe3c8856309d6 0x1f242b985290a25 0x115c0f9855107ce) (w 0x1c14066890508a2 0x1aac30c865b147e 0x1a5434c863d0d52 0x12b42b386970d3e))) (q (q (w 0x16543c8856309d6 0x28fe088847489d7 0x10e423f88d70acd 0x21c15d83d891af) (w 0xcbc1ee4a41927a 0x239624588e49487 0xf62522c4bd0e45 0x1c62523c3590742)) (q (w 0x292e50a8a49890a 0x29362b085630f35 0x24c2527c4a3069d 0x128c527817500ce) (w 0x294e4ba828094a3 0x20224c2c9851219 0x29442664a5588fe 0x295e242871094a3)))) (q (q (q (w 0x154414285290ae5 0x5bc4f3845103e6 0x1a6435584ad0176 0x1a54354865b0d2e) (w 0x5a40dd893e82df 0x1ecc266837114a2 0x1a64355890d02de 0x295c25685670d2e)) (q (w 0x15bc22484cd06e2 0x24ee197893a82d3 0x1d3a0b7c16f0acd 0x35c07180191276) (w 0x16403284a302ea 0xdc4273807b0586 0x24ee2b78449099a 0x1aac49fc90d0f65))) (q (q (w 0x2052528c6970d32 0x29442b38a5513c6 0x12b41cf893d13a6 0x173249dc93b0dce) (w 0x139c1ec45cd8d02 0x24ec266837113c7 0x13ac2ca856f0892 0x29462b1879c9277)) (q (w 0x13ac49d82bf0e9d 0x5d249dc16b0ed6 0xb0c032816f0946 0x13341b8816f8396) (w 0xe7a52cc56f0892 0x12b452c893f0dce 0x159c34b86990d56 0x295c0b7493f94ae)))))))) (q (q (q (q (q (q (q (w 0x15bc22484cd06e2 0x5bc373816882df 0xccc1eb4169927e 0xbac0b48a59857e) (w 0x15bc22484cd06e2 0x1b9c043493f927e 0x24fc0dd81690576 0x15bc22484cd02de)) (q (w 0x165449d876b14a2 0x13ea0b4c16b09d6 0x125c2738433093e 0x127e1fe847882df) (w 0x1eea2fbc6a30bed 0x1e3a49dc4ad121a 0x3441778863059a 0x18f434a86190a8a))) (q (q (w 0x24ec35386af0d52 0x50a49dc93d073e 0x114006804301fa 0x5bc25e893b0026) (w 0x15bc22484e705d6 0x20be417893f892e 0x278e2b7844913c5 0x281c34b89850e45)) (q (w 0x139c4d249858ace 0x23943d849a58ade 0x1514068886294a3 0x1aa431e86950c32) (w 0x296e48686a70d5e 0x1d5c52d86cd14a1 0xd644c2847f134a 0x12b449f882f13c6)))) (q (q (q (w 0x1b362b7844909ce 0x20be02280431185 0x1a64355890d1489 0x1d3249fc4ad0d2e) (w 0x24fc23c856708fe 0x67427d88c3080e 0x20bc1cf80870342 0x15bc22484e707a6)) (q (w 0x25a43ab48c3892e 0x281c35c88c3010e 0x1b3415f82c30576 0x24ea461c4bd095a) (w 0x287a1e9c3d3105e 0x13a4518482f81a2 0xafc15d88c30eae 0xf4c2b7844909ce))) (q (q (w 0xf4e36682c3097a 0x29344e986c911c9 0x139c1e984e98ac6 0x1dca1e9c56f0892) (w 0x281c23f876911ca 0xf4c36084bd0e3a 0x11242b784e709d2 0xccc1ee43d3895a)) (q (w 0x14a428987328d9b 0x7cc2a883e70ae6 0x196c4f3845108ae 0x1a6435480cd0d56) (w 0x281c34b86950df2 0xe844ad48c38ace 0x1be40688a4b11cb 0x24ee23f84850e1e))))) (q (q (q (q (w 0x296c46184850e06 0x1c82461c4ad097a 0x158c274882f039e 0x230c256854f0a96) (w 0x13ac2ca816907a6 0x1a842f7416982d6 0x5a43f343d38b8e 0xf4e1e9807889d3)) (q (w 0x2902275c1690f7d 0xb0c1d0835912d2 0x12f439c83a107b2 0x281c2b7844909ce) (w 0x17be1ac84ad0ac6 0x281c2f784bd0d71 0x13a452284ad0ac6 0x1aac4868a0709d6))) (q (q (w 0x158c2b386970d32 0x23943f645ef895a 0x296a461c47f0fca 0x17bc46187ab097a) (w 0x13ac2748169095a 0x230e0688a148bdf 0x17be0b485ef0f29 0x158c49d8a070e51)) (q (w 0x5a427484eb097a 0x296c3d584ad0bde 0x13a40b484ad097a 0x13ae0668a1489d3) (w 0x13a60b484e90f29 0x13a20f6c1ed0abd 0x5ac0b487630b2a 0x13a6129801882d3)))) (q (q (q (w 0x17be1b282e112d5 0x2062472c2e1149d 0xc8c3a7493f874e 0x5a449f83d512d7) (w 0xf5a4c2c7c706e2 0x5cc0dd837112d6 0x1b9c16182bb010e 0x25ae0b487c7130a)) (q (w 0x1f1402e81171265 0x1f12499c47f0f7e 0x13be2b084ef091a 0x1f3a4c2c05d0295) (w 0x12f44b549a59472 0x278e19283dc92d7 0x279e1d386f702e5 0x5a450fc3b10f9d))) (q (q (w 0x15ac2ca882e9463 0x12b451887a7059e 0x15da518c96b0e4a 0x12145134a418cba) (w 0xff41538542944f 0x45c2c984790636 0xb843df87c509b6 0x28543d3847d08fe)) (q (w 0x13343e7859514b6 0x344518856f0892 0x12b40b4896b0e4a 0x28c451387049463) (w 0x25ac39280d1095a 0x28c626d8592944f 0x1124266816f0fd9 0x5020b7c3a70ade)))))) (q (q (q (q (q (w 0x114006804301fa 0x5bc0b94a458026 0x15bc2738325148a 0x1eea0b7c2eb0892) (w 0x5bc1ed4a4b94b6 0x15bc22484e7064a 0xe6c2ca8a4a82df 0xc6a527c4ad074e)) (q (w 0x2392528c045008e 0x2852472ca4f06b2 0x1c8c38180d1090a 0x12b44728a4f94b6) (w 0x2794177416f82de 0x18f435486190cb6 0x5ba32dc69f0d2a 0x4407e416f8b2a))) (q (q (w 0xc941ac83d693cb 0x16542568a4a94bb 0x29140438a5d12d2 0x139c16189e7064a) (w 0x15bc266816f0576 0xc520b7c2eb0892 0x121438744cd8236 0x165452744e788fe)) (q (w 0x25ac513816f11ca 0x1dca0b7c169095a 0x1124175876b02e2 0x121427541718ade) (w 0x165425681710dfa 0x5ac0b4816f0ebe 0x5ae4af87ce82d3 0x181a0b7c15b02f1)))) (q (q (q (w 0x148c12684190b5e 0xbb42ba81e1051e 0x9ea0b8c56b0676 0xd261b2817b0692) (w 0xd2405d81f31209 0x5ac1b280651426 0x159c34f863d0c32 0x158c368816909d7)) (q (w 0x25743e245af9282 0x181e23e847f09ee 0x1aac30c8171060d 0x1a6431e861b0c4a) (w 0x1a5c34f87a70d62 0x181c2b385af0d26 0x5a425787c71282 0x158c3e087bd04b6))) (q (q (w 0x13aa0b8c387059a 0x1b440b487c70c0e 0x181a275c9410ac6 0x1e9c41d87c71282) (w 0x158c0b4817109d6 0x16942f341718f22 0x62406981510016 0x218c17681e10152)) (q (w 0x1864184833b067a 0x1ac431e861b0c4a 0x15ac16686930d3e 0x5c62ca817089d7) (w 0x19c2d2c93106a5 0x6540cd817b04ce 0x56c0bd45af86ca 0x21c03280a10c0f))))) (q (q (q (q (w 0x1b441b285af8b5e 0x13ac2b348e58536 0x11f427b495d8ac6 0x6540d087c712ba) (w 0x5a447287a70776 0x5843c887bd0d9e 0x16540b8829b070e 0x43422380b882e3)) (q (w 0x21c00c815301ae 0x19c12882531262 0x2e61b2828504fa 0x2e2086c0bb02dd) (w 0x2e61b2828500ca 0x241400c81f31439 0x284c05d80d701c6 0x9ea0d0c36500ca))) (q (q (w 0x23961b2817b12ea 0x9b44aec9310699 0x2e4472896b80ce 0x82c21988e586ca) (w 0x1d0c27e87bf0f92 0x25d6368856708fa 0x5a40d086111072 0x6863e385630da2)) (q (w 0x18f430c810d05e1 0x23940f989750d3e 0x1b440b487c70342 0x4361b282cd0ac6) (w 0xa0406b80e309d1 0x6861b280651426 0xa061b28a5302f5 0xa04033826b12b9)))) (q (q (q (w 0x2e61b280b90342 0x38c00c893112f5 0x4320d0c36501ae 0x10cc3df410d9282) (w 0x1f2a140c47d09fa 0x18c433e44e993da 0x14ac00584ff0b5a 0x155c2ba82ed03c6)) (q (w 0x18f434686ab0c32 0x30c22586b10d32 0x1a4c34b869f01a6 0x158c2b3883b1366) (w 0x1f1a27fc56b059a 0x1f143df847d09d2 0x1b3c3de84ff08fe 0x43608687a709d3))) (q (q (w 0xe5429381510681 0x189425784eb0832 0x19542b586930d62 0x1a442f385ad0c62) (w 0xbb40f1800b0b46 0x218c06180d3059a 0x13ae34f863d0c32 0x5fa086c5950219)) (q (w 0x1b441b281690342 0x99c033895c8343 0x25040d0426786ca 0x436368810d04ce) (w 0x13ac0d0c6b110e5 0x26cc41d86930896 0x15ac16685630ace 0x1e9c2ca84e889d7))))))) (q (q (q (q (q (q (w 0x4363c88171021a 0x7cc1a4806502d5 0x1a7c31e8619120a 0x158c36881690ace) (w 0x1c142ca80cd090a 0x20c41d987ce82d7 0x5ae368816b0f8e 0x5a40b5829b0b5d)) (q (w 0xd3a0b5c3650da2 0x64498817182ae 0x9f4142825300ce 0xd94303425386ca) (w 0x13fe1b2896a89d3 0x149e12888310f8d 0x94c27f827b09d2 0x18f430c890503e6))) (q (q (w 0x1b440b485670d3e 0x1c1406684850ac6 0xd422d1c59506ca 0x9a61b2826902b6) (w 0x7cc13485270505 0x1a7c31e8619120a 0x33424285630ace 0x1654368826706ca)) (q (w 0x5ac2d1826709d2 0x5ae38286d102d2 0x5ac3d3859509d5 0x5840868705090a) (w 0x1e443e087bd0d9e 0x5ae1058742821b 0x14a41f387c90a26 0x1aac258857b0b66)))) (q (q (q (w 0xb3417786130d32 0x1e44086872501a2 0x9a650f810d8b2a 0x9a405c84ff0c0d) (w 0x2e61b286d102d2 0xeb41d78281010d 0x50a134c7c70da2 0x101c153823313ca)) (q (w 0x11e42c9844507fa 0x1f3c26d84f508ea 0x9a418a831b064e 0x1efc3e387c5022e) (w 0xbac50a847d08fe 0xb8436881690892 0x9a639284b101a2 0x1f3a05cc10d0172))) (q (q (w 0xeb418d82a71462 0x1f1c3e28875022e 0x12c40688a1508fe 0xb8436889410e4a) (w 0x2e62ca80b9021a 0x26cc141c4ef0e85 0x1a541418566880f 0x53419e86270d52)) (q (w 0xb3c20380bb02ee 0xe1c3d380650502 0x1d0c193893282ef 0x5a40bb89a48503) (w 0x1f1c2b5810d0da2 0x210a0bbc0b90f4e 0x15d417681e30a42 0x1a3435586190aae))))) (q (q (q (q (w 0x1a7c35886990c7a 0xb3c2b386930d2e 0x242418d42838ad6 0x136c23a84790aba) (w 0x1f143e58117091a 0xa0a203c5610f9e 0x26cc06980c30896 0x1b3c14084af059e)) (q (w 0x1d0a140c7c10f7a 0x218c05d8145064e 0x1f1431e81170c32 0x243423e847f0d5e) (w 0x5dc20382811076 0x2e43d387c7021a 0x1c942588a5a82ef 0x2e43d381770507))) (q (q (w 0x167435085f482ef 0xa0a277c00b03f2 0x2e43d381771282 0x55c07d40b98b2a) (w 0x5de0bf817b0062 0x21c141c0650692 0xebe1d683af06ca 0x14a413f816b0f91)) (q (w 0xcec2ba8065048e 0x1f3c31286ab1472 0x183c30986b10d32 0x1e9c167856b10c6) (w 0x5a422482eb075e 0x1c14066810d0da2 0x28520b5c3870172 0x9fe06684850962)))) (q (q (q (w 0x94e12984ff09d1 0x5dc135815b0695 0x5de170836504a6 0x14a41f389290f91) (w 0x1aac32f8575138e 0x153434c867b0f96 0x218c4d986130c2e 0x5dc3d382cf0ad6)) (q (w 0xbac13f872502d6 0x43436881690892 0x2e438280cd090a 0x7344d2416b8b2a) (w 0x5ac08686d10f8e 0x2e4382827f0e4a 0x94e0ad834e82ef 0x1c940bb836505c2))) (q (q (w 0x43405c870504fe 0x136c2a085928697 0x20c43e787c50f96 0xb3c4d987c70ac2) (w 0x1c940bb834b0f4e 0x33424286d104fe 0x16540b580b90e0a 0x28e416087428173)) (q (w 0x2e408686d10f9e 0x5de28181f082d7 0x1b4405c82670c0d 0x99e0b5816906ca) (w 0x2ec4be805d0e85 0x18f408b861910c6 0x11fc35787bf0f8a 0x101c140883b0aee)))))) (q (q (q (q (q (w 0x2b40bf42818ad6 0x9c4137899d02f6 0x14a41f387c90a26 0x1aac32f857508a6) (w 0x185c2a686990cf6 0x33417789b30c26 0x1f1c1408705090a 0x2e408686d102d2)) (q (w 0x1e9c2b582cf02d6 0x9a43d3416b84ce 0x9fc38284b114b6 0x5ae086816b0e4a) (w 0x1d0a133c0a111f9 0x1b443e388310572 0xc6a134c16b0172 0xb8443a81170532))) (q (q (w 0x11fc3d387c70f8a 0x1b441338a1514b6 0x9fc38280d10962 0x4340b582690e4a) (w 0x1d4205cc5950172 0x1941a4810d933a 0xe7c50980d71486 0x1ac4312416b86e2)) (q (w 0x218c19e860f04d3 0x1ecc166856b04df 0x4fc27b42718f3a 0x534253827107ba) (w 0x194509817b0176 0x9c60b5838706e2 0x18aa13fc3711485 0xd2619e82818c7a)))) (q (q (q (w 0xd2e486814d0d5e 0xebe05d844d02f2 0x1a5430c856710c6 0x1a9c35786a90c7a) (w 0x1eec167856b0aea 0x5ac1c383710a52 0x101e138893d13a6 0x159c0a683490d3d)) (q (w 0xd2605d83af02f2 0x5ac138893d0f75 0x9f406b810c82d7 0xcec0a6824702f2) (w 0x183c3588625067a 0xd242b582cf10c6 0x101c0b582cf0ad6 0x9c449e89d304fe))) (q (q (w 0x2e41b88169070e 0x1f7c27587ba821b 0x4341ec416b8ff6 0xdc44f180b906e2) (w 0xa0c1cf410d8172 0x13c11d427186e2 0x9fe12c827a84fb 0x1124175827107b1)) (q (w 0x43405c837102d2 0x186c4d6816a84e3 0x158c2b386930d62 0x5ae0b08a49059a) (w 0x3ec008820904fd 0x1940bd817f015a 0xbac0b5893d0752 0x2a0b5c3710892))))) (q (q (q (q (w 0x5ac1ec42838b42 0x43405c837102d2 0xdc417586cd04e2 0x5ea0b5c10d0172) (w 0x24f419e8065029a 0x1ac41ec8625070e 0x15ac43187a50c1e 0x1c043c780cd059e)) (q (w 0xdc40b4827102d6 0x9fa0b5c10d0172 0x2b407d80110062 0x5cc032817b02fe) (w 0x9c41ec83710746 0xdc40b4844905d6 0x4360b5810d0172 0x1d5a0b5c4b1140d))) (q (q (w 0x2e41ac8a43148e 0x9fe258882e84e3 0x153c2a585630e42 0xe8e2e680788693) (w 0x11b21d7c3fd13dd 0x13a621c8407820a 0x1ce227fc3fd0a35 0x2e4523816b021a)) (q (w 0x24ea0b5c10d0692 0x121452b86f90962 0x9c408680b902d6 0x9c625888c282d7) (w 0xd640b5839b07b1 0xc9437c416b8172 0xe9c43183db019a 0x18f439087390c32)))) (q (q (q (w 0x1514391869f09d6 0x9c435b87270e56 0x113430c88628693 0x1c8c34f8a5b0c7a) (w 0x255c3dd44eb8a8a 0x12c452d87b30f62 0xd2423e847f09d6 0x13ae4f585768693)) (q (w 0xd22290c433010d 0x2e40b4810d02d6 0x43602288988173 0x1ffa0b5c2a304a9) (w 0x11c11a434994aa 0x8c60238230846b 0x482119c0470465 0x11408e4121808a))) (q (q (w 0x48e0228122823b 0x18208fc045023d 0x10c02f40618086 0x42601e810880bf) (w 0x134a085c03d0215 0x109c21844d38856 0xfee02083fa8863 0x1342026c03b0099)) (q (w 0x10b429f44d18856 0xfa61ef83e8885b 0x22ea10fc03f043d 0x12544c8452780ba) (w 0x167621f89fa8a7f 0x27ca2d0c56111a1 0xee44b445a3890a 0x13a624084e88b5b))))))))) (q (q (q (q (q (q (q (q (w 0x28d22d7c03b0b75 0x169c00545bb864e 0x2e2d5800a8b4f 0x1e22d5c5cb00f1) (w 0x194c20c40798b8e 0x155e34785568833 0x199a2e3c68b0d11 0x1aa431345cb8cf6)) (q (w 0x155e35485568b9b 0x17ea2f3c63d0c19 0x1a8403c45f58d42 0x170e35185c280f3) (w 0xa0a2fdc6a30c81 0x1a8c32642838d46 0x183634886488c0f 0x17e22eac6910ba9))) (q (q (w 0x1a442ff45f98d22 0x169e34085a68bff 0x1062005c6770015 0x18c42df44198cee) (w 0x171631885c48b7f 0x17aa2ecc6310bb1 0x18c431745eb8c62 0x10a41f083fa8c23)) (q (w 0x184e36a801887f7 0x6230cc0490031 0x1b6c00c461b8072 0x189e36c80188c4b) (w 0x62315c6c10031 0x1bdc00c462f8d7a 0x18f637580188c63 0x62320c6b90031)))) (q (q (q (w 0x1b8c00c46498dde 0x194e36f80188c9b 0x6232ac6c50031 0x1b2400c465f8da2) (w 0x19de35a80188ccf 0x6233dc6f30031 0x1594274467d8dce 0x5760ae801889d3)) (q (w 0xc22340c2cd060d 0x15742324689859a 0x169625185a48d17 0x15d425985690c9d) (w 0xba4464468d8af6 0xb44169884c8d1f 0xb841d883548d23 0x1a6644687088d2f))) (q (q (w 0x1a2417788350c39 0x120c38846a1859a 0x120c32646a39012 0x14dc14246a78cee) (w 0x21a142c3f1006a 0x135c25546a980ae 0x189442746b1887e 0xd9443746b98c26)) (q (w 0x50c11c81448d9b 0x8e610e830b01fe 0x1b7e158852b1169 0x1f5c3f986e5109d) (w 0x1f2e4498a4c8ddf 0x11ba03ec07d058d 0x163a2e5c6210b96 0x13a41c3882f899e))))) (q (q (q (q (w 0x20e642a866313c2 0x11ca437c8c50ebd 0x37417d48738ab2 0x80417c488d85be) (w 0x17a4126489385ba 0x334177424d82a2 0x226606282ee8bd3 0x22ee3b4895b0ed5)) (q (w 0xfea461c19b12dd 0x142a464c5ab0c1a 0x198c2ed48d18a02 0x23960d787308bb7) (w 0xc5c0ce80ab023d 0x135c2c748fd8626 0x24b649688629213 0x24ce01e803b0265))) (q (q (w 0x170249dc8db0789 0x984031824b0b3e 0x236c176494184ca 0x25a6245847292bb) (w 0x17a24b5c0ad01f5 0x23143a1496f859e 0x2646109830092eb 0x26761f183e50341)) (q (w 0x26960d5838d078d 0x278e1f183df08a5 0x23a4228841d096d 0x19ac33a84d30872) (w 0x114a03cc0790746 0x1c7220ec451083a 0xcd2269c37906f6 0x19ae17f830105b2)))) (q (q (q (w 0x279616c831d05f5 0x27be1b7837b0e49 0xee01e803b0269 0x27ce4ce82d50f25) (w 0x27ee06e80ef0ced 0xc7616c831d05f1 0x1dd250ec6910c9d 0x15844c04a1f8ac6)) (q (w 0x289e24589569303 0xf1a518c3950611 0x10745014a358356 0x14422b6c5510ada) (w 0x6cc2d54a498a06 0x293e221855e9497 0x135c3a6848b09ed 0x6bc4b1874f0ac2))) (q (q (w 0x1d5c2c1837b0e36 0x21441e24a53890a 0x25d415a8a5294ab 0x1d4c28089230e76) (w 0x24b24bac7470ea2 0xad40b089410366 0x86c39d837f0036 0x143c13b852903e6)) (q (w 0xf9c2c1857f045a 0x271c20e873f0a3e 0x182c2a68563123e 0x185c30a89b310ca) (w 0x1d143a483bf12de 0x1cf416780cd090a 0x256a10dc5010e82 0x1cfc3a78277874e)))))) (q (q (q (q (q (w 0x24b62b085630e9a 0x33424287571366 0x1d0c16786fb0e96 0x1d1c3a887530436) (w 0x1d2c3aa89750e7a 0x22d210dc7410df6 0x25063fa87d90dd2 0x22d2434c0bb10d1)) (q (w 0x25d63b286bf0ec2 0x294e49989e31169 0x296e1f183df089d 0x1cc406e80ef0cf9) (w 0x6260c4833c94bb 0x297e1b6836b0e39 0xf2a328c6510969 0x8542f14a618366))) (q (q (w 0x1adc39388b48bc7 0xb540818a3094c7 0x29960c0833c9463 0x194a533c56b10ed) (w 0x1942534c0ef01ba 0xe1c4ad441b8836 0xe3453283c694d7 0x29b619a830094cb)) (q (w 0x192639a80dd0c91 0x29be3f383fd1011 0x159a4f6c48b13d9 0x14b450149a19342) (w 0xb7c2af4a718a66 0xe4c2d54a73888e 0x120451e4395872a 0xddc06e82fe947b)))) (q (q (q (w 0x1cd4077864894eb 0x29de10c862a8c93 0xc0416f82dd042a 0xdc43ac4a7985f6) (w 0x17ac5014a7b8e3e 0xcec19e852302a2 0x8c253ec33d0152 0x147c28d8231854e)) (q (w 0x15d443382ec94ff 0x2a0e1b687229503 0x118a453c8a70af5 0xfac2878a858ab2) (w 0xc541178994950f 0xc940b989958626 0x24d625c8934864b 0x13dc27e84df0a41))) (q (q (w 0x2a260c9811c8a43 0xbe249bc93705e1 0x2a2e10382db06be 0x25ea0b8c2e902e1) (w 0x5c433d897b85ce 0x7400f8936951b 0xa94153858c926f 0xf1c46d896e854f)) (q (w 0x12c432e8a66951f 0x171c31c465d818e 0x1e3c2b587a28c73 0x2a4e24a84629523) (w 0x118254ac20f1409 0x15742304a97897e 0x2a6e280851e9533 0x2a7610681fd118d))))) (q (q (q (q (w 0x157a54fc4bb0b05 0xc7c4594aa1815e 0x12fc2bf48b385ba 0x114444181309547) (w 0x3343504883835e 0x162c1548542954b 0x1992553c4d70b1e 0x10e4228846b108e)) (q (w 0xc2c45b81328ccb 0x2aa62618582916f 0x72c555c2c507b9 0x2abe1db8542955b) (w 0xbea558c3ed1325 0x10f422f4ab381ca 0x2ade10588d0956b 0x152255cc43908d5))) (q (q (w 0x2ada1e4c3c90c72 0x81c48c46398a6a 0x67c055811c9233 0xc7255bc47708e6) (w 0xc41204abb86d6 0x15a42ba4abd8052 0xac436f88b5157f 0x2afe2958abe9583)) (q (w 0x119c0f980bb05e9 0x2402561c3eb131e 0x234428481f307ce 0x256c3d949018a02) (w 0x1a4405e82ee958b 0x2b1e2e485ab0506 0xbd417680c90d21 0x2b2e07f83169593)))) (q (q (q (w 0x15d2091c19f0245 0x32c1414acd8aa6 0x3cc45740bf817e 0x22be2aa846e8197) (w 0x2b3e16e82df118d 0x111408e819d0b1d 0x47626d847308f2 0x134205ac0b50abd)) (q (w 0x14bc36f4ad18ce6 0x221c2f446df856e 0x120408282cd019a 0x15a42968574910f) (w 0x2b560fa8ac695a7 0xf5c1ea89170c95 0x71c5214917874e 0x26dc11884fe9487))) (q (q (w 0x6ec0434ad78a02 0x136c51d4ad98396 0x12341158327022e 0x158c3d8878f0f76) (w 0x17fc2d54adb8ac2 0x52c0c9814695bb 0xc9c089814895bf 0x2b8e04889a295c3)) (q (w 0x6c4572c2b70795 0xbbc2a7856695cf 0x18d431b8835113a 0x246e193891a95d3) (w 0x2bae2a083a90b19 0xc6246cc10f11b1 0xaf40b980870226 0x15ca576c32f058a))))))) (q (q (q (q (q (q (w 0x2b4255457393d6 0x11423d49eb888e 0x11ee00c864d0c32 0x237e16f832b11bd) (w 0x1742477c20511dd 0x186428f41918322 0x1746280821103fe 0x1c324eac2e513a9)) (q (w 0x902577c0d1018a 0x1862578c23d013a 0x12c451e4af385c6 0x5140148148947b) (w 0x22a624388a895eb 0x9120ccc199023d 0xddc1804af780ba 0x2bee16f865e95f3))) (q (q (w 0x267a57ec85d14cd 0xe6c1ea499f899e 0x10c023824295ff 0x228645084609603) (w 0x2c0e3e182b50ecd 0x2c163e282b50ed1 0xd3a34bc16b0d2d 0x1cca583c2db06c6)) (q (w 0x2902584c63d01ba 0x187c2284b0b8962 0x152230fc0c70962 0xb744794b0d8a7a) (w 0x7f4106863091e7 0x2c461088244961f 0xc4c121805b02e5 0x2cc0cc4b019602)))) (q (q (q (w 0x66611583168167 0x23dc078855908c9 0x271617189c49627 0x90a58ac2090489) (w 0xc4a015c23d0056 0xb2258bc227076e 0xc5a58cc23d15e2 0x2c4a58dc045008e)) (q (w 0x1392589c3f10982 0xbf2272c84710ba 0x20b6220882d0aba 0x47a58ec4bd0955) (w 0x11c18c4b1f85ca 0x150c2c64b21808a 0x2abe557858a9647 0xc4a592c3b10b19))) (q (q (w 0x8d20cec317033a 0x91428782990a02 0x440148abd0066 0x8d6139853a8053) (w 0xf541eb82bd15b1 0xb140278244964f 0x89c1d68312809f 0x18412043ad85c2)) (q (w 0x13340434b2995e2 0x1241ff44cd82e6 0x13362ad84cc87ff 0x5ce5938aad02e5) (w 0x2ab62ad822b1601 0x2c0617182e50ca9 0x238e1158aad11c5 0x147c16282bd0999))))) (q (q (q (q (w 0x133611583fd11c6 0xc4a13ec20904f9 0x2ab61cd88e385c2 0x1522593c22b1535) (w 0xd4a595c0950126 0x13420f4c39d03d2 0x15ea596c5cf0cf2 0x15442ba4b2f8a52)) (q (w 0x2cce1c483c69663 0x1a82208c0a30821 0xfac2314b358712 0x17e04f805e966f) (w 0x2ce6074820d05f9 0x8ca441c4b11105 0x55c318423383d6 0xd940bf817900ce))) (q (q (w 0x2b3e16d8ace9677 0x29a24fdc0e513f5 0x297c53d4a6981e6 0x1ac625c86b094f7) (w 0x29d24c0c47f1301 0xb0413e4a7585be 0x2266167889884fb 0x26f24c5c48f1315)) (q (w 0x2c6c47d405580aa 0x26f63958a6291f7 0x22ca531c3651519 0x4443d48b3802e) (w 0x5ce191817290f7 0x1ae2266c3230999 0x34c49b461b8c36 0x20ae2b2882a8d73)))) (q (q (q (w 0x1e2017c02f0509 0xadc56040798856 0x22a621e88a8850b 0x22ca46bc56111ad) (w 0x31c44148b3802a 0x24de03f85429107 0x502142c5990509 0x1422546c32f00ae)) (q (w 0x15642844a85950a 0x2cf60ad84aa9583 0xb9c28281fb1435 0xf4e1e981b49437) (w 0xc4c0f882a10779 0x111451f43bd833a 0xa6c04e8a2c947f 0x27602183dd07ae))) (q (q (w 0x15ca14dc25104f5 0xbfa2b9c84710ba 0xfc43454a2d840a 0xe761ce8350967f) (w 0xd940ad893112a9 0x21744bc82ee92ab 0x152c2ba4b41906a 0x5400889549687)) (q (w 0x2d1616689e092ab 0x4c250dc2251435 0x153c1824885910a 0x236c4254305861a) (w 0x236e0c58130861b 0x2d1e0ce83ad010d 0xbe25a4c32911e5 0x120c4b14b4b863e)))))) (q (q (q (q (q (w 0xcb457b4b4d835e 0x2d3e15988b495ef 0x27fa502c2071409 0xd8c17d4b51842a) (w 0x2d56087831696a7 0xc0210dc1a50435 0x110400c4b5781d2 0x2d6e102821916b3)) (q (w 0xd3a03cc0bf00f1 0x14c42ba41e983d2 0x2d7e259857a96bb 0x14bc2bd4b618a5e) (w 0x213e0ef884e96c7 0x2e2552c1051549 0xb844e44b65857e 0x2d9e1c483c49393))) (q (q (w 0x1da25b4c59b056a 0x119a5b5c80b0a6a 0x25741e5446787d6 0x26dc187849e92bb) (w 0x12f42218b3c861f 0x2dbe244882896db 0x14042e880551651 0x117c019846096e3)) (q (w 0x2dce1b488aa88bf 0x1cc25bac5d10479 0x163a5bbc4bb0986 0x128c0bf4b7989c2) (w 0x256c40b4b7b82ea 0x2dfe1738a0896fb 0x19f25b7c43d16dd 0xdf44554b8185d2)))) (q (q (q (w 0x2e0e1c389089157 0x10f45c2c4e108e5 0x16061be8580970f 0x2e2640287670e5a) (w 0x256a5becb7d101d 0x28e2557c4db155e 0x136c4ad858b126e 0x2dc25549378092)) (q (w 0x1404105850e9717 0x2e3e1728652971b 0x240a5c8c37d1551 0x12423b4903922e) (w 0xff45c34917808a 0x14a45404b938912 0x14044c7897303e6 0x157a5cac54b0a9e))) (q (q (w 0x5b407b4b9785c2 0x117c2c184f70156 0x121c26288a908ea 0x12da0b6c4db087a) (w 0xb844a644b78cda 0x222448f87468cdb 0x15843a684db090e 0x86a4a6c74f0eae)) (q (w 0x166c5108a8f095a 0x256c1c383b10e82 0x158c39f8743024a 0x1d3c3ab85610e9a) (w 0x25343a58485019a 0x1d3448f89688437 0x1d4456087470ac2 0x271c5a183e70a52))))) (q (q (q (q (w 0x185c41f88650d56 0x121410d85970bd2 0x1d3426d894d0e96 0x1d5c3a785610e86) (w 0x2aa210dc54d0a9e 0xff408e491f86ea 0x208c5ca87ec823b 0x24b43ab494d8b2a)) (q (w 0xb94579421b8436 0x25a6222855e925b 0x2a6a547c369069d 0xc6a560c22b125a) (w 0x2a3a579c3b105c2 0x2a3e1d882e102b6 0x140447b8ac10abd 0x2e541ff8a9a9733))) (q (q (w 0x147c015892c972b 0x2032015c55b0456 0x26dc3f34b9b8ac2 0x20243ce822b1026) (w 0x158c2b0821b102a 0x2e744f687ec973b 0x14e24f6c5611022 0x24245ce4b9f86fa)) (q (w 0x7641be8b049743 0x69421784330792 0x14f42c484f709e6 0x1f141c38491117a) (w 0x210429484c50b06 0x5b43e2859b0fca 0x15845ce812505d6 0x2dac480416d9742)))) (q (q (q (w 0x166c57488271016 0x1f143fe80cd090a 0x2e841c385610a9a 0xff4439851e8793) (w 0x14d43f445898916 0x1744560896890e7 0x8ac280850f0422 0x160c4398849173e)) (q (w 0x136c2c482eb0afe 0x12b410d8b9d0456 0x271c1f380cd1442 0x153c2f4861710ca) (w 0x16243f1854d090a 0xee40b683c909b6 0x8ac5ce89ed1742 0x253440f416d8436))) (q (q (w 0x14a4494881e8793 0x1aac4e38b4307ce 0x17a430b883f10ca 0x165c1e48807090a) (w 0x15342a787cf104a 0x2e5440543c982da 0x21262b0880f0b2e 0x1fa4439c43d1731)) (q (w 0x86c11588491726 0x1f1443987c89093 0xf240b6821b1092 0x14c43b448498ac2) (w 0xf9c294880b0a1a 0x219435589c71686 0x165c2f48617107e 0x153c40787fd09ce)))))))) (q (q (q (q (q (q (q (w 0x158410d81250a9a 0x22f624287e290e7 0x14a4298850d0ec5 0x1aac4e38b4307ce) (w 0x17a430b883f10ca 0x86c2a6854f0fc6 0x1fac3f48597117a 0x2e7443984db0b12)) (q (w 0x1efa439c21b0456 0x21cc3e284db0b12 0x5b41e485611092 0x5b65ce821b0456) (w 0x10f447b80b50ccd 0x89428b879f016b 0x136c24388890f96 0x2d21e4c563149a))) (q (q (w 0x1e7c2808b71002e 0x1f2c44483fd0792 0x158c52684db090e 0x4941988b9d0436) (w 0x2d60b689d305d6 0x1d6a08ec48b0239 0x2e841c38b8d104e 0xf9c41f863713a6)) (q (w 0x17a430b8865138e 0x166c10d854d0a9e 0x158c3cc84850f22 0x158c3cf816d016a) (w 0x2abc5cd40b582da 0x158c3d08b9d1046 0x137c58f40b5816a 0xc8c4c683190626)))) (q (q (q (w 0x2dc20b6c22b074e 0xc8c11589d5099a 0x274c4118811103e 0x2d410d81250dee) (w 0x5b452643c98ac2 0x133608e879482db 0x4940b684db131a 0x2e741e485630436)) (q (w 0x9dc3d0416d816a 0x158c1e4816d1736 0x17ba05acb9d016a 0x2d4388416d9426) (w 0x99c018823a8437 0xc60288af5028e 0xac55e82670281 0xc9c1158319062e))) (q (q (w 0x7140a5427780a2 0x145e02c80868793 0x26521e4c0590791 0x16ea2a7cb1b1472) (w 0x147a333cb1b1472 0xd940b6422d845a 0x1234221847482db 0x24dc23c47cb89b6)) (q (w 0x212608b848d09b6 0x199c043855b0345 0xf120d1c22b064e 0x1aa2432c38f0562) (w 0x1aa60a2814b022a 0x162a439c20b1241 0x85c288490189c2 0x8ac5768242842f))))) (q (q (q (q (w 0x24de27084749243 0x24724a6c22b15d9 0xfc44c9491d8226 0xc9c115831892d3) (w 0x265624688189327 0x27b654d892d062d 0x1d5c193822b15ea 0x158440889d3022e)) (q (w 0x265440f80b50e32 0x158440880b50e32 0x8ac13b89ec932b 0x2dd440f4277864e) (w 0x8ac4c989d504ce 0x45c4ca8757064e 0x274c38c86f71022 0x262a4cac561016a))) (q (q (w 0x165c40b49ed8886 0x2abe019850e9443 0x156c32680551015 0x264c18989c5021e) (w 0x15843a6822b064e 0xaac49d898895db 0x17448d824303e6 0x2b0249dc22b064e)) (q (w 0x2b062ad822b00aa 0xc5c2ae898b0fd2 0x45c3a783270456 0x266210dc21b1286) (w 0x123c1fe831789c2 0x25de4bb858e9287 0x86e2b1821b0f39 0x2d42b08aed0e1d)))) (q (q (q (w 0x1d3408b87ca9317 0x26542b080b50df6 0x24ec3f247cb8436 0x262c1c383b115b6) (w 0x2d438787cb0b36 0x265410d85610f8a 0x2c8408981a29277 0x24ec1d38993134e)) (q (w 0x158405a870f064e 0x1c220d1c7cb132a 0x68c4ca84db0b12 0x2d43e5822b0436) (w 0xc9c2468a3a8b13 0x68c26d8589022e 0x86c4ca87cb0456 0x1c044a187948347))) (q (q (w 0x68c4ca8a4d016a 0x212440a41a38ac6 0x2e6c41187150f42 0x2d605a85630346) (w 0x29f20d1c5050459 0x130c0bc41898312 0x8b621f8b3c8437 0xf402084990dc1)) (q (w 0x1c5621488c88b13 0x195206ac0a701a9 0x3fc4c047cb81c6 0xc6c0f5834c9093) (w 0x145e021851683d7 0x8ca0dcc1b902e9 0x24e418c4233853e 0x2ba41e2429f9642)))))) (q (q (q (q (q (w 0x24e651b85669193 0x7140a0493b9302 0x242c0a0494380ae 0x242e02880e31286) (w 0x250e0fe820d0c99 0x262e07180d70cf9 0xf1404982ad07a5 0x83433e4993878e)) (q (w 0x89c11d499583fa 0xae416080869333 0x273a4d3c1fb0476 0x23ea4e7c55d125a) (w 0x51e0a381450136 0xd8c17c4a37822e 0x6e60a981b89477 0x103a53ec3670eb1))) (q (q (w 0x246a56dc05d07d6 0x7c2576c22b0ba2 0x271428183bd068a 0xad44b143458446) (w 0x864102862e877b 0x2e4e0338b7a963f 0x8c204ac09507a5 0x79e28f851b03ce)) (q (w 0x2d4a10dc15b0435 0xfc182423185b6 0x344425403d807a 0x146e2808922807f) (w 0xf1a491c21305fd 0xdf43ac4b53861a 0xba442c4b9586f6 0x2646074899090b3)))) (q (q (q (w 0x10ee21c843b0211 0x5d40bc826b0b49 0x16962ea810884d7 0x86a14dc2b90535) (w 0x83c17c421b86d2 0xcb45594b9d865a 0x2e7e0ef821e9567 0x3941e48adf010d)) (q (w 0x214e42985448793 0x160a54bc43f152d 0x238433e4ba186ce 0xb7c06c82fc9747) (w 0x2e9e4ca8300974b 0x1a04049828b109d 0x2592427c3c5078e 0x3ac4654ba98566))) (q (q (w 0x263c5ad84629757 0x29c4274b5b87d6 0x2be2427c0230d12 0x271c3834af981ca) (w 0x2eb61f183df0fa6 0x2c622fdc5fb07d1 0x28741774baf8456 0x2b4c5a74a1d906a)) (q (w 0xdec47989fa969f 0xb6418f89189763 0xb6418f82fa9233 0x23cc52e82fa9767) (w 0x4ca5dac2d9063e 0x11d25dbc4990bb6 0x2c225dcc4450232 0x2c26399876d12aa))))) (q (q (q (q (w 0x2eee1af821505f1 0x1d5251dc2db1475 0x155a5dec7a3063e 0x8144b84bbf83c6) (w 0x2f060d985c892e3 0x1cec10982010c5d 0x7f4106862a9787 0x11425e1cbc3040e)) (q (w 0x2c7a5e2c43908fe 0x8343204b1f841e 0xd8438d4bc78e36 0x81c57c4bc98e82) (w 0x19ea57cc7330eda 0x35c3e54bcb83fa 0x1f2e02b814a81af 0x625e6c85d10ed))) (q (q (w 0x217c43b4bcf81de 0x217455f8a1c90bf 0x17862f08130943b 0xddc18088ef0c91) (w 0x1a4239ac735042a 0x10c42a44bd1804e 0x2f5605d8a3697a7 0x292a5ebc1e5043d)) (q (w 0x61c1e94a4b8356 0x31c2f0887697b3 0x3bc32645e1835e 0x1326264894e8c9b) (w 0x1a445638a4b15c9 0x2b9616685e890ef 0x94a5e0c1ab1781 0x2f761b08bdb85b6)))) (q (q (q (w 0x258a5efc4850acd 0x25d41428be18366 0x217455f86bf0ec2 0x2a2a5f1c5670d2a) (w 0x3fc24c4be5863e 0x21de168887697cf 0x28a640e8a290fd5 0x2fa60d780c70261)) (q (w 0x155443b802708a5 0x222c31d89b31356 0x159c34a88470d3e 0x27da43bc0cd090a) (w 0x6c41e549f7835e 0x11408d808697d7 0x2fb616982ee8237 0xd8c53e4bef8186))) (q (q (w 0x2fc602b823a94fb 0xc9c40d8a0d0fd1 0x2ec65d88230941b 0x2d22502c36b1409) (w 0x39406b4b4986de 0x1a0605a868081af 0x2a32344c0b50d11 0xcb459c4a8d83a2)) (q (w 0x2ac624a8ab09673 0x143a020c0410e29 0x2d459a47158a02 0x2a962b28aa4966b) (w 0xeba02ac50100a9 0xc9c33343af891e 0x269e00a89a68ccf 0x2be2485c00d1215))))))) (q (q (q (q (q (q (w 0x2d44d94af9865a 0x1a8605a86a09367 0x2cea014c2110051 0x2c6c5a34b3b92aa) (w 0xc60068030968f 0x2520f5c2e303d5 0x2d45034095884e 0x281e2b08b4c884f)) (q (w 0x27da490c3231241 0xb8c1a249f7816a 0x2d3616d8bba868b 0xd125a3c2e1168d) (w 0xab45a7434583fe 0xf140498bd8969f 0xd9c38e4bbb878e 0xb6c5594bd986d2))) (q (q (w 0x2a741804ab386d2 0x2abe5578878953b 0xc525f9c20713fd 0x46444f4bf5863e) (w 0xbe417d88f31642 0x66208cc31f17ea 0xc7c4ed4199863e 0x2c8641384d2913f)) (q (w 0xbf25e5c20d1795 0x625fac0e90432 0x2eac5434035806a 0x2fde1f58bab920e) (w 0x2fe616d836113b9 0x2fee22f80df0031 0x2782450c45f1141 0x3c433e48af915e)))) (q (q (q (w 0x3c40bf4bfd81be 0x2fee5fd846097ff 0x2d4e0d780c516a5 0x22ba600c0c50d41) (w 0x22be08288550cc6 0x27c2438c36110e1 0x27c6170820f063e 0x12aa438c2db10e1)) (q (w 0xd8c54f410d821a 0xd841af871c9807 0x1c7c1b28758980b 0xddc39d4c07980a) (w 0x14144504c098e36 0x140c44b4c0b8ab2 0xfac107850f150e 0x303e1038334981b))) (q (q (w 0x304616c83211395 0x1ede3db889f0e81 0x304e22985551365 0x3056009800d0ced) (w 0x305e3c483fd0f05 0x2f1e3918bc71475 0x2f1c55980e51539 0x2a7619688e111e6)) (q (w 0x213434881f505d9 0x30660fb82f49567 0x30765598c1b81a6 0x256260fc2530e35) (w 0x256612887210d92 0x1d6a5e8cbd11355 0x27c638e876d13e2 0x1214610c2b712c5))))) (q (q (q (q (w 0x1d6c44f876e9847 0xd3c4ac834c984b 0x30941038301063e 0xb6c1c38c230ac6) (w 0x256604480bb180a 0x5c42f78bc314d9 0x301438d873b0d7a 0x49404489590bdf)) (q (w 0x256605d8387077e 0xa145f189d70fb1 0x29b62b3869510ba 0x29b45b1c4af16c5) (w 0x159c34a885d0176 0x1a7c2db803b090a 0x301416d89630ace 0x275c3744a6d890a))) (q (q (w 0x29b42b189a30d7e 0x301416d833712b2 0x2f943cf49598176 0x27c4536c2db13ae) (w 0x2f8e05d89f1980a 0x2f9660282db183d 0x27c45f24be397c6 0x25641c88be297cb)) (q (w 0x107c2d44959870e 0x15ec2728a5b0ad2 0x296e42e88470aee 0x278c5f1cb630509) (w 0x16dc423885d0076 0x25942b3869f0d2a 0x17ba4f1c4850ac6 0xefc092808913e2)))) (q (q (q (w 0x1afc53686ba8bdf 0x17be60285ef0746 0x270434e82530a89 0x301416d8091026e) (w 0x2afc50149f1890a 0xf7c520885d095e 0x16c42a5854d0c6a 0x12144f889630796)) (q (w 0x3bc4aa861a93e3 0x1c35f86b701ba 0x27c41d18001000a 0xe6431686110bde) (w 0x256419b838713c6 0x159c2a38b428003 0x217431b869d0796 0x4c42ee85df1382))) (q (q (w 0x256424280010316 0x1620e88b48003 0x2c2449489710c91 0x2ec07785b107ce) (w 0x15145a1852917ca 0x18d442e848512c6 0xe3c1e58637113a 0x61c38001051a)) (q (w 0x1e063839113c5 0xec09b80910745 0xe643168a5b0bba 0x220a2d8c4b1018e) (w 0x18d22f0c5e10aa2 0x16c431683cb14b6 0x62c25880070732 0x2f32003c4850bc2)))))) (q (q (q (q (q (w 0xf2c4b186350a96 0xcdc2428007051a 0x158449d40018002 0xe6615a8000800f) (w 0x18d42a5885d16b9 0x41cc83cb12c6 0x12a42af4001890a 0x16c6299857a8733)) (q (w 0x181a2f0c36104a5 0x134424c867307c2 0x12041c884e9020a 0x1bc14a8bd28bdf) (w 0x18b6253858e8c37 0x2cb2324c67509a1 0x18a34ec4e90b12 0x8613182610042))) (q (q (w 0x18e2578421089d 0x16c2130c2530e71 0x1b8445a4883895e 0x17844de493b8faa) (w 0x1a5442e8ad31106 0xe1c1c785630ace 0x6cc0d581af05b6 0x1d3a2f0c4850002)) (q (w 0x94a4acc815113e 0x824f1c2db070e 0x1cba4f8ca030b8a 0x278c520c8e512b6) (w 0x278e1c38001035e 0x296e411889f0ead 0xb6c1c389e304c1 0x27c24f1c001035e)))) (q (q (q (w 0x179c42e8ad31106 0x268c34f86950522 0x1c9c35b85450a62 0xcdc2f089e306c2) (w 0xf040d981ab035e 0x14c401045e18002 0x1e4c2e2ca030b8a 0x220c569869f0bce)) (q (w 0x15842b3869510ba 0x7ac12a49e3890a 0x2cc1a6825b13c6 0xb6c1a7812508d2) (w 0x17120f5c1b3035e 0xa440f583610e4e 0x220c2f789a3050e 0x179c42e858915a6))) (q (q (w 0x1a4c34f86950cc6 0x178423485610ace 0x6ac0d78337070e 0x121400083c10366) (w 0xb6c602825283d7 0xa1e0d78a4104a7 0x198c14384690d39 0xe3c2b185670d26)) (q (w 0x40d981ab070e 0x2e5a2e2c1eb090a 0xc7c119858d0a2a 0x94c390866d15e6) (w 0xa1c23480b30952 0xd341a781250b8a 0x40d781eb180a 0x301413082db070e))))) (q (q (q (q (w 0xe1c00081af03d6 0x158c2b3400185b6 0x8ce077892283d7 0x2129c4a50abd) (w 0x24e455c40018b32 0x2d0c2b342618ac2 0x1a1c143c85d113a 0xad429885490d0a)) (q (w 0x2c2c2a58664894b 0x2f7439580c70962 0x256c3f884390902 0x1fcc3fd842b0852) (w 0x61c380010b32 0x92c12480bf0009 0x98c0318020800b 0x6cc5e085c3000a))) (q (q (w 0x1aac2da86af0bce 0x2592002c56b0aea 0x2afc14288b50366 0x158c2b3869510ba) (w 0x21745b18597090a 0x12142b185670d2a 0x1e3c1c783910b2e 0x436587ad0f52)) (q (w 0x6bc2a6800480c7 0x18ec44e83cb0ace 0x14c42ba86af0d56 0x15ac2cb8485056a) (w 0x22d41428a60800b 0x217455f8b63017f 0x165c34f86950c76 0xe244f987970493)))) (q (q (q (w 0x18c2b5838b071a 0x159c34986630b12 0x165c2428a6b149a 0x18c00087b280c7) (w 0x92c1c4879c8497 0xb643db406380c6 0x92e0008063070e 0xc7c61287351035)) (q (w 0x145616c8303113e 0x15845cd889f0e99 0x1d2452945c385b2 0xbfc18f85c58176) (w 0x25d410a837705f2 0x14ac4a085e1937a 0x15d425782b7056a 0x211c42e8a670aee))) (w 0x159c34f86950b6e 0x165c242895b0b86 0x2f7c56b05b2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,56523960351335283803283481),(2,170155308090115823280074361658817569300486),(3,4722789869618968829974),(5,14942159955973048942596),(16,6085386449600359341903236829511696),(20,8449437548157311557765),(21,8523224525002576887977),(22,567044850123832700796906291364),(23,76170185836009530773053573),(24,534847829968333896031388483717),(26,887299847174111366),(29,1261056276323049479),(30,170428463505415),(31,1387155418165714973),(32,39035750039568),(38,145136608681988),(39,7121271967703062683781),(42,8523427187534893203589),(47,941344691298836612),(48,900803498022609028),(49,631404432838620757195888255001),(60,294108571749743767507845188866239521389676393973022726),(62,797232803100295327),(74,24482445096286304323436550),(78,7121289990347640987785),(89,117658147291287),(90,974901),(92,3570132465858263824716229956337717),(95,34714232180086052408123352700928686361294999330822),(101,8302007727800892956829),(106,1703885825068828578299368362262532),(107,729669461565677620),(132,10256777031044749778962),(133,10256777044239291965458),(134,8191345276105998401687),(140,64986773413811675177828521),(141,968374536876777616),(142,77077544409622790849085592),(143,963857191877664914),(144,963870386419859607),(145,1004420376862843026),(163,65288783485265699161686164),(174,842262201163104388),(180,995364242830393397),(181,131403183644834),(182,544750141319921844904694808710),(183,8117414171977224265876),(184,855787295844049043),(185,7121289989798489202822),(187,8449410519962276364451),(196,427414925790610218493246707676404628291607),(200,797232802361991302),(203,10805829785),(204,8523220020303370723478),(206,828762948696850591),(208,15237560108916392214578),(209,127006882062499),(220,56826413320329801267052684),(223,869290396399902854),(243,8523413684433464918181),(244,58337607614448570868211866),(245,206716776677431),(246,124258908168355),(267,8707894651363544899717),(269,1139513520800637076),(271,161631296610338),(278,999920077851025565),(280,1139513522411446420),(281,6936791021115491459205),(282,138554371449009),(284,51511966255614090670908775577913057330),(292,62642404813038000136655010120100683782),(293,631404128540950362302779441177),(294,2150049321770461908813841183236114),(297,15168430258),(303,1148544913740521641),(304,4722789869618968830022),(307,105015240040582),(308,3383611),(309,31240651139918533562074676022014427268),(311,36874525160252848241590292),(312,4722929481207282835485),(315,69823915515782244624154758),(318,6789181034780523896965),(319,38690238463172448319062045),(320,3547451),(321,14499438098204019703812),(322,7707625157974313791026465851293702),(323,15534036581485189627992),(333,56826413392396192471875724),(335,57430765657765662059315344),(339,17114194087),(386,1396149973036613654),(390,176475307679764),(391,571997517344345888981190647991),(395,140202229817542),(398,869298094457921700),(402,69822587350213885338714246),(418,628942758044547122970399940771),(420,123159665344601),(421,383800102416931061515942322226),(458,119686534117683002794442758),(460,15168061595),(462,7121289991997915218074),(463,869299743993495686),(465,14794640053176776130566),(470,842274297670394025),(471,8523364146487770816665),(478,4722897956008548999200),(484,4381498181901819741783397713903750),(489,193132549993065123368197554182),(500,178125984538628),(509,2670663),(511,14362935495),(515,846786653651262990050518294553),(520,7969898772230084632712),(524,1824016128436437058),(525,32039965692532287261392924),(526,12544182333624451440660),(531,4722780862419579609117),(534,201218077835310),(536,184723389906960),(541,10256772556582583205911),(559,990910679573217413),(563,8449599696438547783828),(573,999888187517075542),(588,103367511405016791560798230),(591,8523395679932774949014),(594,38690238409130903870119981),(603,1783493628401385500),(612,139103321940125),(614,77077544409622789573771318),(616,23488880670),(617,1139514621720625180),(626,126035239624308497970798660),(627,117657945448533),(628,12617996332616766644249),(629,940937193274485735809692114964),(631,19948899503771746941583364),(639,1071983720075550921),(646,8707903660212067082409),(650,7010587006258582487068),(651,905319193217540233),(653,1139537714687156397),(656,631417430230437543553942159494),(659,8449514108801221181593),(671,959377234837315717),(674,25234210844),(679,77077544224957612397109392),(683,15385134061506068627506),(694,8276064954694311554513083642109972),(697,1032480683002407275170045272084),(700,113945981428162206223736900),(704,139103590260893),(707,139102986403949),(708,12618536781614682906631),(718,139103120826522),(719,1751958534398509122),(720,206714025189441),(721,10330559516384881221640),(722,14647102120587623063570),(723,14794586003383372529668),(724,1806001729926955074),(725,14610172612439680614406),(726,140202833535135),(727,2877899257575297327108),(728,14020102025497214033965),(729,93394242494713510052266004),(730,3449173),(731,3547417),(732,21270183535852146569495050044416868397),(733,57430728741759516167766150),(735,3350793),(737,963874786144329847),(738,3791507827917967638124216348604592956285067280),(739,3481969),(740,14462598659850004201478),(741,93998336303003415255498774),(742,3416379),(743,15089787958356128956422),(744,8523427179288354660498),(745,3186967),(746,3252503),(748,3350807),(749,2810137),(751,3449113),(752,17075433286632403390365125261792964072680059526288501729599504),(753,8449478081654275063981),(754,3219739),(755,3547437),(756,1387155418031472665),(757,3350811),(758,3416349),(759,23295191437441108575717110935324510884032206323737),(762,3186983),(763,3219749),(764,3252517),(765,216059135696900),(767,3252519),(769,3219755),(770,125355131347008),(771,1769972932907991106),(772,2531629),(773,3481901),(774,3252551),(776,3350847),(777,89070240825411),(780,109412279795844),(781,911225423405740424591502082095),(783,316950432973813390959104466969),(785,3547447),(786,89070240825423),(787,109962035609732),(789,774708206148550700),(790,17114316955),(791,92369849565316),(792,139648849559684),(796,1139537714687090857),(797,3547457),(798,125355198398596),(800,729668911339962396),(801,3252549),(804,26844323870),(805,1076457628526428294),(806,64684209800406805001683030),(807,1783483731790102594),(808,32039965692530637859733532),(809,954852191243370580),(810,810737003167514676),(813,13909259411126936313876),(814,316950432235930115561029345305),(815,864780198695960640),(817,3383639),(818,292182262422707962826025648148),(819,9408663734191557648528),(821,58035376132517817715196052),(827,729666712316706840),(829,1134996176338190460),(830,123156175143044),(832,1396149973036736550),(836,1396149973036736534),(837,990909029164671124),(838,980563363789814059693632929821),(839,7859155233203050152083),(840,14647012061241271173124),(843,77077839386373590229467290),(844,117661167190105),(848,279253417023684628),(849,123159664853081),(851,7895936130260004798553),(852,4381532844222661455497714086346886),(854,65289927187904618030112904),(856,140202833780890),(860,26599504347338682325344261),(870,71333523232275341860118673),(879,309517955927918916181304786950),(887,67701543152012896275398660),(906,127008962543780),(997,65288783422205408773832849),(1043,1441222253865320493),(1044,8449599696438547857609),(1045,846844682090604492249562013718),(1046,64383085249239957564981382),(1047,17114316895),(1048,1013405584475791494),(1049,584365431650461100515561529484),(1050,3416373),(1051,3088693),(1052,124830999106547954676547609),(1053,4722929497700427300923),(1054,1711438235534458939),(1055,3449141),(1056,139104060448981),(1057,262466865186185459019685085188),(1058,864796144299327633),(1059,3416405),(1060,1540314091997552725),(1061,169328482099220),(1062,14647012050793696116740),(1063,239480746281926739306990242286626627932257829204959238),(1064,3088705),(1065,5755960647487972442140),(1066,3383607),(1067,2629943),(1068,15168135315),(1069,7121298999747328475305),(1070,3416445),(1071,11843386224801500274717),(1072,1715941831134920736),(1073,169328750534676),(1074,1441222253865263151),(1075,3121461),(1076,12544673261168609632338),(1077,517282373208651427079360287327721414344749),(1078,1013416030708703366),(1079,9335043392732400189484),(1080,959369537115160733),(1081,1139536614974136489),(1082,1013405584475758726),(1083,174244179700656275708567974604639737946118),(1084,8449626715836416032900),(1085,1031440876323504291),(1086,990910679572750483),(1087,27808540860944495759736852),(1088,3121467),(1089,14020102025496744271917),(1090,11400484171913575448596),(1091,3210116305033915211784),(1092,999917878962200774),(1093,3547445),(1094,846777897163399315),(1095,15168348338),(1096,3449143),(1097,846777897163530403),(1098,100617327526020),(1099,959366237305086086),(1100,1387141124380139545),(1101,130857387729062),(1102,3449209),(1103,8523251546600475345065),(1104,66498890031626628634001542),(1105,959370087072440467),(1106,972895731307823254),(1107,38690238400125902631862304),(1108,1139534415213011092),(1109,139102516519069),(1110,16980287676),(1111,1022574139008421547254860931097),(1112,1031443625975373988),(1113,7896030721796641939608),(1114,262466865186185465617560240134),(1115,2393542227302386202213211216969736),(1116,125908175700131),(1117,1148522370127544364),(1118,116561655046169),(1119,101716973527104),(1120,92369782513728),(1121,120960373481631),(1122,139102986444981),(1123,837758600931737658),(1124,38688873147393170668388372),(1125,567045152502920110435027959940),(1126,954858789118541908),(1127,1693423836555042901),(1128,129757876101284),(1129,833258850064269364),(1130,1026920232185536556),(1131,576511335677468740),(1132,64382716314359581811826824),(1133,84628054283725385901482004),(1134,7121258459103539544200),(1135,869298094323474579),(1136,846777897163366547),(1137,855786745887121574),(1138,1008892082800304153),(1139,14020102025498287841309),(1140,1531271707766587412),(1141,68010047216041584393093256),(1142,120960776315028),(1143,1031427681110368419),(1144,9408708775686597656730),(1145,846777897163497635),(1146,869292046204256390),(1147,1031448573777354885),(1148,828762948092846230),(1149,6789226075724264423568),(1150,64684320575458385446764693),(1151,869295345141883030),(1152,17114710231),(1153,9408708775686396371078),(1154,1387138925356941332),(1155,1031448573777617060),(1156,17114603710),(1157,55617007930405251917725829),(1158,1711438235534327867),(1159,1008908575474966583),(1160,1697927432625324064),(1161,8523368657784919367830),(1162,139102516633773),(1163,118761685926023),(1164,1139511323186798761),(1165,8523220013705361301640),(1166,9408668240540568117401),(1167,16980123805),(1168,69822587350208937536323718),(1170,6936791021115491508372),(1171,1697887299645505556),(1172,129757876101316),(1173,139102986444973),(1174,109413689352324),(1175,56826413405900393277423750),(1176,102816350781572),(1177,1261056275853246471),(1178,1148541614534860960),(1179,1148536666665402518),(1181,529870376521553848563461767184),(1182,1148524020670529670),(1183,123158255886519),(1184,8412192720956585918480),(1185,7896021708000048857174),(1186,139102986346653),(1187,139103321890973),(1188,815237854418403352),(1189,139103321948317),(1190,69822587350213336656715910),(1191,139102986395805),(1192,6530926617748053295238),(1193,68010047053911997807755400),(1194,102815948365981),(1195,9408852908468806017184),(1196,1008910782418034866),(1197,140202833797310),(1198,38688024543115987095158816),(1199,1148522920890466438),(1200,67102393593621030745907350),(1201,4722897956008549023776),(1202,4722762835374673100832),(1203,8449437547608159887508),(1204,8449581680390569140357),(1205,7822230220408129495172),(1206,11585104753182225391642),(1207,1387155418434150425),(1208,129757741490339),(1209,1062975421309165769),(1210,51987721295471544337940496),(1211,9408807855977038741638),(1212,1711438235534327859),(1213,855787295844180131),(1214,68009493651589786521206920),(1215,783714856385847430),(1216,1540282755446382614),(1217,8523368657784315101334),(1218,65289410679062857581273236),(1219,1391682661991268460),(1220,169328750534692),(1221,1008895387510186133),(1222,140202632290487),(1223,1040457422299799716),(1224,6936804533563640979589),(1225,53171716172964195790653551885500481542),(1226,1008905833676054674),(1227,139102516707476),(1228,55617340003333672759754888),(1229,123709555400902),(1230,1860053724232704050),(1231,103371385505016089722675282),(1232,4722929499901195550808),(1233,193137688850243785514731831302),(1234,11806492703664504037401),(1235,55616971036922052972101768),(1236,869298094726373530),(1237,1387155418031357977),(1238,1396180759362289671),(1239,38690238463185093508186160),(1240,38690238400111058822291504),(1241,576509134372225044),(1242,562985691509088301),(1243,1040457422434017446),(1244,7932928714643804045465),(1245,8302034751047320469649),(1246,47152018017013026699575312),(1247,1031448572972007557),(1248,3514649),(1249,12483649703),(1250,855785096552456355),(1251,102761941677051505598177305),(1252,7932955738440927092889),(1253,7932955736791659724953),(1254,1441222253865181216),(1255,7969961814379738636420),(1256,11806492703664705347609),(1257,17047142519),(1258,968375087236694163),(1259,8449455562006669402260),(1260,8449478083853298319529),(1261,8523251547150365376681),(1262,7859159753297432559773),(1263,869292046472691846),(1264,11437373172956055093273),(1266,869298094457921684),(1267,106115691372688),(1268,169328482099236),(1269,122060555853971),(1270,1040449724912951449),(1271,1139514621720789020),(1273,15237830327094399754299),(1274,7121271974300132548756),(1275,38688873147393170668232729),(1276,209465555992664),(1277,815240603533221912),(1278,11437512780696078565398),(1279,842272647731773588),(1280,16020111928430140967780360),(1281,1837526927318548546),(1282,869294245496037524),(1283,4722758331774575812633),(1284,127007687327907),(1285,7416419876731041923225),(1286,1026921332166959257),(1287,93696104730988573316489263),(1288,14351864145614343290884),(1289,66497856833785376866992273),(1290,4722929483406507417620),(1291,7416419876731041923217),(1292,66497856896837421186056339),(1293,1040434329870999715),(1294,69288605738226593967955128176624058372),(1295,100067638698036),(1296,138553498542145),(1297,837765198806908986),(1298,4722929499901195419736),(1299,9408852908468738793632),(1300,9298199462873318891644),(1301,17114570942),(1302,8449455562006669320340),(1303,62870636635070971071570060),(1304,11437512782895235981337),(1305,55617339931263982684496008),(1306,11806492703664705363993),(1307,65289927187904619238072468),(1308,1148522920622030982),(1309,1139513522411446436),(1310,102763306745121806009704468),(1311,999917878961709203),(1313,7121289985950198505625),(1314,64079857652130375701569671),(1315,9408708775136103604384),(1316,1062975419295498403),(1317,119686534126683053747281926),(1318,14362787959),(1319,15168364722),(1320,104465887019143),(1322,1697927432625438768),(1323,123155503587413),(1324,3914975527545929783801933970276504),(1325,1144018771239149746),(1326,1008905833206161436),(1327,869298644078395420),(1329,76169337240737896247361660),(1330,792376530542399082087926087711),(1331,14020102025496744124445),(1332,815240603533221972),(1333,140202833797183),(1335,127008627023958),(1336,15053106174029034176557),(1337,15168086163),(1338,815246651317002387),(1339,69217681669002059599462444),(1340,8449455563656137965612),(1341,869298635421351964),(1342,1139514622123343916),(1343,8523413684433464918178),(1344,38690238463185092702781476),(1345,7121294495048188510236),(1346,8707894645867127799956),(1347,8449581680389965250708),(1348,819743653069250706),(1349,842274297536159913),(1350,7121204404911619604625),(1351,1148557005751247005),(1352,1135009372893569078),(1353,7859258841836089974932),(1354,8449478083853298245780),(1355,139102718173332),(1356,990910679572963476),(1357,127008962560166),(1358,76471494881641461646311452),(1359,16980385980),(1360,124258908020883),(1361,16980476117),(1362,3210116308882340356121),(1363,17114644705),(1364,16980082845),(1365,7121289990348245041297),(1366,869297544769233062),(1367,8449626715836416032917),(1368,959382182840967301),(1369,983017480915911197966488092676),(1370,990910679707459780),(1371,65289927305006456155340949),(1372,103367511432038939215175750),(1373,869295345544568996),(1374,828755251310010501),(1375,208915800236139),(1376,8523427187535832834217),(1377,762640888115476690611247587381),(1378,1148536115231670330),(1379,419240837358325359305714266051415610802180),(1380,119997251088368065554096134),(1381,828762948696850455),(1382,1711438235534458931),(1383,99517815881786),(1384,26307452958),(1385,1711438235534450733),(1386,3434420939639401343435736071774076892465905668),(1387,69823915659915026832359586),(1388,869290396399935622),(1389,69218973125754597615673497),(1390,10883930309550351187974),(1391,7969822189595405746312),(1392,65288746528717261757423752),(1393,1582183947061197104456279076708358),(1394,1387155418165714969),(1395,1441222253865050129),(1396,1445725855036121108),(1397,140203236270255),(1398,69823915515782244624121992),(1399,954846687443263509),(1400,828755251310133393),(1401,1148520721598955670),(1402,7969822190145161576581),(1403,7416406365932159795353),(1404,8412530542063110160412),(1405,7084364974254185283648),(1406,15385161086951250944029),(1407,7121289991998519304368),(1408,824257699868868660),(1409,954868685662224433),(1410,963875884916981809),(1411,1139515171880214682),(1414,13577880068937164128304),(1415,1144013822497169554),(1416,8449437544858776567941),(1417,1031441423998886021),(1418,6789194547778630516869),(1419,9408668240540568248489),(1420,58035228527042230006104228),(1421,101167352135815),(1422,1013431976043192474),(1423,125906229436562),(1424,792358096674418482998611001372),(1425,140203169136814),(1426,140203705983159),(1427,1040457421293019305),(1428,60453080143750191348121732),(1429,13577380159482920968209),(1430,3505232680066530541574),(1431,1711498159119638620),(1432,1711438235534458963),(1433,11806492703664504234016),(1434,2398342472200383283220),(1435,8449581680390569533588),(1436,815249400431583365),(1437,76774906955189633609343124),(1438,999920077649698973),(1439,8449599694786998206597),(1440,15385161086951720656916),(1442,11437373172956055117849),(1443,6899911046515465175184),(1444,1139516820744904867),(1445,6936800029964349284516),(1446,1031427131354554541),(1447,517250467903253365192909022182143655395334),(1448,1031427131153162388),(1449,38688024583651132856049689),(1450,6789226075724599992467),(1451,6936804533563036999813),(1452,959382729979379844),(1453,571997517122971441599870042246),(1454,1711438235534573613),(1455,14020102025498287775773),(1456,1711438235534204957),(1457,1711438235534270541),(1458,32071134673644622428334747518272798773),(1459,11806492703664504234032),(1460,1441187618846335021),(1461,1139541012214628396),(1462,1013431976378982557),(1463,1031445275377049801),(1464,571997516532545009258778001554),(1465,139102516633757),(1466,69823915520289693616095378),(1467,16980353052),(1468,17114521790),(1469,846764701413179532),(1470,1148556456196276310),(1471,127007687401635),(1472,1008909132882002052),(1473,17114603583),(1474,1148536666665402566),(1475,1148536666665427142),(1476,8449563617055335612444),(1477,999920077649633427),(1478,1040457421158719657),(1479,7822243744401822089300),(1480,16979959965),(1481,6936754982421794029701),(1482,1139514620110077996),(1483,124258908332215),(1484,8523427203480563409065),(1486,8449455562006669369497),(1487,161631296610341),(1488,139102986395821),(1489,67706782702952796686327940),(1490,828761848245592211),(1491,67706782702952797156049042),(1492,38688873147389321840689169),(1493,567041827846181662567750115462),(1494,12544740816812287483957),(1495,571986333378413262729760809124),(1496,76471458001670711253639192),(1497,846777347407683732),(1498,8264988122369286807580),(1499,2393542236975084175330592359088136),(1500,999917878961954963),(1501,53171716215058086246027263208904130566),(1502,1135008823070654518),(1503,126035018231848915955916835),(1504,118477608307068424572575750),(1505,99516876472364),(1506,1531274456680013844),(1507,626453277144555715635190382620),(1508,851279846650101788),(1509,9297974257601974780028),(1511,6678451024144154902662),(1512,8052879209406132567316154389045254),(1514,65289927187904619238072341),(1515,161631296643111),(1516,1139514622123278364),(1517,855787295844245661),(1519,1693423836555026457),(1520,38689980055622033602715665),(1521,63140926257723473749746329017737527302),(1523,103368729025234195102474310),(1524,84628054382822719511273494),(1525,11806492703663765823505),(1526,169328347611155),(1527,169330495365139),(1528,55617081717386495296479377),(1529,842272647731814548),(1530,8449437547608159756421),(1531,69218973125754595333841030),(1532,959369537316626589),(1533,66498890031626627358892166),(1534,1008923425392271509),(1535,66498779238544706290942085),(1536,2287643992258494275606),(1537,139103321940149),(1539,851283137400242204),(1540,851279846649987100),(1541,69823841895464978548695174),(1542,69218973125754596474822790),(1543,58035265456564122514923672),(1544,968378385771700377),(1545,102763417430089850511859732),(1546,89070643503128),(1547,905332938588733492),(1548,1387137825308311557),(1549,1387155418031431685),(1550,983017481616946023962465419270),(1552,4722897956008548892689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369363,get4 s2369363 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369363 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275c4b880dd179d 0x145439d8c090ea2 0x15d42a285290a62 0x153442e889d0cba) (w 0xf2c4b186350c6e 0x29442cb84850bde 0x122f7c56b05b2 0x14543ed87f70dda)) (q (w 0x6228ac2d9113e 0x3024119888d0346 0x122c1fe830f0e76 0x1d4c3a88747000a) (w 0x14543a487450d76 0x1616c8a510a8a 0xddc4eb81190b89 0x250429889bd12ea))) (q (q (w 0x21742ba8abf16c6 0x1a7c34a85b7108e 0x165c24284db000a 0x6cc0d7856b05b2) (w 0x16843a640058bde 0x14c42f041198a2a 0x15d455f8b631282 0x1a542db884710ba)) (q (w 0x6cc00281190d3e 0x165c24285ef035e 0xe344ac856b05b2 0x18c16c824b0716) (w 0xb6452d4005870e 0x1eec1c487a500c7 0x60008387000a 0x1aec3a487450491)))) (q (q (q (w 0x4660828884800b 0x9260668ae50902 0x2fa125c7f11275 0x287205fc5690b32) (w 0x211c4d58c13004e 0x12bc34f86951116 0x2c9a187ca150ace 0x1cf43c3877d182e)) (q (w 0x63c00345158f12 0x168428a45c58316 0x17860c288da8a2b 0x11a42c485db1265) (w 0x2e0c3c245db8902 0xc3a32ec0010bdf 0x2d4187c4850b2e 0x1b943eb87f3019a))) (q (q (w 0x26ca32ecb830cba 0x334242866d8b2e 0x1fec37a830e8d3b 0x1e3406680b50fbe) (w 0x632e8001061f 0x1d5232ecc03101d 0xd341518543113e 0x256c32e46ed85b6)) (q (w 0x2de232ec001070e 0x197632e8809070e 0xe1c32e8ac50f61 0x1e0c4ad87848cbb) (w 0x2df232ec3870cba 0x1e7239ac001070e 0xb644ac478992b6 0xe241c3878912b6))))) (q (q (q (q (w 0x19741c3895b0f0a 0xdec4a588088f13 0x1d3448c8b048f6f 0x1cbc0d785c312c6) (w 0x1e0c3cd859b0f6e 0xe1c1df87350f12 0x170e242865d0712 0x166c32ec82f000d)) (q (w 0x12041c387a3020a 0x2ef418a47358002 0x1e2616c830301fe 0x1bb63dc83610dd9) (w 0x1ede2cd81b31841 0x164a3edc38b1659 0x1bc41c387db0dda 0x133c00087370ff2))) (q (q (w 0x1e245f480070f6e 0x166c34f85c50b6e 0x1e2c2b087350b42 0x170c2408001070e) (w 0x1cd626189448ddb 0x1e723c4c4a7160d 0x163c3c487f7921e 0x2f6a3c4cb83070e)) (q (w 0xc7c3a7481b86f6 0xb641c380ff062a 0x10ac3ed87b2905f 0x1edc41780071036) (w 0x171434986630b12 0xdec4a5859b0ace 0xe1c2b0848108d2 0x24643a745c58f12)))) (q (q (q (w 0x23944b182b50ed6 0x1e242e2859b1212 0x17bc24083870ac2 0xbea2e1c5c30dda) (w 0x1cea2e2c2ff181e 0x146e3a987510a36 0x16dc2f08ae30b45 0x168e34f82cf051a)) (q (w 0x304c20e8bd1096d 0x17be2cd89b2896f 0xe1c0008909102d 0xb3406685ee8ddb) (w 0xe1c4ad879d0b86 0x2ba42d183ca8ea7 0x33405a85671366 0x170c3c4c59b0b47))) (q (q (w 0xe1c4ad87f30dca 0x20223a9c7530606 0x1d4e3a983871212 0xda432b85870c35) (w 0x10743d989a317a2 0x211c2e384ad138e 0x155416682cf1116 0x1a7c34a869b0cb6)) (q (w 0x1b943f985671366 0x33405a88e50fae 0xf0c0d981ab0b86 0x1bb424287530782) (w 0x9821e0c3871212 0x12042d184290856 0x92405a80cd0bb6 0x9261e085c30b36)))))) (q (q (q (q (q (w 0x12da2c3c8390c1d 0x196c4458847175a 0x26cc2b3869f0d2a 0x176c12481af0786) (w 0x4941e084390902 0x33405a80010892 0x138440442498b86 0x12142f743c18b1e)) (q (w 0x300c3c682cd018e 0x441284c90e72 0x9243d283890f76 0xef225bc2491032) (w 0x168e24283bd8b36 0x9241c38063096d 0x168c1e189b280c7 0xdf43dd8773059e))) (q (q (w 0x209439c84c91296 0x121406680b50002 0x1e22000c2491032 0x1fec37a8001035e) (w 0x18c3c684b70606 0xbe2000c249090a 0x2ecc18f80dd161e 0x9261bd806385b2)) (q (w 0xf0e07f85df17d1 0xf1425bc883169d 0x214c4ad88e48b47 0x439b872f0b2e) (w 0x136c5b645c397b6 0x20cc25e817a8bb7 0x257c25b876900ca 0x176c3f887d50dc6)))) (q (q (q (w 0x215401e869510ba 0xf1c0d581a50d26 0x1a7c31d83c50556 0x20cc13545ef8002) (w 0x8cc03286cd14ba 0x12dc4af876b12aa 0x17bc3f987d70dce 0xf434a885d05b6)) (q (w 0x6ac0d2869310aa 0x18ec1e282ab078e 0x9ae00081eb0d3e 0x17be40785db102d) (w 0x1cac5f1426b84d6 0x6ac13587370e4e 0x217401e83c7078a 0x1a7c34a88550c76))) (q (q (w 0x166c00081eb0d26 0x1e6c2ed872084d7 0x9ae135879d0d9b 0xf1431a82870c6d) (w 0x9aa143c2b50a62 0x2f8a135c5c3090a 0x21741e383c50356 0x1bb634f86950c76)) (q (w 0x1eb43c7848503d6 0x1ee42ca87a90d96 0x176c12547538002 0x15a4183828b137a) (w 0x6ac0d984af0aa6 0xf1c1e2857b0aea 0x1a5442a863b10ba 0x158c0f586930d3e))))) (q (q (q (q (w 0x121436685290002 0x283c45a45db8b32 0x6ac25785530ad2 0xf142bd85750112) (w 0x18ec42e895f078e 0x1a543eb86e710aa 0x158c0f586930d3e 0x1e7437280010fe6)) (q (w 0x14a42ed8597090a 0x176c2f787368bb7 0x9ae3a985c304d6 0x15d42bb84230311) (w 0x2154134885d0612 0x9322e1c6930d2a 0x794291824d84ba 0xf142ba81010516))) (q (q (w 0xc24183833d0676 0x9a431d885d1462 0x1a4c34f869510aa 0x4242856303d6) (w 0x2c7212ec2d50ad6 0x13343d045db8886 0x4942cc825d0f36 0x170c0f5425d84d6)) (q (w 0x1fcc16a85970ac6 0x974242879d0fae 0x97613580010ad6 0x17942b681510679) (w 0xa2c0d98bc10b9e 0xf1c1e28101024e 0x211c18483071462 0x1a5442a82690c76)))) (q (q (q (w 0x40f586930d3e 0x133616a8563090a 0x1f743d1856d8b36 0x9ac12e86f10ff2) (w 0x79420b824c84bb 0xf142ba8101051e 0x28c419e833b099a 0x217401e8309060e)) (q (w 0x215413489f30c76 0x7ac349869f0d2a 0x15ac00082d50ac6 0xa2c5964101890a) (w 0x22bc27483050852 0x198c2c48855020a 0x2f8a126c4690902 0x6cc12687930f2e))) (q (q (w 0x16241e383c50356 0x1a54331863b10ba 0x15842b386930d3e 0x97424084690002) (w 0x1e45e0424d8b32 0xb5c14581ab0366 0x278418283c7078a 0x1a5442a863b108e)) (q (w 0x7ac00386930d3e 0x166c08284810002 0x1bc43fc87dd0f46 0x193203cc25d049a) (w 0xc7c5d988b3111a 0x2c6c18f86bc849b 0x936126874c84bb 0x2f0c1f980ef006d))))))) (q (q (q (q (q (q (w 0x140400c8099013e 0x282451384f902b2 0x110c25e85db149e 0xb6451c88310a86) (w 0x27e26d858b076e 0x2d2a12ec2d904b9 0x97404f426b840e 0x9344ad8597050e)) (q (w 0x12140008449024a 0x9365e182f8813f 0x151212ec2d904d5 0x1c9c35b872b0dda) (w 0x165c000809f04d7 0x27c5da874e813f 0x25d412e8004813f 0xad455f8b630562))) (q (q (w 0xf142cb869510ba 0x18ec1e381b30356 0x12142b085670d3e 0x1e404f80010b2e) (w 0x22345e582f8800b 0xc0c16c8bbd0eaa 0x1603c80050e6e 0x1d7203cc8610ae9)) (q (w 0x1d6a04fc597050e 0x404f8101050e 0xd841bb8597090a 0x21742d18c06813f) (w 0x1a540d587230c76 0x151442981010d3e 0x1c8439386b70e56 0xbac0008597013e)))) (q (q (q (w 0xd842b687b8813f 0x1fe43ee87370f46 0x2eba04fc09f0de2 0x1db458b876f041e) (w 0xb641df8c09063e 0x165c2428001050e 0x42cb826b06ee 0x203c514882084d7)) (q (w 0x168415a8a5487e7 0x43aa83f30b36 0x9ac39b83770ee2 0x1cfa002c005013e) (w 0x2b344f0409f936a 0x18cc31a885510ba 0x166415a8531078a 0xfce1d8831284d7))) (q (q (w 0x2f8a0c6c18d09a1 0xf4572877f0ef6 0x1a5442a888b10ba 0x40f586930d3e) (w 0x2d41588876899b 0x1dd43c986c70f2e 0x133600083c5099a 0x159c0f580b50ee9)) (q (w 0xf1c0d584cc8a87 0x12142a1869f0c76 0x133600280010b32 0x168e31b889d17bd) (w 0x1dec28a80010dd9 0x170e2cc877f0d86 0x2eb415a802709dd 0x211c4d589331826))))) (q (q (q (q (w 0x1a7c34a888b0b6e 0x23245ef82d105a6 0x2d406684850d3a 0x112409285990b86) (w 0xb4e26680050002 0x21da266c4e30b1d 0x2ba415883c70356 0x4242859b1192)) (q (w 0x2d43ee87f90de2 0x14169878b019a 0x166c5908a9e800b 0x151434f863b0002) (w 0x12169c005128e 0x6541dd44e38e6a 0xb4c27187308b87 0x13e4422843485a7))) (q (q (w 0x1dfc2b6877489c7 0x13243bb877b0d86 0x15b616980050e3e 0xf1431b889d0a29) (w 0x2e542b682b50b36 0x1c7c00280011296 0xb4e169878505a6 0x256c26d8a2709c5)) (q (w 0x145616689b289c7 0x15b616682cf0f1d 0x162c2edc2a90775 0x256c26d84e3032a) (w 0x2b9441b854489c7 0x166c5ef45ef8e42 0x17a4326c8350d2a 0x1a7605a84c90ada)))) (q (q (q (w 0x12ac2c781550bb5 0x253c480844309c2 0x554552880882ab 0x1a7400083bf0f3a) (w 0xb4c00285ef0986 0x3400a847a82ab 0xad446445db8026 0x43ae84850b36)) (q (w 0x19344b745ef819a 0x13241be85ef0c9b 0xb4c05a80051296 0x160c5ec87228bdf) (w 0x232425682cf056a 0x15142cd865b1366 0x17bc0668001090a 0x1eca2f7c2d3000a))) (q (q (w 0x1454780b50c9a 0x1cc42f7815505a6 0x14543ce40058bde 0xb4e42f83c682ab) (w 0x168e00085a3078d 0x110c25583470b05 0x12ec27143478976 0x158c16987a289c7)) (q (w 0x42cd85a30a96 0xd1c27145ef835e 0x17bc4ad84db077e 0x29342d14347800a) (w 0x140d783470b36 0x168c2a582d2868f 0xb4e0d780010b2e 0x22c08580a902c9)))))) (q (q (q (q (q (w 0x174c2df804d00da 0x7c1f4863f0c8a 0x114c20e8be9026e 0x15842f688470bbe) (w 0x168c31a86370a9a 0xc0c242859b078e 0x31c0d78001068e 0xb64565406d800a)) (q (w 0x1e745f4822b063e 0x177c3a78785102a 0xf1c2d186370ac6 0x1b4242859b13ee) (w 0x1600281af0002 0x18c2036c0c71479 0x81c4aa823314ea 0x21741e284b70ee6))) (q (q (w 0x6ac16d83610c76 0x168c3dd869f0d2a 0x1e944e9810103d6 0x1f7c3fd86f50002) (w 0xb4c39c8597090a 0xa1c3b9408b800a 0x4045806306ee 0xb4c39c8597090a)) (q (w 0x1d5c002830f000a 0x251c39c4063800a 0x274c2d18819035e 0x22e0028063104a) (w 0x208c31b83c30331 0x92439c81af078e 0x1214000808b05b2 0x166c0028063104a)))) (q (q (q (w 0x1eea045c0050eae 0x26cc39c82cf0992 0x2094242800113ee 0x1e3440c80cd00c6) (w 0x62cd80050116 0x164a002c443126d 0x18e1d9834d0546 0x22e0be809702f1)) (q (w 0x40607780dd0c61 0xf1c085c8570d11 0x46608c884a826f 0x2b1a085c10b104d) (w 0x21aa0b2c9e903ee 0x21542e6885d0c66 0x5920bec56b0c3a 0x93a0b2c9e903ea))) (q (q (w 0x1094131826503c2 0x14c42bd8575017e 0x49c18640bf95a6 0x592119c10b104e) (w 0x13ba124c635106a 0x2f4559424f83be 0x762169c69105de 0x219c43141d98146)) (q (w 0x2cc34b430f921a 0x2bc44a8823c8167 0xf0e062884a868f 0x81c4ff8a1b112d) (w 0x138e36f8574896f 0xda2d1c48712ad 0xbe1b28067005e 0xec41d689db1645))))) (q (q (q (q (w 0x1ff408e8802806f 0x4941de8483117a 0x47600087990ac6 0x233423e89bb1179) (w 0x18c1c383b5050e 0x165c00084db12b6 0x217430180be80c7 0x1a545e0863b0bce)) (q (w 0x159c1c783ad8d3e 0x18c3fe848304d6 0x6bc0d5872d06c2 0x1ebc16d811d034a) (w 0x158c3ff8b03136a 0x1b743f783bf0f32 0x20143b385970fa6 0xec45bc40638002))) (q (q (w 0x47453582328b7f 0x43cc87670b2e 0xe3c52583bc823b 0x215444582d3168a) (w 0x26cc349869f0192 0x4743fe84830ace 0x158c3c087ff059a 0x1b743f7879900c6)) (q (w 0x20143b385970fa6 0xe1c4d740638002 0x136c2c78b030a62 0x15ac3b38597077e) (w 0x440285bf0f5e 0x47603180010ffe 0xc542c680b30f5d 0xa1c2ba83870ad6)))) (q (q (q (w 0xb6418f88b30a62 0x21740318767024a 0x165c24185670d2a 0x201408e87fd0ac2) (w 0x14cc32840b38002 0x15ac48688990aea 0x2174569869f1116 0x106c2bd45bf8d2a)) (q (w 0x2c0c2988549140e 0x1ebc1d8858d0a7a 0x1f4c3f783bf0b7e 0x2174569869b0b8e) (w 0x158424185670d2a 0x1e0400085970ece 0x18c08e87fd0166 0xeb2031c001100a))) (q (q (w 0x25942b3838f0722 0x158c2cb848304d6 0x4b42b340b3936a 0x222c44e83cb1096) (w 0x158c35786ab0c76 0x59430480be823b 0x2f041c881b30c06 0x26d443288270796)) (q (w 0x59653583c6817f 0x18ec44e8545035e 0x762135c6af0d56 0x11d42d184f30326) (w 0x76624384db087a 0x121c21e80cb0972 0x168c0d281648197 0x594263826a82cb)))))))) (q (q (q (q (q (q (q (w 0x20c20b2c6af0c76 0x7644ad858b0552 0x14c445384ad0b46 0x136c21e8917056a) (w 0x15ea0ecc3bf090e 0x168c256826b8a62 0x4940b281d9034a 0x69426385a282cb)) (q (w 0x3fc5a981370e3a 0x121c26d843d08ea 0x5943ad875914d6 0x5961df81250196) (w 0x7f410681710c79 0x7664388361041e 0x120c1d1864908d9 0x2cc4397872b020a))) (q (q (w 0x1adc56989bd0a66 0x106e15683c4875b 0x134423645a3871e 0x15d22f6c5510ba7) (w 0x173c33a85ed14e2 0x250c08285ef8746 0xf40ab86130c4a 0xe1c0fe820d02f2)) (q (w 0x3cc0ec887106c2 0x1a4c3318855098e 0x4ac2dc46038ace 0xb541c4817d0612) (w 0x28645e1417d8ad6 0x16e6079887106c2 0x182616a838913c1 0x1c7426385b90eba)))) (q (q (q (w 0x2ca2dcc1a5035e 0x1ea436587ad056a 0x303440540b38f62 0x11f424186990dc6) (w 0x2732309c1250ace 0x184c322c69f0c76 0x55c3534649949a 0x180c0bc81fd041a)) (q (w 0x3cc263836110e2 0x18ec42e85a3075a 0x1a4c34f86950cc6 0x4940be80b30c26) (w 0x6cc0d581af034a 0x217454885748167 0x159c1c3869503b2 0x1c842988483050e))) (q (q (w 0x19240d780b30f36 0x17b427140b3949a 0xf1c1c883a30cea 0x1d943b086bf12ca) (w 0x1a5442e86930cc6 0x159c34f863b10ca 0x159c34988550b72 0x1da408284830f6e)) (q (w 0x59452680b30eb6 0xf8c23740b380c6 0x10ac238417d87c2 0x26b20ecc5ef0852) (w 0x168c0ec86c3059a 0x198c31d885d02fa 0x1a4c34f869510aa 0xe8e08284830ace))))) (q (q (q (q (w 0xb4e16981f71591 0x18d425688351585 0xf2c453880b101a 0x1a6458287830a62) (w 0x19142b3847d0906 0x9221d6c3bf024a 0x47411980bf071e 0x2c143f887d50f06)) (q (w 0x6cc0d583bf0dc2 0xeb40d581b30746 0x109432b8430817f 0x98c25282d30af6) (w 0xa5444585e710ba 0x1a542df89a30522 0x159c14381ab0d3e 0x14c424183bd0f6e))) (q (q (w 0x1e5c3ba879b056a 0x405f87930d8e 0x1edc56340bf949a 0x27a41c7839103be) (w 0x21544458b450616 0x159c06486930d3e 0xb3408284831366 0x1d943ad87590ed2)) (q (w 0x2cc05f86bf0ec2 0x2ce0318165149a 0x120c05fc5630779 0x5c45e54165901e) (w 0xe243dc836110e2 0x17fc10f4233870e 0xc1415682d71496 0x1cdc11983c513c2)))) (q (q (q (w 0x215431d8165035e 0x1fe42b386930d3e 0x120c08285630de2 0xefc09280cb101e) (w 0x2cc3d1877100c6 0x3fc535810a8197 0x10f426d848708ea 0x27a41c78ad48217)) (q (w 0x32442a888b168a 0x159c4d986930d3e 0x59424181ab0366 0x1e2c166810b101e) (w 0x1dc43d185630196 0x2cc3fc87dd0de2 0x204a059c59b00c6 0x32e21e8917181a))) (q (q (w 0x42e25688291025 0xd8443881711329 0x1ecc1c380bf11ca 0x28843b582870712) (w 0x32c3f3416580c6 0x2cc031816508fa 0x5961698a4a8197 0xf1c3c287d70fe6)) (q (w 0x222c3498855007a 0xf634f863b0b46 0x4dc1e381290619 0x4ac09686a0826f) (w 0x1b940b2412b826e 0x2fc3c287d70fe6 0x158c2b3869f1116 0x159c3b5803d071e)))))) (q (q (q (q (q (w 0x42c2bd403d8ac6 0x1e1415a8531023a 0xf423e87e70ed6 0x2884031843d0196) (w 0x6cc5d4403d8166 0x202408281d880c7 0x28d205fc7d70dca 0x18c05f40cb8722)) (q (w 0x217434986630b46 0x1a7c31d80cb0d2a 0x158c09286a30ace 0x2cc510803d0ed6) (w 0x2cc40b80b30f3a 0x2ce2128262807b 0x2fe07684930295 0x263c10282190c31))) (q (q (w 0x15dc2b587b48217 0x1bec241874c823b 0x59612b81f0826f 0x102119c223134d) (w 0x106236846b020e 0x92616c831f12cd 0xd9456c82510739 0xf1c0d48284850f)) (q (w 0xf4a14ac599078a 0x2d6215bc2b70562 0x263c41488f703fe 0xb7445042d78a02) (w 0x13aa182c43d0abe 0x1c92186c84710ba 0x2b41a7439d86c2 0xeb616e89248747)))) (q (q (q (w 0x2b1a1f0c56b0341 0x7040af43e38046 0x24d42ce89eb01ee 0xd9c455881f09ae) (w 0x21042c1853906f2 0x124421f882908be 0x15843c140f7898a 0x3dc54b41c1816a)) (q (w 0x41460040f78922 0x23dc0ff86188863 0xbb2237cbf715b6 0x2ac54444718ada) (w 0xa145f541398272 0x129655f8b61116a 0x2d8425283910529 0x24d2271c59910ca))) (q (q (w 0x21b429044eb839e 0xc1c0c581088b73 0x7441cf45bf8616 0x11da2f6c3dd07aa) (w 0x13a088c4450222 0x23c2d7404f8422 0x4c42f08293003a 0x2d1418582f10266)) (q (w 0x198442a888b0b6e 0x33416680b50cb2 0x138440c42f1820a 0x110c23bc4731336) (w 0x2b4c441864e8bdf 0x180e02e82408bff 0x210a130c47f04c1 0x2f45f6461397de))))) (q (q (q (q (w 0x19260338bfe8c8b 0x193619e88810ae9 0xa2c0498add17ad 0xf1c183833b14ca) (w 0x18ec311828116ce 0xa061c482d50ac6 0x165c2ba854716cd 0x17f410f45478ad6)) (q (w 0xa3c0f285230c0e 0x151c31982690676 0x108c1c482d5060e 0xa0435785750aee) (w 0x7962b585970ac6 0xf1c29181630ca1 0x1734319833d0676 0x108c0f2861d10aa))) (q (q (w 0xa0435785770aea 0x15ac1c482d50b2e 0x165c140869e82c7 0x2fc4333433d8ad6) (w 0x148e19382e30446 0x151e4118aa71029 0x2f122e6c0d91465 0xe9447a45fd8962)) (q (w 0x231232cc3dd07ae 0x3d4180465b898a 0x1a462ca826a8cc3 0xc0417c855b155d) (w 0x165424189a08d2f 0x2ec2fe469d8aca 0x17840c3882a8d4f 0x1a4c33188550262)))) (q (q (q (w 0x40e081869f0b6e 0x1b2e2d0885116d1 0x217434f863b09c5 0x3a417f44e38d2a) (w 0xfac24a8baa8d9b 0x14243558b2e8ddb 0x3ac17a88cb107e 0x32460c45098176)) (q (w 0x1d4e0288b108e6b 0x290a3b2c4c102f1 0x24f44bb476f86ea 0x1e3e19785ec8f13) (w 0x1ab23d0c35d0b05 0xcbc12246ad891e 0x2acc2ff47db80ba 0x304c01382f49007))) (q (q (w 0x82414d402781a6 0x1ab447f81be901b 0x2d72356c05d022e 0x7bc0b548158ad6) (w 0x163c2538351069e 0x1664413416b8b1a 0x12c423f842683df 0x222c42e880286a3)) (q (w 0x1a7c34a80d30186 0x200a213c5671366 0xb141cf480397de 0xcbc1ae85ed07ae) (w 0x2294243867c873f 0x5400680450026 0x16544d945ed8092 0x119a40dc0cd090a))))))) (q (q (q (q (q (q (w 0x2c9c2a34821895a 0x1b2402486eb1047 0x166c32f46c98d7a 0x20be11d86bc9057) (w 0x20c606684851365 0x54009800d0cf9 0x103c1f586ea9067 0x1bda41bc0490086)) (q (w 0x1b8c373847909b6 0x114009865308fe 0x11f40248015001a 0x11f441b86d888f3) (w 0xe4271447988f2 0x229236cc6d50db6 0x23b2024c049008a 0xcac0a044a38946))) (q (q (w 0x5402286c501ae 0x231206bc1c70086 0x114441bc6f3095a 0x31c34a884700da) (w 0x11e4364856317be 0x17f441b406d8872 0x2ec21c847908a2 0x10c022832b0282)) (q (w 0x1b435a883303aa 0x11e40f586c880db 0x17c432183e88bfb 0x4cc047801f036e) (w 0x40c229841d0262 0x211c34f85b7077e 0x10e423c81050d2a 0x1baa00fc6c90bfa)))) (q (q (q (w 0x7c05d86bd152a 0x1b432080d7182a 0x340098695108e 0x7e2fe801505d6) (w 0x1b242b186d90acd 0xcb435e406d88f2 0x19044fd81c90282 0x10c022806d01af)) (q (w 0x197c00086b51066 0x54009800d003e 0x1bcc54f8832803f 0xbdc0a0401f803e) (w 0x69435e832d0476 0xe245b383c70556 0x1140098363118e 0x11c0218015001a))) (q (q (w 0x11e42b3869f0c76 0x1bca036c6c90ac6 0x435a806d0db2 0x1b242b18567003e) (w 0x435a80d708f2 0x5400680450026 0x1902036c8330086 0x1a5446386f315fa)) (q (w 0x17f41ab836f06da 0x4c00f806d0da2 0x176a00fc015001a 0x34009863109b6) (w 0x7c41986e3002a 0x7c2f688cc803f 0x1b603d80830102 0x2b3c1d0862d11e1))))) (q (q (q (q (w 0x20c040807b1446 0xcac05f40d7801a 0x2e0c4f040bf83aa 0x7c46680bf182a) (w 0x20cc03d80830102 0x1a4c42a80150086 0x1b8c36482d50bfa 0x1bdc06b810380da)) (q (w 0xdac5ae86c081af 0x158c236855101ae 0x2174349866308f2 0x305408285fd0d2a) (w 0x20400f88cd017e 0x10c419807b0106 0x1b437186c9002a 0x4c081863081af))) (q (q (w 0x1af2081c015001a 0x15d4298862b11ba 0x2174023800d0026 0x5402185fd0d2a) (w 0xe5c30886788267 0xc2c0c7829309a2 0x40c099855313c2 0x17f434988550ac6)) (q (w 0x233405f8c15020a 0x1ec0418081003e 0x1b2400a80431066 0x1b4406b806d0dc6) (w 0x2fc32d86f2817f 0x7c46688330da2 0x2fe03d80830102 0x35e26283630b05)))) (q (q (q (w 0x171419a803d0ded 0xc0c00a8a6913ba 0x20c04088cd0d92 0x40e09283bf00f6) (w 0x2442e281d90d81 0xf1c065828d0176 0x6bc4b28131026a 0x5400981030c82)) (q (w 0xefc18186d50072 0x1a5442e863b0cc6 0x2b3c06b86f3024a 0x21543048a23001a) (w 0x1b437181050d26 0x158c2b3869f0b6e 0x7c46680bf0d92 0x20cc03d80830102))) (q (q (w 0x18c0ec409188f2 0xd7c06586c10b46 0x288c06b86f30122 0x1b5401c81050c12) (w 0x20400f88cd1066 0x1b4371807b0106 0x18ec349866310aa 0x159c34a885d0d3e)) (q (w 0x1b242b18479017e 0x20cc24988ec80c7 0x233403186b501da 0x1ec0418081003e) (w 0x7c46688330972 0x7e03d80830102 0x6940ea8b330cbd 0x26cc24980bb0286)))))) (q (q (q (q (q (w 0x11400988990d6a 0x20cc0218015001a 0x1a7c445863b059a 0x11e400f86c50ace) (w 0x254a031c6c90ac6 0x18c2036c043008a 0x305430486d109d6 0x215402486e300da)) (q (w 0x158c23c85670d26 0x231c03186410d92 0x20cc0068013002a 0xe1c48486308093) (w 0x121c60a86e3168a 0x1a4c42a88330926 0x11e400f86c50ace 0x4c00a86c90ac6))) (q (q (w 0x2ec4314063801a 0x1a7c44580630092 0x11e400f86c50ace 0x4c46386c90ac6) (w 0x212a024c015001a 0x159c34f888b0176 0x158c23c801f0d8a 0xcbc35e40638d92)) (q (w 0x24657286b50282 0x1a7c4458043008a 0x11e400f86c50ace 0x12432986c90ac6) (w 0x73c00a8013001a 0xf1a031c0631066 0x218c42786890306 0x1b6c01c83891312)))) (q (q (q (w 0x18ec34988550daa 0x1b142b3869f1116 0x1b242b18479003e 0x540068013118e) (w 0x18c01f8640817f 0x12432980bf0da2 0x222c00a800d0026 0x7c36285670d3e)) (q (w 0x126364856308f2 0x233435a849311d5 0x10c02280d1018a 0x2ec041808100f6) (w 0x1b6249806c80c7 0x73c05d84c702dd 0x26cc031864106b6 0x1b143648479059a))) (q (q (w 0x4c00a8833003e 0x2fe02486d1001a 0x73c05f80910ca5 0x26cc05d80630c82) (w 0x5400680450026 0x222c16688330086 0x7c36285670d3e 0x1b44364856308f2)) (q (w 0x24652c83d880c7 0x1ad424984a30d61 0x222c01f88cd018a 0x1ec04180810d3e) (w 0x2ec2b185670c62 0x4c00a86411366 0x1b1423c82cd001a 0x2fe41986c9003e))))) (q (q (q (q (w 0x259419882ab105d 0x11c02181a50392 0xbb40f983bf0606 0x1a7c44580bf059a) (w 0x11e42b380631066 0x1b2400f86c50ac6 0x35e1b2816e8197 0x200c35a806d1199)) (q (w 0x1b6c01c86f3007a 0x20c040807b0daa 0x1b2436086bd0606 0x18c406580d70992) (w 0x26cc17680bb0046 0x12403180bf097a 0x1a7c34a888b10ba 0x7c36282cd0ace))) (q (q (w 0x3400984791066 0x7e3648563002a 0x165400f40398b36 0xdd40348b7a8093) (w 0x1ec00680490de6 0x5400680131056 0x8fc1994049803e 0x9d413c897d07ba)) (q (w 0x1142c288c5086a 0xc0c03d80470086 0x129c27c8b7b0d92 0xe4368837102f2) (w 0x165437940398092 0xe600f80390087 0x3400981cf1055 0x3ea022c01f002a)))) (q (q (q (w 0x124424b86f3128a 0x13dc27c84350b2a 0x11401c863109ae 0x1ec00a800d0026) (w 0x4c33e84bd003e 0x1b9a01cc015001a 0x291435a40459212 0x135c23d859d0862)) (q (w 0x5401c86410d92 0xf44362800d0026 0x57c0228387079a 0x204009858306ba) (w 0x1b4446286e70072 0xe637b801f0b36 0x4c01c84bb0cf9 0x7c0218015001a))) (q (q (w 0x4e2808546801b 0x151a00ac51f0a8d 0x8ac2a3401f8a3a 0x10e28285468073) (w 0x151a022c5410a8d 0x8942a3404787fa 0x18e28c85468093 0x151a034c2290a8d)) (q (w 0x244c2a3406d845e 0x2064db854680f7 0x151a041c9830a8d 0x14342a340bf931e) (w 0x35e12f85468197 0x151a07dc8d10a8d 0xc942a3410394de 0x4d653f85468267))))))))) (q (q (q (q (q (q (q (q (w 0x151a0a0c91b0a8d 0x24a42a3416f95ae 0x76627f8546836f 0x151a112caeb0a8d) (w 0x2a6c2a342298ba2 0x8be50d85468457 0x151a12fcb710a8d 0x2dd42a3427596fe)) (q (w 0xbde24f854684f3 0x151a02ac0550a8d 0x24842a3427784ee 0xe5e1d78546864b) (w 0x151a0d1c1a30a8d 0x2e642a343af971a 0xae015854687a3 0x151a1fecac10a8d))) (q (q (w 0x27b42a344539136 0x11ee2a7854688f3 0x151a24fc94d0a8d 0x2bb42a341e783ce) (w 0x132638a85468947 0x151a275cb5b0a8d 0x276c2a344ff8c72 0x141644f85468a03)) (q (w 0x151a0ccc1990a8d 0x12dc2a3450d9816 0x42e0858546896f 0x6216bc2d70a8d) (w 0x165c2b34019801a 0x122624484728a33 0x26941f1838b0835 0xbb40fa863b1366)))) (q (q (q (w 0x2d42b3869f1116 0xacc5f043e3859e 0x2aca1f1c0b507c6 0x212c34681f70182) (w 0x1a54445885d13d2 0x10e443f441b8d3e 0x147606884b108fe 0x232a043c00d010d)) (q (w 0x34497451f801a 0x151e00688748a83 0x16ea2a7c00d0c95 0x3449e4585801a) (w 0x1746006895e8b77 0x99a2edc00d1471 0x3405c4267801a 0x17b600689308173))) (q (q (w 0x5722fec00d13bd 0x34099415d801a 0x148600685208267 0x2b62304c00d1129) (w 0x340b94611801a 0x646006819082e7 0x225a316c00d11e9 0x3413b4639801a)) (q (w 0xc96006832484ef 0x1aa2325c00d1205 0x340df465b801a 0x5b6006816c837f) (w 0x20b224fc00d093d 0x341e446a9801a 0x13ae00684ea8793 0x1432358c00d1141))))) (q (q (q (q (w 0x345fd450d801a 0x1af60068c0c8d6b 0xd1a25bc00d096d 0x345b24347801a) (w 0x11be006846e8d83 0x16e201ac00d0069 0x344bf45b9801a 0xc1600683048d8b)) (q (w 0xb5a143c00d050d 0x3437642d7801a 0x142600685088d93 0x1e3a368c00d0f11) (w 0x3435646d5801a 0xe7e006839e8d5b 0x28ba006c00d0cb1 0x44c04342c5858a))) (q (q (w 0xc9c01c86028cb3 0x1b6e19385008db3 0x5041f785ed0fed 0xb2c17681f30992) (w 0x12433e414180ba 0xe5c040811107de 0x11f423f83490206 0x2e02081c7e70ffe)) (q (w 0x16ec2c746e385ce 0xd2435687e68dcf 0xd7436a46ad865e 0x133c4c688188dd7) (w 0xbcc307866308da 0x8ec40481f30872 0x89c07f81170276 0xcbc05a81bf11fe)))) (q (q (q (w 0x4ec49f83da8277 0x1cc43ff80d10d5a 0x1ecc167832f0ede 0x15c121413b8dd6) (w 0xe1c183821d0b76 0x6fa121c32f016a 0x206412183db044a 0x1e7401f860f10aa)) (q (w 0x1cc43d982cf0276 0xcbc3ff876f0dd6 0x20641d584cc8277 0x1c443a7813b0c5a) (w 0xa5c0c8413b902e 0xd344d4800d15fe 0xb3c3d9835d0736 0xc62006c3230596))) (q (q (w 0x26340cf81918072 0xc8c31683a51032 0x4c407f8190833f 0x6942f486171382) (w 0xc8c24280cd07b6 0x3440c83a7033e 0x3609d87ff102e 0x33442585870781)) (q (w 0x2044094191859a 0x2154183821d0fce 0x2b94552860f1012 0xb3440c8191070e) (w 0x1ffc05a800d0f3a 0x1b6a006c74f0276 0xf141c387f70282 0x159c34f863b1116)))))) (q (q (q (q (q (w 0xad41b487e70206 0x16043b5859b1552 0x1ffc0008711016a 0x14e45c888168277) (w 0x343e388170276 0x1ffc06887310e9e 0x506261857e8277 0x4ec3ff80d10e62)) (q (w 0xec44e4413b902e 0xb3c3ce87b30323 0x40c409419f859a 0x4388859b0ace) (w 0x20d434a82438ffe 0x4388819f05de 0x67e3ff80b51032 0xb3c19380370f65))) (q (q (w 0x166c4d981550596 0x1d3c09d819f0692 0x1f1c00087111032 0x1bba006c7ff001a) (w 0x6a41e3413b8182 0x12fc16b419f871a 0x159c23e88130fce 0x125416b42978b36)) (q (w 0x1c443f3881305e7 0x18ec1e588e5097e 0x1dac15a82970d3e 0x5842cd80b5122a) (w 0x7dc0fa813a8737 0x67c17688630716 0x18ec4458ae7104e 0x1a7c14b413b859e)))) (q (q (q (w 0x204c27f876b0276 0x166c05a839b0f66 0xa5e16b87e68277 0x166c2b3847d1026) (w 0xf0605f87e68737 0xb3c17681f31026 0xe6c34f888b0f66 0x2d409d87310996)) (q (w 0x205c09d873116e6 0x1f1a09dc74f001a 0x205c09d84bf1256 0xb8c2af413b801a) (w 0x1254237446d8086 0xf44220827888df 0x11f414b42798072 0x265c550867c8987))) (q (q (w 0x23dc48383eb03fe 0x14e421f80130fce 0x133404344cb8e9e 0x132c2bf44cd8b76) (w 0x205c006813b097e 0xdbc3258818801b 0x343c28329102e 0x19f44ca86608277)) (q (w 0xb7c4ca44cb9146 0x205c1b782fb0602 0x160600687850652 0x276416f802901f1) (w 0x160452e81611026 0xdbc1948b490996 0x4ec0068785102e 0x1e140748ba28277))))) (q (q (q (q (w 0x160409d84cb801a 0x1e141b783291692 0x127209dc817001a 0x12fc358846507d6) (w 0x1e142ac85030c72 0x1f9a24ec817001a 0x1ffc24e8581920e 0x4ec3e387110002)) (q (w 0x12760068785041e 0x127425f8b6f0fcd 0x1c4400087ff102e 0x1276409813b0f8e) (w 0x23cc47084cb174d 0x132e0068785065a 0x158c5b488510485 0x161c55887e68b0f))) (q (q (w 0xb6416e879d0cfa 0x1ecc09d87c70aba 0x132c1bc876b06c6 0x12741968817174a) (w 0x1e7230bc00d0f0a 0x1dac1b187b30b0e 0x4ec3e384cb06f2 0xcb430b82fd01da)) (q (w 0x12740068785102e 0x88c57886668277 0x2ce433e88190276 0x12741968ba50c2e) (w 0x204a09dc00d0f0a 0x343c2813b041e 0xc8416c8bf4801b 0x36006874e8277)))) (q (q (q (w 0x44224ec0130abd 0x84c3664111808e 0x42c07084ea8427 0xb7416f867c8217) (w 0xa7416344cb8052 0x4c2c087fe858f 0x1f5c37285951006 0x11922c0c00d0fe6)) (q (w 0x161e1f58a871162 0x7cc409885d0b01 0x187441a82ed03ee 0xd2230bc2cd0ed6) (w 0x42423483ff0d92 0x42605381290e22 0x98c01084250af5 0x1a5420d85e710ba))) (q (q (w 0xa3c08485670d3e 0x87c0378073055e 0x28442eb86010b82 0x1b9405385a70016) (w 0x14c405a87f30fae 0xd22005c00d0b2a 0x26cc3f38081017e 0x7d4409822b0016)) (q (w 0x87416681f303ee 0xd22005c00d0b2a 0x204c3f3808105ae 0x15ec2b384ad08fa) (w 0x20fc41a86ab0d2a 0x14c42ca800b13d2 0x2e10e800d016a 0x1d3a010c32f1415))))))) (q (q (q (q (q (q (w 0x185c18486810016 0x2e3b580b5059a 0xf2a039c39b0485 0x18ec2e38549012a) (w 0x1a7c34d84e30a7a 0x1f5c37280730b1a 0x28ac00685950fe6 0xad41c8838f1032)) (q (w 0x4942988387016a 0xf02053c00d0e9e 0x1abc44589e903e6 0x12b40b4857b0ffe) (w 0x42600685950a62 0x159c0f983c10205 0x1aac445889d13d2 0x1d3c2ca80b50d5e))) (q (q (w 0x7dc2c04129801a 0x87e3b589e903e6 0x159c23e82970205 0x4a410f88350d2a) (w 0x1d3c2ca80b50212 0x2c053800d0ed6 0x1ffa005c8130ed6 0x2f7c2b384ad0986)) (q (w 0x20d435586950af6 0x165438880b5107e 0x14ec07d40a7801a 0x40e00688130ade) (w 0x29c4f4810983e6 0x1dac298874f1026 0x109a005c00b001a 0x4241764129816a)))) (q (q (q (w 0x1a5442e85750aa6 0x204c3a78567014e 0x1dac05a85310b2a 0x7cc05f4109801a) (w 0x118c05d82f5043f 0xa3e21e881307d6 0xa3c29880a71025 0x1f9c351847d001a)) (q (w 0x4243a78a570ffe 0x9dc3a740a78ed6 0xa3e08b88130213 0x29c00581090f39) (w 0x1741ff41099026 0xa3c40988230946 0x1e74084810f0e9e 0x16c2005c0a70016))) (q (q (w 0x7443e540a78966 0xa3e16a83e08213 0x244214bc0490c05 0x83c3a742af835e) (w 0x2c3c281031026 0x7f419482fc8017 0xc7c17e410385ba 0x6741a3434985b2)) (q (w 0x81c16c831f0072 0x58c3ce439b8016 0x1b9425b87b30736 0x1ffc00587f30fae) (w 0x204a1cdc00d0002 0x1a5403943c181f6 0x218c1878835095a 0x2d4006856f1442))))) (q (q (q (q (w 0x1cc41cd8785018a 0x15d429483c080e7 0x154c2ee885d0783 0x15bc5108a01025e) (w 0x1e14062800d11ca 0x1a8a097c7310736 0xb0415c89630236 0x4bc025823f0556)) (q (w 0x2884092800b01fe 0x2d400688e50ade 0x46e01c839b0f0a 0x204a097caf31031) (w 0x4bc08d83e18416 0x2c01c80730f66 0x18dc35584a480e7 0x212c1c8838f107e))) (q (q (w 0x1b94039879d16a6 0x15bc51087f30fae 0xe6c3c280c5001a 0x2ff423240738e62) (w 0x143c2ac85030982 0x1f9c005820b07d6 0x204c03980010ffe 0x46e1728b5480e7)) (q (w 0xf02097c3e10015 0x288409787b30ad6 0x1f9a1cdc00d0ade 0x1cc38882430d92) (w 0x66220dc8130783 0x20243ce82d9022e 0x2d42b085630f0a 0x20d42268862884f)))) (q (q (q (w 0x58c357861d0aee 0x58e2b5828103ca 0x1c44213812f0835 0x21741cd412f80e6) (w 0xada097c12f0d2a 0x26c432680790302 0x2d3440941818ad6 0x1cc388800b065a)) (q (w 0xa6c362439b825e 0x5c433e80671726 0xd944c58a130ba2 0x239c256873112aa) (w 0x1ffc005800d0af6 0x112c5df81f88837 0xb3442589e901a6 0x12b42b8816d0f3a))) (q (q (w 0x262c05a800d04b6 0x235a0b6c00b12aa 0x6443ce442787d2 0x77c21388090b7e) (w 0x25e406982ed1086 0x1c4440c812f1682 0x175432180b500e6 0x217455f8b630c9e)) (q (w 0xe6c3c28bef0fe6 0x1b943eb800d0b32 0x12c40b687308323 0x204c105841b0322) (w 0x2afc5b1864f0bf2 0x1a5442a888b10ba 0x1f5c12186930d3e 0x1664097800b0fe6)))))) (q (q (q (q (q (w 0x1cc3888819001a 0x1ffc1cd8785016a 0xb84193803682db 0x82c1e084e30f3a) (w 0x1f5c37287311026 0x34097800b0fe6 0x2d403987111032 0x5e201bc39b0f0a)) (q (w 0x1304045c08b0a82 0x2554371867d02ae 0x21a0c8c00b06ca 0xbc0dc829b0582) (w 0x644104805100ce 0x5b401b80e706ca 0x15bc0398711025e 0xd2a017c00b001a))) (q (q (w 0x15ac0bf8175095a 0x16ec40c4037859e 0xdc401b807380ca 0xde00683870016) (w 0xda039c07304f5 0x20fc43180bb0b2a 0xca43c2833b0c52 0x91c150861107ba)) (q (w 0xb54006856b057e 0x2c1b881730f3a 0xde1c3802f0f8e 0x2c1b882bf00e5) (w 0xf8401b802f0f8e 0x114c40940378016 0x184440c8069008a 0xdc415f803707b2)))) (q (q (q (w 0xde005802f0f8e 0x1922039c1570ec9 0x2ff4039867d0982 0xdc415f80b90ffe) (w 0x165400589550f8e 0x203433e4073801a 0x1844143815702ce 0x2e6005895506e2)) (q (w 0x4be0058a5d1409 0x2e409780730f09 0x58401b87b312aa 0xde005802f0f8e) (w 0x2062039c047156d 0x1f1c00582bf148e 0x12c20840b9805e 0x3fc0c98a0103b6))) (q (q (w 0x1ffc21e807b008e 0x2f7c3f3847d0d46 0xb340d280b502aa 0x31442588350d2a) (w 0x1e7401b87310e22 0x1b5405c800d0b2a 0x1f1c0058359057e 0xe8440c404b805e)) (q (w 0xafc57f407b87aa 0x1f1c00583590646 0x1ea025c04b005e 0xd6402587850652) (w 0xbc3e3800b057e 0xafc1b5885a8097 0x178c55d84ca80f7 0x2c1058a050652))))) (q (q (q (q (w 0x9fc05f87fe8173 0x82c05c8785059e 0x15ac005802f0f8e 0xdc398804b0f66) (w 0x204c3f3800d0b2a 0xb0415c80868017 0xcf40b18566801b 0x2c3a7402f816a)) (q (w 0xde1fc80148017 0x12e1f584950a3d 0x2e64aa843f0d69 0x7e2097c5ad0015) (w 0x55642582ed0046 0x520b1c0470bdd 0x68c3124167808e 0x229422f80730156))) (q (q (w 0x1314023843d1152 0x121424187ef0fe2 0x1eb2039c47d0e16 0x12b444587a112de) (w 0x2ae433287c10cd2 0x1fc43f78001019a 0x125c24584910e16 0x10ac21480b508fa)) (q (w 0x12ec2dc416d8fc2 0x5ce00587fb044a 0x5b40b9859b0f81 0x14820b9c7e10016) (w 0x438585470976 0x1f8406b80f70fde 0x1fec3fa816d0026 0x2a0bac7c10016)))) (q (q (q (w 0x255c3fd41918976 0x1cc23f81d50fe2 0xb3c39580d11366 0x160c3d6837502da) (w 0x5cc0c8800b0f42 0x1e5a039c1750fc2 0xf4405d8567124e 0x10fc0f9899708fa)) (q (w 0x1fbc05f83eb05ae 0x1fd40b9819100e6 0x2a039c7e1016a 0x3de3f087ef01ee) (w 0x2a039c0730e91 0x73c005416d8922 0x5d6262800a82e7 0x2a0d1c4930015))) (q (q (w 0x72400541b9839a 0x736263800a8393 0x2a0e7c4db0015 0x136400541db89ae) (w 0x91e26f800a8487 0x2a13fc4dd0015 0x13c400542878866 0xa8624b800a8537)) (q (w 0x2a1a5c48b0015 0x121c005439b891a 0xf86276800a8783 0x2a0eac1d50015) (w 0x12f400544118972 0x109e26a800a8837 0x2a0e1c1c30015 0x75c00541bd837a)))))))) (q (q (q (q (q (q (w 0x74e0e9800a83af 0x2a219c4fd0015 0x13dc005444d89e6 0x122e27c800a890f) (w 0x2a246c4f50015 0x1304116400b89f6 0x7460e882c4845b 0x422088c48f0221)) (q (w 0xefc3604109865e 0x1246146861a858b 0x1292020c5650081 0x75421944938b32) (w 0x64446244978542 0x1ce039877f094b 0x982259c1910b05 0x2e12214c42b0852))) (q (q (w 0x123c2f7442b808e 0x10a4385824b008e 0x1f042cd80f70002 0x1dc03a807100e6) (w 0x1ce3f08417082a 0x28e24380a30899 0x25ca07bc0470911 0x104416b44b78026)) (q (w 0x1f840b687491282 0x105403b807500e2 0x3b402f44b9882e 0x103c205820f0432) (w 0x42c1f580bf09d6 0x4c527405f82da 0x102e1078ba48217 0x1cc3fc85950851)))) (q (q (q (w 0xc5a039c4b90fde 0x1cc12580470696 0x1c403b8075082a 0x8f2038c7fb082e) (w 0x27642828039079e 0x1f82039c2d9041e 0xd2c239407180e2 0xa1c0eb800a80eb)) (q (w 0xf6c08a862c80ef 0xd2c02e81d50292 0xc5e0e180868497 0x1d7a1e7c20f11a9) (w 0x1c4a20ac6fd0002 0x3bc06e867712e2 0xf4a20bc0e50002 0x1e453280930516))) (q (q (w 0xe2416a8b67060e 0x18ec12e87010ac6 0x1a94357885504d2 0x435985970aea) (w 0x58437d80710ad6 0x19dc4aa870306ee 0x39400080ef01ba 0x44a484170a52)) (q (w 0x2aa203cc0e5082a 0x24e072841506ee 0x1f1447483e7075d 0x7ac34a8847149e) (w 0x1f24281825d0f22 0x2ec04987cd0b2a 0x3bc32f848505ba 0x1c1420a837701ba))))) (q (q (q (q (w 0x168203cc0e500f2 0x1032049c59b14aa 0x21403e428b850e 0x10362f486f880fb) (w 0x34439144178e5a 0xdbc18e44298f5e 0x11ce01c8452863b 0x208c01c89d507fd)) (q (w 0xbd416784288973 0x1c42d7442985da 0x12f603889a28977 0x1b7a261c0710d19) (w 0x1c42d544c580e2 0x132e038864e898f 0x173a26ac0710b91 0x1c450144d780e2))) (q (q (w 0x136e038860689b3 0x167a26ec0710b51 0x1c420c44df80e2 0x13ae03886508833) (w 0xe52276c0711169 0x1c40c4439580e2 0x13c60388ac68313 0xf4a142c0710509)) (q (w 0x1c44c943d380e2 0x13d60388b4e89e7 0x292a27bc0711775 0x1c442144f980e2) (w 0x13f60388a7089f7 0x124a14ac0710529 0x1c42ff449380e2 0xade03882b68a3f)))) (q (q (q (w 0x184a178c07105e1 0x1c41f1452180e2 0xcf6038833c87c7 0x138a0f2c07103c9) (w 0x1c414044e380e2 0x4a603881288503 0xba0c0c0710301 0x1434182402f80e2)) (q (w 0xc1632184ca80e3 0x157a07bc43d01ed 0xdb4446450d85b2 0x1eec5a687728a83) (w 0x151e2588a6704d6 0x10f402384270911 0x10fc20888288913 0x22e0ad808a8b03))) (q (q (w 0x8fa2cfc4830ff9 0x149c01645a780b6 0x21a016c013041e 0x194a2d4c1c303ae) (w 0x8bc4df855f0162 0x2d443a587e30026 0x16ae40082db042a 0x91229bc56f0a6d)) (q (w 0x2e7402e832d04e6 0x26fc32945ad842a 0x16be2ad82df05ba 0x16bc34e810b0ff9) (w 0x42e10a87af0ad6 0x1d2c10a85af0b59 0x14dc2d5810b0e1a 0xe411e410b8fc6)))))) (q (q (q (q (w 0x85418f825d04e6 0x14dc08587990e96 0x9761bc84b28217 0x3ea085c10b100a) (w 0x81e3a58801040e 0x14a4103410b8216 0x70c316410b8216 0x81e19483d507ae)) (q (w 0x16ec31681d707b9 0xd8c25942738756 0x16ae16c891c8a6f 0x5da2d6c1910afd) (w 0x111c12b80190092 0x4c2af84b306c6 0x42c06b853b041e 0x3ec00989bf0b5e))) (q (q (w 0x201c400874b041e 0x6e4043410b8fc6 0xbe2cb802e8373 0x9de13b810f0945) (w 0x78427c80231099 0x262443186450512 0x222c19d83c5078e 0x1a4c34f82690c76)) (q (w 0x2043fe4289859e 0x159c45e84831002 0x200219dc59b016a 0x15ac4e888271712) (w 0x166c36e87d30512 0x42c3c0869f0c76 0xf8c09683ca8947 0x13aa096c59b056a)))) (q (q (q (w 0x13e641e890d0a5e 0x20040968b89157e 0x222c42e88631132 0xcec34f86950c76) (w 0x1e0436e87d30072 0x159a096c59b0216 0x1e641c4812b0946 0x42c3c080b5025a)) (q (w 0x284164412b8b36 0x7cc05d8143047e 0x2624431821d01fe 0x215441a86810d12) (w 0x1d9c41386330c6a 0x1e64017880510e6 0x174009827701ae 0x159c23e87e31002))) (w 0xefc05a86dd0fa6 0x12d8b36 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(2,140202229817494),(3,4722789869618968829974),(5,122060287901856),(6,97318390276254),(9,1876195),(10,15168225446),(12,10872832132),(15,15973761190),(16,7416460409127688257689),(19,102770058438102021453553669),(20,8449437548157311557765),(21,828762948764041385),(22,69218825421186621683056793),(23,37781367125941306433904646),(24,534847829968333896031388483717),(26,108312969625746),(27,15167963207),(28,12282306727),(29,1261056276323049479),(30,77078318979195461024882713),(31,1387155418165714973),(32,846779399874979867040736985104),(33,1859747),(34,17114718383),(35,14430052551),(36,11342766243),(37,8449631219985866236036),(38,145136608681988),(39,8449478081653469487237),(42,1031425481080356997),(47,125908377215157),(48,900803498022609028),(49,16040648871),(52,11745435815),(54,12282355879),(56,990910679707459765),(57,8449478081654409306281),(58,999917328870744262),(59,999917878022512785),(60,58035117824051541931892780),(61,869299193835266217),(62,97318323159199),(64,125908511432870),(65,972895730502254742),(67,11678236816),(69,8117414171978432225428),(72,477902286077384006811490975896),(73,391859901187997744),(74,24482445096286304323436550),(78,7121289990347640987785),(79,6715371516291514327085),(81,122060556402833),(83,14020102025496207138845),(89,90673421386694209130831914),(90,974901),(92,8117540287062253871261),(95,125908377215140),(101,1062975419295572137),(106,1703885825068828578299368362262532),(107,140202900578473),(123,122060220833993),(125,15839568036),(128,1144013822027341973),(129,869294245227552916),(132,7969862727489610219665),(133,14228562004),(134,8191345276105998401687),(136,118210990121107),(140,26599578012717786016718868),(141,828762947891437715),(142,14020552418997472043100),(143,963857191877664914),(144,963870386419859607),(145,1004420376862843026),(148,2596457940876739434615061233377286),(149,7822180641773726425113),(150,62478888341277636620399017684225187893),(151,17114259615),(153,869295345343078544),(154,1017922379652071586),(155,117659019706457),(156,100066363891861),(157,1031424932129742981),(160,16980476061),(163,65288783485265699161686164),(170,93098061256592612749836322),(174,102815210102916),(177,14497276105),(178,559605119375428575655932231843),(179,124259243991206),(180,995364242830393397),(181,1148522371202113708),(182,14564368585),(183,8449577170191993077922),(184,855787295844049043),(185,12953329821),(186,16980353237),(187,8449410519962276364451),(190,12618104419557713666070),(192,174245343241615820743776593765341340041222),(196,52174673558423494105301199908495392791),(198,23488880663),(200,2072797),(203,10805829785),(204,824258249557876886),(206,828762948696850591),(207,11806492703664504037405),(208,15237560108916392214578),(209,14564368537),(219,15839568068),(220,95668317438109),(222,10805829789),(223,106114550341785),(224,14362771575),(225,12953329823),(228,10805813401),(230,14832803997),(231,17114587351),(232,7674714822310257369228),(233,10805780625),(234,12953329817),(235,12953329809),(236,130857052070089),(237,2089183),(242,93696363003425501921861638),(243,1017922379652071589),(244,58337607614448570868211866),(245,206716776677431),(246,124258908168355),(247,1441220604597878829),(259,869299194305093801),(265,6936791021115491426437),(267,8707894651363544899717),(269,1139513520800637076),(271,125908377215013),(274,17114341551),(276,1031417234541813906),(277,15369552038),(278,122060086403229),(279,102815948415139),(280,1139513522411446420),(281,55617339989819574940057736),(282,138554371449009),(284,51511966255614090670908775577913057330),(289,1826975),(291,17114587295),(292,1031424932129874068),(293,64987179264703143416766617),(294,6936804533563976466476),(295,19948899512780595463766020),(297,15168430258),(302,16980025517),(303,69218382699322255382610066),(304,576512435189096518),(307,12819243169),(308,3383611),(309,1711438235534327853),(311,36874525160252848241590292),(312,4722929481207282835485),(313,9408708777335932256425),(314,14094393507),(315,1031424931324436616),(316,8449568153646956675241),(318,6789181034780523896965),(319,14967038111),(320,130870942889241370434134022),(321,14499438098204019703812),(322,940872211592954338601718759430),(323,14027399313),(324,62642465751870747184418586618933485574),(325,7969898772232433442952),(327,124826203092707527279206455),(330,7708107968794513469805570184945670),(331,7416419872882415657113),(333,14832771233),(335,57430765657765662059315344),(336,14564270233),(339,17114194087),(343,13909421528066654707737),(347,19646852498292229881921542),(354,477897147441575262054209200181),(355,1076457629264707728),(361,119997251088368066158075910),(363,8449599696438547783849),(376,103064173140964010541621273),(377,8449599694788474773657),(379,999917878962102422),(386,178677753675842),(390,126035239624308497970798612),(391,4722929483404561260564),(395,106114550341776),(398,1139516820879220900),(402,869295344739098760),(414,13909408017268511006726),(418,628942758044547122970399940771),(419,6789181034780524052638),(420,824258248953856148),(421,14564384969),(424,4722929480657527021597),(458,14610105065593773359110),(459,968384433957970073),(460,15168061595),(461,14564384921),(462,7084401007450525270044),(463,9334921798840795529369),(465,7010609527555859062931),(470,846776247359135892),(471,125907236135081),(478,531473138903785504),(480,14564384981),(481,1387138925356883993),(484,534850852282936980198168666248),(487,99517145063468),(488,1031441426750562473),(489,13903864545800483934175238),(496,14967054497),(497,2596366326664002407306112127934470),(500,178125984538628),(505,9408681751889541742758),(509,2670663),(510,1031425482019987625),(511,14362935495),(515,846786653651262990050518294553),(517,8449437547607555776659),(518,93093044179071319994155036),(520,1810645),(522,864785696656367660),(523,93095110232458807612948508),(524,222658218786882),(525,1810589),(526,12544182333624451440660),(531,1827031),(532,11364149214791137140772),(533,1148536666665402569),(534,201218077835310),(536,3210012722242485723161),(537,120960776274080),(541,10256772556582583205911),(550,122060556402896),(553,15973785766),(559,990910679573217413),(563,8449599696438547783828),(566,14094360739),(567,69219342060636069860417682),(568,1387210952025743396),(569,130857253134505),(571,118761685926086),(572,118210990366873),(573,9408668240540568068240),(579,122060556402848),(580,14430150857),(581,122060556337312),(582,999920078052524192),(584,111233572193083547923767343),(585,7708107968794144530410048858595334),(587,990906280721260697),(588,103367511405016791560798230),(590,15369650354),(591,869295345276100761),(594,16980123829),(601,2072764),(603,129757741752521),(604,8449509606851800801427),(605,207182076607275012),(606,19042721724462630468452358),(609,119697676243873786583597085),(610,37782953550438543214755846),(611,1783450743219552262),(612,15369535652),(613,217710416461890),(614,140200685977744),(616,23488880670),(617,1139514621720625180),(618,1765436344710070278),(619,1841997538375368710),(620,224307486228546),(621,216061149020226),(622,220459195531330),(623,213862125764674),(625,113945870481970540329541638),(626,126035239624308497970798660),(627,117657945448533),(628,12617996332616766644249),(629,3911128624576359579676),(630,32039338422149743168847878),(631,19948899503771746941583364),(632,51176616607988650182734148460234194948),(633,6490688005465923760694836446035974),(634,63140926257720753223925825937076371462),(635,6490688014532978164838987271962630),(636,940873120095280123228732219420),(637,32039338422143145293692932),(638,1837537374759305261),(639,139103590260905),(640,855785096552530089),(642,855784546662498473),(644,311734541576104389581135519089661565116452),(646,124258908299445),(650,576509134506467348),(651,905319193217540233),(652,1693422187287609409),(653,139100368994348),(654,4612077878327770497053),(655,119697676243873785040093229),(656,6247244626905520860370820571119620),(657,77075773301490041740353689),(659,8449514108801221181593),(667,16980074677),(671,959377234837315717),(672,869295895300251795),(673,1693453527530078296),(674,25234210844),(675,7707944592145384124258159298256925),(679,131403519107230),(683,15385134061506068627506),(694,102266795630643),(697,1032480683002407275170045272084),(700,113945981428162206223736900),(704,125908578640073),(706,7010587004609315938448),(707,8449599694788474732692),(708,12618536781614682906631),(718,139103120826522),(719,963886874463207449),(720,206714025189441),(721,11806492703664235733037),(722,14647102120587623063570),(723,7416383844085530919057),(724,12953436321),(725,9408668240540769443993),(726,2072812),(729,93394242494713510052266004),(730,3449173),(731,3547417),(733,140200686117008),(735,6288235307460345269194200354848786),(737,7084410014100092207265),(738,475425801314538005363451691156),(739,3481969),(741,93998336303003415255498774),(742,55617340025843423485517960),(744,140200551866512),(745,866661395011171209220746100758),(746,3252503),(748,3350807),(749,140200551833744),(751,3449113),(752,10330573032681254363156),(753,8449478081654275063981),(754,3219739),(755,3547437),(756,1387155418031472665),(757,3350811),(758,12550824068),(762,3186983),(763,3219749),(764,3252517),(765,216059135696900),(766,106114751766686),(769,7416419872882549883033),(770,125355131347008),(772,12282388612),(773,3481901),(774,3252551),(780,109412279795844),(783,316950432973813390959104466969),(785,3547447),(787,109962035609732),(789,774708206148550700),(790,106114751733918),(791,92369849565316),(792,139648849559684),(796,117110136389781),(797,3547457),(798,125355198398596),(800,729668911339962396),(802,169328347652115),(804,66498779238551853317988485),(809,954852191243370580),(810,810737003167514676),(812,824254399589310608),(813,534855083523274103454310801556),(814,77076031339689756171345942),(816,7859159753297432445061),(817,3383639),(819,9408663734191557648528),(821,58035376132517817715196052),(822,4612082370932281589780),(829,1134996176338190460),(832,1396149973036736550),(836,1396149973036736534),(837,990909029164671124),(839,7859155233203050152083),(840,208915598639149),(843,69218825493248065018437796),(844,117661167190105),(846,4612235516961393926169),(848,279253417023684628),(851,12544457075192289206301),(852,7859263336088862007444),(856,8117540287063797440674),(860,26599504347338682325344261),(862,8449581680389965389993),(866,95668317429913),(868,1031441426146427033),(869,3210116310531876249645),(872,1148536115432898704),(876,905324141758152857),(877,855784546461098137),(883,140202632290448),(885,9334921798841265365145),(922,1387137825308352517),(937,8449437544858776707205),(976,139102986444987),(987,531473138903621649),(997,65288783422205408773832849),(1005,7416460409127688241305),(1034,1711438235534057517),(1037,562996686222671897),(1040,8449581680389965119581),(1041,125907370434729),(1043,1441222253865320493),(1044,8449599696438547857609),(1048,576507485104783385),(1050,3416373),(1053,4722929497700427300923),(1054,1711438235534458939),(1055,3449141),(1058,864796144299327633),(1059,3416405),(1060,1540314091997552725),(1061,169328482099220),(1062,14647012050793696116740),(1066,3383607),(1068,15168135315),(1070,3416445),(1073,169328750534676),(1074,1441222253865263151),(1076,12544673261168609632338),(1079,9335043392732400189484),(1084,8449626715836416032900),(1085,1031440876323504291),(1086,990910679572750483),(1087,27808540860944495759736852),(1089,14020102025496744271917),(1091,3210116305033915211784),(1092,999917878962200774),(1093,3547445),(1095,15168348338),(1096,3449143),(1097,846777897163530403),(1100,1387141124380139545),(1102,3449209),(1105,959370087072440467),(1109,139102516519069),(1110,16980287676),(1115,2393542227302386202213211216969736),(1116,125908175700131),(1117,1148522370127544364),(1118,116561655046169),(1119,101716973527104),(1120,92369782513728),(1121,120960373481631),(1127,1693423836555042901),(1129,833258850064269364),(1131,576511335677468740),(1132,64382716314359581811826824),(1134,7121258459103539544200),(1135,869298094323474579),(1136,846777897163366547),(1137,855786745887121574),(1139,14020102025498287841309),(1140,1531271707766587412),(1142,120960776315028),(1143,1031427681110368419),(1145,846777897163497635),(1147,1031448573777354885),(1148,828762948092846230),(1149,6789226075724264423568),(1150,64684320575458385446764693),(1151,869295345141883030),(1154,1387138925356941332),(1155,1031448573777617060),(1157,55617007930405251917725829),(1158,1711438235534327867),(1162,139102516633773),(1167,16980123805),(1174,109413689352324),(1185,7896021708000048857174),(1194,102815948365981),(1198,38688024543115987095158816),(1200,67102393593621030745907350),(1201,4722897956008549023776),(1202,4722762835374673100832),(1204,8449581680390569140357),(1205,7822230220408129495172),(1206,11585104753182225391642),(1209,1062975421309165769),(1213,855787295844180131),(1216,1540282755446382614),(1218,65289410679062857581273236),(1219,1391682661991268460),(1220,169328750534692),(1222,140202632290487),(1224,6936804533563640979589),(1227,139102516707476),(1228,55617340003333672759754888),(1230,1860053724232704050),(1231,103371385505016089722675282),(1234,11806492703664504037401),(1235,55616971036922052972101768),(1241,576509134372225044),(1242,562985691509088301),(1244,7932928714643804045465),(1247,1031448572972007557),(1248,3514649),(1249,12483649703),(1250,855785096552456355),(1251,102761941677051505598177305),(1253,7932955736791659724953),(1254,1441222253865181216),(1255,7969961814379738636420),(1256,11806492703664705347609),(1264,11437373172956055093273),(1266,869298094457921684),(1267,106115691372688),(1268,169328482099236),(1269,122060555853971),(1271,1139514621720789020),(1274,7121271974300132548756),(1275,38688873147393170668232729),(1276,209465555992664),(1278,11437512780696078565398),(1279,842272647731773588),(1286,1026921332166959257),(1290,4722929483406507417620),(1291,7416419876731041923217),(1292,66497856896837421186056339),(1295,100067638698036),(1298,4722929499901195419736),(1302,8449455562006669320340),(1303,62870636635070971071570060),(1307,65289927187904619238072468),(1309,1139513522411446436),(1311,999917878961709203),(1316,1062975419295498403),(1318,14362787959),(1319,15168364722),(1327,869298644078395420),(1329,76169337240737896247361660),(1330,792376530542399082087926087711),(1331,14020102025496744124445),(1337,15168086163),(1339,69217681669002059599462444),(1340,8449455563656137965612),(1341,869298635421351964),(1342,1139514622123343916),(1344,38690238463185092702781476),(1345,7121294495048188510236),(1346,8707894645867127799956),(1347,8449581680389965250708),(1349,842274297536159913),(1350,7121204404911619604625),(1352,1135009372893569078),(1353,7859258841836089974932),(1356,990910679572963476),(1358,76471494881641461646311452),(1360,124258908020883),(1361,16980476117),(1364,16980082845),(1365,7121289990348245041297),(1366,869297544769233062),(1368,959382182840967301),(1369,983017480915911197966488092676),(1370,990910679707459780),(1374,828755251310010501),(1375,208915800236139),(1382,1711438235534458931),(1383,99517815881786),(1384,26307452958),(1385,1711438235534450733),(1391,7969822189595405746312),(1392,65288746528717261757423752),(1394,1387155418165714969),(1395,1441222253865050129),(1399,954846687443263509),(1400,828755251310133393),(1402,7969822190145161576581),(1403,7416406365932159795353),(1404,8412530542063110160412),(1405,7084364974254185283648),(1408,824257699868868660),(1409,954868685662224433),(1414,13577880068937164128304),(1415,1144013822497169554),(1417,1031441423998886021),(1418,6789194547778630516869),(1419,9408668240540568248489),(1420,58035228527042230006104228),(1423,125906229436562),(1426,140203705983159),(1428,60453080143750191348121732),(1429,13577380159482920968209),(1434,2398342472200383283220),(1435,8449581680390569533588),(1436,815249400431583365),(1437,76774906955189633609343124),(1438,999920077649698973),(1439,8449599694786998206597),(1443,6899911046515465175184),(1444,1139516820744904867),(1446,1031427131354554541),(1449,38688024583651132856049689),(1451,6936804533563036999813),(1455,14020102025498287775773),(1456,1711438235534204957),(1457,1711438235534270541),(1459,11806492703664504234032),(1460,1441187618846335021),(1461,1139541012214628396),(1463,1031445275377049801),(1465,139102516633757),(1467,16980353052),(1468,17114521790),(1475,1148536666665427142),(1477,999920077649633427),(1479,7822243744401822089300),(1483,124258908332215),(1487,161631296610341),(1488,139102986395821),(1494,12544740816812287483957),(1496,76471458001670711253639192),(1499,2393542236975084175330592359088136),(1500,999917878961954963),(1506,1531274456680013844),(1507,626453277144555715635190382620),(1508,851279846650101788),(1514,65289927187904619238072341),(1516,1139514622123278364),(1519,1693423836555026457),(1523,103368729025234195102474310),(1527,169330495365139),(1529,842272647731814548),(1532,959369537316626589),(1539,851283137400242204),(1540,851279846649987100),(1544,968378385771700377),(1549,1387155418031431685),(1550,983017481616946023962465419270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369363 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc40284ff1001 0x199a19dc6dd0fa6 0x8ec02b8051171e 0x1e6401c83270a46) (w 0xaac58181f30676 0x18ec44583c51312 0x166c1df812d0d3e 0x1b6c1fe8800825b)) (q (w 0xe1c1c48799064e 0x1e04095870d025a 0x1ebc403874b0216 0x204423f88068257) (w 0xcee5f78c1c825b 0x102a251c3611431 0x7540a5440b865a 0x16be42a81e48a47))) (q (q (w 0x4c02489bf0c61 0x102c10787ed0a4e 0x16e616e82fc8b63 0x207a2e0c5951049) (w 0x4044fa45b18b62 0xca42a088f3161e 0x16545ef410186da 0x17262ca81ea8a83)) (q (w 0x1a542e484a51049 0x16c438c80010f9e 0x425287ce8b9f 0x20942ca85468baf) (w 0x173c42e881f0bae 0x1f3c08087390652 0x1e942d887190002 0x4062d88719090a)))) (q (q (q (w 0x23cc58786610c61 0x27e441e45479146 0x175e10780be8b9f 0x404403881f0fda) (w 0xc7c039881e8203 0xfda039c7cf0202 0x384358846502da 0x621fbc00f002e)) (q (w 0x92407a80e1068a 0x44038547103e 0x40418f8073077e 0x2c62039c5b10e32) (w 0x110414e800d0452 0x11cc13c83fd033a 0x27f2070c03907a2 0xe455640f5816a))) (q (q (w 0x12140f541018646 0x1be45d8870284f3 0x8444df429d953a 0x1c1419486fa868b) (w 0x2bc1d14473917e 0xe8e0248018815f 0x1e9a2a3c2bd037d 0xd5c1ce45b19506)) (q (w 0x2fe43a5439d8b62 0x1a2d8c7410e36 0xa844c245dd820a 0x68c0ba887c8bdf) (w 0x1fa41a580828bff 0x87407f80f48107 0x59a17bc16705ee 0x22a300c0430092))))) (q (q (q (q (w 0x131a045c2e90982 0x10ca156c2b3055a 0xa1c00544c1850e 0xaa42e1400b83a6) (w 0x163c154c5db0ba2 0xa1c3f446078b16 0x184e0e980868c23 0x121a30bc25b06fd)) (q (w 0x2de42c580a30552 0xcec28f42a98736 0x1a54445833b90ba 0x110400c451f8d3e) (w 0x189602e82768c37 0x18c60e98197010d 0x2e1a321c16d0b01 0x96c29c464b8782))) (q (q (w 0x193e2f084bc8c9b 0x1db2328c42708e9 0x197e40e87b5102a 0xc9402b802b0265) (w 0xc32015c49f064e 0xa840a441338962 0x14458a432580ba 0x88c0fe8240893f)) (q (w 0xae615c89988483 0x1894330c3ff1045 0x52233bc80b0ccb 0xe6c51b467d83a6) (w 0x65411386128d1b 0x74c14f40318062 0x273c23a8af504fe 0xc9c4e5855d0736)))) (q (q (q (w 0x2bd20cac677022e 0x65408b83270062 0x19f2018c6770736 0xe44dc411780ae) (w 0xc9c1cd8031139e 0x154c19f40318cee 0x8cc32a41958672 0x43c193805704fa)) (q (w 0xfcc0bb82570226 0x23e40ff8b170cce 0x1e3408d865505c6 0x9da0bbc039064e) (w 0x2b42028c17700a2 0x1443c3417789b6 0xc842d5875680a3 0xc8416c81468467))) (q (q (w 0x21c28b867c828f 0x2f9a13ec311054a 0xa2c0a4827f87f2 0x74e043851703a6) (w 0xa2e19082d90d19 0x122a14fc4d30e6d 0x592152c1db0322 0x18b450b41658086)) (q (w 0xc4619183a513ce 0x2a8a038c3c100e1 0x75c1ed43398a72 0xcfc18b83da867f) (w 0x26e4119827c862f 0x1da401887631396 0x1054190847d08fe 0x2384126433f85b2)))))) (q (q (q (q (q (w 0xf22126c32105b2 0x93420a43a58542 0x1da419f865c849b 0xc8418a80ff1822) (w 0x1dcc2cd841505b2 0xe941c0433f8ebe 0xcfc1db85170762 0xc8412687730b56)) (q (w 0xa1c152424d882a 0xcfc1db85db0c62 0x93612684150ee6 0x1d8a13ec2a104f9) (w 0x1182126c759049a 0xcfe35482a58822 0xe960b686bd0ed9 0x29da1e4c503120d))) (q (q (w 0xe9439d43f3840a 0x1d641268767074b 0x134e16c888e849b 0xc3a126c24d0ec5) (w 0x2dbc23184ad0176 0x2082231c3eb087a 0x120c3368a250176 0x5b43b684630ed2)) (q (w 0x15ac2cb82cf016a 0x1d7c3b887630eba 0x76c2c74463849a 0x16ae1c387730a2f) (w 0x17940d982b109a9 0xf1c1e2819502a2 0x26944c484ef03c2 0x2f4134863b1116)))) (q (q (q (w 0x1a4c34f80c50192 0x1d8435f85671366 0x2f63ae82cf016a 0x120c3b48b6f0ec5) (w 0x1d7c3b685ab017a 0x166c2318175049a 0x19943b640bd8ebe 0x2f437e803108d2)) (q (w 0x11a433040bd8e76 0x1cec20a81958062 0x18943b680bd0ece 0x1d9c39d84150eda) (w 0x8a457840bd817a 0xc9c01c811b168e 0x936108862a8367 0x1cec05e81b30ed9))) (q (q (w 0x241c21e866088c7 0x16ae28181ff172e 0x1d9c2ac89070ec5 0xd522f2c463082a) (w 0xf42007c00f02ba 0x118c20a87670bca 0xa8c59243558e76 0x84400c800f04aa)) (q (w 0x1dcc1d885ab06aa 0x1d9c05e82e10e76 0x3e3b68463082a 0x1da205ec3c11569) (w 0x120c45d421188fe 0xd560ed898c8547 0xe4188400f801e 0x3e00787728623))))) (q (q (q (q (w 0x52a231c5950ee1 0x1fc02c81d310d2 0x3ea02cc4390542 0x14543ac45e5879e) (w 0x1db429485e50c27 0x1a5232ec00f0eb6 0x165432e46618266 0xfcc17f465d8e76)) (q (w 0x1c7416d84a3180e 0x1e43ae876d0eb2 0x212c2ba87590ad6 0x21742b981c9095a) (w 0x1a7c34a871d1116 0x1d7c20a851909c6 0x1d6c2b187610d7e 0x165439d865d001e))) (q (q (w 0x18ac477876c80f3 0x297c18080dd01de 0xf3c03c83290e3a 0x18c0ec40798e76) (w 0x1da41f38013081e 0x1db402e82a10a4e 0x1d8c37e8bc508ae 0x1a5435582790b6a)) (q (w 0x1e425881330af6 0x1cec32e800f0eb6 0x3c3ad86130b2a 0x91c4b040638b2a) (w 0x18ac1a2876280f3 0xbf4081855b05be 0xca403180bb041e 0x13142ba41038eda)))) (q (q (q (w 0xb542b58b6714ca 0x1d8435f8c070eba 0x9a42cb800f0eb6 0x217434f863b0d26) (w 0x29e43b641338d2a 0x1d7c17580bb0266 0x14642718415065a 0x1d8435f81030ebe)) (q (w 0x18c007875b0ac6 0x4ce2b484ca8207 0x2caa081c1030e75 0x258c27681d9885a) (w 0xd6c3af828510ca 0x62c2b585710eba 0x1a0c34080f50aae 0x13ec20c81df03c6))) (q (q (w 0x21742e382ed157e 0x1a6c42a863b1116 0x159c349869f0d2a 0x158c3b086bf0b2a) (w 0x34c007875b059a 0x1d64068871d0186 0x12bc031844b0206 0x3c2e4875a848f)) (q (w 0x14a4289876c84f3 0x16542bc857b07ce 0x222c42e82ed03e6 0x91c13c869f0d2a) (w 0x1d64007875b059a 0xc141f442478206 0x22403c808684f3 0xcbc3af886509da))))))) (q (q (q (q (q (q (w 0x1d740b8862b1216 0x35c2ab86c50ad6 0xe1c0c580ff0876 0x1db434080f50026) (w 0x7740ef81e30baa 0x2d8c55f84fb0996 0xb342b187610d7e 0x30c069800f0eb6)) (q (w 0x34438e80cd0dfa 0x18c16682ed10ba 0x1a4c42a8695048e 0x159c34f888b0c76) (w 0x1d6c08187590ac6 0x18e3b9873b001e 0x18a03cc44b0341 0x104424340638b2a))) (q (q (w 0x62e58f82fe8207 0xf04213810d08e9 0x7fc1264247887e 0x3c5b3875a849b) (w 0x5b416b43058b36 0x1cec3b68763081f 0xc9408b84348897 0xadc0b0837f065a)) (q (w 0x11fc00380ff0306 0x121c26781cf0ed2 0x1afc1e381a50866 0x3c3ad8389066e) (w 0x4182873b0b36 0xefc2258767082a 0x1c1508762800f 0x112c3b384150b06)))) (q (q (q (w 0x1e0c88773077e 0x1dc43b086bf005d 0x45e007875b000e 0xaac1f98af70e75) (w 0x1d8c08b8759060a 0x10543b981cf147e 0x11fc3b4847d077e 0x1c3b8876700c6)) (q (w 0x175c3b140078eda 0x1d64003876d0e76 0x16bc3194007822e 0x11fc2c08766822f) (w 0x11f400287630ed2 0x3c3ad85630ace 0x18cc42a830901fe 0x166c1c482d50ac6))) (q (q (w 0x1c31b889d0eda 0x163b9800f0eb6 0x14e4003c16d1051 0x2a8c3b184bf087e) (w 0xfc5ec43058ece 0xe44184437f94fa 0xd142f68a4e87e7 0x1cec3b487630026)) (q (w 0x143ae85a10eda 0xdfc2594415860a 0xc1420a869f1116 0x3c3ad80050eba) (w 0x110c1088062860b 0x76c1168b3d0ece 0x138c38e87730836 0x3c3ad87610d7e))))) (q (q (q (q (w 0xc143b880050eba 0x16840b18768800b 0x4c3b189730ece 0x14ec002856708fa) (w 0x166c007875b0ac6 0x2c2e84005860a 0x10f41e084608017 0x16002876c8423)) (q (w 0x1d8c25685870ed9 0x222c17681f30176 0x159c16689b30d3e 0x8b6007875b0ac6) (w 0x14a43b683eb0a25 0xbb40f9822d0af6 0x1a7c34a888b10ba 0x1d6c16685630ace))) (q (q (w 0x2a1a116c763001e 0xc163b1822d08fa 0xe8436482a30df9 0xc1405d830f0eba) (w 0x8b43b980050ebe 0x156448343058ec6 0x1d8c18284ad1052 0x1cea182c22d08fa)) (q (w 0x11f44148441049a 0xa8c28486fc86ff 0x1d7429483a1150a 0xdfc256890d0af6) (w 0x7cc176883f0d56 0x143af83eb060a 0x1dcc007875b059a 0x1db4116847d0ec6)))) (q (q (q (w 0x10fc5508996845b 0x2fc009873b049a 0x8b43b8876d07d6 0x190c19c84630ec6) (w 0xe943ac422d8ec6 0x148a116c763045a 0x14437424d8542 0xb1c2c842a38322)) (q (w 0x1dc2dd824b07b6 0xcac0ea8773039e 0x121423f86fd0ed2 0x1dc4031876308fa) (w 0x1d9c002875f0546 0x1dc2dd42a3845a 0xb1e1a581cf16f2 0x1d7a182c0050ebe))) (q (q (w 0x1d8a19cc005123e 0x1dc2182c773060a 0x1da423f80630672 0x18e1168767060a) (w 0x16a419cc2870915 0x12b411284cd03b6 0x18c38e80d110fe 0x1da423f84390ec6)) (q (w 0x143af8773060a 0x1d64166822d0ece 0x16007875b0546 0xe7a007c0690041) (w 0xf0432840638a8e 0x6f40dc422d887a 0x6f62ca82708373 0x9c605a851f17bd)))))) (q (q (q (q (q (w 0x18b2151c8990f69 0xc161eb83dd0756 0xf521b9c3730009 0xc140df83a9057a) (w 0x1dc37342bd865e 0x2e005858e80ef 0xc160c8864d0afd 0x1bfa1acc3590009)) (q (w 0xe7e3c0837f8002 0x97e25c803904bd 0x164a10bc2170009 0x2dbc3c343a58ba2) (w 0x1e0c208877d082b 0x112e24287810906 0x73c44484010899 0x2caa22bc175156a))) (q (q (w 0x164c27684618a7a 0x2b4c5b183870722 0x171c2d183c50796 0x1a5434d863b10ba) (w 0x118e15a85310d3e 0xd1430081110ca9 0x1e1c39e877d0026 0x158c2b3844b0dfe)) (q (w 0x128e3c187790b2e 0x9aa156c5a50559 0x10543c044b98b2e 0x1b0c3c681cf08c6) (w 0x12e425685970ef6 0x128c3be869510ba 0xe7a20ac7790f06 0x11aa1cfc2a102da)))) (q (q (q (w 0x12d42a8847f07f6 0x158c29884e30aea 0x136c32386930cc6 0x165c56984dd0cde) (w 0xf2c1c884f488c7 0x260425a446b878e 0x61e0c381830352 0x11ac0c384d108c5)) (q (w 0x136c26e86730cde 0x2b4c361877b082a 0x1a7c31d86930cc6 0x1e1a0c3c7790b2e) (w 0x1e0415a8265043e 0x61c2578533084a 0x9ac34f85e70ef2 0x1cf20c3c7790b2e))) (q (q (w 0x12b410fc78705ae 0x11fc3c085310af6 0x165c2b181870ace 0x61e3bc8415073e) (w 0x1e04208839f043d 0x1aac44e856708fe 0x10542cb8563030e 0x2d7c26c41878ef2)) (q (w 0x2b4c27984d709fa 0x1df210fc3c50566 0xff42804187830e 0x1654298861e8567) (w 0x1bec3aa871b0872 0x121cfc4e70e9a 0x43fe43fd8416 0x2043f644158e1e))))) (q (q (q (q (w 0x1c4a212c811103e 0x12045db44638002 0x1da235c105019a 0x10fc59b407783b6) (w 0x80e10180048947 0x172a257c5311501 0x10e408289e10902 0x131612d853a8973)) (q (w 0x134607880df0c79 0xaa2105c20b0fb5 0x166c2b342a9839e 0x1df427080f689b7) (w 0x3de3c684db0382 0x43be84790dfd 0x70407b87750f02 0x9e207bc4db0ac6))) (q (q (w 0xc342b4841f004a 0x2174512857b09ca 0x9e63558492804b 0x186c1ff82290791) (w 0x26fa186c43d0882 0x85400242198432 0xf262cd8826842b 0x1c6424380a30c0d)) (q (w 0x64438c81db083f 0x16442178b0c89b7 0xf240d283870916 0x1a7c31d82b5077a) (w 0x166c2b3869b0b8e 0x14d4389442f816a 0x11f40ed842f000a 0x6442bf852909b6)))) (q (q (q (w 0x133226dc7050e32 0x89438485a90672 0x64426d871903b6 0xace18882b28673) (w 0x2cf2188c3390dfd 0x109c243433983b6 0x97612e831089b7 0x1c22139c273040d)) (q (w 0xdbc2be841f0696 0x1c640e783110966 0xad4049870f0b5a 0xc44259836f0e0a) (w 0x1c4a20fc25d000a 0x1bec23e869905ae 0x1c438785610ace 0x107c38681750b36))) (q (q (w 0x166c1e28637113a 0x12cc1b78705056a 0xe1c12e80050622 0x12038c7190a2e) (w 0xb74516425d86f2 0x2004325881e8623 0x107e22b880a86f3 0x12e2ac8ab10095)) (q (w 0xc5a05cc1cd0171 0x21604283ab00fa 0x2ae0a480ab0295 0x52621d85d909b1) (w 0x1218bc44b0dfd 0x14fc00c40b98172 0x10ee08880470c02 0x1baa13dc27b0009)))))))) (q (q (q (q (q (q (q (w 0x944002406380c6 0xb16162800484a3 0x5de27b818f02ed 0x11d20c7c4350915) (w 0x64415444d98782 0xe4c35c84ba8553 0x10c444381ad034e 0x10e406382d50232)) (q (w 0x69e1cd84868233 0x6b6307885501e9 0xcb407681a3067d 0x8c61948230867f) (w 0x121c2c25b0709 0xddc002436b86d6 0xd961b2800486ef 0x121b8c3710009))) (q (q (w 0xb0400242c38586 0x80610080048583 0x120fdc1fb0009 0xd7c00242098412) (w 0xd9e1b3800486bf 0xe0a1c9c5350009 0x96c1c0438384b6 0x95e12d82568703)) (q (w 0xb2212ac25b04a9 0xafc00242c984b6 0xdf61be8004857f 0x1aa033c0670009) (w 0xaec002406b84b6 0x9b613680048577 0x12032c0650009 0x27fc002443191ba)))) (q (q (q (w 0x13862fe80048977 0x12272c5e30009 0x2a2c00244f394c6 0x7a612d81e889ef) (w 0x1227ec97b0009 0x255400245019676 0x144e45580048a13 0x12291c9a70009)) (q (w 0x13fc0024535969a 0xd1e1a3800489ff 0x1229cc5c50009 0x96c01e43ad875a) (w 0x5ae12d816a807b 0x1229dc6490009 0x2e8400240918122 0x8be11780048a7f))) (q (q (w 0x122a3c8930009 0xebc00240cb8196 0x1ee03d8004875f 0x12006c00d0009) (w 0x84c00245579322 0x156e48a80048427 0x1203ec25b00f9 0x96c32f457397e6)) (q (w 0xae615c80048af3 0x120b2c25b02c9 0x82c002449f893e 0x21612d8084800b) (w 0x1f22105c25d1159 0xf3c3a8425b88c6 0x96c4004463842a 0x23842ab863c84b7))))) (q (q (q (q (w 0x4380457d875a 0x1f8a2c0c7910f32 0x20122c9c7090002 0xfca2d2c7170002) (w 0x12411f4107820e 0x78c27743f383fe 0x16be1948a3a83c7 0x222c20b802b0e35)) (q (w 0xb3c22485450d3e 0x17264c0872e8b8b 0x172e2cb851f0a31 0x8cc608827d1371) (w 0x8ce16c83210062 0x1a4c3318059010d 0x212213ec695108e 0xa9c2c78319099e))) (q (q (w 0x198c02c827d0bb6 0x4bc34a88470d26 0xc842e6412f88fe 0xa9e0ed842e84fb) (w 0xa7619683630539 0x279428680b1163d 0x97a058c013063a 0x1b442e4431d8566)) (q (w 0xe542c78089099e 0x215435b8309070e 0x8942a286930cc6 0x3fc54684cc872b) (w 0x2ec112884d072a 0x306c39c871b03ea 0xbb420b82ef17de 0x171434f87211116)))) (q (q (q (w 0x1c9c35b83730a8a 0xb3c05a84b30892 0x7cc07d42258e46 0x151434f888b1312) (w 0x1ccc11286170726 0x896259872305d6 0x43c32081fd02c9 0x1c6c0cc80391672)) (q (w 0xb64190847b00fe 0x437c856f053e 0x89438f89ef0e72 0x2da4390407f8966) (w 0x151434f863b00fe 0x27bc2b7829f0e46 0x1fe25982250e3e 0x13dc5e380ad03d1))) (q (q (w 0x8c42d783291692 0xd7438d833705b6 0x1a7c445840c815b 0x2b438f82cd0a8a) (w 0x1c94031807f0e4a 0xe92031c71b00fe 0x2cac04481db0a7a 0x21941c883cb098e)) (q (w 0x14a42cd83c9056a 0x7cc0fa80fb109a 0xbb45f78c1b0e72 0x1c7c166873309fe) (w 0x18c00086f9053a 0xcdc39386b70e36 0x1a7c445863b00fe 0x18e2a2869b0b8e)))))) (q (q (q (q (q (w 0x1c6a056c3a102d5 0x1fc00086f90366 0x59639980630e42 0x1c940ccc1010e35) (w 0x1fc031872102ca 0x8c0f1807880c7 0x15ac43182cf121a 0x2d422487230852)) (q (w 0x1adc393851f0d26 0x217434f888b17de 0x1cdc2ca85450d2a 0x15c4012407980c6) (w 0x13b40d083cb1656 0xe440a4847f050a 0x77c34080f50b7e 0x55406981e3085a))) (q (q (w 0xb3442589e910ca 0x1c6c03c81b30e42 0x215428f8125016a 0x1a6c2e3863b0d26) (w 0x106434185f90baa 0x2afc5b184cb0e66 0x2fbc35b869510ba 0x1c9c2a2869f1116)) (q (w 0x1e603187370b2a 0x1c6c0ea851f0589 0x1adc03c87250a8a 0x18c39b85950e4e) (w 0x17740cc872080f3 0x163c5bc84cf0e5e 0x1c941d084850b2a 0x222c43187230002)))) (q (q (q (w 0x1cdc06685450d3e 0x1ce403c86f900c6 0x1804088801880f3 0x1c7c1ab80ac80ff) (w 0x217440a872300f2 0x44603187370b2a 0x1a0c0da806f03b1 0x10640c281498be6)) (q (w 0x2afc1e283cb09ba 0x14c42ca82b516c6 0x554088872482ab 0x18c39b87270e72) (w 0x1a5442e869f0c76 0x4462a2869b0b8e 0x1c941ce80ad0e71 0x205439181110002))) (q (q (w 0x1c7c03187370b2a 0x151434a885d00f2 0x1c6c1948272815b 0x2b403c871f14f6) (w 0x1ccc2f2871a8223 0x1cdc2ca883d0a52 0x217403c871f00c6 0x18e05685450d2a)) (q (w 0x1c8c38f85350e65 0x18e03c80ad00c6 0x1c7c031832d0e35 0x1c9400086f900f2) (w 0x12031c7390222 0x175c3944005857e 0x1e6031872d0e66 0x83c056c4c501f5))))) (q (q (q (q (w 0x1e603c871a8223 0x5962b9822f0c71 0x7cc39480bf0e65 0x6ce21f849c8333) (w 0xbb416580630e5a 0x1c7c2a2869f1116 0x1cb403c81990e66 0xb4c263406380c6)) (q (w 0xb7445c407987a6 0x2174275890c8333 0xf045dc41d98d2a 0x1ce039875683d3) (w 0x5120b9c17300c5 0x276150824d013a 0x14e419a85470c71 0xb3c2b584ae844b))) (q (q (w 0x9ce06280628463 0x15542a8898705dd 0x51402b8658850b 0x18a0a2c6310296) (w 0x11fc2e5429d839a 0x46c1148878853f 0xe407080550c4a 0x207c193802b0026)) (q (w 0xc3202ac7a50eae 0xe400983d111ee 0xc8c18e40e19046 0x38440380010f9e) (w 0x1e9440f80550e32 0xe5c40840558eae 0xc765b98062861b 0x1a543f688cf0619)))) (q (q (q (w 0x1e3405a89e9106a 0x10d2186c05500e6 0x10cc055805700ba 0xd763e781d5065e) (w 0x16b40f985070619 0x160c1ba80fc861b 0x1f3c1ae832f049a 0x18a07ec05d00e6)) (q (w 0x2ec06881a50436 0x11fc3dd89b312ca 0xad403f88110d96 0xc3426483f501fa) (w 0x154039878d059a 0x6442d68393100e 0x86c15087ec8437 0x86c1a287ec8437))) (q (q (w 0xa407e421b8026 0x1fb402e82a1049a 0x86c2cd87cf065e 0xa60c880550606) (w 0xa407ec6430fd9 0x86e28480628053 0x104a014c029103d 0x201c1f582f30536)) (q (w 0x1fb4212805d0b42 0x138c28c806908fa 0x75431880630f9e 0x2d43ef86f50392) (w 0x209402a80730f1a 0x1104549429b8052 0xbce1f5846f01b6 0x2ec28084ad0049))))))) (q (q (q (q (q (q (w 0x19b42e580630d2a 0x1bd423f8351119e 0x15416680b50fbe 0xe5a012c0730f1a) (w 0x2044186c07f07de 0x1eec1798807004a 0x1f7c37a802f0026 0x1654039878d00aa)) (q (w 0x1fb414d8029104a 0x92c179812c804b 0x26cc35083870026 0x93419280bb01fe) (w 0x1fb401287cf065e 0x1cc3c68055059a 0xa6c01488250b2a 0x9402e87ec804b))) (q (q (w 0x1fb2012c757103e 0x7cc05d80298b0e 0x15416682ed1096 0x201c0ba80730f1a) (w 0x1fb416b8756805f 0x20d434a856708fa 0x1e3405a8175005e 0x1fb2017c80700e6)) (q (w 0x159c256847d05ae 0x20d435586950af6 0x1cc3c680b5107e 0x18c0e68028825b) (w 0x212c0f980bb018a 0x14c43ab812d05da 0x1e34166802f104a 0x9438c805500e6)))) (q (q (q (w 0xff44834029900e 0x201c3ab80130fda 0xb34418881f0052 0x1c6402a80730f1a) (w 0x6442e04029804a 0x109c17b402f8052 0x204414dc34b025b 0x215400987ed0232)) (q (w 0xdd457280630c1e 0xbc3d085830f76 0x166c3e78055090a 0x170440f80730f1a) (w 0x9601287190052 0x207c01280fd100d 0xa61b984b2804b 0x9e2017c37100c5))) (q (q (w 0x20fc1c8838f0c6e 0xa5202ac3c316a6 0x21945b084930722 0x3f631b86ab00e7) (w 0x18a073c0e700c5 0x2aa403141198392 0x27440d4821e8393 0x18ec42e85a3078e)) (q (w 0x1d1a10fc69f0d2a 0xa6400f42798542 0x74c2dd804507b6 0xf9c00982a100b2) (w 0x10e422787510e8e 0x1d1a02cc56108fe 0x1643a6839b00ee 0x1a9435586630b6a))))) (q (q (q (q (w 0x12c4042859504d6 0xdb41b5875500c6 0x1d0c460802506de 0x1d1a02cc4730df6) (w 0x1de3a68025058e 0x49403b8469073d 0xdbc1b5836d00b2 0x12c413540598e86)) (q (w 0x146434a885d00ef 0x2162cb856108fe 0x217404288151791 0x1642cb85190d2a) (w 0x4ba042c47f0ac2 0x1b2c0d2873f0642 0x1bec01285a1077a 0x1d1c23f85610002))) (q (q (w 0x1d541b1874100b2 0x12c441d4085810a 0xd7c3aa87410b2e 0x11fc042825d1812) (w 0x2f52042c0590ac2 0x114416c832104f2 0x159c0f5854d0e7e 0x22742da80010df6)) (q (w 0x8cc0f2873e825f 0x299c35288550e8e 0x1aec3a2835f0e82 0x2143a680010df6) (w 0x1d1a0e9c0590b2e 0x1bec23e81cf0016 0x9aa005c74d0002 0xe04005812f0d56)))) (q (q (q (w 0x1d542cb84b103a6 0x1d3402c8025077e 0xefc1548161010a 0x2143a680010df6) (w 0x27a005c059004a 0x437d80e50516 0x30245e4837b0eaa 0x2143a6800b00c6)) (q (w 0x17c3a8400b80b2 0x2e005874b0e8e 0x13d202cc1990031 0x21741c883cb014e) (w 0x1a7c34a821f0c76 0x27e0798062810b 0x1e2a053c0b5143d 0x9ea079c775030e))) (q (q (w 0x92097c00d0412 0x76c01241878a2e 0x76e2c7802483a7 0x1f143e1851f119d) (w 0x7043bc87bd0d9e 0x79641a833a8383 0x239c26e84190291 0x1a142988abf16c6)) (q (w 0x18d41e283cb030a 0x1664359870703ca 0x14942164149856a 0x1bc595808d04c6) (w 0x18d41e586850a62 0x179c2cc82b503ca 0x1acc5f78ab30cfe 0x1abc4458c1b0e0e)))))) (q (q (q (q (q (w 0x1084248406f8292 0xa44142845504c6 0x6d426384b115de 0x1a14298844900de) (w 0x18d41e283cb030a 0x179c15a859903ca 0x195c2f886ab0b6a 0x1c1c3598bef1566)) (q (w 0x524357888b1836 0x10543e2406f8e2e 0x61609587c28293 0x1d2a0dac5930f7d) (w 0x196a0f5c7430002 0x48210fc6310736 0x4860c981390422 0x1e0209cc04903e1))) (q (q (w 0x167a063c0c7018a 0x109c0d34193890a 0x207420787ea834f 0x16943e642338eaa) (w 0x159c241880a84c7 0x31414e821084f3 0xfbc10b42858176 0xa2e3258024842f)) (q (w 0x7a142c28505dd 0x109c0f4401f80da 0x10f423e845f0c4e 0x11b40928699117a) (w 0x49434c88bd087a 0x73c08684d880db 0x1b434c88bd087a 0x22f42088025024a)))) (q (q (q (w 0xafc4e1827a80db 0x106c031410d8862 0x7a6087863c839f 0x920bfc17f00c5) (w 0x68c152427b8762 0x9214ac0ed087e 0xadc1e24299857a 0xa962cc8633078e)) (q (w 0x163a0bec17d0fa9 0x5c400c853b07c2 0x73428483650172 0x15ac167899c82e3) (w 0x5b43e842a9816a 0x1a4c15487a90172 0x43e980b50a32 0x94070803c8173))) (q (q (w 0x1f4c2b780b90e8a 0x135201ec7d90002 0x178414681f90bee 0x27dc4b183bd05ea) (w 0xf403181af018a 0x1edc34f888b0b6e 0x1b4c2cb80b50a32 0x1b2001c0090006)) (q (w 0x1f6400180098c86 0x612001c0010fa6 0x194c223855f05d2 0x4c1a283bf0092) (w 0x123201ec7e31002 0x10041f982c90142 0x143c1178403080a 0x111c25082290ca6))))) (q (q (q (q (w 0x4ac2f6855f04a6 0x4c1a280d7077e 0x200401e822b0fc6 0x18a01ec74b004a) (w 0x2542a440a186c2 0x1a1c07e83cb0b46 0x18a05cc5310c6e 0xe2418340d786ca)) (q (w 0x6161aa80248257 0x19ea0b5c3b102d5 0x1c20fcc0f101be 0xa8a146c03d0002) (w 0x222c28980630ab6 0xe4c05a85670d3e 0x12fc038857f0b36 0x1b422b8b6a8547))) (q (q (w 0x94151847d0906 0xa8e25f80710afe 0x202c154c43d0855 0x190c23e848300da) (w 0x16dc32742b780da 0x26cc158869f059e 0x258c3db851913ee 0x1540d780c5016a)) (q (w 0x49415140558b2e 0x92151c001007a 0xf8c3cf87b502d6 0x1f6437480c50a2a) (w 0x58417583bf070a 0xf20b5c81d0b2e 0xaf601282a98552 0x11f4241806d1016)))) (q (q (q (w 0x1b20b5c00102d6 0xef423e8483083e 0xf405a816b004a 0x1520b5c1af0002) (w 0xf4151881d056e 0x5ac3ec86e90002 0xecc0b84055804a 0x22c31e853b0372)) (q (w 0x7341b2850909a2 0x19c20b5c001007a 0xd0425a81510bd6 0x324277842303c2) (w 0x218c4c4890d107a 0x1ed42b582cf134a 0x222c42e864502d6 0x1a7c34a82690c76))) (q (q (w 0x207415b85190d26 0xa8c37487d90b36 0x401e80b5004a 0xaa2064c05500c6) (w 0x202c3f4847d0002 0x3241f180250906 0x5462cd87d90dd2 0x440582bd0fd1)) (q (w 0xa44059813282d7 0x1e416985750af6 0x207203cc1ab0a62 0x21741e4807916e6) (w 0x1a5431d888b0bce 0x9e41de87b70d3e 0xad40b584690906 0x1f6437480c9016a))))))))) (q (q (q (q (q (q (q (q (w 0xf40a887b50b36 0x15602a80630002 0x401e816d0fd1 0xf4004805580aa) (w 0x9cc50a40098002 0x2b3203cc4ad039a 0x2ec4b9866d0a52 0x5b441484670ab2)) (q (w 0x146434a885d00aa 0x242cb8079016a 0x1442059c001007a 0x27aa064c55908b6) (w 0x140c00c813383a6 0xb2c064845f0abe 0x15d429482f503e6 0x1a5442e866d0aa6))) (q (q (w 0x2d428c869f1116 0x242cb807900aa 0x1e44768001007a 0x242cb8001007a) (w 0x156422c85108193 0x1a3c4cf84aa82a3 0xfc4281801902ba 0x1a4c33184650abe)) (q (w 0x1eac2aa82cb00f2 0x2cc1e087e510c6 0x15d429480c902a2 0x21742cb866d0aa6) (w 0x222c17a81f30d2a 0x2d400485190d3e 0x546000803d00aa 0x6400d852b09f5)))) (q (q (q (w 0x1e432280030266 0x285421182d10dae 0x54422e8a490166 0x14a4000803d0192) (w 0x165c33685530aea 0x7cc02a869510ba 0x146434f888b05ea 0x9200dc0b50012)) (q (w 0x1eaa064c43f0672 0x18c55f80c909f2 0x2174001801b018a 0x1e405a85190d2a) (w 0x401e80090b2e 0x5c403140038166 0x17843dc8025018a 0xc000803d071a))) (q (q (w 0x166c2b3869f0b6e 0xa8c1c38009016a 0x12f41e180628037 0x1edc000803d02e2) (w 0x16dc01d83871116 0x258c15885670d3e 0xc3dc801b0b36 0x2d400483bd0546)) (q (w 0x161c3f5401b804a 0x18c05d81cd0077 0xff400d889910c6 0x222c0018001007a) (w 0xa8c2cd85670d3e 0x2d400483bd00aa 0x2d41de82a30eaa 0xea00dc0030012))))) (q (q (q (q (w 0x1a7c44588630176 0x2405a859b0ace 0x6c0d78063039a 0x1d541fe8001007a) (w 0xee02a80030546 0x1ee41b2853b09e5 0xe1c00182a30076 0x6bc03181cd034a)) (q (w 0xee000803d0036 0x73430d80070fd5 0x21942d587a280f3 0x154000803d09e2) (w 0x1a7c445863b0f6e 0x2405a859b0ace 0x77400187dd0de2 0x2cc58980788167))) (q (q (w 0x1f743aa83e30f72 0x6ac00180550de2 0xf400d81af00c6 0x222c01d87350002) (w 0x2d42cd85670d3e 0x14a415340558012 0xf40e680090282 0xec02a80250002)) (q (w 0x6e00d81af00c6 0x7e429d808b0031 0x203a01dc50906ca 0xa1409385510ba6) (w 0x1ee416788630512 0x1f7426b86790076 0x6940d581cd0de2 0xf1c03182a30562)))) (q (q (q (w 0xf44fb83c9078a 0x198c3db80030002 0x1a7c445863b0d26 0x2405a859b0ace) (w 0x104401e40038036 0x6e403140098002 0x16cc1ef80fc8037 0x3442cc803f107e)) (q (w 0x26d4127403b8962 0x14bc0c440558256 0xe242b5883d0612 0x21541668599016a) (w 0x20fc355860f04d2 0x2341e9407993d2 0x7bc132895d0722 0x182c1668003056a))) (q (q (w 0x20fc31b88650c2a 0x25b2045c59913d2 0x9a402a83090152 0xe2416680b510aa) (w 0x224418440558ad6 0xf1c53281830c52 0x15ac02a8633054a 0x166400180b50712)) (q (w 0x3544254055859a 0x215441a81e50612 0x7d40f786330c6a 0xb342cc8003016a) (w 0x12e02582f2811b 0x10d2054c03d0f85 0xb6428240998132 0x32618f82408167)))))) (q (q (q (q (q (w 0xaca06ac0130431 0xcb401641278646 0x4ae22083f6805b 0x233a099c55d0315) (w 0xdbc05841418ac2 0x51619381448163 0xbc2083c565020d 0xcbc12541518902)) (q (w 0x5ae0ca825e82bb 0x12e20b8c0b508d5 0xf940f141838aca 0x3f62cc80fc8317) (w 0x920d2c3a70049 0x11401241ab8742 0x6e61dc8024808b 0x920e6c3b70049))) (q (q (w 0xeac01241dd8752 0x78e1da802483c3 0x920fcc3b30049 0x163401242198b22) (w 0x962c580248483 0x18a0abc15700c5 0x54c031415982b2 0x56e0ad806282a7)) (q (w 0x18a072c0e500c5 0x37c03140dd81ba 0x92e1b6806281bf 0x18a127c37500c5) (w 0xd6c031425f86f6 0x9ce1b4806284cb 0x18a0e3c1c700c5 0x72c03141c5838a)))) (q (q (q (w 0x3be07780628397 0x18a078c0f100c5 0x19c03140e381c6 0x196032806280cf) (w 0x18a0ddc1bb00c5 0xddc031428586fa 0x5e60bc80628513 0x57a031c17b00c5)) (q (w 0x584035415f82c2 0x3e60b080f880d7 0x185a0bdc1610705 0x2640bf416182c2) (w 0xa4612180868133 0xa8e043800d0b4d 0x13a41c384cf03b5 0xa9e14380a4854b))) (q (q (w 0x16c14380650149 0x14c071814a814b 0x157c254834e80a7 0xac620888ec8553) (w 0x14a429883fd0a15 0x212c10e81ac8567 0xade0328062835b 0x44c57082670631)) (q (w 0x125402e85230476 0x71c1ee41138446 0x10c0f6423b865e 0x7b60d281da8087) (w 0x99e0f081dd010d 0x8142dc405780ae 0xbfa102c0f90032 0x160a15ec2dd03fa))))) (q (q (q (q (w 0x4043d142c784e6 0x40616782cd0f72 0x19ea007c00f037d 0xafa0dfc40b01aa) (w 0x98c194823d098a 0xb2602f820f01f6 0x18fc14985f5173d 0x188c1f489050616)) (q (w 0x5c433486b91116 0x10e408281830932 0x10744748037019a 0x4c21c80cd02a2) (w 0xeba01bc4830ac2 0x201425b83eb098a 0x49c08087a3006e 0xb243c580030f9a))) (q (q (w 0x59c40787550e2e 0xde40e80130fd6 0x180c55e81ff0cf5 0x2ac05d80ff035a) (w 0xcbc0ea824d064a 0x17413b87a30542 0x2ec42a82388203 0x11fc2d089b30d26)) (q (w 0x49e2cd82cd0ac6 0x49c0a1827f0455 0x2ec06886630232 0x166c2d089b30d26) (w 0x1e2c16681010f9a 0x9dc3d185630542 0xc34407847f00ba 0x20743aa804b100a)))) (q (q (q (w 0x1240df404b8fd6 0x1d5440e804b0a4e 0x1314272404b8fd6 0x98c33d832905be) (w 0x17c10780d501f6 0xdc02487eb103a 0x17ea080c7550096 0x16f421c89c7083a)) (q (w 0x23c483804d100a 0x241409881f3003a 0xb343f5881d116e 0x270430e8847106a) (w 0x7608280f50c42 0x334402829d0465 0x1e2c0258717018a 0x120c00e404d8202))) (q (q (w 0xd1400c401d8ac6 0x11c23b808f888a 0x13400e880f0696 0xe43d181010f16) (w 0x1c5c01b821d0092 0x4c3aa87eb0096 0x2f9c0a1401d903a 0x9441a6403787f2)) (q (w 0x19c071817e8097 0x3360d283da809b 0xa7407acb3f0f0d 0x405489d101e2) (w 0x3dc34f863b077e 0x40600185970896 0x15dc25680f101e9 0x2a43c587770ad6))))))) (q (q (q (q (q (q (w 0xe2c361877b0926 0x40434f863b134a 0x3dc34a885d0eee 0xc3c585970896) (w 0x56a07ac3bf0002 0x10440e984ab09c6 0x1dec00080a90aba 0x1e2c22580f70d86)) (q (w 0xefc00182e10eea 0xb9c32a40f581ea 0x1b0c19e410185d2 0x4145808774820b) (w 0x1e2c07a81010eee 0x3d6001844b01ee 0x2a407a81750a7e 0x3da082c3bf0002))) (q (q (w 0x546001844b055e 0x4142cd82b5063a 0x3d41df80010152 0x2a8c59f864c820b) (w 0xb94171801901e2 0xad43ba815102ea 0x4054859b16d2 0x3dc34f863b077e)) (q (w 0xc3bb80f50896 0x5d405440f1820a 0x4161df80f50002 0x27440a8c387030d) (w 0x1a7c31d8583050a 0x4142cd844b01ee 0x3c600180f501e2 0x1a2c1f68b3f0fd1)))) (q (q (q (w 0xb7416f80190c72 0x3c41df80010152 0x3d64da879e81e3 0x1e8a004c00901e1) (w 0x159c2a585630aee 0x18d431b885d113a 0x3de21381da81e3 0x23ea082c2430c59)) (q (w 0x74209ec13d038a 0x884043828700d6 0xc9408a862d047a 0xd3a08ac1d5065a) (w 0x96a0a9c0d702a6 0x1d420adc0e5013e 0x9742be8167865a 0x118c17f4171903a))) (q (q (w 0x9740b887130012 0x82c40e4171903a 0x151c196851a8307 0x96c07480d90c7a) (w 0x207412e81710306 0x59c2a34171877e 0x118c25d416786be 0x84c0b3863d01b2)) (q (w 0x12a0b3c35f05b6 0x78c0a9404b83f2 0xefc0b3825a82a7 0xa242588a2482cf) (w 0x158423f863d0aae 0x304418a880b021e 0x1ed42b5803d0b36 0x96c190817102ce))))) (q (q (q (q (w 0x28320c1c3bf05b2 0x6e412d8751001a 0x60e0c181ad877e 0x6fe144815b0601) (w 0x304444e81411015 0x12c448681ad0d56 0xc840c18201037e 0x96c01e81710b36)) (q (w 0x60e0b387b5077e 0x1d4423182ab15ed 0xe2408b87e9078a 0x59c3da81830f3e) (w 0x5c42cd87d90dd2 0x4aa0b3c3bf04b6 0x5940b3412b853a 0xa0435741658ea2))) (q (q (w 0x1ce2b5811700e6 0x18e4111819d068d 0xf3c16c831f0692 0x45c039879e822f) (w 0x5c42cd87d90dd2 0x5943da875102ce 0xbfc004871280e7 0x1cc144815b15f2)) (q (w 0x1ce1df8751079e 0xb6c3da82d901e9 0xc0412f881d00e6 0xb7416f863d041a) (w 0x56c0048713065a 0xbea07ac751077e 0x1cc4da87b50142 0x1d4419680f502b6)))) (q (q (q (w 0x97c17d4117877e 0x4f413e4165903a 0x43c08d8147046e 0xbf459c81fd0c7a) (w 0x7f431e410f865a 0x43c3cf411b841a 0x1d441968165022e 0x43e1df815b01ea)) (q (w 0x43c1df812b04b5 0x26d440e41178236 0xbfc050825f0f6a 0x56c039879f022e) (w 0x46a07ac3bf01ea 0x3d412d83490256 0x1d441df810f02b6 0x43e042851881eb))) (q (q (w 0x123208bc33f0ea1 0x101420080c90242 0xa2c21380bd0c72 0x120c4058211045a) (w 0x1c4c208847d00da 0x273205ec751022e 0x3fc09885df0c6e 0x10f40d7859b08ea)) (q (w 0x1c4c03980bb0782 0x32605e80f5022e 0x842090c38703b5 0x32621384110192) (w 0x1c4c0d783bd00e5 0x158405e80f5022e 0x7a205ec0c91016 0x209c1c38315138a)))))) (q (q (q (q (q (w 0xb642cd80731672 0xefc05e825b0642 0x50434f863b0ea2 0x32605e803d0b36) (w 0x32408bc0310ea1 0x3261df80bd04b6 0x87407f80831015 0x227418383090282)) (q (w 0x209c319863710aa 0x1e7c2b1838905aa 0xf42cd80730192 0x238408d4083817a) (w 0x1d441b1832d1476 0x2f412d80830f6a 0x9ec36d4083877e 0x96c3a882db0193))) (q (q (w 0x13b2095c3bf017a 0x21740d881a91106 0x1a5404285a30ad2 0x11fc0a080f1144a) (w 0x1fa042c5630962 0xb6c12d87e91672 0x1e7c042880b0ea2 0xf4041881d0256)) (q (w 0x1f6403980f50b36 0x3c61df80bd0dd2 0x67c184814f0559 0xb54042896d16ce) (w 0x418185630712 0x45c12d40858ad6 0x18ec042879f077e 0x1a9442a82690d5e)))) (q (q (q (w 0x3c43da84b1023a 0x2f401e8083103a 0x1f6403980f50b36 0x1aac44e81410dd2) (w 0x207425880f1023a 0x166c05e803d0106 0x75c555407381ea 0x1d4403987c904ce)) (q (w 0x1f42a782408107 0x20c10383d507ae 0x16a203ec0730f92 0x20e1ea83d70576) (w 0x1cc3e481dd0b51 0xf741618266810b 0x1f2403e8083010a 0x2cc3a8407d80e6))) (q (q (w 0x1e7c03987c9034a 0x21602383788107 0x173c405806d090a 0xdac29885950d3a) (w 0x1ed404185630ad6 0x1cc3e4807d06ae 0x20e033863c80fb 0x1384059c24303b5)) (q (w 0xca43a840bd87b2 0x1f603987c900fa 0x92c3f481d50139 0x39403987c90656) (w 0x1fa204ec07d0e26 0xcac3a880f18bde 0x1f2403e871303aa 0x46c08a40f580e6))))) (q (q (q (q (w 0x36431e80730f92 0x16d45e2880b01d2 0x2ec2ca826b0d56 0x3d407688010962) (w 0xdac04e807d0e26 0x1f243f487510532 0x1f603e871300e6 0x1f2403e84a51039)) (q (w 0x1934014407380e6 0x74c243407d8b5a 0x76a06cc2a1013b 0x96409740e984ce) (w 0xa140e440118022 0x3d60c8809c81db 0x11f423f81631015 0xb3408ac9b30fd2))) (q (q (w 0x34403e87c90b36 0x45e07680730f0e 0x45c3cf82e10191 0x1cc3c380030e26) (w 0x3263a8807d0f92 0x3243da82cf0229 0x166c076878701a2 0x32603e87c900e6)) (q (w 0x12ac243819702bd 0x22b41b3843f03a6 0x20040ba81a30bfe 0x1e1c00187130192) (w 0x3b403e87c900e6 0x9ec0c3407d860a 0x5cc0d580bc8193 0x62208ac0d70f92)))) (q (q (q (w 0x218c59a860f04d2 0x60402a852f01a6 0xc2b582cf00f2 0x9ba02ac3890b32) (w 0xadc0bf814d0176 0xb3c017826700ca 0x207403987870ad6 0x1d4203cc38700fa)) (q (w 0x20740398787058a 0x1f440e859500fa 0xa7403c41178f92 0x4543da81171002) (w 0x1d4203cc7c902e6 0x5cc03c83d9057e 0x28ba03cc7c9005e 0x1943a882c10c22))) (q (q (w 0x4640f181f9010e 0x1cc3c380030e26 0x1f643748054822b 0x1cc3c3807d103a) (w 0xb045064117807a 0x1e1c00187130ea2 0x6e40e6808700e6 0x4543da81170f3e)) (q (w 0x46e06c87e8822b 0x5e40bf81570105 0x38c31e408381ae 0x73c04140af815e) (w 0x46406b84fd015e 0x30c0c582ec8107 0x684336888b01a6 0x10e423f86930d3e)))))))) (q (q (q (q (q (q (w 0x1ba43a880310282 0x1f440e8597016a 0x1cc3c380030e26 0xb3c2b581170f3e) (w 0xf408a80830f6a 0xc389807d103a 0xf6039878700f2 0xf414e81a30139)) (q (w 0x1e400187130232 0x161201ec0730f0e 0x3c203cc3270f96 0x1f240e38751065e) (w 0x15e413282988107 0x1aac3e485950ea2 0xf405d884b107e 0x1cc3c3807d103a))) (q (q (w 0x1a22041c79f0106 0x1740a180ff0242 0x187440587e9084e 0x147c0f2814108fa) (w 0x4642cb85cb0ea2 0xf405a87d90dd2 0x1e1c3cf807d103a 0x276041880100e6)) (q (w 0xe44120853d0171 0xad42cc81ef070e 0x1f440e87d90dd2 0x2ec425883f0c6e) (w 0x1e1c01e8083013a 0x20e092879f00e6 0x20c14e81190235 0x27621d87e88107)))) (q (q (q (w 0x17a441a86950a81 0x1f440e80b51002 0x1cc3c38713059a 0x9942e787b4815f) (w 0x18b440583d90906 0xa1c121842704ce 0x1fa40b68433090e 0x207405a85310b2a)) (q (w 0xa740b9803d00fa 0x1cc3c380030f92 0x14cc29681d88173 0x38e05a85670b9e) (w 0x1c4c05780b90ea1 0xc2041c79f0106 0x1ba43e4825b053e 0x1cc3c380b50fb2))) (q (q (w 0x20c01e807d103a 0x18b201ec8010ea2 0x69419183db0166 0x73403c40af82e6) (w 0x39c0d18a99028a 0xc14e87130232 0x1d4405787c9007a 0xf604180730f0e)) (q (w 0x207401e86e90075 0xee039878700fa 0x50c12080450c61 0xc2c34080ff070e) (w 0x33c02e84ef03be 0x27a43f480bb0182 0x3f441f88911096 0xf405a87d90dd2))))) (q (q (q (q (w 0x1f440e82cd0ea2 0x1c4c01d88010346 0x1e603987870006 0x18ec573886509a9) (w 0x213414184c30d5e 0x41c06080cf03ea 0x2244405884b13d2 0x14c407e809d107e)) (q (w 0xb3401e87d90dd2 0x1c4c03e881d0b2e 0x1e403987870006 0xee3a8803b1002) (w 0x68c1ed810904cd 0x1c4c400832f0c0a 0x1e1c05d80c501a2 0x1f243a8803d00e6))) (q (q (w 0x2ac024863c80f3 0x1814010805d093e 0x863e482bf065e 0x1c4c418808504f1) (w 0x26cc3f4847d0042 0x1a5416680b50b2a 0xafc03c884b106a 0x207401d87c90ea2)) (q (w 0x86039878700fa 0x6ac0ae812303b5 0xa84192817b0156 0xcbc14c860500ba) (w 0x1d4403e8073007a 0x1fa4010803b0f92 0x1224405403b8f3e 0x9c44d988010906)))) (q (q (q (w 0x165401d8713018a 0x207401e87d90dd2 0x1cc3c382cd00fa 0x863cf87e90042) (w 0xee0fd82090c79 0xae431e80eb0289 0x2364150803b0226 0xf401883511002)) (q (w 0x17403e881d0b2e 0x1e1c0018713064e 0x1fa4010875100e6 0x1ed413d88e28063) (w 0xe436c81f30462 0x1e1c0018713064e 0x1f440e859700e6 0x1fa401087510062))) (q (q (w 0x7b4213811e8063 0x89c47f831305ca 0xc8c01581c30b52 0x90c0f6402b834a) (w 0xc8c01580cd0c5a 0x1d4401080310f92 0xae07780188043 0x24a018c191090d)) (q (w 0x644260403b82a2 0xa840228631010e 0x1941438a2e807b 0x54c025800d010e) (w 0xa7a006c0d70232 0x12e3f286d70fa2 0x9401e81970061 0x122a012c2a103a6)))))) (q (q (q (q (w 0x23844a1403183a6 0x1ec419683631476 0xa1c24b403d8f06 0x1e60e9810280e7) (w 0x1f60b9802f07b1 0x20e0b9826507b1 0xac44f5815f0955 0xada042c411087e)) (q (w 0xafc03e409d894e 0xadc4b5817e815f 0x76c08280828167 0xae06e802a8107) (w 0x2e615e8afb05fd 0x30638080030ee9 0xf541ee81cb04cd 0x99c0dd83d6819b))) (q (q (w 0x2b7c316800e819f 0x8ea007c05d0296 0x43206ec02f057e 0x6ac13380970136) (w 0xca41b5807b07ba 0x195203dc3cf057e 0x138204bc0db01d6 0xbc06682c3019e)) (q (w 0x1fc019800e8137 0x3e4698397091e 0x5fc0ab80670031 0x3c3be403382f2) (w 0x82007c73d0f06 0x6ac041407f8c86 0x133c21b84068107 0x3dc0ed855f0f06)))) (q (q (q (w 0x20f43bb81ab0202 0x1a4c34a866310ba 0x29c47b82b30ace 0x4c3ba873d0896) (w 0x1d1a066c0210b2a 0x33e010805f00f6 0x1d1c06dc1110041 0x84066805f019e)) (q (w 0x1de4004888e819b 0x19aa067c0210026 0x8410a809f0512 0x2e400482fe81cf) (w 0x8400988f7041e 0x27c092828901ce 0xcd44da85b0813f 0x112406d87430e7e))) (q (q (w 0x16204fc09f024a 0x4c47b843f14e6 0x2411240598042 0x16409287430016) (w 0x6bc2b1810e8173 0x1d0c39f86bb0b2e 0x8402f806d01b6 0x334067809f0172)) (w 0x13f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,4362510361),(2,8449514115398290841644),(3,1031445275242807497),(4,12013019161),(5,12685058216),(6,60755422319652336073801756),(7,7121253944503225024564),(8,465521676242143196477459046444),(9,1876195),(10,15168225446),(12,10872832132),(13,11678261276),(14,2064508),(15,130857051807919),(16,228),(18,16980189337),(19,102770058438102021453553669),(20,16980123692),(21,99516675170332),(22,8449563648397122257049),(23,106115556016156),(24,14765654176),(25,544750443698901163204694867996),(26,108312969625746),(27,465542171140325708932592050870567582752853),(28,12282306727),(29,47834460594224),(30,76472454058281298425233460),(31,1387155418165714973),(32,846779399874979867040736985104),(33,14094229667),(34,1958063),(35,14430052551),(36,11342766243),(37,529898787717340979032584790061),(38,66497856775236381344890908),(39,8449478081653469487237),(40,824257699197952052),(41,65289410679057909309022236),(42,2535511670212811683753721027854342),(43,869299742785609865),(44,14295670953),(47,125908377215157),(48,900803498022609028),(49,8117414157133414498332),(50,79724055724060),(51,77524495597596),(52,11745435815),(53,77524428496925),(54,13422501913),(55,76167934828761751721713688),(56,16979787800),(57,990902431893364881),(58,999917328870744262),(59,14020102025496744009757),(60,14497259680),(61,106115020169260),(62,869299193498664988),(63,1745097),(64,125908511432870),(65,106115422822428),(66,8191327263357024845853),(67,11678236816),(69,2535568615152018394434138439647238),(70,170152150909944602714554302090080684130308),(71,69219342069648768820912290),(72,477902286077384006810618495020),(73,391859901187997744),(74,24482445096286304323436550),(75,7859123712403906404404),(76,66498631718650705507155996),(77,106115220471836),(78,67405731857672709299601436),(79,76170185768420894363254809),(80,103916399665180),(81,122060556402833),(82,60755016450745369478135836),(83,12215287927),(84,14228652116),(85,7969822190145161552008),(86,138553834373165),(87,869299193028902940),(88,1139536612759625909),(89,299483711245852860381699629910595715039260),(90,974901),(94,869299194304921644),(95,125908377215140),(96,819754098429009974),(99,954862078995406869),(100,1532087),(101,1062975419295539244),(106,125907571744901),(107,103916398542876),(108,120959769247897),(110,869287647083069468),(111,117107988783132),(112,125908377067689),(113,2596457940876702541130212550483996),(114,99516071190556),(116,14899749008),(118,16978903068),(119,99515802624028),(121,9298023804345707298861),(122,16980312224),(124,7822104116319625445405),(125,15839568036),(128,842272098378350644),(133,14228562004),(140,10805780508),(147,35892584026936081499901581152643113013),(148,2596457940876739434615061233377286),(150,93700089921350808258404405),(153,8449559148646590742674),(154,1017922379652071586),(155,117659019706457),(156,8338730055520220381347),(157,1031424932129742981),(160,206716776669269),(164,963886881375977558),(170,63145794518837054988396946892116951064),(171,102814740275228),(172,10403078172),(175,837756402512576541),(176,7084401006900702191645),(180,995364242830393397),(181,1031434278180151465),(183,8449577170191993077922),(185,12953329692),(186,16980353237),(187,435582699456904441453653081271217672093702),(188,8117414157133414563868),(190,12618536781614682759190),(191,8117414157133011845148),(194,1581239),(195,190),(197,3652653505320268644356),(198,23488880663),(199,999920076978389136),(200,2072797),(201,117661971980313),(202,1031434278112927897),(203,10805829785),(204,125908175724707),(208,15237560108916392214578),(209,14564368537),(211,120960708771993),(213,12953575611),(217,15369674930),(218,116561655890072),(219,15839568068),(220,12819292319),(221,106113677910044),(222,562998337637621789),(224,529902416966942775617612415021),(229,106113677795356),(231,1810460),(233,223),(234,12953329817),(235,12953329809),(237,1818814),(240,12953575583),(242,1032480683002303678082615451654),(243,1017922379652071589),(245,116561118822425),(252,12819325103),(257,125905155678252),(258,567040617850360795480410062877),(267,8707894651363880116268),(268,15973728446),(269,102815276302364),(271,7932928709695397634196),(276,1031417234541813906),(277,15369552038),(279,102815679930412),(282,138554371449009),(289,1826975),(291,990910129817174168),(292,1031424932129874068),(293,106115557138460),(295,139101174472732),(297,15168430258),(298,95668988559405),(299,102266259726381),(304,576512435189096518),(305,1135023667216056444),(307,12953575568),(309,1711438235534327853),(310,130303604662316),(312,316950432125164066781993836550),(313,139100906020892),(314,14094393507),(315,1031424931324436616),(317,12819325111),(323,14027399313),(324,103915995889692),(326,139102449238081),(327,124826203092707527279206455),(328,14966702224),(330,14295670937),(331,7416419872882415657113),(333,11437999257426697052213),(334,14832803868),(335,2535593380603002973122310869196806),(336,14564270233),(337,60754942663772374450815020),(338,12617964806318387027993),(339,7416383839136319111304),(340,1017917982008369330),(344,14497259668),(345,1031448570824204397),(347,66497856775236931906011164),(351,106114751733804),(355,139102986395676),(390,1031442525658095769),(391,4722929483404561260564),(392,1031427680908894356),(395,98966247776308),(414,13909408017268511006726),(418,1031448572972048517),(424,4722929480657527021597),(428,106115557187628),(437,106115557138476),(447,810731501515186228),(457,139104127590444),(460,15168061595),(462,851279839670779932),(465,92919940923524),(470,846776246687924268),(489,13903864545800483934175238),(500,178125984538628),(509,2670663),(510,125905424130092),(511,14362935495),(517,1031423831812808851),(520,1810645),(531,1827031),(550,122060556402896),(553,15973785766),(560,13577880068937163743249),(561,12148056108),(568,1387210952025743396),(569,101716972797976),(572,118210990366873),(579,122060556402848),(581,122060556337312),(588,103367511405016791560798230),(590,15369650354),(593,1031443076219478164),(594,16980123829),(601,2072764),(610,16913375277),(612,15369535652),(613,217710416461890),(617,124259109626037),(621,120960776331424),(622,220459195531330),(623,213862125764674),(624,106114751643692),(625,113945870481970540329541638),(627,117657945448533),(639,139103590228012),(650,576509134506467348),(654,4612077878327770497053),(655,933445479859473256090685513734),(656,6247244626905520860370820571119620),(667,16980074677),(673,1693453527530078296),(675,846777897163448364),(694,102266795630643),(704,954868686333870134),(708,12618536781614682906631),(718,139103120826522),(720,206714025189441),(721,11806492703664235733037),(724,12953436321),(726,2072812),(729,93394242494713510052266004),(730,3449173),(735,6288235307460345269194200354848786),(737,7084410014100092207265),(739,3481969),(743,4722929497701501042747),(746,3252503),(758,12550824068),(759,7416419872882147139732),(768,118210990252195),(772,12282388612),(774,3252551),(780,109412279795844),(781,117112149655684),(790,106114751733918),(791,92369849565316),(792,11678261401),(797,3547457),(816,113945981428160006998695956),(817,3383639),(821,58035376132517817715196052),(822,4612082370932281589780),(840,208915598639149),(843,69218825493248065018437796),(851,12544457075192289206301),(937,8449437544858776707205),(1034,1711438235534057517),(1037,562996686222671897),(1041,125907370434729),(1048,576507485104783385),(1050,3416373),(1055,3449141),(1058,864796144299327633),(1059,3416405),(1061,169328482099220),(1066,3383607),(1068,15168135315),(1070,3416445),(1074,1441222253865263151),(1084,8449626715836416032900),(1085,1031440876323504291),(1093,3547445),(1095,15168348338),(1102,3449209),(1110,16980287676),(1121,120960373481631),(1131,576511335677468740),(1135,869298094323474579),(1136,846777897163366547),(1139,14020102025498287841309),(1143,1031427681110368419),(1147,1031448573777354885),(1150,64684320575458385446764693),(1174,109413689352324),(1201,4722897956008549023776),(1204,8449581680390569140357),(1220,169328750534692),(1241,576509134372225044),(1242,562985691509088301),(1264,11437373172956055093273),(1268,169328482099236),(1318,14362787959),(1337,15168086163),(1352,1135009372893569078),(1375,208915800236139),(1383,99517815881786),(1399,954846687443263509),(1423,125906229436562),(1428,60453080143750191348121732),(1451,6936804533563036999813),(1457,1711438235534270541),(1467,16980353052),(1477,999920077649633427),(1494,12544740816812287483957),(1527,169330495365139)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2369363 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x72056c0ad0041 0x25c251409f813e 0x8405f84950406 0x91402b83da8173) (w 0x841fe82bf065e 0x3360ea873d00af 0x2b40ff80970561 0x33439e80210346)) (q (w 0x3cc05c877c812f 0x25e04f86ff012e 0x27c14a80590df5 0x25e0c28059812e) (w 0x1de437f80090365 0x14439e409f8042 0x16404b809f00a3 0x27e1078020812f))) (q (q (w 0x8205cc1ff0041 0x23dc01040cd8a1e 0x36e43d8020819f 0x82073c2290041) (w 0x25a401040eb91de 0x3de43c802081e3 0x8207ecb1f0041 0x924010404f809e)) (q (w 0x41626480208207 0x8207dc0fb0041 0x5bc01040818102 0x2fe05f8020820f) (w 0x82084c22b0041 0x6dc010410d8d2e 0x4e0098020821f 0x82088c8230041)))) (q (q (q (w 0x4ec010411388a6 0x17e02f8020822b 0x8208bc7530041 0xb4010411b868a) (w 0x47613b8020805b 0x8208fc40b0041 0x4cc0104121893a 0x35606a80208247)) (q (w 0x82095c16b0041 0x80c0104007800e 0x32e0658020825f 0x82098c4ff0041) (w 0x1401041338726 0x4ee1fe8020800b 0x8209ec1990041 0x38401040b18162))) (q (q (w 0x516188802081c3 0x820a3c1950041 0x814010414b842e 0x53e1868020829b) (w 0x82047c08f0041 0x90c10c40218566 0x4c2694151810e 0x4ae18f812a82a7)) (q (w 0x16602c8153012d 0x1840438069047d 0x5640bc81bb0396 0x4c067802f053a) (w 0x5fa030c0df057e 0xe8c00a406780ce 0xccc1ff80cf00c2 0x4c14e809b048e))))) (q (q (q (q (w 0x2dc0af4061817e 0x17b40ed84ab03c2 0x10fc447841103a6 0x1843a38013019e) (w 0x62030c0bf05d6 0x223c20881d31716 0x33c5948049087e 0xcc43a380bf0026)) (q (w 0x2fc02c82eb00c2 0x1fc3a34061815a 0x25e03080878276 0x1c06fc06d0e11) (w 0x16542bd8567095a 0x33c05c80210c36 0x1a5441f86ab0026 0x4dc2b34021906a))) (q (q (w 0x2154009829b0b2a 0x8441a86950c1e 0x1d1c05a81f313d2 0x7cc4f480b50042) (w 0x1c25686908043 0x165406f8566800f 0x33c05c861b000e 0x1a5441f86ab0026)) (q (w 0x3140414007906a 0x7cc00382f508e2 0x1c043c8873f016a 0x25c03080210182) (w 0x1e2b7805905d6 0x1c04380bf0fa1 0x1842b780ac80c3 0x1dec02f87d080c3)))) (q (q (q (w 0x1c3c980610042 0x2dc2ce4007803a 0x1240e9888f0032 0x8600980cf0212) (w 0x2dc3bc815f049d 0x167400483430336 0x22b40e9888f03b6 0x1fc01087468013)) (q (w 0x5d403f824707fe 0x9b40314007800e 0x1a010c1f10732 0x384003405f830a) (w 0xc02f874300c3 0x3843a1405980b2 0x16403086fa80bf 0xc0c287bc80b3))) (q (q (w 0x1c1c00381530ef6 0x134c004405980b2 0x1c02c80710026 0xc0c2805e8013) (w 0x1c02c80710012 0x1e00981348007 0x260d583590179 0x216413a80f10031)) (q (w 0x20543d54059887e 0x17e2ca883f0d56 0x1a030c0690225 0x5600980150086) (w 0x1640cb80850231 0x4c0d1807903a6 0x79c07d40038006 0x3ea021c013008e)))))) (q (q (q (q (q (w 0x3f45ab4059813e 0x2c07588df0c5e 0x186022806080c7 0xaa41a981f904a9) (w 0x1a60a2812302ae 0xaa203cc21b020d 0x10a03fc0130356 0x2840344043898a)) (q (w 0x1a6009855f01ca 0x52042c4430241 0xa5a00ac0470886 0x2ac02980190172) (w 0x5cc19782a100ba 0x2bc052826680a7 0xc5c2e74087857e 0x215414d40978eee))) (q (q (w 0x38c40a81930d4a 0x4c3e987af0e1a 0x139a052c5950006 0x1acc094847d09b6) (w 0x2ae0b488310e0e 0x15b405580a50f31 0x16540438531012e 0xefc029801d0106)) (q (w 0x18400d8003014e 0x3408d810080a7 0x1e0c0a0833d0eee 0x42cb86ff029e) (w 0x3cc3ba86c30f16 0xc05480130ef2 0x11c0478074810f 0x2a2023c013084e)))) (q (q (q (w 0xfa203ac2cd1062 0x12b426f88d70c7e 0x2ec0198b63157e 0x1c14387866d004e) (w 0x211c42e8bad00ea 0x159c34f86951116 0x98c030801b014e 0x35c0438581059a)) (q (w 0x2a410d804709ce 0xc13185950006 0x206c0378704804f 0x160413182cd004e) (w 0x9e04380030152 0x34174811b0031 0x3fc0be400d8436 0x21742e3814302aa))) (q (q (w 0x1a6c05d86630c76 0x26cc349869f0d2a 0x542019c1250ace 0xf4c2a480890a7a) (w 0xf2c1c38391012a 0x18d4342808d0b46 0x1f5404581e503ee 0xb34019847f0dc2)) (q (w 0xad429881250036 0x1e4c14f879a80df 0x29c0e0806f0d8e 0x742ca80030152) (w 0xa8402e814f001a 0x21c0308013004e 0x1acc02a8702801b 0x2a440d87050e0e))))) (q (q (q (q (w 0xc2c082630006 0x62c4c440278ada 0x34c061828f1116 0x5044d986930d3e) (w 0x1e9c3e2843908fe 0x1543d8406f8d9e 0xda03ac6e10faa 0x1a4c08480bb0cc6)) (q (w 0x11fc0a081271366 0xc054806f00ea 0x62c23840378b2a 0x34c06181a11116) (w 0x5044d986930d3e 0x2a443cd843908fe 0xc05480370d8e 0x1e6a01bc5950ada))) (q (q (w 0x704019847f00ea 0x53c00e8595006e 0x15b401382a100ba 0x14c0548087001a) (w 0xc05380610036 0x1c3403680e2801b 0x2ca013c7d30f5e 0x99c0328011039e)) (q (w 0xc017809103c2 0x4604180610036 0xefc2ca80ab004d 0x1df42b6801d0106) (w 0x6c00680030022 0x4a2008c08300c2 0x1b5c3e887e508fe 0x17c17780bb043e)))) (q (q (q (w 0x15b419787e30b2a 0x4406e877d003a 0x18400680030106 0x9e1bf87788023) (w 0x4400680030369 0xfec13085be8067 0x148430685d503be 0x2afc0bb80230996)) (q (w 0x27a45f7884b16c6 0x18ec445885d10ca 0x1a4c34f869510aa 0x3da011c2cd0b2a) (w 0x35c0018013009a 0x4ec030801b039e 0x1eac3e88054806f 0xdc3df87950dae))) (q (q (w 0x74001877d0152 0xf4c2308218806f 0x168c1e583870722 0x18d434281f7011a) (w 0x12c0f2808b084e 0x14c42ca86d70fa2 0x2a43df8795056a 0x1df401b801d0006)) (q (w 0x340088033024a 0x99c03e400d814e 0x5cc121809d09c2 0x4fc04c4011805e) (w 0x36400884870916 0xbc04d8333039e 0x3439e401182e6 0xce14d874c805f))))))) (q (q (q (q (q (q (w 0x4a40f2847f0c3a 0x1aec39f82cd0b2a 0xc3a580130e8a 0x4401bc747003a) (w 0x1d32008c02f001a 0x8c3a085a100f2 0x1d1435d873f00aa 0x2a405381eb0e86)) (q (w 0xdc3a3801d0006 0x36006802f0022 0x1e042f786a7001d 0x1de40ea832f0006) (w 0x159c0638660801f 0x1e0400283170dfe 0x3c18b8542800b 0x9ac35585b5113a))) (q (q (w 0x1e0425880a7000a 0x162ca83bf0006 0x53c3c184e30281 0x143bc80270b2e) (w 0x1dd40018781001a 0x163c586c30ef6 0x1df2004c5a90011 0x64a002c73d000a)) (q (w 0x1454256847d09b6 0x1ebc577870d061e 0x1842d4800900ae 0x2600180a90b2a) (w 0x2ec577832f0bdd 0x1cc1488486801f 0x9ac0c984ad0e1a 0x11f442a86ab0536)))) (q (q (q (w 0x212c28a860f107e 0x165400487e3001e 0xc00980a90b52 0x14a4065400980c2) (w 0x16542d988e707ce 0x20fc35584b101a2 0x20fc3558076801f 0xfc0078595007e)) (q (w 0x11c3ca40098012 0x15b41a8822f0f36 0x34400782ef0b2a 0x1e52007c0030f32) (w 0x9c43cd8701029e 0x1e643c986c706a2 0x2400785950006 0x26002800d003a))) (q (q (w 0x1d1a007c0030e95 0x6f43a6847d025a 0x2154166851d0026 0x1cfc007803f0c1e) (w 0x340028009003a 0x27c056807a800b 0xb7402480208013 0xa2402c809f0026)) (q (w 0x640778066801b 0xa240e78a73001a 0x36030801b0026 0x2841ce80010e05) (w 0x164262800c8003 0x4f402381b4801b 0x235c0a480030886 0xf9c2ca800d0962))))) (q (q (q (q (w 0x2a4009809f019a 0x2600180050012 0x35408b82350219 0xb408f80490032) (w 0x27c02c8009065a 0x62004c0050006 0x3600980d514e6 0x74c0e782b701d1)) (q (w 0x4c00682dd0732 0x1d02007c24b02e6 0x139c2e78acf00fe 0x3c2988043149a) (w 0xc085859501aa 0xeb2007c7470496 0x354006801701f2 0x461b587470006))) (q (q (w 0x6e52684e70acd 0x6c010c0430e8d 0x4413586ab113a 0x1654085800f0962) (w 0xac335400f8006 0xcd423182890a8e 0x3ac01582fa8023 0x173c5678001066a)) (q (w 0x165406a804309ce 0x14c42c085630152 0x14004800f0022 0x2400781b50006) (w 0x532000c003000a 0xc06a800d002e 0x3c19a80010e8e 0x18a000c009000a)))) (q (q (q (w 0x343a3400f8656 0x360728289075a 0x1cfc23989b50e81 0x186416f88e100d2) (w 0x3940928145000e 0x4005800d01aa 0x1d1a003c0050012 0x1d32003c0070012)) (q (w 0x54258859511ae 0x2a400980cd07ce 0xc0048001001e 0x1d1c0028463000e) (w 0x843a6400d8012 0x9ac355889d0282 0x2a400384b1001a 0x16540048001001e))) (q (q (w 0x600e8003000a 0x165bb824f0b05 0x11a003c0b901b5 0xa944f040098c02) (w 0xa9a006c8550cc6 0x3e08d806b00b6 0x642238b8b0241 0x74c2c183cd009e)) (q (w 0x18b400780070322 0x16a40c381e104ce 0xa4001801300c2 0x6440184005800a) (w 0x61c13381d7050e 0x143a340078002 0xb1a002c001000e 0x133c020400796ee)))))) (q (q (q (q (q (w 0xe3c0d8866303b6 0x24c4b18693070e 0xad421c847f0b42 0x1de4013803d0b36) (w 0x3e09880030152 0x2a4038800d0291 0x3431880f4801b 0x2a4003803f0c1e)) (q (w 0xa840308003059a 0xb3401f860f001a 0xcdc00180a9001e 0xea006c009000e) (w 0x343c8879b056a 0xc05480a70012 0x69c3f2400d8262 0x6d42d086310322))) (q (q (w 0x1e52007c0a90f7e 0x3c34f888b007e 0xc054800d0efa 0x412006c00700c2) (w 0x46c20480190172 0x122c2438447086a 0x170c12181911186 0x340c383bb108a)) (q (w 0xca006c01300c2 0x26cc307847f10aa 0x34400982cd007e 0x1cf43a1859b0e7e) (w 0x1d1c007c0030152 0x16b2003c00d000e 0x46424340118266 0x1d0c14681d30542)))) (q (q (q (w 0x14006800f16ee 0x122a007c0010006 0x1d0c14681d30232 0x12ca00ac00316ee) (w 0x3c21a801502c2 0x1c0c388450022 0x160008005001a 0x27c00982dd0271)) (q (w 0x21142e1818e800f 0x3540c881d303b6 0x95c0038a730032 0x4c09880610a6e) (w 0x1e0008005094a 0x1c0c8800b0b05 0x614000c001000a 0x4c022801e800b))) (q (q (w 0x3608d892c800f 0x3418d81b90545 0x2eb428f80ff0276 0x198c42385890932) (w 0x139c0a086930d2a 0x44400483f90292 0x2d405480130072 0x260018595000e)) (q (w 0x24007c1eb0df5 0x2a401382630002 0x140da8003000a 0x17408e40098006) (w 0x63424c4011828e 0x19d430683fb04c2 0x2afc5b184dd0996 0x1a4c34a866310ba))))) (q (q (q (q (w 0x1d143a6847f0282 0x2d400884790b2a 0x14400e80110e8e 0x2400180050152) (w 0x20447e40098002 0xe40958103063e 0xc007801585b2 0x5e0008009030a)) (q (w 0x2c47080fd05f1 0x1d1a005c0110642 0x2c00b401b8022 0x26000800905b2) (w 0xaa2005c4470241 0x4c170827b04e6 0x6407381f0802f 0x3412b8121088e))) (q (q (w 0x1d0c01c81110236 0x4c0768007002e 0xc0da80090002 0x4bc0058034800f) (w 0x43c07d814b0c12 0x582005c0130266 0x400584b30192 0x241468005000e)) (q (w 0xc00281b50006 0x140128008800b 0x400d8004800f 0x4400a4005800e) (w 0x33453980fc800f 0x94001800e8017 0x1400380090162 0x28c21a40078002)))) (q (w 0x214129849b089a 0xc000800705b2 0x240c88013000a 0x4541fa800a8013) (w 0x4c00280070012 0x10006 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h28 h30 h48 h52 h56 h58 h60 h63 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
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
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2369363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4134 u50 50),(R u1 Z3 1),(R u1 Z3 1)⟩,Z895,Z1845,Z3505⟩,⟨(R u71 Z327 71),Z1126,Z2227,Z3823⟩,⟨Z496,(R Z1340 u122 122),(R u121 Z2516 121),Z3943⟩,⟨(R u7 Z707 7),Z1550,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4025⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4160 u51 51),(R u1 Z41 1),(R u1 Z41 1)⟩,Z944,(R u37 Z1912 37),Z3578⟩,⟨(R u71 Z368 71),(R u71 Z1169 71),(R u109 (R u101 Z2307 101) 109),Z3866⟩,⟨Z544,Z1423,(R u37 Z2706 37),Z3963⟩,⟨(R u71 Z751 71),Z1583,Z3319,(R Z4045 u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1020 u116 116),(R u121 Z2100 121),Z3633⟩,⟨Z446,Z1220,(R u109 Z2362 109),Z3902⟩,⟨Z593,(R Z1472 u30 30),Z2850,(R Z3983 u20 20)⟩,⟨Z791,Z1614,Z3372,Z4068⟩⟩,⟨⟨Z189,(R Z1098 u30 30),(R Z2166 u122 122),Z3715⟩,⟨Z476,(R u121 Z1274 121),(R u109 Z2420 109),Z3923⟩,⟨Z652,Z1532,(R u60 (R u57 Z3002 57) 60),Z4003⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1672 1) 37),Z3437,(R Z4103 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4140 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,Z902,Z1855,Z3530⟩,⟨Z334,(R u7 Z1132 7),Z2251,Z3829⟩,⟨Z515,(R Z1364 u28 28),(R (R Z2588 u116 116) u122 122),(R Z3948 u36 36)⟩,⟨(R u7 Z716 7),Z1554,Z3257,(R Z4029 u51 51)⟩⟩,⟨⟨(R u65 Z63 65),Z950,(R u37 (R u7 Z1971 7) 37),Z3593⟩,⟨(R u1 Z398 1),(R u71 Z1175 71),(R u109 (R u101 Z2320 101) 109),Z3875⟩,⟨Z550,Z1431,Z2753,(R Z3968 u36 36)⟩,⟨Z761,Z1588,Z3324,Z4051⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1028,Z2117,Z3645⟩,⟨Z454,(R Z1232 u120 120),Z2371,Z3906⟩,⟨Z597,Z1487,(R u56 Z2883 56),(R Z3988 u20 20)⟩,⟨Z797,(R Z1631 u28 28),Z3384,(R Z4073 u50 50)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z1106,Z2170,Z3724⟩,⟨Z480,(R u121 Z1280 121),Z2463,(R Z3927 u50 50)⟩,⟨Z682,Z1536,(R u57 Z3110 57),Z4009⟩,⟨(R u65 Z843 65),(R (R Z1735 u36 36) u50 50),Z3446,(R (R Z4108 u36 36) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4146 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,(R Z1869 u116 116),Z3564⟩,⟨(R u7 Z340 7),(R u7 Z1143 7),Z2260,Z3854⟩,⟨Z523,Z1384,(R Z2592 u122 122),(R Z3953 u48 48)⟩,⟨(R u71 Z733 71),Z1559,(R (R Z3262 u123 123) u128 128),Z4035⟩⟩,⟨⟨(R u65 Z69 65),Z964,(R (R Z2033 u36 36) u48 48),Z3613⟩,⟨(R u65 Z422 65),(R u56 Z1191 56),Z2348,Z3881⟩,⟨(R Z569 u28 28),(R Z1443 u124 124),(R u56 Z2768 56),(R Z3973 u48 48)⟩,⟨Z772,Z1592,Z3331,Z4057⟩⟩,⟨⟨Z181,Z1051,(R Z2140 u58 58),Z3666⟩,⟨Z459,(R u57 Z1244 57),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3910⟩,⟨(R (R Z621 u5 5) u45 45),(R Z1497 u125 125),(R u57 Z2924 57),(R (R Z3993 u20 20) u50 50)⟩,⟨Z801,Z1635,Z3412,(R Z4079 u36 36)⟩⟩,⟨⟨(R u7 Z306 7),Z1114,Z2195,Z3749⟩,⟨Z484,(R (R Z1312 u28 28) u58 58),Z2476,Z3935⟩,⟨Z697,Z1540,Z3166,Z4015⟩,⟨Z859,Z1758,Z3471,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4152 u48 48) u63 63),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z910,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3570⟩,⟨(R u71 Z364 71),(R u71 Z1161 71),(R Z2270 u124 124),Z3861⟩,⟨Z535,(R Z1392 u123 123),Z2639,(R Z3959 u63 63)⟩,⟨(R u71 Z742 71),(R Z1579 u63 63),(R u56 Z3279 56),Z4041⟩⟩,⟨⟨Z88,Z1004,(R u57 Z2067 57),Z3617⟩,⟨Z436,Z1209,(R u109 Z2356 109),Z3898⟩,⟨Z573,(R Z1468 u30 30),(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z3979 u63 63)⟩,⟨Z785,Z1598,Z3341,Z4063⟩⟩,⟨⟨Z185,(R (R Z1075 u69 69) u117 117),Z2145,Z3707⟩,⟨Z469,(R u121 Z1265 121),(R u109 Z2412 109),(R Z3916 u36 36)⟩,⟨(R u109 Z632 109),Z1528,(R u121 Z2942 121),Z3999⟩,⟨Z805,(R Z1656 u128 128),Z3430,(R Z4091 u50 50)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1121,(R Z2221 u123 123),Z3757⟩,⟨Z488,(R Z1336 u122 122),(R Z2485 u128 128),Z3939⟩,⟨Z701,Z1544,(R (R Z3183 u30 30) u58 58),Z4019⟩,⟨(R (R Z887 u20 20) u50 50),Z1765,Z3491,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4135 u51 51),(R u1 Z7 1),(R u1 Z7 1)⟩,Z897,Z1846,Z3519⟩,⟨(R u71 Z328 71),Z1127,(R u60 Z2233 60),Z3824⟩,⟨Z499,Z1341,(R u121 Z2523 121),Z3944⟩,⟨(R u7 Z710 7),Z1551,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4026⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4161 u51 51) u63 63),(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,(R u37 Z1913 37),Z3579⟩,⟨(R u71 Z369 71),(R u71 Z1171 71),(R u109 (R u101 Z2311 101) 109),Z3868⟩,⟨Z545,Z1425,(R u37 Z2710 37),Z3964⟩,⟨Z754,Z1584,Z3321,Z4048⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1021 u116 116),(R u121 (R u109 Z2102 109) 121),Z3635⟩,⟨Z450,Z1222,(R u109 Z2365 109),Z3903⟩,⟨Z594,Z1474,(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z3984 u20 20)⟩,⟨Z794,Z1616,Z3373,Z4070⟩⟩,⟨⟨(R Z269 u5 5),(R Z1100 u30 30),(R Z2167 u122 122),Z3716⟩,⟨Z477,(R u121 Z1276 121),(R u109 Z2424 109),Z3924⟩,⟨Z656,Z1533,(R u60 (R u57 Z3003 57) 60),(R Z4005 u36 36)⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1677 1) 37),Z3439,(R Z4105 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4141 u50 50),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,(R Z1865 u116 116),Z3531⟩,⟨(R u7 Z335 7),(R u7 Z1135 7),Z2254,Z3830⟩,⟨Z519,(R Z1365 u28 28),(R (R Z2589 u116 116) u122 122),Z3949⟩,⟨(R u7 Z722 7),Z1555,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4032⟩⟩,⟨⟨(R u65 Z64 65),Z952,(R u37 (R u7 Z1973 7) 37),Z3596⟩,⟨(R u65 Z415 65),Z1182,(R (R u109 Z2325 109) u125 125),Z3876⟩,⟨Z553,Z1432,(R u56 Z2755 56),Z3969⟩,⟨Z764,Z1589,Z3325,(R Z4053 u36 36)⟩⟩,⟨⟨Z141,Z1032,Z2124,Z3661⟩,⟨Z455,Z1235,Z2374,Z3907⟩,⟨Z598,Z1494,(R u57 Z2919 57),(R Z3990 u20 20)⟩,⟨Z798,(R (R Z1632 u28 28) u30 30),Z3385,(R Z4074 u51 51)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z1108,Z2191,Z3742⟩,⟨Z481,Z1288,Z2465,(R Z3928 u50 50)⟩,⟨Z688,Z1537,(R u57 Z3112 57),(R Z4010 u48 48)⟩,⟨(R u65 Z849 65),Z1752,Z3449,(R Z4112 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4147 u48 48) u50 50),(R u65 Z25 65),(R u65 Z25 65)⟩,Z907,(R Z1870 u116 116),Z3566⟩,⟨(R u7 Z342 7),(R u7 Z1146 7),Z2262,Z3858⟩,⟨Z525,(R Z1389 u123 123),(R (R Z2593 u116 116) u122 122),(R Z3954 u50 50)⟩,⟨(R u71 Z736 71),Z1564,(R (R Z3263 u123 123) u125 125),Z4036⟩⟩,⟨⟨(R u65 Z70 65),Z966,Z2055,Z3614⟩,⟨(R u65 Z424 65),Z1196,Z2349,Z3895⟩,⟨(R Z570 u28 28),(R Z1444 u124 124),Z2773,(R Z3974 u50 50)⟩,⟨Z775,Z1594,Z3333,(R Z4058 u48 48)⟩⟩,⟨⟨Z182,Z1054,(R Z2141 u58 58),Z3668⟩,⟨Z460,(R u57 Z1245 57),(R (R Z2407 u48 48) u63 63),Z3911⟩,⟨Z628,(R Z1498 u125 125),(R u57 Z2925 57),(R (R Z3994 u20 20) u51 51)⟩,⟨Z802,Z1637,Z3422,Z4085⟩⟩,⟨⟨(R u7 Z314 7),Z1117,(R Z2217 u123 123),Z3752⟩,⟨Z485,(R (R Z1313 u30 30) u58 58),(R Z2482 u128 128),Z3936⟩,⟨Z698,Z1541,(R Z3179 u58 58),(R Z4016 u63 63)⟩,⟨Z864,(R (R Z1759 u97 97) u102 102),Z3472,(R Z4118 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4153 u50 50) u51 51),Z35,Z35⟩,Z911,(R u37 Z1907 37),Z3572⟩,⟨(R u71 Z365 71),(R u71 Z1163 71),(R Z2273 u124 124),Z3862⟩,⟨Z538,(R Z1393 u123 123),(R (R Z2641 u116 116) u123 123),(R Z3960 u20 20)⟩,⟨(R u71 Z745 71),Z1580,(R u60 (R u56 Z3282 56) 60),Z4042⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1017,(R u57 Z2074 57),Z3619⟩,⟨Z440,Z1210,(R u109 Z2358 109),(R Z3899 u20 20)⟩,⟨Z577,(R Z1469 u30 30),(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z3980 u20 20)⟩,⟨Z787,Z1600,Z3351,(R Z4064 u63 63)⟩⟩,⟨⟨Z186,Z1076,Z2152,Z3708⟩,⟨Z470,(R u121 Z1268 121),Z2414,Z3919⟩,⟨(R u109 Z635 109),Z1529,(R u121 Z2943 121),Z4000⟩,⟨Z806,(R Z1657 u128 128),Z3432,(R Z4093 u51 51)⟩⟩,⟨⟨(R u71 Z319 71),Z1123,(R Z2222 u123 123),Z3763⟩,⟨Z490,(R Z1337 u122 122),(R Z2486 u128 128),(R Z3940 u20 20)⟩,⟨Z702,Z1545,(R (R Z3184 u30 30) u58 58),Z4020⟩,⟨Z891,(R (R Z1788 u36 36) u51 51),Z3498,(R Z4130 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4138,(R u1 Z9 1),(R u1 Z9 1)⟩,Z899,Z1848,Z3522⟩,⟨(R u71 Z330 71),Z1128,(R u60 Z2239 60),Z3827⟩,⟨Z503,(R Z1362 u28 28),(R u121 Z2529 121),Z3945⟩,⟨(R u7 Z713 7),Z1552,(R (R Z3208 u125 125) u128 128),(R Z4027 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4167 u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,Z947,(R u37 Z1914 37),Z3589⟩,⟨Z386,(R u71 Z1172 71),(R u109 (R u101 Z2313 101) 109),Z3873⟩,⟨Z546,Z1426,(R u37 Z2716 37),Z3965⟩,⟨Z758,Z1585,Z3322,(R Z4049 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1022 u116 116),(R u121 Z2106 121),Z3641⟩,⟨Z452,Z1225,Z2367,Z3904⟩,⟨Z595,Z1475,(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z3985 u20 20)⟩,⟨Z795,(R (R Z1628 u28 28) u30 30),Z3380,Z4071⟩⟩,⟨⟨Z287,(R Z1102 u30 30),(R Z2168 u122 122),Z3718⟩,⟨Z478,(R u121 Z1277 121),Z2427,(R Z3925 u48 48)⟩,⟨(R Z673 u30 30),Z1534,(R u57 Z3015 57),Z4006⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1678 1) 37),Z3443,(R Z4106 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4142 u51 51),(R u65 Z19 65),(R u65 Z19 65)⟩,Z904,Z1866,Z3534⟩,⟨(R u7 Z336 7),(R u7 Z1137 7),Z2256,Z3833⟩,⟨Z520,(R Z1366 u28 28),(R Z2590 u116 116),Z3951⟩,⟨(R u7 Z723 7),Z1556,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4033 u63 63)⟩⟩,⟨⟨(R u65 Z65 65),Z958,(R u37 (R u7 Z1974 7) 37),Z3610⟩,⟨(R u65 Z418 65),Z1184,Z2329,Z3878⟩,⟨Z559,Z1434,Z2762,Z3971⟩,⟨Z769,Z1590,Z3327,Z4054⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z1046 u5 5),Z2130,Z3663⟩,⟨Z456,(R u57 Z1239 57),(R Z2381 u102 102),Z3908⟩,⟨Z599,(R Z1495 u125 125),(R u57 Z2921 57),(R Z3991 u20 20)⟩,⟨Z799,Z1633,Z3386,Z4077⟩⟩,⟨⟨(R u7 Z304 7),Z1112,Z2193,Z3745⟩,⟨Z482,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2468,(R Z3929 u51 51)⟩,⟨Z690,Z1538,(R u57 Z3123 57),(R Z4011 u50 50)⟩,⟨(R u65 Z851 65),Z1753,Z3452,(R (R Z4113 u36 36) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4148 u48 48) u51 51),(R u65 Z26 65),(R u65 Z26 65)⟩,Z908,(R u37 Z1873 37),Z3568⟩,⟨(R u7 Z343 7),(R u7 Z1149 7),Z2264,Z3859⟩,⟨Z526,(R Z1390 u123 123),Z2633,(R Z3955 u51 51)⟩,⟨(R u71 Z739 71),Z1565,(R u60 (R u56 Z3275 56) 60),(R Z4038 u36 36)⟩⟩,⟨⟨(R u65 Z71 65),Z969,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3615⟩,⟨(R u65 Z427 65),(R u56 Z1197 56),(R (R Z2351 u45 45) u48 48),Z3896⟩,⟨(R Z571 u28 28),(R Z1445 u124 124),Z2797,(R Z3975 u51 51)⟩,⟨(R Z780 u48 48),Z1595,Z3337,(R Z4059 u50 50)⟩⟩,⟨⟨Z183,(R (R Z1072 u69 69) u117 117),(R Z2142 u58 58),Z3670⟩,⟨Z462,(R u57 Z1248 57),(R u109 Z2409 109),Z3913⟩,⟨(R u109 Z629 109),(R Z1499 u125 125),(R u57 Z2928 57),(R Z3997 u20 20)⟩,⟨Z803,(R Z1654 u128 128),Z3425,Z4087⟩⟩,⟨⟨(R u7 Z315 7),Z1118,(R Z2219 u123 123),Z3754⟩,⟨Z486,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2483,(R Z3937 u63 63)⟩,⟨Z699,Z1542,(R (R Z3180 u30 30) u58 58),Z4017⟩,⟨Z869,(R (R Z1760 u97 97) u102 102),Z3488,(R Z4120 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4156 u50 50),(R u1 Z38 1),(R u1 Z38 1)⟩,Z917,(R u37 Z1910 37),Z3574⟩,⟨(R u71 Z366 71),(R u71 Z1165 71),(R Z2274 u124 124),Z3863⟩,⟨Z540,Z1421,(R (R Z2642 u116 116) u123 123),Z3961⟩,⟨(R u71 Z748 71),Z1581,Z3317,(R Z4043 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1018 u116 116),(R u121 Z2093 121),Z3620⟩,⟨Z443,Z1213,(R u109 Z2359 109),(R Z3900 u20 20)⟩,⟨Z579,(R Z1470 u30 30),Z2806,(R Z3981 u20 20)⟩,⟨Z788,Z1603,Z3352,Z4065⟩⟩,⟨⟨Z187,Z1080,Z2158,Z3710⟩,⟨Z472,(R u121 Z1270 121),Z2415,Z3921⟩,⟨(R u109 Z644 109),Z1530,(R u121 Z2944 121),Z4001⟩,⟨Z811,(R Z1658 u128 128),Z3433,Z4099⟩⟩,⟨⟨(R u71 Z320 71),Z1124,Z2223,Z3774⟩,⟨Z491,(R Z1338 u122 122),(R Z2487 u128 128),Z3941⟩,⟨Z703,Z1546,Z3204,(R Z4022 u36 36)⟩,⟨Z892,Z1799,Z3500,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4139 u63 63),(R u1 Z10 1),(R u1 Z10 1)⟩,Z901,Z1851,Z3525⟩,⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z1129,Z2250,Z3828⟩,⟨Z512,(R Z1363 u28 28),Z2586,Z3946⟩,⟨(R u7 Z714 7),Z1553,(R (R Z3209 u122 122) u125 125),(R Z4028 u50 50)⟩⟩,⟨⟨(R u1 Z45 1),Z948,(R u37 (R u7 Z1962 7) 37),Z3591⟩,⟨(R u1 Z389 1),(R u71 Z1174 71),(R u109 (R u101 Z2317 101) 109),Z3874⟩,⟨Z547,Z1428,(R u37 Z2719 37),Z3966⟩,⟨Z759,Z1586,Z3323,Z4050⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1023,(R u121 (R u109 Z2109 109) 121),Z3644⟩,⟨Z453,(R Z1231 u120 120),Z2368,Z3905⟩,⟨Z596,Z1476,(R u56 (R u52 Z2872 52) 56),(R (R Z3987 u20 20) u36 36)⟩,⟨Z796,(R (R Z1629 u28 28) u30 30),Z3382,(R Z4072 u48 48)⟩⟩,⟨⟨Z290,Z1105,(R Z2169 u122 122),Z3722⟩,⟨Z479,(R u121 Z1279 121),Z2462,(R Z3926 u48 48)⟩,⟨Z680,Z1535,(R u60 (R (R Z3075 u28 28) u58 58) 60),Z4008⟩,⟨(R u65 Z840 65),Z1712,Z3445,(R (R Z4107 u36 36) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4145,(R u65 Z21 65),(R u65 Z21 65)⟩,Z905,(R Z1868 u116 116),Z3563⟩,⟨(R u7 Z339 7),(R u7 Z1141 7),Z2258,Z3835⟩,⟨Z522,Z1375,(R (R Z2591 u116 116) u122 122),Z3952⟩,⟨(R u7 Z725 7),Z1558,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4034⟩⟩,⟨⟨(R u65 Z68 65),Z961,Z2011,Z3612⟩,⟨(R u65 Z421 65),(R u56 Z1186 56),Z2346,Z3879⟩,⟨(R Z567 u28 28),Z1437,(R u56 Z2767 56),Z3972⟩,⟨Z770,Z1591,Z3328,Z4056⟩⟩,⟨⟨Z179,(R Z1049 u5 5),(R Z2138 u58 58),Z3665⟩,⟨Z457,(R u57 Z1242 57),Z2382,Z3909⟩,⟨Z605,(R Z1496 u125 125),(R u57 Z2922 57),(R (R Z3992 u20 20) u48 48)⟩,⟨Z800,Z1634,Z3390,(R Z4078 u63 63)⟩⟩,⟨⟨(R u7 Z305 7),Z1113,Z2194,Z3746⟩,⟨Z483,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2472,(R Z3930 u51 51)⟩,⟨Z696,Z1539,Z3158,(R Z4012 u51 51)⟩,⟨(R u65 Z854 65),Z1754,Z3469,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4151 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,(R u37 Z1880 37),Z3569⟩,⟨(R u71 Z362 71),(R u71 Z1158 71),Z2267,Z3860⟩,⟨Z529,(R Z1391 u123 123),Z2636,Z3958⟩,⟨(R u71 Z740 71),(R Z1577 u63 63),(R u60 Z3277 60),Z4039⟩⟩,⟨⟨Z87,Z999,Z2064,Z3616⟩,⟨(R u65 Z430 65),(R u56 Z1202 56),(R (R Z2353 u45 45) u48 48),Z3897⟩,⟨(R Z572 u28 28),Z1447,(R (R (R Z2800 u102 102) u117 117) u120 120),Z3978⟩,⟨(R Z782 u48 48),Z1597,Z3339,(R Z4060 u51 51)⟩⟩,⟨⟨Z184,(R (R Z1073 u69 69) u117 117),(R Z2143 u58 58),Z3691⟩,⟨Z467,(R u57 Z1250 57),(R u109 Z2411 109),(R Z3915 u36 36)⟩,⟨Z631,Z1527,(R (R u57 Z2929 57) u58 58),(R (R Z3998 u20 20) u63 63)⟩,⟨Z804,(R Z1655 u128 128),Z3427,(R Z4089 u48 48)⟩⟩,⟨⟨(R u7 Z316 7),Z1120,(R Z2220 u123 123),Z3756⟩,⟨Z487,Z1331,(R Z2484 u128 128),(R Z3938 u63 63)⟩,⟨Z700,Z1543,(R (R Z3181 u30 30) u58 58),Z4018⟩,⟨Z881,(R (R Z1761 u97 97) u102 102),Z3489,(R Z4122 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4157 u50 50) u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z940 u20 20) u51 51),(R u37 Z1911 37),Z3575⟩,⟨(R u71 Z367 71),(R u71 Z1167 71),(R u109 (R u101 Z2304 101) 109),Z3864⟩,⟨Z541,Z1422,(R (R Z2644 u116 116) u123 123),Z3962⟩,⟨(R u71 Z749 71),Z1582,Z3318,(R Z4044 u50 50)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1019 u116 116),(R u121 (R u109 Z2096 109) 121),Z3632⟩,⟨Z444,Z1219,(R u109 Z2361 109),Z3901⟩,⟨Z588,(R Z1471 u30 30),(R (R Z2832 u51 51) u63 63),(R Z3982 u20 20)⟩,⟨Z790,Z1606,Z3359,(R Z4067 u36 36)⟩⟩,⟨⟨Z188,Z1083,(R Z2164 u122 122),Z3713⟩,⟨Z473,(R u121 Z1271 121),Z2418,Z3922⟩,⟨(R Z646 u69 69),Z1531,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4002⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),Z3434,(R Z4101 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z1125,(R u60 Z2226 60),Z3821⟩,⟨Z493,(R Z1339 u122 122),(R (R Z2511 u50 50) u51 51),Z3942⟩,⟨Z704,Z1547,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4023⟩,⟨Z894,(R (R Z1813 u97 97) u103 103),Z3501,(R Z4133 u48 48)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
