import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1682644 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 181426532859980) (lf 139105000063196) (lf 141839281831940)) (node (lf 1261056276323024904) (lf 53332287332425) (lf 3277117) (lf 1261056276323024904)) (node (lf 11678310562) (lf 123710025212113) (lf 3441021) (lf 11678310562)) (node (lf 1396180759831953430) (lf 15906676941) (lf 1396180759831953430) (lf 1396180759831953430))) (node (node (lf 139273) (lf 13758931085) (lf 3195139) (lf 139273)) (node (lf 990879889489084564) (lf 14832853203) (lf 3244363) (lf 990879889489084564)) (node (lf 12550758563) (lf 1053968771944571042) (lf 139648446742556) (lf 12550758563)) (node (lf 8523341883) (lf 974899) (lf 8523341883) (lf 8523341883))) (node (node (lf 5436219409) (lf 1728659) (lf 3293455) (lf 5436219409)) (node (lf 270367) (lf 68725718556749) (lf 3342687) (lf 270367)) (node (lf 11879702695) (lf 1071984270166999238) (lf 126459138850916) (lf 11879702695)) (node (lf 1441185969645944864) (lf 7852564565) (lf 1441185969645944864) (lf 1441185969645944864))) (node (node (lf 5704425477) (lf 117112149942421) (lf 3522851) (lf 5704425477)) (node (lf 6644129827) (lf 9298154428528259072156) (lf 3309933) (lf 6644129827)) (node (lf 1532083) (lf 7449960547) (lf 1532083) (lf 1532083)) (node (lf 1026932878649892996) (lf 16980599003) (lf 1026932878649892996) (lf 1026932878649892996)))) (node (node (node (lf 10872832132) (lf 5436448837) (lf 14093884496544902398014) (lf 10872832132)) (node (lf 10404368998033204142098) (lf 15101272277) (lf 3440961) (lf 10404368998033204142098)) (node (lf 3288653833) (lf 9445746397715736690848) (lf 3383707) (lf 3288653833)) (node (lf 94905178124557991190806554) (lf 69826438324271) (lf 94905178124557991190806554) (lf 94905178124557991190806554))) (node (node (lf 10537279629) (lf 53331750395921) (lf 3285391) (lf 10537279629)) (node (lf 4228112411) (lf 14967070875) (lf 3178833) (lf 4228112411)) (node (lf 15906201741) (lf 107598678058756990325784612) (lf 123158724870216) (lf 15906201741)) (node (lf 8523341871) (lf 811091) (lf 8523341871) (lf 8523341871))) (node (node (lf 11879587985) (lf 51132995624981) (lf 3408153) (lf 11879587985)) (node (lf 6509830173) (lf 139103053766869) (lf 3490145) (lf 6509830173)) (node (lf 12819226791) (lf 1908841) (lf 138553901154406) (lf 12819226791)) (node (lf 175925887369248) (lf 2105577) (lf 175925887369248) (lf 175925887369248))) (node (node (lf 117108525670533) (lf 990910679573217428) (lf 3522857) (lf 117108525670533)) (node (lf 8338730055520019054755) (lf 1576312652513886238) (lf 3342703) (lf 8338730055520019054755)) (node (lf 12550824083) (lf 15906726059) (lf 12550824083) (lf 12550824083)) (node (lf 21878325319) (lf 17114816699) (lf 21878325319) (lf 21878325319)))) (node (node (node (lf 4630814725) (lf 6241755205) (lf 1153061709118554302) (lf 4630814725)) (node (lf 120409073885339) (lf 1777865) (lf 3547567) (lf 120409073885339)) (node (lf 7046832137) (lf 6778806307) (lf 3539327) (lf 7046832137)) (node (lf 4094124061) (lf 131407344877742) (lf 4094124061) (lf 4094124061))) (node (node (lf 1302673) (lf 123159329734856) (lf 3514795) (lf 1302673)) (node (lf 14966595743) (lf 68725987057755) (lf 3391829) (lf 14966595743)) (node (lf 1062946280492531852) (lf 1062977070777794724) (lf 126458065109076) (lf 1062946280492531852)) (node (lf 8523341883) (lf 2056419) (lf 8523341883) (lf 8523341883))) (node (node (lf 1812127763) (lf 51132995510293) (lf 3522841) (lf 1812127763)) (node (lf 794657) (lf 123709890928797) (lf 3424613) (lf 794657)) (node (lf 401455) (lf 1621353597059760200) (lf 139654889193596) (lf 401455)) (node (lf 55530236715013) (lf 8523849851) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 188435) (lf 14967054487) (lf 3408183) (lf 188435)) (node (lf 1351843) (lf 17114587355) (lf 3539315) (lf 1351843)) (node (lf 4228276247) (lf 68726792478821) (lf 4228276247) (lf 4228276247)) (node (lf 57729796874309) (lf 14020088513050675347548) (lf 57729796874309) (lf 57729796874309)))) (node (node (node (lf 13221666949) (lf 7315496973) (lf 141304359002337) (lf 13221666949)) (node (lf 85837127663781805736280084) (lf 6376087579) (lf 3408201) (lf 85837127663781805736280084)) (node (lf 1333122667527831560) (lf 15369789603) (lf 125354795368476) (lf 1333122667527831560)) (node (lf 1423205656064114716) (lf 958515) (lf 1423205656064114716) (lf 1423205656064114716))) (node (node (lf 1187857) (lf 1745107) (lf 3162383) (lf 1187857)) (node (lf 12819095703) (lf 68725987057749) (lf 3490139) (lf 12819095703)) (node (lf 4228259887) (lf 108203214782563847118569510) (lf 126458870415456) (lf 4228259887)) (node (lf 140200551866543) (lf 1728691) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 10403111059) (lf 102762974726248130400632852) (lf 3522845) (lf 10403111059)) (node (lf 123156108132496) (lf 121510330736797) (lf 3424615) (lf 123156108132496)) (node (lf 483379) (lf 128108541542600) (lf 483379) (lf 483379)) (node (lf 117111478853765) (lf 8523833451) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 1543675913) (lf 118761350283414) (lf 3522871) (lf 1543675913)) (node (lf 1368103) (lf 53332690051161) (lf 3219847) (lf 1368103)) (node (lf 1396149972701069334) (lf 15906726117) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 128107132035271) (lf 14020088509751603462204) (lf 128107132035271) (lf 128107132035271))))) (node (node (node (node (lf 1204357) (lf 1925325) (lf 140754468831452) (lf 1204357)) (node (lf 1261056276323008520) (lf 6510288981) (lf 3350935) (lf 1261056276323008520)) (node (lf 15436464295) (lf 141302345490653) (lf 3506557) (lf 15436464295)) (node (lf 1531963) (lf 16980484301) (lf 1531963) (lf 1531963))) (node (node (lf 598025) (lf 15906611405) (lf 3227907) (lf 598025)) (node (lf 990879889489084556) (lf 16846135515) (lf 3260747) (lf 990879889489084556)) (node (lf 15772115115) (lf 59930162274341) (lf 1523770) (lf 15772115115)) (node (lf 516143) (lf 1007715) (lf 516143) (lf 516143))) (node (node (lf 82209907429036952849055752) (lf 1744981) (lf 3326223) (lf 82209907429036952849055752)) (node (lf 6509830175) (lf 68725718556701) (lf 3375457) (lf 6509830175)) (node (lf 12819243183) (lf 1071984270166999206) (lf 1867876) (lf 12819243183)) (node (lf 175926021685296) (lf 8523800679) (lf 175926021685296) (lf 175926021685296))) (node (node (lf 10537312403) (lf 121510599237829) (lf 3408169) (lf 10537312403)) (node (lf 87650737709102135901454371) (lf 1826911) (lf 3211631) (lf 87650737709102135901454371)) (node (lf 1466531) (lf 7449960491) (lf 1466531) (lf 1466531)) (node (lf 1026937276964839556) (lf 16980598971) (lf 1026937276964839556) (lf 1026937276964839556)))) (node (node (node (lf 4630585349) (lf 6241787981) (lf 141304358887615) (lf 4630585349)) (node (lf 10404369013426501148690) (lf 14564368585) (lf 3473729) (lf 10404369013426501148690)) (node (lf 7046832167) (lf 1859683) (lf 3408255) (lf 7046832167)) (node (lf 1126004372998078634) (lf 69826438291503) (lf 1126004372998078634) (lf 1126004372998078634))) (node (node (lf 10537246853) (lf 53331750363153) (lf 3326211) (lf 10537246853)) (node (lf 10805829787) (lf 9224371956933029675162) (lf 3211601) (lf 10805829787)) (node (lf 15906152589) (lf 107598678076771388835266596) (lf 1638472) (lf 15906152589)) (node (lf 8523341855) (lf 811059) (lf 8523341855) (lf 8523341855))) (node (node (lf 14027202705) (lf 46734814781461) (lf 3424537) (lf 14027202705)) (node (lf 6509830173) (lf 121510733455517) (lf 3514795) (lf 6509830173)) (node (lf 16040452263) (lf 7047274597) (lf 139653412798566) (lf 16040452263)) (node (lf 1613893) (lf 2105561) (lf 1613893) (lf 1613893))) (node (node (lf 14295474325) (lf 972894631594852500) (lf 3195179) (lf 14295474325)) (node (lf 1351717) (lf 1576329145255452702) (lf 3482023) (lf 1351717)) (node (lf 1466533) (lf 16040943787) (lf 1466533) (lf 1466533)) (node (lf 15503794375) (lf 16846250171) (lf 15503794375) (lf 15503794375)))) (node (node (node (lf 78582687194285503361908741) (lf 7315497029) (lf 1153061709118423230) (lf 78582687194285503361908741)) (node (lf 120409073868947) (lf 15101272277) (lf 3211591) (lf 120409073868947)) (node (lf 1333091880531165192) (lf 6913024035) (lf 109961632350236) (lf 1333091880531165192)) (node (lf 8389107771) (lf 974965) (lf 8389107771) (lf 8389107771))) (node (node (lf 1433745) (lf 1728595) (lf 3522821) (lf 1433745)) (node (lf 10671579287) (lf 68725718605909) (lf 3424597) (lf 10671579287)) (node (lf 129754184630412) (lf 1892455) (lf 1736788) (lf 129754184630412)) (node (lf 69823216705567) (lf 2056403) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 10134659219) (lf 64327672045589) (lf 3277083) (lf 10134659219)) (node (lf 6509830161) (lf 123709890863261) (lf 3506533) (lf 6509830161)) (node (lf 401425) (lf 15638257893) (lf 401425) (lf 401425)) (node (lf 55531042021381) (lf 8389615723) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 253975) (lf 14966907031) (lf 3424567) (lf 253975)) (node (lf 15369281699) (lf 17114587295) (lf 3252619) (lf 15369281699)) (node (lf 3422871575) (lf 68726792429645) (lf 3422871575) (lf 3422871575)) (node (lf 44535120437257) (lf 14020088513050675347516) (lf 44535120437257) (lf 44535120437257)))) (node (node (node (lf 13221798021) (lf 15906513101) (lf 17249067233) (lf 13221798021)) (node (lf 85837127663781805736230924) (lf 6107586587) (lf 3424585) (lf 85837127663781805736230924)) (node (lf 1400875) (lf 15772475619) (lf 126454307012636) (lf 1400875)) (node (lf 1564735) (lf 1007735) (lf 1564735) (lf 1564735))) (node (node (lf 2214731785) (lf 14698586323) (lf 3211535) (lf 2214731785)) (node (lf 14966579351) (lf 53332555767837) (lf 3211615) (lf 14966579351)) (node (lf 7449485359) (lf 108203214782563297027211302) (lf 1835104) (lf 7449485359)) (node (lf 140200551866527) (lf 137454121795762) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 1220629) (lf 102762974708232082422267924) (lf 3359011) (lf 1220629)) (node (lf 123156108116112) (lf 139103053717661) (lf 3457383) (lf 123156108116112)) (node (lf 417827) (lf 7449976939) (lf 417827) (lf 417827)) (node (lf 125907571875973) (lf 8523833403) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 5972877333) (lf 122060287819926) (lf 3359035) (lf 5972877333)) (node (lf 319523) (lf 53332690051153) (lf 3375485) (lf 319523)) (node (lf 1396180759832051750) (lf 16980484331) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 7969930299079227113608) (lf 141304224653533) (lf 7969930299079227113608) (lf 7969930299079227113608))))) (node (node (node (node (lf 1335429) (lf 1925339) (lf 2089087) (lf 1335429)) (node (lf 1269787) (lf 5973385289) (lf 3375425) (lf 1269787)) (node (lf 3288653861) (lf 9445746397716005191888) (lf 3539325) (lf 3288653861)) (node (lf 94905178124558541550665770) (lf 1957999) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 13422895236) (lf 14832738445) (lf 3252619) (lf 13422895236)) (node (lf 990878240020267148) (lf 14832853147) (lf 3293515) (lf 990878240020267148)) (node (lf 15906250923) (lf 107598678076773038304280644) (lf 138550948364346) (lf 15906250923)) (node (lf 516127) (lf 1007699) (lf 516127) (lf 516127))) (node (node (lf 10805715085) (lf 48933972369429) (lf 3457297) (lf 10805715085)) (node (lf 6509830175) (lf 139103322218715) (lf 3408225) (lf 6509830175)) (node (lf 11745452199) (lf 1044962122311188646) (lf 139653278580836) (lf 11745452199)) (node (lf 175926021685280) (lf 1040503) (lf 175926021685280) (lf 175926021685280))) (node (node (lf 14295408787) (lf 121510330671253) (lf 3424553) (lf 14295408787)) (node (lf 15235063971) (lf 69825498701915) (lf 3285391) (lf 15235063971)) (node (lf 1466515) (lf 16040960235) (lf 1466515) (lf 1466515)) (node (lf 1630279) (lf 17114816747) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1409392645) (lf 7315529805) (lf 141304358756543) (lf 1409392645)) (node (lf 102815008792731) (lf 1777877) (lf 3506497) (lf 102815008792731)) (node (lf 3288637449) (lf 6913040483) (lf 3441023) (lf 3288637449)) (node (lf 1126004372998078618) (lf 1648378493627318318) (lf 1126004372998078618) (lf 1126004372998078618))) (node (node (lf 13758603405) (lf 1513254010118275088) (lf 3350935) (lf 13758603405)) (node (lf 10805829783) (lf 1810525) (lf 3342673) (lf 10805829783)) (node (lf 96768433094796) (lf 1062977070778040484) (lf 138551887888456) (lf 96768433094796)) (node (lf 4228341807) (lf 679987) (lf 4228341807) (lf 4228341807))) (node (node (lf 7674638256168252833928) (lf 51133264076821) (lf 3473689) (lf 7674638256168252833928)) (node (lf 270353) (lf 139103053766813) (lf 3539297) (lf 270353)) (node (lf 16040583343) (lf 7047274569) (lf 2064508) (lf 16040583343)) (node (lf 55531042054213) (lf 17181769944) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 14295408773) (lf 990909030104334484) (lf 3309867) (lf 14295408773)) (node (lf 6778298403) (lf 1576329145188302878) (lf 3359091) (lf 6778298403)) (node (lf 1351829) (lf 9224444023324234498218) (lf 1351829) (lf 1351829)) (node (lf 15436677319) (lf 16846119099) (lf 15436677319) (lf 15436677319)))) (node (node (node (lf 10000343173) (lf 5167947789) (lf 1153061708313116862) (lf 10000343173)) (node (lf 981871590655615122) (lf 14564368585) (lf 3227975) (lf 981871590655615122)) (node (lf 1333122666856742920) (lf 7181459491) (lf 116558702215196) (lf 1333122666856742920)) (node (lf 68723570860061) (lf 1007733) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 1433759) (lf 6107603027) (lf 3547567) (lf 1433759)) (node (lf 12819095707) (lf 68725718605853) (lf 3490133) (lf 12819095707)) (node (lf 129753781928076) (lf 108203214782563847118798886) (lf 138552693194836) (lf 129753781928076)) (node (lf 8523341871) (lf 2056371) (lf 8523341871) (lf 8523341871))) (node (node (lf 10403094675) (lf 102762974726248130400632900) (lf 3326235) (lf 10403094675)) (node (lf 123705863938193) (lf 139103322218653) (lf 3539301) (lf 123705863938193)) (node (lf 11879694480) (lf 15638257865) (lf 11879694480) (lf 11879694480)) (node (lf 117111747322053) (lf 8389615707) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 10604437650) (lf 122060287918278) (lf 3473719) (lf 10604437650)) (node (lf 1351813) (lf 1144037465621479582) (lf 3449251) (lf 1351813)) (node (lf 4228177943) (lf 1639370194860933196) (lf 4228177943) (lf 4228177943)) (node (lf 99135754527523827993837576) (lf 14020088513050675216444) (lf 99135754527523827993837576) (lf 99135754527523827993837576)))) (node (node (node (lf 1122313) (lf 14832738501) (lf 17249050849) (lf 1122313)) (node (lf 88521223397525) (lf 104576584825608357357961242) (lf 3457353) (lf 88521223397525)) (node (lf 1342130966160039970) (lf 15504007331) (lf 1277980) (lf 1342130966160039970)) (node (lf 516155) (lf 974947) (lf 516155) (lf 516155))) (node (node (lf 3288473609) (lf 14295916691) (lf 3244303) (lf 3288473609)) (node (lf 14966841503) (lf 68725987057741) (lf 3277151) (lf 14966841503)) (node (lf 7449468971) (lf 128108608643271) (lf 138553498501216) (lf 7449468971)) (node (lf 105015844126878) (lf 8389566565) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 5704425491) (lf 102762974726246480931749908) (lf 3424547) (lf 5704425491)) (node (lf 1335331) (lf 8265136760400524181660) (lf 3539303) (lf 1335331)) (node (lf 417811) (lf 7315742819) (lf 417811) (lf 417811)) (node (lf 125908377247941) (lf 17114833147) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 5972959255) (lf 122059885166742) (lf 3391803) (lf 5972959255)) (node (lf 385063) (lf 12986944728738600517664) (lf 3391869) (lf 385063)) (node (lf 1396180759832051734) (lf 139104127590605) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 8560262138234951729288) (lf 140754468946156) (lf 8560262138234951729288) (lf 8560262138234951729288))))) (node (node (node (node (lf 1335443) (lf 15705260236) (lf 14093884496544902529086) (lf 1335443)) (node (lf 10404224882845128286226) (lf 6510288969) (lf 3408193) (lf 10404224882845128286226)) (node (lf 2617548809) (lf 9445746397716005191840) (lf 3359103) (lf 2617548809)) (node (lf 94905178124558541550665754) (lf 69826438324327) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 1207006482650996740) (lf 53331750395977) (lf 3260675) (lf 1207006482650996740)) (node (lf 990879889489035404) (lf 14967070931) (lf 3342667) (lf 990879889489035404)) (node (lf 15906201765) (lf 107598678076773038304280612) (lf 139650460008506) (lf 15906201765)) (node (lf 1040447) (lf 1007667) (lf 1040447) (lf 1040447))) (node (node (lf 11879456905) (lf 51132995625029) (lf 3375385) (lf 11879456905)) (node (lf 270365) (lf 123709890977949) (lf 3440993) (lf 270365)) (node (lf 12819226795) (lf 1071983720075411622) (lf 1884262) (lf 12819226795)) (node (lf 175926021586976) (lf 974951) (lf 175926021586976) (lf 175926021586976))) (node (node (lf 10537312389) (lf 990910679573217476) (lf 3457321) (lf 10537312389)) (node (lf 11476983971) (lf 69825498701855) (lf 3309935) (lf 11476983971)) (node (lf 12550824099) (lf 15906726115) (lf 12550824099) (lf 12550824099)) (node (lf 21878079559) (lf 17114816731) (lf 21878079559) (lf 21878079559)))) (node (node (node (lf 4630618117) (lf 5436448781) (lf 1153061709118554334) (lf 4630618117)) (node (lf 102814874558611) (lf 1843417) (lf 3522881) (lf 102814874558611)) (node (lf 7046733833) (lf 7181475939) (lf 3473791) (lf 7046733833)) (node (lf 1126002723126591642) (lf 140203773485287) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 148437157003280) (lf 123709085524113) (lf 3482023) (lf 148437157003280)) (node (lf 12819112095) (lf 53332555817045) (lf 3375445) (lf 12819112095)) (node (lf 129754184630436) (lf 1044961022799544484) (lf 123159530176596) (lf 129754184630436)) (node (lf 4228341791) (lf 111830139851395718072385586) (lf 4228341791) (lf 4228341791))) (node (node (lf 1812111379) (lf 48933972254741) (lf 3490073) (lf 1812111379)) (node (lf 6509830161) (lf 139103322218709) (lf 3391845) (lf 6509830161)) (node (lf 1450033) (lf 7047258185) (lf 2080894) (lf 1450033)) (node (lf 46734143692805) (lf 2056315) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 1237015) (lf 990910679573102740) (lf 3359031) (lf 1237015)) (node (lf 6778298373) (lf 17114603743) (lf 3391859) (lf 6778298373)) (node (lf 11946721428) (lf 1941613) (lf 11946721428) (lf 11946721428)) (node (lf 1646665) (lf 2072701) (lf 1646665) (lf 1646665)))) (node (node (node (lf 13221601413) (lf 7315628109) (lf 17249067261) (lf 13221601413)) (node (lf 1286173) (lf 15101272265) (lf 3342663) (lf 1286173)) (node (lf 1333122667527847944) (lf 15504023779) (lf 123155772080156) (lf 1333122667527847944)) (node (lf 8389107741) (lf 958547) (lf 8389107741) (lf 8389107741))) (node (node (lf 11678236816) (lf 5704933395) (lf 3195149) (lf 11678236816)) (node (lf 14966579355) (lf 53332555767885) (lf 3539285) (lf 14966579355)) (node (lf 129754184581260) (lf 108203214755541699262988326) (lf 125359358771296) (lf 129754184581260)) (node (lf 8523341855) (lf 1859795) (lf 8523341855) (lf 8523341855))) (node (node (lf 14161191059) (lf 102762089264516544363790356) (lf 3391773) (lf 14161191059)) (node (lf 123156108132508) (lf 139103053717709) (lf 3359079) (lf 123156108132508)) (node (lf 1466419) (lf 15638241481) (lf 1466419) (lf 1466419)) (node (lf 125908377215173) (lf 8389615675) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 2214780949) (lf 122060287918230) (lf 3506487) (lf 2214780949)) (node (lf 1876133) (lf 1843297) (lf 3187075) (lf 1876133)) (node (lf 7986470935) (lf 139104127639781) (lf 7986470935) (lf 7986470935)) (node (lf 128106595147973) (lf 14020088513050138345532) (lf 128106595147973) (lf 128106595147973)))) (node (node (node (lf 73733) (lf 15906480325) (lf 141304291885280) (lf 73733)) (node (lf 121506572230805) (lf 14967087323) (lf 3195211) (lf 121506572230805)) (node (lf 1342130966965370923) (lf 15772442787) (lf 138548935098396) (lf 1342130966965370923)) (node (lf 4228341791) (lf 974931) (lf 4228341791) (lf 4228341791))) (node (node (lf 5435957257) (lf 1794259) (lf 3260687) (lf 5435957257)) (node (lf 1318945) (lf 68725987057693) (lf 3318163) (lf 1318945)) (node (lf 7449468967) (lf 131407277777095) (lf 139653010145376) (lf 7449468967)) (node (lf 139650795946142) (lf 8389566549) (lf 139650795946142) (lf 139650795946142))) (node (node (lf 5704491029) (lf 102762974726248130400518164) (lf 3506467) (lf 5704491029)) (node (lf 6644080675) (lf 9298167940976811278492) (lf 3211625) (lf 6644080675)) (node (lf 3959840803) (lf 7315742763) (lf 3959840803) (lf 3959840803)) (node (lf 125908377182341) (lf 16980599019) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 1261056276323024916) (lf 1777753) (lf 3440955) (lf 1261056276323024916)) (node (lf 843815) (lf 12986944727638820388896) (lf 3416479) (lf 843815)) (node (lf 1396180759026647062) (lf 16980484325) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 876621) (lf 140754468946140) (lf 876621) (lf 876621))))))
set_option maxRecDepth 524288 in
private def p1682644 : Prog := (q (q (ReplayFast.packedGroup 6 0x15320fec35505220f3209ec3db080e062409e8363005e139c1c6410b88b61132027c1fd0a4613bc027802b01b7019c053404f8796105c20e80db08e211dc2ae847308be113c242850d0a66153c0ce8159012e0f141ed840708120b8c29d80d105060b9c17281c702a60544017843f08da114c027818906c6047406e800900c6090405080b304ed013e044804f00e201fa06dc4170a9e06740ac85b7083a0f141ed85a702f601bc03980f901fa14cc278853b01a20a0c0e38153021604240f4854709b6036c030852b0106073c226845b03e913c624284890a0e11842038409070a0b8c27884f308020ecc13b44f385060dfc2a3854301b609ec29581e500460d3c2fd44f1883a14e413b83b707920d0a272c1eb0682132e1db8274897f06c41e281590b4e136c0bd41fd83fa14cc25f851f0a4a017c0c880c7033a0714244844b0b7e0a4429644bf879613ba0fec53303fa148a1c9c1eb03f507f628e819d02b2017c06385cb090a121c244855d0962112c2db85bf09e212fc2a4852d06aa07f414184cb0a7907f60f5808300fe007400f802100de07f426d8591039605ec119839304b512fe02f80c7033a172c244844b0b7e0564242855d0b6e121c258841d082e14ac27282830a7212fc29f44e580be020c03f801f004213cc15d84db09ca05ea279c53f09b612e2278c3cd09de15241aa852c89df0ffc275c40307be0f841c1c383040d136e07e84da89cb0e4c2f444db81f616a2221c44b0bad07a622181e88997106c2a884bf878a169c0bd806f01f2036a25cc3c502f512961d98268893b04842718206893705a40b380088267126c2fa8133044209b224dc223043e09b2049c2a507da024c24ac167031d120e1d9826a81270fb4004809302d2063a049c093001110ae241842a88ab120c22a4201897e0802017c4bf005d00062728000892313cc24a447d89f2168a210c4f9084110de27c8436886713dc21940e38922038a009c491002511a62488468887313d421c446189ea126a222c4ff0889117e27f847c853b132c14e404389d6010a22ec4eb09b5116e275849c887b142421e43af89e20eba222c4ef075d0a7625c829c8403129410040e388c2038a220c45f01c510f622d80e2887311740714043888a010a017c441005d10ce21c802e884f10f401740138866004a000c427000110ae215800085030f042e240c98502032206dc29101b516560b185948b4f05642d3409f813e16ca2c1c5d307e90c1e1778306887f10fc01744bb85d208042c184ba8843108400045fb839a07d223dc50908f5163e024858e8adb14242b645f98242062a271c3eb0315127e100838d093e13e427145f785460a7c20945f584460894099445188a20fd22f6c5ed04a90e3e1c78410872f14241cb45f387a20fd22f8c1eb04f510fe272843e8bdf0a8c152818c8bdb0ea4125832885430a8414f827485c3080c17045eb87ea0e9412a45e9873e09622f3c06f05c609da2f2c50107e1178e1e884088a970f1c2a545e187ae0afc1fa44a7894e08022d2c3990b49177e0b0816e8bbb02042dc81c88bb709ac2ecc3b902dd175e26382fe8bab0efc15c82588ba70e9412c45a980e601c421244518b520962225c4f5089510d621a8450887710ec017446786aa0f32217c42f08cd119627a84648ba303dc0b740c980be03222e7c119091f071c24784648b9b0f742a745cb83221722250c4a10401172606381c48b8f0a0c068807e8b8b0ca41d4825a89470a040e682568193032425145c3852e17061ab83cc8b7f0a14251c023010510a61008429094516f60168136835b03f40d6817a8b770ecc0ea828b04cd113e265844e8b73123c22540db86aa036a2dbc3c701fe05ea2dac0ff069a04522d9c055054a02522d8c3b304ce0f7c1f081dd83ba081a2d7c1a7038516b62ae84fa85530f441f940db83d616441db834481af035c01880da807700f401d81c6816f02dc15482f4830b0f6c0c245ab87420e9c20445a98a0212ce27a84b28b4f0f140d8817c8b4b0e9c1fa427d83d609f22d1c49f0401168620b83fe8b3f06e40dd80368b3b10642cdc2ef0825165e090818e85b70b6c11c8268815f06340c780af0b2d1666090812e8b2f051c01b459581e205ba2c9c0f706fe0cb222bc4ff08ad16460f582788b1f050c05780368b1b12dc04d8459886a1162267c4ff099d11ae27c846a89a313d4268458b86a60f322c4c5070985161e1bf83fc88df11bc28484468b0b00bc100843b0b0713e424f4581839609aa2bfc48503890b4616882688afb087c201457b87fa0ffc164c37b0591132626584c88af308e413c44d989ea136223cc43508f1141e28485068aef0f8c1dd40b38166016403a45758a1a11ce27a8472847708ec1dd457381a2071a2b8c23904e913b61d783f509da142427d456f85860fd22b6c4ed075d15ae035816e8887125c216c02f085a110a2b4c2bf05f912d606881c4886310c425a456781a2158a2b2c5610389158e0e283f50ac3121c27ec4ff09f9135e28484d68abf12142aec50908dd156e0728320891f13d42444425800200bc21084f90875108e000842508450b5e21a848e85930b2416b82068ab301bc0be44b189fe12c22abc0010402108c27984a085c3081417045558122063a1cbc46f02f9097e07f8335075605ea12bc257072e097a2a9c1d704cd) (q (ReplayFast.packedGroup 6 0x6fe2f782068033099c00c826883030a0c142852882ab07942bc414d8516154a0a4c5350a3e0b64165820682830e741d081ff0842047c071412b847a0022080c3110879039e0738100820706742de40f381ee177a074c4cb068d029e07f8178813f056424d404b8b5e15841544047855a0c12012c41d05aa0ffa002c0f10bbe016c0b38121025604b4046831d0096199c1bc8155008e03a407c814f0436001401280f3029a195c1b7853306da191412d852a811b04840b380a7011a027c2fc83b10755029e090812b0725027e0258381029a048409581bf0b1e053c0cd836f0446029c299803100b6198c04f83070a75027e15c8180811b0504081404b825604840028025040e125404680f3093a066c18f814d03c6059c078812d01d205540a485df0ca6040c0a780470096163c07c809f06860db43224343860e0db429d852b01a2008c1a141818ae60a0c1ba848682f306041d0817882ab04b4074814102a9096e0118285039a045c23184b1099e096a333c005004a048409580f30a850eae07880e8872703c40964381800a00941bc837b0a9905ee1d5839d02f50de6090812b037d0db61488392837f03c409a414d82ce1992095c005004a00b4095849c81e703cc09a8379070104ae0908005004a059c0168029040e167c18f849507d602d40df8149029a04ac1b6466581e215aa1c0c381040d198e0a181be8cc3150c1a585468ca7059c0a481be8c8b150c1a7852a8c77075416c826680d30764034826a8b2f105c1ee84b987fa088c1ff449b836212e2012c09107da126c2cb4015802a0092067c0cf004202021bac4b109fa0dd224ac3eb0929138e1f6809103190da61b484e28a8b069c2a2460d896a18ec24244138336067420983e90a45136618683c501fe0d2c19b84dd09b211e428685718b5616da247c08108de06021a1c48f022d000e11c85710c6a02ec1fb800300e9035607c8342806700cc06a45e1877e194a249c3a90925096e1e0825a86eb0efc1ba425f878e097a1fcc3bf07f112760b3849c832b06542f0460987aa1822192c3bd06490e0e0b2860c86f70dec1c145ad814e0284015808f00111606010801f0c890e4623c83ae8217042c04042e180b61602153c123031d09ce1eb819d0b5909c61b783c2845f12240e340d5872207b41178309060a035417041fb84e609c40fd40bd817a0a9c17a422b8456034c17f465f811e029232ec51900ce19722f5c3dd0826103c1bec14d06fa0e421fcc4b109fa17aa1fbc26b04d208740f043c387f20e541fb41a9878606a41c584068cbb002403185188cb70f8c2524451877e114232cc54d082e153a32bc21f03c519561348065001106d61e281b508760b9c204465387e21404268832b049613b2328c0d10ca116b60ac81930b6e16b41fa44a582c20632144c23905120b3c252465180460a1c0414149828e052407445fd87ce17f21bac5d307e10c961e9837107e5096e12d83a906490ad6187837485630ad4158464f84720a34134442581fa03ec212464d817601d2325c0750172104a1a0c34102dd0c0e31a830304d11926068864785060ae417e46458c2e10ea2c4c4090b120bf2321c239051a186c2bc8635017609a4320c29f05e90b4603582d08c7f106c1e6463d80ba018421045d980d6176416842b187aa0fd210bc3f507e6085c15884a08887110c041463b8a0e178a31cc1c50b72020231bc2a9034e159231ac27904ea02ec02980748c6708e4133463186360eea317c3a906550eb61d6839f09b518b614a84668c570b14314c37b040d189e032806d001118962db855f8abe071a311c417082118861ff83fd058a0dda30fc2cf083a0ffa1bec36507f90dde1bb837c8c3b0ee4134461b851a15c2249c39f046e0cdc210849303cd17e60b385f8886f05a4047818c81530a3c177827504f60ecc120859b017201d2013c099013602a40138437087518660568074894b099c134801903c1120e241821d0949185e0ad815d0841185622584c6868303ac089414b868a0d040a581008c270a3c1e6461180be031c2df4609877e08d4159860907e90c1e20d828f060d181e28d80670c0d183e20d85c28c1b018c0b7460b86c215b22eac2830ba9159e1df82b90acd182628084b304a9181e28d860580c6002206fc0df022913c609d849e89c30d8c27841ad82b206b20d7c15900e606ba1bac4a10622108a0e1c1510352070a100c37504021382301c389080d18060a980cd0391030e0618073010117fe2eb851681c315b407081888bd30c442f445fd847e0eea26dc17b09b605f22fdc319001117d600f80ef023106be0d7817c86fb0df410341b7833610420dac1b7036a10ea2f4c0ed064d175e03185c780ce00222e2c021019a020a2dec191019607122d9c0f10b7a081a1bfc2af05f9082e105820904ad09661bf854284230964108825a8b4716dc09e419f8182067c0e2403587b60b9c01a4343870a0d0a0d9c5a708de171a01ac1b3081100c601a803102a915260d085ca85030a1414041ab835206ac21340c980be0aec06484490962128a29ec0d1018e145a284c4b104ad13fe18b8353065913e615782b7094d13d61e380ff069613d227bc0ff09eb0c3419b44f385221702140c34f039a0a0208ec02f087e11b4229811d09e302240c444ef85ca0b9c2c244e78042033c041404f809e) (ReplayFast.packedGroup 6 0x64c291858905ce0efc05a801f02c2054c0a8803f0a3a150c00280f701a61742005c00b0a9902c60688283098613342ae850705ae10d42b98079002500d60d7857500690126141848509120124225807881570f0412a401382a60544009407980c20d5a024c5070aba136c00983a702ba056c20384230711007e141824b01a20bfc1a381c7090a121c24482d70aba141c267844b08ca0124030807900260084115801f019d0126244844b090e12c4242850701a20a0c02c81f2807f10b425683bf05720f441a382ff007e16141168371039a12541f8403f877e0dcc10685e48017002c29d40398576017c0d080d10506172c01f8031891a13240688283018a0d42009c4db08fa0e9c0da400b834e0a0c00582ad006200e4009804900b60162044c5d70661016606884e702a6112c117404983060fbc02780d900b202c40558112807b11ec15782b70576018402e824904a613e4250842308aa057c04480e08063002c1568283007a004c07e83db03060fbc02780d7013a018c0338109090a141c097804900620362084c0d707b603440e3814f025e144421a84790106042404f412f88120b8c08983e107be0dec2d980088227100412d837a81fb002c156803d0026060c06883ef009e05640d9807300e20164037840106de09641bd823f01fa05442af81ac81fb0f041ed82af056e0aec2c2843f061e114c04480fd0a16133c2228247065503f61ed840708120d8c1c382e30312151c13e847f0a56112c3284013855a148c1f1816108020cc4009800502de034e1c185c6807b002c01dc05b04a6092402e8061055e0adc15683ef0076060c027803d00b3035c1da83b307c205bc17a837b08060f2c2ca80f504ee002402c8044807b05641ed840104b212fc15a839080770ab429183e302c210040b7801387c60cc4093855506f5002e06882830026148c1ed858905ca002c01e803f007604ec069403f8912123422584c90726020a01ec28301a200840a981c7090a121c244848d05ae141c267844b08ca132404082ff0456007e11481128017004c29180d1050600f400f84c3099a13142ae84350962020c12b800b097d007e14180d105fe004c01e852301a200fc14183db0b120b9c06881c702a210fc229854905ca0a0c0ac81b300e20224020801f0106111c2ae847b0a0e168a01ec52301a20a0c1ed858905ce018407e84c30aba141c01e840681fb0a0c06882ff00ba0184291803f07b61624020c0d1038e053c2a482e705ca05440d5843f0876114c044849102b20b9c1ed847d084a108c238847508e6117c22e850d027a06240d483130236089c0f383370696150c12c80f7025d00fe14183db0b120b9c242848d0aba141c264840706a2018401ec09f027e03f2009c0d1050600fc0bc80c50026010401e84428277185404140c585ce03142c484c5023312c417e4013807e05e40c180d10506004c26184cd098a157428384350962020c12b82fd0275004e068828305fe0d4425a80d105060fbc0a88119087e10ec2408199002610b42568283072a08b404180c9089a150c12c842f09fe16d42a3413b8016101c09d80fc82330a0c1f78151085a10fc21d84ad0902066407b8543019208b4009c20b0412083c25784b7002604621a8c28305fe0d1c24284870912141c258844b03e505e6141824b02a605e2125c0d105ce0314039858909860e9c1cb417983060344030805f07de054421f843b090206640e284850233157423e403f81a20a0c0e38485090e122424682d70aba141c25884cf089611942648347018a0bfc0bc822b045200fc0418081022701740308119022603fc07d81730c7a108c26f84a106a20f641e0830f080e0ebc1ad824b065505e614182ff068e05e40f9c2830106095c10581f282f3018403c80fd88fa10ea03cc0fd022601e40bc447d8c2e136a1cac42d095a008c11641f383e611f217ec3950ba509561a782fc841b0824106825488fb08b425584a908fa10cc1ec86028027007c009449b87c60ffa1c7c2c3071d0e261c484a086af007c041432d87fe12e4196433185761472196c5ef05b9076e1ab8331065a076c2fd42f581620bd224ac50104ab1344259862f04a9031617380c481a7034c0e3804105fd10f62d285b683af193c13581d703da186c13c80bb0c81109e2f38408884313ec1fa4095831602540c743ab8aba06342f380a682cf0c740b385768743032c0cb81c487030e3424f84e9045210b215fc55d0a0e05f42f385e2816b032c15f8380812b02d404a436d87b6027c2ba840882d305a404782a7040d03e6078859881d303bc1b640bd8a0e15740f585f100de05e40be80f9074e16ac20382e3070a03a205bc5f10b2202dc1dc80bc872700fc17f438f877e0e060cb85650be5005e00b81e086ff05842bb437981ea05ba1b6c1d3065106362ae85070ae1006e1fb801b04d502f605e818c868f0b941bf41a9880e06a41c384ee8357109c0d58151038d0bf60e684cf096217b425140c5818a0bf216dc06b05b508561f283e7040d009e1f2838e801f08540078026868706742914305883614ea145c3dd0c4502b61e2854a814b0f7420c840e808b028405280ad008a0362137c239051618ea12dc23f055507a60ec826e806f07a40fa4033806600da10dc3bb03ff0f9410340038472000c13c41e38c9a09d20a6c2390299))) (q (ReplayFast.packedGroup 6 0x1c41cc815b0b4a160410b82bd05f20bec041842309de00340a98042807b00f400980af01820d540f580628183004c0578291018103161d5857e813b0eac242401987a214dc29c83bd034e0eac21040138032004c0578405013a190c0f680b186a60c5c2c9409d851a107416785b107fd00660d38013018a02742918645015e0a3411c82db016214a428985bd090a0f1400c40b1851a0b6c29e8239004614ec28e8287032216f431c848900de0554058409d880a02bc146823906fe033404e801a819b08e40b0816f0c86189c0b381ec818b004c147841d015e08e414482cf0afa099a05ec3cb04d102860b0856a802f0acc11a84508027153400980af002e1014050864303da107c2c540a1851a02ba031c2930472186c1818612802702bc00b80a10a46068414983d100c60d4c18b8013090a152428e80f70bb1004e1e2801280c7151c0f680ff017a018a050c0af002e02840cb80cc81430a4c0628353062e058407b80f3065e098413280a10775031614980c18a8e069c11c80c50756031c2bf40bd85c6186a00bc0170a9902c614380230896118432882e103e90066283855d07b6109c2d340178a8602f40c98523032e02bc11c828d02c2033400b806b0181005e00181e5051a08e4289853d0a2e008c1a78287019e053c05882ad0c9e18cc00c80d302da048400b40b180460d3c14380cf02a605441e281a707a2092c2c4843b05c609dc0378081088e11342ae845b016211f2069c0190ca9033e1e281a70ae6121424482bf089611940408173022d033611c828d0189030600d856a817b14ac05e80af00460d3c14682390182069c1e2853b050e034430685e70c710306146823901820316168851c81830ef41e880c7034e0f1431b81c506e60dc424284870912141c15f84fd08ca101c0ad815d056213c425385f5085502f6057833303da000e1468002816307440fa40af878a00060008532802f005c0f0821f026102861d983eb07da0774133409f85b20b2c01f409d81ca189a046c3c50001022e090809480c70f14031408988d6050203bc3c50179018e0d8836c809700142d6403182c6199200bc221002d00960a280e6803b0a5c233401186ce0c82000c0010022107401285c30022000420e8025052e119c33080310a4606841ed8001083a0a5c23381ef0a860f042a3830d02b203fc2db847108ea133c222842f08ba03a4119849309ee03b42f481e504f20ca408a836f04ea072c00e8403060207ea018c41d009500960008011006214ac20e80770a46018c28e82d5004a100c1f0837680ef0f8c3104031806214aa025c3e307fe0ff425c862a8063150c0008011083a073402580310a46064403b407d87fe18ac1fe404b839a000420e80310a46012c03bc51d05aa13ac012404b834e031c02f8611088e1124225855d0962133c244809f050204140e04031850a0f8c02583ff0a3a0ab402f80310c21018e30885b90a91013e147858a80970b5424d404981ea177a020c47900de029a008c54d00820004008803d8326065c291802980521472008c3bf066600040d3803d009200441b780f709fd004628e81a707a20fcc00880290a4501260d3803d0a3a0f441df80010a86012c1b983710052148c008804907ea121415981c30c02067c2c2402982c20014014404b834e0f441df83f30c6e012c27d8501018203340a8855d0a0e1344216843b08fa101c27481d301de0e341b0832a809305641e8855d08f6141c0d68187080e178c14c849e808315342a38001034e00f428e80410326148c0b0808d0053175c014404181fe069c1e883bf00020bdc02081c3038a1804060842d092e1304024804f09f60aa41fa82c10b0a0d6c1ae84070a22143c23c845d04be0cec028c34d03cd013e174818c80930efc159823507ea13ec2ae80a700fa01dc228404187a20efc24284870aba141c0c684fd014e101c1fa8073070e0b0415984ba8053177c07a8009011e010432f80a1005a00a405783ed007d010616382d3007f05a41f58206807b031c1c7403b8ac200e61df81970add00d615983f4803f0a6c11b808a80271574283809f01aa101a008c4fb0022157407d809e802305640c983d109f614142ae847b0a0e0b5c2d381ad035e06140c385e3080e1804028836305320472000c0010a75002e1b8832680030a0c06881a7001603ac024852307b600e4008816f02ae00d40098485091212342ae847b0a0e112c26485a7035a027c2db840700f20d1c03880fb020e020c00082ff0492094c305803c800300041c0845309c1004e14180d1034e007c0248523001610141218573021a04140a9809f06da123c058847700e2113c00980790076010417f40118092148c00f828301a2069c01f800b0486016c00882ad009e035c04e806300ce042424284890aba112c04f8107010501260d3800b01d605840b7805b002203ac0b0816f0662001404440318a12112200fc03f0a99004e068828301620d1c02c8011056e01242b9810d020a020c237809e80230a0c02c80d1003e00c40418573088e11242ae85070962004c0088256807f002c14180d105720f4407581a70ace16240c982e50a4605840b7805b003e020c22384490896141c2588375098e101c12b82ff06b60c8c1048200803f0a0c02c810d006215ca005c4050486002c0d380b105060ae406883d10ace) (q (ReplayFast.packedGroup 6 0x148c1eb80358076071200fc51d003e105c00f80010b9a0ffc1fe82cd06f500ce2e68586805f10642cb807c803f153428e802f0a760a0c00f402f8486005c291841b015200cc0f2861306920bbc14783bf0a8600d40fe833f0a56103c01181cd076600bc13b830700de02fc142810b03e900d61ac854703f2011c13940338836183c02781ec802f0fa400b841b0c260a3c17780a9037606e4207833f006500be1698214803f002c00080d10572159c0e283a707360f542428487091a157402284c902fa12f4324807305d9002e005801f0002196200fc001003e0674293800b0aa217340cd8243006a058432d832d012212e401783fc806b000400f819d0a4e002c2a885cd033605841ff84b907fa0b14017c369040d008620b8020805b0c841dd402188220ffc2fb84b907fa0d94103401f833a066c005801f00021534291816103161964145859707fe0dac0df401f87ba0fa4292400b8686000401e800a801f019c1bc400b8016003c0cb851c801f066c2fc84370b8e177c07a8008801700040cd800b017e031c068800f07d20fac1f6853f0a42081c00282d3005a012c05180550b8d003e0b0818b001e14fc29085f90246138c21b820700120b4c01680da801f17e40b080170a2e17fc21b83790011002e0cd800b003e121c00781390391007e02f801e801f002c02f819b003e121c00781c8803f0b0c22b84fd013200e404283cf0949003e0d2818300160b0c02f83bf02a610fc22980210a0a140422c84b30132026c00f800f04b9008616183bf006a00e41e18021074a0f4c10082130432163412e400b834606940058283005300a429d4021806a0c942c282c106e60f0a00bc41b0b35002e0058001033600841df802f0a0a140416b84350966072403f808300f205d40b8810d0b5200fc1d183a9062a005c1088584807f058421c811b031600f61f4854e805f002c010803d085a125c1df8035005e072424284870912135c258844b00fe020c03c85bf02ee05d40b885a903ce010c06e832507a600fc18a865d07e603ac087836f09fe0cdc303402f806a10b424b83bf029e00bc03f84470892135c2588043064a0f4c1f9836f01f2197407b84ff0c0e03fc1e38040805f053c01a842d092e060c1df817702ea05c401784470892135c258804100871614160858280830c941e983f306de0d741ad80f90cba03dc27f86070676014419a402f806a10b424b802f08da0efc04180790b7e04340f385a9007e047c2c282c107ea0e8c17e8431088100fe06e832507a60c5432e83f301ee0dbc1ad835f09fe038c30384dd067500f6010802f08da060c1df803d09f6141428082d7086a134403f808300f205d40b885a9008207240868111020217a41b8811e807b00d403b8062804317142dc860080170694000805b00c201740c1802100160a0c1268245049e00f428285010a0613440208425005e10ec31e803f08da185c03880ed011100fe02d806100ba10940208183087e00bc21d863d097a114c236861700e20c44175808707360a7421d83bf0c7a16140768371065500f61df803507ea0f0c1e980430b09002e010800100c201740c1806909f61414280850305ae13440e4843f005e10ec229846d010e002c16084250c2e18f4038843502ee00f4044400b886a10cc254843f097a10ec264846900c201741df803f084a185c31e800b05fe191c1168023010205dc17683d5046a182427681f101bd002e21a843b0c7a018430b805d084a00bc236843f097a016c1df807107360e741cf817700820bac04080ed053a0444005858480e3016c0c18041062203b4071811f07a60dc42f0403f8876018402e805b077e0acc128824900820ad403886170ada05dc040810d022200fa034c05b00d201de1608043078501a6010806880e30f4c2c24069806a016c031c041064a1612010c06100ba016c1df8601090a121c2ae84fd006a008403d824d07ea16941e1839b07a6010c0bf80fb0aad010e1b980408043016c300848908ca054c010816100861772022c4fd006a0efc1fa83c307f20f4c1098428808705d41a0404182c217442a14035877e0f5401a403f856a0ca201ec10d0101004e1f582a6801b0c6431340018026000405784050c8607ac14a8239001a00f4279814d03ae05b41fd806503b500f600080af00260a54202864303d6079411c81a70a8601042a34001801a004c14b841d08ce000414b82cf0c3e0ecc1ef83e1004b099c00cc1d5040d00362a6803d0026101400680250032064c0cb85230026101432181eb03ca08e4148804300d609bc034864f0596001401f80088087146428d81a70083136427a82e309ba010413b4025883e13ca00cc013080a0a4401e800d0c8607ac11c8025080a004c148803d001a190c0f580ad047201ac32782ad003203440d381c50c1a121424382e30aba13f413b85a50ab1009629e80250a36069c0624025880a009429b85450a8202741d040258a7a0ef40d381c5016a12141d58538801b10140098291007a00340c981970a460584000835503d6010c02283b7076609041a280b700ea009405c818a808b07ac2c882750c6a02cc05d86410089010e0468514800310140568000801b004c148803d07a2023429780d1034e0f140e2860d090a121c244848b05c60b9c2ae850709fa112c03b84070a620e2c1c380a70b6e) (ReplayFast.packedGroup 6 0x1d801f000e00040b18165077200240368003000a0a341e6826b00fe077c02540058002058c0b2800900da002c00283cb0c39000611c800107760f94006800f0022081c1468482802301940368009042a03c41f485230006002c03080370b76089409b80d1029e0172006c001001e0034008821f005100460ff823907750036000800f04460032007c3e7047500360038001001601cc018800f0256086a003c417002900060018001001a004c003802d00661654008400780260edc001800b0ba216540b7803f01ea080c10280090c9e0a340038072802700341db83b10006090c005806500d6189c0788319063e0054009806100b600640f280d10a46067404380ff010615fa00ac02d059200d2006c0030016105c002800d00ca189c009c28d076e018401b802505e2004c059801c801b0edc05e4003801600bc1f7800d000a000c07b804504c60142001c0150016003401783ef000a016428e803105960b640208207004e00840b28161051a000c004801b0056014a00ac02f07de002c006800500b2025c2a183bd002e148c00c828d00350036017800b00aa00e4291816100920fa4006804d0256002431383bb007a034c011826d061609fc1e580eb0396191400a8543077a0ca200ac0cb09aa134c16b84c9008600542b44039809e00e41dc8046807300bc005803900a9013e02a802f0016058c01cc0290072013a02ac05500621472026c163009901560208047851a034a020c3b90256189c1bc403d852a034c095862703d100be01784170a9900be000807b0a99000e1da8051079a0164001805f008e0bcc03b401b82da03d4078812b0035002e00f800b0a66010401e830500aa0f34025830500aa0f34033806f047207e40fb807104ee00bc0314041803e0c14005853300aa0164028804102c20124026862702560fda020c01f060a002c2998055079a019c03780470082017c03782390bfa10540108277017206f403a8147028601940998206809b0fa4026403d80d2007c03783050b8200f401b807904f60ecc02b864a80bf0ed403e805e80a7051c0a1812c807b01442e8803700bd00ee00585328033012401180090242024c0398223044a04d2002c00100320014291803b0cb2147401e804f810a150a01ec0050a460ab40c9819d02060204243805309fa09c201dc019000a148c035803107060f2c2ed800903be000415680d10a8619640c983d7077a06742b1400582c2177c02483e90c4e04840498004803303d407880f702da05ac1e5803d059604ac0048007813e148c00381930a99001e13583f7003203440ac819d038a12142ae85b70076001a01ec009047a09ac1fb821d00e6081415183bb007a013a043c19303220522042c3bd002d020e1e3855d09ae0ce419b8385036e05ea040c485090e157427e843c80ff0764036826a80fb011c207406780aa08e4033407b8b9a15ea02fc3b902ca017a03cc06f00d209d203bc1bd0821019e0378274809f013c1504043832e172201cc239004200e403340078086001a039c2f705bd01c6184853a80df0bbc29d4069851e14ea02ac2930a7501260368048800f013c02a800700bd019e2fe81dc809b013411d8005800e04840028094808b00e4022832e80c70a541354061851a017e0f1827880bb05640ce8624804300842a3401186660042013c0270a8d016e199866080b318b42a340558296151a029c4ff0a8d01462c58546809f07ac2a3404d863a151a025c33306b1011e19f8546808b0d4c2a3404386aa151a020c33d0a8d00fe199855a807b0ccc190403b8636151a01cc3170a8d00de19981ec806b0f742d0402f80a61862012c3b7063e0092016c3dd07f900a61468632804701942ef402187ca18c200ec3e7055500360b080f701e6003405080650c4e08ec045400d801a03ca00bc19d032a15841d0401585c6104a005c01f0016005c00e852303221472005c0170002002c2e6841707fe165c1218015082e07f401782dd053e17aa00ac0010016173401080170486058420b83fd07fe165c01780d705ba0a940c7859f0252049c09282310bbe00540264017801600042e6841707fe0b341fe85970c51004e11f82f104ed002e2a6801d0326148c00e81970a3a058400583e9001e005c0b0800f000a0a441f485d7001203cc21b80130792103420584e4802f001427981fd0012004e002808f0482004c016400b803a065c1218017030200a428e8161000a003c30280f30c8a14ac2a182b901a2002c0118035039a016c0b780eb0156173c22484630932054c0a880c30b6a00da01ac2b901a2002c02c85bf088e11242ae84b10baa095c0e783ac803b007400fc0010a9d007601a801d003e017c063800b000200e4141803b007a19640fe403d807a14ac06480b10a8500e600e853a806b007401a82830a7500d6000801f0072173420b85eb05e200d201cc00b018e017c01c403d8016031c02f8181007300ec2a6403587fa12e4314401d803e031c005841b007a09fc142863f0072007417780a900860cfc296840f079e00d201cc001007e007c063800b0486153400b8038807b00f4020804388360bbc0548613067e0292020c001007a00fe2e6841b05de16741be80a4807b1534005801f018e017c01dc2c3038a00d408c84868073))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1682644 : (runProg 5 (evenMask 217) (s1682644,get4 s1682644 0) p1682644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h27 h43 h56 h60 h64 h90 h92 h94 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u86 := (R (R (R Z4013 u22 22) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u107 := (R (R (R Z4143 u43 43) u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u12 := (R (R (R Z3956 u56 56) u76 76) u120 120)
  have u20 := (R (R (R Z3995 u56 56) u84 84) u120 120)
  have u32 := (R (R (R Z4075 u56 56) u96 96) u120 120)
  have good : Claims4 f s1682644 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z3209 u94 94) u122 122),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R (R u12 Z571 12) u28 28),Z2234,Z3602,(R (R u12 Z571 12) u28 28)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2463,Z3876,(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R (R u27 Z1366 27) u28 28),(R u86 Z2798 86),(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),(R u101 Z1938 101),Z3319,(R u20 (R u12 Z158 12) 20)⟩,⟨(R Z701 u94 94),(R u101 Z2307 101),Z3665,(R Z701 u94 94)⟩,⟨(R u86 Z1054 86),(R Z2537 u97 97),Z3979,(R u86 Z1054 86)⟩,⟨(R u32 Z1557 32),(R u57 Z2922 57),(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨(R u7 Z344 7),(R u121 (R u107 Z2106 107) 121),Z3388,(R u7 Z344 7)⟩,⟨(R u32 (R u12 Z764 12) 32),Z2346,Z3757,(R u32 (R u12 Z764 12) 32)⟩,⟨(R u71 Z1161 71),(R Z2641 u123 123),Z4153,(R u71 Z1161 71)⟩,⟨(R u32 (R Z1627 u28 28) 32),(R u57 Z2954 57),(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩⟩,⟨⟨(R u12 Z455 12),Z2152,Z3486,(R u12 Z455 12)⟩,⟨(R u1 Z830 1),Z2380,Z3816,(R u1 Z830 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u37 Z2712 37),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z1761 u97 97),(R u121 Z3137 121),(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u37 Z1906 37),(R Z3234 u64 64),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z621 u5 5),(R u107 Z2250 107),Z3616,(R Z621 u5 5)⟩,⟨(R u20 Z976 20),Z2486,Z3881,(R u20 Z976 20)⟩,⟨Z1473,Z2821,Z1473,Z1473⟩⟩,⟨⟨(R u86 Z287 86),Z2026,Z3324,(R u86 Z287 86)⟩,⟨(R u7 Z719 7),(R u101 Z2317 101),Z3689,(R u7 Z719 7)⟩,⟨(R u86 Z1112 86),Z2565,Z4107,(R u86 Z1112 86)⟩,⟨(R u32 Z1562 32),(R u57 Z2926 57),(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨(R u71 Z368 71),Z2124,Z3433,(R u71 Z368 71)⟩,⟨(R u12 Z771 12),Z2361,Z3762,(R u12 Z771 12)⟩,⟨(R u71 Z1172 71),Z2647,Z4160,(R u71 Z1172 71)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u124 (R u92 Z3096 92) 124),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩⟩,⟨⟨Z484,(R Z2166 u122 122),Z3515,Z484⟩,⟨Z859,(R (R Z2404 u39 39) u43 43),Z3825,Z859⟩,⟨(R u121 Z1280 121),(R u101 Z2736 101),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u121 Z3144 121),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1910 37),(R Z3259 u123 123),(R u1 Z45 1)⟩,⟨Z635,(R u124 (R u107 Z2257 107) 124),Z3620,Z635⟩,⟨(R u20 Z989 20),(R u57 Z2497 57),Z3886,(R u20 Z989 20)⟩,⟨(R u32 Z1503 32),(R (R Z2855 u103 103) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z2058 u103 103) u120 120),Z3337,(R u71 Z320 71)⟩,⟨(R u71 Z740 71),Z2332,Z3708,(R u71 Z740 71)⟩,⟨(R u86 Z1125 86),(R Z2593 u122 122),Z4135,(R u86 Z1125 86)⟩,⟨(R u27 Z1566 27),(R u121 Z2939 121),(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩,⟨⟨(R u1 Z398 1),Z2135,Z3439,(R u1 Z398 1)⟩,⟨(R u32 (R u12 Z777 12) 32),Z2368,Z3778,(R u32 (R u12 Z777 12) 32)⟩,⟨(R u32 (R u20 Z1187 20) 32),(R (R Z2668 u56 56) u60 60),Z4167,(R u32 (R u20 Z1187 20) 32)⟩,⟨Z1728,(R u57 Z3106 57),Z1728,Z1728⟩⟩,⟨⟨(R u27 (R u12 Z496 12) 27),(R u107 Z2203 107),Z3574,(R u27 (R u12 Z496 12) 27)⟩,⟨(R u90 (R u86 Z895 86) 90),(R u107 Z2420 107),Z3841,(R u90 (R u86 Z895 86) 90)⟩,⟨(R u27 Z1353 27),Z2758,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z1830,(R Z3179 u64 64),Z1830,Z1830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u37 Z1915 37),Z3293,(R u65 Z70 65)⟩,⟨Z675,(R u37 Z2291 37),Z3653,Z675⟩,⟨(R (R u20 Z996 20) u28 28),(R u121 Z2523 121),Z3974,(R (R u20 Z996 20) u28 28)⟩,⟨(R (R Z1525 u22 22) u26 26),(R u57 Z2918 57),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩⟩,⟨⟨Z334,(R u121 (R u107 Z2093 107) 121),Z3382,Z334⟩,⟨(R u71 Z748 71),Z2341,Z3739,(R u71 Z748 71)⟩,⟨(R u7 Z1137 7),Z2619,Z4148,(R u7 Z1137 7)⟩,⟨Z1594,(R u121 Z2944 121),Z1594,Z1594⟩⟩,⟨⟨(R u65 Z424 65),Z2140,Z3458,(R u65 Z424 65)⟩,⟨(R (R Z809 u76 76) u96 96),Z2373,Z3787,(R (R Z809 u76 76) u96 96)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2696 u84 84) u120 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1753,(R u57 Z3116 57),Z1753,Z1753⟩⟩,⟨⟨(R u12 Z548 12),(R (R u107 Z2220 107) u123 123),Z3579,(R u12 Z548 12)⟩,⟨Z917,Z2436,Z3868,Z917⟩,⟨(R (R u27 Z1362 27) u28 28),(R u86 Z2786 86),(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨Z1850,(R Z3184 u64 64),Z1850,Z1850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1892 101),(R (R Z3210 u94 94) u122 122),(R u65 Z21 65)⟩,⟨(R (R u12 Z572 12) u28 28),(R u12 Z2236 12),Z3613,(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2464,Z3878,(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1447,(R u86 Z2799 86),Z1447,Z1447⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),(R u101 Z1939 101),Z3321,(R u20 (R u12 Z161 12) 20)⟩,⟨(R Z702 u94 94),(R u101 Z2310 101),Z3666,(R Z702 u94 94)⟩,⟨(R u86 Z1058 86),Z2560,(R (R Z4061 u56 56) u120 120),(R u86 Z1058 86)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R u57 Z2923 57),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩⟩,⟨⟨Z360,Z2117,Z3390,Z360⟩,⟨(R u12 Z765 12),Z2348,Z3758,(R u12 Z765 12)⟩,⟨(R u71 Z1163 71),(R Z2642 u123 123),(R (R Z4154 u56 56) u120 120),(R u71 Z1163 71)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u57 Z3010 57),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u90 Z472 90),Z2154,Z3509,(R u90 Z472 90)⟩,⟨Z833,Z2382,Z3820,Z833⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u37 Z2716 37),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z1763 u97 97),(R u121 Z3138 121),(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1907 37),Z3246,(R u1 Z39 1)⟩,⟨(R Z625 u5 5),(R u107 Z2251 107),Z3617,(R Z625 u5 5)⟩,⟨(R u20 Z977 20),Z2488,Z3882,(R u20 Z977 20)⟩,⟨(R Z1495 u94 94),Z2824,(R Z1495 u94 94),(R Z1495 u94 94)⟩⟩,⟨⟨(R u86 Z290 86),Z2029,Z3327,(R u86 Z290 86)⟩,⟨(R u71 Z733 71),Z2325,Z3690,(R u71 Z733 71)⟩,⟨(R u86 Z1121 86),Z2566,(R (R Z4110 u56 56) u120 120),(R u86 Z1121 86)⟩,⟨(R u32 Z1563 32),(R u57 Z2927 57),(R u32 Z1563 32),(R u32 Z1563 32)⟩⟩,⟨⟨(R u71 Z370 71),Z2126,Z3434,(R u71 Z370 71)⟩,⟨(R u32 Z774 32),Z2362,Z3763,(R u32 Z774 32)⟩,⟨(R u71 Z1174 71),(R u20 Z2651 20),Z4161,(R u71 Z1174 71)⟩,⟨Z1712,(R u124 (R u92 Z3097 92) 124),Z1712,Z1712⟩⟩,⟨⟨(R u90 Z485 90),(R Z2167 u122 122),Z3519,(R u90 Z485 90)⟩,⟨Z864,(R (R Z2407 u39 39) u43 43),Z3830,Z864⟩,⟨(R u92 (R u90 Z1316 90) 92),(R u101 Z2742 101),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u107 Z1799 107),(R u121 Z3149 121),(R u107 Z1799 107),(R u107 Z1799 107)⟩⟩⟩,⟨⟨⟨Z61,(R u37 Z1911 37),(R Z3260 u123 123),Z61⟩,⟨Z644,(R u124 Z2261 124),Z3644,Z644⟩,⟨(R (R u20 Z991 20) u28 28),(R u57 Z2503 57),Z3968,(R (R u20 Z991 20) u28 28)⟩,⟨(R u32 Z1504 32),(R u57 Z2914 57),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨(R u71 Z321 71),Z2064,Z3338,(R u71 Z321 71)⟩,⟨(R u71 Z742 71),Z2335,Z3710,(R u71 Z742 71)⟩,⟨(R (R u86 Z1126 86) u94 94),Z2594,(R (R Z4136 u56 56) u120 120),(R (R u86 Z1126 86) u94 94)⟩,⟨Z1569,(R u121 Z2940 121),Z1569,Z1569⟩⟩,⟨⟨(R u65 Z415 65),Z2136,Z3446,(R u65 Z415 65)⟩,⟨(R u32 Z778 32),Z2370,Z3782,(R u32 Z778 32)⟩,⟨(R u32 (R u20 Z1199 20) 32),(R u124 Z2675 124),(R u32 (R u20 Z1199 20) 32),(R u32 (R u20 Z1199 20) 32)⟩,⟨Z1732,(R u57 Z3110 57),Z1732,Z1732⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R u107 Z2214 107),Z3575,(R u27 (R u12 Z499 12) 27)⟩,⟨(R u86 Z897 86),(R u107 Z2427 107),Z3854,(R u86 Z897 86)⟩,⟨(R u27 Z1355 27),Z2770,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z1831,(R Z3180 u64 64),Z1831,Z1831⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1934 101),(R u124 Z3296 124),(R u65 Z71 65)⟩,⟨Z678,(R u37 Z2294 37),Z3654,Z678⟩,⟨Z1023,(R u121 Z2525 121),Z3975,Z1023⟩,⟨Z1553,(R u57 Z2919 57),Z1553,Z1553⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z2096 121),Z3384,(R u7 Z339 7)⟩,⟨(R u71 Z749 71),Z2342,Z3752,(R u71 Z749 71)⟩,⟨(R u7 Z1139 7),Z2620,(R (R Z4149 u56 56) u120 120),(R u7 Z1139 7)⟩,⟨Z1595,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1595,Z1595⟩⟩,⟨⟨Z440,Z2141,Z3477,Z440⟩,⟨(R (R Z810 u76 76) u96 96),Z2374,Z3789,(R (R Z810 u76 76) u96 96)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R u37 Z2703 37),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z1754,(R u57 Z3118 57),Z1754,Z1754⟩⟩,⟨⟨(R u12 Z550 12),(R (R u107 Z2221 107) u123 123),Z3589,(R u12 Z550 12)⟩,⟨(R u27 (R u20 Z919 20) 27),Z2437,Z3873,(R u27 (R u20 Z919 20) 27)⟩,⟨(R (R u27 Z1363 27) u28 28),(R u86 Z2788 86),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z1866,Z3198,Z1866,Z1866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 Z1901 101),Z3211,(R u65 Z22 65)⟩,⟨Z599,(R u12 Z2238 12),Z3614,Z599⟩,⟨(R u20 Z971 20),Z2482,Z3879,(R u20 Z971 20)⟩,⟨Z1469,Z2806,Z1469,Z1469⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R u101 Z1940 101),Z3322,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z703 u94 94),(R u101 Z2311 101),Z3668,(R Z703 u94 94)⟩,⟨(R u86 Z1106 86),Z2562,Z4063,(R u86 Z1106 86)⟩,⟨(R u32 (R u27 Z1559 27) 32),(R u57 Z2924 57),(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩⟩,⟨⟨(R u71 Z362 71),Z2121,Z3395,(R u71 Z362 71)⟩,⟨(R u32 Z768 32),Z2358,Z3759,(R u32 Z768 32)⟩,⟨(R u71 Z1167 71),(R Z2644 u123 123),Z4157,(R u71 Z1167 71)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u57 (R u27 Z3012 27) 57),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),Z2161,Z3510,(R u90 Z476 90)⟩,⟨(R u65 Z847 65),Z2385,Z3823,(R u65 Z847 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u101 Z2729 101),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1765,(R u121 Z3142 121),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u37 Z1908 37),Z3247,(R u1 Z40 1)⟩,⟨Z628,(R u124 (R u107 Z2252 107) 124),Z3618,Z628⟩,⟨(R u20 Z982 20),(R u57 Z2490 57),Z3883,(R u20 Z982 20)⟩,⟨(R Z1496 u94 94),(R (R Z2829 u39 39) u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z2034 u39 39) u56 56),Z3328,(R u86 Z293 86)⟩,⟨(R u71 Z736 71),Z2329,Z3696,(R u71 Z736 71)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z2589 u122 122),Z4112,(R (R u86 Z1123 86) u94 94)⟩,⟨(R u27 Z1564 27),(R u57 Z2928 57),(R u27 Z1564 27),(R u27 Z1564 27)⟩⟩,⟨⟨Z386,Z2130,Z3436,Z386⟩,⟨(R u32 (R u12 Z775 12) 32),Z2365,Z3764,(R u32 (R u12 Z775 12) 32)⟩,⟨(R u71 Z1175 71),(R u20 Z2657 20),(R (R Z4163 u56 56) u120 120),(R u71 Z1175 71)⟩,⟨Z1726,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z1726,Z1726⟩⟩,⟨⟨(R u90 Z486 90),(R Z2168 u122 122),Z3524,(R u90 Z486 90)⟩,⟨(R u20 Z868 20),(R (R Z2408 u39 39) u43 43),Z3833,(R u20 Z868 20)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z2748,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z3150 121),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 Z1912 37),(R Z3262 u123 123),(R u65 Z63 65)⟩,⟨(R Z647 u69 69),(R u124 Z2263 124),Z3645,(R Z647 u69 69)⟩,⟨(R (R u20 Z994 20) u28 28),(R u57 Z2506 57),Z3971,(R (R u20 Z994 20) u28 28)⟩,⟨Z1510,(R u57 Z2915 57),Z1510,Z1510⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z2070 57),Z3339,(R u71 Z330 71)⟩,⟨(R u71 Z745 71),Z2339,Z3713,(R u71 Z745 71)⟩,⟨(R (R u86 Z1127 86) u94 94),Z2616,Z4138,(R (R u86 Z1127 86) u94 94)⟩,⟨(R u27 Z1571 27),(R u121 Z2941 121),(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩,⟨⟨(R u65 Z418 65),Z2138,Z3449,(R u65 Z418 65)⟩,⟨Z799,Z2371,Z3783,Z799⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R u124 Z2681 124),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z1749,(R u57 Z3111 57),Z1749,Z1749⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R (R u107 Z2217 107) u123 123),Z3577,(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u90 (R u86 Z907 86) 90),(R Z2432 u103 103),Z3861,(R u90 (R u86 Z907 86) 90)⟩,⟨(R u27 Z1358 27),(R (R Z2776 u22 22) u56 56),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z1842,(R Z3181 u64 64),Z1842,Z1842⟩⟩⟩,⟨⟨⟨Z141,(R u101 Z1936 101),(R u124 Z3302 124),Z141⟩,⟨Z679,Z2299,Z3656,Z679⟩,⟨(R (R Z1046 u5 5) u22 22),(R u121 Z2529 121),(R (R Z3976 u56 56) u120 120),(R (R Z1046 u5 5) u22 22)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R u57 Z2920 57),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z2100 121),Z3385,(R u7 Z340 7)⟩,⟨(R u71 Z751 71),Z2343,Z3754,(R u71 Z751 71)⟩,⟨(R u7 Z1145 7),Z2623,Z4151,(R u7 Z1145 7)⟩,⟨(R (R Z1600 u91 91) u96 96),(R u57 Z2951 57),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩⟩,⟨⟨(R u12 Z444 12),Z2142,Z3481,(R u12 Z444 12)⟩,⟨Z811,Z2377,Z3792,Z811⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u37 Z2706 37),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1755,(R u121 Z3132 121),Z1755,Z1755⟩⟩,⟨⟨(R u12 Z553 12),(R (R u107 Z2222 107) u123 123),Z3591,(R u12 Z553 12)⟩,⟨(R u27 (R u20 Z922 20) 27),(R Z2458 u64 64),Z3874,(R u27 (R u20 Z922 20) 27)⟩,⟨(R (R u27 Z1364 27) u28 28),Z2796,(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z1868,(R (R Z3206 u94 94) u122 122),Z1868,Z1868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z3233 u64 64),(R u65 Z31 65)⟩,⟨(R Z620 u5 5),(R u12 Z2241 12),Z3615,(R Z620 u5 5)⟩,⟨(R u20 Z973 20),Z2484,Z3880,(R u20 Z973 20)⟩,⟨Z1470,Z2817,Z1470,Z1470⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z2022,Z3323,(R (R Z270 u5 5) u22 22)⟩,⟨(R Z704 u94 94),(R u101 Z2313 101),Z3670,(R Z704 u94 94)⟩,⟨(R u86 Z1109 86),Z2563,Z4064,(R u86 Z1109 86)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R u57 Z2925 57),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩⟩,⟨⟨(R u71 Z366 71),Z2122,Z3432,(R u71 Z366 71)⟩,⟨(R u32 (R u12 Z770 12) 32),Z2359,Z3760,(R u32 (R u12 Z770 12) 32)⟩,⟨(R u71 Z1169 71),(R Z2646 u123 123),(R (R Z4158 u56 56) u120 120),(R u71 Z1169 71)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u57 (R u27 Z3014 27) 57),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R Z2164 u122 122),Z3512,(R u90 Z483 90)⟩,⟨(R u65 Z849 65),Z2392,Z3824,(R u65 Z849 65)⟩,⟨(R u121 Z1279 121),(R u101 Z2732 101),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R u121 Z3143 121),(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u37 Z1909 37),(R Z3258 u123 123),(R u1 Z42 1)⟩,⟨Z631,(R u124 (R u107 Z2255 107) 124),Z3619,Z631⟩,⟨(R u20 Z986 20),(R u57 Z2493 57),Z3884,(R u20 Z986 20)⟩,⟨(R Z1498 u94 94),Z2843,(R Z1498 u94 94),(R Z1498 u94 94)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2055,Z3335,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z739 71),Z2330,Z3707,(R u71 Z739 71)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z2591 u122 122),Z4133,(R (R u86 Z1124 86) u94 94)⟩,⟨(R u27 Z1565 27),(R u57 Z2929 57),(R u27 Z1565 27),(R u27 Z1565 27)⟩⟩,⟨⟨(R u1 Z392 1),Z2132,Z3437,(R u1 Z392 1)⟩,⟨(R u12 Z776 12),Z2367,Z3776,(R u12 Z776 12)⟩,⟨Z1182,(R u20 Z2663 20),(R (R Z4164 u56 56) u120 120),Z1182⟩,⟨Z1727,Z3105,Z1727,Z1727⟩⟩,⟨⟨Z493,(R Z2169 u122 122),Z3572,Z493⟩,⟨(R u20 Z880 20),(R u107 Z2414 107),Z3835,(R u20 Z880 20)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z2753,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z1818,Z3158,Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u37 Z1913 37),(R u124 Z3291 124),(R u65 Z68 65)⟩,⟨Z652,(R u124 Z2266 124),Z3651,Z652⟩,⟨(R (R u20 Z995 20) u28 28),(R u121 Z2516 121),Z3973,(R (R u20 Z995 20) u28 28)⟩,⟨(R u32 Z1516 32),(R u57 Z2917 57),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z2074 57),Z3373,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z746 71),Z2340,Z3715,(R u71 Z746 71)⟩,⟨(R (R u86 Z1128 86) u94 94),Z2618,Z4147,(R (R u86 Z1128 86) u94 94)⟩,⟨(R u27 Z1572 27),(R u121 Z2942 121),(R u27 Z1572 27),(R u27 Z1572 27)⟩⟩,⟨⟨(R u65 Z422 65),Z2139,Z3452,(R u65 Z422 65)⟩,⟨(R (R Z807 u76 76) u96 96),Z2372,Z3784,(R (R Z807 u76 76) u96 96)⟩,⟨Z1235,(R u124 Z2687 124),Z1235,Z1235⟩,⟨Z1752,(R u57 Z3112 57),Z1752,Z1752⟩⟩,⟨⟨(R u12 Z547 12),(R (R u107 Z2219 107) u123 123),Z3578,(R u12 Z547 12)⟩,⟨(R u90 (R u86 Z908 86) 90),Z2435,Z3866,(R u90 (R u86 Z908 86) 90)⟩,⟨(R u27 Z1360 27),Z2784,(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z1847,(R Z3182 u64 64),Z1847,Z1847⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R u101 Z1937 101),(R (R Z3314 u96 96) u120 120),(R u20 (R u12 Z155 12) 20)⟩,⟨Z685,(R u101 Z2304 101),Z3663,Z685⟩,⟨(R (R Z1047 u5 5) u22 22),(R u121 Z2532 121),Z3978,(R (R Z1047 u5 5) u22 22)⟩,⟨(R u32 Z1556 32),(R u57 Z2921 57),(R u32 Z1556 32),(R u32 Z1556 32)⟩⟩,⟨⟨(R u7 Z341 7),(R u121 (R u107 Z2102 107) 121),Z3386,(R u7 Z341 7)⟩,⟨Z758,Z2345,Z3756,Z758⟩,⟨(R u7 Z1148 7),Z2626,Z4152,(R u7 Z1148 7)⟩,⟨(R (R Z1604 u91 91) u96 96),(R u57 Z2952 57),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩⟩,⟨⟨(R u12 Z453 12),Z2143,Z3485,(R u12 Z453 12)⟩,⟨(R u1 Z821 1),Z2379,Z3794,(R u1 Z821 1)⟩,⟨(R u57 Z1253 57),(R u37 Z2710 37),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1758,(R u121 Z3136 121),Z1758,Z1758⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z2223,Z3593,(R (R u12 Z569 12) u28 28)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z2461 u64 64),Z3875,(R u27 (R u20 Z926 20) 27)⟩,⟨(R (R u27 Z1365 27) u28 28),(R u86 Z2797 86),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R u37 Z1876 37),(R (R Z3207 u94 94) u122 122),(R u37 Z1876 37),(R u37 Z1876 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1682644 ok1682644)
