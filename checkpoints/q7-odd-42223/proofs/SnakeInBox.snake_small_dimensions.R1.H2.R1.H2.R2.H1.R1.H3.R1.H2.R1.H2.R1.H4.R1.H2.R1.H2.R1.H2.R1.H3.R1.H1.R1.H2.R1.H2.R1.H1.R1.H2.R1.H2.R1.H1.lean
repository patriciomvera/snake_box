import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2458819 : Store4 := (node (node (node (node (node (lf 286727) (lf 103366442500244) (lf 140202833862875) (lf 3285391)) (node (lf 117108525670547) (lf 12953559213) (lf 1925227) (lf 3457381)) (node (lf 12013854883) (lf 1630403) (lf 140203773485287) (lf 647192)) (node (lf 3288719399) (lf 8043744303020015894674) (lf 8523849851) (lf 16107044931))) (node (node (lf 1237127) (lf 9076653869361651925142) (lf 1013431976714698912) (lf 3522845)) (node (lf 32437673631771) (lf 69823350956087) (lf 59930565189677) (lf 3252619)) (node (lf 100616656707747) (lf 4899528773) (lf 1153054011731837104) (lf 94569274638376)) (node (lf 35737416622125) (lf 999917328870719638) (lf 9372081034554964132026) (lf 138552693194836))) (node (node (lf 112711552966797) (lf 12416639145) (lf 1933541) (lf 3359035)) (node (lf 8117414157133615890572) (lf 140200686117047) (lf 130307900350637) (lf 3383707)) (node (lf 89464347826477860678582280) (lf 7315628109) (lf 111830139851395718072385586) (lf 102266795671606)) (node (lf 91882494582086001678942224) (lf 1794139) (lf 1153060608667254972) (lf 91882494582086001678942224))) (node (node (lf 82209907429036952849055752) (lf 33539064438813) (lf 57731273498697) (lf 3260747)) (node (lf 14966579351) (lf 11806208975238511067168) (lf 9298240007367613317292) (lf 1105992)) (node (lf 1053937981860438178) (lf 1958095) (lf 974951) (lf 13087801408)) (node (lf 132504104607889) (lf 123709890978005) (lf 9445881518900173848766) (lf 132504104607889)))) (node (node (node (lf 1335443) (lf 1499191) (lf 140202699612375) (lf 3547567)) (node (lf 1237015) (lf 139101174472877) (lf 7449960491) (lf 3457383)) (node (lf 55528088969251) (lf 55531042054213) (lf 1974385) (lf 15033171992)) (node (lf 4228243495) (lf 121510330671253) (lf 8523833451) (lf 14227767368))) (node (node (lf 40133315338245) (lf 1515577) (lf 1153045214430625952) (lf 3211559)) (node (lf 102815008792731) (lf 34638576148511) (lf 62129722662957) (lf 3449251)) (node (lf 127005875314855) (lf 12175328519692063703106) (lf 1153054011597390000) (lf 13087604776)) (node (lf 62126769446959) (lf 5839167561) (lf 14020088513050675216444) (lf 138552827412566))) (node (node (lf 1302673) (lf 94905178124558541550665770) (lf 1892455) (lf 3375425)) (node (lf 6375612447) (lf 105015911309471) (lf 132507057823917) (lf 3539327)) (node (lf 101166412513416) (lf 14832738501) (lf 2056403) (lf 12214403126)) (node (lf 106114751783081) (lf 14967087323) (lf 14093884496544902529118) (lf 106114751783081))) (node (node (lf 11879456905) (lf 68723839311917) (lf 7047274569) (lf 3244369)) (node (lf 35736342732825) (lf 106115288670369) (lf 69826572574823) (lf 15033491552)) (node (lf 59926672416811) (lf 101553901350691461298487368) (lf 8523800663) (lf 123158187999296)) (node (lf 3959840803) (lf 123709890928845) (lf 141304359002305) (lf 3959840803)))) (node (node (node (lf 2483101701) (lf 93696104703966975552176150) (lf 53332555735073) (lf 3162383)) (node (lf 118209782145171) (lf 9298023808194401632412) (lf 16846282987) (lf 3309935)) (node (lf 55528088969221) (lf 97926090784102505085681668) (lf 13577312605488510992464) (lf 16912449560)) (node (lf 12819243183) (lf 990909030104334484) (lf 16980599019) (lf 15435874376))) (node (node (lf 40134926082057) (lf 3825655849) (lf 7181492323) (lf 3457325)) (node (lf 981871590655615122) (lf 69823216672815) (lf 68726792429613) (lf 3219847)) (node (lf 127005875364007) (lf 1794243) (lf 958515) (lf 117659019165736)) (node (lf 35737416605713) (lf 712729) (lf 141304224768237) (lf 126459138850916))) (node (node (lf 927837191354318982) (lf 9224227824150620029098) (lf 108203214782563847118569510) (lf 3506497)) (node (lf 6375858207) (lf 140200551833775) (lf 139104127590605) (lf 12214255623)) (node (lf 32438747504683) (lf 8707854109071898083468) (lf 1024117) (lf 131953610063926)) (node (lf 97318390276241) (lf 9224371956933029675162) (lf 14093884494345342271550) (lf 97318390276241))) (node (node (lf 10134659219) (lf 106115557187757) (lf 62129454227529) (lf 3244383)) (node (lf 87046201075363972919787536) (lf 9445602264933595480224) (lf 110620845065368920025317422) (lf 11274616856)) (node (lf 103915728511147) (lf 132506252353681) (lf 17114783975) (lf 138551351017536)) (node (lf 1466515) (lf 139103322218653) (lf 141304224686305) (lf 1466515)))) (node (node (node (lf 188423) (lf 105015642841239) (lf 123710025113761) (lf 3293455)) (node (lf 963870386419851398) (lf 35738356244511) (lf 1941613) (lf 3457393)) (node (lf 30239724216359) (lf 1630279) (lf 141303419363565) (lf 100066027552796)) (node (lf 16040452267) (lf 122609976631495) (lf 17114816731) (lf 14228774996))) (node (node (lf 24740957888517) (lf 4362543129) (lf 107598382910851810972958756) (lf 3424567)) (node (lf 85837127663781805736280084) (lf 106115691405471) (lf 132507057873125) (lf 3441021)) (node (lf 57727649128487) (lf 1679437) (lf 1007715) (lf 139649252048936)) (node (lf 62126769446953) (lf 696345) (lf 1153060609606910172) (lf 131956831289446))) (node (node (lf 3288473609) (lf 1548349) (lf 135255904018598) (lf 3211591)) (node (lf 14966595743) (lf 9371806279240076607646) (lf 9298240007368016167084) (lf 12885426183)) (node (lf 129204227498147) (lf 909391) (lf 8389566549) (lf 12482838586)) (node (lf 132503030833297) (lf 68725987057693) (lf 9445881521099734106334) (lf 132503030833297))) (node (node (lf 14161207443) (lf 12685107357) (lf 7584161865) (lf 3514795)) (node (lf 864779649745649808) (lf 581699) (lf 140203907735787) (lf 12885426200)) (node (lf 8707709976289488486540) (lf 14698586323) (lf 16577781943) (lf 14362001475)) (node (lf 12550824099) (lf 1826911) (lf 1157564758318907584) (lf 12550824099))))) (node (node (node (node (lf 9518817198302440767492) (lf 12349489300) (lf 140202833862871) (lf 3350935)) (node (lf 14295408787) (lf 12953559197) (lf 7449976939) (lf 3539301)) (node (lf 12013887651) (lf 1728707) (lf 140203773452463) (lf 1695768)) (node (lf 7449485359) (lf 1744981) (lf 8389615723) (lf 16107724912))) (node (node (lf 1368199) (lf 9076626847213796245654) (lf 1153045214564941984) (lf 3178785)) (node (lf 32437539397651) (lf 69823350956079) (lf 68726792478765) (lf 3375481)) (node (lf 127004935774371) (lf 44535120437257) (lf 1085498367919390896) (lf 100066832859176)) (node (lf 62125695688749) (lf 1108007568553951382) (lf 2072701) (lf 139652204838996))) (node (node (lf 112160656195725) (lf 106115288719529) (lf 15839568068) (lf 3440955)) (node (lf 2214846491) (lf 140200686117039) (lf 139104127639725) (lf 3408255)) (node (lf 89464347826477860678565896) (lf 14027432133) (lf 2056439) (lf 105565330604086)) (node (lf 97318524526761) (lf 6376104027) (lf 2089087) (lf 97318524526761))) (node (node (lf 10805715085) (lf 68723570860077) (lf 57731273498665) (lf 3293515)) (node (lf 14966841503) (lf 11806208974138999439392) (lf 1957999) (lf 1695879)) (node (lf 1053944579064430763) (lf 1712209) (lf 974935) (lf 12885491776)) (node (lf 8855301943827497287824) (lf 139103322218715) (lf 9408965512754617893054) (lf 8855301943827497287824)))) (node (node (node (lf 1597587) (lf 93694038668630720082395158) (lf 9371950412022486253726) (lf 3383707)) (node (lf 30238247673875) (lf 12684992669) (lf 16040960235) (lf 3309933)) (node (lf 55528357404707) (lf 55530236715013) (lf 62129856946225) (lf 15301640216)) (node (lf 7449468967) (lf 120960574963908) (lf 8523833435) (lf 14362001480))) (node (node (lf 22541666164741) (lf 35737953558569) (lf 6913040483) (lf 3227943)) (node (lf 120409073885339) (lf 69823216705591) (lf 68727060930637) (lf 3473785)) (node (lf 100617059360931) (lf 1679555) (lf 974965) (lf 11274879016)) (node (lf 35737416605737) (lf 712789) (lf 14020088513050138345532) (lf 126458870415456))) (node (node (lf 1433745) (lf 94905178124558541550665754) (lf 108203214782563847118798918) (lf 3408193)) (node (lf 2080595991) (lf 140200551866551) (lf 139104396091597) (lf 196615)) (node (lf 828759099802173576) (lf 15906480325) (lf 2056371) (lf 13893025846)) (node (lf 132503030849705) (lf 14832853203) (lf 14093884496544902529086) (lf 132503030849705))) (node (node (lf 11879587985) (lf 68723839311901) (lf 7047274537) (lf 3359067)) (node (lf 35736342732817) (lf 7121298999747529801888) (lf 69826572574767) (lf 16107044871)) (node (lf 33538393350181) (lf 101553310987325458780586000) (lf 8523800631) (lf 125357211287616)) (node (lf 1499315) (lf 139103322218709) (lf 141304358904033) (lf 1499315)))) (node (node (node (lf 4630585349) (lf 93696104730989123407757334) (lf 123710025212113) (lf 3211535)) (node (lf 118209782210711) (lf 1564735) (lf 16040943787) (lf 3375473)) (node (lf 55528357404677) (lf 125908377247941) (lf 13577312605488510992432) (lf 17046683672)) (node (lf 16040468655) (lf 120960574849172) (lf 16980599003) (lf 16107044936))) (node (node (lf 79791760533807327459983364) (lf 3825655833) (lf 6913024035) (lf 3522861)) (node (lf 1286173) (lf 69823216672799) (lf 59930162339885) (lf 3375485)) (node (lf 6715398561535624495238) (lf 1925315) (lf 1007735) (lf 125355600674856)) (node (lf 62126769446957) (lf 794709) (lf 141304224653533) (lf 131956697071716))) (node (node (lf 1187857) (lf 9224227824150620029082) (lf 135805726941351) (lf 3522881)) (node (lf 10805829787) (lf 140200551833759) (lf 139104127590573) (lf 12214919222)) (node (lf 32438613270563) (lf 663631) (lf 958565) (lf 105565599039546)) (node (lf 132503030833321) (lf 1810525) (lf 141304358985967) (lf 132503030833321))) (node (node (lf 10403094675) (lf 106115557187741) (lf 62129454227497) (lf 3277151)) (node (lf 123708011454623) (lf 9445602264933327044768) (lf 110621361578709332567638062) (lf 11543085080)) (node (lf 846773498580123788) (lf 1080978823360118928) (lf 17114783959) (lf 139650862661696)) (node (lf 12550856883) (lf 139103053717709) (lf 141304224555201) (lf 12550856883)))) (node (node (node (lf 319495) (lf 105015642742935) (lf 141302345474257) (lf 3326223)) (node (lf 2214797335) (lf 69823350956091) (lf 62129722712165) (lf 3482023)) (node (lf 56628540153895) (lf 98530627489893313900199942) (lf 132507192107217) (lf 102265050841116)) (node (lf 12819226791) (lf 118211661586583) (lf 17114816699) (lf 125358553464916))) (node (node (lf 9887797112474236461060) (lf 3825541145) (lf 107598678058756990325784612) (lf 3473719)) (node (lf 103914654638229) (lf 140200686117051) (lf 139104396091627) (lf 3473789)) (node (lf 89464347826477860678582308) (lf 5436448837) (lf 1007667) (lf 102266124582956)) (node (lf 62125695639569) (lf 794697) (lf 1153060609606910140) (lf 139653412798566))) (node (node (lf 5435957257) (lf 35738222026797) (lf 1108016365720617126) (lf 3227975)) (node (lf 10671579287) (lf 1581121) (lf 8855504637150434525356) (lf 12886007872)) (node (lf 129205167038635) (lf 1712335) (lf 7852564565) (lf 116560715481146)) (node (lf 106114751733905) (lf 68725718556701) (lf 9445881521099734106302) (lf 106114751733905))) (node (node (lf 14161240211) (lf 16980091067) (lf 7584161833) (lf 3375461)) (node (lf 1335331) (lf 680003) (lf 140203907735783) (lf 548888)) (node (lf 1062952877763674252) (lf 14295916691) (lf 16577650871) (lf 14362894422)) (node (lf 12550824083) (lf 69825364418591) (lf 3195139) (lf 12550824083))))) (node (node (node (node (lf 1204359) (lf 12617924756) (lf 123710025162911) (lf 3449251)) (node (lf 14295474325) (lf 16980123837) (lf 7315742763) (lf 3359079)) (node (lf 97867944738979) (lf 1613893) (lf 8855513644349823500462) (lf 14227767320)) (node (lf 3154468903) (lf 121510330785989) (lf 8389615707) (lf 647240))) (node (node (lf 1630343) (lf 9076653869361651826838) (lf 9445746397716005126304) (lf 3277089)) (node (lf 50031738724379) (lf 69823350956063) (lf 68727060930661) (lf 3408249)) (node (lf 100617059377319) (lf 5436416009) (lf 9445818464107209818288) (lf 102265856147496)) (node (lf 35737416622121) (lf 1108003719927611542) (lf 14020088513050675347548) (lf 125358687682646))) (node (node (lf 385041) (lf 12953526441) (lf 1876164) (lf 3522875)) (node (lf 2214846487) (lf 140200686117023) (lf 139104396091621) (lf 3441023)) (node (lf 828759099802173576) (lf 14832771277) (lf 2023635) (lf 12214362166)) (node (lf 106114751783085) (lf 6241869851) (lf 69827243663455) (lf 106114751783085))) (node (node (lf 14026940557) (lf 68723570860061) (lf 7584161895) (lf 3342667)) (node (lf 1318945) (lf 106115691421881) (lf 62129856929895) (lf 14228185172)) (node (lf 1053944579064422562) (lf 62127843418185) (lf 974903) (lf 116561118134336)) (node (lf 3959873587) (lf 139103053766869) (lf 141304359002353) (lf 3959873587)))) (node (node (node (lf 1597603) (lf 93696104730989123407855654) (lf 1843297) (lf 3211529)) (node (lf 30238650343447) (lf 16980091053) (lf 16846266603) (lf 3211631)) (node (lf 24741763391493) (lf 55531042086981) (lf 62129856913457) (lf 15435874328)) (node (lf 7449600047) (lf 120960574963860) (lf 8523833403) (lf 15033172040))) (node (node (lf 22541666230281) (lf 4362543159) (lf 7181475939) (lf 3408169)) (node (lf 120409073868947) (lf 69823216705583) (lf 68727060930605) (lf 3539321)) (node (lf 127005338427555) (lf 1794253) (lf 1007733) (lf 13892911144)) (node (lf 26941055115281) (lf 712777) (lf 114852565098911132447113276) (lf 131956428636256))) (node (node (lf 1302663) (lf 105016045559979) (lf 108203214782563847118798886) (lf 3440961)) (node (lf 6375596059) (lf 140200551866543) (lf 139104396091565) (lf 1105944)) (node (lf 101166882300040) (lf 13758931085) (lf 1728691) (lf 116560447045686)) (node (lf 132504104607919) (lf 16846135515) (lf 14093884496544902398014) (lf 132504104607919))) (node (node (lf 14027071633) (lf 68723570745373) (lf 57731273269289) (lf 3277149)) (node (lf 53330676293661) (lf 9445602264933595545776) (lf 69826438324327) (lf 16107233392)) (node (lf 59926672416805) (lf 132506252353741) (lf 7986798647) (lf 126456722931776)) (node (lf 1532083) (lf 123709890928797) (lf 141304358904001) (lf 1532083)))) (node (node (node (lf 4630618117) (lf 93696104730988573316399126) (lf 141302345490653) (lf 3244303)) (node (lf 819742003734659206) (lf 35738356244535) (lf 16846250155) (lf 3408241)) (node (lf 1368103) (lf 116561924366530) (lf 111225344864161882050265136) (lf 92369446043676)) (node (lf 11745452199) (lf 1761367) (lf 16980598971) (lf 16912449608))) (node (node (lf 9664798854) (lf 35737953443865) (lf 107598678076773038304280644) (lf 3178801)) (node (lf 51129505521691) (lf 106115691405495) (lf 68726792233005) (lf 3391869)) (node (lf 8486322024707362447494) (lf 1925339) (lf 974947) (lf 126455112319016)) (node (lf 62125695672337) (lf 696393) (lf 141304224653501) (lf 138553766936676))) (node (node (lf 5435957261) (lf 9224227824150619963546) (lf 131407143297191) (lf 3547567)) (node (lf 10805829783) (lf 9371810785588751483038) (lf 130307497500845) (lf 12482723847)) (node (lf 102816082665643) (lf 647239) (lf 958549) (lf 12482797626)) (node (lf 106114751766673) (lf 68725718605909) (lf 141304358985919) (lf 106114751766673))) (node (node (lf 10403111059) (lf 139101174472891) (lf 7047258185) (lf 3318163)) (node (lf 123708011454621) (lf 9445602263833815416992) (lf 110621361574202983892762670) (lf 12214255640)) (node (lf 1062952877965025450) (lf 1728595) (lf 17114783927) (lf 1597512)) (node (lf 12282388643) (lf 139103053717661) (lf 141303419248833) (lf 12282388643)))) (node (node (node (lf 581639) (lf 7010591510958326464662) (lf 141302345474209) (lf 3490065)) (node (lf 2214797321) (lf 35738356211759) (lf 68727060930667) (lf 3359091)) (node (lf 88858040197222780681601030) (lf 963883583311200390) (lf 132507192107185) (lf 10469572636)) (node (lf 16040452263) (lf 122609976533143) (lf 16846250171) (lf 126458065109076))) (node (node (lf 95118293082253) (lf 11511056563710617518104) (lf 107598678076773038304034852) (lf 3522871)) (node (lf 8117414157133615939732) (lf 106115691372719) (lf 132507057873069) (lf 3539325)) (node (lf 89464347790445215167578120) (lf 6241787981) (lf 811091) (lf 11543314476)) (node (lf 62126769446929) (lf 794649) (lf 1153060609606779068) (lf 139654083887216))) (node (node (lf 3288604689) (lf 35738222026781) (lf 62129454243941) (lf 3195211)) (node (lf 12819095707) (lf 11806208975238779568176) (lf 9298240007368015970476) (lf 1597575)) (node (lf 129205167055019) (lf 1695943) (lf 2023543) (lf 125356808634426)) (node (lf 132504104607913) (lf 68725718491165) (lf 9445881521099733975230) (lf 132504104607913))) (node (node (lf 1220629) (lf 103916399599773) (lf 62129453998121) (lf 3391845)) (node (lf 2886000675) (lf 811075) (lf 132507192058031) (lf 1597464)) (node (lf 1062952877965025420) (lf 14698602707) (lf 1693418338862825528) (lf 15033983072)) (node (lf 12685090965) (lf 105784551419033653416149022) (lf 3227907) (lf 12685090965))))) (node (node (node (node (lf 1335431) (lf 12617973908) (lf 140202833862815) (lf 3482023)) (node (lf 116558702747794) (lf 106115557073053) (lf 7449960547) (lf 3424615)) (node (lf 24741763391523) (lf 55530505183301) (lf 9372026984762365821102) (lf 14362001432)) (node (lf 7449468971) (lf 117112149942421) (lf 8389615675) (lf 1695816))) (node (node (lf 13745036271621) (lf 9076653868811560468630) (lf 1153045214564843680) (lf 3162407)) (node (lf 10404368998033204142098) (lf 34638576148527) (lf 62129722662989) (lf 3424633)) (node (lf 127005338443943) (lf 745549) (lf 1153054011731607728) (lf 105564391079976)) (node (lf 62125695688745) (lf 1108007568553853078) (lf 14020088513050675347516) (lf 131955757547606))) (node (node (lf 9961593105864873607174) (lf 105565532897448) (lf 15839568068) (lf 3350935)) (node (lf 4228128799) (lf 105015911309487) (lf 132507057823949) (lf 3473791)) (node (lf 101166882300070) (lf 15906513101) (lf 2023603) (lf 13087719478)) (node (lf 132503030849709) (lf 104576584825608357357961242) (lf 69826438225983) (lf 132503030849709))) (node (node (lf 10805715081) (lf 35738221912093) (lf 62129454243881) (lf 3211601)) (node (lf 35736342749213) (lf 106115691421857) (lf 69826572574827) (lf 14362402902)) (node (lf 1417261) (lf 62127843385361) (lf 8523800679) (lf 117660629778496)) (node (lf 3691405331) (lf 139103053766813) (lf 141304359002337) (lf 3691405331)))) (node (node (node (lf 106663500726406) (lf 93696104730989123407855638) (lf 6510321697) (lf 3178765)) (node (lf 47832447000599) (lf 16980091037) (lf 15906726059) (lf 3285391)) (node (lf 55528357437477) (lf 55531042021381) (lf 62129722695729) (lf 16107044888)) (node (lf 11879702695) (lf 117112082825364) (lf 17114833147) (lf 15301640264))) (node (node (lf 40134926016521) (lf 31339772715033) (lf 6778806307) (lf 3522857)) (node (lf 837756402579759250) (lf 69823216705567) (lf 68726792429645) (lf 3187075)) (node (lf 127005875298467) (lf 1925325) (lf 958563) (lf 116559507521576)) (node (lf 62125695672361) (lf 5839069209) (lf 14020088509751603462204) (lf 139653010145376))) (node (node (lf 1433735) (lf 7010609527555859234970) (lf 108203214755541699262988326) (lf 3473729)) (node (lf 6375596055) (lf 140200551866527) (lf 132507057627309) (lf 11275395112)) (node (lf 1400875) (lf 15906611405) (lf 137455463973042) (lf 117659958689846)) (node (lf 106114751766697) (lf 14967070875) (lf 14093884496544365527102) (lf 106114751766697))) (node (node (lf 1812127763) (lf 12953559227) (lf 7584161893) (lf 3211615)) (node (lf 87046200935750735069642768) (lf 9445602264933595545760) (lf 69826438291503) (lf 10469212184)) (node (lf 90673421238059478307602444) (lf 132505178579089) (lf 7986667575) (lf 131954281152576)) (node (lf 1466531) (lf 139103322218701) (lf 141304358772929) (lf 1466531)))) (node (node (node (lf 73735) (lf 105015777091751) (lf 123710025212065) (lf 3260687)) (node (lf 963857191810515078) (lf 35738356244527) (lf 1126030764565946538) (lf 3441009)) (node (lf 30239321546787) (lf 125358017388738) (lf 13577312604388730732592) (lf 94568469331996)) (node (lf 12819226795) (lf 52232641372183) (lf 17114816747) (lf 17046683720))) (node (node (lf 24740957921293) (lf 4362543145) (lf 107598678076773038304280612) (lf 3359031)) (node (lf 51129237069837) (lf 106115691405487) (lf 110016382146554406048989228) (lf 3416479)) (node (lf 1384489) (lf 1053962173398220994) (lf 974899) (lf 131952670539816)) (node (lf 35737416572945) (lf 5704851481) (lf 139104127525053) (lf 139653278580836))) (node (node (lf 2214731785) (lf 9224218816401005428890) (lf 135255904018630) (lf 3227973)) (node (lf 12819112095) (lf 9371810785588483047582) (lf 139104127393965) (lf 12483354682)) (node (lf 102815948431523) (lf 778319) (lf 8389566565) (lf 13087752250)) (node (lf 132504104607917) (lf 68725718605853) (lf 140203773386943) (lf 132504104607917))) (node (node (lf 12013723795) (lf 12685107373) (lf 7047258153) (lf 3342687)) (node (lf 123708011454609) (lf 565315) (lf 132507192090855) (lf 12482723864)) (node (lf 1062946280693907596) (lf 14430150867) (lf 16577781975) (lf 14228676692)) (node (lf 12282388627) (lf 9298154428528259072156) (lf 1157564759124345024) (lf 12282388627)))) (node (node (node (lf 1122439) (lf 9076653869361651925158) (lf 1153045214564942032) (lf 3326235)) (node (lf 1269787) (lf 35738356211743) (lf 68726792478821) (lf 3424627)) (node (lf 88859811084653856798556166) (lf 1035941177349128326) (lf 132507191877809) (lf 117658213859356)) (node (lf 1450033) (lf 1108007568553951430) (lf 16846119099) (lf 131955623329876))) (node (node (lf 112711552868493) (lf 12953526455) (lf 15839568068) (lf 3178809)) (node (lf 8117414157133615939724) (lf 106115691372703) (lf 139104127639781) (lf 3359103)) (node (lf 89464347826474012186542088) (lf 5167947789) (lf 811059) (lf 117659287601196)) (node (lf 91880723694654925561987088) (lf 598041) (lf 1139548160517701820) (lf 139654889193596))) (node (node (lf 5436219409) (lf 68723839311931) (lf 7047274597) (lf 3244363)) (node (lf 12819095703) (lf 11806208975238779568160) (lf 9298226494919463764140) (lf 589831)) (node (lf 837765199746654370) (lf 1827023) (lf 1040503) (lf 131953878499386)) (node (lf 132503030800529) (lf 105180088500219139439820828) (lf 9445881521099197104318) (lf 132503030800529))) (node (node (lf 10537312403) (lf 139100906021037) (lf 7047028777) (lf 3424613)) (node (lf 11476983971) (lf 1614019) (lf 140203907735727) (lf 589848)) (node (lf 3288719403) (lf 14698569875) (lf 2056315) (lf 15435874371)) (node (lf 12617973938) (lf 123710025195735) (lf 3252619) (lf 12617973938))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8ac226853f0419 0x4a40a547c18236 0x1f1614081fe8f87 0x18d630886af0c69) (w 0x1a920e0c0470382 0x1f2635a87c78d6e 0x169a3e5c5a70afa 0x126422047cd8b0e)) (q (w 0x1f4614285ba8f9f 0xca42fe86a10cbd 0x154c3c747d38006 0x1f5e26284408fab) (w 0x1a023ecc6090ca5 0x17fc2fe47db8d36 0x1ac430945fd8006 0x17fe00180470bf6))) (q (q (w 0x1f7635386a90c99 0x1b0431b47df85be 0x1a1636086848fc3 0x46c21b844d0cf6) (w 0x19ee2b6842b021e 0x1a8a3f1c24505d9 0x1adc35a47e58fc2 0xb7c3f3c64b0d6b)) (q (w 0x1fae26484408fd3 0x15f23f6c6090d59 0x180c30d47ef8aa2 0x14fc1084603808e) (w 0x1e2a30dc56d089a 0x1fc637f878b8762 0x15023f9c0850409 0xf6c2d4469d8d3a)))) (q (q (q (w 0x1fde36086b28feb 0x19223fcc377073d 0x46c22647fb8d82 0xcdc1bc854e8ffb) (w 0x15443ca84d103d6 0x10fa3ffc7870eea 0x20062d883370626 0x1b14401c6a90c71)) (q (w 0x7c40f7800e900b 0x11042da81ff100f 0x20022dac6e10eea 0x1722400c5910b26) (w 0x12fc3ff480987f2 0x200422085550f12 0x15543c487870eea 0x200607482e28fff))) (q (q (w 0x1bfc3ff857b0f15 0x1d6405583d08f17 0x3a412d83f90e3a 0x1b1417082dd0b9a) (w 0x18e430586050c92 0x14ac150820f0c6e 0xc7a302c5310a5a 0xffc1d183a10aee)) (q (w 0x170c30280890bf2 0xde437087870eea 0x17e63c987630366 0x181606d80750129) (w 0x1e5c2b988070a9d 0x8a437087750bf2 0x17e637f83790e92 0x17e42f983bd0f19))))) (q (q (q (q (w 0x13143c586ff0fe2 0xcdc2d884d30e7a 0x16cc3c384d1097e 0x15543c445b18eea) (w 0x1a9a2d8c4410b62 0x16c43ea45b38d52 0x17e62ca854e8b63 0x1b12305c1eb03fd)) (q (w 0x1afa31bc6870d52 0x15340ff46398d82 0x1f542d885b48d0f 0x16d6304863c8b63) (w 0x1afa31ec54d0405 0x20c10046bf8ff6 0x18e4349478b83e2 0x1f5635a86948d27))) (q (q (w 0x1e523fdc3770749 0xe322d8c5b10aa2 0x7c410147ff87d6 0x16ea405c083100f) (w 0xfb41c6480d8b1e 0x20462608440901f 0x87c11180df012d 0x184c358865c9027)) (q (w 0x7fa40ac0470652 0x16442a7481783de 0x206e0f782049033 0x1da240ec54b03fd) (w 0x1b5c00747698bce 0x1aa433f46d78eae 0x1d5e232857c8cff 0x7fa3bbc777001d)))) (q (q (q (w 0x9140a2481f83da 0x1fb42be4145839e 0x1f7417046538ca6 0xe8a3f6c46f0afa) (w 0x154c3f648218ae6 0x1ade35b867c8fdb 0x19f2411c1c900a1 0x1a6c318467d8f8e)) (q (w 0x182431046318d76 0x724092814a8c13 0x72615e821c8297 0x6460c880d700a1) (w 0xaf4112c5470449 0x1420e4c1250392 0x117c21d46218572 0x1a6c35d47c78856))) (q (q (w 0x5bc31885a6904b 0x8842a182528c63 0x20a62c385a8904f 0x169a415c65305c5) (w 0x1aaa416c5810962 0x181e340857d0c0e 0x7fa417c58f0b71 0xd242dc4831851a)) (q (w 0x9c37f48338696 0x15cc1d240278052 0x55c0ba402986ee 0x20de15a8220906b) (w 0x20e616182c500a1 0x173441dc6390d65 0x1f1e30387c6907b 0x18820e1c1c300a1)))))) (q (q (q (q (q (w 0xddc1c642b7856e 0x20fe0ab82568c43 0x142420c2ab0ee5 0x942421c2cd059e) (w 0x9dc1294845858e 0x212632e8328908f 0x2112425c5e91019 0xb24129484582aa)) (q (w 0x211642280510152 0x21362b582ab041d 0x213e29b853b0b99 0x173a428c58d0491) (w 0x10d22e7c5d10a66 0x1f02243c483090e 0x15ac15084e908ce 0x1f062c085a68ba3))) (q (q (w 0x214e2a9842b086d 0x64e035819300a1 0x1c7242ac55f0af9 0x14238ec6ef077e) (w 0x11620e6c1e1039a 0x12e421f48578252 0x72e0e5805090b3 0x190242dc3790715)) (q (w 0x13dc22b47f78fee 0x212e142884a90bb 0x207a42fc3130715 0x36c058486184de) (w 0x218e128824f0b3e 0x2196231811b0275 0x169a416c5571059 0x842433c4370a72)))) (q (q (q (w 0x169a00cc0190036 0x161c155856b107a 0x15b408d820c907b 0x65407f816490d3) (w 0x464153820c82cb 0xca43008660854f 0xb72330c66d0c03 0x4340a1466d84b6)) (q (w 0x21ae090821e821b 0x1eea436c4d10881 0x11c421e486f8ac2 0x10ac21a48718612) (w 0x21d635b862c90e7 0xca243bc0e905bd 0x97443b465f8cbe 0x21ee12281fe90f3))) (q (q (w 0x87a43ec3b50f2d 0x10ac225487f8252 0x184e30980469103 0x220e38983bf0f2d) (w 0x12942d348858b1e 0x1a02444c557110f 0x138c2924681904a 0x6fc31a8046904b)) (q (w 0x7540e28050837f 0x23c2b7820e8c6b 0x204e09088128adf 0x222e2d387d50a2d) (w 0x87a184c30910e5 0x15341c7488d8a86 0x21d421b488f8406 0x2196215846310ca))))) (q (q (q (q (w 0x21d60f682770409 0x81a332c6650651 0xf642d44891848a 0x19c01a43d98b0e) (w 0x72612181c89127 0x1a5a44ac5710a9d 0x195a353c6a70d52 0x16042e646578d42)) (q (w 0x22660ab8104912f 0x153a44dc15702e5 0x11ec2be489d8af6 0x17842a185de913f) (w 0xb4416980508bbf 0x17860ed882285a7 0x208e15f82bd00a1 0x172a437c55f10dd))) (q (q (w 0x149a450c29309c6 0x2cc1fb48a389c6 0x2296267852487ef 0x229e2b185650e9d) (w 0x22a61d983b90e11 0x93e12a854b049d 0x185a12ac397089d 0x16042d443978d1e)) (q (w 0xe842a283a68c2f 0xe9e28085da8743 0x11c30886af0c45 0x406080854e8c47) (w 0x1a3e42a87c90b49 0x56c12848ab8b02 0x11ec42a48ad8b3a 0x15ec0498220915f)))) (q (q (q (w 0xeac1dc87069163 0x22d631c86a29167 0x13c432e86b10d19 0x564082465d8652) (w 0x22e62ce8250916f 0x14245dc15704a1 0x1a720e3c1d9038e 0x1ac0c8469d8d82)) (q (w 0x190636086408323 0x5d2322c6550c89 0x17ec001415982b2 0xe5e1cb80468007) (w 0x224a2fdc0210c09 0xc0418f4605803e 0xc76180831c863f 0x141a1afc35f0815))) (q (q (w 0xbfc18b440b86c2 0xe061818380862f 0x1412099c0230265 0x8c09a450586c2) (w 0x2660108098826b 0x25a04ac0210129 0xd6c1b940978042 0x7e00f803486b7)) (q (w 0x64a01ac2ff0629 0xd4c1b4419386c2 0xd4e1a9836a862b 0xca18dc01d0635) (w 0xbdc1884033802e 0xd861ab83fc8623 0x13c21b4c35909e9 0xd64279436b86b2))))))) (q (q (q (q (q (q (w 0x47e00d811e86e7 0x52a00dc01b0239 0x794426411d8486 0xff622f88528297) (w 0x21c2278c1f3104d 0x154444f44f38ab6 0x141e231867a89eb 0x22aa32ec3590cb9)) (q (w 0x7cc422467b8aa2 0x185630a8046904f 0x11a308c611008d 0x187403040478c32) (w 0xca6331832880c3 0x15021e3c66b078d 0x1b041e345418d3e 0x186634d8688878f))) (q (q (w 0x18230ec69b0d31 0x1aa42a040618cf2 0x18ce32a86328a83 0x189a317c6550c5d) (w 0x1abc30846278d5e 0xe35880028c23 0x196a32ac6b11091 0x1a84315465b8d42)) (q (w 0x11e33a80468c57 0x187a194c6750651 0xbfc007461f8c8e 0xcae195800e85ff) (w 0x3a181c303001d 0xc0400743338666 0xcc6198800e8603 0x3a323c775001d)))) (q (q (q (w 0x1dec00746638e52 0x19d63b0800e8cd7 0x3a33cc747001d 0x1df400746898dfa) (w 0x3e3c1800e8d33 0xcda005c00b066d 0x1b7419b400d801a 0xd5417c831a866f)) (q (w 0xc7e1ae831e8637 0xc0218ec35d0639 0x1b8c19b4301804a 0xd563708646866f) (w 0x19aa1aec6cf0cc5 0x1b943bb46478dce 0x19ae36d86748cc7 0x1a2233ac6d30cf1))) (q (q (w 0x1ba434c46798d9a 0x3e376800e8d13 0xe4234cc27d104d 0x2c331469b85fe) (w 0x2b605683308d3f 0xe3a350c54d0721 0x7e412b46a98a92 0x144054824e8d5f)) (q (w 0x9c40e281d5056e 0xb2c2cd8250838b 0xb2412746b183e6 0x7e419842c98152) (w 0x15dc18f46c183f6 0x1bfa367c3a10746 0x1b6e1de86d38776 0x1b6c38483bf0f19))))) (q (q (q (q (w 0xeb41df87068dbb 0xefc37a46e38fe2 0xef433c46e58e92 0xec432346e78d12) (w 0x22b400546e98cf2 0x22e400641fb83f6 0x140424b46ed82ae 0x17430186768dfb)) (q (w 0x16a406483c306c2 0x1ad444b82df05ba 0x1ab435286390fb2 0x205233bc5810d46) (w 0xe32384c1a9093a 0x15ac10647298a92 0x974133873a8e8f 0x11041a580348ec3))) (q (q (w 0x96c38d4775888a 0x17fa38dc7610e2e 0x19cc1b045ff82a2 0x1a7e006869e8ce7) (w 0x1d86006800b0cf1 0x19b21dbc3b70f29 0x7bc2a7466d8356 0xfe418c83a08eef)) (q (w 0x7c403f82008ef7 0xede1db87108efb 0xdae023869106d5 0x5ba3c1c54b0409) (w 0x153a3c6c1ad006e 0x11f40a147f186fa 0x13342e048278062 0x211614285bc899b)))) (q (q (q (w 0x172a424c3630a2d 0x1afc426c56709d2 0x1afe2c6829b05ba 0x1cfa429c58d1099) (w 0x19d239fc7a5021e 0x1d2e3a5800d0016 0x10da438c071012d 0xa3c2de4893821e)) (q (w 0x22b614d88789157 0x22f62c884bf0b7d 0x7fa349c6930a25 0x10b421b48bf847e) (w 0x159c2e4449b8936 0x230e1fc88c189d2 0xd72462c2bf0399 0x1732463c00d0016))) (q (q (w 0x126422148c98536 0x1cb639688c69197 0x126c21e830d0ca9 0xab427585ca861b) (w 0xbf434e48c78b1a 0x134c2df42fb85f6 0x69414b82dc89a7 0x1a760f588be852f)) (q (w 0x153a45fc3bf0ec5 0x1da43b948cd8606 0x17a42f987ae8ed3 0x81c0f582468bd3) (w 0x8fc10047af840a 0x7943a248cf83d6 0xc409f42fb85f6 0x19b614d866c91a3)))))) (q (q (q (q (q (w 0x502469c07f0cf1 0x1bfa008c13b0022 0x164c3b048d5876a 0x23523b0c7030b22) (w 0x42421b48d78772 0xacc15886128213 0x184e26285b88567 0x1a7a46cc47f0dfd)) (q (w 0xefc3c4469f8f32 0x235c46dc7050f33 0xc34253865491bb 0x45c09d430d8936) (w 0xac0864107820e 0xbba015c1070bfa 0x41e11f82f5118a 0x1e62086c7dd05b9))) (q (q (w 0x10bc08441178772 0x6600c86d08213 0x126e14182810e2d 0x1a2a1efc66107bd) (w 0x172a194c4b70652 0x79443444a78556 0x17f646a8704896f 0x1b5a330c12f08b1)) (q (w 0x1982345c1f103de 0xa8c16e46618af2 0x165c2ec4717834a 0x794153479989f2) (w 0x1f760c1865c854f 0x1fd2061c0c30495 0xb7a3fac58704ca 0x224a061c2990186)))) (q (q (q (w 0x11fc3c748c5885a 0x7c42a748df88ee 0x2014429437f86fe 0x20160f282ab10d2) (w 0x80a400c1b91001 0x6bc44548e183d6 0x187c33248e3895a 0x9241258485014e)) (q (w 0x187e2588892814f 0x23960eb828105e9 0x239e2d387d50a21 0x12c43ed86bb0b4d) (w 0x1f5428948e98c3e 0x2292475c7c10fab 0x21920ecc1d906de 0xdbe08781af0952))) (q (q (w 0x22960fa81f705fd 0x172a250c4a11189 0xd2439448c58a76 0xc5c1c548ed8d52) (w 0x23c606a809491df 0x7fa41bc1f3106d 0x72a479c1ed04ee 0x3fc0b041cb83be)) (q (w 0x77e0fc88ba82c3 0xc6a0b0c19502c1 0x1ae2001c0030cb2 0x15341c645418a82) (w 0x2241fc86ce8cb3 0x7c40f782fe9177 0xc5a447c203111e 0xd2418b48339066))))) (q (q (q (q (w 0x20c36b4349871a 0x1a0c317882691eb 0x76e0ed82f4904f 0xe8247bc4a90a25) (w 0x162c40a43a18112 0x23e61bb838a8b17 0xea2c4c5890b15 0x110201dc6110c1e)) (q (w 0x14e4225458b897e 0x1c404a460f909a 0x18461d2839f01c2 0x7d42bc812f044d) (w 0x23f613482dc91f7 0x10d234ec2810d39 0x8b42be48ff860a 0x1f0415087e89203))) (q (q (w 0x24161fc87f89207 0x11742b384e91101 0x24260948146920f 0x222e25284711115) (w 0x2052485c639112d 0x169a273c4eb09ce 0x1c2440a890d8b06 0x127448647098352)) (q (w 0xa8c1528814893b 0x243e29c8434921b 0x225a488c5850b51 0x13a434949139076) (w 0x2144074693909a 0x24560708094901f 0x7a1fdc3fb112d 0x12c43ae49178096)))) (q (q (q (w 0x1174349473b8e76 0x160c25185a68ebb 0x46c29f844c9233 0x11ac2be491b90d2) (w 0x16c28b491d8ac2 0xd3401a405980b2 0x7741228146806b 0x24863158614923f)) (q (w 0x1f02491c67d086d 0xf5c48849258f92 0x160c24f85a69223 0x249e14587f28b07) (w 0x92a0acc4bd02b1 0x15cc3f8492984c2 0x66c08247f18b32 0x89410e419b832e))) (q (q (w 0x8960f68846843b 0x1a60a380690291 0x1fd2423c0db012d 0xad417647f58ab2) (w 0xe2c04182fe9257 0xaac429492d871a 0x24c614188ce925f 0x7fc33ac1ef0ce9)) (q (w 0x12943ae477d8efa 0x1d4423475d8b02 0x16bc29685aa80eb 0x16be0fa886a8b57) (w 0x87a409c1f51025 0x19d2423c12505a2 0xd241c7467583e2 0xc262ad83088693)))))))) (q (q (q (q (q (q (q (w 0x21ae11180df043d 0x1f020a4c01f0291 0x1a40a449338f9e 0xe420a4c12100d3) (w 0x244094935862e 0x24de09184589027 0x14241dc83b10a5 0x472458c8231162)) (q (w 0xc7208ec04b003e 0x12fc2dd431d804a 0x12a40d185129273 0x1d62bd80749277) (w 0x24f615a81f3043d 0xe2a11ac2351001 0x1a042d6480191fe 0x23fe26185ba8b5b))) (q (q (w 0xc7a49fc4b90881 0xd340214025804a 0x1a2e0f6868a863f 0x1da237ec5970df9) (w 0x15d442345e98bd2 0xc2623083088ed3 0x187a230c5570b05 0x159448045838aae)) (q (w 0xf6613283d88c3f 0x1bb2409c0071025 0x155c47446ed83f2 0x23a62b6891a908f) (w 0x139a445c5571115 0x156c18644e786b2 0xae117802a861b 0x13820dec1bd0e11)))) (q (q (q (w 0x1ffa117c4d9065e 0x7ac33a44d986ee 0x12f427b849689c3 0x18441a4449782b6) (w 0x7e444c44f786ee 0x1c2642788688ab7 0x1682077c62301dd 0x188e46683330662)) (q (w 0x87c082819705a9 0x7b43f947ff90d6 0x123c45c427984f2 0x1abe2ce86ae891f) (w 0x21437a83b90e99 0x22660f68204909f 0x812023c0470d21 0x81233ac675109e))) (q (q (w 0x43c31846918d42 0x13d2350c5570962 0x19fc2d984370a6a 0x1b0441f484f88f6) (w 0x2ae13e80ab0b3e 0x169a360c2ab0e8d 0x16f23a3c52b0a66 0x10f241fc5bb069e)) (q (w 0x117439a48b9894a 0x1ee222ec7330e6e 0x1eca480c46308e6 0x117448087b108ce) (w 0x240626a800c88bb 0x246e26b84c30019 0x37434c819b05ad 0xadc42186af0b3a))))) (q (q (q (q (w 0x7e4020803d001a 0x55c00380ab04fa 0xb5e2608900807b 0x1d7439a469982f6) (w 0x1cce39987370e72 0x1c44d81d10385 0x74649288548387 0x1bb22adc1230ab5)) (q (w 0x2ac13e8041007a 0x7e4493403d800e 0x7160e281728083 0x9f40038157007a) (w 0x55c01e817a9087 0x14d4106490184fa 0xedc3d049258a7e 0x2fe1a780be876f))) (q (q (w 0x104480891b076d 0x4121dbc0070156 0x1e860fc8157025e 0x9f40fc824703fd) (w 0x1e863d088430ab6 0x5cc082818f03c5 0x84c29b820a83c7 0x44418788b88417)) (q (w 0x1e5a088c4730aae 0x225c3d187bb0612 0x7fa109c42507f2 0x4140cd8135042e) (w 0x1bb40ab827d03f2 0x55c35780a90386 0x2ac006827d007a 0x1cca10bc7a1000e)))) (q (q (q (w 0x66c0cf81350d62 0x55c0fc8173020a 0xed43c9419b8526 0xc3e1dc86f88613) (w 0x5cc082818f0269 0x9f40ab803d03f2 0xf40b94135826e 0x1cca357c27d02ae)) (q (w 0x5cc376c19f038e 0x1c9c39187390542 0x93c2cd80a90386 0x55c01e869903be) (w 0xedc13e80070156 0x9f40cd4733826a 0x66c267817a8337 0x1a641db8217026a))) (q (q (w 0x9f401e80ab02ae 0x2fa09ac0070e66 0x4d40e1817b0152 0xf4399889b0322) (w 0x85c13e800702ae 0x1c0ab803d038a 0x1d743b740a984fa 0x2fe3b5876d0ee6)) (q (w 0x1eac31c86b70425 0xecc35186a501ca 0x8dc437857d0fda 0x1a4c3d8879d0aae) (w 0x84c45441358b02 0x1a9407286390d6e 0x21bc2be87ed0d46 0x1edc3d18557046e)))))) (q (q (q (q (q (w 0x3941704135826a 0x18e43ec86b70426 0x1a8c35686a50f5a 0x155c2b3857d0766) (w 0x1ecc3cf87b90f7a 0x17dc05f8135046e 0x1bb424c834f068e 0x210c0b9817b033e)) (q (w 0x1c055869908ba 0x85c1db85a30082 0x2a416481c30d62 0x2fe13e803d02ae) (w 0x4d60e384cf02f1 0x5e648e88550f75 0x6462ac85570f35 0x13a442a86a70a25))) (q (q (w 0x66e39c87350e6e 0x139a0e2c87d0f45 0x1e743bf82a507aa 0x5c0e284e90eda) (w 0x18740a085a50a26 0x1a94355862f0d6a 0x5e60c881790d5a 0x5e40e2c3090f3d)) (q (w 0x126402981150336 0x5ec0f181050452 0x15fc357819f03fe 0x2fc421829303be) (w 0xb240e1813508ba 0xce40fc80a90d62 0x1041db8191042e 0x2ac0ab803d0d32)))) (q (q (q (w 0xf63d0827d000e 0x15f2020c245102d 0x14e0f286c10fca 0x22e0f3808b0421) (w 0xff2054c2410c15 0x2ae2a9845f0c0e 0x218205fc1b11029 0x15ec3fc4135848a)) (q (w 0x646042893082f3 0x1b020cdc2850b81 0x46c10541b183ca 0x78e13d82008387) (w 0x79e38183bf0f0d 0x4ca109c269108d 0x1d410e413381fe 0x12b42d34075843e))) (q (q (w 0x12ac1ee85aa842f 0x6cc25688ea84fb 0xb86237861e8593 0x30c2d483c50379) (w 0x1f6435a824b05ba 0x8cc2b743098c82 0x8b414a82dc8673 0xede13d881e868f)) (q (w 0x11760d9825b068d 0x224a2acc1f30445 0x10da2b7c4a908e6 0x14ac2b7443788e6) (w 0x167424b45358a6a 0x102e0cc840a892f 0x1422b7c8330715 0x79c15b405183ce))))) (q (q (q (q (w 0x7360f381cc856f 0x20e20e3c1e7038d 0x79c16945f783ce 0x181e0f3882285a7) (w 0x18d2006c1e70019 0x79c0fd460b83ce 0x2e0f3800a83f7 0x72a083c1e7020d)) (q (w 0x79c45841cb83ce 0xb5e0f382d68c6b 0x178234cc1e71235 0x79c01e45e183ce) (w 0x79e24a8104807b 0x87224ac915073d 0x221a10ec0210046 0xd52295c5330a56))) (q (q (w 0x135422146a7801a 0x134441746af8626 0x3417f46b187e6 0x1b0618983370016) (w 0x1a26005800d0d11 0xddc2a788a511f1 0x3432346ed87d6 0x1b0422247038016)) (q (w 0x11e4237878e8e67 0x1ecc23a87928e6b 0xfcc34447378e6a 0x1a262cb854e87e7) (w 0x111a39cc611071d 0x2243bd475d897e 0x1db6280845a8ed7 0x1f723b7c12900d1)))) (q (q (q (w 0x1f542d347738906 0x1dfe0e587c28ef7 0x6a614e81a905b9 0x178a14ec00b0cf1) (w 0xe9a3c3c5990812 0x166400643a78b2e 0x3414e47978b2e 0x1e7604188cc853b)) (q (w 0x4a43cfc1eb0ffd 0xb1c11347a18482 0xc5a163c5790262 0x9fc26947a3869a) (w 0x1eb62a886168f57 0x1ec611b81ab05c5 0x199407380eb0c05 0x9ac48889190f62))) (q (q (w 0x15c07747b38aa2 0x1ede2c688c880af 0x171629c85c50899 0x1ed234dc3030d35) (w 0xdca3dac5510aa6 0x99c3d847b98d1a 0x10ac231858284cf 0xecc1dd87888b07)) (q (w 0x1eee0a781048767 0xb523dec1b90d7d 0x134027821d0ab2 0x412011c0210046) (w 0x16bc3ff804d849a 0x154c3cd404f8242 0x18e4384421d8aaa 0x249412a45598fc2))))))) (q (q (q (q (q (q (w 0x46c23585590386 0x78a12ac6850fc2 0x14e449141e383da 0xfce1f283f28e13) (w 0xe823cdc8c50419 0x11ac228861b0632 0x18642e843a18236 0x173c36486c70b6a)) (q (w 0x21322e8c2a109d2 0x186408d84670b8a 0x171640186c50c76 0x23a230cc4bb0d3d) (w 0x119c42685c50c6e 0x14ec434446789d2 0x2c2233c5c508ce 0x16242e540dd81ba))) (q (q (w 0x9ac16f458989ce 0x7e42fc40ed81da 0x17e61a584da8b8b 0x37612880dd04ad) (w 0x16340a588bb0b99 0x10e4297843c8297 0xa8423385d08873 0x154c2be422b8456)) (q (w 0xd641ab85ce887b 0x119e22f888086af 0x183a297c31711f1 0x174627486850c72) (w 0x215a307c4b11205 0x135c2df46378af2 0x2fe48c80be8c77 0x20c2226c1890899)))) (q (q (q (w 0xd723eac1eb0482 0x1c54390803d00fe 0x1c5601e88d286bb 0x1c2c3eec4750dfd) (w 0x1fb611c87108fcb 0x1fb41db82390ded 0x1bdc47986f2876f 0x1bdc13b86f28fdb)) (q (w 0x207e2bc887e8fff 0x20b4258868107f9 0x1a0627488ea87fb 0x72c0a34823895a) (w 0x20c62bd81eb10d6 0x21c40f1891705a9 0x87c011877f1062 0x7ac094886b0446))) (q (q (w 0xbf422540238af2 0x117c3c741e385f2 0xbe60d988f68447 0x1bd21d4c3a90e0d) (w 0x4840a3477f845a 0x20ce11c88d49063 0x84a164c2690591 0xd7443a42138856)) (q (w 0x20e6018814086bb 0xbf617b82fd0869 0x47a1aec35d0e41 0x2740a1472181fa) (w 0xea61d486fe813b 0x2132353c00b0d4d 0x1194150861f116a 0x215e12f87bc9087))))) (q (q (q (q (w 0x1caa00bc01700ad 0x11e437f4057876a 0x172c28682dc90d7 0x1acc35e86390fb2) (w 0x3ae07582e28a1b 0x86010809300a1 0x249a099c1950265 0xa04448419583de)) (q (w 0x21c6142804090df 0xe9a3b6c5710ed9 0x15cc3c343a78ae2 0xb1e0f982c68f0f) (w 0x1df21f9c3eb07e5 0x9dc41a477d8506 0x2ae2b080aa906b 0x1e82170c55305c1))) (q (q (w 0x8a41db47a18af2 0x17462b385d0876f 0x213a433c55710cd 0x15440e8484f8aa2) (w 0x14e2b5805283a3 0x9523e5c5510f95 0x7d402742558ad2 0xe8611883a0809f)) (q (w 0x2fa1abc3570b11 0x159c11540bf84d2 0x15a6252884e8457 0x1bb2029c55100a5) (w 0x8c412a45898af6 0xe862b683a084ab 0x1e6a05fc1a1017d 0x18e43f084eb0232)))) (q (q (q (w 0x68624c85be8233 0x207a2b6c00d1199 0x11a411146ed8482 0x1a9435a89328447) (w 0x84e23182128f37 0x19e2231c341014d 0x21d4379484f8106 0x21f612f82690dee)) (q (w 0x1d8243fc8750ded 0x20433c48818996 0x221e2cf800c8103 0x167c448c6c10715) (w 0x3aa449c5490b3a 0x16543d548a9836e 0xc5c1a581768f57 0x9a430743178f46))) (q (q (w 0x12bc486460f8aae 0xebe1d787a69163 0xe4a007c083001d 0x1f840a543938f46) (w 0xebc3c9414b8c72 0x10c6218844a875f 0x10fa3d3c59f0d81 0x16742a7443f898e)) (q (w 0x12d425186649173 0xd041e187728947 0x1332332c7c10c2e 0x196410244cd851a) (w 0x16442c988908cb3 0x160444447738a92 0x165413d85be9123 0x1600286789177)))))) (q (q (q (q (q (w 0x1702011c2410045 0xa3c45588819102 0x6cc086857c918b 0x4362a9855f08de) (w 0x1bbc37987150ded 0x21f4135826904be 0x54c42847158e22 0x2c2b6415383d2)) (q (w 0x66428241e9866e 0x1fa42d341998926 0x7ac12082028927 0xb5e16b84468adb) (w 0xf7a19cc1e50671 0x1b0421f433d867a 0xf643f380ec87bf 0x23c3d440ed852a))) (q (q (w 0x10fe263852887b3 0x24b23d4c5610ead 0x11c1b947e98eee 0xddc407404786b2) (w 0xdce1df879486b3 0xd961b2836706ad 0x203e0f5823f043d 0x5a60bf81690381)) (q (w 0x1f6412480c305ba 0x1f2c35186ad0c82 0x169a43ec5870fde 0x92406182dd02d2) (w 0x1a9432087d90d6a 0x5a62c386a30d5a 0x1a8c35683090d49 0x97c2c385510fde)))) (q (q (q (w 0x23262cc83d08613 0x233611c82370de1 0x2334393823b0df1 0x16ac2c3873a8e4f) (w 0x22fc37c473b8b52 0x23a61ac86e291a7 0x1b8a384c7090f95 0xa5425b48f786ee)) (q (w 0x219e2588866896f 0x22a448888b10f95 0x1ab43ec858104d6 0x157c2be86a50d6a) (w 0x20c43a48b188ee 0x24361f5838a9203 0x19fc2d985350af9 0x16542de491588e6))) (q (q (w 0x16f42c98698922f 0x61c2e5491b8b82 0x15f20c3c2ad0492 0x65c0af42ad88de) (w 0x102c082415f849a 0x65e40c89370246 0x936146869902f9 0x102e2a9845f0f8d)) (q (w 0x1b0234cc84f0401 0x162e1c683790b16 0x111c3ae84d10539 0x162e1c683790b16) (w 0x162c3aec5b70881 0x24b22c5c1ef040a 0x7c41bd82050eba 0x6f23aec6cd0cf2))))) (q (q (q (q (w 0x244416e82df01ce 0x10c627284308f8f 0x1d7213cc2790ddd 0x3342e6458b8b16) (w 0x1eea066c2af0496 0x16d41068249022a 0x1bc23aec1e50c8a 0x205c34c47bb91b2)) (q (w 0x1f5c435870e8d33 0x24da3ebc7dd0e16 0x39449684230a32 0xa7448183e107fe) (w 0x110449f8499098e 0x15dc1bb86f10e1e 0x1bfc371847f08f2 0x1c542fe86dd0d9a))) (q (q (w 0x15f43eb87e50e22 0x65a263c6f50abe 0xe1c427857703de 0x65e222858b0dc6) (w 0xe1e2bb83770fd1 0x1c2c1f587730dc6 0x1b342a885530e22 0x13642e2884e8a33)) (q (w 0xddc0a586f70aee 0x1b7428c84c70d46 0x1bd415086e30bfa 0x19da2c5c6cd0abe) (w 0x1bbc105826b0316 0xfe436783590112 0x1c442c088970b96 0x1b8c1d683770b16)))) (q (q (q (w 0x1a8c3f086390dfe 0x1b2c37a82a1098e 0x10342af86cd0e02 0xd662fe86dd0a32) (w 0xb743e0850b0cc9 0x1f6435a88970b96 0x1a8c35686a50c72 0x18f2206c5810abe)) (q (w 0x131e1c687bb0482 0x60c02e80e706d5 0x12043ec82dd05be 0x16a414e86bd0a1a) (w 0x131c1e983e107d2 0x1b2c2718661109e 0x15f42c083590e02 0x1bec224826b081a))) (q (q (w 0x17f436e85190abe 0x1eec12089088307 0x1b243ec82dd033e 0x10342be81830b96) (w 0x1464224855f0df6 0x16041ac85fd0dba 0x1ad43d9418384d6 0x1ab435284b50fb2)) (q (w 0x1bcc3dd857d0f96 0x87c0fe886302ae 0x213c04188fb025e 0x15e438086fb0d96) (w 0x1bb4378826b0166 0x23dc1c6436b83d6 0xa6c37b836b081b 0x16040c182930546))))))))) (q (q (q (q (q (q (q (q (w 0x157c36e851906b2 0x2164387436b8bfa 0x153c457870b070a 0x12042ce85b31162) (w 0xfa42d4829d0d72 0x1bc41b583d307c2 0xa4c14d86ed0dee 0x1bec365826b0306)) (q (w 0x15e436e85190e02 0xd640f585fd0b02 0x60c47486ee8307 0x60e38885fd0dba) (w 0x8c38781970e69 0xd6416d85c30f76 0x24b2011c5fd0306 0x65e2fe83770d9a))) (q (q (w 0x170c0cb85c50f41 0xddc1ac857905b6 0x60c36e83eb0dc6 0xf437941978bfa) (w 0xe1604285fc86d7 0xe14240c4d90dc5 0xe162fe86dd0306 0x1bcc16e819f0499)) (q (w 0xd3414d866d04ba 0x17142c987610dee 0x1b8c1bb88f90b12 0xe143778481109e) (w 0x1ab43ec81970de2 0x60c1f580230afa 0x157c36683590af2 0x8e2fe86dd0a32)))) (q (q (q (w 0x1bb4427804d0f41 0x1a64101812903d6 0x1c9c11686f503d6 0xb6c2e180230452) (w 0x195c33440238bfa 0x60e2ce87a6809b 0x129a0cbc46d1071 0xaac0a5424d8b1a)) (q (w 0xe160dd814086b3 0xcfc21c446d805e 0xe2a0b7c4b302de 0x3400582ff0606) (w 0x2c41274337866e 0xcfe03888f0849f 0x9f440a81bd01d5 0x1f1a075c49d1222))) (q (q (w 0x6a413e80eb053e 0x8e011870c837b 0x17fa240c4b10b59 0x92c42880a10146) (w 0x12042c144a78b1a 0xa2c3d744818aae 0x12d63e485aa8967 0x10d2263c1ef0fe5)) (q (w 0x11c62ab84a508e2 0x219a26cc3bf0f21 0x99c32586b70d6a 0x99e1358477021e) (w 0x1ad435b810f10cd 0x31c0c480168a17 0x1f6416e813b0286 0x104419e40178c5e))))) (q (q (q (q (w 0x1f2c2d585170b0a 0x1a9435a84ad093a 0x4ee2be86ab0c3a 0x169a0c4c4d90e19) (w 0x1c8219ec24b0fee 0x60402e81391242 0xb7c10682490186 0x1f642da8645068e)) (q (w 0xa540f2822d0aca 0x3bc48880be8823 0x26c062840f0382 0x604287813900ba) (w 0x16a41a0834705be 0x15442c3825f0b4e 0x8b42b2820d041e 0x18204dc29503ca))) (q (q (w 0x13d423f8139062a 0x18a43338027023e 0x205407680b5016e 0x121405387d30caa) (w 0x1bc1e2818501fa 0x190412582490196 0x83404d86490ca2 0xd0414a81e5041e)) (q (w 0x104435e85a70b52 0x97c11685650fde 0x118a013c5510b0e 0x16a403783c5016a) (w 0x92c06182df0f96 0x1f6420886b5041e 0x1ab435287e10c82 0x8b42b285510d46)))) (q (q (q (w 0x161c12f829503ca 0x2d6120814880c3 0x1f2a05bc23f11c1 0xafc2f040bf8962) (w 0x1f2a062c2f505de 0x2112076c5650466 0x8c427a40ef903a 0x47e131821681fb)) (q (w 0x46209cc2630495 0x179441741198562 0x1f6413581bc8303 0x6f635286b50d5a) (w 0xbbc17a81e1056d 0x85e13a8916841b 0x47a13ac28911fd 0x12943e5411f8b0e))) (q (q (w 0xafe1d7870e8563 0x1c00283bf0dc1 0x1e25d87d0800b 0x62218ac6410491) (w 0x112401243af8f86 0x103e2298188804b 0x622208c4fb0311 0x11640c4445388ae)) (q (w 0x116622d818888af 0x62222dc4490a09 0x15dc0c444638af2 0x13662b88188893b) (w 0x622094c1290311 0x140c0c444fb8a02 0x13f627e81888a03 0x622097c12f0311)))))) (q (q (q (q (q (w 0x11540c441238246 0x49e093818888ab 0x622098c1310311 0x22540c4412d825a) (w 0x141637e81888a07 0x622286c6610311 0x125c0c4450f8ab6 0x14663b68188892f)) (q (w 0x6221d3c3a70311 0xb1c0c4455b8ede 0x15c640f8188858f 0x6222bbc6ed0311) (w 0x21740c445798c6e 0x6261c381888b07 0x198a0ccc4490331 0xc0c1dc86e7121a))) (q (q (w 0xe1e002867905fe 0xe92224c55f0fdd 0xfcc19b43a5892a 0x125613d891687e7) (w 0x19e42c2c3bf06a9 0x162e33a87188b13 0x142253c261094d 0x1415b4051800a)) (q (w 0x73600281cc856f 0x71a0c9c0050325 0x142fb41c7800a 0xb4e00282d28b5b) (w 0x1b3a2dac0050c0d 0x1419545f7800a 0xc0e00283028657 0xcc2199c0050665)))) (q (q (q (w 0x1417f4331800a 0x17fe002860a85ff 0x41a056c0050159 0x144474107800a) (w 0x72e00281ca8c0f 0x18d2305c0051149 0x144964629800a 0x188e00286228c6b)) (q (w 0x1e722f0c0050bc1 0x1434d4637800a 0x52e002814a8c8b 0x6221acc00506b1) (w 0x141064189800a 0x1600280c4841b 0x3161bb849d0a9d 0x8ba328c3bf0f25))) (q (q (w 0xf406e422f82ce 0x1c3a01ec00902ae 0x5ac0a046518ca2 0x1ac028413f827e) (w 0x5ae177818f01aa 0x4bc28688a1043d 0x195e45a8756831f 0xb7a330c4bf105d)) (q (w 0x153a331c29901ce 0x199e231866583ea 0xd4a279c82709e5 0x13619d8311009a) (w 0x1852188c123123d 0xcee0158141005a 0x16042b0845f017d 0x56c260817a8ceb))))) (q (q (q (q (w 0x26e04d87ee8cef 0x13c20bbc16502ed 0x1f8a278c0d501a6 0x14a34cc1cf0502) (w 0xd1a34dc46b0236 0xa0410046cd84be 0x1d72367c23f03d6 0x17cc36e46e18556)) (q (w 0x3d607a86dc8be7 0x1b722f7c5ef0db9 0x17c436e45e78bce 0xfae1f586dc8be3) (w 0x1b722fac5f50db9 0xfb436e43f187e2 0x17ae2f586dc87db 0x1b721f7c3ef0db9))) (q (q (w 0xdb436e43e987d2 0x105620a86dc86db 0x1b72201c4030db9 0x101c36e44018802) (w 0x101620286dc880f 0x1b72209c4130db9 0x106436e4417882e 0xdc61b886dc8833)) (q (w 0x1b7220dc41b0db9 0x107436e43e187c2 0xf8e1f186dc883b 0x1b721ffc3ff0db9) (w 0x3dc36e40f381e6 0x10a621486dc81ef 0x1b7220fc41f0db9 0x109436e44238846)))) (q (q (q (w 0x108621086dc884b 0x12213c4270db9 0x15ac12640058486 0x35e06b84f0849b) (w 0x198a236c47d08d9 0xcb41ef44f184ba 0x4662b5811887bf 0x61a066c58d0199)) (q (w 0x160405f41878b1a 0xcf62c3833c817f 0x1f1a0a5c56b0295 0x97c43e466384d6) (w 0x73427e85268dbb 0xfac2de46e780a2 0x1bf620185d88ddb 0x1c063c283bf0e01))) (q (q (w 0x246c2c887730bf1 0x1e622fcc5bd0b82 0x107a386c5730806 0x107a036c42300da) (w 0x1fba39ac36d07d2 0xc6c218475d846e 0x19c4337865b0caa 0x100c1cf44318e02)) (q (w 0x342c4466f8ae6 0xbfc22245898016 0x164c2c8800b001a 0x8c4402476d90da) (w 0x1dce07b85b48edf 0x18523c2c36d0851 0x1c0432f46158e02 0xe5e38083968cbf))))))) (q (q (q (q (q (q (w 0x1952301c7010c05 0x1c0430046558e02 0xc36380830c8c03 0x2052194c7010651) (w 0x1c0415947918e02 0x29e38080a68567 0x6fa01dc7010075 0x1c040e041bf8e02)) (q (w 0x1e6638087d28383 0xc22251c7010945 0x1c0445843098e02 0x198e38086628f3b) (w 0x5a2075c70101d5 0x1c0436e41698e02 0x129e38084a68dbb 0x18209dc7010275))) (q (q (w 0x1c0401340618e02 0x5e3808016804f 0xcea0dec7010379 0x1c0404d433b8e02) (w 0xfac33081e88137 0x19ea0f4c76d0d62 0xf843a54661895a 0x63407546b187d2)) (q (w 0x18743a385130276 0x12b435286ab0d6a 0x31e13482e3018e 0xf0c06481b70f21) (w 0x32644b82dd05be 0x4e60f282ab0271 0xbc209dc5730d11 0x153a0dbc0f703c2)))) (q (q (q (w 0x1122380c1eb08c6 0x1d1e11d888311be 0x8ec23584491105 0x1cce49f87328e97) (w 0x8fc3b147a187c2 0x1f6437288ad031e 0x1acc35e863906b2 0x1d6438e82650b4e)) (q (w 0x110444980850932 0x18d40c4838d03de 0x1b8c1bb849d0f42 0x157c2c088af0f26) (w 0x8ec2a8874b1106 0x1d1e08b8747077e 0x17d407b80f30dcd 0x1d2e3a387128dcf))) (q (q (w 0x8dc13584610f39 0x195c426479d8aa6 0x1e862c085510caf 0x17720e5c1cb0a4d) (w 0x1b723d3c5730806 0x21a436682df00ba 0x1ab403087e10fb2 0x15943f782950d46)) (q (w 0x3d417846cd83ca 0x109a139c2730dbb 0x154415647b386e2 0x8b4384861e855b) (w 0x1862384c5650aa6 0x1db430946198996 0x6f60de82e08f77 0x14e4156867d086d))))) (q (q (q (q (w 0x15a435c85a50a66 0x3dc0284437894a 0x71c292453381e6 0x9ac3ef875c8cfb) (w 0x1f1e13588768f87 0x19f23e4c363083d 0xadc2e5837109c6 0x1a8c31c82930572)) (q (w 0x97c36642b98b02 0x159411887ca8d9b 0x1594118857c8fa7 0x1f76146880c8faf) (w 0xca23efc2651221 0x187c242834108be 0x9243ef85a90eae 0x193432086b50b66))) (q (q (w 0x15442c386490c96 0xa54116856503ca 0x96c14d810c8653 0x4c191804c821b) (w 0x50c21c851700b2 0x4e254810f035e 0xbb417780f30bc1 0x1adc0094059848a)) (q (w 0x1ab435286970c5e 0x161c3e94013922a 0x4c2be425b84c6 0x1e62009c46f0aa6) (w 0x12051c0a3014a 0x6f2002c5b501ee 0x171c1e341bd845a 0xec25380a307ae)))) (q (q (q (w 0x231c00a80cd09ce 0x23ac29f853d00aa 0x1284084816f0872 0x238c42386a10a6a) (w 0x12a408781af08e6 0x18e432082630b02 0x44c185843a802b 0x108c1a284268077)) (q (w 0x42613187cc80ab 0x149a05fc55f017d 0x8c434d411386e2 0xc8e15b825082df) (w 0x41c49580d70399 0x109206bc23f04de 0x1544471434587a6 0x22aa1e3c58704c6))) (q (q (w 0xfe43e443d787ce 0x1f6406388fc87cf 0x31e2a887ef0d5a 0x1f6c21c804d0a2d) (w 0xfac2dc404d8c3a 0x11ce32a87b88877 0x24d2242c5f511c9 0xfac3d544a78106)) (q (w 0xb6016838489cf 0x5d422381d5063d 0x56c13884c10cee 0xc7e1b4851482b7) (w 0x19ca1b4c77d0e31 0x12067c0cf0c02 0x17d417640058bea 0x1612181dd000a)))))) (q (q (q (q (q (w 0x1bc2195c0830655 0xe1633c86f910e2 0x130637c82450de1 0x20213cc2790e09) (w 0x20637b86ef06d6 0xc0a05dc0bb01f1 0xddc337436b86f6 0x17d43d985b48a2b)) (q (w 0xd2c01f81768a6b 0x194c16f403f865e 0x116618e845882ef 0x153a06dc0db07a1) (w 0x20ec08f41e783ce 0x17d429982f28a7b 0x18cc33f80148b8f 0x224435986bd0d72))) (q (q (w 0x1efa00ac2630aae 0xe02300c8af0e96 0x3fc28c839907d6 0x57c08180090a06) (w 0xe9c27d85050bb2 0x16dc2c8833509b2 0x40e1f2885a81ff 0xf942c983790add)) (q (w 0x1e7438b80c882bf 0x3262a882370c2e 0x90410188130c6d 0xcd61bb854503d6) (w 0x112c227818b0035 0x17e02f81be8703 0x73208ec11d0b8d 0x5ac17641bf81e6)))) (q (q (q (w 0xbbc0df82ec82d7 0x8ec46841bf8bea 0x1db42de439988fe 0x159423587fc874f) (w 0x10c6218836087cb 0x17e289805f0a21 0x1f8411884b700c1 0xefc37940618d46)) (q (w 0x140e2fd85f6889f 0x1852282c37706b1 0x13ec2f145198c56 0x159403087ee8a8b) (w 0x113c39e40618462 0x18623b8060889f 0x1b343e584ab0611 0xa540f2822d0aca))) (q (q (w 0xd0405343098b0e 0x32c0378329078a 0x9c12585a70b52 0x19042a8858704be) (w 0x19342d9864b0d6a 0x79432487e1041e 0x9e1168565052a 0x82c1fc80890bed)) (q (w 0x1f8408d82a10ab2 0x29e2f5870c80df 0x1a943e586b7121d 0x154415684a508de) (w 0x83c3b585ce8197 0x159432b853b0ba2 0x83e31c87e109d2 0x18e4107852d1099))))) (q (q (q (q (w 0xd9c28b420f88ca 0xfd40f886448653 0xd9e3f98085098e 0xd9a1e2c57b0cc9) (w 0x164449c4367851e 0x4bc231845887eb 0x131e2c686e088b3 0x163449481530145)) (q (w 0x634226415384c2 0x154c23a803a831b 0x15b40a4884e8077 0x1b9411486f10e0a) (w 0x80a0a4c22d0472 0x9040f585af109e 0x16442c98588889b 0xa2422745178876))) (q (q (w 0x15be32d86148513 0x14442e483d307cd 0x1ae434b86c50b4a 0x9c422743e78b02) (w 0x16de0eb844e8b5f 0x21422e7c4610f21 0x144a2e8c1e50556 0x6bc4114653895a)) (q (w 0x19ce3f5844e8cdf 0xc0233bc36b0c69 0x1c3a34dc00d0016 0xbc223ec6ff08fa) (w 0x1c2a0ebc1d704e2 0x189407842718762 0x158423340f1872e 0x1be443086f6872f)))) (q (q (q (w 0x16fe1f585be88cf 0xe42312c26d0a15 0x113a039c07b00e6 0xf14371407b8992) (w 0x1bd419a86350723 0x1bda1e2c5fd045a 0x9640d986bf04f6 0xa3422744c98046)) (q (w 0x17c438784c90d43 0x132624c85fd0876 0x13241e2c3c50e4d 0x1db42fe82db07d6) (w 0x113c040887e8993 0x1afe134825f04d6 0xede2c68581076d 0x162421a83050205))) (q (q (w 0x16fc31d84990986 0x113c13f810387d6 0x15fc27485fd05f2 0x1c442c686f70a72) (w 0x187435286b70b02 0x14b41db88550d56 0x16fa13fc02308ca 0x6cc28984990992)) (q (w 0x9fc38584e7089e 0xedc42a86ab0c3a 0x16042c687110dee 0x13a42fe852d0afe) (w 0x5e213fc02308ca 0x94c3718025079e 0x134434985890526 0x11942df88bd0932)))))))) (q (q (q (q (q (q (q (w 0xede0f983eb0b2a 0x68437a82a10d25 0x113c0d9827b076e 0x11942fe84e707d6) (w 0x6862ca827f0046 0x21540b0822900e9 0x944129848f0206 0x1a5c14986b70b66)) (q (w 0x13a428986930d2a 0x7cc215855308ca 0x1d62ca85bf0932 0x6e422787d50de1) (w 0x1bd42fe80750366 0x68438585531086 0x1d613d827f0046 0x113c37a87d50e4d))) (q (q (w 0x154c17c82e10cae 0x1194274855f05b6 0x58616d83c48207 0x15b419a8391109d) (w 0x964269844e8343 0x1b243ec87bd0cda 0xbe63b6829b10a6 0x1174227828d09a5)) (q (w 0xbe437881a10dea 0x1c2c3b683eb02c2 0x1f6430e85b30206 0x214c36486c70d8a) (w 0x17f403a86f70536 0x213a03ac27f0046 0x15b41208543009e 0x170c16d81a10152)))) (q (q (q (w 0x1c442a888430dea 0x1d42fe827f0046 0x1ad407580808207 0xa8c15288750fb2) (w 0x1e8437b86ad0d4a 0x1bc446688570c02 0x1b2c37d87150206 0x113c2fe855f0b86)) (q (w 0x1c442a884650592 0x1d601184e900ea 0xa4c2e680251209 0x484371857b043e) (w 0x1bd40f5856d109e 0x1acc114822d0c72 0x157c35f85a70f96 0x117c2a885810bfa))) (q (q (w 0x1e7c42740818046 0x11342b682770436 0x943fd80a90482 0x113c01185c305b6) (w 0x15ec2fe80810962 0x213c10241038dc6 0x1bdc3ff81ed106a 0x40c37a822d0d9a)) (q (w 0x1264258844f03a6 0x1b2c37d845f0102 0x1d438780230bfa 0x1f2c23486fe8103) (w 0x157c11684410932 0x20438585810046 0xffc49f829c8207 0x1b8c012857b0ff2))))) (q (q (q (q (w 0x13c40b41618626 0x15ec1c7884f0482 0x1bd40b086e306ee 0x20438587150206) (w 0x8c2fe85c305b6 0x13e38880750e1e 0x1bda040c8f90dc5 0x173414e829b1172)) (q (w 0x15ec3fc83f907fe 0xddc03786f50c16 0x20418986e3004a 0x17f438a861707a6) (w 0x18e446685510b02 0x1d7435286b50d46 0x13c378846b0abe 0x322037c7110046))) (q (q (w 0x127c257855f04d6 0x1bbc04284b28193 0x1b2c37d80c90207 0x1a8c31c85fd05b6) (w 0x1a9435a86ad0fb2 0x113c235855f0eba 0x1bc42c0870b0426 0x8c388804f00de)) (q (w 0x169c13581028193 0x1c2c109844f0192 0x16042fe82db00de 0x1d7435286b50aa2) (w 0x13c378846b0abe 0x202027c7110046 0x13c2fe830507d6 0x1c2c087840a80df)))) (q (q (q (w 0x17c426687bb089e 0x1bc4466806f07d6 0x1c3c01185fd0abe 0x1b8a037c04f00ea) (w 0x206214836d0a5e 0x4dc2fe83830291 0x204072817700de 0x1c2c14d855308be)) (q (w 0x23143dd871b0dee 0x157c2f884cd092a 0x1d438780230bfa 0x13c2fe83eb009e) (w 0x13e2f886128047 0x1be25d84cb0b11 0x145403ac3b50e09 0x1bfc2b187070193))) (q (q (w 0x1d2081c55f0e26 0x1b42cc829d07d2 0x174c2a741498bba 0x89c1cd80210292) (w 0x1c1c2ae810308aa 0x14040f586ff0ac6 0x157c389856109f6 0xfa428686348043)) (q (w 0x165c14e83b50e0a 0x842f187870a92 0x157c38985610aba 0x8637f85630e0e) (w 0x15842ea80c500e9 0x1bfc0f585630e0e 0x1b2081c55f0e26 0x1fc4344829d07d2)))))) (q (q (q (q (q (w 0x40c46a870506ee 0x7ac2b187070aba 0x157c389802105a6 0x40e120855a8043) (w 0x157c38984030041 0x113a010c5630e0e 0xfbc14e414983b2 0x97c184416187c6)) (q (w 0x200c359809a8343 0x8b42b286430c82 0x30c0bf81c08137 0x1740b4809b0492) (w 0x161c01382df068e 0xa54116855104be 0x57c382402783ca 0x131425d829d11aa))) (q (q (w 0x1c4c38785e50996 0x177c2d686f90046 0x17c428483710a36 0x132c25d829d0802) (w 0x12ec14e8401083e 0x1762f881810996 0x58438280a70751 0x1a02ec05d07d6)) (q (w 0x17c41f781610ec2 0x17438980230df2 0x21141428880800f 0x1c4c01186f9000e) (w 0x582003c5f100ba 0x108a02ec3a707ea 0x8c37c409b87fe 0x179c2f98713014f)))) (q (q (q (w 0x113c00983848187 0x170410284d70106 0x1bb41f5854b0ec2 0x1c38788d50e0a) (w 0xa1402e870b0abe 0x17606180230df2 0xa1402e822901dd 0x17601186f90186)) (q (w 0x17602e83eb0bf9 0xa3426181610b79 0x17444287130fba 0x15cc1d440ef8186) (w 0x176420188b282bf 0x584382848b02be 0x1c4c2dd85bd0dda 0x57e061805d110a))) (q (q (w 0x6cc24c886b0a25 0x113c0af82850df2 0x138c003870f01de 0x5843d480fe82d3) (w 0x100c2ec81690b72 0x1c4c2aa83ab0e0e 0x19342d9805d110a 0x96416e864f0c3a)) (q (w 0x57c14286f90366 0x1c3c077844f0186 0x62437140ff800e 0xde446441618f52) (w 0x134425f829d0802 0x154c125870b013e 0x10ec0b0852d0a62 0x16cc07f870507d6))))) (q (q (q (q (w 0xb74324864d0c82 0x96402e88850e26 0x1be40d9827b0dee 0x113c061815f050a) (w 0x3fe003870f01de 0x17444283350a9d 0x1bd42fe816183d6 0x3fc39386f9045a)) (q (w 0x5a60af82850526 0x3fa0bfc5730dc5 0x1bdc0bf822d052a 0x57c14286f904f6) (w 0x1c1207fc05d0e26 0x4c38541819166 0xe0c0b081e90de2 0x158c2ee84010302))) (q (q (w 0x5fc0b487a70e0e 0x1c38780ef089e 0x7ac02e88850e26 0x3be06180ff0dea) (w 0x25c22d80790d11 0x1c9c11087690ae2 0x1bd40f580ef0452 0x1e9c2ee840701fe)) (q (w 0xa140bf81690bb6 0x174389888502be 0x1b4c003c0070186 0x6cc237882a80bb) (w 0x1bfc01280c880f3 0x18e440483a08187 0x112435187e10d0a 0x1b8c06187130b02)))) (q (q (q (w 0x1c4423582310aca 0xefc3c740c380ba 0x65c00880028193 0x4621580c88007) (w 0xf92077c0250a29 0x18d2008c6850022 0x30a07fc2850bf2 0x10f43c740118022)) (q (w 0x159400886a3077e 0x46061846b0462 0xfac3b6804f0f25 0x13e1df81170f2a) (w 0x57e07a828305e1 0x46061804f0021 0xc6c04681a70add 0x186c219801d0006))) (q (q (w 0x22c0f183e508a2 0xb42b287e10d0a 0xe118846b0236 0x85a00ec3730185) (w 0x22bc3b187590b62 0x1454441822b0ede 0x1b8c1f58231004a 0x4400e811702c3)) (q (w 0xa00ec0c3077e 0x7435186ad0c5e 0xe0618011077e 0xa41fc85c91105) (w 0x45c37183770bee 0x114404485390632 0x1a1431c861b07ca 0x8c42b286a30fc2))))))) (q (q (q (q (q (q (w 0x46061811b08d6 0x45c01285150dc5 0xc0088747003b 0xe06183b10186) (w 0x113a008c2d7089d 0x1214227402990ea 0x5a6140844e8187 0x1c7a0bfc2951081)) (q (w 0x1b720c0c6ef011e 0x101c2ff8181050e 0x6062f785df0806 0xddc2b984030745) (w 0x1e420cbc7650ece 0x60413287df04fa 0x224047802d032e 0x1bfa016c11f089e))) (q (q (w 0x1f7c13e879108da 0xb437c818104ca 0x46c272811f089e 0xf74239402d89c6) (w 0x1f7c2d385a90906 0x1bba0d3c58704ca 0x177c20381cd02be 0x57e37c870f0bde)) (q (w 0x246419d81ad008d 0x65c0c0844f04c6 0x69c0af808b011e 0x1ab431784e3005a) (w 0xa9c25b86a50d6a 0xaa414980190362 0x1f84108808910d2 0x1a8c17d811b03ca)))) (q (q (q (w 0x11ac44182090b0e 0x1f8408d81b10006 0x159435185510462 0x17bc3b8402d91ae) (w 0xf6438840478bd2 0x163c3d3876682bf 0x5fc3b8808f008e 0x113a0bfc2930df2)) (q (w 0xbc4261819f0676 0x211441f84170e06 0x23c3bc82851096 0xa9c003858f0116) (w 0x8c410480190422 0x100420181e50aca 0x11c2ef840302be 0x8c40f282110362))) (q (q (w 0x1bb408b40478aca 0x1efc2f98885050a 0xb40bf80470e26 0x18bc00184e308d6) (w 0x8440d884b70d5a 0xaa414985650236 0x8c435187e110d2 0x11e1de802d83ca)) (q (w 0xb602386d30059 0x13c3ca816111b5 0x15f42a88555077e 0x11e118846b0aca) (w 0x11c027c05d0e21 0x8c42b2857d0aa2 0x324385404788d6 0x15f42a98047011f))))) (q (q (q (q (w 0x8c42358565005a 0x11e2748002805b 0x18ac18d801b08a1 0x5cc227401b8cb6) (w 0x5560aa844e8193 0xc520afc175089d 0x21e40bb86490a6e 0x586074823904ba)) (q (w 0x169a0b9c835089d 0xe640a0813f02da 0x1bf2018c0310476 0x9bc0b5413f8ae6) (w 0x5b615a893d106e 0x113a0bac28b089d 0x74c227417f83aa 0x65e13b844e8303))) (q (q (w 0x113a0d3c4cf089d 0x59c14841b1897a 0x5f60be844e8383 0x113a0e9c4d5089d) (w 0x59c0b1417b82f6 0x73e0e7844e82c7 0x136a0abc157089d 0x59c26f41d582ce)) (q (w 0x7a60b384dc83b3 0x113a0b8c171089d 0x71c2274145828a 0x84644d844e838f) (w 0x113a109c5ff089d 0x59c39f41fb83f6 0x86e3e2844e842f 0x113a113c8f3089d)))) (q (q (q (w 0x1a74227422b91ca 0x896112844e84bb 0x113a0acc159089d 0x77c227425f8d5e) (w 0x6560ca844e83bf 0x113a131c86f089d 0x20442274277862e 0xa06480844e84ff)) (q (w 0x1cea143c8b7089d 0x125c227416782ce 0x9d613a844e8517 0x113a146c50f089d) (w 0xf422742918d32 0xa8e367844e807b 0x113a152c2b9089d 0x19f4227415b82b6))) (q (q (w 0xfe01f844e854f 0xe2a0ebc1d7089d 0x5ea154c34b069e 0xd2c1a6819702ae) (w 0xe2c31a83370b42 0x55c06e42b58a92 0x164413a40dd832e 0x65c01e836a84eb)) (q (w 0x20c31142b98a92 0x199c31b856c8593 0xb4e23181eb066a 0xb5e37f83b90f11) (w 0x83615b80f70419 0x10fa16ec15502bd 0x9a43d842f986da 0x7c4041820485f7)))))) (q (q (q (q (q (w 0xc56134850a8613 0x13f42e582930b8d 0xc5e2af858109c6 0xcee0418585109d) (w 0xcea1a3c55f118d 0x31a1a5c029051a 0xde415c40c78366 0xc8c0bf815e8573)) (q (w 0x111c0ab81f90306 0x8340df415f8b5e 0x14cc0eb420d8bea 0x9943e6434d8bea) (w 0xe461328828870b 0xcea07ac0f50e39 0x91e1028247102e 0x26a1ccc3ed0e39))) (q (q (w 0xa7c331409b87c6 0x6a60d4827d01d6 0x17e0c680d100bd 0x63637883bf0e55) (w 0xbfa13ec3bf0de1 0x118c229439b8eee 0xea622f88728743 0x18521dbc7cf0709)) (q (w 0x1a04157801b036a 0x12b429e834709d2 0x47c35986390d0a 0xabe23285610aa2) (w 0x1c721a3c7f30e39 0x49c22b43c5810a 0xf8c1f78702824f 0x9ec25380ae87b3)))) (q (q (q (w 0x9ee08b8006815f 0xf9638183ad0d4d 0xfcc30c83b50d4d 0x21c3c143f38996) (w 0xfac00582850b76 0x66c2f883f107de 0x1f42043c5f107e6 0x17c404384bb0b22)) (q (w 0xcfc3108098810f 0xdb4294409981aa 0x17c4037827b0a2e 0xfac3c285168337) (w 0xcfe03785f104f6 0x107c39480d90175 0xdb40cd833f00d6 0xfac28b843b0b82))) (q (q (w 0x17c4043806f04f6 0x34c057811680df 0xf5c196809b0b7a 0xffc2c9837d07a2) (w 0x1eec00386e307c6 0x21e2f8806f07c6 0x93a04dc2ab0671 0x7ec139815d01e6)) (q (w 0x16dc2d781d7069a 0x2ee23782b0815f 0x12ac1e180d10861 0x744460861703c6) (w 0x15442c0865709d2 0xb22069c4650ac2 0x18440f5823f02da 0x366041830106ee))))) (q (q (q (q (w 0x205c13282af02d1 0x8ec11986d10e82 0x3ec1d883bf0452 0xd4c193836082bb) (w 0x2134334867101a2 0x1a1431c801b1182 0x169c0da81a30d66 0x12b4136868111ce)) (q (w 0x824274858104ba 0x205a00dc1910e3a 0x18e435a80d304b2 0x13d435186a50d0a) (w 0x154411f801b0476 0x15841d883bf077a 0x1caa07dc0fb08ca 0x13a402087490006))) (q (q (w 0x18e435a80d304b2 0x1ea435186a50d0a 0x21840ae419b8aa2 0x66c114823306d2) (w 0xec41df83bd01f6 0xefc119874881f7 0x66e0e782ea82bb 0x78e1e9841d0cc2)) (q (w 0x1640f186870c69 0x11c3a44059848a 0x34c12c80590e56 0xa4c34286390d6a) (w 0x1ea432b86a30d4a 0xefc1de855102ba 0x160423285610762 0x10541cf405981f6)))) (q (q (q (w 0x1ba419b857b01b2 0xccc198830106d6 0x8fc467878b0656 0xc6c068856e81a7) (w 0x18e422588c1109a 0x1acc00084330d0a 0x169c00d81b50346 0x5a4256866f0d02)) (q (w 0x160427480d304b2 0x15842a885a30b86 0x74441400188ca 0xefc1de80010037) (w 0x16400d40018762 0x3ec00d40018002 0x13ec09f40018002 0x14042ef401b8b2e))) (q (q (w 0x1b421185ad0a66 0xfa4353401d8bde 0x9400d801d07c2 0x1b8c20181170a2a) (w 0x31200dc3bf0bde 0x76132875903da 0x25202cc0c5022d 0x1de06f821900ee)) (q (w 0x36404ac12303cd 0x1d1c39582450406 0x1d641c886b90b66 0x45c1bb854b0b3a) (w 0xefc3ca8551093a 0xaac0a540d18036 0x1d64372823301a7 0x1acc02c81ed0e02)))))))))) (q (q (q (q (q (w 0xddc068801d0c2e 0xefc3ca8551022e 0xf4c02cc01b1106 0x1a9c1f6871d07d6) (w 0x941df811707c2 0x742ce875881a3 0x762a886170722 0x14ba06cc189022d)) (q (w 0x45c06c848d0882 0x115a06cc0d1004a 0x14cc27e80990262 0x1b420f842306b6) (w 0x36435383ff0746 0x127408b8377077e 0xcaa068c0d1004a 0x14cc4768457025a))) (q (q (w 0x12942d983e681b3 0x1e4c39b84e3055a 0x1b9411986e701b2 0x157c2d185a1058e) (w 0xcbc196801b1106 0x14cc1df878f0aa6 0x36608b83e90852 0x3643ca806f01fd)) (q (w 0xc4c1a1841f073a 0x34419683e90716 0x45c1bb83bf077a 0x167c15a40d1893a) (w 0x9941e987590b3a 0x129405d867b04da 0x220c2af857f08de 0xfa442f40d98f2a)))) (q (q (q (w 0x8fc2ad872a81bf 0x14142d987490e8e 0x1d641db86b30d72 0x16c4441855f1126) (w 0x1e4c06c878f0f2a 0x6c06885f30bea 0x1caa07dc117077e 0x16cc3a487470af2)) (q (w 0x1d6435986b90a0a 0x1a9c2ce8491003a 0x37c07d83d307c2 0x45c1bb80d90f1e) (w 0x1e5400d88830abe 0x3442fa87930be6 0x21439440d9877e 0x4b608b80fb87da))) (q (q (w 0x18443fc84150e51 0xddc07d871d01b2 0x1c7206cc543022e 0x1b041e983ed00b2) (w 0x1ca41c783ff0eda 0x34430887f909ee 0x150c08b837701b2 0x34c359839080b3)) (q (w 0xf4c3ca87590aa2 0x1ca41c7876d0306 0x4b430884f70e3a 0xefc3728059004a) (w 0x220c2a1811706ee 0x117c0b040598036 0x1d640c4814f0536 0x71c0b982b504ee))))) (q (q (w 0x37c3c78553065e 0x220c2c085a3080a 0xddc1c586350806 0xfa431080850e3a) (w 0x124c149857681a3 0x12c433a872b0e92 0x3a406882670c1e 0x18840f780850e3a)) (q (w 0x1e3c2a983e90c6a 0x160411c837701be 0x2ec3c984031106 0x1884042871d04d6) (w 0xfa419685810552 0x45c1bb80df0f1e 0x1b8c20188830abe 0xd18472)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,7859182238855412375577),(1,60480052191273),(2,1085473625686335657),(3,16979329048),(5,128657491853459),(6,128657491853475),(7,1080981019430133872),(8,1031444174589943852),(9,292188005152428552787182592041),(10,2576175538829464432596203228962822),(11,4828252908898573475156243050080639426922512408),(12,11437801045707047976967),(13,17114341401),(14,63143096698418958984124460934460145693),(15,1179785),(16,12281896984),(17,8523358232),(18,1630311),(19,2535578518974933094288564976680966),(20,12550570028),(21,540417582215828345356596821566431277760518),(22,56628808704041),(24,517278381691273799240357300317092065886233),(25,9740205143287027277828),(26,14228693133),(29,13134536697924534247429),(30,75565907353110007013204012),(31,61964717110181085689552940),(32,106115489931427),(35,572019281995685929),(38,4739062180264293245549874890880678384057319428),(39,1015832),(40,11678236816),(41,38388006927189704282923046),(42,140752388202656),(43,11274985512),(44,9261233905037165920281),(46,2072600),(47,2256101334338539321846096021321689429687438033921717370886),(48,309515537633553322256166625286),(52,12349415590),(54,140752388325521),(55,139104395935840),(57,990909029164474515),(58,14227677208),(59,12819259543),(60,2393611569475892257432680649826336),(61,132507057823788),(64,9445818458608577978528),(67,16980516960),(69,93696104703966974746763283),(71,1867876),(74,74357608821868127359098982),(75,117658348609682),(76,990909028224999575),(77,11437553330685313736729),(78,732891937394506634678812024857),(81,2150123604822501335320604474130436),(83,12885942296),(84,12617965737),(85,486445391383298084),(86,120409073926299),(87,5192893616666198783439038693466156),(90,12282306723),(91,12953510036),(93,37783433399998032055337016),(95,38388006927212794295549997),(97,1085473625417711660),(98,1126018118638256230),(99,20771581038278425460388211274774061062),(100,846773498378551340),(101,37783285803520844957712440),(102,945881095376874730880709836831),(103,262472306053458114634186244119),(104,8228171163522380079129),(107,1153054008711536823),(109,75566055071195379098968215),(110,619035912999743148661295693868),(111,125908377288909),(117,34714232176001168765523986448862612728692754063366),(118,37783433354957085227802649),(119,140202162692199),(120,237703832053155936910694285318),(121,12953329823),(122,12953329692),(123,12953329809),(126,13872514558261773918249),(127,633901773527633390454340886721),(128,1126035160867070115),(129,12282306662),(131,9445818439364976763040),(132,14020088509751603191853),(134,38387564191824435107790893),(136,107599010140682712871411717),(137,1153054011731345553),(139,1736729),(140,124826276857142732424339497),(142,72844901930778956215484585),(143,14020088509751938736173),(145,92919941062758),(147,1108016361962283110),(148,100616656707686),(151,100616522457190),(152,100617059360870),(153,100067035119783),(154,12953542825),(156,777464732678227067134158413850),(157,1148547112025866418),(162,869287647956238380),(164,9445818464105128927276),(169,3501389877225516240667385718849260093448437764),(170,102816082649132),(171,102815814148140),(172,8892389092806341451820),(173,8671001145073579819052),(175,71335072925421716334993452),(177,1053944579064422445),(178,128655344099495),(179,940903345491358851937516093485),(180,12953559084),(181,77378373754336014710923415),(182,9445840957363046514871),(183,4686036001304456126505),(184,103915728494636),(185,1062952328209129516),(186,12684861484),(187,292188911957334104518513066016),(188,999917329072046263),(189,1062952877562101804),(190,1062952877964754988),(191,106114751537196),(192,132503030800428),(193,1130529414847176891),(195,945881095376874730880709836847),(196,1126020867551830118),(198,1376296),(199,63475626727109480623123435406861713510),(200,117110941868189),(201,131403519107230),(202,117108928389164),(203,12685107244),(204,131957435752551),(205,58337681405931763667304492),(208,37782769082997806790533126),(211,132507057627180),(212,4237577169922017671572752252058424405961973766),(216,132507057872940),(219,9445818439365111021713),(222,2535588436701453954906659748028422),(223,1085473625820594360),(224,9298023808194401501229),(225,93695551328666912121233430),(226,16107864176),(228,869295345141883030),(229,9445818464105330450590),(230,132504104607902),(231,106114751733804),(232,4686036004056255135800),(233,130307497500716),(234,8855504637150434525229),(235,77380144655278989422886956),(236,9298226494919463764013),(237,77378373745326615426236561),(239,9224227824150619906092),(243,9076856545638199115939),(244,9298240007368015970349),(261,11437260579666835849238),(262,1085473625686368440),(263,1022603456898510351493946081335),(264,6936818041613072826412),(265,106114751643692),(267,8412679115213833052197),(269,106115221569580),(270,15302557813),(273,15301681255),(274,1126004372997881900),(275,12550864940),(277,9445818439364708139052),(279,1135039063399366701),(282,96718234826097956214775833),(291,7859177769895032406184),(294,1720444884026351671),(298,124826276812123779050692649),(301,37782916828083883503624233),(302,12953509932),(303,125908377247788),(305,106114214690860),(307,37782658398018768581427229),(312,15301640279),(314,1153060608599924780),(316,102809974571032),(317,16980279392),(318,11274887208),(319,15772459052),(320,117110538919980),(323,1058443780108345388),(324,139101174472748),(325,1085496715362746412),(326,842266049990410284),(328,1153027620230996012),(331,96716463916148333211934761),(334,128657491853336),(337,106115154214956),(338,513188349501285400727015396379047804977196),(339,77380144857966262831267884),(340,130306423800013),(342,13872514558261774295096),(345,14462819345579271913478),(346,628949711544928389562671734828),(347,106115691405456),(348,959382731657461804),(351,16107880560),(356,628949711360366354539018993813),(361,1126017017113288806),(363,1736776),(366,8707709982337003806764),(368,1693415589076803639),(380,1153054011127603376),(381,11806479192864682483744),(382,13134604257418583777347),(383,13221773458),(384,13355991186),(385,14161297554),(388,14295728275),(390,7971868421699069449160649796501540),(391,12885598272),(392,1085473624411103334),(394,126035128849273409797201961),(395,7748477227934312649185993428017254),(398,1753287),(399,500956458844291995273170048441107347800110),(401,75564985015906321535680656),(404,111225344855152481691631633),(405,117111747002517),(409,15771910290),(410,1126017018992451753),(413,14295515285),(414,309520072654889869058316320794),(418,1153043564357484637),(419,117110606282780),(420,125358621474964),(421,959369536309346348),(422,8892199942722241806380),(426,10872832072),(427,4259615215970149929737662445656066197924478982),(428,1022603459960732926370650718263),(430,842265492248133660),(431,1144036915530088606),(434,4259615215970149929739173861203024712002945030),(435,16980287645),(436,869295895366516764),(437,14295916706),(438,16174948557),(439,287236245069096510587331256361),(440,16174948497),(441,16912449561),(447,137455464046739),(448,59488916131983744046680402108340305954),(450,14020088509751603191837),(451,16979869842),(456,14020088509750529450013),(457,1026941675614929037),(459,1612349146651205702),(460,14832803868),(461,1126035160867315858),(464,130855172759654),(466,9076766473646994014354),(467,1153060608197492924),(468,13134604257418516668484),(471,6789226074625289551974),(473,1736801),(482,14295408668),(483,37783101295536165739667497),(492,1139539363417997398),(495,1085496168426414285),(496,14832853205),(497,16980353243),(498,128657491935436),(500,14832804045),(501,16980353237),(502,14832803997),(503,16980353229),(507,9298154428528259072029),(509,115457101809206638856880159),(510,38388006922709194668089380),(511,14967070935),(512,17114587355),(513,17114587351),(514,14967038111),(515,17114587295),(518,14765695124),(519,135805726416998),(520,140203907735654),(521,14967087313),(522,17248805085),(523,14967087265),(524,14966988961),(525,17248788689),(527,140752388325584),(528,122060556337312),(529,140752388325536),(530,1153043565163184288),(531,140752388227232),(532,140752254009504),(539,309520072839532967772863930404),(540,13134568226422339960868),(541,1153060609606910165),(548,1693423287269130296),(553,135255903748198),(555,135255903486054),(556,1071974371340607590),(560,1711436585059000380),(561,16577388646),(563,101159365197848),(568,107599010140682713744089156),(574,131948442099736),(576,309521885859327508242703425577),(579,107598678090285486655184964),(585,2535603292888877994092713793224736),(589,106115556016156),(590,16577650790),(592,107598678072269438676475945),(593,15053106174029839482925),(602,1697925786243924028),(608,101709120864280),(611,8782724114303572042695630328889399),(620,17114783846),(624,1466422),(632,11806208973589243486237),(633,18777536190788711387962550160942465049),(634,13872514558261773926441),(635,9076825023191935664310),(637,140203773485158),(640,140203772993638),(641,999917328870588571),(642,1022603460071413390812908027959),(643,287235338559208272290812108841),(646,130854165962854),(650,140202162692294),(652,1328587180855132166),(661,14020088511401206521916),(663,1026941675749679308),(665,12953436321),(666,8892330548760971501728),(670,314474553190503135473606025261),(672,115154685855335948302827570),(674,77078245480484180512456806),(684,1022576859644949523180732997673),(685,101167352062054),(692,127244054709420435014230052),(694,12282306708),(699,855784546461098086),(705,1108018015256494182),(708,15705260236),(709,103366307266588),(725,1711436585126035516),(728,17247936584),(729,3449209),(730,106115691372688),(731,132504104607788),(738,1139545959749345443),(739,8892199942722040496302),(743,517249968956006825922759419686711187341318),(744,11585127268431583174698),(751,1153061708313116862),(752,106114751733918),(755,17249067261),(757,17249067249),(759,17249067201),(761,17249050817),(762,17248952513),(763,122060220809366),(765,12215083159),(766,1736728),(769,1841997538375368710),(770,1319049),(771,14295695508),(772,3547421),(773,13221945523),(775,314474552636884614641212563488),(779,14020097521899197399100),(782,3481969),(783,1693417238545571895),(784,120960709206164),(786,126035128849273408454991901),(787,3186983),(788,64986884076261718724296848),(791,3547433),(792,2535603292888877971567018068181004),(793,3547437),(794,120960574963874),(796,3383679),(798,14161477780),(800,3383611),(802,990909026882715794),(803,117658617004118),(808,1966192),(809,111225787599531549472981037),(810,1769972933713297474),(812,120960574783636),(814,277332120402588647808542720046),(815,1783483732595408962),(818,1126035160867201187),(821,105563989098560),(825,16175112236),(826,38388006922709194668179501),(827,14765695138),(828,10872832024),(829,4686036004056255397944),(831,3449189),(834,3383655),(837,1466426),(839,314474553411877577908600668216),(840,990909029164744852),(845,128657491853511),(847,1053962173800874068),(848,16980090924),(851,128657491853384),(852,138003005079700),(856,1053963823135244342),(858,3416445),(859,3416421),(864,1053968221517553861),(873,794648),(875,102265454215226),(877,97),(881,214),(882,1490998),(884,14362624146),(886,1153060609606721724),(896,137453047832678),(897,1053962173935091798),(900,309517654655852330344604164132),(906,138542827675672),(910,1277980),(912,10847144907794861588519),(915,12886278201),(918,1053962173263708200),(921,132506520862933),(922,1153054010657906893),(923,16107995241),(924,74356870965633571991617718),(931,1693493106256977945),(942,13872514558261170020393),(950,16980599013),(953,106115691372705),(954,1876180),(957,2535603292889062664220725840674864),(959,100059920670744),(965,117110606332051),(966,742796666782169733297973993489),(968,262470491963644309505084358662),(971,140204578537635),(973,13909876425719047684156),(976,38388006990269789034233912),(977,15302434957),(982,1711437685778513980),(983,105565734109332),(985,1153054010657472657),(986,16913301621),(987,14093884494344268292155),(992,14020097521899197530172),(993,2535593385740199818702189362413597),(995,96718677547956825762275353),(999,1876077),(1000,1153060609606910145),(1001,37783433354957085227802665),(1003,1693417238545489961),(1004,3547457),(1007,14020088509750462341149),(1008,3383607),(1011,3121473),(1014,101158962429976),(1015,1693422187287740472),(1018,1711436583582261277),(1020,1108007568553976006),(1021,1108003720128938134),(1023,103907741499416),(1024,7221082576900328287713076020289634),(1027,12349243539),(1029,14295695507),(1031,1107991623957405862),(1033,9076761955752708743331),(1035,12617973923),(1037,12617801876),(1040,1148539965200285846),(1042,9445818463005818880111),(1045,292188911957334103418732937248),(1046,14020097521898190503981),(1048,828762948562657443),(1049,5704785977),(1054,314474553190480612527532630071),(1055,1153060609606656188),(1058,1153060609606779073),(1059,309521885896220999688657412137),(1060,13577744952702006001712),(1063,117108861214744),(1066,1693423286665150520),(1072,12953542840),(1074,2353026940205645760928668862193700),(1075,940942028866989159237881798692),(1080,139101174309027),(1085,106115490005161),(1089,2080894),(1090,16980598910),(1091,1130532163022184611),(1092,14020088513050473963580),(1093,309521886228262383120697229360),(1094,9261121310098747441318),(1100,12617998484),(1102,1126018118436970674),(1103,13872483031964870705193),(1105,1153054009718079599),(1107,14362787959),(1108,96716463916146682937712657),(1110,96718751334931471333040153),(1113,1753173),(1116,1108014715043799218),(1117,139104060407995),(1119,12885426201),(1120,14093884496544566927454),(1121,14094316844858177626215),(1124,9408839397670125191322),(1125,15369535597),(1126,11274821689),(1129,1572928),(1130,696344),(1131,85),(1133,1736788),(1134,212),(1143,1026941675615437004),(1146,959368986084155450),(1148,120960709206212),(1155,13208440776058035019846),(1157,15237582630764162039870),(1160,14020088509750462349341),(1161,14056991010046750736446),(1166,1693417238478389289),(1167,132504104542374),(1175,14093884491596093153335),(1177,14020556890161304993852),(1181,111225344864159682825412653),(1183,16175161573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458819,get4 s2458819 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458819 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x18e43db88bb0eb1 0x1cdc154857d0d46 0x8e4068879500de 0x1e3c2a983e9065a) (w 0xfe408b837701be 0x1b8c20188830abe 0x3fc1c540d1877a 0xfa4196806f0be6)) (q (w 0x45c3718377077a 0x1d6415a80dc81a7 0x243ca826d04ca 0x1d62004c71d03de) (w 0xf439586e502de 0xad4020825d0312 0x7bc197832d02d2 0x1e541f483770c6a))) (q (q (w 0x1b8c00d888301a6 0xea40c44041822e 0x1cac12288610b42 0x1ae433f85b30e8e) (w 0x2402084b1105a 0x18841c58085060a 0x220c06987950c6a 0xfa4197832d0036)) (q (w 0xddc06f878f0aa6 0xeba004c1170dc6 0x19d439587490482 0x8e407482670c1e) (w 0x1e3c004876304d6 0x45c371837701be 0xfc0fe821e8083 0x7bc16a817d0af6)))) (q (q (q (w 0x18d40b986210132 0x12c06a83e906ee 0x69c1a8806300d6 0x1ac03380630082) (w 0xdb421080d501f2 0x157c2c080bb0f26 0x37c3c783e91106 0xddc06885f70472)) (q (w 0x1c7413586e3022e 0x26201fc0090ec6 0x107c21085d30a1a 0x18d40c4838b0686) (w 0xfa401f8515004a 0x243b180d10bee 0xfe371811706ee 0xfc020c0850c41))) (q (q (w 0xfe08b86e307d2 0x22b408681950e39 0x1ab43ec85c50eb2 0x264441857b10aa) (w 0xe1c20f84210bce 0x18841c580710686 0x1e5403787930e6e 0x8e406885f7007e)) (q (w 0x1e3c2a980090ec6 0xef419683e901be 0x26371811706ee 0xe9a01fc367022d) (w 0xb7c30f82590b62 0xa8410786490d46 0x1cac438876301d2 0x3bc2328883008e))))) (q (q (q (q (w 0xfac04387930312 0x18d4119871d0eda 0xfac297803f06ee 0xef408b86e30012) (w 0x15ec305854e807f 0xe2c3b6803f0e92 0x45c1bb83eb0a5e 0x18d201fc0090dc6)) (q (w 0x18e371811706ee 0x1e543a380b50e55 0x15443cd85c3007e 0x19940c1875904ca) (w 0x24297857b00c6 0x10438e83770716 0xfc3ca81170dc6 0x1e5c012818880cf))) (q (q (w 0x18c03388830a2a 0x18e00486e3022e 0x232435385970311 0x145441080250bf6) (w 0x1b8c08b83770806 0xf42033c0630012 0x1ccc035c3ff0a06 0x1640c480010f26)) (q (w 0x1b94119803f0f2a 0x24297837700c6 0x124a02cc1170dc6 0xa84074826b0f9e) (w 0x14bc38e80590ec6 0x19c44185810082 0x45c03186e50466 0x1e542a880090dc6)))) (q (q (q (w 0x1f9c3e34041807e 0x8e42a882a10c2e 0x1dc2a2405984d6 0x20842cb813b004a) (w 0xddc2b984030a2a 0x1d640f988b880c7 0x1d243ec857b115a 0x220c30b80590d7a)) (q (w 0x8e42a8837700c6 0x1a9c1f6871d04d6 0x1041e9800907c2 0x45c371803f0f2a) (w 0x1d64119835880b3 0x1acc38081ed0dca 0xf4c3718377003a 0x1c7400483e10d4e))) (q (q (w 0x157c08b804107da 0x1643b1801b1106 0x18e2a5803f0f2a 0x18c01281eb09ed) (w 0x242a031c1170dc6 0x20b417986b30526 0x30c0e6875904c2 0x411f879302da)) (q (w 0xfe42028417082a 0x1b8c01287f909ee 0x45c02083ed0e3a 0x1d8c00d88830abe) (w 0x1e3c01f879500b2 0x80c04a82c880cf 0x16cc3a3872b048a 0x19c00e88b90d72)))))) (q (q (q (q (q (w 0xfc3ca86e306ee 0x241f086a707a6 0x45c02083ed0e3a 0x1643b1801b1106) (w 0xa94057401d80c6 0x185c2d2826d0932 0xd6435a85f50eb2 0x435186a50f26)) (q (w 0x88c37282330892 0xddc00e849d0af6 0x1a9c1e985510dc6 0xfb438e800907c2) (w 0x16042af81170082 0x1643b1801b1106 0x56a00ec03f0f2a 0xe4430b875904da))) (q (q (w 0x1112031c71d0aa2 0x1cac12286070712 0x18c35c85b30e8e 0xfb41e9803f0f2a) (w 0x1643b1801b1106 0x1041f086a7003a 0x322004c009022e 0x6e0a281cf02ca)) (q (w 0x1a9a00ec26f0419 0x2437f403f8972 0x1660c8871c8083 0x17d40838773037d) (w 0x30438e4063847e 0x1be451850680cf 0x2232038c5f5036d 0x100c44140778a96)))) (q (q (q (w 0x2562a085a6810b 0x14aa04cc5eb1105 0x8d4415864b0d6a 0x306147871c815f) (w 0x882064c32f07bd 0x8fc0f5880f02d6 0x34e062831c81a3 0xe8a06ac5e71105)) (q (w 0x24e2bd8093080a 0xd2206cc4011105 0x8cc3a140dd8a92 0x261df800881df) (w 0x15da077c23901dd 0x61439040fb83d6 0x41e2a4833481ff 0xf2086c1ed0571))) (q (q (w 0x8fc0b6403d83f2 0x4b62c085ca822f 0xf1a09dc237113d 0x11ec12d413f88f6) (w 0x52e11b87c2828b 0x14120a7c56b098d 0x154c03c415b8ad6 0x5760fa818e80f3)) (q (w 0x220a075c26b01d5 0x15d444141618b36 0x5ae2b9888282cb 0x220a0b6c5971105) (w 0x136444141858b32 0x6462f68882831f 0x220a0cac2cb1105 0x104444141a38bae))))) (q (q (q (q (w 0x6fe27c8882836f 0x220a0e3c4ff1105 0xaec44141e38582 0x7d6280888283e7) (w 0x220a0fcc4091105 0xb0c44141fb85a2 0x83616288828407 0x220a107c2cf1105)) (q (w 0x13ec4414219859a 0x8d62f788828443 0x220a127c4071105 0x176c441425b8bbe) (w 0x9de2ee888284e7 0xd7a147c5d91105 0x170c16c429b8b86 0x1fe03f871c854b))) (q (q (w 0x1c72141c2830e39 0x2f438e417582ea 0x2c605980b0817b 0x3e2021c0b30085) (w 0x2cc0e040f98166 0x7060d882a68167 0x2b2153c2ab0a79 0xf3c21280650422)) (q (w 0x2142fb406584ae 0x121c32e40ad86ee 0x38406d418b8316 0x5b434d845281b7) (w 0x44a070c18f030a 0x103c099832303c2 0x17d423185430a8e 0x12415280708227)))) (q (q (q (w 0x8cc37840498096 0x8ec14e404b8462 0x8ec0c640718e5a 0x31422c836a8267) (w 0x1bdc2c384810e02 0x1c2c13681eb01ae 0x4cc38886f50de2 0x21c02587270bea)) (q (w 0x123425c839907a6 0x18a0f0c1b10916 0x12c39383690506 0x21c03881e107ee) (w 0x9da038c229069e 0x22ca0f0c16503c6 0x1bd40f5854f0af6 0xf2c1e687050096))) (q (q (w 0x1c6099807107c2 0xc3a059c1950165 0xff438541339066 0x71c12d42118e22) (w 0xbcc2e3841704af 0x472152c5f503c6 0xb9c29a411d83ba 0x1c40028229023a)) (q (w 0x1c4448987ac855f 0xabc1fc855f0012 0x964152811d0526 0xf4c04381dd000a) (w 0x7a002c0710452 0x7e293814d06e2 0x236c37181071139 0x41e24681eb0266))))))) (q (q (q (q (q (q (w 0x162408ec3e111b9 0x141a781070267 0x14cc061400580e2 0x104c07181ca8187) (w 0x38e0c7828f04e6 0x3be077877f0df1 0x41e106820300a1 0x7742fa8229003d)) (q (w 0x7e038800501de 0x53607a828305e9 0xf8435882330539 0x3ba152c7750397) (w 0x67415281d90186 0x7c245851d028e 0x21c1148071000a 0xd3c0994005869e))) (q (q (w 0x5a4031401f8916 0x130400186f480e3 0xf9424e83a48187 0x3400583030d36) (w 0x1a6c1d0834f07c2 0x4ce1f0801f069e 0x40419941478b06 0x51c22b831d06ee)) (q (w 0x7e099848d003e 0x7c0a3c49d0dc5 0xdec0a3854e803f 0x4cc246801f03e2) (w 0x4ce1b98710803f 0x1a3a0a3c01f11b9 0x14ca0cec5810f6a 0x95e2fa841704ae)))) (q (q (q (w 0x63c3988085051d 0x1fe2071c09901c6 0x1b8a152c08502d6 0xa9437142af872a) (w 0x123415780e3004a 0x21c1a781d90916 0xa941d6864681c7 0x1a6c006800b0d4e)) (q (w 0xd3c071800b8362 0xd3c005400d87c2 0x43c055400b87c2 0x1400f82710932) (w 0x1e9200fc00b001a 0x9415282170156 0x1264005801f028e 0xa3a005c00d000a))) (q (q (w 0x1d2006c08502d6 0x2c16b800b0012 0x1e241f086a68017 0x1d61f088da803f) (w 0x1a6c15283ad0e05 0x12e400f80750d3e 0x2e46b834f0016 0x1a6c042816b073d)) (q (w 0x14cc1018256803f 0x5940fd827280eb 0x76625a857c81c7 0x7ee12d824f0399) (w 0x15240c2816d003d 0x88c234803e803f 0x85e00480a6807f 0x16cc224803f028d))))) (q (q (q (q (w 0xf4c2c085a50d72 0x1400585510932 0x4ca002c34f023a 0x148a005c005010e) (w 0xfe00585210836 0x14941e4829b0345 0xcea08ec00b084e 0xe6432c414783be)) (q (w 0xd1a0d1c3c502ea 0x51c014422383da 0x8e0048022828f 0x3d4033c39300cd) (w 0x55412842578732 0x78c11a82f282ab 0x6dc0c8827284e3 0x1e0437581a08537))) (q (q (w 0x9da0d0c75f0ea2 0x2c11742af810a 0x151c39c86e88017 0xbfc18081eb0a9a) (w 0x51a117c1ef03e2 0x108a0a3c161032e 0x8640aa42b187a6 0x65c123415582c2)) (q (w 0xa840a3421983da 0x5c408242478526 0x15b419d81211062 0x4860f582410152) (w 0x76a0b8c33b0ad9 0x59406841db81ee 0xe6403340d183c6 0x7b40aa42a1878a)))) (q (q (q (w 0x9dc0cc818e82ab 0x6660b0825b04a2 0x9462718003036d 0xad617884190a49) (w 0xacc08d808d0415 0x82e042825a811b 0x1621280050a49 0x59a08ec11d0851)) (q (w 0x59e12c816904de 0x1a8a109c24f0425 0x21404b42b982b6 0x87c03b81f703c2) (w 0x3cc29981250392 0x78c11a824302ca 0x1f6400b82e280ef 0x1a0c35e8866802f))) (q (q (w 0x9a408781ab002e 0x5d41e287ae802f 0x49646b88db012f 0xbea0e4c0070e21) (w 0xc54325862d013a 0x6ac23b810f002e 0x30406a86ec802f 0xefc3ca809d910a)) (q (w 0x5c0e483b911b6 0x634469808f024a 0x6fc00640178e4e 0x1b407c40c182da) (w 0x6141f080db0846 0xddc39a80c10b12 0xc7a056c085015a 0x1a34019804500b6)))))) (q (q (q (q (q (w 0x640d440338c1a 0x1f843ec86b505ee 0x1ab435280cb0a76 0xb842b287d30d46) (w 0x11dc13585570412 0x12bc0ec4019894a 0x52a022c55707ba 0x16e2b280e7053e)) (q (w 0x3063aa86d50f21 0x153a06dc36d0085 0x3e60b28161021a 0x4960c2816d0b11) (w 0x6604780190dc9 0x8437b85870175 0x155c07480ae8297 0x2be0dc847704d6))) (q (q (w 0x8940ef80730cf1 0xc141e98013032e 0x32c0ec8161032a 0x6405780210296) (w 0x155c11b8383094a 0x66047847704d6 0x1b2c37a80610ded 0xa5406040618df6)) (q (w 0xa643c8405b80b6 0x16c36887450e82 0x3a43e3882b034a 0x22a4488846100c2) (w 0x1ab435287d90d6a 0x2b445387ef008a 0x9ac2ab82370342 0x3a437a405b88ee)))) (q (q (q (w 0x43c25882670e12 0x11dc135805b0432 0xa5c48885ce80b7 0x1f6435a88a909e2) (w 0x11437b86ad0d4a 0x1b2c01080f90fde 0x11dc13585570df6 0x16c00481eb011e)) (q (w 0x8dc04780170032 0x1d72030c8d311ba 0xc5407486a50042 0x11dc02d806104ce) (w 0x234c46e808f0032 0x264328405b802e 0x237400b801900b6 0x1a84376401791a6))) (q (q (w 0x72200cc88501aa 0x63400b805b8012 0x1861e2856c802f 0x55c01e83e100c9) (w 0x5dc19d805101ca 0xa40aa845f041e 0x51c123816103da 0x26437b87ff0696)) (q (w 0x6f432880270302 0x5c09b81a304d6 0x1bec047855311ba 0x8b42b287110d96) (w 0x11bc063402791a6 0xe641e2840c80a3 0x19405686e280cb 0x9c02886510132))))) (q (q (q (q (w 0xe0c4698565045a 0x1bec388808f11ba 0x204c0b840278d96 0x7fc05980fa80a3) (w 0x7ac12082a5004a 0x4840b2806100a2 0x1bd400b824111ba 0xf141c64027804e)) (q (w 0x2401340518732 0x18744248428804f 0xb8403c86ab01ca 0x6cc2378565045a) (w 0x624169874e80c3 0xec403c80610ac2 0x64003823901d2 0x194424c8259013a))) (q (q (w 0x21c1f5843b0dda 0x2374013888501aa 0x5e047801711a6 0x5c07a849b0541) (w 0xa0c1e280668033 0x84c0cc40278732 0x554299834d05e2 0x5a411a81f303da)) (q (w 0x1960b480d080c3 0x93c06c837b0161 0x7b413b854f04a6 0x19e11a826f02c2) (w 0x70400280d90539 0x2372039c3710292 0x21408e40198032 0x834039810680f3)))) (q (q (q (w 0x1ce2db823505e2 0x3640d881a70539 0x14cc101825b056a 0x1c3c12885b700e6) (w 0x159411a82310176 0x1bdc13285870de2 0x23c00c816900c2 0x8841394019802e)) (q (w 0x722030c18f02da 0x1e400240198032 0x1c3c1288371039a 0x83408386f7028a) (w 0x23c258823503e6 0xca002c01701ea 0xc340a184a10222 0xf5434b862f0d6e))) (q (q (w 0x10dc2b486ad0d4a 0x11dc258855309ea 0x9440fd4033821e 0x67c43280330e1e) (w 0x1c141da828305e2 0x12c42b28553046a 0x1bec07a810f0462 0x5c07a8005004e)) (q (w 0x10a2002c08f0032 0x7341b885250016 0x1bdc0a2870f04a2 0x7cc106810701ee) (w 0x642588017046a 0x82c459400b811e 0xf6c21b870f04a2 0xce08782310aa6)))))))) (q (q (q (q (q (q (q (w 0x23c24083d30101 0x63c06e829a80e7 0x7f437b858700e6 0x73417882f304de) (w 0x5c11a825b049e 0xa742a482a880e7 0x1bc0c780610536 0x73403984190a4a)) (q (w 0x94412d824f01b2 0xcc38280130e1e 0x8c4002826d0016 0x15942a98017046a) (w 0x1bc404780190962 0x19437a40058392 0x2e0028017046a 0x22ca00cc28305dd))) (q (q (w 0xc9412d804d010a 0x4f42718039006e 0x18b43bd86310d76 0x18942c3811f027e) (w 0xa0c12c86f7022a 0x6bc0688117101e 0x11dc2588553046a 0xce0f18165021e)) (q (w 0x6dc28f83450901 0xbcc0e6824f04b6 0x18d43824037846a 0x4ac2a4848107b6) (w 0x1d40e380e30262 0x1bdc2c380370a66 0x45c407828304b2 0xcc387823f01a2)))) (q (q (q (w 0x1bc437a816503c6 0x1400b8235011e 0x1600481c90016 0x49a005c16903b5) (w 0x532019c18f03ea 0x146201bc20d0bc2 0x92c0a880ff0142 0x91400240398492)) (q (w 0x3cc0c9404d802e 0xda030c2ef05da 0x5c11a8005009a 0x14026800a806f) (w 0x2e00b8107046a 0xa3a032c0850dc5 0x187428884e3003e 0xf4c1b185ab0d76))) (q (q (w 0x5ac0368055084e 0x3dc11a846f0dc6 0x12c40328017020e 0xdc005826d011e) (w 0x7e1f481ca8017 0x19400587b30ca1 0x5c11a810701ee 0x3d412280188017)) (q (w 0xac40b34019846a 0x138c32986950d6a 0x67c2f0824f04b6 0x5c11a82f305de) (w 0x11bc0058557000a 0x19fc4004037811e 0x42404a86b906ea 0x1bd437b81e50b0e))))) (q (q (q (q (w 0x236c019842b0002 0x129423785571166 0x9b40428417114e 0xc641cb40018a66) (w 0x22243598685073e 0x5ac13b85490afe 0x96c27181f50dc6 0x9b401b85330002)) (q (w 0x6409a82450522 0x1400b8235011e 0xaa447740018016 0x71c032825a8033) (w 0x19440ee804d0b8e 0x1400b82350002 0xdc32840018016 0x1dc13881cf03ba))) (q (q (w 0x1400b80010486 0x160b582ae8003 0x9ea000c0010265 0x5c11a82e50dda) (w 0x752005c001110a 0xeac1ec40338916 0xf8c1f782750d3e 0x1414486ed108a)) (q (w 0x5c11a88850016 0xcc3e840378002 0x21c026c84507de 0x8d4442800b04e6) (w 0x15601b8001002e 0x43c1b784f30e91 0xbc415f819f00ae 0x126420b821d11b6)))) (q (q (q (w 0xa143e888450dda 0x21c0478055031e 0x2c00280070452 0x400b8235110a) (w 0x20fc0194005806e 0x14026825a8067 0x5c11a800b006e 0x160008087110a)) (q (w 0x12005c0330b75 0x5c1228017047e 0x96c20b85bc800b 0x221411a82ef00c2) (w 0x2c00688b28067 0x3dc46d82f502fe 0x8d43768033020e 0x40438885002e))) (q (q (w 0x400b8285000a 0x1601086f48003 0x2e0f881ef05fd 0x852000c6db0001) (w 0x213a006c1e50072 0x15940024017902e 0xce2448152800b 0x93201bc3c50e09)) (q (w 0x79415585d10066 0xe605380008067 0x2fa019c2610065 0x404788cd04d2) (w 0x13e004804e809b 0xe0411e86270c7d 0x42c18383210066 0x10ac108803b086a)))))) (q (q (q (q (q (w 0x1a1432084b10b46 0x1b2c33f86b30c72 0x1ae423a80bf0df6 0x13c2ab826d105a) (w 0xce000855f011e 0xee18b803f0c69 0x1c1c1bb80330622 0x235446d86ff075a)) (q (w 0x20b435986390dee 0x77400e814d04da 0xb6c0478137048a 0x436d80390bea) (w 0x18c2c54033809e 0x2ac12c826d0462 0xe425885a30422 0x1bc4087804f0002))) (q (q (w 0x95a02ac08f0066 0xed446d8283006e 0x2e201bc0390dfe 0x28c07883d300fa) (w 0x3340c388f90d52 0x1bdc18283070616 0x35c062878d0872 0x1824319867f03d6)) (q (w 0x10b421786e30c82 0x1af435c86f50a7e 0x1f4c42386c30d66 0xdc1368625105a) (w 0x15437f83b511b6 0x1bec378810f08ee 0x17d42af80330d96 0x12c436d803905b6)))) (q (q (q (w 0x40278581011e 0x9140ee814c8067 0x2401940378bea 0x9e07a80268067) (w 0xd52019c0330ca1 0x1e5414288710f16 0x401187628073 0x15e1de805c80ab)) (q (w 0x1e5202ec4eb1275 0xee40e4405780ae 0x91401c406180ae 0x15403088db0e56) (w 0x8ec1dc80128073 0x15c01c81c900ab 0xcc000855f011e 0x1d9a02bc3bb0073))) (q (q (w 0x1863f0809b02b6 0x142439b805d011d 0x72202ec0330002 0xe601c8057077e) (w 0x74202bc3bf014d 0x29c3b182690472 0x142439b808f0952 0x15c00080390066)) (q (w 0x18f402840578002 0x6d40064051878a 0x2941b280891116 0xfe419e80cd0bee) (w 0x157c41e82ab03ca 0x18e432087e10082 0x1ae433f82fd0d66 0x12a42a985090e6e))))) (q (q (q (q (w 0x222435d861d00ba 0x401c85810066 0xc84238400d811e 0x4047842b120e) (w 0x1acc34280390066 0x58a02ec6b90cfe 0xaf433c810503ce 0x1b940f580fb0252)) (q (w 0x12742338861001a 0x17437186cb06ee 0x202c028826d1112 0x1604019808f077e) (w 0x10416d80010072 0x63446e8057048a 0xecc02a85fc801b 0xcc000855f011e))) (q (q (w 0x542334051801a 0x4c11486fb0d96 0x1441c186db00aa 0x13404780010abe) (w 0x1cdc01c800d026e 0x6a006c0330a12 0xcac30283330086 0x8ac0ed88170106)) (q (w 0x98c122801d006e 0x194400685f502d2 0x5615c84488027 0x15b404180b50cd5) (w 0x1d0c03087528037 0xa34140866a803b 0x760068001003a 0x6340008013042d)))) (q (q (q (w 0x1e8402f88c08027 0x1604006842b09d2 0x18e4342846f094a 0xab4355861d0d46) (w 0xce04780010abe 0x89c40b826511e9 0x9641318245078a 0x1b64019801c8073)) (q (w 0x9640548039014e 0x23c15680bb0d46 0x157c0098581001a 0x8bc0ff40138002) (w 0x3ba00ec00d02d2 0x4c114801d0036 0x634000802300b6 0x643d1817a8027))) (q (q (w 0x660ab800d0716 0x4340f68205109e 0x9941e980090dee 0x11dc00681d1033a) (w 0x129400085a30026 0x8c437a401b811e 0x96400d401d8476 0x11dc000801d03a2)) (q (w 0x6e04784a50026 0x24151823f002d 0x11dc00681d104b2 0xce04784a50002) (w 0x8ec0b480170545 0x3400d80330452 0xca200bc05b0026 0x5c013401b8376))))))) (q (q (q (q (q (q (w 0x19dc0868018802f 0x9940a74019801a 0x44c44381008067 0x55c0b98105034e) (w 0x401986f7021a 0x5640f78013026e 0xce00685b702d2 0x1bdc271803f0031)) (q (w 0x4c000816f0006 0x340b488988033 0x934022818a8073 0x1bdc13287df00a6) (w 0x154c34883050072 0x1adc35186390abe 0x213c37d86a50d6a 0x16dc0b480190066))) (q (q (w 0x5c38786f5001a 0x11dc00084490d5a 0x16c009801d011e 0xa2c37b40338012) (w 0xf841f48391053a 0x5a400c803307a6 0x2438786f50b6e 0x7422486a50d6a)) (q (w 0x23c23b8553001a 0x5c000805b0026 0x1c440b800e8027 0x4c0b482a3047e) (w 0x360138017001a 0x22fa007c2b703ad 0x29c00680010046 0x646e800d0002)))) (q (q (q (w 0x16d4314812b101d 0x2006c57b03d6 0xef400040138da6 0x91439140018026) (w 0x8cc270401386d2 0x205c0ff8207109e 0x7cc03340178452 0xc740fc87328033)) (q (w 0x6440708453051e 0x4064818f036e 0xc2440d86d68047 0x1692013c3c50052) (w 0x191417f83d31196 0x206c18480270b0e 0x2019c001078a 0x1f0201cc4990882))) (q (q (w 0xca01fc4ad04da 0x8840f4403382ea 0x11142298313036e 0x10e000818f0882) (w 0x6141bc837f0735 0x111412f827f0b12 0x114a022c001031e 0x6dc06480e101a6)) (q (w 0x14649f8000809b 0xc7418981250189 0x10e0008043088a 0x136000818f0099) (w 0x1561ee83fb06ad 0xc2412288170cf1 0x167c008405782d2 0x4342a7884f0306))))) (q (q (q (q (w 0x4600081ed0052 0x1bfc23c80150dc5 0x19ec00d8054802b 0x1c1c1e084990526) (w 0x127401e815f03be 0xa4008884f0a86 0x187401980150dee 0x1aac31c81190d6a)) (q (w 0x12c07e86a30d4a 0x1bfc23c80570de2 0x15440b486f50d96 0x19cc38780010abe) (w 0x201c33c40158002 0x9140348123109e 0x9e409c86f68037 0xe6407a80bd013e))) (q (q (w 0x16041c18283078a 0x9b401c87d28053 0x1f5c35186410052 0x1bfc00d86f108fe) (w 0x542c086f50aa2 0xe41c240158012 0x3f435286b50066 0x15c38786f70de2)) (q (w 0x1bd40c786730022 0x160008551000a 0x9bc44c80190789 0x1c3c25681450dee) (w 0x1400d86f10046 0x2400a818f0dea 0x560538044800b 0x4021800b0889)))) (q (q (q (w 0x3aa005c0a7002a 0x39c3ec86b5052e 0x4ec41586ad0d4a 0x2a00ac1b90aa2) (w 0x243888009000a 0x2e4998000800b 0x1acc31c815d0075 0xddc04981cd0016)) (q (w 0x118c2af86db0dc6 0x8fc10d805904da 0x2005c58103d6 0x110c000401980f6) (w 0x8e0e980008037 0x2019c4b90001 0xbe400040398d82 0x606f80008077))) (q (q (w 0x2da005c5510015 0x118c0ae803d909e 0xfc3598639047e 0x15442af80090e1e) (w 0x7ac11f821b00b2 0x2e002800b0b02 0x203c09780090079 0x14005846303c6)) (q (w 0x156c393400b8266 0x8c00d403d8452 0x1bda011c0390b12 0x1c540088097002a) (w 0x1c3c23e86f9018e 0x2401086f10d96 0x1342318383007a 0xcec2b681eb042e)))))) (q (q (q (q (q (w 0x6141bc87008023 0x8e1438022802b 0x1c3c23e80c70df1 0x2401086f10d96) (w 0x1340818383007a 0x7ac00a812f0046 0x2c09982170022 0x2437d4005800a)) (q (w 0x1b6c00480068017 0x5f2002c00b000a 0x1446e4007806a 0x8fc14181fe800b) (w 0x1fc100401183d6 0x24bc002401583e2 0x1cbc09a875a8043 0x13a43a680030042))) (q (q (w 0x30c3f64021800a 0x97401087f50772 0x1a9431c86b5007e 0x154416d88550d46) (w 0x86002846509d2 0x8e29982e905b9 0x230a01ac54300d5 0x209409640398c72)) (q (w 0x75c007829306e2 0x142db85f50ac2 0x6b40178140801f 0xbe002811b0566) (w 0x9437182a511b9 0x1c00d403d800a 0x205c00a8354800f 0x1a00ac283048a)))) (q (q (q (w 0x9c0e280190b6e 0x1e0028283005a 0x9f200ac0150e55 0x5600a8651006e) (w 0x66a00dc13506b9 0xa4c1558725048a 0x1e8400b88dc804f 0x159c00d8027002f)) (q (w 0x21ea00dc0050506 0x6c153818d0d16 0x1407a82830aa2 0x3a009c013002a) (w 0x3e00c81690046 0xd200ac1350319 0xffc1be87f9003e 0xa7402986e311ba))) (q (q (w 0xec08a80090dee 0x94028891f03ba 0x540c680050bea 0x14328804108d2) (w 0x8cc01040158dca 0x5a00dc6f711ea 0x98c40b801b0556 0x91409a856702d2)) (q (w 0x3b437b4017800a 0x5c13684ad054e 0x11942a88581026a 0x4c372818d000a) (w 0x9540674013802a 0x1b2c01781c30ab2 0xc43ac40158062 0xb446e80290446))))) (q (q (q (q (w 0xa0c2c5811b000e 0x1a8c320846b0b02 0x1a9435a86ad0c5e 0x1544009801d123a) (w 0x3c3284007800a 0x36c0be400f844e 0x12400c85b70a4a 0x5a4007875f0bea)) (q (w 0x4c00184e3005a 0x234301400f800a 0x1bfc045802b035a 0x1408d85670dbe) (w 0x128c32f8655002a 0x1f4c3d689110682 0x13bc276800f04da 0x1b6c2c0811b0006))) (q (q (w 0x18e43f0800b08d6 0x1ad4356862f0d46 0x4c00e891d0d4a 0x1b9400280070aa2) (w 0xc02386e48007 0xf402780050026 0x1942003c0110007 0xe40bc400b8bea)) (q (w 0x1b8c46e800f8d66 0x942a8800b007e 0xc0f5823f0436 0x2e00280070b02) (w 0x19e429283710019 0x244019854f0922 0x1fec00081cd053a 0x15ec1bb840507fe)))) (q (q (w 0x9400486e302f2 0x7ac11f83b511b6 0x1400580410006 0x3c37140018ca2) (w 0xed446d8001007e 0x1042c080250aa2 0x7ac11f821b000e 0x13c01e80050006)) (w 0x3d042e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h60 h64 h66 h76 h82 h90 h100 h113 h116 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458819 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R u90 Z1337 90) u122 122),Z2411,Z3324⟩,⟨Z473,(R u90 Z1537 90),Z2700,Z3780⟩,⟨(R u65 Z851 65),(R u101 (R u65 Z1698 65) 101),Z2843,(R Z3949 u76 76)⟩,⟨(R u7 Z1135 7),Z2112,(R u57 Z3106 57),Z4095⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1390,(R Z2483 u108 108),Z3458⟩,⟨Z602,Z1560,Z2760,Z3854⟩,⟨Z945,(R u44 Z1820 44),(R Z2907 u116 116),Z3980⟩,⟨Z1184,(R Z2218 u108 108),Z3155,Z4138⟩⟩,⟨⟨Z293,(R u90 Z1422 90),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3589⟩,⟨Z704,Z1586,Z2786,Z3881⟩,⟨Z995,(R u37 Z1913 37),(R u57 Z2929 57),Z4034⟩,⟨Z1205,Z2276,(R Z3210 u122 122),Z1205⟩⟩,⟨⟨Z360,Z1508,Z2650,Z3666⟩,⟨(R u71 Z749 71),(R Z1631 u64 64),Z2805,(R Z3916 u100 100)⟩,⟨(R Z1072 u69 69),(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3001 57) 60),Z4066⟩,⟨Z1228,Z2356,Z3262,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1341,Z2420,Z3339⟩,⟨Z493,Z1541,(R u37 Z2716 37),Z3789⟩,⟨Z868,Z1726,Z2859,(R Z3953 u76 76)⟩,⟨(R u7 Z1146 7),Z2161,(R u57 Z3116 57),(R Z4105 u100 100)⟩⟩,⟨⟨Z154,Z1394,(R Z2487 u108 108),Z3500⟩,⟨Z628,Z1565,Z2766,Z3861⟩,⟨Z952,(R u37 (R Z1888 u5 5) 37),(R Z2911 u116 116),Z3986⟩,⟨Z1191,(R u44 Z2225 44),(R Z3181 u64 64),Z4145⟩⟩,⟨⟨(R u71 Z320 71),Z1469,Z2594,Z3614⟩,⟨(R u7 Z714 7),Z1591,Z2792,Z3886⟩,⟨(R (R Z1020 u82 82) u116 116),(R u101 Z1936 101),(R u121 Z2940 121),(R Z4038 u100 100)⟩,⟨Z1213,(R u101 Z2304 101),(R Z3232 u64 64),Z1213⟩⟩,⟨⟨(R u71 Z366 71),Z1515,(R u60 Z2655 60),Z3691⟩,⟨Z770,Z1649,Z2811,Z3926⟩,⟨Z1080,Z2032,(R u57 Z3011 57),Z4072⟩,⟨(R u57 Z1253 57),Z2366,Z3294,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1365,Z2450,Z3382⟩,⟨Z535,Z1550,(R u101 Z2740 101),Z3824⟩,⟨Z880,Z1734,(R Z2880 u64 64),(R Z3958 u76 76)⟩,⟨(R u71 Z1163 71),(R Z2168 u122 122),(R u121 Z3136 121),(R Z4109 u100 100)⟩⟩,⟨⟨Z161,(R u60 Z1403 60),(R u57 Z2499 57),Z3531⟩,⟨(R Z647 u69 69),Z1571,Z2771,Z3868⟩,⟨Z961,(R u101 Z1898 101),(R u57 Z2918 57),Z3991⟩,⟨Z1196,(R u60 (R u44 Z2233 44) 60),Z3186,Z4153⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1495,Z2619,Z3618⟩,⟨(R u7 Z725 7),Z1597,Z2796,Z3905⟩,⟨Z1025,Z1957,(R u60 (R u57 Z2947 57) 60),Z4046⟩,⟨Z1220,Z2325,(R Z3236 u64 64),Z1220⟩⟩,⟨⟨(R u65 Z415 65),Z1528,Z2659,Z3753⟩,⟨Z783,Z1656,Z2829,(R Z3940 u76 76)⟩,⟨Z1104,Z2057,(R u121 Z3036 121),Z4077⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2371,Z3304,(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1379,Z2470,Z3388⟩,⟨(R Z544 u76 76),Z1556,Z2753,Z3829⟩,⟨Z922,Z1765,Z2887,Z3963⟩,⟨(R u71 Z1171 71),Z2207,(R u121 Z3143 121),Z4115⟩⟩,⟨⟨Z264,(R u60 Z1413 60),Z2564,Z3575⟩,⟨Z675,Z1582,Z2780,Z3876⟩,⟨Z977,Z1905,(R u57 Z2923 57),Z3998⟩,⟨Z1200,(R u60 (R u44 Z2239 44) 60),(R Z3205 u122 122),Z4158⟩⟩,⟨⟨(R u7 Z340 7),Z1500,(R (R Z2642 u113 113) u116 116),Z3644⟩,⟨(R u71 Z740 71),Z1605,Z2801,Z3909⟩,⟨Z1056,(R u37 (R u7 Z1974 7) 37),(R u57 Z2952 57),(R Z4053 u100 100)⟩,⟨Z1224,Z2345,Z3258,Z1224⟩⟩,⟨⟨(R u65 Z428 65),(R u90 Z1532 90),(R u60 Z2664 60),Z3763⟩,⟨(R Z805 u76 76),(R u37 (R u1 Z1672 1) 37),Z2834,(R Z3945 u76 76)⟩,⟨Z1126,(R u121 Z2096 121),(R u121 Z3040 121),Z4087⟩,⟨(R u121 Z1279 121),Z2382,(R Z3315 u124 124),(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2414,Z3328⟩,⟨(R u90 Z476 90),(R u90 Z1538 90),(R u37 Z2703 37),Z3783⟩,⟨(R u65 Z854 65),(R u101 (R u65 Z1703 65) 101),Z2850,(R Z3950 u76 76)⟩,⟨(R u7 Z1139 7),Z2117,(R u57 Z3110 57),Z4096⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1391,(R Z2484 u108 108),Z3469⟩,⟨Z605,Z1562,Z2762,Z3858⟩,⟨Z947,Z1831,(R Z2908 u116 116),Z3982⟩,⟨Z1186,(R Z2219 u108 108),Z3158,Z4139⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1425,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3593⟩,⟨(R u7 Z707 7),Z1588,Z2788,Z3882⟩,⟨Z996,(R u101 Z1932 101),(R u121 Z2935 121),Z4035⟩,⟨Z1209,(R u37 Z2278 37),Z3211,Z1209⟩⟩,⟨⟨(R u71 Z362 71),Z1509,Z2651,Z3668⟩,⟨(R u71 Z751 71),(R Z1632 u64 64),Z2806,Z3920⟩,⟨(R Z1073 u69 69),Z2011,(R u60 (R u57 Z3002 57) 60),(R Z4067 u100 100)⟩,⟨Z1233,Z2358,Z3263,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1362,Z2434,Z3341⟩,⟨Z496,(R u90 Z1543 90),(R u101 Z2729 101),Z3816⟩,⟨Z871,Z1728,Z2863,(R Z3954 u76 76)⟩,⟨(R u7 Z1148 7),(R (R Z2164 u108 108) u122 122),(R u57 Z3117 57),(R Z4106 u100 100)⟩⟩,⟨⟨Z155,Z1399,(R u57 Z2490 57),Z3501⟩,⟨Z635,Z1566,Z2767,Z3862⟩,⟨Z954,(R u101 Z1890 101),(R u57 Z2914 57),(R Z3987 u100 100)⟩,⟨Z1193,(R u60 (R u44 Z2226 44) 60),(R Z3182 u64 64),Z4148⟩⟩,⟨⟨(R u71 Z321 71),Z1470,Z2615,Z3615⟩,⟨(R u7 Z716 7),Z1592,Z2793,(R Z3895 u76 76)⟩,⟨(R Z1021 u116 116),(R u101 Z1937 101),(R u121 Z2941 121),Z4040⟩,⟨Z1215,(R u101 Z2307 101),(R Z3233 u64 64),Z1215⟩⟩,⟨⟨(R u71 Z368 71),Z1516,(R u60 Z2656 60),Z3733⟩,⟨Z772,Z1653,Z2815,Z3931⟩,⟨Z1087,Z2033,(R u57 Z3012 57),Z4073⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2367,Z3298,(R u121 (R u90 Z1265 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1366,Z2463,Z3384⟩,⟨Z538,Z1553,(R u101 Z2742 101),Z3826⟩,⟨Z883,Z1755,(R Z2881 u64 64),(R Z3959 u76 76)⟩,⟨(R u71 Z1165 71),(R (R Z2169 u108 108) u122 122),(R u121 Z3137 121),(R Z4110 u100 100)⟩⟩,⟨⟨Z163,(R u60 Z1404 60),(R u57 Z2503 57),Z3534⟩,⟨Z652,Z1572,Z2772,Z3873⟩,⟨Z964,(R u101 Z1899 101),(R u57 Z2919 57),Z3993⟩,⟨Z1197,(R u60 (R u44 Z2235 44) 60),Z3198,Z4154⟩⟩,⟨⟨Z334,Z1496,Z2638,Z3619⟩,⟨(R u71 Z733 71),Z1598,Z2797,Z3906⟩,⟨Z1028,(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z2948 57) 60),Z4050⟩,⟨Z1221,Z2329,Z3239,Z1221⟩⟩,⟨⟨(R u65 Z418 65),Z1529,Z2660,Z3754⟩,⟨Z794,Z1657,Z2830,(R Z3941 u76 76)⟩,⟨(R Z1123 u82 82),(R Z2060 u100 100),(R u121 Z3037 121),Z4078⟩,⟨(R u121 Z1274 121),Z2372,Z3306,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1384,Z2475,Z3390⟩,⟨(R u44 Z553 44),Z1557,Z2754,Z3830⟩,⟨Z926,Z1787,Z2888,Z3964⟩,⟨(R u71 Z1172 71),Z2211,(R u121 Z3144 121),Z4134⟩⟩,⟨⟨(R Z269 u5 5),(R u60 Z1414 60),Z2565,Z3577⟩,⟨Z690,Z1583,Z2781,Z3877⟩,⟨Z992,(R u37 Z1906 37),(R u57 Z2925 57),Z4001⟩,⟨Z1201,(R u60 (R u44 Z2240 44) 60),(R Z3206 u122 122),Z4161⟩⟩,⟨⟨(R u7 Z341 7),Z1502,(R Z2646 u113 113),Z3645⟩,⟨(R u71 Z742 71),Z1606,Z2802,Z3910⟩,⟨Z1058,(R u101 (R u71 Z1988 71) 101),(R u57 Z2954 57),Z4056⟩,⟨Z1225,Z2348,Z3259,Z1225⟩⟩,⟨⟨(R u65 Z431 65),(R u90 Z1533 90),(R u60 Z2665 60),Z3775⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),Z2837,(R Z3946 u76 76)⟩,⟨(R Z1127 u82 82),(R u121 Z2100 121),(R u121 Z3041 121),Z4088⟩,⟨(R u121 Z1280 121),Z2401,Z3319,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u90 (R Z1339 u82 82) 90) u122 122),Z2415,Z3333⟩,⟨(R u90 Z485 90),(R u90 Z1539 90),(R u37 Z2710 37),Z3784⟩,⟨(R (R Z859 u82 82) u113 113),Z1712,Z2855,(R Z3951 u76 76)⟩,⟨(R u7 Z1141 7),Z2148,(R u57 Z3111 57),(R Z4103 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1392,Z2485,Z3472⟩,⟨Z609,Z1563,Z2764,Z3859⟩,⟨Z948,(R u44 Z1836 44),Z2909,Z3983⟩,⟨Z1187,(R Z2220 u108 108),(R Z3179 u64 64),Z4141⟩⟩,⟨⟨(R u7 Z305 7),(R u90 Z1431 90),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3596⟩,⟨(R u7 Z710 7),Z1589,Z2790,Z3883⟩,⟨(R Z1017 u82 82),(R u101 Z1933 101),(R u121 Z2937 121),Z4036⟩,⟨Z1210,(R u37 Z2285 37),Z3225,Z1210⟩⟩,⟨⟨(R u71 Z364 71),Z1510,(R u60 Z2652 60),Z3670⟩,⟨Z758,Z1633,Z2807,Z3922⟩,⟨(R Z1075 u69 69),Z2023,(R u60 (R u57 Z3003 57) 60),Z4070⟩,⟨(R u57 Z1248 57),Z2361,Z3292,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1363,Z2435,Z3352⟩,⟨Z499,(R u90 Z1544 90),(R u101 Z2734 101),Z3820⟩,⟨Z876,Z1729,Z2866,(R Z3955 u76 76)⟩,⟨(R u7 Z1149 7),(R (R Z2166 u108 108) u122 122),(R u57 Z3118 57),(R Z4107 u100 100)⟩⟩,⟨⟨Z158,(R u60 Z1401 60),(R u57 Z2493 57),Z3509⟩,⟨Z644,Z1568,Z2768,Z3864⟩,⟨Z956,(R u101 Z1891 101),(R u57 Z2915 57),Z3989⟩,⟨Z1194,(R u60 (R u44 Z2231 44) 60),Z3183,Z4149⟩⟩,⟨⟨(R u71 Z327 71),Z1475,Z2616,Z3616⟩,⟨(R u7 Z720 7),Z1594,Z2794,(R Z3896 u76 76)⟩,⟨(R (R Z1022 u82 82) u116 116),(R u101 Z1938 101),(R u121 Z2944 121),Z4041⟩,⟨Z1217,(R u101 Z2310 101),(R Z3234 u64 64),Z1217⟩⟩,⟨⟨(R u71 Z369 71),Z1520,Z2657,Z3746⟩,⟨Z774,Z1654,Z2817,Z3932⟩,⟨Z1089,Z2051,(R u57 Z3014 57),Z4074⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2368,Z3299,(R u121 (R u90 Z1268 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1367,Z2464,Z3385⟩,⟨(R Z540 u76 76),Z1554,(R u101 Z2746 101),Z3827⟩,⟨Z917,(R (R Z1760 u66 66) u100 100),Z2882,Z3960⟩,⟨(R u71 Z1167 71),Z2170,(R u121 Z3138 121),(R Z4112 u100 100)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),Z1411,Z2562,Z3545⟩,⟨Z656,Z1580,Z2773,Z3874⟩,⟨Z968,(R u101 Z1901 101),(R u57 Z2920 57),Z3994⟩,⟨Z1198,(R u60 (R u44 Z2237 44) 60),Z3199,Z4156⟩⟩,⟨⟨(R u7 Z338 7),Z1497,Z2639,Z3620⟩,⟨(R u71 Z736 71),Z1603,Z2798,Z3907⟩,⟨Z1051,(R u37 (R u7 Z1971 7) 37),(R u60 (R u57 Z2949 57) 60),Z4051⟩,⟨Z1222,Z2335,Z3241,Z1222⟩⟩,⟨⟨(R u65 Z424 65),Z1530,(R u60 Z2661 60),Z3756⟩,⟨Z800,Z1658,Z2832,(R Z3943 u76 76)⟩,⟨(R Z1124 u82 82),Z2064,(R u121 Z3038 121),(R Z4080 u100 100)⟩,⟨(R u121 Z1276 121),Z2374,Z3310,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1388,Z2477,Z3397⟩,⟨(R u44 Z564 44),Z1558,Z2755,Z3833⟩,⟨Z938,(R Z1813 u100 100),Z2889,(R Z3968 u100 100)⟩,⟨(R u71 Z1174 71),Z2214,(R u121 Z3149 121),Z4135⟩⟩,⟨⟨Z287,(R Z1415 u26 26),Z2567,Z3579⟩,⟨Z701,Z1584,Z2783,Z3879⟩,⟨Z993,(R u37 Z1907 37),(R u57 Z2926 57),(R Z4005 u100 100)⟩,⟨Z1202,(R u60 (R u44 Z2242 44) 60),(R Z3207 u122 122),Z4164⟩⟩,⟨⟨(R u7 Z342 7),Z1503,Z2648,Z3663⟩,⟨(R u71 Z745 71),(R Z1628 u64 64),Z2803,Z3914⟩,⟨Z1064,(R u101 (R u71 Z1997 71) 101),Z2999,Z4059⟩,⟨Z1226,Z2349,Z3260,Z1226⟩⟩,⟨⟨Z440,Z1534,Z2666,Z3776⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1678 1) 37),Z2839,(R Z3947 u76 76)⟩,⟨(R Z1128 u82 82),(R u121 Z2102 121),(R (R u60 Z3074 60) u64 64),Z4090⟩,⟨(R u90 Z1326 90),Z2404,Z3321,(R u90 Z1326 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u90 (R Z1340 u82 82) 90) u122 122),Z2418,Z3335⟩,⟨(R (R Z488 u66 66) u76 76),Z1540,(R u37 Z2712 37),Z3787⟩,⟨Z865,Z1724,Z2856,(R Z3952 u76 76)⟩,⟨(R u7 Z1145 7),Z2152,(R u57 Z3112 57),(R Z4104 u100 100)⟩⟩,⟨⟨Z152,Z1393,(R Z2486 u108 108),Z3498⟩,⟨(R Z621 u5 5),Z1564,Z2765,Z3860⟩,⟨Z950,(R u37 Z1875 37),(R Z2910 u116 116),Z3984⟩,⟨Z1189,(R Z2221 u108 108),(R Z3180 u64 64),Z4143⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1445 u76 76) u124 124),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3613⟩,⟨(R u7 Z713 7),Z1590,Z2791,Z3884⟩,⟨(R (R Z1018 u82 82) u116 116),(R u101 Z1934 101),(R u121 Z2938 121),Z4037⟩,⟨Z1212,Z2299,Z3231,Z1212⟩⟩,⟨⟨(R u71 Z365 71),Z1514,Z2654,Z3690⟩,⟨Z761,Z1635,Z2808,Z3924⟩,⟨Z1076,Z2030,(R u57 Z3010 57),Z4071⟩,⟨(R u57 Z1251 57),Z2365,Z3293,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1364,(R u44 Z2448 44),Z3372⟩,⟨Z503,(R u90 Z1545 90),(R u101 Z2736 101),Z3823⟩,⟨Z877,Z1732,Z2872,(R Z3956 u76 76)⟩,⟨(R u71 Z1161 71),(R (R Z2167 u108 108) u122 122),(R u121 Z3132 121),(R Z4108 u100 100)⟩⟩,⟨⟨Z160,Z1402,(R u57 Z2497 57),Z3515⟩,⟨(R Z646 u69 69),Z1569,Z2770,Z3866⟩,⟨Z958,(R u101 Z1892 101),(R u57 Z2916 57),Z3990⟩,⟨Z1195,(R u44 Z2232 44),(R Z3184 u64 64),Z4152⟩⟩,⟨⟨(R u71 Z328 71),Z1494,Z2618,Z3617⟩,⟨(R u7 Z723 7),Z1595,Z2795,Z3900⟩,⟨Z1023,(R u101 Z1939 101),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z4042⟩,⟨Z1219,(R u101 Z2317 101),(R Z3235 u64 64),Z1219⟩⟩,⟨⟨(R u1 Z398 1),(R u90 Z1527 90),(R u60 Z2658 60),Z3752⟩,⟨Z780,Z1655,Z2824,(R Z3939 u76 76)⟩,⟨Z1102,Z2053,(R u57 Z3015 57),Z4075⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2369,Z3300,(R u121 (R u90 Z1270 90) 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1372,Z2465,Z3386⟩,⟨(R Z541 u76 76),Z1555,(R Z2748 u113 113),Z3828⟩,⟨Z919,(R (R Z1761 u66 66) u100 100),(R Z2885 u64 64),Z3961⟩,⟨(R u71 Z1169 71),Z2188,(R u121 Z3142 121),(R Z4113 u100 100)⟩⟩,⟨⟨Z261,(R u60 Z1412 60),Z2563,Z3572⟩,⟨Z661,Z1581,Z2776,Z3875⟩,⟨Z970,(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57),Z3995⟩,⟨Z1199,(R u44 Z2238 44),Z3204,Z4157⟩⟩,⟨⟨(R u7 Z339 7),Z1498,(R (R Z2641 u113 113) u116 116),Z3635⟩,⟨(R u71 Z739 71),Z1604,Z2799,Z3908⟩,⟨Z1054,(R u37 (R u7 Z1973 7) 37),(R u57 Z2951 57),Z4052⟩,⟨Z1223,Z2339,Z3257,Z1223⟩⟩,⟨⟨(R u65 Z427 65),(R u90 Z1531 90),(R u60 Z2662 60),Z3757⟩,⟨Z804,(R u37 (R u1 Z1666 1) 37),Z2833,(R Z3944 u76 76)⟩,⟨(R Z1125 u82 82),(R u121 Z2093 121),(R u121 Z3039 121),Z4086⟩,⟨(R u121 Z1277 121),Z2380,(R Z3312 u124 124),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1389,(R Z2482 u108 108),Z3449⟩,⟨Z599,Z1559,Z2758,Z3837⟩,⟨Z940,(R Z1814 u100 100),Z2895,Z3972⟩,⟨Z1182,(R Z2217 u108 108),(R u121 Z3150 121),Z4136⟩⟩,⟨⟨Z289,(R u90 Z1421 90),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3581⟩,⟨Z702,Z1585,Z2784,Z3880⟩,⟨Z994,(R u37 Z1912 37),(R u57 Z2927 57),Z4009⟩,⟨Z1203,(R u60 (R u44 Z2243 44) 60),(R Z3209 u122 122),Z4167⟩⟩,⟨⟨(R u7 Z344 7),Z1504,(R u60 Z2649 60),Z3665⟩,⟨(R u71 Z748 71),(R Z1629 u64 64),Z2804,(R Z3915 u100 100)⟩,⟨(R Z1070 u69 69),(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3000 57) 60),Z4061⟩,⟨Z1227,Z2351,Z3261,Z1227⟩⟩,⟨⟨(R u90 Z472 90),Z1535,(R u60 Z2667 60),Z3778⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1692 65) 101),Z2841,(R (R Z3948 u76 76) u100 100)⟩,⟨(R u7 Z1132 7),(R u121 Z2109 121),Z3105,Z4093⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),Z2409,Z3322,(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
