import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (lf 87045020344130017658339344) (lf 11732412989545260630046) (lf 843849)) (node (node (lf 9887797112474236461060) (lf 13892780056) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875314855) (lf 98531217785703672605851654) (lf 7986798679)) (node (node (lf 83418980732527781374738436) (lf 102266661453876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243495) (lf 101553310987325458780586000) (lf 3293463)) (node (node (lf 50031738707987) (lf 14362894422) (lf 50031738707987) (lf 50031738707987)) (lf 105015642742935) (lf 68725718556701) (lf 3440961))) (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (lf 123708011454617) (lf 140200551833759) (lf 7449960491)) (node (node (lf 9961593105864873607174) (lf 13087506460) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 828755251310133384) (lf 972891882211819656) (lf 1711436586065690716)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 1531270608053633044) (lf 3244321)) (node (node (lf 10478164982626875818004) (lf 126457259802696) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115288604825) (lf 139103053652125) (lf 3293515))) (node (node (node (lf 11074183301) (lf 1105987) (lf 11074183301) (lf 11074183301)) (lf 29140078338083) (lf 869299194305118368) (lf 138554371768524)) (node (node (lf 10805715085) (lf 105564391079976) (lf 10805715085) (lf 10805715085)) (lf 102266259734699) (lf 119860593524930) (lf 3252619)) (node (node (lf 118209782161559) (lf 13087752250) (lf 118209782161559) (lf 118209782161559)) (lf 106114751766697) (lf 119311441764553) (lf 3260715)) (node (node (lf 2214846491) (lf 2080975) (lf 2214846491) (lf 2214846491)) (lf 855787295844155546) (lf 1585320401323032608) (lf 3162463))) (node (node (node (lf 40134926082057) (lf 983047) (lf 40134926082057) (lf 40134926082057)) (lf 125905692598437) (lf 55531042021381) (lf 1007699)) (node (node (lf 10403094675) (lf 102266124582956) (lf 10403094675) (lf 10403094675)) (lf 130303739125901) (lf 13758931085) (lf 3326217)) (node (node (lf 101715094462613) (lf 116561118134336) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 6241869851) (lf 3424567)) (node (node (lf 855771900802187414) (lf 15033368672) (lf 855771900802187414) (lf 855771900802187414)) (lf 139101174472877) (lf 7315693637) (lf 3285391)))) (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (lf 123705863954589) (lf 140200686117051) (lf 991333)) (node (node (lf 95118293082253) (lf 125354526933016) (lf 95118293082253) (lf 95118293082253)) (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 25233924214)) (node (node (lf 99516339626131) (lf 109963242962996) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 941365585509941392) (lf 3424537)) (node (node (lf 102815008792731) (lf 15302418532) (lf 102815008792731) (lf 102815008792731)) (lf 101167352037526) (lf 123709890978005) (lf 3547567))) (node (node (node (lf 1409359877) (lf 11275395112) (lf 1409359877) (lf 1409359877)) (lf 2617548835) (lf 35738356162593) (lf 68726792478821)) (node (node (lf 1433735) (lf 116558702215196) (lf 1433735) (lf 1433735)) (lf 25841543503907) (lf 876621) (lf 16980484285)) (node (node (lf 47830836387863) (lf 12214460470) (lf 47830836387863) (lf 47830836387863)) (lf 3288703017) (lf 1761367) (lf 3227941)) (node (node (lf 121506840682651) (lf 14227767375) (lf 121506840682651) (lf 121506840682651)) (lf 864792845495894168) (lf 9298167940976408625308) (lf 3391829))) (node (node (node (lf 1105927) (lf 1695751) (lf 1105927) (lf 1105927)) (lf 55528894308389) (lf 1597507) (lf 140203773452463)) (node (node (lf 11879456905) (lf 11274936360) (lf 11879456905) (lf 11879456905)) (lf 59926403964965) (lf 6241755205) (lf 3318163)) (node (node (lf 7895918115861830975622) (lf 117660227125306) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 864788446912544936) (lf 119311441666201) (lf 3440941)) (node (node (lf 2080595991) (lf 126458065109076) (lf 2080595991) (lf 2080595991)) (lf 106115557187757) (lf 123709823778976) (lf 3342687))) (node (node (node (lf 92918464454789) (lf 2080775) (lf 92918464454789) (lf 92918464454789)) (lf 99517413499013) (lf 112713432342661) (lf 679987)) (node (node (lf 29138736029715) (lf 109962706092076) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486564) (lf 1695823) (lf 3326221)) (node (node (lf 88520954912905) (lf 126456722931776) (lf 88520954912905) (lf 88520954912905)) (lf 1387137825643986964) (lf 1810525) (lf 3359035)) (node (node (lf 35736342749209) (lf 15301804132) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401697964) (lf 129757741613220) (lf 3457393)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88521223381137) (lf 140200686117039) (lf 8120999977)) (node (node (lf 112711552966797) (lf 17046896664) (lf 112711552966797) (lf 112711552966797)) (lf 3288670247) (lf 44535120437257) (lf 8255266875)) (node (node (lf 117108525703317) (lf 117659824472116) (lf 117108525703317) (lf 117108525703317)) (lf 16040452267) (lf 5704933395) (lf 3244315)) (node (node (lf 120409073885339) (lf 16913031292) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974313) (lf 139103053766813) (lf 3342661))) (node (node (node (lf 4630618117) (lf 12080701492) (lf 4630618117) (lf 4630618117)) (lf 6644129827) (lf 1441187619047604256) (lf 8389501005)) (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (lf 32438747488291) (lf 876611) (lf 2089150)) (node (node (lf 84022336846697872777953286) (lf 123157516910646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416572945) (lf 12618104419007622332438) (lf 3227943)) (node (node (lf 121506572181645) (lf 15033172047) (lf 121506572181645) (lf 121506572181645)) (lf 11585104751532957909034) (lf 12913153249393756454942) (lf 3359063))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (lf 88255274378863047984037892) (lf 811075) (lf 892977)) (node (node (lf 14027202705) (lf 123156577386536) (lf 14027202705) (lf 14027202705)) (lf 11068532857727317475340) (lf 6241755149) (lf 3449251)) (node (node (lf 13745439023113) (lf 12483231802) (lf 13745439023113) (lf 13745439023113)) (lf 3691421747) (lf 123709622395033) (lf 3375413)) (node (node (lf 6375596055) (lf 123159664394326) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 7181475939) (lf 3490145))) (node (node (node (lf 92919001391241) (lf 94568200896536) (lf 92919001391241) (lf 92919001391241)) (lf 30239321546787) (lf 117111747289221) (lf 2072757)) (node (node (lf 29139004497941) (lf 117659287601196) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488437388) (lf 909391) (lf 3260687)) (node (node (lf 7969822190145161576596) (lf 13422362691) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 68725718605853) (lf 3522875)) (node (node (lf 53328528777241) (lf 17047535718) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244535) (lf 15973802182) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (lf 123705863938193) (lf 140200551866551) (lf 598057)) (node (node (lf 253959) (lf 100066027552796) (lf 253959) (lf 253959)) (lf 101716168335497) (lf 972891882211819716) (lf 68727732019293)) (node (node (lf 117108525670533) (lf 12080578612) (lf 117108525670533) (lf 117108525670533)) (lf 8781505959783715651750) (lf 51132995624981) (lf 3490077)) (node (node (lf 981871590655615122) (lf 13893173320) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107875993) (lf 139103322218701) (lf 3162443))) (node (node (node (lf 10000343173) (lf 12885426183) (lf 10000343173) (lf 10000343173)) (lf 11476983971) (lf 106115691389105) (lf 68726792429613)) (node (node (lf 3288473609) (lf 94569274638376) (lf 3288473609) (lf 3288473609)) (lf 10994736881380318601250) (lf 1679555) (lf 3162371)) (node (node (lf 100615582834835) (lf 138550679928886) (lf 100615582834835) (lf 100615582834835)) (lf 91880723694654925561987088) (lf 118761685827734) (lf 3522857)) (node (node (lf 8117414157133615939732) (lf 1695864) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 53332689952801) (lf 3178845))) (node (node (node (lf 1630343) (lf 15033491552) (lf 1630343) (lf 1630343)) (lf 99517413499043) (lf 46734412161093) (lf 974947)) (node (node (lf 1812111379) (lf 138549740404776) (lf 1812111379) (lf 1812111379)) (lf 130304007577771) (lf 15906513101) (lf 3383707)) (node (node (lf 1261021641035644936) (lf 13087801408) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3959873587) (lf 1008925627771322520) (lf 3506485)) (node (node (lf 12819112095) (lf 138552827412566) (lf 12819112095) (lf 12819112095)) (lf 106115557138605) (lf 106993846205060452603936802) (lf 3391845))) (node (node (node (lf 7379382255801213173892) (lf 105563317338136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 100616656707747) (lf 7822338331541218279556) (lf 138553767657652)) (node (node (lf 46732801155093) (lf 11543707692) (lf 46732801155093) (lf 46732801155093)) (lf 4228259887) (lf 1712209) (lf 3227925)) (node (node (lf 1269787) (lf 1695939) (lf 1269787) (lf 1269787)) (lf 11437512784544503578646) (lf 68725987057741) (lf 3326271)) (node (lf 35736342700049) (lf 35738356211743) (lf 843877) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (lf 87046200935750735069642768) (lf 106115691405495) (lf 843817)) (node (node (lf 9887797121270329483268) (lf 116558433779736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005338427555) (lf 127008023060679) (lf 7986798647)) (node (node (lf 86321931657363) (lf 105565196386356) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 123709085556937) (lf 3326231)) (node (node (lf 10404368998033204142098) (lf 15033172035) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 68725718491165) (lf 3473729))) (node (node (node (lf 873787397950718084) (lf 10469212167) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454609) (lf 7084410014100092207262) (lf 7181459499)) (node (node (lf 1302673) (lf 109961632350236) (lf 1302673) (lf 1302673)) (lf 828759099802173576) (lf 972891882211803272) (lf 1711436586065690716)) (node (node (lf 30238247673875) (lf 12214362166) (lf 30238247673875) (lf 30238247673875)) (lf 3288719401) (lf 12544200348022960848916) (lf 3277089)) (node (node (lf 10478164982626875768844) (lf 13422755912) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 864792845495992488) (lf 9298167940976811344076) (lf 3342667))) (node (node (node (lf 13221666949) (lf 1597575) (lf 13221666949) (lf 13221666949)) (lf 55528894275619) (lf 869299194305052832) (lf 138554371571884)) (node (node (lf 11879456909) (lf 11274838056) (lf 11879456909) (lf 11879456909)) (lf 102266259726498) (lf 1679437) (lf 3260675)) (node (node (lf 118209782145171) (lf 109963645616186) (lf 118209782145171) (lf 118209782145171)) (lf 97318390276241) (lf 119311441764505) (lf 3309867)) (node (node (lf 2214846487) (lf 117661971955796) (lf 2214846487) (lf 2214846487)) (lf 103366643761306) (lf 123709823844560) (lf 3211615))) (node (node (node (lf 79791760533807327459983364) (lf 1106040) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 99517145063557) (lf 97926090784102505085681668) (lf 1007667)) (node (node (lf 10403111059) (lf 105564659515436) (lf 10403111059) (lf 10403111059)) (lf 103915728511141) (lf 15906611405) (lf 3178765)) (node (node (lf 119307280507029) (lf 117660629778496) (lf 119307280507029) (lf 119307280507029)) (lf 29140480991253) (lf 6376087579) (lf 3473719)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 6778560549) (lf 3309935)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (lf 106113677910169) (lf 106115691372719) (lf 827465)) (node (node (lf 112710479126669) (lf 126454038577176) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 1646665) (lf 8389615723)) (node (node (lf 117108525670547) (lf 12080242740) (lf 117108525670547) (lf 117108525670547)) (lf 16040468655) (lf 1008921229322190992) (lf 3490073)) (node (node (lf 120407194837147) (lf 983107) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 139103322218715) (lf 3178821))) (node (node (node (lf 2483101701) (lf 11543085063) (lf 2483101701) (lf 2483101701)) (lf 2885984291) (lf 1441187619047604256) (lf 68726792478765)) (node (node (lf 1433759) (lf 117658213859356) (lf 1433759) (lf 1433759)) (lf 32438747504683) (lf 745551) (lf 139104060407996)) (node (node (lf 47832447000599) (lf 13893025846) (lf 47832447000599) (lf 47832447000599)) (lf 35737416605713) (lf 12618104422856248672326) (lf 3309861)) (node (node (lf 86322065875085) (lf 14228774996) (lf 86322065875085) (lf 86322065875085)) (lf 864792845361676440) (lf 53332690034775) (lf 3424597))) (node (node (node (lf 73735) (lf 1105999) (lf 73735) (lf 73735)) (lf 29140078338053) (lf 565315) (lf 131407076245678)) (node (node (lf 14026940553) (lf 13892911144) (lf 14026940553) (lf 14026940553)) (lf 11068262641749675245580) (lf 7315497029) (lf 3326211)) (node (node (lf 7896026205551422750854) (lf 123157785346106) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 797232803100295312) (lf 123709622493385) (lf 3457325)) (node (node (lf 4228112411) (lf 14228062292) (lf 4228112411) (lf 4228112411)) (lf 106115557187741) (lf 123709555343520) (lf 3375457))) (node (node (node (lf 92919001325701) (lf 2080903) (lf 92919001325701) (lf 92919001325701)) (lf 125906229502117) (lf 125908377215173) (lf 13651140118577370775602)) (node (node (lf 46730922074131) (lf 11543371820) (lf 46730922074131) (lf 46730922074131)) (lf 8707655931444491223180) (lf 663631) (lf 3162383)) (node (node (lf 119309428007061) (lf 12885884992) (lf 119309428007061) (lf 119309428007061)) (lf 1387137825643986964) (lf 53332555817045) (lf 3391803)) (node (node (lf 53330676293663) (lf 138553766936676) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808194401632412) (lf 1892455) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (lf 106113677893785) (lf 140200686117023) (lf 6778593321)) (node (node (lf 253969) (lf 92369446043676) (lf 253969) (lf 253969)) (lf 26940786647049) (lf 4899512329) (lf 8255135803)) (node (node (lf 99516071190661) (lf 123157382692916) (lf 99516071190661) (lf 99516071190661)) (lf 12819226791) (lf 6107619411) (lf 3277083)) (node (node (lf 102815008776339) (lf 2080835) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974297) (lf 123709890928845) (lf 3211591))) (node (node (node (lf 2483200005) (lf 12214255623) (lf 2483200005) (lf 2483200005)) (lf 87650737709102135901454371) (lf 175926222913568) (lf 8389500973)) (node (node (lf 2214731789) (lf 10469965852) (lf 2214731789) (lf 2214731789)) (lf 58827831894059) (lf 876635) (lf 17114710206)) (node (node (lf 84023517438318590189256710) (lf 125356540198966) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4362477609) (lf 12618104422856248573974) (lf 3309863)) (node (node (lf 121508719730837) (lf 15034081376) (lf 121508719730837) (lf 121508719730837)) (lf 11585104751532957909018) (lf 12913148743045081579550) (lf 3408215))) (node (node (node (lf 1122439) (lf 14362001415) (lf 1122439) (lf 1122439)) (lf 95119098552483) (lf 1614019) (lf 7315529777)) (node (node (lf 7674638256168252833928) (lf 125355600674856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11068532859376786243596) (lf 7315496973) (lf 3482023)) (node (node (lf 18143619768329) (lf 138550948364346) (lf 18143619768329) (lf 18143619768329)) (lf 3959857203) (lf 1008925627905638600) (lf 3391797)) (node (node (lf 6375858207) (lf 125358687682646) (lf 6375858207) (lf 6375858207)) (lf 103916399599773) (lf 6778806307) (lf 3514795))) (node (node (node (lf 110511187435657) (lf 98966247473176) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 125907840311429) (lf 1876181)) (node (node (lf 46731190542357) (lf 123156845821996) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 1712335) (lf 3293455)) (node (node (lf 7969822186296669536392) (lf 13423370312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 53332555767885) (lf 3162431)) (node (node (lf 35736342732817) (lf 16912449656) (lf 35736342732817) (lf 35736342732817)) (lf 35738356244527) (lf 15973802150) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (lf 123708011454621) (lf 140200551866543) (lf 8120770601)) (node (node (lf 385031) (lf 102265050841116) (lf 385031) (lf 385031)) (lf 6789194545579406164104) (lf 7969930299079227113608) (lf 1711436586065690716)) (node (node (lf 117110136348821) (lf 138550545711156) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 46734814781461) (lf 3522845)) (node (node (lf 981886983952621714) (lf 116561655005256) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288703145) (lf 123709890863261) (lf 3195211))) (node (node (node (lf 11074084997) (lf 12886007872) (lf 11074084997) (lf 11074084997)) (lf 93469629776035) (lf 106115691389089) (lf 68726792233005)) (node (node (lf 3288604689) (lf 98967321215016) (lf 3288604689) (lf 3288604689)) (lf 102816082665643) (lf 1794253) (lf 3187075)) (node (node (lf 118207768879251) (lf 17047142454) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526761) (lf 118761685827734) (lf 3162411)) (node (node (lf 8117414157133615939724) (lf 16912449615) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 855787295844155546) (lf 1585320401457348688) (lf 3244381))) (node (node (node (lf 1122313) (lf 15301640199) (lf 1122313) (lf 1122313)) (lf 125905692565667) (lf 55531042054213) (lf 974931)) (node (node (lf 5570207763) (lf 17047027752) (lf 5570207763) (lf 5570207763)) (lf 95119232770189) (lf 14027432077) (lf 3178761)) (node (node (lf 1261025489527685128) (lf 109964048269376) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3691405347) (lf 1794139) (lf 3522869)) (node (node (lf 10671579287) (lf 17047404630) (lf 10671579287) (lf 10671579287)) (lf 106115557138589) (lf 1876069) (lf 3424613))) (node (node (node (lf 1155085) (lf 10201096216) (lf 1155085) (lf 1155085)) (lf 127004935774371) (lf 8412670172895966150788) (lf 8121147495)) (node (node (lf 29139004465157) (lf 138550008840236) (lf 29139004465157) (lf 29139004465157)) (lf 3154468903) (lf 6510223437) (lf 3211543)) (node (node (lf 32437673631771) (lf 14227767363) (lf 32437673631771) (lf 32437673631771)) (lf 11437512780695877238806) (lf 68725987057693) (lf 3350935)) (node (lf 53328528744465) (lf 34638576148527) (lf 8121016421) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (lf 88521357631641) (lf 106115691405487) (lf 8121016393)) (node (node (lf 86321394720901) (lf 117657945423896) (lf 86321394720901) (lf 86321394720901)) (lf 127005875298467) (lf 7896134315035445444742) (lf 7986667575)) (node (node (lf 99516071190675) (lf 12080144436) (lf 99516071190675) (lf 99516071190675)) (lf 11879702699) (lf 123709085556881) (lf 3375385)) (node (node (lf 10404369013426501148690) (lf 15033983072) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104465954168998) (lf 105180088500219139439820828) (lf 3506497))) (node (node (node (lf 1089541) (lf 10470088732) (lf 1089541) (lf 1089541)) (lf 8265006124671624773776) (lf 9371810785588751483038) (lf 1941613)) (node (node (lf 1433745) (lf 10469629980) (lf 1433745) (lf 1433745)) (lf 828759099802157192) (lf 647245) (lf 208915598770268)) (node (node (lf 47830433718291) (lf 13087719478) (lf 47830433718291) (lf 47830433718291)) (lf 4362477615) (lf 1531274456545656852) (lf 3359011)) (node (node (lf 88521223397525) (lf 138551887888456) (lf 88521223397525) (lf 88521223397525)) (lf 864792845495992472) (lf 9298167940976811344028) (lf 3244369))) (node (node (node (lf 13221798021) (lf 13422362631) (lf 13221798021) (lf 13221798021)) (lf 29140078370853) (lf 869299194036617376) (lf 1957999)) (node (node (lf 14026940557) (lf 13087604776) (lf 14026940557) (lf 14026940557)) (lf 1417261) (lf 5436448837) (lf 3285391)) (node (node (lf 118209782210711) (lf 13893058618) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766673) (lf 123709622509769) (lf 3326251)) (node (node (lf 4228128799) (lf 123159530176596) (lf 4228128799) (lf 4228128799)) (lf 104466155389082) (lf 1013430876934635680) (lf 3277151))) (node (node (node (lf 79791760605864921497911300) (lf 16912449543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 125906229469349) (lf 97926681079912863791333380) (lf 811091)) (node (node (lf 84672462880915) (lf 11543273516) (lf 84672462880915) (lf 84672462880915)) (lf 97318390243469) (lf 14832738445) (lf 3195149)) (node (node (lf 119307817394327) (lf 123158187999296) (lf 119307817394327) (lf 119307817394327)) (lf 169328347856932) (lf 14832853147) (lf 3506487)) (node (node (lf 18144022470681) (lf 17047486560) (lf 18144022470681) (lf 18144022470681)) (lf 103915996946589) (lf 59930162274341) (lf 3408241)))) (node (node (node (node (lf 548883) (lf 3342715) (lf 548883) (lf 548883)) (lf 123705863954585) (lf 106115691372703) (lf 827433)) (node (node (lf 95118293049477) (lf 10201530392) (lf 95118293049477) (lf 95118293049477)) (lf 22542605918217) (lf 44535120453701) (lf 8389615707)) (node (node (lf 86321931657349) (lf 13893009460) (lf 86321931657349) (lf 86321931657349)) (lf 11745452199) (lf 5839167571) (lf 3522841)) (node (node (lf 102814874558611) (lf 1597560) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 123709890977949) (lf 3195205))) (node (node (node (lf 4630585349) (lf 11543830572) (lf 4630585349) (lf 4630585349)) (lf 6644080675) (lf 175926223028272) (lf 8389501029)) (node (node (lf 1695903) (lf 123155772080156) (lf 1695903) (lf 1695903)) (lf 32438613270563) (lf 876623) (lf 2089198)) (node (node (lf 47832446984211) (lf 116560447045686) (lf 47832446984211) (lf 47832446984211)) (lf 4362477613) (lf 12617996332616565440534) (lf 3162407)) (node (node (lf 121506572230805) (lf 14362001487) (lf 121506572230805) (lf 121506572230805)) (lf 1531963) (lf 53332690001951) (lf 3490133))) (node (node (node (lf 188423) (lf 1695879) (lf 188423) (lf 188423)) (lf 55528894341157) (lf 581699) (lf 139654017433774)) (node (node (lf 11879587985) (lf 116559507521576) (lf 11879587985) (lf 11879587985)) (lf 11068532859376786292772) (lf 5167947789) (lf 3350935)) (node (node (lf 1253401) (lf 125356808634426) (lf 1253401) (lf 1253401)) (lf 864788446912544912) (lf 123709622493337) (lf 3522861)) (node (node (lf 6375596059) (lf 138552693194836) (lf 6375596059) (lf 6375596059)) (lf 139101174472891) (lf 1013430876934635680) (lf 3408225))) (node (node (node (lf 110511187370117) (lf 85772107743256) (lf 110511187370117) (lf 110511187370117)) (lf 125905692565637) (lf 117111478853765) (lf 2072805)) (node (node (lf 29139004465171) (lf 13892943916) (lf 29139004465171) (lf 29139004465171)) (lf 8707709976289488486540) (lf 647239) (lf 3211535)) (node (node (lf 6789122479188201341064) (lf 138551351017536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 169328347742228) (lf 68725987057755) (lf 3440955)) (node (node (lf 18143888220177) (lf 17047519332) (lf 18143888220177) (lf 18143888220177)) (lf 9298010295745849426076) (lf 7449927751) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 105015911309487) (lf 991305)) (node (node (lf 385041) (lf 94568469331996) (lf 385041) (lf 385041)) (lf 3288670217) (lf 114912455614661) (lf 13946297033705294348346)) (node (node (lf 117108257235077) (lf 125356405981236) (lf 117108257235077) (lf 117108257235077)) (lf 16040452263) (lf 5839151123) (lf 3326235)) (node (node (lf 120409073901723) (lf 2080963) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719529) (lf 139103322218709) (lf 3227975))) (node (node (node (lf 4630683653) (lf 12214919222) (lf 4630683653) (lf 4630683653)) (lf 11208532131) (lf 106115691421881) (lf 7315497005)) (node (node (lf 5435957261) (lf 138548935098396) (lf 5435957261) (lf 5435957261)) (lf 58827831861283) (lf 12175328519692063703106) (lf 17114710206)) (node (node (lf 84023517546408279781031942) (lf 126456051843126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3288670225) (lf 14497276102) (lf 3408169)) (node (node (lf 6936696433977169445004) (lf 15301640271) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11585104751532957843482) (lf 1843297) (lf 3490135))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (lf 99517145063587) (lf 1630403) (lf 1657385143260282928)) (node (node (lf 1204243) (lf 126455112319016) (lf 1204243) (lf 1204243)) (lf 97318390292645) (lf 14027432133) (lf 3514795)) (node (node (lf 10330320810210796666888) (lf 17047175226) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187619) (lf 1008925627905638552) (lf 3424565)) (node (node (lf 10805829787) (lf 126458199326806) (lf 10805829787) (lf 10805829787)) (lf 139100906021037) (lf 7181492323) (lf 3539297))) (node (node (node (lf 110512261177481) (lf 100065759117336) (lf 110512261177481) (lf 110512261177481)) (lf 30239724199971) (lf 125908377182341) (lf 1876149)) (node (node (lf 29138736029701) (lf 125355869110316) (lf 29138736029701) (lf 29138736029701)) (lf 3288719403) (lf 1695943) (lf 3326223)) (node (node (lf 7969822190145161576584) (lf 1695811) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437260579116744491030) (lf 68725987057749) (lf 3277119)) (node (node (lf 53328528777233) (lf 2080888) (lf 53328528777233) (lf 53328528777233)) (lf 35738356244511) (lf 15503769766) (lf 3211639)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 106113677861009) (lf 140200551866527) (lf 7315742819)) (node (node (lf 647199) (lf 105563585773596) (lf 647199) (lf 647199)) (lf 828759099802173604) (lf 936859236700815496) (lf 208915598884972)) (node (node (lf 7822230218758660702340) (lf 17047126068) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35737416622125) (lf 1531274456545771588) (lf 3178785)) (node (node (lf 1286173) (lf 123158724870216) (lf 1286173) (lf 1286173)) (lf 106115288703129) (lf 139103322218653) (lf 3244363))) (node (node (node (lf 13221568645) (lf 548871) (lf 13221568645) (lf 13221568645)) (lf 1351717) (lf 7121298999747529801888) (lf 130307497500845)) (node (node (lf 5436088337) (lf 100066832859176) (lf 5436088337) (lf 5436088337)) (lf 102815948431523) (lf 1794255) (lf 3195139)) (node (node (lf 100615985504407) (lf 105565599039546) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783085) (lf 14430027926) (lf 3195179)) (node (node (lf 8117414155484147122316) (lf 16913129596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 104466222637226) (lf 1585320401457348640) (lf 3277149))) (node (node (node (lf 22541666164741) (lf 15301927012) (lf 22541666164741) (lf 22541666164741)) (lf 99517413531813) (lf 46734143692805) (lf 974899)) (node (node (lf 1812127763) (lf 98967589650476) (lf 1812127763) (lf 1812127763)) (lf 130303739125925) (lf 14832738501) (lf 3211529)) (node (node (lf 1261025489527668744) (lf 12885549120) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3691405331) (lf 6376104027) (lf 3359031)) (node (node (lf 12819095707) (lf 125359358771296) (lf 12819095707) (lf 12819095707)) (lf 139101174472885) (lf 6778806341) (lf 3457381))) (node (node (node (lf 24740957921293) (lf 13087473688) (lf 24740957921293) (lf 24740957921293)) (lf 100617059377319) (lf 1630279) (lf 8121147479)) (node (node (lf 46732801187861) (lf 17047060524) (lf 46732801187861) (lf 46732801187861)) (lf 4228243499) (lf 6510223433) (lf 3227927)) (node (node (lf 32437539397651) (lf 14228676692) (lf 32437539397651) (lf 32437539397651)) (lf 11437512784544503480342) (lf 68725718556749) (lf 3375425)) (node (lf 53330676293657) (lf 34638576148511) (lf 6913040457) (lf 3408249))))) (node (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (lf 106113677910173) (lf 106115691405471) (lf 8121016361)) (node (node (lf 95117487743109) (lf 123155503644696) (lf 95117487743109) (lf 95117487743109)) (lf 127005875364007) (lf 8486430125394151096454) (lf 13798705064517816729654)) (node (node (lf 117108257235091) (lf 13087703092) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 123709085524113) (lf 3408153)) (node (node (lf 87421711769747) (lf 15301640259) (lf 87421711769747) (lf 87421711769747)) (lf 104465954168982) (lf 105181121531399715726917660) (lf 3522881))) (node (node (node (lf 872488965) (lf 11274616839) (lf 872488965) (lf 872488965)) (lf 1335331) (lf 1581121) (lf 8389501035)) (node (node (lf 1302663) (lf 13892812828) (lf 1302663) (lf 1302663)) (lf 1400875) (lf 630851) (lf 16980484317)) (node (node (lf 30238650343447) (lf 109963377180726) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605737) (lf 990910679573102740) (lf 3178789)) (node (node (lf 88521223397517) (lf 17047289928) (lf 88521223397517) (lf 88521223397517)) (lf 833265998702641304) (lf 9298154428528259072156) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 13422878792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29139809902597) (lf 869298094524989600) (lf 13503516619794991923246)) (node (node (lf 10805715081) (lf 109962437656616) (lf 10805715081) (lf 10805715081)) (lf 59926672416811) (lf 7315529805) (lf 3293443)) (node (node (lf 6715326495144419672198) (lf 116560715481146) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751733905) (lf 123709622509721) (lf 3391789)) (node (node (lf 6375612447) (lf 125358553464916) (lf 6375612447) (lf 6375612447)) (lf 106115557187765) (lf 123709823844512) (lf 3318163))) (node (node (node (lf 84122371432581) (lf 16912539772) (lf 84122371432581) (lf 84122371432581)) (lf 125905424130181) (lf 125907840344261) (lf 811059)) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (lf 6936768500368374268044) (lf 8707854109071898083468) (lf 3244301)) (node (node (lf 119307280507017) (lf 125357211287616) (lf 119307280507017) (lf 119307280507017)) (lf 169328347856916) (lf 14765744282) (lf 3522871)) (node (node (lf 35736342749213) (lf 126459138850916) (lf 35736342749213) (lf 35736342749213)) (lf 139100905906333) (lf 13134568224772871192612) (lf 3441009)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (lf 123708011454623) (lf 140200686117047) (lf 8121000009)) (node (node (lf 112710479093893) (lf 138548666662936) (lf 112710479093893) (lf 112710479093893)) (lf 26940786663433) (lf 5436416069) (lf 8389615675)) (node (node (lf 99516339658901) (lf 116560312827956) (lf 99516339658901) (lf 99516339658901)) (lf 12819226795) (lf 6107603027) (lf 3195163)) (node (node (lf 120407060603027) (lf 16912449603) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719541) (lf 121510733455517) (lf 3227973))) (node (node (node (lf 2483134469) (lf 12080021511) (lf 2483134469) (lf 2483134469)) (lf 2886000675) (lf 175926223028256) (lf 7315693613)) (node (node (lf 927837191354318982) (lf 125354795368476) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827831877675) (lf 745539) (lf 17114710206)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 3288702993) (lf 12618104422856248672278) (lf 3211559)) (node (node (lf 121506572230797) (lf 14362992726) (lf 121506572230797) (lf 121506572230797)) (lf 11584834533905444192282) (lf 105784551419033653416149022) (lf 3539285))) (node (node (node (lf 319495) (lf 14227767303) (lf 319495) (lf 319495)) (lf 55528894275589) (lf 680003) (lf 893009)) (node (node (lf 14027071633) (lf 117659019165736) (lf 14027071633) (lf 14027071633)) (lf 11068532859376786292748) (lf 7315628109) (lf 3416479)) (node (node (lf 18143619768341) (lf 126456320278586) (lf 18143619768341) (lf 18143619768341)) (lf 864788446778294416) (lf 119311307448473) (lf 3178801)) (node (node (lf 4228112407) (lf 17047388244) (lf 4228112407) (lf 4228112407)) (lf 103916399665325) (lf 6913040483) (lf 3440993))) (node (node (node (lf 110512261111941) (lf 92369177608216) (lf 110512261111941) (lf 110512261111941)) (lf 1368103) (lf 125907571875973) (lf 2072789)) (node (node (lf 46732801122323) (lf 116559775957036) (lf 46732801122323) (lf 46732801122323)) (lf 8707709974640019669132) (lf 778319) (lf 3244303)) (node (node (lf 7969714099905612644488) (lf 17047224384) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416622757) (lf 68725718605909) (lf 3473723)) (node (node (lf 35736342732825) (lf 15436021862) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 131407143297191) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (lf 106113677893777) (lf 105015911309471) (lf 991273)) (node (node (lf 647185) (lf 98966515908636) (lf 647185) (lf 647185)) (lf 10920688686960707141640) (lf 110514274869385) (lf 2072701)) (node (node (lf 99516339626117) (lf 126455917625396) (lf 99516339626117) (lf 99516339626117)) (lf 16040583343) (lf 1744981) (lf 3391773)) (node (node (lf 120409073868947) (lf 13422420040) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 123709890928797) (lf 3342663))) (node (node (node (lf 4630814725) (lf 12483354682) (lf 4630814725) (lf 4630814725)) (lf 11476967587) (lf 106115691421857) (lf 68726792429645)) (node (node (lf 2214731785) (lf 17046929436) (lf 2214731785) (lf 2214731785)) (lf 10994736874783114616866) (lf 1695949) (lf 17114710206)) (node (node (lf 87421443301523) (lf 12214796342) (lf 87421443301523) (lf 87421443301523)) (lf 4362477585) (lf 14497276054) (lf 3457321)) (node (node (lf 8117288054694580748428) (lf 983119) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11585104749883086422042) (lf 53332690051105) (lf 3539287))) (node (node (node (lf 1368199) (lf 15033171975) (lf 1368199) (lf 1368199)) (lf 125905424130211) (lf 1613893) (lf 1007735)) (node (node (lf 1543675923) (lf 11275272232) (lf 1543675923) (lf 1543675923)) (lf 97318390292621) (lf 14832771277) (lf 3547567)) (node (node (lf 1261025489527685140) (lf 12885450816) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3557187603) (lf 977398781112287384) (lf 3473717)) (node (node (lf 10805829783) (lf 14362280022) (lf 10805829783) (lf 10805829783)) (lf 139100906021021) (lf 6913024035) (lf 3342691))) (node (node (node (lf 110512261243017) (lf 102264782405656) (lf 110512261243017) (lf 110512261243017)) (lf 88859811084653856798556166) (lf 8412670172896167502018) (lf 1745077)) (node (node (lf 46730922074117) (lf 126455380754476) (lf 46730922074117) (lf 46730922074117)) (lf 3288719399) (lf 1958095) (lf 3178773)) (node (node (lf 7969822190145161560200) (lf 1597519) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437512784544503578662) (lf 53332555767837) (lf 3309887)) (node (node (lf 53330676293661) (lf 17047715964) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211759) (lf 130857387475110) (lf 3228023)))) (node (node (node (node (lf 1597587) (lf 10200743943) (lf 1597587) (lf 1597587)) (lf 123705863905425) (lf 140200551833775) (lf 7315742763)) (node (node (lf 647215) (lf 10469531676) (lf 647215) (lf 647215)) (lf 792726454291169416) (lf 972888033719779464) (lf 208915598884956)) (node (node (lf 7822230220957683957892) (lf 102266795671606) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288719405) (lf 1531274456545771540) (lf 3211553)) (node (node (lf 15944730714125) (lf 125357748158536) (lf 15944730714125) (lf 15944730714125)) (lf 101716973658265) (lf 121510330736797) (lf 3260747))) (node (node (node (lf 13221601413) (lf 1597447) (lf 13221601413) (lf 13221601413)) (lf 29139809902627) (lf 869299194305118384) (lf 139104127393965)) (node (node (lf 5436219409) (lf 102265856147496) (lf 5436219409) (lf 5436219409)) (lf 95669055742114) (lf 1794243) (lf 3227907)) (node (node (lf 118208171548823) (lf 12482797626) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783081) (lf 123709622509781) (lf 3244331)) (node (node (lf 8117414157133615890572) (lf 2080847) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 104466222637210) (lf 1585320401457250336) (lf 3342685))) (node (node (node (lf 22541666230281) (lf 15435874311) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552453) (lf 55531042086981) (lf 1007715)) (node (node (lf 10134659219) (lf 100067101294636) (lf 10134659219) (lf 10134659219)) (lf 103915460059277) (lf 15906480325) (lf 3227913)) (node (node (lf 84122774184073) (lf 13893107776) (lf 84122774184073) (lf 84122774184073)) (lf 3959840803) (lf 6241869907) (lf 3408183)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (lf 106115557073053) (lf 59930162520101) (lf 3244399))) (node (node (node (lf 24740957888517) (lf 109961363914776) (lf 24740957888517) (lf 24740957888517)) (lf 127005338443943) (lf 56630687899719) (lf 8121147447)) (node (node (lf 46732801122309) (lf 100067638165556) (lf 46732801122309) (lf 46732801122309)) (lf 7449468971) (lf 6510223377) (lf 3277079)) (node (node (lf 50031738724379) (lf 14362001475) (lf 50031738724379) (lf 50031738724379)) (lf 93696104730988573316399126) (lf 51132995575837) (lf 3408193)) (node (lf 53330676293649) (lf 11732417495893935505438) (lf 991335) (lf 3424633))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc44fcc32d0859 0x27f6304893293f7 0x27fe30485ff13cd 0x2806297866906f1) (w 0x280e1ef821b0885 0x281610c8209015d 0x281e1e983b905d9 0x1d3e37588090e9d)) (q (w 0x1ff4504c8130ea5 0x204440987fc9417 0x283e347869c941b 0x1e72508c6d10ea9) (w 0x4425a86bf0ff2 0x285640987a89427 0xd9a50bc6d70f0d 0xd4c1b24a1986a2))) (q (q (w 0x1f763f587dc9437 0x44360c6c10d7d 0x1af440586ec943b 0x1e0250fc0110142) (w 0x10bc3ff8a219002 0x289640e875c9447 0xe6c21f4a278efa 0x28ae51287fa9453)) (q (w 0x1dfc516c8131021 0x28c6217869f145f 0x28c2519ca2f085d 0x8dc1614a3183fa) (w 0xd9a11bc2f105da 0x1b543d64a3586a6 0x28e65088814946f 0xd4c51dc6a306ce)))) (q (q (q (w 0x28fe36b8806947b 0x29061078223015d 0xd92521c13701c9 0x9141b24a45849a) (w 0x28436686f4948f 0x292604482f08deb 0x19437588090db5 0x16c0ad4a4b8142)) (q (w 0x293e3f6866a949b 0x1a7a528c21f015d 0x28dc3ac4a538b02 0x295e40e880e94ab) (w 0x2966335869f0fda 0x1c1a52dc40f0d61 0x297e3a98a5d9026 0x1b5c3ad4a6182b2))) (q (q (w 0x166c2c684c094c7 0x1d86400876094cb 0x299e0ed80e3028d 0xeca534c8010ffd) (w 0x1b5c3b34a6b82f2 0x29b609c83868ecf 0x10ca537ca2d0fc9 0x204c3e64a718efe)) (q (w 0x1f42539c5bd1022 0x29d63c287d18fa6 0x1ac253bca2f0865 0x77c0a44a7987de) (w 0x190a53dc3850712 0x202c3cd464389c6 0x29f605084b50dda 0x29fe3ae881d0e09))))) (q (q (q (q (w 0x9941504a8182ae 0x15244eb4a83873e 0x2a1e1cf88d6950b 0x2a262a8822102e9) (w 0x1d0638987e10e81 0x2a2e4b3822113b9 0x2a364a088370045 0x25aa3edc8010fb5)) (q (w 0x153c4e54a8f8742 0x2a4e1cf89189523 0x1ff24bec97d0045 0x202c39e4a95942a) (w 0x153c08381728e7b 0x2a66504877e952f 0xa6a54dc261053d 0x2a761a0825d0736))) (q (q (w 0x1c3a3a3c8130e8d 0x15dc292470f9016 0x2a8624185f4953f 0x1a92551c5810d45) (w 0x1f342e04aa58b02 0x14342904aa78d9e 0x170436887ce9553 0x127c26a847a9557)) (q (w 0x1b24380447b8942 0x1b2620486b089ab 0x2ba380c8130fb1 0x1fac3a547d9867e) (w 0x1c6a556c8170e97 0x9f4151471b8dae 0xe22558c33f155f 0x7640574ab384f2)))) (q (q (q (w 0x206255bc309156b 0x101c0574ab98fa6 0x2aee1a88376880f 0x2af62298455093d) (w 0x103c3574abf8046 0x2b0e1a883689583 0x1a72562c2790535 0x1a7a556c2d3155a)) (q (w 0x2b262918ac78cc2 0x1604565c68f0d3d 0x2b3e2418538959b 0x29c63a986cf14e1) (w 0xa82568c6b113c9 0x204c38b4ad38502 0x235424188ce8e2f 0xa8256ac67b0cfa))) (q (q (w 0xc3c0574ad784ae 0x2b6e52a836a95b3 0xba256ec2610549 0x29542904adf857a) (w 0x2b8e13e80ae95c3 0xa92572c5750b81 0x2ba11ac2a3046a 0x1104573c4110826)) (q (w 0x2bae33e868895d3 0x2bb605782bb0781 0x1732577c67f0d11 0x28fc3444af18a06) (w 0x28fe21987878f0e 0xb2c169861f0571 0x2bd631c86a495e7 0xe1a57bc41b0779)))))) (q (q (q (q (q (w 0x19c44f94af98832 0x2bf619d80ae95f7 0xefc1e181d915b1 0xef257fc1d515b3) (w 0x10fa580c2bb080a 0x10142034b03867e 0x1b3636687a2880f 0x1a22582c33b05cd)) (q (w 0x2c265618b079416 0x5ba585c65d0d11 0x1acc4e04b0d842a 0xaf41e146b389ee) (w 0x1b643b483b2961f 0x2c460c483c28db3 0x2ba589c2530535 0x2c140574b158312))) (q (q (w 0x1a220d5c1890356 0x2c5e3678b058ffa 0x25ba58cc60912cd 0xd4c56d4b1b8d62) (w 0x2c7e32d8688963b 0x2ba590c41912dd 0x2702591c41b083a 0xd4c1b54b258812)) (q (w 0x2ca60c481e0964f 0x2b4610681d915a1 0x1482595c67f147d 0x1dfc32d86cf0f52) (w 0x1c62367c433147e 0x10541de47198daa 0x2cbe1e783be965b 0x2cc61ac83f10765)))) (q (q (q (w 0xeea3cdc79b0969 0x120c29e4b33857a 0x2c5615d8b14966b 0xefa596c2bb1659) (w 0x2cb40578189082e 0x2ce6331869e966f 0x2c3259dc2bd0779 0xd045894b0d8aa2)) (q (w 0x20543d68ac8967b 0x1d543ac86d10daa 0x1b5640087aa8da3 0x28bc2184ac9902a) (w 0x2cfe34783f10d3e 0x2d0618a830b0545 0x2d0e109821512c9 0x2d1648c824913d1))) (q (q (w 0x3e41b386690a41 0x2d26286852e968f 0x1a725a5c8011029 0xd4c1b58b4d9472) (w 0x2d4640586bc969f 0x12d25a9c141159d 0x1e2a35dc6bb0f32 0x1e6623287991012)) (q (w 0x147c28e84b501fe 0x1a6c330868d0d16 0x2ba5aac7a91022 0x14d2185c0cd0616) (w 0x50429b4b578906 0x2d6e14085f496b3 0x1da25aec5ff1161 0x4f40574a5794ae))))) (q (q (q (q (w 0x2d8633988ae96bf 0x17d41408aef1131 0x2d765ae86171126 0x22c42418aeb1155) (w 0x228a455cb5d0bfe 0x8a455c8ab0c2a 0x1bda458c26d04b6 0x4408086b91012)) (q (w 0x2d8e06680ae96bb 0x2d9637887e10ee9 0x11125b3c0a10802 0x2da610e83470742) (w 0x1ec25b5c4e30981 0x3e41b647b1903a 0x2dbe505836496db 0x2dc60fe8a770d39))) (q (q (w 0xdea5b9c65f0d39 0x10b25bac04d009e 0x1a3c1f8869d145e 0x282e505836696ef) (w 0x2de6196863316ed 0x29425bdc1410711 0xd4c523420d841a 0x2886510870894a3)) (q (w 0x66a5bec7d30e15 0x8e41614b7f83b6 0x2441784b81861a 0x12d4362879e9707) (w 0xe123cfc7bd0d8b 0x282c3444b8584f2 0x2e1e07c85209417 0xe1a5c4c0e7037d)))) (q (q (q (w 0x27c25c5c1410732 0xfbc1c24b8d8cf6 0x2e460a08386971f 0x14925c9c32d0865) (w 0x116c5544b9588b6 0x2e562bb8b94972f 0x38c5bf4b9981fa 0x2e6e0fe815696ff)) (q (w 0x14e25cec5b702ad 0x29743d44b9f8282 0x2e860f7842e94bb 0x24ea3cec79d0969) (w 0x50c1c44ba38cfe 0x2e9e27e85c0974b 0xb025d4c2810709 0x1b4c39b4bab860a))) (q (q (w 0x1cde52f815c8da7 0x1c32376c6ed0141 0x200438446d78dae 0x2eb6316869c8e13) (w 0x2e9a5d7cab90e15 0x7c42e04bb18f9e 0xce43a780a09767 0xd1419e80ae8673)) (q (w 0x4ac34283788e9f 0x29ee13c8a7a976b 0x1a8c5dbcac90a3d 0x2eee334851e9773) (w 0x1d4c3d48bbd86d2 0x2f061248ac2977f 0x2f0e0938123143d 0x147a5e2c35106c9))))))) (q (q (q (q (q (q (w 0x15d428f4bc78cc2 0x17542eb8a129793 0x175e03b849e8bab 0x2f2e08681030045) (w 0xda402d823d0535 0x18b43524bcd82ba 0x2f4607c815c979f 0x27b2555caab0ffd)) (q (w 0xfbc1c64bd38cea 0x2f5e33b891c97ab 0x2f665e48ac90d3d 0x269a5edca230d11) (w 0x2b2c4aa4bdd8c1e 0x2f8658b881097bf 0xe241c383131569 0x165c2a58526956b))) (q (q (w 0x2f9633789ce97c7 0xd9a5f3c66d13d9 0x1d641b34be981e2 0x236a385c70b0fa6) (w 0xd441bd4beb8c2e 0x1c2e385815c97db 0x2fbe0ad8a210865 0x1a7a5f8c26f0719)) (q (w 0x20543d68bf3978e 0x1d543ac88010fa6 0x1c2e07c870a97eb 0x2f4a5fbca27085d) (w 0x1e8c25a4bd38c22 0x2fee1cd837097f3 0x1a3c5fec57b0d3d 0x3f45dd8a0a97ff)))) (q (q (q (w 0x1a243fe88130f52 0x300e52a851e9803 0xd0421f4c0586ce 0x2a9e5538810980f) (w 0x1b7a54aca950a39 0x2c5c5aa46df8ff2 0x25744ab84fb0c9e 0x25ac33e86751206)) (q (w 0x259c33989610aea 0x9d4050464f89fa 0x1f8435f86f10022 0x80439087230ff2) (w 0x2484058835106ee 0x106c20e8419015e 0x3f44b786b107de 0x16b407c80ef01fe))) (q (q (w 0x16ec2e08bc9127a 0x20543e787a91596 0x207440088130eba 0x20e43fd87ff0ffa) (w 0x20ec4af895d12ae 0x9d62ba850d0cfa 0xa043e7c0770545 0x193c13a8688962f)) (q (w 0x25ac4b089030cfa 0x25944b386730cea 0x3e407e820084eb 0x9d4304896a8403) (w 0x193e2ba86a484eb 0x423c7c7f90f1d 0x6fa5aac8090d72 0x14aa604c0890422))))) (q (q (q (q (w 0xa8a605c5130b56 0x6340dc4c0d80ea 0x304615e823a981f 0x94c609c2bd05cd) (w 0x305e0908536982b 0x2ce260cc4190d61 0x1a7a60dc65d17c2 0x195c60ec7551696)) (q (w 0x307e60d8a0b06ce 0x282a610c837015d 0x1a7a611c6690cb6 0x30741b34c2597c2) (w 0x197432d8c04983b 0x30a607c8c1e984f 0xa045504c2b8ad2 0x30be140838a985b))) (q (q (w 0x16962d484bb0b49 0x1a7a2d4cbe11595 0x1ff440a86890cae 0x1d4c3aa88131002) (w 0x30c660d8a470ea7 0x1d4e60d875306c9 0x306e13f86490be5 0x30ce25c84bf0b45)) (q (w 0x1d4a61ac50d0a61 0x1dc1504c378ad2 0x1854140899f1873 0x2bbc4fe4c3b93fe) (w 0x204440987fd1876 0x18cc46986a50742 0x30ee126823d1862 0x30f634f86610a39)))) (q (q (q (w 0x200440988150f52 0x1a9261fc7ff0ffa 0x1a9255cc7ad1572 0x2c7c28e4c418c66) (w 0x205440087ab163f 0x115c61f86330d4a 0x30dc11e8c3b0bd2 0x1a5c16286430ad2)) (q (w 0x17a422b8b1e986f 0x1ff411e824d1112 0x20043d588111026 0x18cc3528753102a) (w 0x190c2b48c2b186e 0x2482321c697058a 0x19f433f8963185a 0x18544b4895b0d12))) (q (q (w 0x1ff461888c10bfe 0x18cc35288111026 0x34a321c5690c86 0x2f8435247ab80e2) (w 0x30ae3d887fa963f 0x30de2838ae70d61 0x5d261dc0e706cd 0x141c2e54c438282)) (q (w 0x107c21080ae988b 0x258c2a38b58988f 0xd1c3ec4c498cfa 0x20a430d88468fb3) (w 0x23145328892908f 0x30de61b85ca9897 0x3136206840b015d 0x2682627c54916ad)))))) (q (q (q (q (q (w 0x47a4d0c5ff0c2a 0x8842d24c518082 0x4f45714c538426 0x147a571c387070a) (w 0x17fc4b44c558a1a 0x316613085e898af 0x9d258cc8e31632 0x2c6427184c10b1a)) (q (w 0x147407e8457113a 0x313c4b1850d0a3e 0x190c4af89590ad2 0x1ff440987a918ae) (w 0x9d6490867f0d12 0x1a6c58cc6250bd1 0x178c330845712ce 0x2b0c28f8525047a))) (q (q (w 0x1ea413a887901f2 0x1e2440988150eb6 0x1ffc40387fd1002 0x248433f85690d12) (w 0x315e09d853684eb 0x1a2262dc6610d35 0x1a2254ac50d152a 0x185c4604c5d9456)) (q (w 0xdea13ac27518bf 0xe842234c618242 0x30de2a28c3698c7 0x14c4128b0d1041) (w 0x299444d4b0d80aa 0x102422149419282 0x169a633c3c918cb 0x31a606984e50112)))) (q (q (q (w 0x31ae435840712a9 0x31b641284071135 0x24ba637c0890369 0x168a638c67d0cfe) (w 0xefa639c4b7097a 0x2c541764c758aca 0x168c27281b518ef 0x31e663985a518ea)) (q (w 0x168a5a5cb4b1595 0x31e663a8c7909c6 0x6b40868b330045 0x30cc2d28c790206) (w 0x31ee20488fc9667 0x198417886250d35 0x6c45df851f047a 0x200440a856901ce))) (q (q (w 0x1ff440987a90ffe 0x6a41038aec8363 0x16941ef8c7318f2 0x17942f4894c95db) (w 0x198422b869b0c4a 0x2c2428f8525047a 0x2bb443b891f01f2 0x20543d48acb0362)) (q (w 0x1ffc3fe88011026 0x16941ef85690d12 0x10f263cc6970a2e 0x31f610b8075074e) (w 0x16940d8c1b10d11 0x24d263fc6970a2e 0x19fc33d8c71189e 0x168c2b281b518fe))))) (q (q (q (q (w 0x1cc04480d309ae 0x16941ef8c53068a 0x31aa63fc6970a2e 0x1ffc40088151596) (w 0x15a45738ba30d12 0x320634b851718e6 0x20dc641c40910d5 0x1ffc40088151596)) (q (w 0x15a4640883515de 0x185c45e4c8198fe 0x1bc63f086f0990b 0xcd41ff8b650141) (w 0x314c22143238646 0x32042d283df066b 0xffe13a86970a2e 0xaf416b8bcb0369))) (q (q (w 0x22fa5b2c1890782 0x16940578b650c2e 0x1a5c28b8c731866 0x1ffc40088151596) (w 0x20a25e5c5690d12 0x2f2e5e58c878c2e 0x3212644cb65015d 0xd0419e8bcb0cfe)) (q (w 0xf7c6408c7f07fe 0x145c13a8c530b4a 0x185c45c43ff8d2e 0xf2c1d084409797) (w 0x2b2c4708c7b1796 0x1a243ff8801102a 0x314c1ff88df0cfe 0x169432182750ad2)))) (q (q (q (w 0x8da1ffc6970a2e 0x15942d184e3140e 0xd1404481b1036a 0x16941ef80a5042e) (w 0x255211bc6970a2e 0x2b2c41b8a0795ce 0x20dc6418406906f 0x145c6398569046e)) (q (w 0x1ffc40088150d2e 0x135c2d148378d12 0x6c40da80d30aca 0x85c1a2808918fa) (w 0x145c2d283df06c2 0x182442e4c7b8d2e 0x31f602980571536 0xd8421e83a718f2))) (q (q (w 0x1a5c28b85a507be 0x110263fc83718f6 0x31fc640c341074e 0x145c2d283df06c2) (w 0x31e263fc8370d2e 0x31f46434c79906e 0x31e641b8c7b18f2 0xd0419e8c87015d)) (q (w 0x31ec63f820718f2 0x145c63985a5106e 0x30a443a4c798d2e 0x15a463c867f18f7) (w 0x18c43cc84b498f3 0xdc34d85e50c4e 0x147c29286610a1e 0x200440988150f52)))))))) (q (q (q (q (q (q (q (w 0x3e43ff87fd1612 0x237c438867f15de 0xffc63c88e511d6 0x190c13a848b0ad2) (w 0x15446298c4487ff 0x23ae27985ca8f33 0x314c4758ae718d5 0x1a5c28b87990aa2)) (q (w 0x1ffc40088151596 0x169a584c5690d12 0x2c3225bc4b7097a 0x5341ef8b090362) (w 0x31b225ec5691802 0x2b2c60084bd096e 0x1a243ff8801102a 0x1a5c28b87990ad2))) (q (q (w 0x10244e08406897b 0x2c262b48bde8f33 0xd9c51a8351123d 0x1ff43ad88ab01fa) (w 0x204440d88130f12 0x12dc57384071612 0x280a584c6970a2e 0x21345324b0d897a)) (q (w 0x145c19a4c459086 0x2d2c44d43358d2e 0x2d2e3448c010ffe 0x1d6c45580fd1469) (w 0x206c40987890ffa 0x2d2a408cacb1022 0x12f458683350792 0x14c54443358ad2)))) (q (q (q (w 0x2b2c4a044bd80aa 0x15a43ff8801102a 0x23ac2038a898d12 0x145c6298439097a) (w 0x2d92586c5510d2e 0x2d960578b4b932a 0x2d92635c84314c9 0x145c6298c6b0d62)) (q (w 0x67458683df0d2e 0x2a2419a833d068a 0x314c2a888eb033a 0x2c22475c6970a2e) (w 0x307221cc439097a 0x1ac45f544bd81fa 0xd1447584390682 0x24ac61b4335866a))) (q (q (w 0x19fc6388ba3106a 0x145c62983350873 0x239c53243358d2e 0x300444a48eb91da) (w 0x314c21c833511d6 0xcd62b485170d2e 0x23ae283807518d1 0x86c47584071405)) (q (w 0x151424c4a898b1a 0x14942868457135e 0x1ff440987a90a3e 0x13d444080f90d12) (w 0x20545ef4b0989e6 0x2b9c34487ff1002 0x2c245448a03161b 0x15a428b869711d6))))) (q (q (q (q (w 0x232a475c21b0b1a 0xe9c2234a898c2e 0x86c1b088eb1613 0x472475cc4507be) (w 0x29940da801f002e 0x101c0c483c105ae 0xcf41ef821b015e 0x2c342204b65868a)) (q (w 0x86c28b836116ca 0xd04544834507be 0xe9c5448c6b0ad2 0x23ae1b088eb0682) (w 0x2a26492892b14c9 0x189431685e9115d 0x8f433084570d36 0x1ea45df851f0a4a))) (q (q (w 0x200440980f9102a 0x30043ff87fd10da 0x15a44758b0d8d12 0x12f410d889891d7) (w 0x197432b867f0872 0x299458644398ad2 0x10e447588e711da 0x15a413a83ff066a)) (q (w 0x202438e42758c86 0x18544ad43358dd6 0x8dc20343ff84ea 0x8de34b851718e6) (w 0x138c01182bd05d9 0x135c0c68c6900ce 0x31d404485a3036a 0x314c61982371666)))) (q (q (q (w 0x145c2d283df0362 0x320c22144398d2e 0x1a5c62985a507be 0x10e61ff84390a2e) (w 0x138c5c1825f0045 0xe9c2d1818d182a 0x22421e8c75036a 0xd8411b8aed042e)) (q (w 0x16941ef81b11866 0x21520d8c6970a2e 0x3e45e4850d0a76 0x15402c88591042) (w 0x145c21c85590362 0x1ff440987a907fe 0x32220d8c2750d12 0xf7c6398c33046e))) (q (q (w 0x314c1a2833d0b4a 0xd0442386970a2e 0x2bc1038440846f 0x211c1a2833d07be) (w 0xd0411b8837074e 0x31cc2d283610362 0x9d41ff86970a2e 0x8de1ef8c628363)) (q (w 0x250a19ac3350141 0x205456581b10c2a 0x9d434487ff1002 0x185449341b18ad2) (w 0x6c433f82750873 0x1c7632286b68363 0x190c41bc61511d1 0x29920d8c2750362)))))) (q (q (q (q (q (w 0x314c63289c1132a 0x211e1e486970a2e 0x314c05784071695 0xcf41e486970a2e) (w 0x1b2442389c1068a 0x211c36488b6908f 0x211e2b4867f1802 0x210c4268a651049)) (q (w 0x15a433f8c01108e 0x210c4a289409087 0x2b2c60083ff0362 0x1a243ff8801102a) (w 0x29921ffc5690cfe 0x307a421c99912e6 0x2a2444c884781fa 0xffe0d883ff0ad2))) (q (q (w 0x22ba421c6151085 0x149422b845b1632 0x3e45df823d0f52 0x147c330869b0ad2) (w 0x204c07c88150f52 0x1ff443688a31002 0x19fc3448c010ffe 0xffc13a81b11086)) (q (w 0x15a41ff8c7b0ad2 0xffe20486b48363 0x190c13a81b1106d 0xbc401d8c688363) (w 0xb54064804684eb 0x8c26e84d704ea 0x6b40d7818d0b46 0x31d415e8b6b0352)))) (q (q (q (w 0x10641de83bf166e 0x6a61e98c731866 0x25ba0d6c2bd0045 0x145c0d8883b0352) (w 0xf4c59b41a98d2e 0x21e4627895a835f 0x3e430a896312d2 0x16a460f867d0cf6)) (q (w 0x6a60d4893d0ad2 0x196c13acc0306d1 0x204c3fe86890cba 0x1ad607c82d5977e) (w 0x6d4178856516d5 0x307c3a980e7047a 0x15a462682170112 0x1a5c28b8c731866))) (q (q (w 0x185c437475387be 0x20de1ca83971852 0x6c42b48753087e 0xe2a3a9c1a907be) (w 0x15c41b886b081e 0x6c42b4875300aa 0x20dc22047538352 0x110241bc20707be)) (q (w 0x313441b4843872e 0x145c6398569015e 0x321c1a2833d0d2e 0x6c40d487530682) (w 0x256c61688c08353 0x185430b896912c6 0x1d4e2d485ff0cfa 0x25ba41bc07702ed))))) (q (q (q (q (w 0x257c532484d988e 0x2552451c1a912b2 0x111a475c403081e 0x208462648ed872e) (w 0x6d404488ed1102 0x28d40bc80e701f2 0x1e243b4875b0766 0x2b2c407881b103a)) (q (w 0x15a447583530d1e 0x280c1f783df0436 0x25064a28c2091d7 0x103c43589c11899) (w 0x15402b83829287 0xd144a184408707 0x25ce1ef821b11d6 0xd845b286b112a9))) (q (q (w 0x250c4b983970a2e 0x1acc63588eb068a 0x1ace47583451286 0x2242421c21b1085) (w 0x1d6c51a80f90d62 0x210c565881b0f12 0xd144a186b30ad2 0x6a445183df11d6)) (q (w 0x2c840d841a98362 0xd4c34784bc8d67 0x22742b486b3127a 0x2edc34f46b38352) (w 0x1ace3598b1a9087 0x100c451c81112a9 0xe32475c569081e 0x22424b9c05500ae)))) (q (q (q (w 0x290422149999852 0x139417682bb12e6 0xf2463a85a709c6 0x1a5c28b84b70b4a) (w 0x211c44d44b791d6 0x15a425b84e59022 0x16965dd8366896f 0x169e1cb83c90881)) (q (w 0x169c35885691145 0x12dc62983451286 0x266225bc5170d2e 0x12de25b85690d92) (w 0x13920a2c145070d 0x15a40d486b3096e 0x4f40f041a98362 0x238c52d88fc896f))) (q (q (w 0x6a632181b10352 0x13020d8cb2312dd 0x6e40df81910122 0x12d4366874489cb) (w 0x8ac17d861f056e 0x1a3c1d883650d3a 0x6ec1dc82e68b4f 0x2240d8464387a6)) (q (w 0x8440d846b38c86 0x39c11e8ac28d9b 0xf4c0448c090c86 0x201c3c4875b0362) (w 0x20ec4af81a90d12 0x15d45a181b18cfe 0x1d6c2d383769023 0x1e243ae8769102a))))))) (q (q (q (q (q (q (w 0x201c49e881d1002 0x1a2440887fb0ffe 0x255c162856f0afa 0xfbc1a8867f12ba) (w 0x2046550895a8b4f 0x20ec4af86cd0361 0x6c42d4893c8363 0x6c6490867f0b4e)) (q (w 0x60c00886c10e21 0x3740e480ff0b4f 0xecc51a83650456 0x1da43ad83790762) (w 0x201c40e87890eba 0x1b0634783510ff6 0x7740dd82d70785 0x13020ecc3d303b2))) (q (q (w 0xd0c62f46cd8c7a 0x7660ec80af1147 0x23ae184883b12be 0x1b024b9c5750b51) (w 0x19fc34485a90ade 0x20e40d488eb127a 0xfbc0ce892112ae 0x40c52141b18362)) (q (w 0xaf405780230312 0xbc4174808d0576 0x39c27248eb87a6 0xbc404488ea89cb) (w 0x8f460948eb87a6 0x40c0868ac30046 0xf4c0448c0901ce 0x6ec58a82e69333)))) (q (q (q (w 0xb841de4a0387a6 0xf4c4758a031487 0x6a4583899894cb 0x266633f883b12b2) (w 0x1e243ad84e506d1 0x299411e8689100e 0x257c4ac81a91332 0xf4c1a8867f1076)) (q (w 0x40c08681ac89cb 0xf4c0448c0905da 0xf4c63b81ba835b 0xbb416d83bc85db) (w 0x6b61e988eb035a 0x40c0868b3b0045 0xaec1de42ed87a6 0x13941088205015e))) (q (q (w 0x139641d895f07a6 0x1764365877b0fad 0x175431388eb8022 0x19ac34e8365045a) (w 0x1e243f688150eb6 0x3bc28c881d1002 0x201c2b7857d01fe 0x282c30487fb0ffe)) (q (w 0xd4433f86890b52 0x20e4272893d0d1e 0xeda272c95d12ae 0x12d41fe86230306) (w 0x1da42b7857d0d82 0x1e8c34787fb103a 0x1fe438886cb0ef6 0xd9411680110d7e))))) (q (q (q (q (w 0x28d407780ff06a2 0x1afe40387890eb6 0x6a4176c2ed037d 0x1b0641d895907a6) (w 0x1c461e982d70779 0x2bc3d1c33b18bd 0x1c4436080cd040a 0x13964af883b09ca)) (q (w 0x1afc360c81d149d 0x282c2d487fb0a32 0x1a3c1a8867f0d12 0x25744ab88390d7f) (w 0x24840d884e5127a 0x8f435941b1833a 0x201c3c4875b1586 0x20ec4af81a90d12))) (q (q (w 0x139643c80f90cfe 0x9bc1468bcd1181 0x1d6c1bb8bd11586 0x20743c4875d0e1a) (w 0xd4433f87fb100e 0x13940f18aef01f2 0x762272c3ef10f2 0x257c0d484e50612)) (q (w 0x6341df41d99076 0xaf404680230613 0x13961e982e905e2 0x130401c84d901a5) (w 0x6ec0c8818d023a 0x1ace1e98a03037e 0x2f22386c3d31485 0x25944ccc57518b6)))) (q (q (q (w 0xb9c35982bb140a 0x8f427286250e1a 0x20543ad87a91586 0x1ff440087891026) (w 0xd8434487ff100e 0x257c4ac81a90a2e 0x21e407c867f1076 0xd0c0d54a0387a6)) (q (w 0x1b344b382491182 0x20ec4af895905b2 0x139a0d5c19107a6 0xaec05784c101a2) (w 0x1d6c56181ab05de 0x10c34488070f12 0x6440c6811d0082 0xd840df81bb0312))) (q (q (w 0x19fc41d895f12b2 0x92446041ab87a6 0x2bc366833b12ce 0xb641e081d50322) (w 0xf4c41d895f12b2 0x17a44b346cd819a 0x15d429284570c12 0xbbc15d8a0512ca)) (q (w 0x1ea4561823d0d9a 0x1ff43c488130eb6 0x3e433f8689100e 0x257c41d871107a6) (w 0x76450187110356 0x21e407c81a90a2e 0x6ac35f893c8357 0xd840ce81b1074a)))))) (q (q (q (q (q (w 0x24844ae89571072 0x17a41308c5e8357 0x18942f0845712ce 0x20542c086a50da2) (w 0xd441b387551002 0x24840d5889d01fa 0x6b438682ec8357 0x6c659081aa835b)) (q (w 0x257c4ac81a9035a 0x211a0d6c3d31076 0x1b3644e81d98b02 0x84459b41ad835a) (w 0x1b3441d895f07a6 0x1d4a0d6c1ad0356 0x284a3a9c1ab0aea 0x1a741b2822d0c3a))) (q (q (w 0x1fb440a875b0cd6 0x201c40e88010f12 0xd4c34487fb0ffe 0x151c29b47ed8d1e) (w 0x3bc28c87ec8fff 0x15bc1a98a0b01fe 0x25744ab88390afa 0x6ac2d4cc490b52)) (q (w 0x6b449e875312ca 0x1ae44048726835b 0x47235cc01104a2 0x6fc0dd8041031a) (w 0x211e04486430fdb 0x105420b83d3015e 0x259c13088c0882f 0x18942f0861705d6)))) (q (q (q (w 0x1a745c38089054e 0x20543d68c470762 0x20043e9896f0ed2 0x1d543ac865b103a) (w 0x1a3c51a8a0b0ea2 0xd8420b893d06a6 0x20ec4af81a90a2e 0x6b443c80f90356)) (q (w 0x160460f42eb87de 0x1c34359441781f2 0x6441dd46b389ca 0x1fb404882db0982) (w 0xe1a16dc3d30d66 0x22c41d581438286 0x17844b385e918b2 0x1a745c3862508ae))) (q (q (w 0x1f4c4b188150f5a 0x1d6432d867d1002 0x1a3c51a8a0b0eaa 0xbac16d893d06a6) (w 0x145c1b08417113a 0x20ec4af89590352 0x6b443c80f90356 0x259410c884c85b7)) (q (w 0x257c0d8893d0ea6 0x227416d81ab1076 0x6c60d68879082e 0x137c02380c7166d) (w 0x6340d284c10046 0xb9c15e83bf0322 0x1ad411e84e50e1a 0xb6c41d895f12b2))))) (q (q (q (q (w 0x105c44e81b107a6 0x6960d581ad10f2 0x15d44b28219166d 0x20ec4af83d3034a) (w 0x105c44e82db0356 0x1ada0d2c1ad10f2 0x28144b789690c92 0x1d4c50589650cf6)) (q (w 0x6c40d2893d06a6 0x20ec4af8417113a 0xb6c0d6887901f2 0x25bc4518c46834b) (w 0x6940d5883b12be 0x6b438882ec835b 0x6940d483d312b2 0xb641de41b19076))) (q (q (w 0x10c0d780d109ce 0x145c1b081b1023a 0x644260818d037e 0x20ec0d287110376) (w 0x6b44af81a907a6 0x6fa0d6c9590356 0xb8c45881bb01c2 0x17844b385e905ca)) (q (w 0x1a74290862508ae 0x20043e988150f5a 0x282c3aa87590cb6 0x16a443c80f906ce) (w 0x25640d4875312ca 0xd4c0d281ab1076 0x1b340d6893d0d1e 0x6c60668ab6835b)))) (q (q (q (w 0x281216cc0cd035d 0x24f43a989650f46 0x6ac41d895f05b2 0x69636681ad034a) (w 0x234a0d5c57505a9 0x231445881ad8c12 0x22432182d58c2e 0x101c604810318c6)) (q (w 0x15d460f42d987be 0xb8e40e876885b7 0xb9651a83b30ea2 0x24c44a583510d1e) (w 0x111c0b585c685d7 0x39c0bc82db05d6 0xf7c0448c090376 0x1dc216dc2d907de))) (q (q (w 0xbb61d982eb8f12 0xeee56581791036 0x105e3478be10d39 0x2e8c16c862512aa) (w 0x201a272c2db15ce 0x6e4344817905da 0xb6c50342ed81ce 0x40c16a42d985b2)) (q (w 0x5e415381b905d2 0x20743b483b30762 0x1a3c1a98a350ea2 0xb641a9868f05da) (w 0x2b9c5d1823709ca 0xf7c0d483ef05b6 0x2f8434d4237834a 0x1afc4aa42d58aea))))))))) (q (q (q (q (q (q (q (q (w 0x110a16cc9bf1326 0x8de0d283df046e 0x8da16dc0711679 0x8de0d283df11da) (w 0xbb61ef8b250885 0x67417686bf1289 0xbb64ba884909d2 0xe5c21e840f1381)) (q (w 0xf7c11b82ed1256 0x211c2034237834a 0x1a414d42ed87be 0x16a616182e689cb) (w 0x145c1b082ed0885 0x8dc0d283df0352 0x1d745ba82d885db 0x19fc34487fb103a))) (q (q (w 0x16a216cc19d06a2 0x38408e801504be 0x104404481bb037e 0x145c1b082d915ce) (w 0x1af400842d987be 0xc6613f83188c87 0xf7c0d482d90885 0x2c241768237034a)) (q (w 0x8dc0d283df06c2 0x2240bc81ba85b3 0x1da41f78ae70766 0x24ec3a8881d0886) (w 0x3e41a9868f146a 0xbb416c8875123e 0x8dc0d283df0352 0x6e406f853c85b3)))) (q (q (q (w 0xaf40468023031a 0x26bc31282e905e2 0x2f24330850d05aa 0x204c3d484f512f2) (w 0xbb611e86890ffa 0x2b0c17685c91365 0x201c4a287890eb6 0x19fc07c86890d7e)) (q (w 0x21244ba892b1102 0x6a416c84f309d2 0x8dc0d283df033a 0xbb6201844285b3) (w 0x13a616c81a507be 0x47400a80410b51 0x2240dd81bf01c2 0x102e1ef840b189a))) (q (q (w 0xd5c1aa82471439 0x13a420584428b53 0xf7c0d4851706c2 0x8de16c8237034a) (w 0x8dc27b8ac11381 0x300211bc1a505b2 0x160425e42d98b02 0x195c33f88990817)) (q (w 0x2d4437d44bd8cba 0x1bc405044e98022 0x175e24185d68d67 0x1af6286812b0a5d) (w 0x22da2f8c4830be1 0x69463382d9046e 0xf241768237097a 0xe5c43642d9834a))))) (q (q (q (q (w 0x103c51a844501f2 0x1e2444c88b70eb6 0x22ac44d88070d7e 0x764411889f114a) (w 0x6960d2823705b2 0xafa11bc05514cd 0x115424342d98622 0x121622a848485db)) (q (w 0x1932243c4550911 0x114c23b448989ee 0xa2602b828888ef 0x51a25ec4f70c95) (w 0x1540a5414780aa 0x52602a81488297 0x1422285c4f30a15 0x14c03c44f389e6))) (q (q (w 0x11e6229847880f3 0x4ca185c4f70615 0x13409a4133809a 0x14062758500826b) (w 0x18a240c0510901 0x12c03240638096 0x118e225846280cb 0x16ba284c4ef0b61)) (q (w 0x13bc2d945af89de 0x13c627886468b63 0x1762232c44b08c9 0x13c13b45b388a2) (w 0x4c6026813084ef 0x2ac22ecc0771505 0x232c6254647872a 0xb6e1d082da8c97)))) (q (q (q (w 0x11ea326c04b1495 0x2b457f447b957a 0x175622885d4815b 0x2b8a35fc04d1785) (w 0xccc19146cd8732 0x1b2e36580108647 0x42361c6c30021 0x1bbc05040118d8e)) (q (w 0x1bae37580a08d8f 0x8ca050c6f30141 0x1e8425a42338e4a 0x16ce3eb85b2896b) (w 0x19aa377c7ef0cd5 0x1fcc33546f18fe2 0x1bce3fa86868cd7 0x1a52343c7f70d0d))) (q (q (w 0x20741194695901a 0x1c363f587e88467 0x1daa388c7d30f69 0x204c37747259026) (w 0x1bc640086f08ddf 0x1ce23a6c7890e99 0x20243e047398f12 0x1cb6404872c8ea7)) (q (w 0x1dca39dc8090e75 0x202437547559012 0x1b9640586e48dd7 0x190a3adc80b0f19) (w 0x202c3cd46439016 0x1da63fc87948ebb 0x1bf237cc7f90df1 0x1fe439446fd8ff2)))))) (q (q (q (q (q (w 0x1cc63fc87308e53 0x1b0a343c7f90d0d 0x1f1c00846c38fc2 0x2863e380a08023) (w 0x1b8225ac7c70969 0x1dec37446e18ef6 0x1c0e3bd87028dd3 0x1d1238ac77b0e29)) (q (w 0x1dec3bc47458ef6 0x1b2e3bd86ca8ed7 0x8a229c4530045 0x112401144b98972) (w 0x115622a80228893 0x8a25fc4bf0045 0x25dc0114771907e 0x1de647380228ee7))) (q (q (w 0x8a3bdc8c50045 0x26240114789932a 0x1e5645080228f1b 0x8a3cdc9810045) (w 0x249401147a1920e 0x1ea64c680228f47 0x8a3d6c87d0045 0x261401147b59322)) (q (w 0x7e00f84c08047 0x130200bc0170981 0x113424040218042 0x13d4176448189da) (w 0x121627a848485db 0x1122243c4f5090d 0x16422a44499082 0x126024877088ab)))) (q (q (q (w 0x1de2260c84b0ee5 0x20a43bd44f5905a 0x1dce43587888ee3 0x1e523bcc85d0f19) (w 0x21543cd477b904a 0x1e36428897c8f13 0x1e8a3cac8310f41 0x218c3d4479b906a)) (q (w 0x1e8e41087ac8f43 0x8a3d4c8670f69 0x1a1435e402390b2 0x29e05380ac8d7b) (w 0x31d2056c68f169d 0x18dc12847ad87a6 0x2d5450e87270f3a 0x1f0600f878c8f6b))) (q (q (w 0xde20cbc197097d 0x1a2c3ce47c786a2 0x1a9434e85710b06 0x1f5e31688d28fa7) (w 0x1b023f0c5d30d81 0x10641de47e98ba2 0xd541ab8a1c8fd7 0xb8416e80468fdb)) (q (w 0xb86504875e85bb 0x1fbe1a887c706ce 0x11d4022864105e1 0xd041d0843c88eb) (w 0x1d3c09e83868fe3 0x100c1e48397087a 0x1c41a1829a8fe7 0xe1409e8415015e))))) (q (q (q (q (w 0x1fd612982790712 0x112622484c1143d 0x2922260c6f50f91 0xa640b847c987a6) (w 0xdec090829982de 0x189c53e47f784de 0x22417347f9864a 0x38c0a5480187a6)) (q (w 0x28c1a5480983b6 0x1d9438885308697 0x117622e85249017 0x2036010801f0f41) (w 0x1dea3e0c0210f81 0x2a323bdc021003e 0x10b2409c021003e 0x1d0c15b481d864e))) (q (q (w 0x45c0df48218022 0x20b6199842c904b 0x1d060c18741056d 0x1e8241dc0f906cd) (w 0x246241fc1170212 0x5c3ca48418ce2 0x147a423c021003e 0x1ac447e48498a22)) (q (w 0x213635888b69097 0xda2428c07b037d 0x5c406485585c2 0x111c1a28ae8901b) (w 0x217630689e890b3 0x19b44f448678cda 0x204e00b881290fb 0x220635e8b9d0a3d)))) (q (q (q (w 0x2202450c12106e9 0x1d643d88b7d146e 0x2206095850d0ea2 0x228e36387690901) (w 0x22c607985770a3d 0x1e6a382c7b10e09 0x24ac0108017003e 0x211e4868846918b)) (q (w 0x28d2473ca99085d 0x12c0ac48ed94e2 0x5c3bd4907809a 0x243654c842c8ef7) (w 0x20415786bb0dc5 0x1f02492c2d3059a 0x2a641b247c1802e 0x25662a285349257))) (q (q (w 0x15ae287856b0a3d 0x27d208ec0e10239 0x257e49b895d94b6 0x1dc24bac3531075) (w 0x25de00b8021003e 0x25da4bcc26906e1 0x114436048cb9196 0x157428f4977889e)) (q (w 0xfcc216455d8a1e 0xfd421743218642 0x112c290497d83d2 0x13242c34981889e) (w 0x16bc2868aa90a3e 0x1bac35987b90f8a 0x1ef42c345af8aba 0x132429047b98d8a))))))) (q (q (q (q (q (q (w 0x26163ae87bd8a3e 0x262627584ef0b7d 0x1e2c1af87e108c9 0xd7e5fc86bb0d96) (w 0x56a3f0c78f08c9 0x248a4c6c04d0096 0x1ee24c8c97706b2 0x157428f87b98f7a)) (q (w 0x9645c180208abb 0x7d60fa85c0932b 0x26be02f81f902b9 0x1e724d9c3ef17e1) (w 0x19fc47f4a038fda 0x290e0618446940f 0x29261f786b1137d 0x171a525c67d1691))) (q (q (w 0x26ac3e04a4f8a8a 0x26ae0fe842e8f83 0x8400b801f0f51 0x103c1c349bd937a) (w 0x299e207838494cb 0x16c2538c3fd06f1 0x27aa3a9c78b0ea6 0x2340234a838cea)) (q (w 0x1a4c3de8bf89513 0x202546c6610d22 0x2ac616682cb09a6 0x22f255bc1f90d8d) (w 0x234a55ec67f14b6 0x260453e4ac18cda 0x2dd44194ae3920e 0x113c225851c95d3)))) (q (q (q (w 0x13ac27785ba95db 0x15f4318869a95ff 0x42408b80229613 0x7241d94b0d915a) (w 0x1e7e3cf85848393 0x10ca58ac22d0d81 0x2c6e1988b1983f2 0x2c8642b898314f9)) (q (w 0x2c96434899314f9 0x1bb4599c23f0c85 0x2d0e39e86ec966f 0x2d2e411889f14f9) (w 0x2d3e3ce85d31439 0x29c25a8c67511e9 0xeca538c359024e 0x1e442324b658382))) (q (q (w 0xfd45b2842e96d7 0x70c0e885bc96cb 0xea61d483709707 0x2c825dbc5110a41) (w 0x15d46124b219362 0x205436a851c9777 0xff41fd86c6977f 0x28c62ba8a3087fb)) (q (w 0x2f0e44c81170f35 0x21625e6c7110ec9 0x1c545fc485987b2 0xecc30f818317bf) (w 0xecc06e8bf18762 0xa2618a82889827 0xd9260eca391595 0x924610c69d1472))))) (q (q (q (q (w 0x29dc3524c298c5a 0x4a40928a1e94ef 0x30ce1c983888253 0xe141c3828716bd) (w 0x171a5afc397189a 0x1b943764c378b12 0x6840d181cb0106 0x72e57083688107)) (q (w 0x2d1a59bc247166d 0xafa622ca09142a 0x2f3435e4c498472 0xb40e54bcd976a) (w 0x93c1b441cb8056 0xda401b8b869897 0x5743838a09142a 0x3122629c0f50396))) (q (q (w 0x2a644ba430d861a 0x7f43854c49885e 0x318e52a836698b7 0x1bfc0994c659792) (w 0xdec1bb86c3039e 0x31a60f5842e98cf 0x1a3c49c4c6b87f2 0x29bc32a4c6d923e)) (q (w 0x251440946a18d42 0x31ce26e85e894df 0x29ea63ac1f102ad 0x1b043a84a7b8722) (w 0x147c52e815698ef 0x3e43f74c7983de 0x1ab418b84bc98f7 0x16e42994c7d8d62)))) (q (q (q (w 0xdec53f815898ff 0x16442d0881294ff 0xd1c2234813928a 0x12f2641c217128b) (w 0x321635686b1083e 0x52a643c50d0a55 0x202644c17701be 0x1f1a645c6eb0dc6)) (q (w 0x13f42df4a819502 0x3236142838c8b7f 0xa82647c0d70261 0xa8201ec03d008a) (w 0x1a7a648c0390082 0x3e45e44a7394e6 0x15d45ec4c938a1a 0x16a41b34bd98a1a))) (q (q (w 0x1a2c34e45a986da 0xc943fc8a7d192b 0x32563138c94992f 0x1a7c41d86611805) (w 0x1692601c0f91672 0x206c40a8a630daa 0xd9a601c0f91806 0x1b1c32187ed01d2)) (q (w 0x165c2e34c998dda 0xd9407a87ec9937 0x1cdc1b64c9d86da 0x29f239bc0f103de) (w 0x1eca2d5c5ad0b56 0x7fc2194c9f945a 0x7fc53e4ca18662 0x10b42198c6b07ee)))))) (q (q (q (q (q (w 0x133c2b6879c9947 0x1a7a652c69f0d3a 0x32a62b68ca78d1a 0x1a7a655c579192d) (w 0x302e3468c0b193e 0x1a7264fc56d0d49 0xfbc2164cad8cc6 0x3ac07b8642995f)) (q (w 0x32ce33485309963 0x56265ac5750b79 0x9c450f4cb7851a 0x15e43ae427184e6) (w 0x7145da42738ada 0x4ac36b876702b6 0x32ee3e185089973 0xcdc3fcc6310ff1))) (q (q (w 0x3e4530883a997b 0x2f22530c12b06a2 0x28b450a8575158e 0x238431c894c958f) (w 0x32fe2ba8c029793 0x1fe2660c1fd0865 0x1fe634f86a50d1a 0x330e345862b0d39)) (q (w 0xfe43fc856d1955 0x32ae1208c988ff3 0x28b43be87f9085d 0xd9a662c75f144a) (w 0x5460a8815311ce 0x17c20a9caa70d49 0x2ba144caa10512 0x4dc0b648e7840e)))) (q (q (q (w 0x331e3048950954f 0x2872473c21711cd 0x3b41b34cc98486 0x93c3f686431997) (w 0xe641c24ccd8486 0x4845ea4ccf8502 0x1cc43634bd5885e 0x5dc0eb817299a3)) (q (w 0xe6409e817499a7 0x335e05c8b6699ab 0x10ca66cc26f053d 0x33760f98cdb866e) (w 0x28245348b0b06cd 0x2b4a585c77f0f02 0x15dc6004ad38732 0x192420886ae99bf))) (q (q (w 0x329e2b88ca699c3 0x338e2bd80f1183d 0x33960a085430a75 0x2d3a673c139152d) (w 0x18a434e4b4f8ba2 0x2f1c34d4ce98d16 0x32de65b837a99d7 0x14f429a8547028d)) (q (w 0x7c01084550f12 0x17de24185f6828f 0x1dea3c4c1d516c5 0x11542fa477b914e) (w 0x220a453c26704ae 0xa825b1c0fd01e2 0x3152676c29d0192 0x15d434f4cef8b02))))) (q (q (q (q (w 0x5c401c817499e3 0x1e7415986c68073 0x5260ed81488567 0x29f40c186910765) (w 0xa920edc6b30e26 0x1dc1524cf380ea 0x33de1f2837099eb 0x1f6c2f3851b14b1)) (q (w 0x24e228dc69b102a 0x100c21f4cf994b6 0x28dc40a8cea99f7 0x25a419688f699fb) (w 0x258419688ee99ff 0x20543ed85e69a03 0x1de408488ae9a07 0x341e22b8aa89a0b))) (q (q (w 0x147a684c5811085 0x2ae607985811572 0x342e12a82630ee5 0xa9226cc4d90a15) (w 0x343e0378d0d84ce 0x2872071c0e30291 0xa041c441498482 0x1bc237849c9a23)) (q (w 0x345612f82a49a27 0xe1268bc34300d2 0x54a68cc27d083e 0xe220a9c1f10af6) (w 0x30f268dc05500ae 0x1ac261eca15145a 0x9341b54d1d988e 0x54e27e81529a3f)))) (q (q (q (w 0x1ab2690c4bd0d5d 0x45c6824d23897a 0x77c1c24d25915e 0x6340de4d278712) (w 0x28b43524d2987a6 0x110419f88e69a57 0x1a41524d2d887e 0xf846034d2f868e)) (q (w 0x9f420a8384980f 0x31340a280ae882b 0x29403c8646828b 0x121602c848480f3) (w 0xcfc03c803b0539 0x313201dc64704fa 0x139203ccd2d1906 0x100c1c244e584be))) (q (q (w 0x191e12688f88807 0x33ca626c1190f41 0x13642f44cf3868e 0x195226cc46f1a26) (w 0x1dca698c0bd0176 0x34ce4e08021003e 0x34d62c485930041 0x28c038814b02e9)) (q (w 0x34e651c86a49a6f 0x31d25fbcbf71575 0xfc43f74c758256 0x3f42bb82749a77) (w 0x31e62c08c7884eb 0x19ae5da87670cd5 0xd4407c885506f5 0x22c652e88b090ab)))))))) (q (q (q (q (q (q (q (w 0x29764e080171a65 0x10cc1f981ff0d8d 0x6343b94d33885a 0xf4c0df81b9011a) (w 0xbb602c82ec9a7b 0x2032243c059090d 0x28c053480d9372 0x13961a184e4814f)) (q (w 0xea4dcc35317d1 0x15245a9403b872a 0x2ad668d8ab496a7 0x2d2a3fac3990fe9) (w 0x26fc5924b4b914a 0x29ee00e8a7a964b 0x136203cc39500f1 0x12422444d984ce))) (q (q (w 0x11261f289948093 0x4a20e5c0ff0395 0x13c1384129809a 0x26563428a0084e3) (w 0x11d22d5c4ef0b55 0x13bc2ae4475807e 0x16be27785ae8abb 0xd7a500c337192d)) (q (w 0x2941a7435f8896 0x19f454a43498692 0x1fd600d87f4869f 0x11d253dc01b14f5) (w 0x3cc63c447188e2 0x15764c0855c88eb 0x5b254ac0a50979 0x6442b34be980e2)))) (q (q (q (w 0x325e2868c0498f3 0x304269fc57701fa 0xcd41014d4184a6 0x350e2a385c6866b) (w 0x28726a2c397070d 0x10926a3c247047e 0x349c1c2823b061e 0x352e2b68a7c9a93)) (q (w 0x18dc6a6c5790d49 0x172c0658ae69a9f 0x6441df4d5180a6 0x355615d82e69aa7) (w 0x1a3c5938a390d45 0x356631c824d1aaf 0x33aa6adca151779 0x1b62675ca15145a))) (q (q (w 0x15d46ac46d982f2 0xd94164869c9abb 0xb8c5318a2d076e 0xd4c3fd88070ffa) (w 0x101620283c08593 0x147a6afc0eb1091 0x6445874d6181f2 0x3ec3f64b0f87a6)) (q (w 0x28b459c83669ac7 0x195c34e4d659412 0x183430c899e9acf 0x35ae1e98b3a9ad3) (w 0x35b646985f911a9 0x35be306860313cd 0x18f40104d719ada 0x35d631f80209ae7))))) (q (q (q (q (w 0x826bbcb0f0041 0x2ed26bccb0f0122 0x35cc1774d7b86a2 0x165c2e24d7384b6) (w 0x27a431689f29afb 0xaf46b98d709aff 0x35c66bc83d3161e 0x6c60a834315f9)) (q (w 0x350613d8d4095fb 0x6fa6c0c60d13d5 0x185c42e4d838b3e 0x3bc2748c8e9b0b) (w 0x185c46944e981fe 0x362607c888c9b0f 0x362e57680ef0c85 0x1aac58785a10041))) (q (q (w 0x35cc6c04d8d87a6 0xbbc12988d9161e 0x36341e98d79057a 0x363e27181ba9b1b) (w 0x360446c8b1115f9 0x35e46b98d8d1aea 0x2c461e98b0f057a 0x2ef252fca5f02ad)) (q (w 0x206c40a8a630daa 0x2ef607c85750d36 0xa1464681610709 0x35d630689ec82c3) (w 0x35cc6c0c61713d1 0xf4c58782bd1af2 0x19741ba4d8d8c1a 0x35cc6b7437d86fa)))) (q (q (q (w 0xf4c58782bd1af2 0x305660a8d6c9adf 0x363a6b6ca991431 0x94c57e82ef0312) (w 0x35ac60a81b11ae2 0xaf46bc8d731ade 0x35dc1e9801b161e 0x271c07c888895fb)) (q (w 0x35ae0e78156982b 0x3634469860911ad 0x2bf46a08b0f1ae6 0x2bf61e982bd1af2) (w 0x2c3e6938415015d 0xf2c64184071a59 0x13dc35689c0880f 0xc7419586ec89ef))) (q (q (w 0x7bc51f49c18eba 0x33d61cf8cf49907 0xdea693c32b14f9 0x298c50d4d2d81ae) (w 0x2fee12e8bfa9adf 0x1bd26b8c1410a79 0xf5c3554d7383fe 0x9141b64d778b3a)) (q (w 0x363609c83889af3 0x18b428e8ac90d35 0x351c3ce4ac988b6 0x16be65885ae9b1f) (w 0x1a726b1cd6306d9 0x160c3524d918c66 0x6f26cac6311b27 0x18c43524d97811a)))))) (q (q (q (q (q (w 0x366e3188d4c9b33 0x32f26cec229143d 0xecc2168d9f8ac2 0x4ac63d4da18d3e) (w 0x36961a081a49b47 0x369e07480f50d95 0x336a0fac4ff03e9 0xfc421644ff83fe)) (q (w 0x36ae22d8b869b53 0x19cc4f98cbf1395 0x150429a4dad8cda 0x4d26d8c4831b5f) (w 0x19746144db38dfa 0x24ac2194db58cae 0x20326dbc65d1257 0x1b2a6dcc5990b16))) (q (q (w 0x3441514dbb81d2 0x196c6b04dbd8196 0x36fe1f184469ac3 0x2e6a6e0ca551b55) (w 0x229c14e4dc381f2 0x9b423985e89b8b 0x183449944738c7a 0x15940cd4dc7917a)) (q (w 0x2b220cdc1b5037e 0x2b2632d86570aea 0x2ba502c4f71409 0x13dc0d740af89ee) (w 0x2b6627b8ad8835f 0x832520c4f71481 0x13dc55a420d89ee 0x1b3627b86cc956b)))) (q (q (q (w 0x2c8a573c4f715cd 0x13dc6234b2389ee 0x6c627b81b0988f 0x823f9c4f70fe5) (w 0x13dc3fa402189ee 0x1d3e27b874e8feb 0x5a00fc4f7003d 0x13dc224401789ee)) (q (w 0x2d7e27b8b5e8893 0x239a42cc4f710b1 0x13dc03c48e789ee 0x347627b8d1c80f3) (w 0x51a0a2c4f70289 0x13dc3c4414789ee 0x2c4627b8b108f13 0x1f6269ac4f71a69))) (q (q (w 0x13dc6a847d989ee 0x2bf627b8afc9aa3 0x101a587c4f7161d 0x195c5fe440789ee) (w 0x2ff633689cc89ef 0x1ac43568a95188d 0x73c17c864c952b 0x10bc27f84331b93)) (q (w 0x7f462d8b9b18a6 0x1d645be80f90cb6 0x197441d8a110f02 0x32626e5c9971737) (w 0x73c0ad4dcd85f2 0x372e6e5899a9b9f 0x2eb26e8ca5b1261 0x32bc1c24dd38cae))))) (q (q (q (q (w 0x375633989ec995f 0x149e23681190a4d 0x19743398c2913d1 0x375e33789f30cae) (w 0x37666a38c950f39 0x231a6edc6171bad 0x15b450048c78c2a 0x6b26eec69f0af2)) (q (w 0x376e6ed88d70ce6 0x377e2d085911019 0x73c37a4de19166 0x19740a8843305f2) (w 0x2e1c232879102a3 0x2df451b87811b86 0x28442b9805f00c2 0x20ec6138c5b0eb2))) (q (q (w 0x3e443089b70bb6 0x197432d81fd18a6 0x27a430688d680c3 0x27844e580611bc7) (w 0x1866ed88d712d6 0x124c5b54de58c2e 0x2e46e18b8702a2 0x15cc2198b7d146e)) (q (w 0x309c62d8b0b0eb2 0x209c46485db1076 0x196c0fe8c5301f2 0x379446681ad0cba) (w 0x18462f80611bb6 0x6b630b88d082a3 0x235a030c06102a2 0x19cc4e5415190ce)))) (q (q (q (w 0x8f402e829696d7 0x18642f4830108ca 0x1aec31286ed0f16 0x10cc6b381c50eba) (w 0x176c199882d192a 0x1b4c613856f0afa 0x284440a87810eae 0x115c07c8b7d135e)) (q (w 0x20ec3ac8a37170e 0x26dc5b5865b0cba 0x27cc46b88611316 0x27a26edc96b02a2) (w 0x27cc46b8ddb1b6a 0x19cc4f4415182a2 0x37962a28b569bb7 0x379e35883ef1059))) (q (q (w 0x279a6f4c61702a1 0x2b544ac4deb8ce6 0x37a4463867d119e 0x272a030c06102a2) (w 0x31944f941519bae 0x3e432d865d0cda 0x27840a8885d12b3 0x1f442dd41518c2e)) (q (w 0x319652d893495ab 0x7c00b80210045 0x37a62c08c049baf 0x1ac4341840f126d) (w 0x19b44f94ded93de 0x37c633689f69bdf 0x33e26f9ca5b18e1 0x37bc6f8867f0cda))))))) (q (q (q (q (q (q (w 0x37d630889ec99f3 0x37de0308cf91ae9 0x37e63428a5b126d 0x1a0c2a28b5713dd) (w 0x103c30989371346 0x27a46fc89d70d62 0x15142e54dfb99f2 0x290405789270a0e)) (q (w 0x104449988350c26 0x37cc358840f0826 0x33e46fb8dfb0cfe 0x171a67cc15100c2) (w 0x86c21389cf0352 0x37ee30d89a69bef 0x19f44ed8df70a8a 0x54467c867300c2))) (q (q (w 0x19746f44df793ea 0x37dc45b4de98cb6 0x19cc4e780f91bd2 0x159c4064de999f2) (w 0x268a6fbc5c90a0a 0x15a46024dfd96ae 0xb8c1d981791bee 0x25445208a350ea2)) (q (w 0xfbc204841115ce 0x196c32b865d0d62 0x37a44318b6b01f2 0x37a630b806102a2) (w 0x37fe3588d759aea 0x293c700c6131345 0x24dc520868513ae 0x371a527c9e910c6)))) (q (q (q (w 0x103c2088a4f0cfe 0x5446ba8de91bfe 0x35fc3514a4f80c2 0x2d141b28a11102a) (w 0x1a5c1b086570cba 0x115429a4dc78ad2 0x14fc69a8017003e 0x31c449685890b26)) (q (w 0x19fc0d486b1081e 0x37a46ba8a4f1b8e 0x184213815119f2 0x236c55e806082a3) (w 0x37c2030c15111ae 0x54633989cf197e 0x5442c4c60913d9 0x27d20a8c9e513ea))) (q (q (w 0xf5c1df45938c12 0x2af633789f2949f 0x90c14f81291499 0xd9c1b280f5047a) (w 0xc9419b8a630dae 0x374c5b8881b0636 0x197433989e91afe 0x7f44c589b70cae)) (q (w 0x1a1449b82810d2e 0x4a6030868113de 0x17d2526c60b13d1 0x4a44eb4b71890a) (w 0x1e045ea81568253 0xd9c3ac8a1116fa 0x36b45264bd58cba 0x2af40948db11346))))) (q (q (q (q (w 0x27a2094c96b13c2 0x34d63398cf98bf2 0x35d62cf858f003d 0x27ba300c6011345) (w 0x2ba094c1291a6a 0x18244cf4d3584fa 0x10641c64dad8c2a 0x37a630489d29b8f)) (q (w 0x37fe094867d0ce6 0x36b2701c60913b9 0x37fc0948db10ce6 0x182433989329bff) (w 0x19ec3048dea9c0b 0x275a094c1291bfe 0x5446f98deb9bf2 0x19cc5264df98252))) (q (q (w 0x381e6d88dff9346 0x36c4704c60b1345 0x37e67038df89c17 0xa0420783950709) (w 0x4a40a88e0500c2 0x27ba6fccdf90cfe 0x2752340c9d70d02 0x1a06340867b0cfa)) (q (w 0x5440948df91bd9 0x4a433f8c6493ab 0x37e44ea867b02a2 0x275631f880c8253) (w 0x1d6451b8dab1735 0xa2c32d865d1076 0x25644f489b700c2 0x278409489cb12d6)))) (q (q (q (w 0x14f41f788a09bf3 0x120c2fa826f0d62 0x1e449b868513ae 0x22cc6d583e31346) (w 0x15dc5128a3713e6 0x309c3a887590aea 0x25644f48df91076 0x218c030865b0cba)) (q (w 0x4a44e580f913c2 0x122c5cd48a182a2 0x256603089b70516 0x256417685590a71) (w 0x370c0908681029a 0x228441d875916fa 0x278409489cb0cba 0x256452d896a92b3))) (q (q (w 0x22844f78683126e 0x30b44e148a182a2 0x256430a8dca92b3 0x4a4030867d0516) (w 0x256609489611142 0x10bc24980b91b91 0x370c2198c531312 0x18414581fd18b6)) (q (w 0x28443c087d116fa 0x20ec3ac8a37170e 0x20425cdc65b0cba 0x25645cd89630c2a) (w 0x228433e80610502 0x24845cd892c9023 0x2044450867f0252 0x256630489c69023)))))) (q (q (q (q (q (w 0x20444e48b9b12d1 0x2046450867b0252 0xa0430a8aa11339 0x20444ef89d11262) (w 0x19fc33e867b00c2 0x54452d88119142 0x24e433689fc9393 0x24b407c8c270aea)) (q (w 0x228433f81291392 0x228433f81511ba2 0x2e344fa41299022 0x27b46d589a682a3) (w 0x1d6451b866d185a 0x197433789cf1076 0x19f44ed80610cb6 0x42c626481193ea))) (q (q (w 0x272635888109143 0x139c31f832d11f1 0x78c060880d0856 0x2dc428385c90ace) (w 0x311c4a883b302f2 0x115c4e483ef0832 0xb8c51b8781170e 0x1d443ac8a110ad2)) (q (w 0x272c07c883b184e 0x196c32b865d0cde 0x4a440880610502 0x161a273c96b10c6) (w 0x1ef42b082b302f6 0xb8c51b83b10766 0x2c43a88759184e 0x1eec07c883b12a2)))) (q (q (q (w 0x272c1f78419188e 0x14a433786b10d0e 0x262c430886309ce 0x196c32b865d136e) (w 0x1a5c1b985eb0b6a 0x274a273c1291022 0x161e33e86090cda 0x36b23ddc6151335)) (q (w 0x1841408aa10cda 0x1622273c4e70b0e 0x20464fa85878ce6 0x5640f48db30f39) (w 0x124c5ea80d51986 0x31644d388a711fa 0x17844f68aa10bd2 0x2e1c6b384570c4a))) (q (q (w 0x15bc5be8a37102a 0x300c3ac8a110afa 0x20444e780f91076 0x25bc4fb867d13b6) (w 0x19744c989bf13ea 0x18414083730cb6 0x28146be449389ce 0x2d6c5f18c1b092a)) (q (w 0x218c07380f11166 0x374c6ed44958a96 0x12541b38a11102a 0x37fc03081290cba) (w 0x341c343449593e6 0x15bc47c879d18b2 0x1a7c64a86250c66 0x205433c8b091ace))))) (q (q (q (q (w 0x20ec3ac8a11146e 0x27cc24a89cb01f2 0x195c32e89b71316 0x1841b985eb06c2) (w 0x37a2249c49309ce 0x36c46d644958cfa 0x12563398493092a 0x274c62c863311e1)) (q (w 0x359c22b86250bc2 0x284451b8815170e 0x27644e1883b0eb2 0x19f4030865b0cba) (w 0x204630a89a48d0f 0x18943198c5911d1 0x20545c38d6708ae 0x20ec3ac8a11146e))) (q (q (w 0x18432d865d1336 0x2a844088dad0c2a 0x125403082810d0e 0x37fa249c4e70926) (w 0x125629f85350906 0x4a449b868513ae 0x19fc70244e78926 0x23e2273c49309ce)) (q (w 0x359c312863318b2 0x36ac6f289a28d0f 0x24dc34289d70cb6 0x115c3438dee9023) (w 0x205440889e9170e 0x20ec3ac8a11146e 0x18432d865d1396 0x1a1e27384930252)))) (q (q (q (w 0x189462c863311bd 0x18433689391ace 0x2e1c22b8a11102a 0x197441d8759146e) (w 0x124c273867f125a 0x249a408c65b0d0e 0x20444998dab1bca 0x24b441d8759146e)) (q (w 0x139c343867f18e2 0x4a432d865d0926 0x54664281508927 0x124c4f78683126e) (w 0x19fc0a8893489cf 0x54624984e70cf6 0x4a44fa84951bd5 0x29ac6fb449382a2))) (q (q (w 0xfbc2048ae712a2 0x28dc6b085690d62 0x20ec3a8875905c6 0x195c32e8c1b1482) (w 0x27d40a8806110c6 0x37b424989cb0252 0x512249c15113ea 0x30b4453803b19da)) (q (w 0x16241ca8281174a 0x21ac5d18b8d13b6 0x19f40a88061029a 0x379421c403b8926) (w 0x124c33f8df314b6 0x31940a881290076 0x124c33d867f0076 0x3b82a2))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(8,14942159955973048942596),(11,14631403653),(15,14631403667),(16,14631403683),(17,1008895386771816544),(28,7969822190145161576581),(29,7986389017),(30,887310293004501125),(36,3286111874179291240596150509764612),(49,9740205143287027277828),(50,9740205152083120300036),(60,7121289989798489202822),(65,25942680003083386629978382538154258800297690316804),(80,14942214005766452543494),(83,103366643687583),(86,4612172439626294001684),(87,95668115996806),(113,117658147291287),(142,7822230220408129495172),(152,10256632915856673923090),(153,10256777031044749778962),(154,10256777044239291965458),(161,968378385838825619),(163,68010121052573418587717718),(164,982944340424173133789904551940),(165,963870386419851410),(169,4612172460518357049369),(176,8523251546599267180693),(203,8080516166485946712196),(205,465521675725584822268471689356),(210,3570132465858263811203232050970677),(212,8154023897059201384501),(213,37783396411918896077242388),(214,123156577591392),(215,6899906537417474179206),(216,105015240040582),(228,94905178124557991190716439),(229,3136315816840481808389),(236,563016479579480093),(237,234970917046957106232311787439121556788302328103043078),(250,1585320401322614801),(256,713079154663467799570886598672),(262,1013405584475758726),(281,124825206662251983023669283),(282,828759099802149000),(283,100065961246871),(312,1582191373794258791636246970105860),(313,118781573940590636859768898),(314,29319587441471597968654365),(315,10847144907794660253730),(324,8523364146486831284386),(332,65288230010875998232559764),(345,65798611401359282513404559324264660998),(356,113945870734168820793319450),(362,37783433413511580186583125),(364,131403183644834),(365,58337054131054968615149713),(366,71636086715060426458071173),(368,2548021),(369,3383611),(370,36874525160252848241590292),(373,3547451),(374,15436677319),(388,855787295844049043),(389,1076457628526428294),(390,11544125607),(396,71939609518613187676946601),(400,1441187618846269481),(401,23576378033474275484352518),(410,1947304454500553425822304321011718),(412,1582186420220897410657437207363590),(420,105564995944616),(421,797232803100295327),(423,544986138285875268),(431,309054435489316316998789229652241035658715513474826244),(446,1396149973036613654),(449,104465954168967),(468,475425801314537999865289572500),(477,46850487745575044143079474),(510,119686534117683002794442758),(511,140203706032315),(513,869297544769233062),(514,7121289991997915218074),(515,7121285486748617646214),(517,4612235504314728464413),(522,842274297670394025),(523,563016481794523195),(540,109963377582134),(548,71334666952927559860641949),(553,887298196832829572),(554,109412279795844),(558,12544200348022356475909),(561,11953868503918762827780),(562,11953940561512800755716),(568,76170185836009530773053573),(569,125907840114821),(570,37782068178780597851987990),(571,1026937276964864197),(572,954875284611965060),(573,68916741666347340694356100),(576,179227241021511),(578,14362935495),(579,15436792007),(580,17047609518),(602,14942340130748496445506),(603,7010586994713040208025),(604,923326993851793540),(606,16040902830),(607,986377388634980484),(608,12949965645805820968966),(618,3318039),(620,69219268219614930226249861),(626,6789181034780523896965),(628,14124386227962115924295612256487645190),(632,1648378493627318318),(633,114912656949392),(634,774708206148550700),(635,1711436585864273949),(639,175928370536465),(640,12396644407632368042000),(644,1576312652513886238),(645,123159329734800),(653,170161456580996710507124760424439295016981),(659,8117540287063193264261),(686,6896326306411387140988765131210772),(693,1531277205727518740),(707,17047396473),(708,17047519353),(713,2080869),(722,12545173129390964776980),(723,1825580282690812405835944039596036),(724,119997251088368065889599494),(725,2150175607069896720337866078683142),(727,294108571749745129800387368931894763678937298791170054),(728,1576312102422495262),(729,15053020601789300105250),(735,1585320401457192992),(746,255045572327589054522597621764),(747,69823436044569111323549849),(748,8449514108801221181593),(760,130857387614409),(763,1071983719337238694),(768,13422755943),(801,14499438098204019703812),(803,774685113383821349),(805,1013431423467847708),(806,193140408490553001469529890820),(807,1711436585126076501),(821,2474746155116667824822939088732185),(832,15436791927),(842,15053101678127867445306),(848,37783433363966485653487664),(857,14794640053176776130566),(858,4464526443736230821913),(860,2028404381750012634529708617285636),(861,14352044320389790793794),(862,12617996332616766644249),(863,1582191373794443236556237485244420),(864,15237560108916392214578),(865,14794586003383372529668),(866,14794766178158820032578),(867,14610172612439680614406),(868,17114341563),(869,15089733908562725355524),(870,7010586999660439797894),(871,36573142296115575169220628),(872,11400650838089163898900),(873,3481897),(874,3449173),(875,3547417),(876,15237708729900702588978),(879,3252489),(880,3350793),(882,3219725),(884,3350797),(885,14351918195407746891782),(886,14462598659850004201478),(887,15385134061506068627506),(888,15532708014095745040434),(889,14462787851171360587830),(890,15089787958356128956422),(892,3252501),(894,3252503),(896,3416421),(897,3350807),(898,2810137),(900,3449113),(901,3136185210800812793864),(902,3481969),(903,3219739),(904,3514711),(906,3350811),(907,3416349),(908,3514653),(909,3547421),(910,17114316911),(914,3416379),(916,3252517),(918,3186983),(920,3252519),(923,2398315440155648008200),(924,3547433),(925,3186987),(926,3219755),(928,17614096474918247351157474233877225490),(930,3350827),(931,3416365),(933,3481901),(934,3547437),(935,869292046472691846),(937,1463722111738232862),(938,3187007),(941,3219781),(942,14499618272979467206722),(944,3449143),(947,3547447),(948,3252551),(949,3350847),(952,756693807639068712),(953,139648849559684),(956,1026909785281298532),(957,119860458913820),(963,21542936694),(964,797232802361991302),(966,954852191243370580),(967,3252549),(970,810737003167514676),(972,869299743993495686),(973,819744202422255670),(974,14610298737421724516418),(975,2150173130585465956269840052797468),(976,89070240825464),(977,729666712316706840),(980,1134996176338190460),(981,62870636635070971071570060),(982,8154447273364171366557),(984,3383639),(986,11419197076555677939049360733958707010131013451780),(988,3791295481418417005295087090829540971006623764),(989,116561655308372),(990,1531270608053706772),(992,119860996178004),(995,11437512784544503603222),(996,71333523232275341860118673),(999,7416419876731041923225),(1000,3514721),(1001,119697676230353639839383581),(1003,1026913082406707240),(1004,869292046204256390),(1005,3449189),(1006,3481957),(1008,14647165196274395291652),(1012,124826092412248034099478578),(1013,1148521271623344298),(1014,14647012061241271173124),(1015,4353710854812477866004),(1016,58337681405925716353351833),(1017,58337570702943275355152518),(1018,6899906537418279641241),(1019,51511966255614090670908775577913057330),(1020,517249968874847473924858459855352206852102),(1023,123709487784086),(1024,56523776100114064710279313),(1028,117659959255191),(1029,11474406286437630132246),(1030,14631403640),(1033,1139532214243139642),(1038,1441187619047579689),(1040,2150098839976533167854894152990724),(1042,66497856869815823421767813),(1046,175926223028265),(1051,65289410679062857581273236),(1053,1387155418031472665),(1055,815240603533222008),(1056,16979525684),(1057,4612235508165166907412),(1059,119860459110452),(1060,1531274456545263635),(1061,12752093228),(1062,12751962140),(1064,8117414157133615890445),(1066,292179540974397115527594188822),(1068,77076142272406910624071814),(1070,15301804073),(1075,16979525673),(1086,16979525732),(1088,93393098625440303915671572),(1104,959355791609077880),(1105,252563344724350988826827685894),(1107,8523427179288354660498),(1109,206718655995932),(1112,10367507065323370291225),(1122,119860459126838),(1123,109962438058024),(1125,119860459012136),(1139,869290396399935622),(1141,2150187987981889525463080228667396),(1142,2398342471100536193044),(1155,153933305774087),(1158,169878909075504),(1170,27404360062709763976092039114932252269254893764612),(1173,2398315447853504561184),(1184,837765198806908986),(1185,106115691372688),(1186,7121289990348245041297),(1196,125358553636948),(1198,12953510008),(1199,12952993846),(1209,4612231018859996028987),(1210,1387155418434150425),(1211,1860053724232704050),(1212,6936804533563640938629),(1214,1441187618846138393),(1216,186922681524244),(1218,7971828805501675551770195547144212),(1220,193520556695584),(1222,153933775577095),(1224,15237830327094399754299),(1226,103374594981762692249214998),(1228,114860497212369227651653652),(1232,15436677241),(1237,1441205211435089945),(1239,10330469437794794242065),(1241,100615380787239),(1244,1387141124380139545),(1246,138553096503420),(1248,17614096554156082120668578286408024070),(1258,1139541012483776632),(1276,175926223028269),(1277,1441187618846335021),(1279,15436906617),(1280,63140865323836744350787136037151031302),(1281,2150158270771006118239079124484100),(1282,1013405584475791494),(1283,819754096349077556),(1284,3416373),(1285,545000429655048212),(1286,3121529),(1287,208915598770235),(1288,3449141),(1289,2150158270771006118228631549427716),(1290,3416405),(1291,3547457),(1292,169328482099220),(1293,169328750534692),(1294,14647012050793696116740),(1295,1582191371073917402547305542893572),(1296,2629913),(1297,207262304419872),(1298,3383607),(1299,2629943),(1300,7121298999747328475305),(1301,3088695),(1302,3416445),(1303,3121473),(1304,37783433305407044301864985),(1305,209461327675424),(1306,169328750534676),(1307,3514709),(1308,3121461),(1309,37783433354950487688232980),(1310,37783433354950488090910740),(1311,545000430460338208),(1313,7121289990347640938637),(1314,1387164214124494893),(1315,1387137825644060713),(1316,647231),(1317,12618117933655130808342),(1318,15301804105),(1319,1139515171880018074),(1320,1387141124380270633),(1321,1711436586065502237),(1322,2793781),(1323,3121467),(1324,37783433399989785114329138),(1325,17114341559),(1326,17047437516),(1327,1391629878721429524),(1328,3210116305033915211784),(1329,3547445),(1330,1148524020201087126),(1331,1148524020201087142),(1332,3449209),(1334,855785096552325267),(1335,119860459159610),(1336,11437512782895235981337),(1337,4612235510914550038560),(1338,2892097),(1339,4612172457769041264672),(1340,2089023),(1341,7896030721796641939608),(1342,2150158270771006118235229424582662),(1343,292170473846215003929512673288),(1344,292172589650934328110566522900),(1345,138550612820068),(1346,977391630326628438),(1347,833265447134494760),(1348,59243748473242993550229637),(1349,8412440461270913384512),(1350,1010261835289819438783794733076),(1351,833258850064728128),(1352,977391630326628436),(1353,833258850064728116),(1354,140203169079430),(1355,64382716314343088936083592),(1356,2629941),(1357,8449401514412490408072),(1358,7121258459103539544200),(1359,12544222866020157857812),(1360,127008023060646),(1361,14020088513050138288157),(1362,1711436585125978141),(1363,55616491376532992417751176),(1364,1531271707766587412),(1365,1697910392007295008),(1366,37783433354926297895436300),(1367,6789226074625692475528),(1368,6085386431465328322524682710548484),(1369,828762948092846230),(1370,828762947555868816),(1371,980472087565787576298069237766),(1372,4612172453921891262489),(1373,11437512784544503603238),(1374,14295203960),(1375,65289410579971019784634500),(1376,139099496022056),(1377,1387138925356941332),(1378,55617340003330373889319048),(1379,1878069770600488980),(1380,4612222002314892451913),(1381,208915598639163),(1382,1711436583582261277),(1383,1040450275608436886),(1384,88521357598816),(1385,8523220013705361301640),(1386,1932097572764876880),(1387,8449437541010284765320),(1388,6936818033366131671174),(1389,1535756613347213332),(1390,8449437544859045273736),(1391,71333560175304735051776163),(1392,1391659019605147668),(1393,3791507817615253956627998588333557120564887568),(1394,12987070831176964505632),(1395,1148524020670529670),(1396,1396215947962236935),(1397,25233924183),(1398,186923151433795),(1399,25233924151),(1400,8302025743848334500000),(1401,6085460710890110692861538700902412),(1402,1711436584656273453),(1403,1148521271623278762),(1404,1148520721666203798),(1405,12147720312),(1406,102815948365981),(1407,193520556802127),(1408,869298094726308013),(1409,7121298999747529793705),(1410,27918278774),(1411,20737630326),(1412,1711436586065502285),(1413,176479736864788),(1414,8264956585624875040796),(1415,56524071293054690715107462),(1416,842268249014116476),(1417,55617081735402543207702664),(1418,124826092412234286781210659),(1419,69822882502625414641688729),(1420,1441187618107891729),(1421,1441187617638129681),(1422,1535759912083423252),(1423,563016481794523228),(1424,554629177676250378731163729936),(1425,1148522920890466438),(1426,76770700660638330011238416),(1427,1387141124380196884),(1428,7010605009111549714582),(1429,544971292731113504),(1430,846779546565206189),(1431,855786745685713050),(1432,11585104753182225391642),(1433,973040820109872077192202076164),(1434,127008023060630),(1435,12961311729172319095035640455412973574),(1436,208915598639155),(1437,855787295844180131),(1438,58337459977440638203617416),(1439,37782326356633139330547744),(1440,1076461477756739720),(1441,11031504262140027600902),(1442,1026919679140372517),(1443,12545173125541533229081),(1444,12618104422856248696854),(1445,386269332112014665571836854288),(1446,169882936098924),(1447,2048768509300306193827614299308036),(1448,99517345857580),(1449,1040449724912951449),(1450,14351864145614343290884),(1451,127008090284233),(1452,118761685704857),(1453,127006882062505),(1454,1703885825068828578298268649308164),(1455,8523265057397478129798),(1456,117108458160156),(1457,954846687443263509),(1458,96725650673923516201844767),(1459,193137688850243785514731831302),(1460,869299193029795985),(1461,15368912980),(1462,1387155418031357977),(1463,207261499015204),(1464,127007955943590),(1465,208915598770275),(1466,1396180759362289671),(1467,4612172442925231693872),(1468,562985691509088301),(1469,968375087236694169),(1470,3514649),(1471,119859250946199),(1472,12483649703),(1473,1585320401322631191),(1474,855785096552456355),(1475,12544168821175362166809),(1476,8117414157133615824917),(1477,968378385771602073),(1478,139653412757623),(1479,101167352037439),(1480,968378385838825625),(1481,175926222888992),(1482,102762421346442267177754644),(1483,12544240881519320178708),(1484,102762421346442267177951261),(1486,84628386469267435451236372),(1487,972895730301067417),(1488,1441187619047448601),(1489,139650191532151),(1490,968375087236694163),(1491,1585320401322975264),(1492,1040435979876753577),(1493,102266461061291),(1494,208915598884965),(1495,3121433),(1496,1891565175984168992),(1497,12986944727638283100185),(1498,11437373172956055093273),(1499,1531270607113715731),(1500,37783433354950489835978772),(1501,4612235524110300225621),(1502,309521886043776930732528926745),(1503,1715922041267961924),(1504,11363649243207575085076),(1505,55012803243485373355442204),(1506,169328482099236),(1507,1531291499445788692),(1508,8412553061708635938874),(1509,94569275269164),(1510,28412966877252667945926681),(1511,208915598712924),(1512,10330559516384881221640),(1513,139650124423209),(1515,17047396404),(1516,4612235510914080219156),(1517,545000430460452896),(1518,139651399491685),(1519,10441334576763365851202),(1520,25569468534),(1522,17047724116),(1523,17047724132),(1524,55616823422429918951276689),(1525,17047027833),(1526,11437512780696078565398),(1527,2398292919958219440136),(1528,28683330126454147512456834814838538996538088325138),(1529,14021056788618216644628),(1530,1391681010508931092),(1531,35665710034614559919357984),(1532,15053020595190753755202),(1533,7121289988699246108820),(1534,125908309475412),(1535,1711436584387567645),(1536,4464643541176980774941),(1537,563000536660877337),(1538,3394583760614417907732),(1539,9334921800491069710505),(1540,66497856833785376866992273),(1541,37783285731458304661184582),(1542,7416419876731041923217),(1543,66497856896837421186056339),(1544,842268249215500451),(1545,28683330126454147512456834814838538996538088325143),(1546,8412670144302153113621),(1547,14497275927),(1548,17114292407),(1549,140203236122793),(1550,169882935853115),(1551,563016480049242132),(1552,4612235516959112183844),(1553,66526023950356),(1554,563017031751745628),(1555,535978938896654356),(1556,4612235513110821486633),(1557,3088727),(1558,1040449724912951465),(1559,8523251547150365302934),(1560,4612231004563391750185),(1561,824258248752439446),(1562,12618104419007823659030),(1563,1013430327178862752),(1564,7416419872882549883033),(1565,169334790332466),(1566,1878069770264944708),(1567,1697925785170124868),(1568,208915598639149),(1569,65289927187904618030112904),(1570,1878047778421514265),(1571,1148522920622030982),(1572,25692072022796068251238425),(1573,11363649242107861958661),(1575,127008023060633),(1576,7822230225905956069522),(1578,1531274456680013844),(1579,118761685459091),(1580,1062975419295572137),(1582,20871848054),(1583,105564391546944),(1584,11437661434118532382758),(1585,187470289715220),(1587,3456776133339972999802994985281808532812906500),(1588,1441205211435089951),(1589,1441205211435032607),(1590,1135009372893569078),(1591,56825896815999337094086801),(1592,117659958976631),(1593,1062975420973555876),(1594,84628386433217747979804692),(1595,11400637341584805478450),(1596,120960977428637),(1597,35666447904377508301316118),(1598,2089190),(1599,846786653761938947593807863830),(1600,3914975527545929783801933970276504),(1601,4464643526331090575385),(1603,12618104422856248696902),(1604,4381530368342877992108847482986632),(1605,1582216129874555527191914881269764),(1606,1040435979809480854),(1607,10256632915856673923093),(1608,828755251310010501),(1609,102763306790158905553362969),(1610,25502392427),(1611,3394592769462940090388),(1612,419240837358325359305714266051415610802180),(1613,1013428677709660317),(1614,119997251088368065554096134),(1615,1711436585126076507),(1616,1441205211434917905),(1617,435579043897361967706576557386363226685446),(1618,980563363679120083354257047618),(1619,208915598630941),(1620,208915598680155),(1621,3434420939639401343435736071774076892465905668),(1622,208915598770227),(1623,11806744970122003750960),(1624,118780098020886115820675078),(1625,12618104419006816870422),(1626,12987070831177568526368),(1627,51513264203524986388969750141889331220),(1628,130869429954477903000576008),(1629,1765463836863447070),(1630,2535571098588731946571302363709446),(1631,563003285439946777),(1632,1441205211434975257),(1633,208915598762029),(1634,423332035604668458008967032172087485792262),(1635,12483076154),(1636,982954919004746136508650536964),(1637,1387137825643929619),(1638,8053089726611606117099180201844742),(1639,1040435979809530009),(1640,10883930309550351187974),(1641,7969822189595405746312),(1642,65288746528717261757423752),(1643,1582183947061197104456279076708358),(1644,792726454156722215),(1645,175926222782481),(1646,175926222757905),(1647,4464643543925759844381),(1648,140203236270255),(1649,4612231007312170688537),(1650,968391031162069145),(1651,64382716314359581811826824),(1652,208915598762085),(1653,15385147566806989971476),(1654,828755251310133393),(1655,12544348967910376710164),(1656,1711436586065600597),(1657,7416460413525734752401),(1658,7416406365932159795353),(1659,6789217065776431997076),(1660,15301804135),(1661,7121289991998519304368),(1662,129672789981700228234518548),(1663,1035933478955040817),(1664,954868685662224433),(1665,14056905428458348773412),(1666,68915450169053607925415964),(1668,4612235504316674449428),(1669,1144013822497169554),(1670,8449437544858776567941),(1671,8449514110450958409861),(1672,1040432681274646678),(1673,8449545644995675234437),(1674,6789194547778630516869),(1675,828757450534559877),(1676,1148519072331587753),(1677,12349530247),(1678,140200014643334),(1679,11363649242107862163476),(1680,140203169136814),(1681,17114644654),(1682,8412530538214551486492),(1683,144294678971646624732516993322805295824902),(1684,66497819940297229112336524),(1685,229256563884124),(1686,93696104699460626340290579),(1687,7121271967703062683781),(1688,1657385143259897873),(1689,8032626513990533241755717719015430),(1690,6752269531134546804870),(1691,4381530368342878032642343640907921),(1692,169882935984220),(1693,35665710021103761037115412),(1694,628940037776913479627451900052),(1695,3579060210200035606557),(1696,1040434329870999715),(1697,1013430876867133593),(1698,869299193969320086),(1699,119988322805682997972582406),(1700,628931575259332240216985731235),(1701,170158797699037393845380075860786378047494),(1702,1711436585126076493),(1703,1711436584656314445),(1704,77077323008149414388957321),(1705,986392784616775837),(1706,56826413396900891879309452),(1707,37782916774040687840886804),(1708,37782658519623655907237908),(1709,126041880303552395066245140),(1710,309515538777341526818572050452),(1711,1531274456545304595),(1713,983017480915911201266231123974),(1714,1878069770264682516),(1715,208915598860396),(1716,15302459433),(1717,10330460425648139870228),(1718,176475307679764),(1719,238048227270692),(1720,118210789040281),(1721,1012664271464551554390421651462),(1722,121510330343571),(1723,1139540463197839517),(1724,1387137825308483604),(1725,11437373172956055117849),(1727,138553766903917),(1728,15301640233),(1729,64382863906313925882445964),(1730,1867817),(1731,125355600846948),(1732,684613119762669589),(1733,7971828801270250571536676159537156),(1734,828762947891437715),(1735,17614096554156082120614530692296097798),(1736,208915598884909),(1737,1711436585125912605),(1738,208915598516253),(1739,66497856833785376934101125),(1740,208915598639181),(1741,208915598680141),(1742,12961311711839042777250506621497425924),(1743,20771398447066532342024390612902699014),(1744,284378992093234247449779208708134702832377378155773958),(1745,35666521794940442994188313),(1746,32071134673644622428321234520367431733),(1747,123615100264523036400721926),(1748,1441187618846335024),(1749,102762421292397422382063641),(1750,15302459513),(1751,118211795820742),(1754,563015381141594153),(1755,4390617852658932023328),(1756,139103322218616),(1757,1012654901366972714194714017796),(1758,941353488532947089),(1759,9334921797191997849757),(1760,93393246190384046278090777),(1762,69823915520289693616095378),(1763,1148520721598955670),(1766,3434420939639604184864141953612790400483901444),(1767,10330460425648139870216),(1770,17047396452),(1771,123159933714528),(1772,517249968732870609721648164368748143329286),(1773,14295171172),(1774,63140865403070649336481619414113042438),(1775,139103053258872),(1776,139103052955676),(1777,15302197368),(1778,127008694264009),(1779,175938973737001),(1780,125358687854678),(1781,1148535565676642423),(1783,15368945784),(1784,17047527548),(1786,139653278539817),(1789,139651399491625),(1790,1040450275607773256),(1792,109959216668713),(1793,125359358943328),(1796,13422755941),(1797,1040449725717741669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ba030c1430f41 0x26cc14b41299812 0x10414d4143885a 0x1ac01c81730362) (w 0x5161cc8d108073 0x5da0a8c073015d 0x2cca249c10d00ce 0xd9c1b2803301de)) (q (w 0x21402344958cba 0x9e456b44e784ce 0x346c62386cc8d0f 0x23a61a182a49023) (w 0x4f42f98649015d 0x50e14b814304de 0x8ec0db82df0371 0x114c0bc828502c2))) (q (q (w 0xadc06a846f076e 0x8f411f8d470bd2 0x2c405b84010286 0x1dd43a18203012a) (w 0x1b1425a879d0e46 0x18cc2b4856f11f2 0x1a7c1f781c50c4a 0x10cc34e8b09192a)) (q (w 0x1b4c3c08815105a 0x1d443ab8a1105c6 0x21844c589b706e6 0x22cc4f0821510c6) (w 0x223432b865d0816 0x19520a1c3330076 0x20b427c83ef0e3a 0x206c2c68a170b8a)))) (q (q (q (w 0x189431e869d101a 0xec44682150cae 0x1c7469841618666 0x10cc1f781c50406) (w 0x1a7440d8a17105a 0x1c7c199803b0cae 0x1e742ad880c85bf 0x119c16f86310c4e)) (q (w 0x262c4db81610bd2 0x22344f085511166 0x15bc3ce41618076 0x28b45848c950d3e) (w 0x23e46a381610fca 0x125452380ef047a 0x26dc0a1836706ca 0x197420588611316))) (q (q (w 0xf4c09441438cae 0xcc40ff8db68253 0x25441908b650dea 0x272c5fc81110252) (w 0x15a42ba856d11f2 0x1a7c45986370c72 0x58627b869d19d2 0x1a7c40d8a171bcd)) (q (w 0x272c33689f30aea 0x254216fc6570ce6 0x18644d144f79832 0x19b44f981430b8b) (w 0x235c16f86731396 0x50e46b885d0d02 0x262c4db865702c1 0xec446886310c2))))) (q (q (q (q (w 0x20543c0875105c6 0x58632e83651422 0x50e4b5814313e9 0x278216fc57516d5) (w 0x150c29b46d38ffe 0x206c53184951396 0x262c32b82df0d3e 0xec446814110c2)) (q (w 0x14a41b985eb0de6 0x27a45a28160892b 0x27cc3698361092a 0x50446b896b10ce) (w 0x50e01d888d0286 0x50c46b860313dd 0xd0c58987a08287 0xe64408416189ca))) (q (q (w 0x180e5b88680892b 0xfd426680311915 0xecc16985e707e6 0x1d5c171874b0fba) (w 0x196432b865d0ea2 0x179c22f89248da7 0x1db43b787db0e96 0xab450f46f38cb2)) (q (w 0xecc1db83f307ea 0xdac07f80ef0de6 0x25445bf855b0da6 0x6dc0df817907ae) (w 0x195c32e819d1bbe 0x1b4e430898b136e 0x18bc36982751165 0xe2213ac0c313d2)))) (q (q (q (w 0x2b844e546d38732 0x115c073866f06d6 0x36f406684a302ee 0x196c32e80770546) (w 0x1a0414084950732 0xa045b8803b111a 0x51434046f38d02 0x229c18d82748e3b)) (q (w 0x19745488ad30546 0x2c40b281630cb6 0x4e40b3816111f2 0xec44683990502) (w 0x1bcc38e84950c06 0xec44686810502 0xe64676849482cf 0x1a7213ac23d0502))) (q (q (w 0x18cc4f484571a06 0x2b4c6de88a70946 0x58447c86590cae 0x19661cc828100e2) (w 0x28742d682a90dd5 0x11f437386e30a5a 0x115c22f849d0102 0x3f407782cd0a3a)) (q (w 0x1d3436a89e901fe 0x229c2ba8bd90f62 0x2a44407881b102a 0x196434e8ad31b7a) (w 0xcb43018633155a 0x2c4038816111f2 0x48409c89f3092a 0x196c32b871d02ce)))))) (q (q (q (q (q (w 0xe64430898b136e 0x1a0413a828113ae 0x47a0b3c03b111a 0x171c648859d0b2a) (w 0x4e410f836102ee 0x1c7424a80710502 0xec44683990d02 0x14b62a88b708553)) (q (w 0x223434082810552 0xaa60b389e10076 0xdac073852d02ed 0x18cc34e881b14c6) (w 0x1c410f816111f2 0x27cc38e8139092a 0x9d40b389e10552 0x195c32e86810502))) (q (q (w 0x59e01d888d0732 0xa9213ac1410289 0x14b603b82a98082 0x287415882b514f9) (w 0x68c26680310566 0x15dc0bf817b0a46 0xfbc4e583b30762 0x1e8403080d5020e)) (q (w 0xb8c38c8a370a5a 0x19741b587510eb2 0x262c4db865b0cae 0x5cc073827910c2) (w 0x22cc06680b103c6 0x50403b81750422 0x18601d888d0732 0x18406ac23d0549)))) (q (q (q (w 0x5d457c8951019a 0xe640b3814100ee 0x14ea030c03b111a 0x50413a806105da) (w 0xec4468167092a 0x18410f89e080c3 0xe6424a807102ea 0xec44681670282)) (q (w 0x43408187a080c3 0xace108816d0563 0xad628f86d51761 0x22cc0fb80fd0aee) (w 0x223432d80710566 0x268c4f088110076 0x150c2a485471396 0x22340b383990282))) (q (q (w 0xe2403082790076 0x50c1cc81670282 0x27d401d888d12d6 0x50e32b8cf080c3) (w 0x352a0a3c017028d 0x1a7c64a83f70c62 0x1e0440a842d0d3a 0x36dc50881eb03fe)) (q (w 0x59e32b865d06ca 0x1de2296c7ad18f1 0x14ee00b801f0042 0x1e0440a8c6b1bb9) (w 0x19741b281671422 0x84405741678cae 0x197457083668b2b 0xc9421645ad8cb6))))) (q (q (q (q (w 0x1c4057460387ee 0x19660b88177027e 0x1e8a371ca7913f1 0x18f440646f3803e) (w 0x99c12b87a08e33 0x14d42418e088e3b 0x1dbe0868a888e3f 0x27ba3d6c3ef085d)) (q (w 0x1a144eb86830e3e 0x19b44f48061126e 0x8a453c83748e3f 0x1bf41bac6430266) (w 0x1bb4363803301de 0x13fc3018c6b06ce 0x206c5128a1714c6 0x19cc34f89cb101e))) (q (q (w 0x27d432b865d05be 0x24dc0b386850076 0x262c38f89f300c2 0xb7e4b58861136e) (w 0xb7c4f48e0b0cf1 0x275c34189ef06c2 0x1c7c03089370d0a 0x8346dc8d4285bf)) (q (w 0x1c7e43186ad0c92 0x272a3edc6ad13e9 0x163461b88b30816 0x172c6a184d7101a) (w 0x19743ed8649041a 0x1c7c4f988630cae 0x1a144eb82df13c2 0x18449b868313de)))) (q (q (q (w 0x8364fa803b111a 0x1acc37686ff06e9 0x59c27f860318d6 0x3fc0778a25142e) (w 0x50c613880f1036 0x197433689f30aea 0x21844c589b713ea 0x27842a189cb12d6)) (q (w 0x1a144eb820d0a8e 0xec4468061126e 0x8342a489a3149a 0x223449b868513ae) (w 0x2ba030c03b00c2 0x5b20b3c21d0416 0x13742d1420d81ce 0x1e84142838485bf))) (q (q (w 0x218c6708658850b 0x57c29b43758a86 0x1e8447c827b167a 0x39c08a81071a3e) (w 0x1a7440d8a6306ea 0x195c32e8db511ae 0xec446854313d2 0xc54057415f80c2)) (q (w 0xc5655085f100e6 0x235a1bacc1b0cb1 0x268c1ba84d78c32 0x5dc0b8813f062a) (w 0xc5601d888d10c6 0xec446827509ad 0x19143128d3086eb 0x28742f985e907fa))))))) (q (q (q (q (q (q (w 0x89c13d82570766 0x61c0c487a112a2 0x2b9c05781e102f2 0x235c0358c1b00e2) (w 0x18432b865d0c32 0x218c430898b136e 0x83449b803b111a 0x22cc28e8ae508ae)) (q (w 0xb8c36a870d0fa2 0x206407f80fd01de 0x210c4078815102e 0x223432d86570d3e) (w 0xdd427e85750076 0x22cc0648dbe83c3 0x83607380fd02da 0x27d21bac95d00c1))) (q (q (w 0x184c6fe43fd8d62 0x24dc34289d713d2 0x2a3c46b84dd86ea 0xec446866d084e) (w 0x2a1470046ff80c2 0x109c54788d70dfe 0x1a14030866d13d2 0xec4468375126e)) (q (w 0x1c7e33789ca8dff 0x1cc4d1845b0b59 0x22340308175041a 0x19b426e45ad8076) (w 0x47c0208d2e89bb 0x1f6432c844707c6 0x16b409d84dd11ae 0x27a41fe841315ce)))) (q (q (q (w 0x1bfc38f851713ae 0x19b41ba89370d0a 0x27d44318ce102ce 0xd84030803b111a) (w 0xf84323836a89bb 0x2f0446b87d9088e 0x197429087af14c6 0x16b643180610cb6)) (q (w 0x4ec1f18a430335 0x39c07e820d1166 0x104c2048ae70b5a 0x2a144d1845b07fa) (w 0x275c37f871f09ba 0x27a41ba89370d0a 0x27d467081670cda 0xec446886300c2))) (q (q (w 0xdd6044819a841b 0x13762138a8f09ad 0x268c01d888d00c2 0x24dc34289d716ae) (w 0x18401d888d072e 0x2a1426e89a28b5b 0xe5c49b86850b5a 0x137601d888d00c2)) (q (w 0x16b60308deb13e9 0x5d46a881e113c1 0x268c26e820d13e6 0x16b403083fd16ae) (w 0x78601d888d13ea 0x15d418a80e71085 0x27cc26e865b0cae 0xc564fa85ad041a))))) (q (q (q (q (w 0x10c2f486251475 0x6cc08f83ed04da 0x35442b4817701ce 0x4ec18a89e10b8e) (w 0x111c33989cb03c2 0x22341b086570cba 0x10242d684dd0076 0x27cc03089f507fa)) (q (w 0x39c05641b3841a 0x235c0bb82450c66 0x1d3c3ec80c911f2 0x137401d888d0366) (w 0x25444318ae70826 0x1844fa83fd0812 0x1a82064c20d13e6 0x76c5f882f505fe))) (q (q (w 0x16ec22c81c70ac6 0xec41d9851d15ca 0x206417186d50fa2 0x3f4077880f102a) (w 0x15d427e88430d3e 0x151c4d189cb13c2 0x2c40648a850a86 0xfbc2048ae712a2)) (q (w 0x196c32b865d07fa 0x21844c589b700c2 0x27cc01d888d10c6 0x16b429489f5041a) (w 0xdac11e8cf28193 0x196453189a301ce 0x272c46b881b1592 0x19740af8db50d3a)))) (q (q (q (w 0x22342d684dd0cae 0x3244f4862d0076 0xff44318ae70822 0x8344f9806113ea) (w 0x47c64888d682bf 0x30dc2c68b450bde 0x39c4068d570a6a 0x15a40bb86ad0a0a)) (q (w 0x315c2e38d510b96 0x2b9c4a8815f13c2 0xd8431683fd0812 0xec446886300c2) (w 0x13744fa820d13e6 0x57e06489e90b5a 0x268c4e58ac913c1 0x57c54285430a8e))) (q (q (w 0x16b429480c913d2 0x8344f9803b111a 0x32467081668193 0x2234431806113ea) (w 0x1a0c4af40c98076 0x18603080c913de 0x236a064c399185d 0x19cc4e7415f828a)) (q (w 0x78630b80608367 0x276c5d1814102be 0x18401d88910cfa 0x8362ba8aca82bf) (w 0xaec17fc189015d 0x50a18ac3bd077e 0x843794459941a 0x22c0df44dd802e)))))) (q (q (q (q (q (w 0x333c46745ad8b42 0x191e030867d03c2 0x8f418d890d1435 0xe6403b8ad30546) (w 0x2d4c46346598502 0x1a0e33689328cbb 0xec43a8c4f0871 0x191c442443998e2)) (q (w 0x191e01d80610cfa 0x10644a4865916e1 0x57c4b1864707de 0x233c140803b110a) (w 0x299c030867d03c2 0x221446783990502 0x57c030867d0076 0x1974437415f83c2))) (q (q (w 0x57c0f080610076 0x191e30a887e83c3 0x57c030803b1542 0x1b4a32cc1e10502) (w 0xa040af86590282 0x18433f843903c2 0x103c5b4849482bf 0x19ec30b88d483c3)) (q (w 0x33fa21cc15f00c2 0x78c476831b15ba 0x1dc0b9817501ce 0xbb45cf465992d2) (w 0xe6457c894f0cb2 0x24d421c8b8d0282 0x1a0401d888b0cfe 0x10e6030867b02be)))) (q (q (q (w 0x222c21c85491341 0x19ec0af86810076 0x18244f3403b80c2 0x18433d815f0076) (w 0x19fc49a8b8d14b6 0xee030815f0cf6 0xe4414082551a91 0x57e0e48c1280c3)) (q (w 0x72612a82630f41 0x10e6081810d0f19 0x1966081810d0f51 0x197608281130f41) (w 0x1e3221cc1110871 0x2fac4fa4681811a 0x1bce6b183648d43 0x1340288c3510a5))) (q (q (w 0x1f6e27688a28dff 0xc0436d8063052d 0xd5c5b380ff16aa 0x291c216836d06aa) (w 0x1ffe5288327048a 0x32ba408cd470de5 0xa0403b82a30636 0x35c5ae485d8732)) (q (w 0xfcc5a182b690cf 0x1b041d983b70ba2 0x9d45b8488b85c6 0x1a244038a1710ba) (w 0x9d64fa86a10502 0x2dc2350c6091229 0x3f462a485d90ba 0x9d44b748a38aee))))) (q (q (q (q (w 0x2356193843284eb 0x8e61c682390779 0x640c68c6f015d 0x14e02981508033) (w 0x54602680510a65 0x236c13a860713e1 0x243610281b491e3 0x16965048a150b49)) (q (w 0x286a478c8f113e9 0xbb429e493598ee 0xe2a4a7c1410a92 0x10b21c1c3831a6a) (w 0x30ac344495f9616 0x16524d0ca4b12d3 0x8440b64595840a 0x81405749b380e2))) (q (q (w 0x1ac08689b302da 0x277e3e888049393 0x279e08681030045 0x136623784e709b1) (w 0x10b405d831d0669 0x9f414d44e7885e 0x8143d6838293fb 0xe644d9816d03c6)) (q (w 0x13642fc89ec8f5b 0xcec21244d980ee 0xe6412987f50536 0x27e447e442584f2) (w 0x1dcc5c283ef084a 0x4f409c839909b2 0x10964b780770f5a 0xa6c19d8343015d)))) (q (q (q (w 0x2acc3b944d984a6 0x10940b1810d0206 0x145c66f8553116e 0x253c24389f10732) (w 0x201c50b827511e2 0x58e4f289f50d12 0x109628a80d70a61 0x153c28ac605134d)) (q (w 0x9d44f88163139e 0x18b4695416393ea 0x17ec4f647ad8ffa 0x9d44f8867511e3) (w 0x58e0b1891d13ea 0x9d61938245052d 0x5ba4a7c6f10ed9 0x11b40234a0d83c6))) (q (q (w 0x5c40638ab488db 0x28ee0a08a1f82e6 0x204640883571995 0x28fa486c1891219) (w 0x24d2520c33103fe 0x40c0b9493586a6 0x43422a4a438272 0x50451d8b9f1566)) (q (w 0x33c55a4a678732 0x11bc55f813902ea 0xe6434384a1093e 0x4543d04a6b80ee) (w 0x11ae235849e9513 0x40c5334ac980ee 0x1152533c3991476 0x2e940648ab30072)))))))) (q (q (q (q (q (q (q (w 0xa041cc8141173e 0xa044538ad28073 0x2a5c08a84548193 0x41409c817295af) (w 0x11bc136876e9613 0x15d45f389f68edf 0x25545658df09627 0x2cf609c87729667)) (q (w 0x30d42e081211419 0x127c251847d09f2 0xd3c28f845701ce 0x28543fd87b11626) (w 0x1a2440287d10ffa 0x1ffa506c6110a1a 0x1ffe46a8a4103d6 0x28364ed8a0d1bf5))) (q (q (w 0x2cda520c86b035d 0x29045994b378642 0x23f44f289ed1626 0x1a243fe8a2d0c22) (w 0x27d44f28cdf116e 0x37ec24587ff00e6 0xdcc0a68b59141a 0x26fc4c9886902c6)) (q (w 0x201c39c8a63142e 0x27944fa88db0d12 0x126c4d347ff92de 0x170423e848d09f2) (w 0x5dc09081e30a62 0x247224dc45702e6 0x27d446d87ff17a6 0x147c073849a8fff)))) (q (q (q (w 0x28543fd87b1069e 0x1a2440287d10ffa 0xc6c51f449b8a1a 0x844057827d0546) (w 0x21ac0bb8cd303c6 0x9341b64a0d8732 0x1fd447e866d13da 0x43451a877312aa)) (q (w 0x15d44fb8a0d01ce 0x298c1cc8a430936 0x299c4ed8689100e 0x25bc4f28cdf116e) (w 0x126e0b187ff13ea 0x27c424d80770a29 0x28fa3fac9f50ffe 0x1dc5b84a0d865a))) (q (q (w 0x1fd414080390936 0x126e3ff886b02c6 0x9f414d81b10709 0x334c6858211015e) (w 0xe644358b0902ee 0x18459e47f5821e 0x27c41408b0f1866 0x1c403b89a70c0a)) (q (w 0x21ac3fa806180d6 0xa923fac91d0732 0x5dc6698225019a 0x2c2468589f50fea) (w 0x24743ff81630732 0x9e415047f58936 0x342c3fa81130ee6 0x1ffc0b183991612))))) (q (q (q (q (w 0x2474030849b123a 0x27d43ff83990936 0x143c2d8406190d6 0x18603089ce8937) (w 0x37d23fac68f1269 0x236c4fa80610ce6 0x9ce13986ec8fff 0x269c03b846b11e1)) (q (w 0x27c453384870c0a 0x201c50b885c88d7 0xa0401c89db15d6 0x1ffc4fa886b08d6) (w 0x11ae4b7816300c2 0x2b5a28ac51513e1 0x5046728a3b1566 0x23c603b885d8732))) (q (q (w 0x334c11280cf0941 0x89603b839902ee 0xdb43b9823d1589 0x8940738107022a) (w 0x28fc403831b14c6 0x23c44ed848715d6 0x27d41cc851500ee 0x11ac45b89e503ee)) (q (w 0x1843ff8677123a 0x10ba030c96f02c6 0x2bac4038a17171e 0x184140803913b6) (w 0x27d423588b703ee 0xe644b789e510d6 0xb7a01cc1630ffe 0x6fc0da80470aca)))) (q (q (q (w 0x2f419a4061811a 0x134027837c82c7 0xb7e0f58d72844b 0x1dba235c0fd1431) (w 0x4346cb451580da 0x1ffe08687708edf 0x23c623d8045093d 0x2b7a520cd6d085d)) (q (w 0x14446024a4384b2 0x25e6089897894cf 0x21220ccc1dd0331 0x144409941dd81de) (w 0x11bc2f448498a1a 0xef40cc83c2958b 0x2b5e37e81328333 0x2b7e3f6824106c9))) (q (q (w 0x2eda584c33b1aa9 0x29d42184b1381de 0x312a53ac32d174e 0x2fc2e04b3381fe) (w 0x299e0778a66817f 0x11845998a550a49 0x2b845994b3d81fe 0x9da570c0ff08c2)) (q (w 0x16443b74b338452 0x9741b8476f8322 0x1b1c66686f29687 0x288c45546f38dda) (w 0x9ec14f4a239166 0x79c3794b4584a6 0x168431f86aa96af 0x2d663b9876f14ba)))))) (q (q (q (q (q (w 0x2aec05d82f71b39 0x2caa5b4c42d085e 0x190c37681ff0656 0x2c445ac4b718482) (w 0xf5c1848b7111fa 0xfbc1fb83f112aa 0x2f1407f80ef16d2 0x285c5318a0b18d6)) (q (w 0x22dc3fd8807144a 0x264c4348cdf0d12 0x24ec1a88697137e 0x27d44b789e50072) (w 0x318c5894b1197ca 0x19c448e4b1381de 0x2fc3764b119622 0x1d7465183f70852))) (q (q (w 0x1a342658b6916b3 0x31ac35280ff0d16 0x16945e28bbb187a 0x264c434835114ce) (w 0x1fec5128575137e 0x28b44038a63142e 0x1a2440287d10ffa 0x27b25c7c96f13ee)) (q (w 0x2e3c48e8675179e 0x15d434487fd145a 0x279458889f7139e 0x2da25c7c0391276) (w 0x35e01987c701ae 0x31ac6618d271945 0x1a3431b8b5896d3 0x1a7c3528ce901ae)))) (q (q (q (w 0x28b43e88c6b178a 0x20145128a1714c6 0x282c3fd88070ffa 0x34e206bc3510d12) (w 0x328a5acca450c72 0x28b46358ce91402 0x1a2440387fd142e 0x2e6e4df899310d2)) (q (w 0x26fc4c9886901ad 0x35e4f2867313da 0x2e961df819114b9 0x35c2bc856d1735) (w 0x27dc4f2867313da 0x25bc01c893b1622 0xe65c78bd7171e 0x33da06bc9c11945))) (q (q (w 0x31ac06b49c1821e 0xe601c89f481af 0x112c4bd8b8710f5 0x1d6c2324b11889e) (w 0x2e6e3f68364971f 0x356a533c35714cd 0x117c2924bb19412 0x143c2888182976f)) (q (w 0xd9c2b78a028a23 0x572501ca091aca 0x16c14f405d80ba 0x2f066618d269777) (w 0x114422585e7130d 0x42408b8770979f 0x2f4e44988b915fa 0x5623dcc7b9178d))))) (q (q (q (q (w 0xb325eacc350e0a 0x45c3d44bd7854e 0x2f9657e883e97c7 0x341202ec0f700b9) (w 0x2fc645788f515fa 0x304e47c8be51165 0x11e241fc83f1165 0xe4446c403f807e)) (q (w 0x2f8c45a44799272 0x309e01b852497c7 0x2542615c22d0ddd 0x7e43764c2f86b2) (w 0x9a412c8770986f 0x98c27a47719172 0x1dc63b8825d04aa 0x1a7a625c1c911ad))) (q (q (w 0x9744e04c4d8ade 0x314e45788f5189f 0x15fe2bf845f0a39 0x9a613482590f41) (w 0x5d262dc07102ed 0x166c0df413f827e 0x31965178a5298c7 0x280e5168c951405)) (q (w 0x7a5d7cbaf02ad 0x1fb2637c58d0b36 0x31bc0dc4c77806e 0x8bc13b4c6f831a) (w 0x22d40848be298f3 0x2ade0f48ab697c7 0x294a642c1c70669 0x2ebe0f780f3175e)))) (q (q (q (w 0x7a648c3b90369 0x2312657cd290122 0xc945ab48c58c7e 0x298c216842f066e) (w 0x2adc66d4b57942e 0x20ea665c7ed1932 0x7a461b4ccd86a2 0x286452a8b96986f)) (q (w 0x211e31e8846999f 0x18de2be86370d35 0x6fc34dc08d0f41 0x1ee633087b899b7) (w 0xf3c6a0865d06e1 0x313a670c25d073e 0x304c5a14c4f873e 0x339645983d111f2))) (q (q (w 0x3492678c1f9147d 0xe441b88675170a 0x318a679c3cf04ba 0x48461a4c63811a) (w 0x2814631880c99ef 0xef418482bb0f42 0x281657e88631aa6 0x2d1a631c3551995)) (q (w 0x20ec5b68c63006e 0x205450b8a630daa 0x26dc430898b1036 0x332e19d80ae968f) (w 0x19a463180370a41 0x298c50b8a0b16da 0x1a243fe8a15100e 0x7bc5ed4c6381f2))))))) (q (q (q (q (q (q (w 0x340e0f9843299ff 0xd9a682c617104d 0x342e0778d0786ae 0x245268fc0710535) (w 0x2c5c6d64d258cda 0x2fea58bc39913fe 0xec55d4bfb87b2 0x1f1e01d87c69577)) (q (w 0x290a66fc03b19bd 0x1443ed4a43879e 0x29b61c98a6c8fb7 0x215263dc03b18f5) (w 0xec69d48558076 0x34a63428da29a4f 0x13622ebc5490bad 0x4c4e444d98036))) (q (q (w 0x27261ab8b128027 0x314a3b7c3d30edd 0xf4c6374b13873e 0x282e01d8a0a98a7) (w 0x2a023f7c03b0fdd 0x2bf469e4a818076 0x2c3e68d8b0e98df 0x2d3a00cc3d30031)) (q (w 0x13ac0b14b4f88a2 0x13ae01d8c0082c7 0x320a5fbc03b17ed 0xec49a4c018cfa) (w 0x320e01d8cfe926b 0x19aa605c56d1815 0xf4c502466b8d0a 0xb2634782c8940b)))) (q (q (q (w 0x362a3fac03b0fe9 0xc745e04cff81fe 0x2dc61258b709783 0x10bc21680bb1909) (w 0x346e3048d24990b 0x245266dc2b119b5 0xbb2692c66d0ce2 0x15145674d2b8a8a)) (q (w 0x34461c88d109a5f 0x261a69ac3911751 0xa041c64d3b8c12 0x9a662982689a7b) (w 0x2f126a1c3ef1039 0x114a54cc9f91532 0x41c5444045808a 0x114e6598bb4820f))) (q (q (w 0x2a2608581190045 0x6fa659c9770ea1 0x3c45204d498232 0x3c43f74a4183de) (w 0x351c07485a89a97 0x1ec42294d51993a 0x2812229c12b144a 0x355647c88b31826)) (q (w 0x210a400cc911001 0x2fe2648c56f0a1e 0xb3a6abc63b0c56 0x314c34d4d5b8c42) (w 0x1a6e57e83d3037e 0x159a629c56d1aad 0x228434d4d61846e 0x14346e089748d37))))) (q (q (q (q (w 0xf441e788949ac7 0x225c1e988dc9adb 0xf945a14d739ada 0x35f613c87a09687) (w 0x2e4254cc24d1531 0x308c2904b918726 0x245c24189108a43 0x2b7e56f8a1c9847)) (q (w 0x362e07f824b06d9 0x2bf446f4d9795be 0xfe270803e9b3b 0x354c0df80911195) (w 0xbfa270c8931172 0xbfe15d8899106a 0x313241acc7716d9 0xcdc51f4c4d8d1a))) (q (q (w 0x237c69a88f698ef 0xefc17f83bc91ef 0x23dc12e83710722 0xfbc63b867b0cfe) (w 0xbfe05880e71ada 0xc240d787710751 0x35b444988b91052 0x4d426a87768753)) (q (w 0x2cac5f7867d0802 0xea402f8331147e 0x109c0a680b105fe 0x3ac07383ad07de) (w 0x280433a8d3a80bf 0x4d634487fd145a 0x4d417fc57d1b31 0x1a243fe8a2d189a)))) (q (q (q (w 0x1a2440386d7131a 0x18444134135947e 0x217c33a8d3510b6 0x19ec33f8b671066) (w 0xeb41f7805f026a 0x19d4679893280bf 0xcc63048b51026b 0xea4468821909c1)) (q (w 0x185c26acd6d1126 0x109c3b8c56909c3 0x19d43eb477781ce 0x28b43bb86a50666) (w 0x20143e88cb50662 0x53451f86890ffa 0x15a42ba84e08eef 0x1f5e0738427029a))) (q (q (w 0xa54468864b09a9 0x29cc40d86d702b6 0x109c0a687d70d3e 0x39c3bb83310cae) (w 0x50c3b8869e852b 0xa54219877f145a 0x74c3bb86570662 0x53402f83f9039e)) (q (w 0x17e07383ef084e 0x218c47c83151165 0x132c36242959ada 0x1a9461e8aed0d16) (w 0x28b46268a150d3e 0x135633a89e8862b 0xfbc02f80b10529 0xb7426f880c8c97)))))) (q (q (q (q (q (w 0xef43d087c900d2 0xc241b78afd1aa6 0x339447c88b30686 0x2c92034cd6d052a) (w 0x31341f78c950d62 0xdbe3588868852b 0xa5617f864b0529 0x1b5c219898d0645)) (q (w 0xeb414a881b142e 0x17c073806911ae 0x35544f0429587de 0x2ce41198a128647) (w 0xa3c2658233989a 0x56c57682a70526 0x197c3458c3d077a 0x1f5436b87cb14e6))) (q (q (w 0x28b42ba86a5142a 0x285c2198cb50f9a 0x74c1918cb50faa 0x235c14a8099039e) (w 0x3ac07b805f00d2 0x17e6b683ef01ce 0x3ae62682ff1401 0x2854516898d1302)) (q (w 0x1a2440387fd0dae 0xea2147c67f1656 0x109c0a680b10662 0x209c30481348527) (w 0x4d614986b31056 0x18942248cf31785 0x354c0848ce911ee 0x22ac362867b1ace)))) (q (q (q (w 0x2604626857d0d12 0x28545168315100a 0x2e40ae870716fa 0x2fe2149cd6d0636) (w 0x210c516857d192a 0x196c3bf844b1922 0x28fc21986cf0cae 0x122149cbd30526)) (q (w 0x208c084811715fa 0x400380091056 0x1dac09a82930d66 0xfbc14784010eea) (w 0x2c6a000c05f075a 0x2003c9af1442 0x19446b340018c2e 0x1e0440284330d12))) (q (q (w 0x1c1c3848b7d145a 0x17c00081cf02ae 0x2660980688003 0x313464a82ff15c5) (w 0x1e0450a8a2d0e12 0x1c19984330efe 0xfbc000800911ae 0x1f3465a400780be)) (q (w 0x1c0e98323158e 0x61f7805f0002 0x1e213833109c1 0x1b3c2f0867517e1) (w 0x15a400380e7022e 0x195c0a18d670d3e 0x28b40a68a3f1156 0x10cc3c08a690efe))))) (q (q (q (q (w 0x8cc2f284d4800f 0x2bb4263865f0d16 0x1a7c61e8d5f0d4a 0xc8c2ba85c100ba) (w 0x2446b8a2d142a 0x1e1438487d1000e 0x10cc3be877f0f02 0xc0417c82fd07ee)) (q (w 0x61f780010136 0x1e5d7866108e9 0x2e401384d30105 0x1b5c38d815d0346) (w 0x294c3528bc70f5e 0x1c026858101e6 0x9c26680828013 0x5740d185250172))) (q (q (w 0x205436b871b0daa 0x160407980091036 0x294a003c007009a 0x1dfc50a8a2d178e) (w 0x160407980070866 0x5e4597884a800f 0x262c087170342 0x22003c0070001)) (q (w 0xbe4219400981e6 0x4004877f000e 0x19f44d0400187de 0x261968000800f) (w 0x1dfc32b8a2d1b21 0x40048433147e 0x17631d86a48093 0x11343ae857d0629)))) (q (q (q (w 0x142461a87c30f8a 0x254049840080bf 0x15f431d8a7680d3 0x191435b89f48107) (w 0xbc64580b50caa 0xef415382cf059a 0xf44426409386de 0xfdc1fc80928137)) (q (w 0xfbc04d87830e1a 0x24e219877f0e8e 0x1ba43b580690101 0xeb4049898b17f2) (w 0xa9c16782cd005e 0x1d1c1f7809b077a 0x1d72034c4330efe 0x142461a87c3089a))) (q (q (w 0x24e1fc86bd0256 0x330c041863300d1 0x10cc3bf8a2d189a 0x12600080490012) (w 0x4004863314ed 0x1402000c0490b02 0x2541818655091e 0xb3401780808013)) (q (w 0xfbc1fe402f859e 0x166c04888248093 0x354c1848a5d0ee6 0x279447e88b71676) (w 0x2b8c0458b8880d3 0x6c261859b015e 0x1adc18882d9028e 0x20e2be805c8037))))))))) (q (q (q (q (q (q (q (q (w 0x22e4bf885314f9 0xefc1de81890035 0x2d2c59283d11aa6 0x313466180831642) (w 0x1ff436b8a15145a 0xfdc33f8689100e 0x7bc0f183ef06e6 0x40fe81f903d2)) (q (w 0xba00dc2c50092 0x2faa04dcbf90dd2 0x2d63448b8d1a6a 0x2fe43748633005d) (w 0x31346618083022f 0x201c3fe874d145a 0x29e44c9893b016a 0x7bc1f783bd054e))) (q (q (w 0x124000842903f2 0x20c04d41358036 0x1d345168c4d1986 0x2d9c40387fd05fa) (w 0x227c41188ab0c66 0xeb400d813507a2 0x10a40fc81e903de 0x45a00dc0490002)) (q (w 0x3134403874d1246 0x1ff451680831986 0xafa04dc67d0d12 0xef4162809b0472) (w 0xefc0a6852901c6 0x45a04dc1f903de 0xbf404d83d1113e 0x20c0498b6705e6)))) (q (q (q (w 0x28b437f8c4d1986 0x201c3fe87b10e9a 0x14a433e86890ff6 0x7bc1d683ef0036) (w 0x10a40fe81f903d2 0x1a200dc0490002 0x7f400d8d6d14f2 0xfbc00081e303de)) (q (w 0x19f44b48c868003 0x29a46b386888037 0x29240004069945a 0xe4441f83708003) (w 0x24e46b8c4b14f6 0x9741c8810906e1 0xf940ce88d70126 0x29f45008b188127))) (q (q (w 0x313404dcc9505fe 0x201c3fe8a17145a 0x13b464389ac8213 0x26fc4348108822f) (w 0xfc449d80b51326 0x29e44aa83f307ea 0x600083ef0092 0x297a024c71911f1)) (q (w 0x3e466680b58256 0x22e4d6808a8213 0x1b5441d88351551 0x3e440d881514c6) (w 0x246465f89e0826b 0x51e6268a128287 0x22ec4848c2316b5 0x17fc30b8615122e))))) (q (q (q (q (w 0x7146b541a395d6 0x8e619b88ec8467 0x26e3c088150135 0xa3e69e83ab15f1) (w 0x14a437f8705120d 0x45e27781168527 0x313443089b70135 0xdc501409b902a)) (q (w 0x298c50a8b6d0a42 0x1a242be88070ffa 0x3e401d8295983e 0x32fc42b89831362) (w 0xb6607c8a0a857f 0x264c4df88690529 0x24744fa80f90076 0x278a000ca790002))) (q (q (w 0x147a14ac8b50b36 0x7e463b43158a1e 0xa3e1478d208647 0x2f42198c35105b1) (w 0xbe436b823319ae 0x2c2c219880706a6 0x3e401d86891416 0xe461a88a0a86df)) (q (w 0xeac6e3827d051d 0x6a147c14d15f2 0xdbc1d4c4ed09de 0x42401d80f90526) (w 0x27d4198891c8213 0x27dc49d83318ce2 0x282a1d5ca790002 0x11d64aa844986a6)))) (q (q (q (w 0xdba247c1ef06dd 0x35dc23a44c383fa 0x3e40008a7913ee 0x123e24788b689bf) (w 0xdcc4df886909be 0x279453c891d13ea 0x21a426144df94f2 0xdba261ca79137e)) (q (w 0xdbe53c89bf10d2 0x25542a28af11749 0x282c3078353134e 0x3e41f7836f03c6) (w 0x123c53c84c313ca 0x130c26f86a90d4e 0x27b41b989bf10d2 0x19c448e89f50cda))) (q (q (w 0xeac53c800113ee 0x6821b7ca7913b6 0x4221d5c1ef01e6 0xd4c602410983de) (w 0x419889f6891f 0x18fc186433194f2 0xef40718a5d071a 0x22dc23a8d53077e)) (q (w 0xdbc29483ef029a 0x2474198893b01f2 0x27dc35489f50ce2 0xdbc084800114f2) (w 0x27dc338891d13ea 0x130c26f8a790002 0x27d448e83311276 0x453c89f70ce2)))))) (q (q (q (q (q (w 0x20c6268bc08003 0x195c3c340e3885a 0x4260fe8a31085e 0x10b43bf80690f01) (w 0x3aa034c32d0c66 0x28b4217842d03d2 0xcc640387fd142e 0x1d021b7c1fd17b5)) (q (w 0x158428f42c7858e 0x2a341d981830a22 0x7e461b86f50e1e 0x10b4091814f05ee) (w 0xde41bb8a71085e 0x28941718a17142a 0x2bbc3fd88070ffa 0x11d61ac867f0002))) (q (q (w 0xbec11784ad058d 0x10b4626869d0246 0x29c41d983b108ea 0x28b4112837906ee) (w 0x28941718991142e 0x2bbc3fd88070ffa 0x1a3c00083590cfe 0x142417b84c0858f)) (q (w 0x114c35e837d09da 0x1ec437f8a250256 0x2f9450244538a52 0x1f0c65889848983) (w 0x73431182310a12 0x16bc61b41cd8ac6 0xbdc0f481f903fa 0xdf4217842d06b6)))) (q (q (q (w 0x289450b8a15176a 0x1c3fd88070ffa 0xd6e095800115de 0x24da084c0010211) (w 0xf9447c895116f2 0x1a721bec8b307a2 0x1a447044c39466 0xb1c03488de89bf)) (q (w 0xf441f2800109be 0x28b40718d7289bf 0x1ff40f4889b142e 0x22ac51182c7100e) (w 0x226444f8823114a 0xdf41b0800109be 0xf4423a895281c7 0x263c45a89f31272))) (q (q (w 0x38e07188651376 0x2ed2160c2c10475 0x1dfc5128a2d195a 0xcb4319842d0efa) (w 0xecc37f81cc858f 0x1c9450a87110762 0x1d7c3b284ef08a2 0xd641bc8bcd0cd6)) (q (w 0x1a3c28685290256 0xdf620c8384839b 0x14220e6c6850399 0x34a449b41d183a2) (w 0x284404d44759232 0x262c49b8ccd0c06 0x2414075409b9232 0x28b41128ccd1216))))) (q (q (q (q (w 0x201c3fe8a2514c6 0x8960008aef0ff6 0x24a401d832518c5 0x89447f89231066) (w 0x896000842d0136 0x137e48c8ccd126d 0x1a24577803b11fd 0x49c3c0809a89c3)) (q (w 0x24dc26f8c7b1422 0x89204dc0011232 0x201c50b842f03d2 0x26e000809b09c2) (w 0x2ada112c61b04a1 0x26dc19280eb026a 0xec07c829303d2 0xdc4db8a02826b))) (q (q (w 0x1c246228b0b120e 0x15f45048b6d0f02 0x137e07c877f1aca 0x421781350859) (w 0x419841359316 0x241448c81a30663 0x28020d1c90b105e 0x15f40f48325168e)) (q (w 0x300c217842d0ade 0x26dc4c5886109be 0xafc48944ed8002 0x318a0a1c1430212) (w 0x2c2c192842f03d2 0x219400082bf92be 0x3e401d898f1376 0x140620c8d2089df)))) (q (q (q (w 0x2f6a288c1fd1419 0x2c2c4a8451f8cfe 0x3e4000842f1892 0x11d623a89d68ac7) (w 0x16be1a88353123d 0x1ee22f0c3170845 0x158a30dc6910d26 0x27822b1c94b03fa)) (q (w 0x1e043fe89ab0d12 0x158c4ba8a111412 0x27822b1c03b0002 0x2782311c9310722) (w 0x260c4d88857057e 0x192e07c803b0002 0x2f6a32dcc65085d 0x34ac29b466b8002))) (q (q (w 0x48c5ef81848d4f 0xde41d582ff024e 0x1a3c5128717145a 0x198c32b868b0d1a) (w 0x10bc32d877d0efe 0x26dc4c589f30b02 0x6160f78001126e 0x195c33f865b1271)) (q (w 0x7bc00081850cd6 0xeae353853c830b 0x14f60d880c70545 0x2eb232dc0f319dd) (w 0x289451683790cc6 0x27ba353c77d0efe 0x27fc33a89e90bf2 0x38244f446bd8cea))))))) (q (q (q (q (q (q (w 0x3794374cdad0d9f 0x27aa35ec6750d7a 0x33e2382c9f30c12 0x37946d6470f8cea) (w 0x28bc352471193fe 0x27840fe8575085e 0x380a38bc0011afe 0x19c435e87170212)) (q (w 0x19c433a87050cea 0x42427689188213 0x1cac112846489db 0xdc36580110f22) (w 0x2db448385211622 0x298c36b8a15065a 0xd5c2be88070ffa 0x257c601868906aa))) (q (q (w 0x68c01d80f905b2 0x13b433c809b0bb6 0x428b814d0d2e 0x1a0c49c40118212) (w 0x8960fe866a8137 0x27cc4d1866d1499 0x31ec09083ab1a5e 0x27ca276c919126e)) (q (w 0x15454a467990fa 0x379470440558756 0x42400084ed00aa 0x278202ac0110cf2) (w 0x13dc49b43ab9356 0x1dfc5048ccd12ea 0x448c80550756 0x346c48d40558212)))) (q (q (q (w 0x261c4da82be89db 0x3e401d800110b6 0x13bc33687108d7b 0x154084801109da) (w 0x13b401d82250c96 0x46084801100aa 0x22418d82691001 0x1304591842d0432)) (q (w 0x23e44a886a717ca 0xb1c0e6812b0d0a 0x1a5c000893701c6 0x444eb88630b6a) (w 0x156459867513d2 0x20b4196809311f1 0x2eb440d8a17085a 0xff420c89510d1e))) (q (q (w 0x143455c88b300aa 0x19d44eb89e91afe 0x1a5c0088001029a 0x19d438b40559232) (w 0x15602a81430d2e 0x154049cafb1231 0x275c26f813480ab 0x38e02a80111316)) (q (w 0x192084c36108e9 0x7bc0ae842b0666 0x4546861b0dc2 0x5f42ae8b48826b) (w 0x17442b08a13024a 0x4d436083b30ba6 0x2df451b87810f7a 0x284457082e30f62))))) (q (q (q (q (w 0x358c24787510eb2 0x2544058897506a6 0x16d43588419188e 0x42433c80f90076) (w 0x218c430800100aa 0x1434071898b136e 0xa3a071c01113ae 0x106438481570242)) (q (w 0x27842b1878103fa 0xd8421380e30756 0x4402a810901f2 0x25fc19840558002) (w 0x248c19840e38022 0x10b462680e308a6 0x285c51681170dfe 0x1ff40f481f90f62))) (q (q (w 0x1a2433587fb100e 0x4463882250002 0x19c44ec40e380aa 0x2a0c48d41099222) (w 0x6141ad41259a4a 0x21944dd898f1272 0xd6c0f7866a826b 0x20bc485890511fe)) (q (w 0x38c08481350ce2 0x38e02a801118e2 0x24ba084c2f70859 0x15407180f90722) (w 0x24a415f41358022 0x4d469482931246 0x463880e301f2 0x37a2071c0550022)))) (q (q (q (w 0x15400889110cea 0x261c4da8330826b 0x68c344867510b6 0x142400d4143824a) (w 0x1d743b487c30902 0x1ef45cb89810f3a 0x1a243fe8a150a1a 0x17c00341858cfa)) (q (w 0x31346748185029e 0x7a43d88a2d022e 0x1a2433587fb0ffa 0x17e33e82250bf6) (w 0x236423c8b4311f5 0x22d42168617065a 0x29ec5f1414f8ce2 0x7bc46c8a17029e))) (q (q (w 0x1a243358617100e 0xdcc000814d0ce2 0x171c2838556829f 0x1ac42ce8c470b92) (w 0x246c4188517029a 0x19ac0f7889703c6 0x19f40a1805f029e 0x4402a80e3026a)) (q (w 0x50c02f814f1226 0x4409a867d044a 0xafa02fc0e300aa 0x442989ad12fe) (w 0x3e401d80550022 0x19439b413580be 0x24d4546861b0dc2 0x2aa42ee86110bc6)))))) (q (q (q (q (q (w 0x1ec451b81171622 0x50e3a8875915c2 0x28b408b8b1101d5 0x1ff40f487b1142a) (w 0x257c344866b0ff6 0x428b814d09de 0x2502075c0f90076 0x106420f84210892)) (q (w 0x25d41a98142822f 0x122c08b80b1198e 0x53435884191b5a 0x1a5c28682250a2e) (w 0xa4c075866d0d7a 0x38c01d80f9026a 0x4602a805f0022 0x27d202ac5eb0979))) (q (q (w 0x30b44d3405f8022 0x2e8c5c689db0c2a 0xcc446d868915d6 0x26fc43489f70c2e) (w 0x38e02f80111326 0x247401d80f9057d 0x402f80e30ce2 0x444c989bf10d2)) (q (w 0x6f406081b88003 0x9f420f838c8023 0x38e1278cc880bf 0x4ac4eb853f0a6d) (w 0x1f1a075c9cb0242 0x4d62178117944e 0x246205ac0b51431 0x45c4fc41438cee)))) (q (q (q (w 0x2f141258c98822f 0x246453c8116829f 0x407589cb0cee 0x45e49b89e111f2) (w 0x53e5e28241029d 0x272a0c2c00116d5 0x89600081a38cee 0xcac3fc8a39029d)) (q (w 0x29da134c3f907ee 0x1a346ab8a130af2 0x3a450e86cb194a 0x286466182410496) (w 0x1dfc5048a2d178a 0x53a147c1fd1982 0x10bc093877f1412 0xc74662826906f2))) (q (q (w 0xec1a8828f0656 0x24dc4f982251232 0x21844db898b11f2 0x364208bc11703fa) (w 0x8a435c414f8d1e 0xd9c0748ade84d3 0xa4e000871e851f 0x45a15fc24d1789)) (q (w 0x3d465541178526 0x28d450d81f907e6 0x298c5b2843313f2 0x203c40d82e3142e) (w 0xd4c319832d0d3a 0x218460c89510d1e 0x89448c898b136e 0xa3a163c8f913e6))))) (q (q (q (q (w 0x1a34652428f8fda 0xb1c08b43318f3a 0x45e00089cb0cde 0xb1e2cf858f1bad) (w 0x2e4a0c9c1930f41 0x27aa1adca110f02 0x28e451a43ab8ce6 0x326c45943fd9596)) (q (w 0x29e409a8a4103c6 0x44e580eb0a7e 0x33b4665829c81d7 0x7f460b8134853b) (w 0x114e0788a188857 0x268c2a08a790855 0x27a407589e10c16 0x272c1128919030a))) (q (q (w 0x1a6a075c9370002 0x11b20c2c59715fa 0x27a430589a300de 0x1e84046825f0ce6) (w 0xf4c57e83091142 0x44e588d7022e 0x1be1f783f112a2 0x329c65e8d931401)) (q (w 0x28443c088150866 0x1bc45980f11432 0x26dc430813507f2 0x1a7209ac9f31316) (w 0x1c94516877d1b42 0x25443af8a250d1e 0x278403781851af6 0x7bc0f481fd1166)))) (q (q (q (w 0x218408b813503c6 0x44e5898b136e 0x24644f983510256 0x24dc07589d7044a) (w 0x3d43da406f8526 0x8ac30f80d90ac2 0x28d450d8acb0d3a 0x282451683b10766)) (q (w 0x10bc3be877f05c6 0x171a075c3530d1e 0x3ac27b41358a7e 0x262c4db8861058a) (w 0x29e44f982251232 0x1a72075c11700de 0x20541d9842d1b3e 0x1d4450882e30f02))) (q (q (w 0xd4c3478a3507fa 0x144c11686f08527 0x1a741928cbd1932 0x1df44078a1b085a) (w 0xec3b682e31422 0xa4c07a83530d1e 0x6dc0448d1c8857 0x39c21583b302f2)) (q (w 0x275c34783530526 0x165c0c2813512a2 0x7e40fe88b313c2 0x3ac0f181ef03d2) (w 0x27cc112891914f2 0x26dc4318861022e 0x1bc00089cb1316 0x1be00089cb0cde)))))))) (q (q (q (q (q (q (w 0xf4c0468471008d 0x10545d4850081d7 0xfbc03441178832 0x44e688ef0d62) (w 0xc74216406980de 0x14c20c2c3f7026b 0x3272112c44d089e 0x2772147c28f0496)) (q (w 0x134416742938ce6 0x113e0e28dce8857 0xe2236c38f0709 0x2f22238c21f02ce) (w 0x11d634f86a50d1e 0x11e66748cc311e9 0x29f4200812b0449 0x1a7c263868b0d1e))) (q (q (w 0x19f435987750d4a 0x28b43fd87b10b62 0x1acc3e285c10ffa 0x262440386d7131a) (w 0x1f440fe85bd03a6 0x9e426c44bd900a 0xec5b786888983 0x14ac09787da898f)) (q (w 0x3cc63a44df8a5e 0x13de037888c89df 0x1012280c1f70865 0x10161e988e70576) (w 0x2802289c3531489 0x329c216842f03ce 0x1a942bc879c8a57 0xc9419a452f9986)))) (q (q (q (w 0x17ac63e4337866e 0x28545168bf28a63 0x38607083be8a83 0x13be28688b109dd) (w 0x258a07bc0f708b9 0x1a3c360445d9926 0x158e0198c988abb 0x27d2146c28d1665)) (q (w 0x19f448845b180de 0x4ac6a545c18076 0x178e2d783648bbb 0x340a30dc41b0d61) (w 0x329c6ca8a7d1402 0xfe4295464b992a 0x19ae3018d950c96 0xdec1bb81cf0265))) (q (q (w 0x10fc10e87988d37 0x15ec62046a7888e 0x14e609d85388d7b 0x28423f87330519) (w 0x32dc01580b70c9a 0x5640ab82330602 0x35ec1bd8c3506d2 0x28943d88a630dae)) (q (w 0xd4401d87a70f5e 0x1e72050c12b01f2 0xda66618083189a 0x11fe03b854310b9) (w 0x1e7c2ef855f0d81 0x2b2c674869d099e 0x1fec34783530076 0xd4c41d87fd145a))))) (q (q (q (q (w 0x51a2efc80714c6 0x3a468341479a16 0x1a7c629869c8dc3 0x1c460468d488e13) (w 0x1c5e1d98a570d39 0x2ec1488cd118f1 0xddc1d88b6505ee 0x1d9c1758da9085e)) (q (w 0xfc41ac867f142e 0x1a743288da88177 0x185c13b42918d1e 0x8bc30f875d0e5e) (w 0xecc1d8856105f6 0xddc148877d05c6 0x1a7c26783f106b2 0x19fc05d881b0d3a))) (q (q (w 0x2ec40342918d1e 0x26cc24a40bb8d1e 0x125238cc3990272 0x1cae1cc82791a3e) (w 0x2eca397cc7d13e1 0x1d4c23247338aee 0x1244093802d098a 0x2a7c2b585bd0e66)) (q (w 0x28543e8815d02ae 0x201c3fe88050dae 0x15dc33f80f30d12 0x201c50b866a805b) (w 0x3732248c7fd145a 0x28fc0e780b90056 0x7f40ab815d085e 0xd9c1aa836d0076)))) (q (q (q (w 0x5766508b368173 0x3432335c353076d 0x35d40dc473380d6 0x1d061d086a68e6f) (w 0x14423a9c189149d 0xccc66045118076 0x11041a287988ed7 0x15246214771888e)) (q (w 0x1dc1d082a48eeb 0x1e0e56f83688eef 0x3fc290803706d9 0x18c43138d8e806f) (w 0x7742b58ceb0356 0x1a243fe8a150aea 0x153c56441ab8076 0x15b40e98a7c8a43))) (q (q (w 0xc942148ba70b7e 0xfcc1398aca8853 0x97c584427387ea 0xd941fa815c8ad7) (w 0x285c531882d1a16 0x2fd450c45bf86a6 0x1e1e3318a0a8f0b 0x58a2d2c5810b49)) (q (w 0x28b43c147a787f2 0x1ff407f80ef14c6 0x1ed63448a0b100e 0x1e623c1cd0b0f05) (w 0xf343538441068e 0x8416147b98742 0x1f2e0738a188043 0x15e02c80570be9)))))) (q (q (q (q (q (w 0x13ca02cc7cb02d9 0x15bc18a44db89b6 0x13ce6408442862b 0x2a443580571a45) (w 0x2a62f582ec80af 0x1cba176c5eb090d 0x17cc39744878bea 0xa06140872e8bd7)) (q (w 0x1cba2f9c6490e5d 0x9ec39744838906 0x17be2f7872e84f7 0x1cba13fc27f0e5d) (w 0xa0c3974287850e 0x17d6567872e8507 0x1cba324caa10e5d 0x306c39747cb96b6))) (q (q (w 0xc6618c872e8fab 0x1cba3ebcb5f0e5d 0xa2439747db95a6 0x1fe6646872e8513) (w 0x1cba2f8c5f10e5d 0x17dc3974801914e 0x20965a9872e8bef 0x1cba414cd410e5d)) (q (w 0x30b43974831966a 0x20fe6e2872e906b 0x1cba0a2c1450e5d 0xa1439745d78bae) (w 0x326064872e850b 0x1cba421cb450e5d 0x3444397484b9752 0x217669e872e909b)))) (q (q (q (w 0x2ee2397cce10e5d 0x33f242fc6630cd2 0x217c1b587591422 0x1de242fc58101fa) (w 0x43c686730c12 0x12e425f880d0f46 0x367444c486380ae 0xfcc09a486b923e)) (q (w 0x285c505897d0ac6 0x201c53183650482 0x4d61a9803b0d12 0x2b2c16485611aad) (w 0x1ff4516868f0d3a 0x4d41958cf08ac7 0x15ec58f41358076 0x3f42c08c969143))) (q (q (w 0x229e2ba8b1e914b 0x1e62057c057015d 0x15c0d7479980ae 0x22c602b8ad8835f) (w 0x1b32185c0570615 0x15c57346cd80ae 0x23b602b8b2291a3 0x6c247bc057188d)) (q (w 0x15c0d241b180ae 0x1fce02b87f2834b 0x2afa25cc0570971 0x15c25f490b80ae) (w 0x1d3e02b874e897f 0x1f5a0cbc057032d 0x15c42c47d780ae 0x239e02b88e690b3))))) (q (q (q (q (w 0x1e2203cc05700f1 0x15c3ec478980ae 0x101e02b84068fb3 0x4a20b3c05702cd) (w 0x15c535412980ae 0xa7602b829c922f 0x369229ec0570a79 0x15c353493580ae)) (q (w 0x11602b80448d4f 0x10122cac0570b29 0x15c238440580ae 0x1d0602b874088e3) (w 0x1ee23b8c0570ee1 0x2bf40cc405780ae 0x1d3a0ccc01d057a 0x1dc63b886a70416))) (q (q (w 0xc1c0eb80cd015d 0x9fc05741d78882 0x16540518374860f 0xe6438c8d19092a) (w 0x1ee609e80ae86eb 0xa0461c49418026 0xe64425495f8732 0x20437286dc92d3)) (q (w 0xf343a0406380c6 0x1b963cc83be8103 0x27844f1866d1c05 0x264620c8b8a930b) (w 0x26861fa81e7085d 0x14e22a1c5431475 0x19cc4e245398906 0x260c42b87831357)))) (q (q (w 0x1f3a3c1c9851362 0xec5f047cf8742 0x2f141258782935b 0xec4d68b0711e6) (w 0x1e0e4f08e0313c2 0xa4a4d7c03b160d 0x1ed2149c9c50c12 0xda414947b58076)) (w 0x26bc3fe828f145a 0x26c44c188570d12 0x221c4c288f30076 0x29393c2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(3,544987237797502998),(4,7464758662494753738325969695277103),(8,8117414155484147122321),(9,55617007930405251917725829),(11,14631403653),(12,463042169349179571497212215443),(13,544987237797503046),(15,14631403667),(16,981896881436475563),(17,1008895386771816544),(22,2454419179369333545824239803932697),(23,6085386449600359341903236829511696),(27,12545173145333883379717),(28,1144037463540572278),(29,974901),(30,887310293004501125),(31,116561655931021),(34,108312969625746),(36,1067479020398903340),(41,905319193217540233),(42,16040444007),(43,9334921798840795529369),(44,762626680691143759082440548405),(46,1711436584052170797),(47,1148518522038853782),(48,343041848540524302536541294800240064397445),(49,188188647669256628425568886788),(50,9740205152083120300036),(52,77078319114303442866470937),(55,1148483880039546905),(60,869298094457823389),(64,9334921798841265365145),(65,1711436583582408749),(69,529870376669163829950157144080),(73,8322482228),(77,100063880446006),(80,844301404065503769207437991942),(83,103366643687583),(84,13423403111),(86,4612172439626294001684),(87,11678236816),(90,3209981195944173182996),(92,3568538506166380563050743315003877950123835398),(93,7646777942160270625346916821950470),(95,12986944727636202749969),(100,69217755442460957411967078),(106,828759099801927717),(107,435579043897361967706576557386363226660870),(112,855787295843983507),(113,119989614136321549866778630),(117,41875002483513201614377615823303934085),(123,12544200348022356516869),(131,959355791340642424),(132,1441187619047596071),(139,1148520721666203817),(142,7822230220408129495172),(146,8322318388),(148,66497819985342022083092628),(152,10256632915856673923090),(153,10256777031044749778962),(154,2454364700637655006732983386447878),(159,65289927187891973579284616),(161,14295171124),(162,824251650810232934),(163,4237560836368202573109454476705966270445568004),(164,982944340424173133789904551940),(165,963870386419851410),(167,208915598368813),(168,1540295950055694343),(169,4612172460518357049369),(174,3568251274284576785656348202509811981467402246),(175,3501383072076922303766703468608220092350824471),(176,455614226734465448600736432248),(177,237708969987889299084955287558),(179,106114550341785),(194,1441187618577834029),(201,6899811954128583688312),(203,986391133604241540),(204,981888085410554019),(205,465521675725584822268471689356),(209,12147687508),(210,435807185773673309542933856309),(212,8154023897059201384501),(213,20771641845887412539263209348584865798),(214,123156577591392),(215,842273747243344016),(216,12819243169),(217,17047527508),(228,815244452360765560),(229,3136315816840481808389),(230,309514027251132128707582812185),(232,1576312652513886231),(235,58337681405931764204232855),(236,563016479579480093),(237,234970917046957106232311787439121556788302328103043078),(238,1531274456545533971),(240,1148524020133863577),(250,1585320401322614801),(256,713079154663467799570886598672),(262,1711436584387780667),(274,1540295949585768470),(281,1261042532360593428),(282,828759099802149000),(283,100065961246871),(284,2398342471099462352913),(308,2028404381750012643538557139468292),(312,1582191373794258791636246970105860),(313,517249969057436205706030699464956550709254),(314,89462908966927663184003080),(315,10847144907794660253730),(317,92919941062758),(319,96218610196582),(320,100616656707686),(321,96218475946086),(322,57430765657753015930519654),(323,100617059360870),(324,7933005275287042408550),(326,10847144907794593128457),(327,119997251088368066158075910),(328,51510120437478266527277065374001455110),(329,1008900884732313653),(330,9298154421375527026716),(332,65288230010875998232559764),(334,6789181034780524052638),(340,6789194545578265084037),(344,729669461565677688),(345,455610901745681106005344190584),(346,29319845709415373246562324),(351,1387164214258737197),(352,6862972516324257071267),(355,1008927826861334624),(356,13909408013969573388314),(362,37783433413511580186583125),(364,544982287713189913),(365,58337054131054968615149713),(366,71636086715060426458071173),(367,123616244075262640916799494),(368,2548021),(369,3383611),(370,36874525160252848241590292),(373,3547451),(374,14362927207),(383,208915598581837),(387,761200156850913382),(388,855787295844049043),(389,131403519107230),(390,11544125607),(394,1531292598890307604),(396,71938096822548198619160678),(400,1441187618846269481),(401,545000430460149777),(408,980563363679048020811141709890),(410,1947304454500553425822304321011718),(411,1947304460243541378314050268758022),(412,1582186420220897410657437207363590),(420,105564995944616),(421,797232803100295327),(423,544986138285875268),(429,169878908936224),(431,309054435489316316998789229652241035658715513474826244),(436,119697676230340995455664173),(439,4464643543924417740825),(442,5172479970607750160716800273358996),(446,1148520721666203814),(449,57430765657765662059315344),(456,66524144902164),(468,66526292648015),(469,138552760303716),(477,46850487745575044143079474),(510,563000534916046868),(511,140203706032315),(513,869297544769233062),(514,7121285480700766822554),(515,869297544769118365),(517,4612235504314728464413),(522,842274297670394025),(523,563016481794523195),(530,12618104419006816624659),(532,32154429962150614410570350951713200989696310771718),(533,90673421386694209130831914),(540,729669461565677652),(548,66524413337620),(551,1261042532360593416),(553,1387138925356883993),(554,109412279795844),(556,1697925786982162517),(558,6896549161611433551316247430733849),(561,11953868503918762827780),(562,11953940561512800755716),(565,1387155418165714973),(566,869299193969549478),(568,9371729704300569567350),(569,125907840114821),(570,14020552419000424833116),(571,1026937276964864197),(572,1711493214270103659),(573,68916741666347340694356100),(575,7933059328928938008729),(576,179227241021511),(577,118210990497894),(578,14362935495),(579,13288915046),(580,17047609518),(583,3394583760614820585492),(584,933444571431029033247564865542),(585,65288783381671362860032133),(586,1148518521636069520),(589,12913148740845991256094),(602,14942340130748496445506),(603,7010586994713040208025),(604,112710814679172),(606,513166580958621092431371072901723399069712),(607,120407396073604),(608,55617339989819574940057736),(609,4612235516959917588512),(611,66524010659876),(618,12147687524),(619,11275272265),(620,55616971036922052972101768),(621,114912388055181),(622,119860458881048),(623,56826890396706565444829101048679743504),(624,206720401309817),(626,6789181034780523896965),(627,53171067135856878937199985573459329030),(628,14124386227962115924295612256487645190),(629,544986138151395357),(630,98964368990260),(631,3579060210200169652249),(632,1648378493627318318),(633,477902286077384006811490975896),(634,774708206148550700),(635,1148501475916783656),(639,175928370536465),(640,1441205211434975261),(644,1576312652513886238),(645,123159329734800),(648,4464548950739251470361),(649,1387164214527172653),(650,8449514104402369257605),(653,170161456580996710507124760424439295016981),(655,544971293200932896),(656,8449568162993812086937),(659,8117540287063193264261),(661,63144820480365259176496424994962907142),(662,986392784549552285),(663,8032775075258835173467764929609773),(664,2089063),(668,7969961824273598406758),(669,125358956970084),(670,7047484991408358826129),(672,1878069770264944660),(673,7933059319583089041556),(686,124826203092707527279206450),(689,1010273017927406318603567800365),(693,56826413392396192471679109),(703,12544240880419607257117),(707,17047396473),(708,17047519353),(713,2080869),(714,95668317429913),(722,15385147554159988547604),(723,1825580282690812405835944039596036),(724,119997251088368065889599494),(725,2150175607069896720337866078683142),(726,76472122102460217629507729),(727,102266795630643),(728,65975060070425),(729,15053020601789300105250),(735,71946432876063509000209796167396302854),(736,117659824758903),(738,13422755881),(746,255045572327589054522597621764),(747,7933005282983690838118),(748,8449514108801221181593),(750,3210012722242485723161),(751,513166580552970420246133254268392478834713),(752,8818408463377465000094),(753,1387210952025743396),(757,15973269606),(759,131404995551334),(760,130856313757798),(761,140203772993638),(762,972895730502123622),(763,1071974922304405606),(768,13422755943),(769,175926222970927),(781,17114292399),(785,1008906378532003860),(795,14020088513049668526157),(801,14499438098204019703812),(803,109961364316184),(804,118210990227558),(805,63144820480365258807557029473636556806),(806,193140408490553001469529890820),(807,1711436585126076501),(812,9297888682611179692156),(813,12544348967910376710169),(814,815240603264786552),(821,11585104749883287748634),(828,8322482276),(832,64079451742694310860136532),(833,139100435546166),(835,8449437548707067486344),(842,15053101678127867445306),(845,6288235307460345269194200354848786),(848,125356406153268),(851,7121289991998519247001),(857,14794640053176776130566),(858,4464526443736230821913),(860,2028404381750012634529708617285636),(861,14352044320389790793794),(862,1711436584387452957),(863,1582191373794443236556237485244420),(864,15237560108916392214578),(865,14794586003383372529668),(866,14794766178158820032578),(867,14610172612439680614406),(868,17114341563),(869,15089733908562725355524),(870,855784545856987280),(871,15302459512),(872,11400650838089163898900),(873,824251651682672790),(874,3449173),(875,3547417),(876,15237708729900702588978),(879,3252489),(880,169328347652115),(881,175938973737005),(882,869298094726135952),(884,1867976),(885,14351918195407746891782),(886,14462598659850004201478),(887,15385134061506068627506),(888,15532708014095745040434),(889,51177326554227825285614408649511403526),(890,15089787958356128956422),(892,3252501),(894,3252503),(895,1540348728224423943),(896,3416421),(897,3350807),(898,16913301628),(900,1010273924621969205002758537261),(901,3136185210800812793864),(902,3481969),(903,12147687527),(904,66498779238551853317988485),(906,3350811),(907,37783433354933995416469530),(908,77075773269958246540673171),(909,3547421),(910,1031417234474549368),(911,16979525716),(914,3416379),(916,3252517),(917,77075773301490041740353689),(918,3186983),(919,56523960567554251311480934),(920,3252519),(921,8449437544858776707205),(923,64382236590912980722548883),(924,3547433),(925,3186987),(926,3219755),(928,7121289991997982318745),(930,3350827),(931,3416365),(933,3481901),(934,3547437),(935,106114751766686),(937,1139515171880034461),(938,3187007),(941,3219781),(942,14499618272979467206722),(944,3449143),(947,3547447),(948,3252551),(949,1441205211434917913),(951,76472638606797828695203973),(952,7121289991998519222425),(953,139648849559684),(954,64987179224166896868991112),(955,7416460409127688241305),(956,1026909785281298532),(957,119860458913820),(961,1008900880973881397),(962,4612100396326041591828),(963,67628085714964),(964,97318457319579),(966,954852191243370580),(967,3252549),(970,810737003167514676),(972,106115691405456),(973,819744202422255670),(974,14610298737421724516418),(975,2150173130585465956269840052797468),(976,89070240825464),(977,729666712316706840),(979,15952378985548133978257422431836897286),(980,1134996176338190460),(981,62870636635070971071570060),(982,207266331271260),(984,3383639),(986,2535600807638517521173016471773190),(988,824254399589310608),(989,116561655308372),(990,1531270608053706772),(992,119860996178004),(995,1396149973036736534),(996,71333523232275341860118673),(997,108863933456486),(999,7416460409127688257689),(1000,3514721),(1001,119697676230353639839383581),(1002,140199477977190),(1003,869295343665283174),(1004,106114751733918),(1005,6752269529484943753318),(1006,3481957),(1008,14647165196274395291652),(1012,124826092412248034099478578),(1013,1148521271623344298),(1014,14647012061241271173124),(1015,279253417023684628),(1016,58337681405925716353351833),(1017,7121285486199130292377),(1018,4612127416274806808612),(1019,51511966255614090670908775577913057330),(1020,855784545454309478),(1023,50780861876043571369492520),(1024,8449369985366539518054),(1028,117659959255191),(1029,11474406286437630132246),(1030,14631403640),(1032,119997251088368065889673222),(1033,1139532214243139642),(1038,1441187619047579689),(1040,2150098839976533167854894152990724),(1042,968384433085423718),(1044,842268249416818790),(1046,175926223028265),(1048,118210990096486),(1050,968384433085554790),(1051,65289410679062857581273236),(1053,1387155418031472665),(1055,69217792367483099657945190),(1056,16979525684),(1057,6494033129600969670758),(1059,8744788135111843749940),(1060,10256772556582583205911),(1061,855785096552456294),(1062,824258248953741414),(1064,8117414157133615890445),(1066,25691703047370651400871958),(1068,9408708773487171707040),(1070,855784545856962662),(1071,4612172453919945162781),(1073,729666712316706881),(1075,1703885825068828578299368362262532),(1077,6715348961458999623708),(1086,16979525732),(1088,93393098625440303915671572),(1093,2531773935528423506101384423571959977234200415936241074182),(1104,4612231018860734324765),(1105,12544222867120810532893),(1106,4612077878327770497053),(1107,4612231018860734324821),(1109,206718655995932),(1112,846779545088639120),(1122,9335119974267702583350),(1123,109962438058024),(1125,119860459012136),(1128,140200686117008),(1130,1441187617906696224),(1139,106114550341789),(1140,6789181034780389679240),(1141,2150187987981889525463080228667396),(1142,140200551866512),(1144,68916741666347340694593672),(1147,140200551833744),(1155,153933305774087),(1157,7969898752437868626052),(1158,56826413320329801267052684),(1163,69218973071709751813152921),(1170,27404360062709763976092039114932252269254893764612),(1173,2398315447853504561184),(1178,3914933431841384533235083862605877),(1184,455617249233495442757501714565),(1185,106115691372688),(1186,7121289990348245041297),(1191,11621998270469320097842),(1196,125358553636948),(1198,12953510008),(1199,7416415369282788204646),(1204,855784545856987238),(1209,4612231018859996028987),(1210,1387155418434150425),(1211,1860053724232704050),(1212,6936804533563640979589),(1214,1441187618846138393),(1216,186922681524244),(1218,15033401440),(1220,193520556695584),(1222,153933775577095),(1224,9408807854328375484569),(1226,103374594981762692249214998),(1228,114860497212369227651653652),(1232,1441187618846138397),(1237,125909114552404),(1238,25569468469),(1244,1387141124380139545),(1246,138553096503420),(1248,6789217065776431997081),(1252,46733808017427),(1258,1139541012483776632),(1263,3088737),(1267,8264871014483444801632),(1276,175926223028269),(1277,1441187618846335021),(1278,55617340003333672759754888),(1280,63140865323836744350787136037151031302),(1283,819754096349077556),(1284,3416373),(1285,66524010659860),(1286,545000430460313632),(1287,208915598770235),(1288,3449141),(1289,2150158270771006118228631549427716),(1290,3416405),(1291,3547457),(1292,169328482099220),(1293,169328750534692),(1294,14647012050793696116740),(1295,7969822202789545296020),(1298,3383607),(1299,2629943),(1300,7121298999747328475305),(1301,3088695),(1302,3416445),(1306,169328750534676),(1307,3514709),(1309,7969961814929762885780),(1310,37783433354950488090910740),(1311,545000430460338208),(1312,2398355982999265452057),(1313,8707705475438841536675),(1315,1387137825644060713),(1317,12618117933655130808342),(1320,1387141124380270633),(1322,2793781),(1324,37783433399989785114329138),(1325,17114341559),(1328,3210116305033915211784),(1329,3547445),(1330,1148524020201087126),(1331,50583239565331),(1332,3449209),(1334,855784546662293651),(1335,119860459159610),(1338,29319845655362831131189280),(1339,4612172457769041264672),(1340,2089023),(1342,2150158270771006118235229424582662),(1343,292170473846215003929512673288),(1344,18740379584583234373206036),(1345,138550612820068),(1346,977391630326628438),(1347,833265447134494760),(1348,8265100700813488201824),(1349,8412440461270913384512),(1351,833258850064728128),(1352,977391630326628436),(1353,833258850064728116),(1355,64382716314343088936083592),(1356,3726535070953660391469),(1357,8449401514412490408072),(1358,7121258459103539544200),(1361,14020088513050138288157),(1362,1711436585125978141),(1363,55616491376532992417751176),(1364,1531271707766587412),(1365,1697910392007295008),(1366,37783433354926297895436300),(1367,6789226074625692475528),(1368,6085386431465328322524682710548484),(1369,828762948092846230),(1370,828762947555868816),(1371,119686534126683053747281926),(1373,1396149973036736550),(1374,14295203960),(1376,139099496022056),(1377,1387138925356941332),(1378,1062975419631042693),(1381,208915598639163),(1382,1711436583582261277),(1384,88521357598816),(1386,1932097572764876880),(1387,14647102120587623063570),(1389,1535756613347213332),(1390,8449437544859045273736),(1391,983017480915911197966488092676),(1392,3726625153941189836805),(1394,12987070831176964505632),(1396,1396215947962236935),(1397,25233924183),(1398,186923151433795),(1399,25233924151),(1401,6085460710890110692861538700902412),(1402,1711436584656273453),(1403,1148521271623278762),(1404,1148520721666203798),(1406,102815948365981),(1407,193520556802127),(1408,869298094726308013),(1409,7121298999747529793705),(1410,27918278774),(1411,20737630326),(1412,56826413392396192471875724),(1414,8264956585624875040796),(1415,6899911046515465175184),(1416,1531340431739609141),(1417,68915450200581002192322588),(1418,124826092412234286781210659),(1419,8412539553111730233465),(1421,1441187617638129681),(1422,1535759912083423252),(1427,1387141124380196884),(1428,7010605009111549714582),(1430,846779546565206189),(1432,11585104753182225391642),(1436,208915598639155),(1437,855787295844180131),(1438,3726656680787848871941),(1439,37782326356633139330547744),(1440,1076461477756739720),(1446,169882936098924),(1447,250093812170447533423001124868),(1450,14351864145614343290884),(1451,8782533445845597685855752194072582),(1452,4612140932570844381229),(1454,1703885825068828578298268649308164),(1456,117108458160156),(1457,954846687443263509),(1458,96725650673923516201844767),(1459,193137688850243785514731831302),(1460,34714232175998011382568290275386300969195655241734),(1462,1387155418031357977),(1464,11053687824636147982928570847921830126394315784198),(1465,208915598770275),(1466,1396180759362289671),(1467,4612172442925231693872),(1468,562985691509088301),(1469,968375087236694169),(1470,3514649),(1471,119859250946199),(1472,12483649703),(1473,1585320401322631191),(1474,855785096552456355),(1475,12544168821175362166809),(1477,968378385771602073),(1479,14499591243684718878724),(1480,968378385771700377),(1482,102762421346442267177754644),(1484,102762421346442267177951261),(1485,119997251088368065553940484),(1486,84628386469267435451236372),(1487,972895730301067417),(1488,1441187619047448601),(1491,1585320401322975264),(1493,102266461061291),(1494,208915598884965),(1496,15384998935372285378580),(1498,11437373172956055093273),(1499,12544240884268099280916),(1500,37783433354950489835978772),(1501,792726454291169289),(1502,309521886043776930732528926745),(1503,1715922041267961924),(1504,517249968732870609721648218416342255255558),(1506,169328482099236),(1507,1531291499445788692),(1509,94569275269164),(1511,1603406818917769252),(1514,292180146544188121310654791688),(1515,11068816619138860818468),(1516,4612235510914080219156),(1518,139651399491685),(1521,9297974253752610160668),(1523,17047724132),(1524,55616823422429918951276689),(1525,17047027833),(1526,11437512780696078565398),(1531,2398355982999265525792),(1532,15053020595190753755202),(1533,869294245496037524),(1534,125908309475412),(1535,1711436584387567645),(1536,4464503914742642090009),(1537,563000536660877337),(1539,9334921800491069710505),(1540,66497856833785376866992273),(1541,4612217496515839189062),(1542,7416419876731041923217),(1543,66497856896837421186056339),(1544,842268249215500451),(1546,8412670144302153113621),(1548,17114292407),(1550,169882935853115),(1552,4612235516959112183844),(1554,563017031751745628),(1555,12544200348019940556805),(1556,4612235513110821486633),(1557,126035018231848915955916835),(1559,102262634897459),(1560,4612231004563391750185),(1561,824258248752439446),(1562,12618104419007823659030),(1564,7416419872882549883033),(1565,169334790332466),(1566,1878069770264944708),(1567,1697925785170124868),(1568,208915598639149),(1570,1878047778421514265),(1573,815242252062228520),(1574,208915598630997),(1575,815246651652546713),(1576,7822230225905956069522),(1578,1531274456680013844),(1579,118761685459091),(1580,1062975419295572137),(1581,65288783422205408773832849),(1582,20871848054),(1583,105564391546944),(1584,11437661434118532382758),(1587,3456776133339972999802994985281808532812906500),(1588,1441205211435089951),(1589,1441205211435032607),(1590,1135009372893569078),(1591,76774906955189633609343124),(1593,1062975420973555876),(1597,3136225745947647483926),(1599,846786653761938947593807863830),(1601,4464404833901908041753),(1602,53171067177950769392573696896862978054),(1604,4381530368342877992108847482986632),(1605,1582216129874555527191914881269764),(1607,10256632915856673923093),(1609,102763306790158905553362969),(1610,25502392427),(1612,419240837358325359305714266051415610802180),(1614,119997251088368065554096134),(1615,1711436585126076507),(1616,1441205211434917905),(1617,435579043897361967706576557386363226685446),(1618,980563363679120083354257047618),(1619,208915598630941),(1620,208915598680155),(1623,66498963701488990584733843),(1625,1391679362986172466),(1628,130869429954477903000576008),(1629,1765463836863447070),(1630,2535571098588731946571302363709446),(1631,563003285439946777),(1632,1441205211434975257),(1633,208915598762029),(1639,30528587061584316315639828),(1641,7969822189595405746312),(1642,65288746528717261757423752),(1644,792726454156722215),(1645,4462595630550157960326613365309560),(1646,175926222757905),(1647,544988886930464797),(1649,4612231007312170688537),(1651,64382716314359581811826824),(1652,208915598762085),(1653,15385147566806989971476),(1654,828755251310133393),(1658,7416406365932159795353),(1659,12618253054838091456582),(1660,15301804135),(1661,7121289991998519304368),(1663,973123632967559884220785664006),(1664,954868685662224433),(1666,11275280391),(1668,4612235504316674449428),(1669,169330495365139),(1671,8449514110450958409861),(1673,8449545644995675234437),(1674,6789194547778630516869),(1675,828757450534559877),(1676,1148519072331587753),(1683,2398342472200383283220),(1684,3210116308882340356121),(1686,93696104699460626340290579),(1688,1657385143259897873),(1689,8032626513990533241755717719015430),(1691,4381530368342878032642343640907921),(1692,169882935984220),(1695,3579060210200035606557),(1697,1441256888481456169),(1698,869299193969320086),(1699,119988322805682997972582406),(1701,2287643992258494275606),(1702,1711436585126076493),(1703,1711436584656314445),(1704,119997251088368065889640454),(1705,986392784616775837),(1707,123315045777652445849600045),(1708,37782658519623655907237908),(1709,90673532134729138473115660),(1710,309515538777341526818572050452),(1712,990912326759809175),(1714,1878069770264682516),(1715,208915598860396),(1716,15302459433),(1719,238048227270692),(1720,118210789040281),(1722,121510330343571),(1724,1387137825308483604),(1725,11437373172956055117849),(1726,6752269531133741400184),(1727,138553766903917),(1728,15301640233),(1729,64382863906313925882445964),(1730,1867817),(1731,125355600846948),(1732,684613119762669589),(1733,1387155418031431685),(1734,828762947891437715),(1737,1711436585125912605),(1738,208915598516253),(1739,983017481616946023962465419270),(1741,208915598680141),(1747,123615100264523036400721926),(1748,1441187618846335024),(1749,102762421292397422382063641),(1750,15302459513),(1751,118211795820742),(1757,1012654901366972714194714017796),(1758,941353488532947089),(1763,1148520721598955670),(1770,17047396452),(1772,517249968732870609721648164368748143329286),(1773,14295171172),(1775,139103053258872),(1776,139103052955676),(1777,15302197368),(1783,15368945784),(1793,125359358943328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b2479c5ff13c1 0x26ce0a089af828a 0xa4c3c189af1261 0x12124d7c8f313c2) (w 0x27743e580c900ee 0x4e40d689b30c12 0x1e0c49888f3135e 0x380a149c9e10526)) (q (w 0xa4c48989e10cea 0x1e0e10e87d68527 0x172479c0710549 0xf1c35349af8b06) (w 0x278e10e8c5a9367 0x244a2aec3590ab9 0x9ec61c49ef8cea 0x27fe241853493e3))) (q (q (w 0x278470180011355 0xe961d282a49407 0x177e40385df1add 0x2054502cbad1309) (w 0x244c4ee8a1b1422 0xa4c11e825d04c2 0x28864c2894b0d1e 0xd9c1b280ed01c5)) (q (w 0x27be01d89ee9447 0x2ec03b87db1261 0x17fc30a8689133a 0x215c50289dd13de) (w 0x1a3c50188871362 0x26144f08a211296 0x24c40a0884c933b 0x19f433f891313a2)))) (q (q (q (w 0x1a24426c03b0cf6 0x26724f7ca03110e 0x27844f787fd145a 0x27be0388494933b) (w 0x1c5c26181c1066d 0x2be20e0c68f16ee 0x28161cc84c38272 0x27743d6c7ad0d11)) (q (w 0x22b433a884d0b02 0x19dc62789e1138a 0x261450188870526 0x1845848594909b) (w 0xc24011806b011a 0xf4c4f38c0911da 0x2a942b488ad15fa 0xa4c4c286970d4a))) (q (q (w 0x30ac1284061938a 0x28645e280ff0a32 0x1a64094893106a2 0xec4c282c50ad2) (w 0x279e1498afd13ce 0x28861a7845718b1 0x274434d89911261 0xd9450982291442)) (q (w 0xa4c6b28b3901fe 0x280c4438039133a 0x277437e803b084e 0x313417f879d0c12) (w 0x342c4d88a2d192a 0x260c4c2884d1226 0x279c456499190ae 0x18431289910b02))))) (q (q (q (q (w 0x1ca430489dd04c2 0x325462682ff0f3a 0x1ff45128a63145a 0x260c34487fb100e) (w 0x267414582931362 0x280c4438039130a 0x2134489803b084e 0x45a030c9e1138a)) (q (w 0x1a2424889310732 0x260c42b88ad13c2 0xe44c2899d1362 0xec2138a03110e) (w 0x6e201cc84d1226 0x35d4008c0111162 0xf4c57e8023031a 0xd0c05741178526))) (q (q (w 0x234075890d1612 0xf4c08b825f00d6 0x267403080390222 0x261434b8a03110e) (w 0x15a41dd40398526 0xd4c34781bf036a 0x22446889e480c3 0xa4c1ef8061022f)) (q (w 0xb9a030c98507de 0x39c0304117822e 0xec43b68a11146a 0x239c223839b1226) (w 0x1a3c1a082a7061e 0x1e44988359130a 0xe44b2829307be 0xd0408b406187de)))) (q (q (q (w 0xe44b2829307be 0x984701406180c2 0x1864f0829300c2 0x27844f285ff0fa9) (w 0xd04030844311ce 0xa4c01c896507be 0x45e0c6873680c3 0x45c01182c70e21)) (q (w 0xd040d289c51512 0xa4c57e896507be 0x15ac0114117930a 0x239c202818d034e) (w 0x8e1498afd07be 0x69e1498b0d17f5 0x69c489811713c1 0x1844a58afd0046))) (q (q (w 0xa4c01c8965033a 0x221c07886228047 0xd043a08023115a 0xe44b282930792) (w 0x10fc20489e480c3 0xe541a08cfa822f 0xe44b282930792 0xe6c08b406180c2)) (q (w 0xd041e480611226 0xe601c89650526 0x28a2030ca631371 0x26aa08bc34107b2) (w 0x19d448983530816 0x22b401c894b0d1e 0x278470189850046 0xd0c19d80ae8047)))))) (q (q (q (q (q (w 0xec05d86888073 0x278401181ac834f 0x351c07f8b9a8047 0xbfc6ec41ad8b52) (w 0x28b46858bc5189a 0x11f424342939412 0xc3e1e48770858f 0x3d436f8065089d)) (q (w 0x2e419884291402 0x1ff45168a3f06de 0x1f444c486d7131a 0x15b42bc81fd100a) (w 0x1a244038a1709fe 0xcc12843bb8076 0x26fa202ca1906ca 0x4ac299440b8a62))) (q (q (w 0x113e30a89b68853 0x14c64db86091369 0x277c57f45338cda 0x138c639456b8d12) (w 0x152e2a580228b53 0x8a10dc21b0045 0x1674011454d8a9a 0x86610c80228b3b)) (q (w 0x8a10ac2150045 0x140c01145978b2e 0x16662cc80228a07 0x8a2cdc59b0045) (w 0x141401145078a0e 0x15462a880228a0b 0x8a2a2c5450045 0x14fc01145478a8e)))) (q (q (q (w 0x88611080228a7f 0x8a2c5c58b0045 0x83c011458d8b1a 0x8261048022841f) (w 0x8a111c2230045 0x1734011421f843e 0x170e2e180228b9b 0x8a2e3c5c70045)) (q (w 0x172c01145c98b92 0x142e2da850a8047 0x15522d1c5b50b45 0x16d42ac45558b6a) (w 0x154e2da85528ab3 0x14e2238c0a508e1 0xe844f145398a92 0x172e3478c288b6b))) (q (q (w 0x1c5a311c4271269 0xbe400446df8d1e 0x137e34284de8013 0x1732016c1f10059) (w 0x1aaa38bc5510442 0xc5c02a47378b32 0x171c06785c28e83 0x21362418dae8ee3)) (q (w 0x15aa298c6730a61 0x26a429989bb0aea 0x26da299c9b70a62 0xea629889a90752) (w 0x26da298c5450a69 0x14cc29845358c2e 0x120c41a89290cfe 0x27404b83a90116))))) (q (q (q (q (w 0x12b425584a5013e 0x22e29a88c9136e 0x22e045844f132d 0x22a04bc4830a61) (w 0x88c011408b8816 0x4471409d8a0e 0x2ac1a5409f90e2 0x251c07e889a8697)) (q (w 0x351409c82848753 0xdb41a983a8850b 0x36244e543a986ca 0x113e045864c8817) (w 0x1afa252c08b16cd 0x22c2ea44ab8116 0x14c604587d2895b 0x1b1a299c08b1979))) (q (q (w 0x22c3ce45358116 0x175604586ea8ad7 0x1aca326c08b0dd9 0x22c37a46b38116) (w 0x1b1e0458bf88d7f 0x1b12375c08b0eb9 0x22c35d46c58116 0x12d604584b48d77)) (q (w 0x1e7a376c08b1249 0x22c1af46f58116 0x1d760458a7c86bf 0x328a0afc08b02bd) (w 0x22c645479d8116 0x1f4e0458c988f3f 0x3292138c08b04e1 0x22c50048578116)))) (q (q (q (w 0x76e04581da910f 0xce2456c08b1a65 0x22c19a43398116 0x222e045888a866b) (w 0x2d3a16fc08b05bd 0x22c27348b18116 0x23260458b6889cf 0x2f0206bc08b01ad)) (q (w 0x22c5b848e78116 0x1bce04586f29227 0x2ada492c08b1909 0x22c5ab49298116) (w 0x24d60458a129263 0x14aa4a5c08b1aad 0x22c325452b8116 0xda604583688c97))) (q (q (w 0x28219bc08b066d 0x22c29740a18116 0x51e04581468a5f 0x57205cc08b0171) (w 0x22c139415d8116 0x4d6045813484e7 0x2ea2b1c08b0ac5 0x22c0d540bb8116)) (q (w 0xa4604582908357 0x12422dfc08b0b7d 0x22c38444918116 0x1ed604587b48e13) (w 0x7022efc08b0bbd 0x22c0d341c18116 0xa4e0458292834f 0x30ca045c08b0661))))))) (q (q (q (q (q (q (w 0x287429a43318272 0x19f45838a1a92cb 0x26163c7856a9307 0x33dc1c4446388c6) (w 0x15440a085f48713 0x460c880108beb 0x6e40df818d0d01 0x31c057468195fa)) (q (w 0x20545b985e69313 0x2f143ab8a110fba 0x264603a829e931b 0x2ba4cbc68f1479) (w 0x170a4cec20f0446 0x12ec32045c38a8a 0x190602a86ac8977 0x26a633f80bb0d11))) (q (q (w 0x1ac24d5c3f518d1 0x83c3ec49b191ee 0x26d61cd843f0882 0x10fc22080a70fb1) (w 0x25644e549b78736 0x23ce47980ae92b3 0xef2034c28b00d1 0x252c6a649bb8f32)) (q (w 0x271633a8958937f 0x1e3210cc219015d 0x4e406449d188de 0xcc50e40c9828a) (w 0x1b8417a822b1252 0x10b42178a1b146a 0xb8c50b8a630762 0x5161a987fb100e)))) (q (q (q (w 0x271a4eec03b0d11 0x2ff4192892901c6 0x514347842d085e 0x286c50b884f12f6) (w 0x243c4038a630dc2 0x243c4ee8a79138a 0x69c5fe49df938a 0x271c03b80c9125a)) (q (w 0x213c30a86091336 0x271448789df1106 0x277e30b88cc938b 0x251c2ff89cf138a) (w 0x27861fb842c938b 0x27b24f1cd0b1b2d 0x279633a85938b26 0x2ad228fc3f10a3d))) (q (q (w 0x11c63ba814108e2 0x2f1a3bac03b17d9 0x3e45de866315b6 0xa0420149e78aea) (w 0x2f42dd4403872a 0x1dc2a78176817b 0x2f605e85bc9403 0x59a25fc27b097d)) (q (w 0x123456a4a03867e 0x1a2400d834f100a 0x284e0958006891b 0x171a41bc551106d) (w 0x4843ba4a218a9a 0x28be13d86489453 0x106c20e82110031 0xf4c081830911da))))) (q (q (q (q (w 0xcac18e85349463 0x173628385cc863b 0x8e10f85070045 0x22b2519c5071b59) (w 0x26ac1208a1d063a 0x278c1b44a399436 0x1ff453189e3945a 0xbb40644a3d900e)) (q (w 0x1dc23f8521148b 0x87c56880ae88ff 0x292611984a48a43 0x27ac4a6814f11e9) (w 0x29424485ea949b 0xa044b4840f0fae 0x293e2c085408913 0x27d2529c1071395))) (q (q (w 0x12242ff81e183c2 0x1dc2a881748913 0x297654289a294af 0x345252fc27d015d) (w 0x9541504a6b80d6 0xcec4fe4a7184f2 0x27f65d5823a8677 0x29ce1aa80370d71)) (q (w 0x29ee68780d11a25 0x12143e585ff13ad 0x25061cc894094fb 0x275c03b85ff0191) (w 0x18244eb4a7d94fa 0x2e7a53eca7d13a6 0x2a361408a898152 0x5d254acb8b14f9)))) (q (q (q (w 0x2a2254fc071043e 0xa0454f8ab514ae 0x5041cc854716f6 0x2a345bd4a8994fa) (w 0x5041cc817500ee 0x6c41544a8d94fa 0x2a3451d8169152a 0x11520b4ca7d0732)) (q (w 0xe640a08ab318ae 0x29f45cf816914fa 0xaa66b88a7c82d3 0xaa4054828116f5) (w 0xe6453e81690a92 0xebc33183b48153 0x9f4320416985ea 0xaa6369891d0502))) (q (q (w 0xbd6333865f0765 0x1d721d7cbbf0419 0x1f2a1dac17f02f6 0x14a424289090c0a) (w 0x29ec52f82a088ab 0x1a1c176879504ce 0xe6422a80770192 0x4f409c80a90a52)) (q (w 0x99e15489190d42 0x32ea154c6151231 0x141c25144558dd6 0x1de42fd87a08ccf) (w 0x4e405184c11a2e 0xa8a369c399153e 0xe641a186d30502 0x1b4e1cc834315ba)))))) (q (q (q (q (q (w 0x27a2300c5510c01 0x36340b045fd8bfa 0x18061cc86010502 0x1e562ff80c91b59) (w 0x180636985510c02 0x2aba369c5510f29 0x1b4c66a80af0072 0x1dca369c6010732)) (q (w 0x130419d825f092a 0xe6409c813d015e 0x26c64d889f48f2b 0x1dca300c6010da6) (w 0x1e541c188f71b1a 0xcec12f827d0982 0x87c5688399015e 0xe4c50f43838c02))) (q (q (w 0x1b4e23e8cf68c03 0x12521c4c47d0711 0x58600e827902c2 0x27d424a83991a2d) (w 0x27bc0b047738f42 0x2c9a0b0c9f50732 0x228c3d78a6301aa 0x41452982670706)) (q (w 0xacc0b688b301ce 0x12544a880710686 0xe643b98139140a 0x3560b089f50152) (w 0x12541cc807111d1 0x2c72082c8d713ea 0x97413388a301fa 0x2a5c4e58105047a)))) (q (q (q (w 0x28144a883990152 0x22cc24a821f00e2 0x4e44fa805f0b2a 0xad2082c8d701aa) (w 0x14342bb817301ce 0x1c40f189cb0aa6 0x4e402f85951166 0x35424a821f1346)) (q (w 0x2a4294839913ea 0x17c33985fc80bf 0x363414081051346 0x5843b988d70732) (w 0x10c0bb405f91ae 0x29432089f48087 0x26c446b806b0fb6 0x182c2bd867881ab))) (q (q (w 0xfbc2a681e314ea 0x5cc0b689a31166 0x4e46738719070e 0xe6413c87a114a6) (w 0x27d424a807111f2 0x4164e581e112d6 0xdf40b0c2c10f41 0xe6468c81051b1a)) (q (w 0x35f41be410593ea 0x5ce4fa83990986 0x1c641b8867107d5 0x27d41cc87a10cba) (w 0x27f215ac17303c2 0x5cc4fa872b04f2 0x14343478d088583 0x22cc07e83838cf2))))) (q (q (q (q (w 0xad409c82670566 0x2a42fc82c10f42 0x27d424a80710732 0x4160b98951020a) (w 0x4141408d8d02c1 0xe6406a8d1902e6 0x35602f88d713ea 0x20dc1b58a551145)) (q (w 0x19bc4e58c5101fa 0x25441a9823d1166 0x195463f8430820b 0x28443d8870d0f02) (w 0x179a0b0c7510eae 0x1c0417a86ed08be 0x1edc3d982eb0e9a 0x2dfc07f83890ab6))) (q (q (w 0x28040db89cb02f2 0x17240b0836b01ce 0x262c082819d1bbe 0xec058823d065a) (w 0x27a4317895106a6 0x2acc09083ef11f2 0xa8c061853d1b7a 0x1b3c243847d00e2)) (q (w 0x17ac3228399170a 0x2a424a871d04ce 0x7844b589f504f2 0x67c0cd88b2820b) (w 0x2b436f8aad01ce 0x4144f983e90d1e 0xcb4151853d0186 0x125403880a3047a)))) (q (q (q (w 0x18bc4a8826706a6 0x9e447c871d13d2 0x27d41cc8b8507de 0x27a42fc81e112d6) (w 0x14f44b441058e3a 0x12541cc85f90502 0xab44b2416193ea 0xb340f580ef0556)) (q (w 0x298c3a6843106d6 0x12741c487b7142e 0x182c4d18a911b7a 0x2a41cc88611316) (w 0x125403880b1065a 0xec0f0896b13ea 0xfbc140862f06a6 0x20dc367417392d2))) (q (q (w 0x5840bb85f902e6 0x1e8402280250082 0x1c7413389e9020a 0x35411e83991896) (w 0x1c402f88f912a2 0x10646b89f5092a 0x1dfc51686bd1bdd 0x22cc19681f70862)) (q (w 0x272c0738382808b 0x87c54f854d02da 0x22cc2fc89e9008a 0xe1c159828107de) (w 0x10400e81391b1a 0xe64054849500e2 0x7844b5895113ea 0x10602f88f911ae)))))))) (q (q (q (q (q (q (q (w 0xdf438e8cf90501 0xe6406a80410986 0x2b6a020c8d713ea 0x3032022c8a301fa) (w 0xe5420689430fb2 0x25742d8896a80bf 0x203206ac041111a 0x36aa082c58b0b32)) (q (w 0x28464941618142 0x66e30488f882e7 0x78633a819f91ea 0x2372011c5510045) (w 0xdf447e42a383c2 0x28b423c86c68567 0x1ff46d385790ada 0x1a241218a0b184a))) (q (q (w 0xa8a15ac03b098e 0x177a160c8f913ba 0xad4160880700c2 0x2394415867311ea) (w 0x1a3c47c82a306a6 0x23d2030c8fb11c2 0x169c0b442b58ce6 0x10bc21681f90fa6)) (q (w 0x3d464181450d26 0xb8c1a98a0b01d2 0x285c4be8a630ff6 0x5a601d8689100e) (w 0x1f2a030c66f00c1 0x11fc0fcc4850bfe 0x2a4294819b11ea 0x22e447c806110e2)))) (q (q (q (w 0x2a429481f880c3 0x18447788b9013e 0x29ec4a041f991f2 0x1c6415084f504fa) (w 0x282c44a823d01ce 0x245c2a88cdf1306 0x1dc064868705da 0x23841a988f503f2)) (q (w 0x14a415188fd0732 0x23bc45c809f0152 0x1860cd88f900c2 0x23e20fcc2810565) (w 0xe6403081f90bf6 0x200467641f99172 0xe641408d8d161e 0xa8e2ff88f884fb))) (q (q (w 0x1840fc88f504fa 0x19cc47740619172 0x1860cf8061013e 0x1f4a04fc3010949) (w 0x185c030419f9636 0x15aa030ca5b11f2 0x36546538811192a 0xace370882083f3)) (q (w 0x23f202fc28100bd 0x75c21f406180c2 0xbae1c888dc83af 0x23e2176ca4f0ff9) (w 0x182447a42f59796 0x237c0f082ea86d7 0x2c12175c8f900c2 0xd74696437d99d6))))) (q (q (q (q (w 0x1a2c346856a86bb 0x34c42f684f08707 0x221c3018a3f0eba 0x238400d83cb11c6) (w 0x73c34786990a12 0x2aec3ba869b0dde 0x8b437e87e30f86 0x15ac25a86eb0452)) (q (w 0x1c341b28c95126a 0x289450b8a63145a 0x1fec40387fd1006 0x19fc472882b0d12) (w 0x18446f88f906a2 0x225407780ff01f2 0x14640f088dd01fa 0x15bc2ba857d05d6))) (q (q (w 0x18b42f488f48713 0x30fc35284570c4a 0x298c5168365047a 0xe2416088070ffa) (w 0x237403088df06a2 0x261423242c183c2 0x2c459480ae8713 0xe8447186030eba)) (q (w 0x238418484f50026 0x1f5437785950d1e 0xfbc0e781211092 0x8b437e8abb0eea) (w 0x24d42b582270452 0x20ac62682ff192a 0x23e41a8867f11ca 0x3bc07f806111be)))) (q (q (q (w 0x3f444a80f910e2 0xd441518365145a 0x28943fe82c105d6 0x201c5318a170ff6) (w 0x78446e867f0d12 0xbd447c806111be 0x1464360401391fa 0x73e6b0853680c3)) (q (w 0x14d20f0c57b1849 0x31743e342a38e62 0xb0633f816d0242 0xbae47c866d06d5) (w 0xbac47d801311dd 0x4c0cd82b48027 0x28942ff82908027 0xfe4379419b8efa))) (q (q (w 0x285c4988cdd0c06 0xfe41bc429194c6 0x33fc6138ac2856b 0x137a175c1dd0c86) (w 0x15b461242f58b56 0x8840bb436b8d1a 0x9fc3e743e98aa2 0x15e501805687d7)) (q (w 0x24da206c53f0a6d 0x82410c447981aa 0x86651e86888413 0x92c1b244c38076) (w 0x14bc34e8adf0cc6 0x7ac0ff864c89bf 0x111c20987d889eb 0xf8400945098882)))))) (q (q (q (q (q (w 0x59c2088b0287c3 0x2c02284c3a10a12 0x7dc53b45198792 0x127c06780428a5f) (w 0x14ba021c4a108f6 0xf2400940cf8af6 0x11ee00088728793 0x299423880731285)) (q (w 0x11c60a083971a8a 0x246448786730d41 0x23242bc805c8943 0x1ff450b8a2d030a) (w 0x19fc575836b100e 0xdac50b80d680bb 0x1a2431d862b100e 0x34c206bc67f114e))) (q (q (w 0xfe435b875d0c8a 0x330c17f8c4d07de 0x1c340c2842d0866 0x1ff44018a17145a) (w 0x1a241968633100e 0x241441784a1123a 0x128648c89030cfe 0x1b1a297cad70639)) (q (w 0x1afc653894b1b26 0x10b41958cc309ce 0x26f42ce877a8657 0x139c2cc829489cf) (w 0x139e1308012852b 0x14de44280011385 0xb3401384d300c5 0x330c13940638596)))) (q (q (q (w 0x28443a5881515e6 0xa4013836d0eae 0x1602580050006 0x1a3c1a98cb304e5) (w 0x2bca013c03b1436 0x1cf400784a70f3e 0x26fc3ce400f8c9a 0x3c139c7090d1a)) (q (w 0x14046618027094a 0x193439e800505be 0x10b421981eb0096 0x2f1450d84a4804f) (w 0x12c122842d0eae 0x3284193843303d6 0x284440a8026894f 0x3c3f68365004f))) (q (q (w 0x14d43a5873d000a 0x140412284a70c9a 0x10cc0f58ca1085a 0x18a002c04b064e) (w 0x3e122874b0c32 0x15e4344898b1269 0xd5c1aa8b390ada 0x330c6bc83650052)) (q (w 0x3c40b87571006 0x1404122803b05fa 0xc9c6608ca1085a 0x9c50d400f8096) (w 0x3c25380050e96 0x166508245064e 0x269a007ccc304e5 0x2222013c9db0c92))))) (q (q (q (q (w 0x3e45ea40298002 0x307450d40638256 0x18cc69c8bc484e7 0x96e12d801286af) (w 0x3082253c5510b8d 0x30443d044d38c66 0x4ac4058bb48a03 0x163414a453d8a1a)) (q (w 0x46408587788b3b 0x268c23889d68b4f 0x986130877688e3 0x24222d5c6891231) (w 0x19ec2e082a9109a 0x21ca2efc9190b56 0xaa40008909104a 0x17042ef88ff121e))) (q (q (w 0x24642d5867b0cfe 0x132c01a83888553 0x1a9461e85410d16 0xe265168c4d184a) (w 0x1d722d5c8150c95 0x107400c45df992a 0x9ac00940198612 0x17e02f884a84d7)) (q (w 0x19b444486091119 0x155e28385568bdb 0x26ac45683250a69 0xd7463345fb89fe) (w 0x7e651681f88bfb 0x2732320c66f138d 0x91c2fe46878ce6 0x17f61a883651432)))) (q (q (q (w 0x5da1cec39d10b1 0xd9206fc17501be 0x17f61a885fd047e 0x143c42487030d8d) (w 0xc3e18780128a1f 0x202173c2e70025 0xaec009405780ae 0xaee39780128103)) (q (w 0x1ed4311c6230025 0x24940e984548d27 0x9041258dba88ab 0x1a2426384490ac6) (w 0x4640478d828d43 0x369c4a584de811f 0x9040748a63145a 0xdac50588070ffa))) (q (q (w 0xd4401d8aef098e 0xd4c01d86a08ddb 0xfec0e5844e8d43 0x177453081ed03ca) (w 0x14340798359016a 0x78634781e0816b 0xe0a0f2ca430025 0x1e620f6c63b15be)) (q (w 0xe7c4d989b7068e 0x1064425444f878e 0xf661ec80128ddf 0x4a1f2c3e50025) (w 0xf7c00943d387a6 0xd161a2801287bf 0x4a12ec25d0025 0x9b400943438686))))))) (q (q (q (q (q (q (w 0x96612c801284db 0x4a129c2530025 0xf3c009425f84be 0xf561ea8012879f) (w 0x4a1f6c2c507d9 0xba400942f185e2 0x18fe31f801285d3 0x4a31ec63d0025)) (q (w 0xbbc00940918122 0xd36162834c85df 0x4a1a0c3410025 0xaf400943e787ce) (w 0x2360468012857b 0x4a19ec33d0025 0x21c00942d785ae 0x2260448012810f))) (q (q (w 0x4a379ca9d0025 0x6bc00947019536 0x1c0e5968012835f 0x4a384cc090025) (w 0x69400942db85b6 0x1c763f98012834b 0x4a395c7c90025 0x1fc4009472f8e9e)) (q (w 0xb7616e80128e7b 0x4a186c2c50619 0xb141a4474f980e 0x139627280128693) (w 0x4a3b9cb3b0025 0x11cc009477b98de 0x1e565fd801288e7 0x4a3cfcafd0025)))) (q (q (q (w 0x136400941298252 0x145628a801289b3 0x4a3b7c76f0025 0x336c00947b39382) (w 0x1f2662780128f87 0x4a14ec29d0025 0x3ac00947db93aa 0x1306260801281d7)) (q (w 0x4a23ac2c508e9 0x1c4400945198a32 0x13ce27980128e23 0x4a3f8c8290025) (w 0x316400947f39086 0x45e08b80129017 0x340201cc0390025 0x14b40094811858a))) (q (q (w 0x6660cc80128a5b 0x4a40bc9790025 0xb141a5437586ea 0x1a616280688697) (w 0x4a410ccaf0025 0x28c400946818d02 0x20ae46280129053 0x4a162c2c51499)) (q (w 0x211c009433b8676 0x211e53580129087 0x4a280c5010025 0x64009426184c2) (w 0x4e1ce80128033 0x259a008c0111041 0x167c29d40298052 0xbba1cec8af0b1e))))) (q (q (q (q (w 0x234a061c1e50186 0x271a0f2c26b04ba 0x443a40298052 0x19aa135c921125a) (w 0xec30f861d129e 0x14340b042ef86a6 0x21bc0b988d882c3 0x266a0b9c827119e)) (q (w 0x273230ec87f0002 0x296230fc88f0002 0xd4c01d868f0aea 0x3e16f800e8cd7) (w 0x252a097c12f0569 0x162c14a42b58d7e 0x2b7c0f68856852b 0x1c720f6c4df1986))) (q (q (w 0x303c3e1458b8f06 0x1ae2158c79f0562 0x148238ec22d1162 0x18c449a4317862e) (w 0x1f0e2ff88b28f07 0x3bc07f84ad00c1 0xd4c3448a0b0ff6 0x12b62b7857d0cf6)) (q (w 0xa5233dc66d115d 0x1a443f442958d2e 0x1fa630488b28d23 0x1b2444e467b8cf6) (w 0x9c65c182709093 0x18218cc0810631 0xd4c56580330e3a 0x226c1d4868f146a)))) (q (q (q (w 0x28f43fd803b0a2e 0x298c6858823113e 0x28b417f8c4d100e 0x22d445988ab0ffa) (w 0x18541c440618cf6 0x10cc69886990753 0x143c443875d0d82 0x8a455d877507f2)) (q (w 0x101407f871d09e2 0xd4450c8bc50c06 0x224c030827d1132 0x28f40a6803b0f86) (w 0x1c3450b87fb144a 0x12d43f187291006 0xbfc2b58609115e 0x1ff45168c4d192a))) (q (q (w 0x201c5318d0b1046 0x22d4459889f1156 0x18645986170cf6 0xbfc64a81ad0ad5) (w 0x22ca0d6cd0b189a 0x17cc18c44058c2e 0x59c44d834111a2 0x1a4c56587b5043a)) (q (w 0x1f0c44f88230aea 0x1ff4516867b116a 0x22641a888b31156 0x227420288930912) (w 0x28f4311431980c2 0x101444983190442 0x208c030889d1156 0x19ec45a88b3113e)))))) (q (q (q (q (q (w 0x226c000884880c3 0x22ac4038a63146a 0x22cc030886d01f2 0x14e44854061916e) (w 0x34c218cc077145e 0x1f8c101809509e2 0x1b1425a81c50e46 0x32542168433114e)) (q (w 0xcb46b38c4d05fe 0x88400944058c66 0x19d43f488ae8027 0x982030c061112e) (w 0x1fa45b042618682 0x14d2030c0611152 0x402287c335051e 0x67a33dc2510016))) (q (q (w 0x91c11f832112fa 0x1894174419f9436 0xbbc39488568d27 0x2c06c80db04a2) (w 0xbbe0198a0f0d1e 0x90437a81810d95 0x2b2c2b182c90496 0x28b44038a631436)) (q (w 0xf241df41818ffa 0x86e10d80608593 0x27d20fcca0903f1 0x1d345eb45638c2e) (w 0x6b651681ac8d33 0x354464a8d9b0115 0x33043bf8a09145a 0x1a3c26947c38666)))) (q (q (q (w 0x134437a47e986a6 0x19845a6836689a3 0x1c43dc46618cd2 0x5c6290817702e2) (w 0x154403b8a45122d 0x6ca334ca890a52 0x12143e58c25095a 0x2a24294803b10d2)) (q (w 0x27b434789e5123a 0x27dc4fa893b0c12 0x182256c56311b6 0x20dc4e78215114a) (w 0x18244f684ad08fe 0x2a241cc89f706a6 0x27d449d856311b6 0x5c2256c9e5123a))) (q (q (w 0x236c1cc8551082a 0x12b44aa893b0ac6 0x165c03047b981ce 0x2554302827c9047) (w 0x1ee44d380e7095a 0x27d449d856311b6 0x9f2256c9f50b12 0x255430789ed0bfe)) (q (w 0x236c4d38a0b06a6 0x24744fa893b0ac6 0x24ea256c4ad13ca 0x158c46d84ad0cd2) (w 0x2db2256c9f50b12 0x273c261883b14e6 0x264c43485db0ce6 0x1b843fe8a150ac6))))) (q (q (q (q (w 0xec344880714c6 0x27dc256889113ea 0x27d42c489e5123a 0x8cc17c84a4895b) (w 0x3c44dc8c831802 0x130e33685928467 0x18cc26f44ad895a 0x28b403c86e107be)) (q (w 0x201c3fe806114c6 0x27d43448ce306d6 0x247401d899310d2 0x236c244889113ca) (w 0x27dc25685631276 0x1a244fa40798986 0x247401d8a090ffa 0x32541dd44df93ca))) (q (q (w 0x1ff417c8a2d097a 0x1a241918a3f06d6 0xec4c981fd06de 0x130c4fb84ad0ac6) (w 0x279448e807912de 0x224423f858880f3 0x236c49d84df00f2 0x3546ea8bdd0ac6)) (q (w 0x1caa03cc5631276 0x27b40d784e70686 0x2554312862d00c2 0x25cc4538cdf0432) (w 0x27dc03c89cf13ea 0x158c46d84ad0986 0xec4c988691276 0x2e9a03cc9e5123a)))) (q (q (q (w 0xe243e8860309ea 0x1ff440286eb142e 0x18c4313836b100e 0xdcc2ba88a709c2) (w 0xec4c988690366 0x27b44f2891d00f2 0x18cc1878954835f 0x4020d9c6a51596)) (q (w 0x25540a782ef0aea 0x18435d84070dee 0x32540d9857b0af2 0x264c0d7896f0742) (w 0x28b41b5828b029a 0x298c1b280330ffa 0x282c01d8689100e 0x279448e807906a2))) (q (q (w 0x31ac29a41018c12 0x6be3048be6829f 0x244a080c10113ee 0xd441b28c6b0c06) (w 0x1a244038a63142e 0x152418c41b38076 0xbe63cf806085df 0x9fc30a8aeb004d)) (q (w 0x1844b784910bfe 0x21a410a82210a42 0x27dc08080791326 0x15a41c44027835e) (w 0x1843fe80e70ef6 0x7643448a0b0432 0xd4401d899310d2 0xe264f2891d00f2))))))))) (q (q (q (q (q (q (q (q (w 0x273a203c46f0bad 0x69c4aa86730712 0x247403c88690bfe 0x176c0d789f713ca) (w 0x39c5054027804e 0x9c4b783a107d2 0x40403c8351134e 0x9e30a89e5123a)) (q (w 0x9c03b8615134d 0x273a013cbeb0b12 0x279448e80f90b0e 0xd4450580271122) (w 0x9e03c89e5123a 0x206c5128a630bf9 0xf7c0304079901e 0x3ae08c80ea8203))) (q (q (w 0xfe41fb87810b55 0x69e2298a411422 0x365432583f90a55 0x6be3c088150c06) (w 0x182013c02713e9 0xf8422343898222 0xc1405743df8682 0xf8610a8060860b)) (q (w 0xcaa1f4c4b50e85 0x6142178ba103ce 0x201c3fe8a17145a 0x11fe57c80268657) (w 0xaac0bf817b0569 0x20541d883b30d46 0x31020bdc68f0eda 0x26bc47342b58b02)))) (q (q (q (w 0x28b41fc8433194e 0x201c3fe832b142e 0x466ba80108657 0x281a08dc11b00c1) (w 0x317c4b544ad8076 0x23fc250891a8987 0x25ec02e89c28943 0x272c49689cd109e)) (q (w 0xe412f82e689bf 0x158e35780268a57 0x25fa2c3c6b1004d 0x5a2c4c44d0036) (w 0x167200bc58d0b36 0x15240a54593833a 0x20e410c89608297 0x15262e0890312ae))) (q (q (w 0x22322ceca0913c5 0x25469884f10bfe 0x15d439187e30406 0x313455286c5096a) (w 0x18cc64a86a505fe 0x10b421981c50fca 0x207c43d859d0efe 0x17fc20544b5865a)) (q (w 0x188415c84f1146a 0x2cc16982cf0482 0x18cc28b80951a62 0x16743bf84330fca) (w 0x1f7c39f874d065a 0x21ec40f8d0b15be 0x12d440d8a631b16 0xb3c26680088b57))))) (q (q (q (q (w 0x2d8c17e86610a46 0x16ac10185350b02 0x7143f286330a2e 0x16743bf842d0866) (w 0x205436a874d065a 0x342c56f87a50e42 0x298c6c5887b103e 0x1952004c4b51036)) (q (w 0xbf4181802f09f6 0x2406784ff0a6a 0x362c6858adf0dce 0x12d440d8a630e9a) (w 0x1f942168433038a 0x21ec40f859d0efe 0x264478633065a 0x2582017c53712c5))) (q (q (w 0x256a101c9cb138a 0x446644b58c3a 0xaac1da44cd9182 0xd7a1dac3b10766) (w 0xd7e22d845f08c2 0x243a11dc27b0475 0x24b222fc0f301e2 0xfa2230c9c30256)) (q (w 0xec41d982b702fe 0xac400b87a082ff 0xf4c3cf82151052 0x21844c5829100c2) (w 0xf4c10a82b0802f 0x14c45088a22842b 0x15a410a8061035e 0x262c00b881b0d4a)))) (q (q (q (w 0x176c6bf835110c2 0x9c30684f70d2e 0x24c440d401792d6 0xd441f88a0f0382) (w 0x1d7405982d2842b 0x1a3434584c90e96 0x1d5c1fc83f71256 0xcb45ac84d3131a)) (q (w 0x5c1268bc51532 0x1834037821512a2 0x176c4b580271afe 0xd4434b88611316) (w 0x85630483aa802f 0x1f4a158c61f12d9 0x282c1f983f501ea 0xd4c191816914c6))) (q (q (w 0x1fc4344894d100e 0x216c4c388d30076 0x185c30485ff122a 0xa1c2f54169844e) (w 0xeae53c8026850f 0xb9a1f4c5f3004d 0x132637983411702 0x18227bc58f00c1)) (q (w 0x164403044fb8b26 0x163e07e85a48a6f 0x1bc22c9c60d09a9 0x1bc22d2c68506b2) (w 0x16ae01d868f06a6 0x24dc020c5930081 0x1a3c548850d0b4a 0x87c0bb459392a2)))))) (q (q (q (q (q (w 0x6fc030421f80e6 0x87e2a8821e837f 0x1dca2e0c419004d 0xfbc1f88951079e) (w 0x12ec06180ae8bfb 0xa0c0cc83c3032a 0xf3c33a82bd0a02 0x9643388015003a)) (q (w 0x30e2fe882c803b 0x27fa009c013004d 0x4c5ec89d714ba 0x19dc4e5860b1346) (w 0x27cc00e89510d1e 0xdc407384d50ce2 0x27c446b401384b2 0x268c009896b0186))) (q (q (w 0x135402089370c16 0x35fc351881b142e 0x19dc4e585810cea 0x27cc00e89510d1e) (w 0x9643d980610ce2 0x235c153823a8027 0x25ac2fe80c30762 0xb8c50b801307b2)) (q (w 0x1604351880f1036 0x19dc33a89cb1afe 0x1a3c020893706b2 0x19c44f9801d12a2) (w 0x4e12c87b300c2 0x10c466981f70aa1 0x1ac423831b0072 0x268c30584d4803b)))) (q (q (q (w 0x285c41688d7003a 0x4c32e8acd1036 0x76020893707e2 0x4dc3ea803911e5) (w 0x1b7c3d0817901ca 0x25441ac83f1003a 0x1f2412e82bb00c2 0x272c6bf860d11ae)) (q (w 0x9c33b867509aa 0x1974020893712d6 0x378a00ec6970026 0x197400e87950cea) (w 0x19c44f9870f0026 0x4c3068a868027 0x182009c67513d2 0xc1c01e401d9aa6))) (q (q (w 0x175c66980430632 0x197403b839f150a 0xf64eb8a2f0906 0x1064518b9914b9) (w 0x9a021c3ff004d 0x142401340c38d92 0x4445008dac826f 0x153c4ff41118742)) (q (w 0x18cc01d88a08333 0x18410981108477 0xec45389c70476 0x44648a89e90c66) (w 0x253211dccdf13d1 0x2a45ec86ef0d1e 0x27a42ff8aef1266 0x9c01489c7073e))))) (q (q (q (q (w 0xaee6c088d28507 0x1ff411d89150506 0x8ee4e3857b0a82 0xa0413183310ef1) (w 0x2bbc4998a7112be 0x1dc1cf89e90bfe 0xa43fe8d8111a6 0xd43f04283922a)) (q (w 0x30f464a8d9b0116 0x14ca045c575145a 0x1a7c50783370ada 0x1df4407842f085a) (w 0x51434442bd8d1e 0xec42d898700de 0x1e0a0a2c0270d1e 0x283c07a823f0ac2))) (q (q (w 0x286c3708c950d3e 0x282451683b306ce 0x20b43be877f05c6 0x261c0a283530d1e) (w 0xc8c359430790b6 0xc6601d81830e26 0xeda198c353098d 0xd4c005822b0632)) (q (w 0x2e17183f307ea 0x1ca42ea89290471 0x1ae412880e90e4e 0x1bc1f983f50016) (w 0x261c09a400b804e 0x3d450540e990b6 0x1fec344413586a6 0x261c07481350016)))) (q (q (q (w 0x674347803b10b6 0xc1c013806f0662 0x17fc3a285b28017 0xbf4118806f056e) (w 0xedc1d987f5004e 0x205434f85610abe 0x134c3a88a1105c6 0x12cc1a9868f1436)) (q (w 0xedc11682b28463 0x201c17186c114c6 0x157c09a89dd0ff6 0x216c4c3869f0ac2) (w 0x12cc1a9868f0076 0x8c44d680e907e6 0x1de2074c617028a 0x149c0b485a71042))) (q (q (w 0xa46d685970a96 0x1a7209ac14d084e 0xd8409a8633135a 0x3a44a6868d0ab6) (w 0x4d601d836a81d3 0x1840a2c5711849 0x4d4346803b01d2 0x1a3401d814481d3)) (q (w 0x270c41a892c828b 0x19cc2664169919a 0x18240748617084e 0xadc39d87268473) (w 0xfcc07a822b04a2 0xd4c1188a35076e 0xb8c61285610966 0x18cc4038a630ff6))))))) (q (q (q (q (q (q (w 0x1a243fe8a2d0d3a 0x1a3401d86090c2e 0x2dd43aa84008463 0x94435c87270132) (w 0xec3608365045a 0x19cc4274099944a 0x7a43288a3e84a3 0x2641aa82510fa6)) (q (w 0xec191800101ea 0x241c52440998dc2 0x157c19180991432 0x1b5c53187fb184a) (w 0x28b434e8633100e 0x3a430b86890ffa 0x12bc346803b0c12 0x217449640998462))) (q (q (w 0xfbc11c85ff0ce6 0x5640908a190002 0x282c1aa86b90056 0x18cc48386e10c2e) (w 0x12bc3fe8a2d0d3a 0x201c36b8a6306da 0x1a3430480e90d12 0x194421641598076)) (q (w 0x1a744038a1702b2 0xec34487fd145a 0x1fb458a41598d1a 0x7a449487d3193a) (w 0x12bc216842f064a 0x298c50b855f0646 0x56412880f5100e 0x3a461286890ff6)))) (q (q (q (w 0x4346803b0c12 0x9461e986808473 0xbcc1048673128e 0x39c11c82310132) (w 0x28b434e863302b2 0x1a2461287fd0ad2 0x514304806101d2 0x1a34000803b026a)) (q (w 0x3a6112897e8133 0x1e320a2c6ad004d 0x28c03884e50982 0xe6414084951b1a) (w 0x8c60408af682b3 0x1454414879f0f19 0xace1e880608473 0x2aea15bc6171395))) (q (q (w 0x6ba179c9f9144e 0x10e450c80611422 0x1a34268430781ce 0x325434e86a5059e) (w 0x1d1c51681af054e 0x20243af8761078a 0xfbc18382990fee 0xec137827b05e6)) (q (w 0x1e9a14cc63306a2 0x19544fc8433030a 0x1d84386877d035e 0xb3e3198763144a) (w 0x10cc0c281630ca9 0x18cc3c087e7035e 0xfdc151827685e7 0xd343e387750162))))) (q (q (q (q (w 0x9040b7829f0242 0x28645e280e7047a 0xb3c09782f31422 0x204414c85eb0c8a) (w 0x270c26f85210aa2 0x27344bd884f084e 0xd4403b87d50076 0x1a4441827d125a)) (q (w 0xadc466866d004e 0x9f64ac8675121e 0x175c29c8a2f13a1 0x2334034888304fa) (w 0x25643368027056e 0x272c3dd84270406 0x266c30a89ca80d3 0x56411988828407))) (q (q (w 0x24b40b48cdd119a 0x285c53186d703f2 0x213c40387fd0922 0x19d4487802712f6) (w 0x1a44ac866d139a 0x272c34489cb0406 0x256433a890f0076 0x119c2ad87c082b3)) (q (w 0x189431885e90dea 0xc9425e4169847a 0x1f0c1b78cc10776 0x32a44e282391106) (w 0x9c4bd884f09fe 0x564030820300d2 0x32544038a63142e 0xec34487fd145a)))) (q (q (q (w 0x27344e58675121e 0x1e320fcc9590cda 0x39c3128019158a 0x1e7c5168d650d4a) (w 0x1a7200cc4e707a6 0x94431880e70f0e 0x233400c85690dea 0x220c10480990c2e)) (q (w 0x25ec1e982390462 0x1841018069004e 0x1ff45168c9502b2 0x19d4487803b0d12) (w 0x256433689cd1396 0x5a4507401983f2 0x644a38a1b1596 0x298c5168c9503f2))) (q (q (w 0x56434488070ffa 0x2734487803b0406 0x25644bd866d0cea 0xf4c03040199396) (w 0x272c2ff801880d3 0x26660c80268033 0x13d20acc1490639 0x5a65ba837705ee)) (q (w 0x34120fcc1eb0a65 0x2ba4101cc350152 0x323c0fc8051103e 0x1bac0f586fb02d2) (w 0x112c265842f085a 0x28943d88a170a82 0x1ff461f86630d16 0xdac45387fb100e)))))) (q (q (q (q (q (w 0x15d40008689184a 0x18b430c808a82d3 0x285457682671176 0x1a243fe8541114e) (w 0x6400088730aea 0xb7c05f86be83f3 0x23fc63583f70f3a 0x201c50b882f03f2)) (q (w 0x1b1c0b488050fa2 0xdac4538c3f0996 0x1a243fe8a1515da 0x642ba8c250d16) (w 0xd942f283a8817f 0x229c61f8b39017e 0x2bb4516880714c6 0x15d434487fd142a))) (q (q (w 0x116415440bf8032 0x2fe00c80bf0076 0x5a605788ed0ea5 0x9a0fcc0bf09d9) (w 0x97c17842338462 0x8e60518039010e 0x1472128c6171175 0xdda133c34f0936)) (q (w 0x16540bb427d87e2 0x1454035841f0aa6 0x2a43d486b10a52 0x9f449c87190732) (w 0x38c113822913d6 0x17ec51c88d9143a 0x223c432898f02ba 0x289466f80610002)))) (q (q (q (w 0x26ac50d83530ff6 0x285401b8d0b142e 0x298c51a80e70ffa 0x9c01d8689100e) (w 0xf9c1ba415d8032 0x90c11f8ac10533 0xeb466f80610482 0x298c51a80e71436)) (q (w 0x17b401d8689100e 0x185c461429f8002 0xa8e68285fb143a 0x1bf450e8c8f0449) (w 0x2a429486ff0bf6 0xdcc2f6829f0546 0x28d43fd87b10002 0xdc6858a171356))) (q (q (w 0x201c53187fd142a 0x147a112c03b0d12 0xa8e57689230b6e 0x38c114827d0d05) (w 0x2ba42fd82a3143a 0xdc013815d044a 0x28941a98a1b1a16 0x201c5318a170ff6)) (q (w 0xec34487fd142a 0x16b429d415d8032 0x30540b485950a5a 0x1adc2f9866d129a) (w 0x1841f380e70bfe 0x9041b3815d19be 0x8a41bb83ef0486 0xd544038a6306ca))))) (q (q (q (q (w 0xec34487fb144a 0xd9412186830032 0xec344880714c6 0x434384422586aa) (w 0xa441481690ef2 0x6ca151c66d129a 0xaa601d835115d2 0x99c30a863508c9)) (q (w 0xc0c3e287910caa 0x20cc25286c30d96 0x16e42db8aed0552 0xcb468584ff03a6) (w 0x18244fc8a0d1b16 0x298c50b87fb144a 0x1c343fe8a15100e 0x74e01d86891006))) (q (q (w 0x5b4249814b124d 0x19c45e83a30c26 0x1654486882b0472 0x434046876f02d2) (w 0x1a0c414879b0462 0xf9c48f826b10d6 0x8c4151414b80c2 0xf9c336894d0f3e)) (q (w 0x99e336853a8473 0x182411c85a10b22 0x9c66f8061084e 0x1c240b442a38032) (w 0x74c15141698462 0x9c05f815d044a 0x8e20e9c01903f2 0x109c2b482258c12)))) (q (q (q (w 0x6466f8061004e 0x8e460c88128547 0x2fc0ae84270c12 0x337c030802703a6) (w 0x80a154c01903f2 0x2b02028c04d00a2 0xfbc30b85ff12d2 0x285c154860913f2)) (q (w 0x17b401d8689100e 0x6400081f903a6 0x244c0ac89e083a7 0x14ac1d14159978a) (w 0x24e40da82c10772 0x10642ca808d00ce 0x1ea41f788ed083a 0x20a435882310cb2))) (q (q (w 0x1b8c033c3d30f3e 0x74c4478953004e 0x2fc000842702ba 0x201c50b8cdf00c2) (w 0x640fc803b0d12 0x2be4090800682bb 0x185c46c83990152 0x6cc51c893912a6)) (q (w 0x298c50b8d8b1a16 0x223c01d8689100e 0x6ce4c788650002 0x2a20e9c067004d) (w 0x9f449c81311496 0xdc37e8a1d0452 0x286c2fd89ab1a16 0x1840e9895306a6)))))))) (q (q (q (q (q (q (w 0x1fec3d88a2519be 0x28544038a63142e 0x223c01d86890ffa 0x6cc4c788650002) (w 0x7e40ae8427004e 0x254a0e9c019017e 0x74c46c85bf00ce 0x18421380270366)) (q (w 0xec344880719be 0x4447815d03f2 0x2fc4c788650032 0x566635815880cf) (w 0x7fc27a82fd1561 0x1b9c18e8a3f085a 0xd941aa87ed0c86 0xc343f541b38076))) (q (q (w 0x22fc0a083d71b8e 0x4c452580a9119e 0x90412286430df6 0x337c0308a390366) (w 0x1d3450b87fb0f62 0x401385ed06e6 0x201c5318d0b1b16 0xb2a098c03b0d12)) (q (w 0x24fc17e83d710a2 0x91465084a503c6 0x207446a832714a2 0x39c2b480a91186) (w 0x11344c08aed0036 0x285c66f80610262 0x2854403874d14c6 0xdcc01d86890ffa)))) (q (q (q (w 0x209a098c0010bda 0x13c0a880a904ea 0x2832025c03b0096 0x12c098814183d6) (w 0x201c39c87fb0f62 0x42f6803b0d12 0x1ffc094404b8032 0x92445f879f1052)) (q (w 0x26ac11241298472 0x109c0f585bd0ad2 0x201c50b8cdf00c2 0xec34488050fa2) (w 0x4c60258019004e 0x9c66f822500c1 0x13a20e9c4270032 0x40e98a35053e))) (q (q (w 0xec344880714c6 0x74e1b98019004e 0x15a462a80e70531 0x16240908af903a6) (w 0x2a42948151000e 0x1ec466f80610732 0x1a243fe8a150ff6 0x401385ed0076)) (q (w 0x4c6098804b0032 0x1684465824904cd 0x6466f80610b22 0x7e40ae80670262) (w 0x230c124898682a3 0x342c01b85fb143a 0x19b4094829f00a2 0x1ec4213813102a2))))) (q (q (q (q (w 0x201c5318a170ff6 0xec34487fd142a 0x12c00080270bda 0x7e466f806102ba) (w 0x892028c0670032 0x201c5318a1b084e 0xec344804b004e 0x12e00c8cdf00c2)) (q (w 0x1c09089ef02d9 0x232a003c3990152 0x78c07380070c2e 0x16842c885bd1762) (w 0x17b4028804b0ad2 0x1ff466f80610002 0xec34488050fa2 0x7e4033802702ba))) (q (q (w 0x5040d940078032 0x342c5e289231066 0x298c50b8cdf1b16 0xec34488070e9a) (w 0x1461f381688097 0x286c0258bc50295 0x201c5318cdf084e 0x19c013803b0d12)) (q (w 0x12e003801903f2 0xfc437e81330f8d 0x31ac028893f0bf6 0x248c00d80e70ad2) (w 0x3443d898115da 0x184000844d107a 0x285c3fd8a2519be 0x1a243fe8a15100e)))) (q (q (q (w 0x3600c80270076 0x38c114827d1265 0xdc57485fb143a 0x1fec51283531a16) (w 0x28544038a63142e 0x14601d86890ffa 0x3400c866d0546 0x57403380070096)) (q (w 0xfdc084412983f2 0x285c11482eb09ea 0x201c53187fd142a 0x1192084c03b0d12) (w 0x1a6c246834f098a 0x14d43ad86fd01c6 0x42455d83f709ea 0x41a88ae9006e))) (q (q (w 0x201c53187fb144a 0x28540ee85bb017a 0x1f442de81eb0ffa 0x2f601d8689100a) (w 0x52c04d85db00a1 0x109c0068129017a 0x9c0ae8cdf017e 0x1c00c81f900ce)) (q (w 0x1dd4419400d8096 0x1a0a026c04d009e 0x9346c58a1702b2 0x1344038a631a16) (w 0xec34487fb144a 0xb7c34a404f8032 0x25dc506860313f6 0x12c44c0892306c6)))))) (q (q (q (q (q (w 0x34026804f095e 0x285403380070096 0x201c3fe8a25142e 0x7e401d86890ff6) (w 0xd92003c019017e 0x366c58d0b0292 0x1ddc3ec820b027d 0x122c03b8a5d151e)) (q (w 0x296c013404b8a52 0x11b40eb8386809f 0x2044c44051871e 0x19e04682e701d6) (w 0x17b204dc233015d 0x292205ec0190002 0xc9440383530dae 0xc8c3448c831416))) (q (q (w 0x7bc078803b147e 0x19bc00c40bf834e 0x2fc4f540eb8002 0x18244c3885b01d6) (w 0x1c4430d8208817f 0x1840cf800a8213 0x285c4c38135017e 0x1a244038a6310b6)) (q (w 0xec075860913d6 0x6f40ea80668017 0xbc429d84e3011e 0x234a033c08d07a6) (w 0x1de4033825f0ed6 0xf4c3cf83090a5a 0x2e4073800b129a 0xc6c50b8a630dae)))) (q (q (q (w 0xdbc51f880707de 0x6401d81fd0d12 0x216c05f80610002 0x2e0758609130e) (w 0x169c00881090ef1 0x642cb83d30f3e 0x1c543df40118002 0xedc2b085850306)) (q (w 0x3d435c84cf0456 0x67c50d8acb141e 0x1a3c1a9897d146a 0x28b43708011129a) (w 0x1ff41718a1714c6 0x2c34487fb100e 0x182442d898713d6 0x401d802701d6))) (q (q (w 0xe0a005c0bf00c2 0x1a7435282fd0856 0x7a4319850f051e 0x4433789ea8023) (w 0x298c3a68a2d13f2 0xc8c40387fd142e 0xec1968689141a 0x644c3885b0016)) (q (w 0x2c28880bf0002 0x19cc00c400b8c12 0x158a005c00b0002 0x18346ed40118c8a) (w 0x9c03780010032 0x824030400b8016 0x1be301814e80cf 0x19ea047ca090359))))) (q (q (q (w 0xd9437c87290066 0x285c53185fb06ce 0x1e205cc3530016 0x112c0d740798076) (w 0x3f42358a110da2 0x2de413440bf8b02 0x14a424240eb84fa 0x57a07ac0a90f96)) (q (w 0x283c1bc85610c62 0xfc434782731662 0xb8c51283510076 0x2f1450888150ea2) (w 0x2cc00783348213 0x27e4169892b07f2 0x1d2c1a8800b065a 0x1e0430188150eae))) (w 0x2cc2007cbc51422 0xb8c075837901ba 0xfc41a8803b144a 0xdd8d1e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(2,792319407653467446512659537929),(3,954862085170012225),(4,76167934828761751721713688),(5,4362510361),(6,983017481616946023962801184774),(7,20771378097804237154147269260521734150),(8,1556591),(9,99516070953004),(11,58033051568008114838364213),(12,14227767361),(13,544987237797503046),(14,986392784616775708),(15,14631403667),(16,981896881436475563),(17,110511187435616),(19,254),(20,1026937276159164516),(22,299611716231608098855497998361),(23,963886881375977558),(27,12545173145333883379717),(28,97318121750572),(29,974901),(30,4624914336964438776078787127590998),(31,116561655931021),(32,6896556577464458072935522265112605),(33,15973490875),(34,29319661241958691688972317),(36,1067479020398903340),(37,532374972536353564281787056192),(38,170436516552711),(39,1581239),(40,869299194305110197),(41,905319193217540233),(42,16040444007),(43,1139516821147558041),(44,762626680691143759082440548405),(46,2535600811265627021416828173131782),(47,7416460413526674317414),(48,1277980),(49,292180146544188137805409624072),(50,9740205152083120300036),(51,95668316930076),(52,103916398542876),(55,119695462494940364082905094),(60,7727811004627348921133997612007430),(64,102816082649132),(65,1711436583582408749),(67,79724056453164),(68,86321394720812),(69,1032479775385655817067420991509),(70,86321126219820),(71,126035128763685774618337286),(72,112710479093804),(73,8322482228),(75,118210989703264),(76,1532087),(77,846779544887230508),(78,972888033383817312),(79,19042721724458782177755142),(80,103064136238452171058913286),(83,103366643687583),(84,100616656592982),(86,4612172439626294001684),(87,11678236816),(90,1764780107087215558121285832908825),(92,589385676824614455295009615922536481259526),(93,933444573017611153173440290822),(94,139102449238081),(95,37782068102213908239196166),(97,1581243),(100,8449433037409784758374),(103,4612172460517820334109),(106,12281905192),(107,2535600811265553234440533334925318),(110,4605274041296722895254185724470483705409880068),(111,7969822190145161552008),(112,855787295843983507),(113,119989614136321549866778630),(116,1540348728224276502),(122,900820542130692198),(123,12544200348022356516869),(128,106115556016156),(130,139103052955744),(131,959355791340642424),(132,309504959495711182306547105820),(136,4624867288895642584720780221489197),(139,869299193835233324),(141,117110136283164),(142,7822230220408129495172),(146,8322318388),(151,93696104843584061894443039),(155,106115489931417),(161,14295171124),(162,238),(163,517280375533227853162701372656582060457988),(169,4612172460518357049369),(175,427414925790639929054189556803002207272983),(176,250090185208498719257721511942),(177,237708969987889299084955287558),(179,106114550341785),(184,534845714311278601930317922400),(185,5111697109237527760501093981134888),(189,571695147480755868290649956702293539815430),(191,3501383071578177821898116451357112008846884893),(192,4203860628720701194880199083786597897947283462),(194,1441187618577834029),(201,6899811954128583688312),(203,986391133604241540),(204,968391031363149926),(205,794795288617486432798153039878),(209,12147687508),(210,435803255473469442647319289900),(212,8154023897059201384501),(213,2535600811265553234433935325429766),(215,126941823042827803957633030),(216,12819243169),(223,8117414157133011845148),(224,170159129985684600992166132798790010339334),(228,815244452360765560),(229,3136315816840481808389),(230,309514027251132128707582812185),(231,8117553799512282546328),(232,1576312652513886231),(236,563016479579480093),(237,28682973269609710580374689862505882422717125361670),(238,1531274456545533971),(240,4612231018859995815965),(242,815242248974598184),(246,517280375533205571752782516897251877502980),(250,1585320401322614801),(256,713079154663467799570886598672),(262,1711436584387780667),(263,106113677910112),(266,138552760303737),(268,309521584181202854908537446406),(269,106113677393948),(271,7416419864085248745568),(272,106113677860960),(273,106113677795424),(281,103366643802156),(282,828759099802149000),(283,100065961246871),(285,564564738066685709940240392212),(296,98967321780276),(297,92919806844972),(300,99516876611628),(301,125905155678252),(302,99517145063468),(303,92919806599212),(304,8449514115398290841644),(309,954868686333870134),(310,125905155432492),(312,479133691380275356906772583492195738320900),(313,563000534916046884),(315,10847144907794660253730),(317,92919941062758),(318,93696104744501571557408806),(319,96218610196582),(320,100616656707686),(321,125736697910092680531836980),(322,477902285929814542975283167334),(323,130854166061158),(324,7933005275287042408550),(326,10847144907794593128457),(328,1072086601833347569394869575686),(329,1032479774832113866773736267782),(330,139103052759068),(334,6789163018732612861996),(344,1135023667216056444),(345,103916399665180),(346,1711436583582146589),(349,15302197348),(350,68457777247551356431249985034174791686),(351,1387164214258737197),(352,3732359554131352128755719853236277),(354,14020660528482165227565),(355,11140907079),(356,869299194237763628),(362,37783433413511580186583125),(363,97318255829036),(364,544982287713189913),(365,58336906543589930118029356),(366,71636086706040582014279724),(368,2548021),(369,3383611),(370,36874525160252848241590292),(371,6936768498718703976492),(372,8707709976289287110700),(374,1697925784699904020),(375,7933005268139209949286),(376,8707709976288884260908),(378,31240779576294896357594730546780128741950580981766),(380,102815276302364),(383,208915598581837),(386,97318255968400),(389,131403519107230),(390,11476983853),(391,869297544768987180),(394,1531292598890307604),(395,1076465325107781728),(400,1441187618846269481),(405,62642404840269054186536007587042926598),(410,237698391407338813264566026246),(412,158471136067117589551607054342),(413,55617339998826774261727276),(414,106114751782956),(416,106114751733804),(417,97318121644076),(418,106114751537196),(420,105564995911725),(421,97318054649901),(422,864788446912315437),(423,544986138285875268),(427,4612100379833232891940),(429,169878908936224),(430,11437512780695071793171),(431,4605269960899894220033884055410376224876412934),(436,14611532742961547198509),(437,563016481794433115),(446,37783396506507135253389332),(452,117108257234972),(456,66524144902164),(462,1026942225370349596),(466,475423987851999084178308268168),(469,63),(471,37782510945685361828331579),(474,3501383071578177821898116451357111458084290566),(484,106115557187628),(487,103916399665196),(490,139100906020908),(492,106115557138476),(495,9334921797191528087596),(496,88520954478620),(498,103915996815404),(499,139100905775148),(500,16040452198),(501,60755643671577320943198310),(502,9298010295745849294893),(510,563000534916046868),(513,869297544702009446),(514,4237642536536581450519416185886569479289405464),(515,69218936178205659461886054),(517,954846691939754005),(518,118211795402848),(522,842274297670394025),(523,563016481794523195),(530,12618104419006816624659),(532,103367511432038388318265369),(548,66524413337620),(551,869297544567791769),(553,1387138925356883993),(554,3568263527441137181737739875197353055163187206),(558,6896549161611433551316247430733849),(559,954862078995406869),(560,7896161326729886113815),(561,262470492258837264976979705860),(562,11953940561512800755716),(565,1387155418165714973),(568,58337422993853556980367432),(569,125907839787052),(570,14020552418997270446125),(571,1026937276964864197),(572,8053506088),(573,810731501515186228),(575,102816686727318),(576,179227241021511),(577,118210990497894),(579,13288915046),(580,106115154387097),(583,3394583760614820585492),(584,113945870481970540329541638),(592,9298023804345707298861),(594,19042721724462630468452358),(595,990902429678772320),(597,163424709612943488351884935172),(598,100067638714487),(602,954873085051469896),(603,7010586994713040208025),(604,112710814679172),(607,8080435104440829116518),(609,12886278208),(612,3914970575181272789438627425878060),(614,954868685393428505),(618,12147687524),(619,11275272265),(620,55616823449457014810411052),(621,114912388055181),(622,119860458881048),(624,206720401309817),(626,6789163018731337588780),(627,125905424130092),(629,544986138151395357),(631,3579060210200169652249),(632,1648378493627318318),(633,477902286077384006810618495020),(635,121510733455388),(637,121504357154844),(639,175928370536465),(641,114912724066400),(642,114912723607648),(643,114912455172192),(645,114912656490593),(649,1387164214527172653),(652,106115422871596),(653,170161456580996710507124760424439295016981),(656,95668317397088),(661,56825786176067840299278380),(663,1744448172930152388262226250842118),(664,14611532742963090702365),(665,309517956370640773950334025734),(666,1783450743219552262),(667,139103053766684),(669,125358956970084),(670,292180146544188141653834743833),(671,119311441764448),(672,1878069770264944660),(673,7933059319583089041556),(674,119311441666144),(675,119311441272928),(676,529902416966942773968076537901),(677,119311307448416),(678,119311307055200),(680,119310501748832),(682,977398781111894113),(683,65592121875435210585284704),(684,977397680794959969),(686,124826203092707527279206455),(689,1949886),(693,1783483732595408962),(703,12544240880419607257117),(707,190),(709,7121285486197787639852),(710,121510732996704),(711,1878069769794920477),(713,69955025058773307745790268020229947479),(716,139103053652064),(717,121509793472608),(718,126035128763685774618370054),(721,9298154428528259072097),(722,127243943961394303509946423),(724,125908914118820),(725,15532721513898436943925),(727,102266795630643),(728,65975060070425),(730,7969862727489610219665),(736,12819325111),(737,990910129481785440),(738,13422755881),(739,120960775880800),(740,120960239009888),(741,4612140914428902522921),(742,8117540280463371935840),(748,8449514108801221181593),(750,3210012722242485723161),(751,7707625161601091249859906739765254),(752,8818408463377465000094),(753,1387210952025743396),(757,15973269606),(758,16979787800),(759,131404995551334),(760,130856313757798),(762,7933005275835791097952),(763,1071974922304405606),(768,7969817698090406297748),(769,175926222970927),(785,477895938183556624260329283628),(795,14020088513049668526157),(798,130307497500716),(799,139104127393836),(800,139103522553940),(801,14499438098204019703812),(803,109961364316184),(804,118210990227558),(806,1765436344710070278),(807,1711436585126076501),(813,12544348967910376710169),(819,7969898771129499189344),(821,37782547861691507384213557),(828,8322482276),(835,138553834045524),(840,124825944788752548711850034),(841,6936768498718703722540),(844,15975650542745601548324),(845,6288235307460345269194200354848786),(848,309521582262624370505069830150),(851,7121289991998519247001),(858,4464526443736230821913),(860,2028404381750012634529708617285636),(861,1751958535203815490),(862,1711436584387452957),(864,15237560108916392214578),(866,1806001730732261442),(867,1837526928123854914),(869,15089733908562725355524),(870,855784545856987280),(871,15302459512),(872,11400650838089163898900),(873,12618469245764227489877),(874,3449173),(875,3547417),(876,15237708729900702588978),(879,4612172441275964211226),(882,869298094726135952),(884,1867976),(886,2535600811264852208619538729869318),(894,3252503),(895,1540348728224423943),(896,8449401512213265580076),(897,846779546565206060),(898,16913301628),(901,3136185210800812793864),(902,3481969),(907,8117504251668567629920),(909,3547421),(910,16451022052889497448417853603343024132),(911,16979525716),(914,3416379),(918,3186983),(919,106114751643692),(920,3252519),(921,8449437544858776707205),(923,1139540461855670368),(926,58337681405923516726059052),(928,16040583271),(930,3350827),(933,3481901),(934,3547437),(935,9334921800491069677612),(941,3219781),(942,262470491963644309505084358662),(944,3449143),(947,3547447),(948,3252551),(952,120960775757920),(953,855787295844098092),(954,1396146124611698710),(955,7416460409127688241305),(956,1026909785281298532),(962,4612100396326041591828),(964,97318457319579),(967,3252549),(972,106115691405456),(976,89070240825464),(977,729666712316706840),(980,1134996176338190460),(981,62870636635070971071570060),(982,563016481794465884),(984,3383639),(986,309521582963632170503760093190),(989,116561655308372),(990,1531270608053706772),(992,119860996178004),(995,1396149973036736534),(997,108863933456486),(999,7416460409127688257689),(1000,3514721),(1003,869295343665283174),(1004,106114751733918),(1005,1139541012483342380),(1006,3481957),(1012,562982392571469860),(1015,279253417023684628),(1016,842266049990410284),(1017,6494015111902113087532),(1019,51511966255614090670908775577913057330),(1020,855784545454309478),(1024,8449369985366539518054),(1029,1062975419295539244),(1030,14631403640),(1035,6936804533562298638380),(1041,121510329843740),(1042,968384433085423718),(1046,175926223028265),(1048,118210990096486),(1051,60755311598650549368684640),(1053,1387155418031472665),(1055,69217792367483099657945190),(1056,16979525684),(1057,8744788135111842758700),(1061,855785096552456294),(1066,25691703047370651400871958),(1071,4612172453919945162781),(1073,729666712316706881),(1075,1703885825068828578299368362262532),(1086,16979525732),(1088,93393098625440303915671572),(1091,7707625161601091249870353375412230),(1093,309054435489309510021877967085213273018297121681571846),(1104,4612231018860734324765),(1105,12544222867120810532893),(1107,4612231018860734324821),(1123,109962438058024),(1130,1441187617906696224),(1141,2150187987981889525463080228667396),(1144,68916741666347340694593672),(1145,55617081739906142700814489),(1157,7969898752437868626052),(1178,262470491963644302907209203716),(1186,7121289990348245041297),(1199,7416415369282788204646),(1202,163421989087109479419942584324),(1204,855784545856987238),(1209,4612231018859996028987),(1210,1387155418434150425),(1224,7416383844085530919057),(1226,103374594981762692249214998),(1227,4612172457768638652436),(1228,114860497212369227651653652),(1230,106114550341728),(1232,1441187618846138397),(1236,37783396434425899500625926),(1242,7121298999747328417888),(1245,869298094726267024),(1252,46733808017427),(1263,116559507824724),(1267,37782916796572979628900377),(1272,60755311598652749063069798),(1276,175926223028269),(1279,118761685852262),(1280,64382716314351885700243604),(1284,3416373),(1285,66524010659860),(1287,208915598770235),(1288,3449141),(1289,4464535452037144829977),(1290,3416405),(1291,3547457),(1292,169328482099220),(1293,169328750534692),(1294,14647012050793696116740),(1296,990909026748538976),(1298,3383607),(1300,1396198901304172582),(1301,3088695),(1302,3416445),(1305,1026935623737352288),(1306,169328750534676),(1307,3514709),(1310,113945870567539482871308294),(1311,545000430460338208),(1315,1387137825644060713),(1323,60755311598650549368701024),(1326,977365239832690760),(1329,3547445),(1331,50583239565331),(1332,3449209),(1334,855784546662293651),(1335,119860459159610),(1343,292170473846215003929512673288),(1344,18740379584583234373206036),(1345,138550612820068),(1346,977391630326628438),(1347,833265447134494760),(1349,8412440461270913384512),(1353,833258850064728116),(1356,3726535070953660391469),(1361,14020088513050138288157),(1362,1711436585125978141),(1363,55616491376532992417751176),(1364,1531271707766587412),(1365,1697910392007295008),(1366,37783433354926297895436300),(1370,828762947555868816),(1373,1396149973036736550),(1374,14295203960),(1377,1387138925356941332),(1381,208915598639163),(1384,88521357598816),(1389,1535756613347213332),(1392,3726625153941189836805),(1394,12987070831176964505632),(1397,25233924183),(1398,186923151433795),(1399,25233924151),(1402,1711436584656273453),(1416,1531340431739609141),(1417,68915450200581002192322588),(1419,8412539553111730233465),(1432,11585104753182225391642),(1436,208915598639155),(1438,3726656680787848871941),(1439,37782326356633139330547744),(1440,1076461477756739720),(1450,14351864145614343290884),(1452,4612140932570844381229),(1454,1703885825068828578298268649308164),(1457,954846687443263509),(1458,96725650673923516201844767),(1468,562985691509088301),(1470,3514649),(1472,12483649703),(1474,855785096552456355),(1475,12544168821175362166809),(1479,14499591243684718878724),(1480,968378385771700377),(1482,102762421346442267177754644),(1484,102762421346442267177951261),(1486,84628386469267435451236372),(1496,15384998935372285378580),(1498,11437373172956055093273),(1499,12544240884268099280916),(1500,37783433354950489835978772),(1501,792726454291169289),(1506,169328482099236),(1511,1603406818917769252),(1515,11068816619138860818468),(1516,4612235510914080219156),(1521,9297974253752610160668),(1524,55616823422429918951276689),(1531,2398355982999265525792),(1535,1711436584387567645),(1537,563000536660877337),(1541,4612217496515839189062),(1546,8412670144302153113621),(1554,563017031751745628),(1559,102262634897459),(1560,4612231004563391750185),(1562,12618104419007823659030),(1564,7416419872882549883033),(1565,169334790332466),(1566,1878069770264944708),(1568,208915598639149),(1570,1878047778421514265),(1574,208915598630997),(1578,1531274456680013844),(1584,11437661434118532382758),(1589,1441205211435032607),(1590,1135009372893569078),(1597,3136225745947647483926),(1604,4381530368342877992108847482986632),(1610,25502392427),(1615,1711436585126076507),(1616,1441205211434917905),(1620,208915598680155),(1628,130869429954477903000576008),(1631,563003285439946777),(1633,208915598762029),(1639,30528587061584316315639828),(1642,65288746528717261757423752),(1644,792726454156722215),(1646,175926222757905),(1649,4612231007312170688537),(1651,64382716314359581811826824),(1652,208915598762085),(1653,15385147566806989971476),(1658,7416406365932159795353),(1659,12618253054838091456582),(1663,973123632967559884220785664006),(1669,169330495365139),(1683,2398342472200383283220),(1684,3210116308882340356121),(1688,1657385143259897873),(1691,4381530368342878032642343640907921),(1695,3579060210200035606557),(1697,1441256888481456169),(1701,2287643992258494275606),(1703,1711436584656314445),(1708,37782658519623655907237908),(1709,90673532134729138473115660),(1710,309515538777341526818572050452),(1716,15302459433),(1725,11437373172956055117849),(1730,1867817),(1731,125355600846948),(1748,1441187618846335024),(1750,15302459513),(1776,139103052955676),(1777,15302197368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70c3b6876106f1 0x1df415e842f16ca 0xec1f8868f01ba 0x286206ec3510016) (w 0x28242ce837910ce 0x27e43be877f144a 0xd44005803b0482 0x4a600c896081d7)) (q (w 0x17a062c0c509b5 0x112c231405f872a 0x4ce1cc81708263 0x9f2097c685025d) (w 0xd4c2e5413586b2 0x18e01d8062827f 0x23aa0a0c6850a79 0x114438e414988a2))) (q (q (w 0x53e20780268297 0x9a0a8c409004d 0x107c01341598842 0x5a6208802682bb) (w 0x9a0b8c413004d 0x106c0134183883a 0x6360c68060804f 0x1820c7c18f00c1)) (q (w 0x6240304187830e 0x62e0c580608313 0x1820c8c19100c1 0x167c030419f8b42) (w 0x2460488060834f 0x182087c10f00c1 0x40c030410b8216 0x6b61ed80608207)))) (q (q (q (w 0x1820d9c3e300c1 0xf5c03041bd8796 0x74e10980608387 0x1820eac21100c1) (w 0x46403041d7842e 0x43608680608233 0x182042c08500c1 0x224030408d811a)) (q (w 0x7a610380608113 0x1820f7c20500c1 0x166c03041f98b1a 0x80e1f3806083fb) (w 0x182102c3e500c1 0x6dc03041b98372 0x6ee0dd8060836f 0x47a030c1b500c1))) (q (q (w 0x6741f6411f833a 0x6d606281be833b 0x81e366815d015d 0x8260a287410b0d) (w 0x84605780391321 0x84e28184690945 0x1d4283808901a5 0x8960ea80ae842f)) (q (w 0x23ca115c5c112d1 0x93414e803904fe 0x4340bb4231847a 0x143428e423980da) (w 0x99e04680468493 0x158a134c66f0251 0x1d428542758b82 0xf0203ac49f0932))))) (q (q (q (q (w 0x159a13ec1bb05ae 0x484418428f8322 0x6ee04481ba8533 0x4f466a81b10715) (w 0x153c03b84d90536 0x67c35541b184f2 0x74c223419f8366 0x14dc35542798742)) (q (w 0x2b6c5ca429d8366 0x1a2214fc24d01fa 0x5a405742a39556 0x6b422342a982e2) (w 0x1c415442b78436 0x254c2018938857b 0x59a165c35306a2 0xfa42f542cf87d6))) (q (q (w 0x13bc01642d784fe 0x24e430489eb0d0e 0x17fc30b88d90502 0xbae0c683be85bf) (w 0x484095883113b1 0x1fec512826f0eea 0x223c140893915de 0x9940d6837085e7)) (q (w 0xbcc48d839b17c6 0x269430489eb05be 0x185c46c827b0c2a 0xac2132c88f0bfe) (w 0x18244f582650ce6 0x9ee08187a884cb 0x59c3ba812100b1 0x25b45128a630742)))) (q (q (q (w 0x138400387fb100e 0x19cc03b86751236 0x9fc140893904ca 0x18244f585ff04de) (w 0x18544d2861711b2 0x20040818aa680b3 0x1f3c4518c390fb2 0x25b450a83a102ce)) (q (w 0x138400382d70ffa 0x3242ec89cd1236 0x19244ec867300ee 0x11f461a868684cb) (w 0x1ec449c812b090e 0x2bac4b687fb00be 0x19d433e891b0016 0x19244ec8265111e))) (q (q (w 0x18244f585ff00b2 0x18544d2861711b2 0xc04396828c80b3 0x1194561837b0f16) (w 0x1edc0e58a630ece 0x4ac0a08c3500c6 0xb1c0a0c0f90a1a 0x3e405087bd1552)) (q (w 0x24e4343867d0a1a 0x2c4b6805f0596 0x219444786751236 0x19244ec861711b2) (w 0x18244f58615134a 0x28943fb405f8bfe 0x2bac50587fb01ce 0xbba0e5c3510cfe)))))) (q (q (q (q (q (w 0x1b4c2434265880e 0x1ec41f081cb02de 0x282c3fd80e701fa 0x154448d835115d6) (w 0x32449c867f00b2 0x17fc13289d900ee 0x185c46c8673139a 0x18544d2860913d6)) (q (w 0x9fe30489eb0cea 0x2e3a146c6091505 0x1b742868b870f7a 0x2dc3398065139a) (w 0x29fc56181570056 0x2854504835113d6 0x1dd43b28b7d0ebe 0x8544e640b78256))) (q (q (w 0x246c13f888f01f2 0x19fc05b4215851a 0x2dc04b89d8816f 0x24e4146891b042a) (w 0x223c02f826f0502 0x23644d2805904fe 0x18242ff86170c2a 0x11f467b816e80b3)) (q (w 0x19fc34f893880bf 0x28b453486890cae 0x2ad205bc77f0f02 0x2ba0b2c16503aa) (w 0x6241df42158112 0x14cc352427f80d2 0x7ac654898710b6 0xa342bc8886851b)))) (q (q (q (w 0x32a40f5898710b6 0x43c08d8028851b 0x4961b081248237 0x361a13fc18304fd) (w 0x27a401482cb9626 0x19fc3448491084e 0x27a4092898710b6 0x1dcc536877885bf)) (q (w 0x24cc1c985c1102e 0x109c01483cf05be 0x8142c08c2485bf 0x4e433e8779102e) (w 0x27a45c8838713a6 0xb7c4a6868f0032 0x109c0148393024a 0xbde01c8b1685e7))) (q (q (w 0x285c17b882d11a5 0x642c08acb1036 0x109c0ac83ef0052 0x27a417982cb05ef) (w 0xa409282df129a 0x46c1b842cb884e 0x2bac4e94205840a 0xbdc40a8b9114d2)) (q (w 0x96410285811596 0x27a409283930596 0x253421380290032 0xc6c67a420585be) (w 0x185c21688d303ca 0x24cc1f8819b1b5a 0x216c16f894d040a 0xa409289e9130e))))) (q (q (q (q (w 0x181c4d441e5884e 0x792102c93310b6 0xc341c241e58cee 0x26544e94259877a) (w 0x3941f781210276 0x9543bc818d077e 0x330c1b8845504c6 0xacc0c28083189a)) (q (w 0x28943d88a17145a 0x1fec40387fd129a 0x216c06b8aef16f2 0x53408d81e5130e) (w 0x6421382bb073e 0x5945f4820681cb 0xe7c1c3860102b2 0x98c12a87788277))) (q (q (w 0xa861c082a082cb 0x267c41b8575075d 0x214023860508ae 0x2e14425894d0ef2) (w 0x5941b882a10566 0x4e410381d500e2 0x2a4286813b027a 0x49400c80e51266)) (q (w 0x109c08d82bb073e 0xa2042c67709aa 0x21621380850cee 0x87c141808b0475) (w 0x1de40898605133e 0x25a43668b850272 0xd844c385c108fe 0x19c44f58019010a)))) (q (q (q (w 0xa430b88d3073e 0x1d72045c4270cee 0x28b40f981e70106 0xcac0c2868d0d16) (w 0x2bac05b8c250ffa 0x2de33f80d70b02 0x24cc33f84910d11 0x21433889eb0116)) (q (w 0x14ba045c85b130e 0x36a44d0837902fa 0xfc41ac80b71662 0x1a3c00083730cfe) (w 0x2e446a188d2816f 0x109c01489d30152 0x206c50b80b71266 0x11d44078a2505c6))) (q (q (w 0x27ac045894d0b02 0x21433b80190ce2 0x2bac42d898703ca 0x22c23a881514d2) (w 0x6433889eb0b02 0x13540f280850cee 0x2161a382a88053 0x11041a5830b0ac5)) (q (w 0x88c4a2408b887e 0xa44b382a9016f 0x22a06bc9e91b0e 0xa44b380d7136a) (w 0x110419e899c8117 0x5a44ce40d7887e 0xaa2072c02912ce 0x3942238113868a))))))) (q (q (q (q (q (q (w 0xa44b3808b01ae 0x35e0eb80ae8117 0x2532028c14f00a1 0x1e240f48bff077e) (w 0x10fc220833d0e5e 0x111a072c02912ce 0x25341a281e103ae 0x28b407281510552)) (q (w 0x24cc33f8aef0ffa 0x22c014896700a2 0x18ec0af40e593d2 0x78420b8ca906f2) (w 0x5444a6868f06b2 0xa44b3898707de 0x105a08dc9e90cfe 0xc144dd41398c66))) (q (q (w 0x33409c894d014e 0x28b408d843f0882 0x1fec3fe8a2505c6 0x144499867f15de) (w 0x27a4045802912ce 0x13c499405181ca 0x29e02789668117 0xf62066c9330052)) (q (w 0x3344f4867f0272 0x259c02883c7129a 0x28ac1bd40518052 0x1b940c480ae819b) (w 0x46e0c6806081cb 0x55209cc08d0ef1 0x2440df413b80b6 0x7f429d4155834e)))) (q (q (q (w 0xe6c6c3416583f2 0x27a4014896700a2 0x14630a899e8053 0x24ca014c0290249) (w 0x245407e804f0722 0xa7433789c70052 0x274a092c6970cf2 0x1c5c44480b50b86)) (q (w 0x24546d686150a06 0x22c2cc86170052 0x67c39b83cd129a 0xa42758914816b) (w 0x2d434b86790aee 0x14ec0cf86970cf2 0x315205ac641024a 0x30c4a841258142))) (q (q (w 0x5f6154858682d3 0x234c0cfc61710f9 0x49607c812483cb 0x5600a82c30a55) (w 0x79405a86a9026d 0x7960a8801c816b 0x4ac0928b9d1425 0x159c11b883083cf)) (q (w 0x81e1c8887c83e7 0x2224014891501f2 0x22e320808b016a 0x2d62e385511b59) (w 0x2c44483e1052a 0x22c4b38029122a 0x19bc003421f90fa 0xa443e821f046f))))) (q (q (q (q (w 0x81a11dc08b12ce 0x8ec014891501fa 0x1c0c02a8968840f 0x81c49985c104ea) (w 0x2454005888907aa 0x234c04589670052 0x11244a64055833e 0x8ec48a80fd00aa)) (q (w 0x156320802910fa 0x67e14a83e1094d 0x24541a880fd1415 0x87c43e86410052) (w 0x81c04c8932840f 0x27e41f789688133 0x8f41b28a110f02 0x36b42ff88d312be))) (q (q (w 0xd4c10389330c2e 0x222443e8099129a 0x245404589670016 0x21f202ac0550052) (w 0x259c0148055046e 0xa4c3bf40558116 0xb8c0af408b905a 0x349c1fe87510ade)) (q (w 0x37431880ff146a 0xd4c04581090382 0x1dfa04cc00b0d1e 0x26206ec82d011e) (w 0xcf4072409987e2 0x4040a88443068a 0x259c10d815f92ce 0x5e407382e48383)))) (q (q (q (w 0xaa404481bb037e 0x245434783530202 0xfbc02a89eb0052 0x24543118d86840f) (w 0x259c02a89eb0052 0x271c4118206843f 0x86c0e0894d043e 0x361a0e0c9e912ce)) (q (w 0x86c0e084430682 0x7064f489670202 0x234c1a18a330f55 0x9c05780890c2e) (w 0x22241f089e90306 0x9e01489150016 0x27ac4c3885b0131 0x64014891500aa))) (q (q (w 0x234c1a18b168307 0x245400588890c2e 0x5640ae80af0052 0x9c4a681831266) (w 0x63409c402793d2 0x4e603481b9037e 0x386070810d0ef1 0x1dcc07081650271)) (q (w 0xd92070c3e100d2 0x3bc2b7857d0296 0x282c6128a6301fe 0x14343fd88070d82) (w 0x216c46980a915d6 0x222402a89eb0076 0x185c01489150016 0xd4c34781831266)))))) (q (q (q (q (q (w 0x6401380e1129a 0x22244f4805513d6 0xa448a81c10016 0x9e4118a208033) (w 0x2c44483e10032 0x6601489150382 0x1de2070c18904f9 0x42e09c810b0232)) (q (w 0x1a4a089c1130881 0x1ad41be8081047a 0x222460a872f015e 0x57c0e981d703d2) (w 0x40401489150076 0x259c4f489c70aea 0x20600c805513d6 0xec04089731299))) (q (q (w 0x1544f58029122a 0x2064f489c70032 0x466040839d0215 0x4640eb81e90135) (w 0x259c08081510ee6 0x4e627b853a8233 0x259c0808155037e 0x1b640dd40818102)) (q (w 0xff451a85690ea2 0xaa4044808101ce 0x2534347835307de 0x27ac01489150232) (w 0x161c4b3810100aa 0x2040eb817c8103 0x1a41df408192ce 0x2bc03482328233)))) (q (q (q (w 0x4e20aec1d503de 0x1c1c4810b02aa 0x2c444801913d2 0x1a401489150102) (w 0x7bc04d410b85f2 0x2224034810b03aa 0x20401489150016 0x10bc40d828c8137)) (q (w 0xfc40cd8da90172 0x261c42d8933040a 0x145c48a805513d6 0xa400c89e9000e) (w 0x42e04d894d0102 0x222408583991b0d 0xa448a80810016 0xc842ef413993d2))) (q (q (w 0x28b42bc8b6509fe 0xdac1718a170172 0x1fec40387fd184a 0x1a3c1a9803b15d6) (w 0x2e42a189d28173 0x261c42d810b0272 0xe2428b805513d6 0x222400c89e9000e)) (q (w 0xa448a80810016 0x27a200cc09b129a 0x644c3885b0f6a 0x24cc1a8805513d6) (w 0x2064e38029122a 0x9a04dc5751881 0x444469402783a6 0xa402a89eb0c2e))))) (q (q (q (q (w 0x9e00c89e9004e 0x27a441183e10169 0x6646d640b58102 0x1744e980b98bfe) (w 0x9c4b380b513d2 0x644c3885b0102 0x9e499805513d6 0x28243fe868913d1)) (q (w 0xd4401d89c71076 0x17601489151112 0x86c028854b0b8d 0x2c4b389e91046) (w 0x602028c029122a 0x1a2420b863b0c56 0x14402e40818076 0x1bb44f440519112))) (q (q (w 0x216c013888900a2 0x1544f58019130e 0x9e4998029122a 0x6416285ff0455) (w 0x27a457587fd145a 0x9c00588890152 0x245402a89670576 0xd1c21e40518052)) (q (w 0x10540de80e503ae 0x22244f486a1129a 0x1440a78489072a 0x24544c3885b0576) (w 0x6402a89eb0052 0xeac06e4019804e 0x1462c08c02804f 0x2fa02ec09d02f9)))) (q (q (q (w 0x1544f5801910b6 0x148204ec029122a 0xfbc0b7856307d2 0x8a41bd8abb0242) (w 0x3b407d80770d72 0x28645e28dad01ce 0x6bc2ff8a110ec2 0x6401d898710b6)) (q (w 0x27ac1a882bb0516 0x271c2a689e900aa 0x24540058889013a 0x180c32640b58052) (w 0x14c440d8a1719ba 0x3ec1208a1d0c86 0x28645e2812f01da 0x2e4508876113a6))) (q (q (w 0x261c42d8633035e 0x1544f583510032 0xa448a800b1112 0x27a404e89c7016a) (w 0x11142da82a8813b 0x271c1d08a8b0a9a 0x39c07880fd1112 0xaec00c8029122a)) (q (w 0xaec1a0839112ce 0x24544f4809d12ce 0x30c0ce40b58052 0x1540148019026e) (w 0x2d404e89670576 0x3c4505409d9266 0xd4400c809d1112 0x24cc014891513d2)))))))) (q (q (q (q (q (q (q (w 0x94c12f8778813b 0x1de408a8132816b 0x154405a81b10676 0x640ec89c719ce) (w 0x1dc4f4805513d6 0x245400588890732 0x1ba404e82bb0052 0x25342e08384816b)) (q (w 0xa044af823d0fd2 0x2c44483990bfe 0x1544f58029122a 0x27a404e82bb016a) (w 0x27604e80a70dd2 0x22841518653147d 0xec4b381f713d2 0x2742bd8029122a))) (q (q (w 0x29e02a89eb0032 0xec1e481e11299 0x2746718889026e 0x27ac48a80190576) (w 0x2224088802900aa 0xa448a801919c6 0xaec04e805513d6 0x85200cc9e9014e)) (q (w 0xa60df823304fe 0x156119827f015d 0x378c04ec6090031 0x171c18b8586814f) (w 0x4142e640b5828a 0x15441f48521015e 0x2d608280b48173 0x25aa06ec9a30aa2)))) (q (q (q (w 0x77c52b40ed813a 0x17ac189842281f7 0x5c49b410b8ac6 0x4c48c801793e6) (w 0x22428387aa8223 0x9fc1198039015e 0x15208ac06907c2 0x1824088405580d2)) (q (w 0x4ce14580d48223 0x2232088c1110c12 0x4a430481378002 0x29c07681110273) (w 0x4dc09441118032 0x43c41b86e8826f 0x322452b415587c2 0xa920afc0770aa2))) (q (q (w 0x34dc0e480ab069a 0x1dc2a880df02be 0xfbc5a085628157 0x2ac0f185210862) (w 0x206c4d18a1700ee 0x5542c08af50c16 0xcb400b89191526 0x27cc0768019014e)) (q (w 0x1824053828b01aa 0x17e400c40ab8032 0x182c4d1803d02ab 0x2a400c80171232) (w 0x44405580a70a52 0x2a600c86090252 0x3b405481390031 0x5142f085868153))))) (q (q (q (q (w 0x20342b381910316 0x80c14a86ab0c7e 0x275c66780dc8157 0x4c48c893701fa) (w 0x42f681330156 0x2d62a380b48157 0x182400085ed0156 0x2a407681290032)) (q (w 0x67c2f640ab814e 0x8bc096896481bb 0xfbc1bb837905f6 0x37403f807d0b0e) (w 0xb34169860b1346 0x1d5c512874b025e 0x93415f83510ea2 0xcb400c862f0002))) (q (q (w 0x210434288611316 0x2ac06a893713ae 0x29c07681290516 0x2b4407d407d8152) (w 0x1fe2c381450172 0x42f680b500f9 0x182405480ed0252 0x5c0a1407d8032)) (q (w 0x29c145801901aa 0x27403e866f00fa 0x1f6009888c802f 0x275a02ec54500b9) (w 0x2a6090812b081a 0xfbc0a88c2f1769 0x2d615783b48157 0x2e610d81010885)))) (q (q (q (w 0xaa444680230d9d 0xbec0ed40dd802e 0xddc1d883150c6e 0x1d7c1718a37102a) (w 0x1d443ac8a11024e 0x25d463d8c451392 0x262c4e5840b08b6 0x5341ac868f10c2)) (q (w 0x208c3b840fb8076 0x1744d180fb0a7e 0x18a40bf40fb8162 0x3564088c22f05f6) (w 0xddc1d88aa30c6e 0x289417188150b02 0x2a43a88a111396 0x3ec0788d4b08a6))) (q (q (w 0x262c1cd89190076 0xa2c23c83590d1e 0xadc07d8918824f 0x2a8c31b811081f7) (w 0xb8c40a83770762 0x1d4450889cb144a 0xec6a584530152 0x1a3c4c58919033a)) (q (w 0xed2054c95106b2 0xb8c1d882af176e 0x5ec35186d5101e 0xd6434780f30b02) (w 0x2a41ec81a30c72 0x262c09380b701f6 0x2544145847910c2 0x5e40dc40fb8162)))))) (q (q (q (q (q (w 0x272c07383b31046 0x177469487ef0e4a 0x10d405589190ebe 0xaa411183ef0736) (w 0x5444a883590d1e 0x2ae14584790256 0x24646bd82e10a25 0x2d2088c101056e)) (q (w 0x1c940bd83b10b06 0x2ed4347875f0ec2 0x2dc08880a907b2 0x37407d89d70156) (w 0x25443ec80b106b2 0xfbc0a881710552 0x5c23c88611316 0x161c053828b0032))) (q (q (w 0x10fc107830a8153 0x185448440ab8882 0x1c1404e80a8816b 0x2e61a080b88153) (w 0xaa446b80231ad1 0x19c41d34023802e 0x161c04e80a90046 0x1722011c017009e)) (q (w 0x272a06ec7710aae 0x275c48c8937024a 0x15a430480fb90c2 0x19bc1cd83950bda) (w 0xaa421d80dd0742 0x3762c3866f0742 0x6fa088c6090209 0x1ba208ec1bb023a)))) (q (q (q (w 0xaa408887710a8a 0x8c00c80dd0b0e 0x272a011c0a9002e 0x275c48c89371a52) (w 0x2ac2b140dd8c12 0x268a055c0b70552 0x17b42fc860b00fe 0x6401180a7013a)) (q (w 0x15142e3407f8152 0x37430581051346 0x182405583ef07ba 0x13c03f80190b0e) (w 0x5c0548023014e 0x161a03fc0a90cde 0x29c055807f086e 0x34a00bc0170046))) (q (q (w 0x222a011c0af00a6 0xd9c5ae80db01b2 0x285c5318b6509fe 0x283c407881b05c6) (w 0x90c01d83530d1e 0x574014407f849e 0x2a66f086aa8053 0x1a00ec5c10039)) (q (w 0xa2c23c40ab8ce2 0x1a41c48028816f 0x2f14071806e81a7 0x342c23c898b10c2) (w 0x206c50b8a6309fe 0x1be316828b0c9e 0x34c0d384f71019 0x254403f810881a7))))) (q (q (q (q (w 0x11e44c5886101a6 0x18b4145806f0252 0xa42037c07d1232 0x206c23c898b10c2) (w 0xa2c037857b0d4a 0x5c03e89190c5a 0x223400c80ed014e 0x2744f980190c12)) (q (w 0x182414585b080df 0x3b400c806f014e 0x7540f780ae80df 0x268c4ff89d680ff) (w 0x43408187a081a7 0xbe46f0802901b3 0x17dc23b40298406 0x540238b810622))) (q (q (w 0x234035825f0a56 0xbbc37440db821a 0x275c2b3818b01b6 0x2fdc01c8cd881b7) (w 0x97c0df81e303de 0x376086808d00d6 0x6e2071c6911269 0x892081c1ef0316)) (q (w 0x63c08581b907d2 0x40c01c87f30f42 0x37843ed80290406 0x15cc071403980ee) (w 0x123c1138751025a 0x39c06c8a351a4e 0x2b84430898b0076 0x1ba2071c3510a1a)))) (q (q (q (w 0x36c06e80e30072 0x18fc3ed8de10ab6 0x80c1b980170032 0xa44a883f10252) (w 0x2a4076806f014e 0x246405e806f0406 0x2ac03780ed00fa 0x19bc03780ed002e)) (q (w 0x9a2014c20900de 0x3b403780290002 0x2e6402080d28053 0x9a400989191146) (w 0x262c43082910f5e 0x5c014806f0032 0x17e4009891901da 0x19bc09b40138032))) (q (q (w 0x4e076806f0026 0x1bc009866f0155 0x2da009c0ed002e 0x5c0098671046e) (w 0x4e076806f014e 0x1345e7800f13e5 0x1d443ab8a250fba 0x25ac3178373057e)) (q (w 0x246423c8019049a 0xa600980a70516 0x63440d86990785 0xd8404987a10c9e) (w 0x18201cc371047a 0x2ab40bc81e300f6 0x15d434786df167e 0x25441f8835913e6))))))) (q (q (q (q (q (q (w 0x8f413182550072 0xcb4317801706e2 0x2a1c08780190252 0x25ac01480a70516) (w 0x173c13b40398026 0x1a142c9837f0e62 0xab452e81210a6a 0xec40bb816d0556)) (q (w 0x78c0ff81eb00ee 0x2cfc4d18a2505c6 0x182c347880f102a 0x27cc4308a0f0aea) (w 0xacc4a883f106b2 0xa2c543810f0072 0xcb43178017014e 0x4a4014896b0026))) (q (q (w 0x4a4000888d0032 0x11e4014867712d6 0xdfa014c0a70516 0x1824014403984de) (w 0xa9c1de40298032 0x25443a581c3059a 0xafc1f783f10eae 0x246412680291532)) (q (w 0x4c19680190c5e 0x29c145847912d6 0x1041b088408083 0xa600c86090052) (w 0xa2c23c835b1789 0x10648c824d03ee 0x62037c0cf13e5 0x4c05380170082)))) (q (q (q (w 0x19c400c86090052 0x10403780288083 0xcb400b80190c5e 0x4e076809d0026) (w 0x9e2014c1210275 0xe840d98441010a 0xe24500404183a6 0xe6090803880df)) (q (w 0x4c020c04111ad 0x11e42058ac280fb 0x26644e540859232 0x2f1423c40938816) (w 0x75c15440a79232 0x6b4054c43f088e 0xaa40f484408157 0xe6c05583470fb2))) (q (q (w 0x1eb2055c8d7035a 0xe8446b40bd8af6 0x120c478804a819f 0x268c4eb8a5d00ee) (w 0x5c28b829f008a 0x9340aa8013084e 0x24641a9871f0032 0xc2a022c07d11ae)) (q (w 0x1a9c02184410696 0x25440a88057079a 0x10e00980cf008a 0x1924137829910a9) (w 0x22044eb860b1346 0x5c28b80f9010a 0x55400c8919049a 0x1c7c23c8043111a))))) (q (q (q (q (w 0xb4418f82b88087 0x4c4001803105a6 0x1b1c2f387450c16 0x33a464f80038cbe) (w 0x145c34e8a0f1a9e 0x1d2c3ee88150126 0x1d5c5088639146e 0x29c4c589f30eb2)) (q (w 0x93400980170742 0xc602180191232 0x1e5c54284811815 0x1474365817706be) (w 0x19942e885d300ee 0x1b54305851b1346 0x3bc07f880f102a 0x1a3c6ae86a301ce))) (q (q (w 0x262c126803b02aa 0xd4400c863910c2 0x27cc00b857508f2 0x1d345eb83c0808b) (w 0xc6c3ec881b0312 0x5440de843d0d4a 0x5c2ba804512a2 0x27cc00c8639049a)) (q (w 0x1ba2022c01303a6 0x74c02289cb00de 0x279c00140458026 0x1a746a78ce9193e) (w 0x1d2c3ee8815141e 0x29c44687571422 0x262c4f98639008a 0x6448c824d002e)))) (q (q (q (w 0x2542001c0310086 0xc46c80c30fd2 0x6448c824d0026 0xd445ac40038086) (w 0x5c4f984790af6 0x246402180030032 0x35a001c09d1b0a 0x19c4001403183d2)) (q (w 0xc05580128087 0xbd41fd83b4808b 0x14340fa857f0d22 0x182c4d1803d0d0a) (w 0x262c00181550a2e 0x1a3c2bd801910c2 0x203c3d882e306b2 0x20643e888150daa))) (q (q (w 0x25440d180170d7a 0x10c227847913e6 0x114001801311ae 0x20c4014849c807b) (w 0x13e44eb84570906 0x3cc572865b0a4a 0x54c4d181f10af6 0x1b5c36a87d10346)) (q (w 0x1af440d88151032 0xf431789f3111a 0x55400b8019008a 0xb3a001c0430006) (w 0xa65008167067e 0xe6c2809d0005 0x11f42f78bbb00c5 0x115c0428075047a)))))) (q (q (q (q (q (w 0x15540508aa91102 0x18fc3ed81f313ae 0x11e44308de10d56 0x2464205888d1396) (w 0xf60a288d701aa 0x378435581cf0fb5 0x268c2ac816113ae 0x235c4468341007a)) (q (w 0x218423c80d51396 0x644f980410412 0x24640018101002e 0x9e201ecd850026) (w 0x9c2020c1010682 0xaa455d87c70162 0x139413d404387de 0x1c413782c105b6))) (q (q (w 0x24e41f782a91576 0x40424483a10e7a 0xf2022c1d31236 0xaa201ec0190c12) (w 0x235c1ef874f043a 0x18340018013019e 0x268a025c09d0032 0x55c5cc81211062)) (q (w 0x2ec43ac8707146e 0x15e2bb81f11586 0x1b6c51b8b9900c9 0x11ac5aa870b0eb2) (w 0xaa454080b10246 0x15dc59e81f107de 0x15c121858706a2 0x262c430888d01f6)))) (q (q (q (w 0x24dc2bb891916c6 0x3614104804f1396 0x4c01e80170032 0x2af4382809d0096) (w 0x31c264403d813a 0x111c0a882a90182 0xd041cd83d9022e 0x74c089404b84ba)) (q (w 0x19c438240578152 0x33c446403d807a 0x2a41a0886e80c7 0x4c031810100ae) (w 0x137202bc09d0006 0x5d2032c10103ca 0xaa4038829b0072 0x8c201cc44507de))) (q (q (w 0xec01c820b0bf2 0x1a3c5ec8a5d06a6 0x2dc327880f144a 0x18b4056823d0c16) (w 0x4c46b834101fa 0xf400b80190006 0xe418789508073 0x18c44680030026)) (q (w 0x94c08340398026 0x17e437487770052 0x4c00183410032 0x4c03188d71396) (w 0x15c48c888d0072 0xe601d87ac8053 0x12b405e406f8af6 0x4c03788bb0912))))) (q (q (q (q (w 0x1be01e8019002e 0xa4037803910e5 0x5c00c80570af6 0x4fc0b44029807a) (w 0xa400c803d0026 0xa400c86111232 0x298c61d80608053 0x283c36f881b02f2)) (q (w 0x10ec4a885af0112 0xfbc0a8814f0552 0xf431685870202 0xe600180130032) (w 0x4040b8872f0151 0x7a4397843e80af 0x15e08080570882 0x182400180130072))) (q (q (w 0x54416440398032 0x6840bc899712a2 0x18b4352881b0e36 0x3c467181f10af6) (w 0x4c00b80190072 0x5e014803d0006 0x5e00b809d1231 0xc00b804b11ad)) (q (w 0x64306809d0026 0x4e03987d68007 0x6fc0c6808d10c5 0x64440640178372) (w 0x660df81b90122 0xa608080e10e5d 0xe6080851901c9 0xf617c80d90031)))) (q (q (q (w 0xa025c0890f31 0x19cc001406f8bb6 0x1ce33a800280e3 0xa03ac66d0005) (w 0x18f4001407d8bd2 0x2360378464810b 0xa049c46f0005 0x1c04001409d84ae)) (q (w 0x2a62398002814f 0xb2055c83f0005 0x16a4001402d80de 0x2de3998002815b) (w 0x1ae205ec0c90005 0x210c00140c180de 0x33e12d80028193 0xa069c80b0005))) (q (q (w 0x98400140498092 0x36e273800281af 0x52206ec26d0005 0x1bc0a040e180de) (w 0x1be037809881c7 0x231a001c2650005 0x63c0db40998c2e 0x2234005896a81cb)) (q (w 0xe5c142400b809e 0xfe01f82f081db 0xd0417880890071 0x2aa01cc10101b6) (w 0x34a055c0b7097e 0x1c406d8341007e 0x9bc09080cc807f 0x1eec324883115de))))))))) (q (q (q (q (q (q (q (w 0x195205bc35100e2 0x7ec2dc86250672 0x32e40ad842901a6 0x16c23e84970c8a) (w 0xc0405384870bd6 0x2ed4230837b04de 0xa2c21380d71106 0x1b5c03889c3109e)) (q (w 0x16e03887bb0682 0xd74212826f058d 0xdac505803303da 0x28b4386805b178a) (w 0x200c51287b114c6 0x2bac3fd88070ffa 0x25ec25680b71386 0x1c44878351109e))) (q (q (w 0x2e0202dc071139a 0x36c1a082e90072 0x20c43318c608073 0xb401c862505aa) (w 0x35c324887304de 0x1a243fd8a250a52 0xfc31288a6805b 0x188a016c91b005a)) (q (w 0x164018c58f0062 0x191a01cc5f107d2 0x188c67581d301f2 0x162053c0590aea) (w 0xfc31280a70b1e 0x1a243fe802d0072 0x26c02c402d895a 0x1a243fe8a2d0073)))) (q (q (q (w 0x246a016c02d095a 0xf24235890103c2 0xd404640a78202 0x30f42a0848b0f1e) (w 0x2d42ba83690106 0xd6516891b120a 0x298c5168039014d 0x1a2401688070ffa)) (q (w 0x1ac439402d895a 0xef432d819705ba 0x5443f881e5077e 0x32416a868f1202) (w 0x115c07380d30c4a 0x24442ba834f18aa 0x1a243fe8a151236 0x223c07c81e68073))) (q (q (w 0xc44ec88a3008a 0x1b5c51282d70072 0x1bfc3fe8a15100e 0xe634487fb0f62) (w 0x12b434480350ff9 0x15d45768a3c808b 0x164035c7fd142a 0x1bfc01c80450107)) (q (w 0x12b434487fb0f62 0xd201cc05b005a 0x298c37f80a70106 0x1fec40387fd0f62) (w 0x16c01686890072 0xaf4152402d895a 0xd61a080db0e7a 0x1a243fe806b0061))))) (q (q (q (q (w 0x24b4419893911fe 0x1c425682d7005a 0xc603889df005b 0xe60e980290349) (w 0x54417c828902e6 0x11621381a9117e 0xbac3d180a900c9 0x29ba02dc87705f2)) (q (w 0x1cbc01480910206 0x16c0e981a5037e 0x39c07f80f90086 0x109c0d480450356) (w 0x28540ee88050fa2 0x1fec512804d0f6a 0x15d45168acb06a2 0x26434487fd0b1e))) (q (q (w 0x13457687b5014e 0x1ff45128a63142a 0x15d434487fb100e 0x9441a884ad0062) (w 0x21d2014c059005a 0x247c07c81510072 0x28b42c78acb0356 0x6a43448c310ffa)) (q (w 0x24e447f88bd0aea 0xa449688331246 0x12b42138071005a 0xe92014c07300ea) (w 0xd0c0d281d5018e 0x163c565893d00aa 0x1a2406d87fd145a 0x25b426187b50aea)))) (q (q (q (w 0x20e44ab84ad0252 0x1c490890306a2 0x1cc03a802900e2 0xb61fe81688053) (w 0xc648c80710816 0xc41d081670069 0xa44e585750202 0x5b2018c2d700e2)) (q (w 0x30e403b826f1452 0x2cc6ad84f0806b 0x80404a8d31065e 0x13f457285bb038e) (w 0x1c843ef80351346 0x59c50c800d01ce 0x18c4468a630e9a 0x8f43af87cd0fca))) (q (q (w 0x18cc2ce8cbf1036 0x262c430809b06ae 0x109c03889cb0aea 0x3616b83510516) (w 0xc401ac0fd0f09 0x272c2ba8937001a 0x36014891900e2 0x1952018c0ad0b45)) (q (w 0x344f940118022 0xa22006c0730052 0x12c030403985f2 0x10e08081910232) (w 0x374048811b0971 0x10c01885a3019e 0x2232021c1010032 0xa403889cb197e)))))) (q (q (q (q (q (w 0x12e1228356808b 0x11601480451231 0x74c17c80d90085 0x192413780788087) (w 0x12a4046404d8a52 0x14342d2824901c2 0x1b543c8804d13ae 0x8fc40a80ef0d96)) (q (w 0x9cc56583fd048e 0x122c02189510d1e 0x272c2ba898b10c2 0x17144f9814d00e2) (w 0x1c44e58575006a 0x11446b89371232 0x12c01489f3001a 0x27cc2ba89371232))) (q (q (w 0x3446b80711396 0x152006c0730052 0xc42b280610112 0x30200cc0690032) (w 0x25443358273045a 0x1fc07380ff0032 0x143469f878514ce 0xb5c00180db13ae)) (q (w 0x15d44c588610516 0x272c000888d13e6 0xc648c835100e2 0x262c43083ab0115) (w 0x27cc49b80711396 0xa400688d712d6 0x344b589370062 0x33fa018c0291232)))) (q (q (q (w 0x2054120864d0daa 0x31ac04d835709fe 0x1dfc2ba8785030a 0x246443080358b3a) (w 0xc403889cb1316 0x24dc006896b13e6 0x8a409a40318052 0x9cc40780c1144a)) (q (w 0x1fc00c8951041a 0x218414582d701b6 0x22344f985751316 0xec03889cb0002) (w 0x3f40738a6709ae 0xc44d1878501fe 0x344b589370aea 0xa44e5891913e6))) (q (q (w 0x218448c803500e2 0x1c44e589371316 0xa44f9800d12d6 0x27c2006c07500e6) (w 0x37c11c890b013a 0x86c1d0855100ee 0x2e410b82a88033 0x105c48040298682)) (q (w 0x213c04089468063 0x10e038803592f6 0xb6443d881f0f69 0xc42d78043008b) (w 0x16406180290c66 0xb5c03384ad0032 0x4544804019801a 0xc4888aeb0176))))) (q (q (q (q (w 0x20bc48d800110e6 0x4a448184a111fe 0xb64094402980e2 0x1e2c046403186a2) (w 0x32542b486bb069e 0xdc073801705fe 0x21e44428a0b189a 0x28545168b110062)) (q (w 0x1a2440387fd14c6 0xb5c033848b095a 0xa413583510562 0x4a417c809700d2) (w 0x2443c401780e2 0x9ac1a8801705b2 0x2601480710252 0x5bc202812101d1))) (q (q (w 0x1ec450b8a2d0e1a 0x201c3fe880301ce 0x5343448a0b0ff6 0xfe40b18010802f) (w 0x3ac0c2843307de 0x1674125877f0fca 0xd4400b400f801e 0x248c10c401180ce)) (q (w 0x12b42a480111066 0x45402c80710252 0x242a880770006 0x21da004c02905ae) (w 0x21e443d881f00de 0xac4038812905b2 0x462d7807104d6 0x1574531814b1435)))) (q (q (q (w 0x15bc2be80ff01de 0x309450587fb100e 0x258c347850d15d6 0x2522018c839127a) (w 0xde429897f00de 0x121c07387b100bd 0x2bac0e58a0b0ff6 0x4a41458031006e)) (q (w 0x52c2f1403180e2 0x15bc2be86c114c6 0x1fec40380ff01de 0x14345758a0b184a) (w 0xc44198c6d125e 0x16bc03881290516 0xc400b85488063 0x154403b800300b2))) (q (q (w 0xa400485af0022 0xb5c03380190252 0x2603884ad001a 0x5401081f90239) (w 0xaa4042808905ce 0x404279803f02e2 0x19c038834101b6 0x4600680c305ae)) (q (w 0x16406180450069 0x1c400880b50b5e 0x5600680c30012 0x185442289710f69) (w 0x2d402c85af0f76 0x1c406180150082 0x11ec48140158012 0x6630a84b4802f))))))) (q (q (q (q (q (q (w 0x8600a800900e2 0x8a4240801b0d35 0x15ac0a387690dfa 0x313464a84550066) (w 0x2f146858a1905fe 0x285c5318a2d0c06 0x1fec40387fd144a 0x25c4577802986a2)) (q (w 0x4a4493895b108a 0x12b430a814d00e2 0x1ed2018c059016a 0xc4010403386a2) (w 0x260068009002a 0x94200ac16b0369 0x86c2e340218012 0x13ec0d487c08063))) (q (q (w 0x5201ac1f903fa 0xd401885c90aa2 0x1c40808057074e 0x56006821b084e) (w 0x230c41380331179 0x16430b807113be 0x8400480150067 0x2bac01c88ce802b)) (q (w 0x22f40378029117e 0x133446088c3104e 0x1c42458129095a 0xcc04c80590c2e) (w 0x340048021002a 0x1a2422f82ec8013 0x5648780d710e6 0x310440a8a6909c1)))) (q (q (q (w 0x243c2c084ad002a 0x1244575401580e2 0x240c00b80031222 0x1c44878009002a) (w 0x246c417890511fe 0x20da001c251016a 0xe440738b630742 0x4a44ce86151336)) (q (w 0x34a00ac2d700e2 0x1b4455284570c4a 0x284440a858101fa 0x284440a82b48043) (w 0x54235802108d6 0x1c40ec892c802b 0x2402c800d002a 0x1c44ef40158006))) (q (q (w 0xc00a805903b2 0x7f400f40038012 0x1d403980028013 0x560fe880c8007) (w 0x12ac2b3856901ed 0x268c17d822f02f2 0x20c455d83b10766 0x48451282e3146e)) (q (w 0x31ec4eb87510eb2 0x2c434781cd12ea 0xfbc0a882a912a2 0x1c44e5898b0b0e) (w 0xc49b8351001a 0x29fc015808c803f 0x1e4c137875b10aa 0x38c23e8481090e))))) (q (q (q (q (w 0x4ac050857d170e 0x21844eb80fb0a1a 0x24dc1a8803b1396 0x2464038840b111a) (w 0x3402e848b0006 0x15c00883a68043 0xaa4282880c8023 0x172400680030b0e)) (q (w 0x18cc4cb85690053 0x86c06189510022 0x7c038840b001a 0xc0108919111a) (w 0x1c44e5888d00a2 0x171a008c0031232 0x54018401f83f2 0x8842a8801f0006))) (q (q (w 0x39200fc011001a 0xe8411a80ab01b2 0xaa406580d10006 0x8840fc85c90b0e) (w 0x172406284d7001a 0x34008822103f2 0x7e001801f1346 0x34110800d0051)) (q (w 0x7c00a801f0022 0xb2008c00d0006 0x1c44e580fd0b02 0xc4f989190022) (w 0xa3c4a8401180e6 0x262c430891900de 0x25ac0fc89f3126e 0xc03889cb0022)))) (q (q (q (w 0x1cc48c80bf001a 0x25ac4f9893710c2 0x1c400189cb0022 0x218405f8918802b) (w 0x1a401e401f80e6 0x18cc196800e8043 0x254440681fd0042 0x262c430891900de)) (q (w 0xf8400a89f3126e 0x444b58001111a 0x3400180711396 0x7c49b400180e6) (w 0x25ac03889cb0002 0x1d400189f30022 0x24c06e807c8003 0x3602780008007))) (q (q (w 0x1172007c3e9050d 0x1ff41408a150c92 0x1c34484c310f2 0x5c01d82b10002) (w 0x4600680710252 0x36c1c681590421 0x30d45888a3d0242 0x1ff43d88a150dfe)) (q (w 0x11f40178aeb0ff6 0x4a414087cb012e 0x56038800f0076 0x5430b84cd10dd) (w 0x5c15880010022 0x64038800d0252 0x99a008c071001a 0x24c036810d01ba)))))) (q (q (q (q (q (w 0x53c0de8258802b 0x3d403b80bc802f 0x130a00fc2510033 0x74461a4007800e) (w 0x1f143b484810036 0x313417f86c50ad6 0x1ff43d88a2d192a 0x230c4678aeb0ff6)) (q (w 0x6424585f50c2e 0x16400c80990076 0x34094801f000e 0x4008801900e2) (w 0x2462003c07500e6 0x2e00080070016 0x1c000814f01d9 0x18940738bb88023))) (q (q (w 0x374001868f008e 0x444a880870126 0x4009858b0fae 0x1c400389cb0aea) (w 0x44013896a8023 0x218441289d70a1a 0x406a89cb1316 0x1c4f9891900e2)) (q (w 0x22401140118016 0x28c1a28507023e 0x8840bb80df014a 0x1c41cb80130fae) (w 0x2ce2009c0010aa2 0x148c1b386d5102a 0x21c01140198da2 0x29405183450a0e)))) (q (q (q (w 0x43eb82210026 0x1e8400e80088027 0x2617c80690042 0x12dc3fc81870f41) (w 0xcd405880af027a 0x218400489510642 0x534000800701aa 0x10cc00780150a42)) (q (w 0x400380d50666 0x12dc3fc81928013 0x560038001027a 0x15440298667015d) (w 0x65402480028037 0x115c00d84b7002a 0x16041fe89510032 0xfbc0e2800901fa))) (q (q (w 0x23c3bf882d0866 0x25ac00785210666 0x17d44eb850d0026 0x272c4c588610022) (w 0x1c448c800101aa 0xe005800713e6 0x2600384710001 0xab415780e10b55)) (q (w 0x4400b89508023 0x1d3436a82cd03ba 0xca440d881510be 0x3b4012809b0c66) (w 0xe5c004850d029e 0x914245803b10c2 0x15d448c800101aa 0x2603880071396))))) (q (q (q (w 0x140f5809f052d 0x1cd42168ca111aa 0xc9c139859d0efe 0xdcc2ba800912d6) (w 0x1c44e5898b10c2 0x246400080d5048a 0x28445234005800e 0xb3455687490cc6)) (q (w 0x129401182fd00f6 0x91405780b10a0e 0x2032004c521064e 0x540ca806d0426) (w 0x17040e28009096e 0x1dfc4a8842d11aa 0x14842ce87e90c66 0x25ac00783270692))) (q (q (w 0x9140028551001a 0x21841b9800b0006 0x35414589cb1316 0x27cc03889190002) (w 0x186406a4003800e 0x1c00189a30002 0x104807300ea 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h56 h58 h63 h64 h111 h117 h120 h122 h123 h124 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,Z779,(R Z1579 u63 63),(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨(R Z269 u5 5),Z3950,(R Z269 u5 5),(R Z269 u5 5)⟩,Z952,Z1788,(R u57 Z3013 57)⟩,⟨⟨Z462,Z4018,Z462,Z462⟩,(R u7 Z1146 7),Z2033,Z3428⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,Z1384,Z2348,Z3616⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3896,(R u65 Z33 65),(R u65 Z33 65)⟩,Z803,Z1598,(R u37 Z2716 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3967,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1020 u116 116),(R Z1869 u116 116),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z493,Z4035,Z493,Z493⟩,Z1187,(R (R Z2141 u44 44) u58 58),Z3471⟩,⟨⟨(R Z675 u30 30),Z4109,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1437,Z2375,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3913,(R u65 Z69 65),(R u65 Z69 65)⟩,Z869,(R Z1655 u128 128),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u71 Z362 71),Z3984,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1073 u69 69) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3322⟩,⟨⟨Z529,Z4052,Z529,Z529⟩,Z1219,Z2251,Z3522⟩,⟨⟨(R u7 Z707 7),(R Z4131 u63 63),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1497 u125 125),(R (R Z2461 u44 44) u64 64),Z3750⟩⟩,⟨⟨⟨Z161,(R Z3933 u124 124),Z161,Z161⟩,Z903,Z1732,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z418 65),Z4001,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1112,(R u101 Z1938 101),Z3359⟩,⟨⟨Z575,Z4070,Z575,Z575⟩,Z1288,(R u37 Z2285 37),Z3575⟩,⟨⟨(R Z754 u111 111),(R Z4150 u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,Z1541,(R u52 Z2553 52),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,Z788,Z1583,(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨Z287,Z3954,Z287,Z287⟩,Z964,Z1817,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z472,Z4022,Z472,Z472⟩,(R u71 Z1163 71),(R Z2060 u120 120),Z3434⟩,⟨⟨Z628,Z4092,Z628,Z628⟩,(R (R Z1391 u89 89) u123 123),Z2356,Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3900,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z814 1),Z1614,Z2758⟩,⟨⟨(R u71 Z328 71),Z3971,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1024,(R u37 Z1876 37),(R u122 Z3202 122)⟩,⟨⟨Z500,Z4039,Z500,Z500⟩,(R u56 Z1195 56),Z2170,Z3491⟩,⟨⟨Z682,Z4114,Z682,Z682⟩,(R Z1445 u124 124),Z2381,Z3708⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,Z879,Z1659,Z2850⟩,⟨⟨(R u71 Z366 71),Z3988,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1083,(R u37 Z1910 37),Z3326⟩,⟨⟨Z541,Z4057,Z541,Z541⟩,(R Z1230 u120 120),Z2258,Z3530⟩,⟨⟨(R u7 Z716 7),Z4135,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1528,(R (R Z2485 u111 111) u128 128),Z3757⟩⟩,⟨⟨⟨Z179,(R Z3937 u63 63),Z179,Z179⟩,Z907,Z1751,(R u57 Z2928 57)⟩,⟨⟨Z443,Z4005,Z443,Z443⟩,Z1124,Z1958,Z3380⟩,⟨⟨Z583,Z4074,Z583,Z583⟩,(R (R Z1312 u28 28) u58 58),Z2329,Z3589⟩,⟨⟨Z764,(R Z4155 u124 124),Z764,Z764⟩,Z1548,(R (R Z2590 u113 113) u116 116),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z795,Z1588,(R u52 Z2662 52)⟩,⟨⟨Z293,(R Z3959 u63 63),Z293,Z293⟩,(R u52 Z977 52),Z1831,(R u57 Z3123 57)⟩,⟨⟨Z479,Z4026,Z479,Z479⟩,(R u71 Z1171 71),(R u57 Z2074 57),Z3445⟩,⟨⟨Z635,Z4100,Z635,Z635⟩,Z1422,Z2365,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3904,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z830 1),(R (R Z1630 u30 30) u64 64),(R u56 Z2767 56)⟩,⟨⟨Z334,Z3975,Z334,Z334⟩,Z1034,(R u37 Z1883 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z514,Z4043,Z514,Z514⟩,Z1199,(R Z2194 u44 44),Z3501⟩,⟨⟨Z696,Z4118,Z696,Z696⟩,(R Z1469 u30 30),(R Z2406 u63 63),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z887,(R u37 (R u1 Z1678 1) 37),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨(R u71 Z370 71),Z3992,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1101 u30 30),(R u37 Z1914 37),Z3333⟩,⟨⟨Z548,(R Z4062 u124 124),Z548,Z548⟩,(R u57 Z1239 57),Z2267,Z3563⟩,⟨⟨(R u7 Z723 7),Z4140,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1532,(R u57 Z2493 57),Z3762⟩⟩,⟨⟨⟨Z184,Z3941,Z184,Z184⟩,Z919,Z1756,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z452,Z4009,Z452,Z452⟩,Z1128,(R u37 (R u7 Z1974 7) 37),Z3386⟩,⟨⟨Z595,Z4079,Z595,Z595⟩,(R Z1335 u89 89),Z2339,Z3596⟩,⟨⟨Z771,(R Z4161 u63 63),Z771,Z771⟩,Z1554,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,Z799,Z1592,(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨(R u7 Z311 7),Z3963,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1004,(R Z1865 u116 116),Z3166⟩,⟨⟨Z484,(R Z4031 u124 124),Z484,Z484⟩,Z1177,Z2124,Z3456⟩,⟨⟨(R Z647 u69 69),Z4104,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1428,Z2369,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3909,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z849 65),Z1637,Z2771⟩,⟨⟨(R u7 Z340 7),Z3980,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1049 u5 5),(R u101 Z1890 101),Z3317⟩,⟨⟨Z522,Z4048,Z522,Z522⟩,Z1203,(R (R Z2220 u105 105) u123 123),Z3515⟩,⟨⟨Z701,(R Z4127 u124 124),Z701,Z701⟩,Z1487,Z2444,Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3926,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z895,Z1723,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z392 1),Z3997,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1106,(R u101 Z1934 101),Z3341⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4066,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u57 Z1248 57),(R Z2275 u124 124),Z3569⟩,⟨⟨(R u71 Z739 71),Z4145,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1537,Z2511,Z3776⟩⟩,⟨⟨⟨Z189,Z3945,Z189,Z189⟩,Z945,Z1760,(R (R u122 Z2998 122) u124 124)⟩,⟨⟨Z456,(R Z4014 u124 124),Z456,Z456⟩,(R u7 Z1137 7),Z2011,Z3415⟩,⟨⟨Z599,Z4084,Z599,Z599⟩,(R Z1364 u28 28),Z2343,Z3612⟩,⟨Z775,Z1559,(R u56 (R u52 Z2648 52) 56),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,Z780,Z1580,(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨(R Z270 u5 5),Z3951,(R Z270 u5 5),(R Z270 u5 5)⟩,Z956,Z1799,(R u57 Z3014 57)⟩,⟨⟨Z467,Z4019,Z467,Z467⟩,(R u7 Z1149 7),Z2048,Z3430⟩,⟨⟨(R Z621 u5 5),Z4089,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1388 u89 89),Z2349,Z3617⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3897,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z804,Z1600,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z320 71),Z3968,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1021 u116 116),(R Z1870 u116 116),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z496,Z4036,Z496,Z496⟩,(R u56 Z1189 56),(R Z2142 u58 58),Z3472⟩,⟨⟨(R Z678 u30 30),(R Z4111 u124 124),(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1442 u124 124),Z2376,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3914,(R u65 Z70 65),(R u65 Z70 65)⟩,Z873,(R Z1656 u128 128),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u71 Z363 71),Z3985,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1075 u69 69) u117 117),Z1905,Z3323⟩,⟨⟨Z535,Z4053,Z535,Z535⟩,Z1220,Z2253,Z3524⟩,⟨⟨(R u7 Z710 7),Z4132,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1498 u89 89) u125 125),(R (R Z2482 u111 111) u128 128),Z3752⟩⟩,⟨⟨⟨Z163,(R Z3934 u124 124),Z163,Z163⟩,Z904,Z1734,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z424 65),Z4002,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1113,(R u101 Z1939 101),Z3372⟩,⟨⟨Z576,Z4071,Z576,Z576⟩,Z1296,(R u37 Z2291 37),Z3577⟩,⟨⟨Z758,Z4151,Z758,Z758⟩,Z1542,(R u52 Z2557 52),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,Z790,Z1584,(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨Z288,Z3955,Z288,Z288⟩,Z970,Z1818,(R u57 Z3110 57)⟩,⟨⟨Z473,Z4023,Z473,Z473⟩,(R u71 Z1165 71),(R Z2061 u120 120),Z3437⟩,⟨⟨Z629,(R Z4097 u124 124),Z629,Z629⟩,(R Z1392 u123 123),Z2358,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3901,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z817 1),(R (R Z1627 u28 28) u30 30),Z2762⟩,⟨⟨(R u71 Z330 71),Z3972,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1025,(R u37 Z1879 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z503,Z4040,Z503,Z503⟩,Z1196,(R Z2191 u44 44),Z3495⟩,⟨⟨Z683,Z4115,Z683,Z683⟩,(R Z1446 u124 124),Z2383,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3919,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z881,(R u37 (R u1 Z1666 1) 37),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u71 Z367 71),Z3989,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1097 u30 30),(R u37 Z1911 37),Z3327⟩,⟨⟨Z545,Z4058,Z545,Z545⟩,(R Z1231 u120 120),Z2260,Z3531⟩,⟨⟨(R u7 Z719 7),(R Z4137 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1529,(R (R Z2486 u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨Z181,(R Z3938 u63 63),Z181,Z181⟩,Z908,Z1752,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z444,Z4006,Z444,Z444⟩,Z1125,(R u37 (R u7 Z1962 7) 37),Z3382⟩,⟨⟨Z588,(R Z4076 u124 124),Z588,Z588⟩,(R (R Z1313 u30 30) u58 58),Z2330,Z3591⟩,⟨⟨Z768,Z4156,Z768,Z768⟩,Z1550,Z2594,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,Z796,Z1589,(R u52 Z2663 52)⟩,⟨⟨(R u7 Z304 7),Z3960,(R u7 Z304 7),(R u7 Z304 7)⟩,Z982,(R u52 Z1834 52),(R u57 Z3124 57)⟩,⟨⟨Z480,Z4027,Z480,Z480⟩,(R u71 Z1172 71),(R u57 Z2076 57),Z3446⟩,⟨⟨Z637,(R Z4101 u63 63),Z637,Z637⟩,Z1423,Z2366,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3905,(R u1 Z43 1),(R u1 Z43 1)⟩,Z833,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z336 7),(R Z3977 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1038,(R u37 Z1885 37),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z515,Z4044,Z515,Z515⟩,(R u56 Z1200 56),(R Z2195 u44 44),Z3505⟩,⟨⟨Z697,Z4119,Z697,Z697⟩,(R Z1470 u30 30),(R Z2408 u63 63),Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3923,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z891,(R u101 (R u65 Z1692 65) 101),(R u56 Z2875 56)⟩,⟨⟨Z386,Z3993,Z386,Z386⟩,(R Z1102 u30 30),(R u37 Z1915 37),Z3335⟩,⟨⟨Z551,Z4063,Z551,Z551⟩,(R u57 Z1242 57),(R Z2270 u124 124),Z3564⟩,⟨⟨(R u7 Z725 7),Z4141,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1534,(R u57 Z2497 57),Z3763⟩⟩,⟨⟨⟨Z185,Z3942,Z185,Z185⟩,Z922,Z1757,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z453,Z4010,Z453,Z453⟩,Z1129,(R u101 (R u71 Z1988 71) 101),Z3388⟩,⟨⟨Z596,Z4080,Z596,Z596⟩,Z1341,Z2340,Z3606⟩,⟨⟨Z772,(R Z4165 u124 124),Z772,Z772⟩,Z1555,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,Z800,Z1594,(R u52 Z2667 52)⟩,⟨⟨(R u7 Z312 7),Z3964,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1017,Z1866,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z485,Z4032,Z485,Z485⟩,Z1182,Z2126,Z3458⟩,⟨⟨(R Z651 u69 69),Z4105,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1431,Z2370,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3910,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z859 u89 89) u113 113),Z1638,Z2773⟩,⟨⟨(R u7 Z342 7),Z3981,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1051,(R u101 Z1891 101),Z3318⟩,⟨⟨Z523,(R Z4049 u63 63),Z523,Z523⟩,Z1209,(R (R Z2221 u111 111) u123 123),Z3517⟩,⟨⟨Z702,Z4128,Z702,Z702⟩,(R Z1494 u89 89),(R (R Z2456 u44 44) u64 64),Z3745⟩⟩,⟨⟨⟨Z141,Z3927,Z141,Z141⟩,Z897,Z1726,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z396 1),(R Z3998 u63 63),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1108,(R u101 Z1935 101),Z3351⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4067,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u57 Z1250 57),Z2276,Z3570⟩,⟨⟨(R u71 Z742 71),(R Z4146 u63 63),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1538,Z2541,Z3778⟩⟩,⟨⟨⟨Z247,Z3946,Z247,Z247⟩,Z947,Z1763,(R u57 Z3001 57)⟩,⟨⟨Z457,Z4015,Z457,Z457⟩,(R u7 Z1141 7),(R u56 Z2025 56),Z3424⟩,⟨⟨Z602,Z4085,Z602,Z602⟩,(R Z1365 u28 28),Z2345,Z3613⟩,⟨Z776,Z1564,(R u52 Z2649 52),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,Z785,Z1581,(R u52 Z2655 52)⟩,⟨⟨Z284,Z3952,Z284,Z284⟩,Z958,Z1813,(R u57 Z3015 57)⟩,⟨⟨Z469,Z4020,Z469,Z469⟩,(R u71 Z1158 71),Z2052,Z3432⟩,⟨⟨(R Z625 u5 5),Z4090,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1389 u89 89) u123 123),Z2351,Z3618⟩⟩,⟨⟨⟨Z35,Z3898,Z35,Z35⟩,Z808,Z1603,Z2753⟩,⟨⟨(R u71 Z321 71),Z3969,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1022 u116 116),(R u37 Z1873 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z497,Z4037,Z497,Z497⟩,(R u56 Z1191 56),(R (R Z2143 u44 44) u58 58),Z3477⟩,⟨⟨Z679,Z4112,Z679,Z679⟩,(R Z1443 u124 124),Z2378,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3915,(R u65 Z71 65),(R u65 Z71 65)⟩,Z875,(R Z1657 u128 128),Z2806⟩,⟨⟨(R u71 Z364 71),Z3986,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1076,(R u37 Z1906 37),Z3324⟩,⟨⟨Z538,Z4055,Z538,Z538⟩,Z1222,Z2254,Z3525⟩,⟨⟨(R u7 Z713 7),Z4133,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1499 u89 89) u125 125),(R Z2483 u111 111),Z3754⟩⟩,⟨⟨⟨Z164,Z3935,Z164,Z164⟩,Z905,Z1735,(R u57 Z2926 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4003,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1114,(R u101 Z1940 101),Z3373⟩,⟨⟨Z579,Z4072,Z579,Z579⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2311 101),Z3578⟩,⟨⟨Z759,(R Z4152 u63 63),Z759,Z759⟩,Z1543,Z2560,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3872,(R u1 Z16 1),(R u1 Z16 1)⟩,Z791,Z1585,(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z290,(R Z3957 u124 124),Z290,Z290⟩,Z973,Z1819,(R u57 Z3111 57)⟩,⟨⟨Z477,Z4024,Z477,Z477⟩,(R u71 Z1167 71),(R u57 Z2067 57),Z3439⟩,⟨⟨Z631,(R Z4098 u124 124),Z631,Z631⟩,(R (R Z1393 u89 89) u123 123),Z2359,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3902,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z821 1),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z331 71),Z3973,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1028,(R u37 Z1880 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z509,Z4041,Z509,Z509⟩,(R u56 Z1197 56),(R Z2192 u44 44),Z3498⟩,⟨⟨Z685,Z4116,Z685,Z685⟩,Z1447,Z2389,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3920,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z882,(R u37 (R u1 Z1672 1) 37),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u71 Z368 71),Z3990,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1098 u30 30),(R u37 Z1912 37),Z3328⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,(R Z1232 u120 120),Z2262,Z3534⟩,⟨⟨(R u7 Z720 7),Z4138,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1530,(R Z2487 u128 128),Z3759⟩⟩,⟨⟨⟨Z182,Z3939,Z182,Z182⟩,Z909,Z1753,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z446,Z4007,Z446,Z446⟩,Z1126,(R u37 (R u7 Z1971 7) 37),Z3384⟩,⟨⟨Z593,Z4077,Z593,Z593⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2332,Z3593⟩,⟨⟨Z769,(R Z4157 u63 63),Z769,Z769⟩,Z1551,(R u52 Z2600 52),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,Z1590,(R u56 (R u52 Z2664 52) 56)⟩,⟨⟨(R u7 Z305 7),Z3961,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u52 Z989 52),Z1845,(R Z3129 u63 63)⟩,⟨⟨Z481,Z4028,Z481,Z481⟩,(R u71 Z1174 71),(R u57 Z2080 57),Z3449⟩,⟨⟨Z641,(R Z4102 u63 63),Z641,Z641⟩,Z1425,Z2367,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3906,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z840 65),Z1633,(R u56 Z2769 56)⟩,⟨⟨(R u7 Z338 7),Z3978,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1041,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z519,Z4045,Z519,Z519⟩,(R u56 Z1201 56),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3509⟩,⟨⟨Z699,Z4120,Z699,Z699⟩,(R Z1471 u30 30),Z2435,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3924,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z892,(R u101 (R u65 Z1698 65) 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z387,Z3994,Z387,Z387⟩,Z1103,(R u101 Z1932 101),Z3337⟩,⟨⟨(R Z568 u44 44),(R Z4064 u63 63),(R Z568 u44 44),(R Z568 u44 44)⟩,(R u57 Z1244 57),(R Z2272 u124 124),Z3566⟩,⟨⟨(R u71 Z733 71),Z4142,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1535,(R u57 Z2499 57),Z3764⟩⟩,⟨⟨⟨Z186,Z3943,Z186,Z186⟩,Z928,Z1758,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z454,Z4011,Z454,Z454⟩,(R u7 Z1132 7),(R u101 (R u71 Z1997 71) 101),Z3390⟩,⟨⟨Z597,Z4082,Z597,Z597⟩,(R Z1362 u28 28),Z2341,Z3610⟩,⟨⟨Z773,(R (R Z4166 u63 63) u124 124),Z773,Z773⟩,Z1556,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,Z801,Z1595,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z315 7),Z3965,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1018 u116 116),(R Z1867 u116 116),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z490,(R Z4033 u63 63),Z490,Z490⟩,Z1184,(R (R Z2138 u44 44) u58 58),Z3469⟩,⟨⟨Z652,Z4107,Z652,Z652⟩,Z1432,Z2371,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3911,(R u65 Z65 65),(R u65 Z65 65)⟩,Z864,Z1653,Z2798⟩,⟨⟨(R u7 Z343 7),Z3982,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1054,(R u101 Z1895 101),Z3319⟩,⟨⟨Z525,Z4050,Z525,Z525⟩,Z1210,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3519⟩,⟨⟨Z703,Z4129,Z703,Z703⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2458 u44 44) u64 64),Z3746⟩⟩,⟨⟨⟨Z155,Z3928,Z155,Z155⟩,Z901,Z1727,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z398 1),Z3999,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1109,(R u101 Z1936 101),Z3352⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4068,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u57 Z1251 57),(R u37 Z2278 37),Z3572⟩,⟨⟨(R u71 Z745 71),Z4147,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1539,(R u52 Z2544 52),Z3780⟩⟩,⟨⟨⟨Z261,Z3947,Z261,Z261⟩,Z948,Z1765,(R u57 Z3002 57)⟩,⟨⟨Z459,(R Z4016 u63 63),Z459,Z459⟩,(R u7 Z1143 7),(R u56 Z2028 56),Z3425⟩,⟨⟨Z605,Z4086,Z605,Z605⟩,(R Z1366 u28 28),Z2346,Z3614⟩,⟨Z777,Z1565,(R u52 Z2650 52),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,Z787,Z1582,(R u52 Z2656 52)⟩,⟨⟨Z285,Z3953,Z285,Z285⟩,Z961,Z1814,(R Z3024 u63 63)⟩,⟨⟨Z470,Z4021,Z470,Z470⟩,(R u71 Z1161 71),Z2055,Z3433⟩,⟨⟨Z626,Z4091,Z626,Z626⟩,(R (R Z1390 u89 89) u123 123),Z2353,Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3899,(R u1 Z36 1),(R u1 Z36 1)⟩,Z811,Z1606,(R u56 Z2755 56)⟩,⟨⟨(R u71 Z327 71),Z3970,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1023,(R u37 Z1874 37),(R u122 Z3201 122)⟩,⟨⟨Z499,Z4038,Z499,Z499⟩,Z1193,(R Z2165 u105 105),Z3488⟩,⟨⟨Z680,(R Z4113 u63 63),Z680,Z680⟩,(R Z1444 u124 124),Z2380,Z3707⟩⟩,⟨⟨⟨Z87,Z3916,Z87,Z87⟩,Z878,(R Z1658 u128 128),(R Z2832 u63 63)⟩,⟨⟨(R u71 Z365 71),Z3987,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1080,(R u37 Z1908 37),Z3325⟩,⟨⟨Z540,Z4056,Z540,Z540⟩,Z1225,Z2256,Z3528⟩,⟨⟨(R u7 Z714 7),Z4134,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1527,(R (R Z2484 u111 111) u128 128),Z3756⟩⟩,⟨⟨⟨Z178,Z3936,Z178,Z178⟩,Z906,Z1750,(R u57 Z2927 57)⟩,⟨⟨Z440,Z4004,Z440,Z440⟩,Z1123,Z1957,Z3375⟩,⟨⟨Z581,Z4073,Z581,Z581⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3579⟩,⟨⟨Z761,Z4153,Z761,Z761⟩,Z1546,(R Z2566 u58 58),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,Z794,Z1586,(R u52 Z2661 52)⟩,⟨⟨Z291,Z3958,Z291,Z291⟩,Z976,(R u52 Z1830 52),(R u57 Z3112 57)⟩,⟨⟨Z478,Z4025,Z478,Z478⟩,(R u71 Z1169 71),(R u57 Z2070 57),Z3443⟩,⟨⟨Z632,Z4099,Z632,Z632⟩,Z1421,Z2362,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3903,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z823 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2766 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3974,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1032,(R u37 Z1882 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,(R u56 Z1198 56),(R Z2193 u44 44),Z3500⟩,⟨⟨Z687,Z4117,Z687,Z687⟩,(R Z1468 u30 30),Z2404,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z884,(R u37 (R u1 Z1677 1) 37),(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R u71 Z369 71),Z3991,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1100 u30 30),(R u37 Z1913 37),Z3331⟩,⟨⟨Z547,Z4060,Z547,Z547⟩,(R Z1234 u120 120),Z2264,Z3545⟩,⟨⟨(R u7 Z722 7),(R Z4139 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1531,(R u57 Z2490 57),Z3760⟩⟩,⟨⟨⟨Z183,Z3940,Z183,Z183⟩,Z917,Z1754,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z450,Z4008,Z450,Z450⟩,Z1127,(R u37 (R u7 Z1973 7) 37),Z3385⟩,⟨⟨Z594,(R Z4078 u63 63),Z594,Z594⟩,(R u122 Z1329 122),Z2335,Z3594⟩,⟨⟨Z770,(R Z4159 u124 124),Z770,Z770⟩,Z1553,Z2639,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,Z798,Z1591,(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨(R u7 Z306 7),Z3962,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z991 u28 28),Z1848,Z3158⟩,⟨⟨Z483,Z4029,Z483,Z483⟩,(R u71 Z1175 71),Z2117,Z3452⟩,⟨⟨Z644,Z4103,Z644,Z644⟩,Z1426,Z2368,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3908,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z843 65),Z1635,Z2770⟩,⟨⟨(R u7 Z339 7),(R Z3979 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1046 u5 5),(R u101 Z1889 101),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z520,(R Z4047 u124 124),Z520,Z520⟩,(R u56 Z1202 56),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3512⟩,⟨⟨Z700,(R Z4126 u124 124),Z700,Z700⟩,(R Z1472 u30 30),Z2439,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3925,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z894,Z1712,(R u57 Z2919 57)⟩,⟨⟨(R u1 Z389 1),(R Z3996 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1105,(R u101 Z1933 101),Z3339⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4065,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u57 Z1245 57),(R Z2273 u124 124),Z3568⟩,⟨⟨(R u71 Z736 71),(R Z4144 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1536,(R u57 Z2503 57),Z3774⟩⟩,⟨⟨⟨Z187,Z3944,Z187,Z187⟩,Z940,Z1759,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z455,Z4012,Z455,Z455⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),Z3412⟩,⟨⟨Z598,Z4083,Z598,Z598⟩,(R Z1363 u28 28),Z2342,Z3611⟩,⟨⟨Z774,(R Z4167 u63 63),Z774,Z774⟩,Z1558,(R (R Z2645 u116 116) u123 123),Z3853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,Z802,Z1597,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z316 7),Z3966,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1019 u116 116),(R Z1868 u116 116),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z491,Z4034,Z491,Z491⟩,(R u56 Z1186 56),(R (R Z2140 u44 44) u58 58),Z3470⟩,⟨⟨Z657,Z4108,Z657,Z657⟩,Z1434,Z2373,Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3912,(R u65 Z68 65),(R u65 Z68 65)⟩,Z866,(R Z1654 u128 128),Z2799⟩,⟨⟨(R u7 Z344 7),Z3983,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1072 u69 69) u117 117),(R u101 Z1898 101),Z3321⟩,⟨⟨Z526,Z4051,Z526,Z526⟩,Z1213,Z2250,Z3521⟩,⟨⟨Z704,(R Z4130 u63 63),Z704,Z704⟩,(R (R Z1496 u89 89) u125 125),(R (R Z2460 u44 44) u64 64),Z3749⟩⟩,⟨⟨⟨Z158,Z3929,Z158,Z158⟩,Z902,Z1729,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z415 65),Z4000,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1110,(R u101 Z1937 101),Z3353⟩,⟨⟨Z574,Z4069,Z574,Z574⟩,(R u57 Z1253 57),(R u37 Z2281 37),Z3574⟩,⟨⟨(R u71 Z748 71),Z4148,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1540,Z2548,Z3821⟩⟩,⟨⟨⟨Z264,Z3948,Z264,Z264⟩,Z950,Z1773,(R u57 Z3003 57)⟩,⟨⟨Z460,Z4017,Z460,Z460⟩,(R u7 Z1145 7),(R u56 Z2031 56),Z3427⟩,⟨⟨Z609,Z4087,Z609,Z609⟩,Z1367,Z2347,Z3615⟩,⟨Z778,(R Z1577 u63 63),(R u56 (R u52 Z2652 52) 56),Z3860⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
