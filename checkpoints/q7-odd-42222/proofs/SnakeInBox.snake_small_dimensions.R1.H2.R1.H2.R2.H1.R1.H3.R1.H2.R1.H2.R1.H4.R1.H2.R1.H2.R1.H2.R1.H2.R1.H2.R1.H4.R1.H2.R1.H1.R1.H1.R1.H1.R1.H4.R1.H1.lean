import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469212167) (lf 57349) (lf 57349)) (lf 10994736874783114616866) (lf 101553310987325458780586000) (lf 62129856929895)) (node (node (lf 11879456909) (lf 102265050841116) (lf 11879456909) (lf 11879456909)) (lf 132503030800529) (lf 123709622395033) (lf 16712130743)) (node (node (lf 50031738724379) (lf 136351522422836) (lf 50031738724379) (lf 50031738724379)) (lf 69823350956079) (lf 69825364451415) (lf 9408965512754617893054)) (node (node (lf 106113677893785) (lf 117661166649416) (lf 106113677893785) (lf 106113677893785)) (lf 56630687899719) (lf 130857387475110) (lf 3326247))) (node (node (node (lf 1122439) (lf 1597575) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 14698586323) (lf 140203773452463)) (node (node (lf 46732801122323) (lf 94569274638376) (lf 46732801122323) (lf 46732801122323)) (lf 1482930) (lf 14832853203) (lf 8389615707)) (node (node (lf 720662262378037388) (lf 17047142526) (lf 720662262378037388) (lf 720662262378037388)) (lf 105015911309471) (lf 53332689952801) (lf 141304224555201)) (node (node (lf 29139809902627) (lf 17047347326) (lf 29139809902627) (lf 29139809902627)) (lf 468418346611146760) (lf 66527500738633) (lf 3309887))) (node (node (node (lf 110512261243017) (lf 16107044871) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 990909030104334484) (lf 1085498367919390896)) (node (node (lf 116560313385109) (lf 138549740404776) (lf 116560313385109) (lf 116560313385109)) (lf 4501284809600976371738) (lf 68725987057741) (lf 2072701)) (node (node (lf 10671579287) (lf 13087801408) (lf 10671579287) (lf 10671579287)) (lf 106115624206496) (lf 7181475939) (lf 3350935)) (node (node (lf 56627600613411) (lf 125359358771296) (lf 56627600613411) (lf 56627600613411)) (lf 1925315) (lf 15906726059) (lf 3178833))) (node (node (node (lf 9961593105864873607174) (lf 13087473688) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91882494582086001678942224) (lf 119311441764553) (lf 2023635)) (node (node (lf 18143619751945) (lf 136350985551916) (lf 18143619751945) (lf 18143619751945)) (lf 4362510365) (lf 139103322218701) (lf 69826438225983)) (node (node (lf 53328528777233) (lf 14227767363) (lf 53328528777233) (lf 53328528777233)) (lf 42336097181701) (lf 1933541) (lf 3326231)) (node (node (lf 3837138962656239321096) (lf 138554572243056) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 1695823) (lf 59930162339885) (lf 3228003)))) (node (node (node (node (lf 1589382) (lf 11543085063) (lf 1589382) (lf 1589382)) (lf 128654538801323) (lf 132505178546321) (lf 62129856897071)) (node (node (lf 11879587985) (lf 109961632350236) (lf 11879587985) (lf 11879587985)) (lf 3557187619) (lf 8265118743802991411352) (lf 16577781975)) (node (node (lf 102815008792731) (lf 12886392896) (lf 102815008792731) (lf 102815008792731)) (lf 11732417495893935505438) (lf 123710025195735) (lf 141304359002305)) (node (node (lf 123708011454621) (lf 131954818023496) (lf 123708011454621) (lf 123708011454621)) (lf 127008023060679) (lf 66527500755045) (lf 3178801))) (node (node (node (lf 1122313) (lf 1105999) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 46734814781461) (lf 62129856946257)) (node (node (lf 29138736029701) (lf 105564391079976) (lf 29138736029701) (lf 29138736029701)) (lf 1482900) (lf 16846151899) (lf 8523833403)) (node (node (lf 1302559) (lf 109963645616186) (lf 1302559) (lf 1302559)) (lf 140200551833775) (lf 53332622835744) (lf 141303419248833)) (node (node (lf 24741763391493) (lf 126458065109076) (lf 24741763391493) (lf 24741763391493)) (lf 972891882211819716) (lf 66528037642281) (lf 3227973))) (node (node (node (lf 1155085) (lf 16912449543) (lf 1155085) (lf 1155085)) (lf 62125695688745) (lf 531476438915366934) (lf 1007735)) (node (node (lf 47830433718291) (lf 102266124582956) (lf 47830433718291) (lf 47830433718291)) (lf 1126004372998013082) (lf 51132995575837) (lf 141304224653533)) (node (node (lf 14966579351) (lf 117660629778496) (lf 14966579351) (lf 14966579351)) (lf 1153027620231053472) (lf 106993846205060452603936802) (lf 3326217)) (node (node (lf 100617059377319) (lf 138553498501216) (lf 100617059377319) (lf 100617059377319)) (lf 6241787981) (lf 68727060930667) (lf 3277139))) (node (node (node (lf 1302663) (lf 117657945423896) (lf 1302663) (lf 1302663)) (lf 132503030849709) (lf 136904298930391) (lf 1728691)) (node (node (lf 17593863929864) (lf 102266661453876) (lf 17593863929864) (lf 17593863929864)) (lf 8389140509) (lf 121510330736797) (lf 572024230268092478)) (node (node (lf 53330676293657) (lf 15033172035) (lf 53330676293657) (lf 53330676293657)) (lf 55531042086981) (lf 15839568068) (lf 3277083)) (node (node (lf 97318121824393) (lf 139654889193596) (lf 97318121824393) (lf 97318121824393)) (lf 909391) (lf 139104396091627) (lf 3244397)))) (node (node (node (node (lf 2483200005) (lf 1490951) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 1728595) (lf 69826438291503)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (lf 12282405043) (lf 1794139) (lf 140754200477912)) (node (node (lf 1286173) (lf 14228570196) (lf 1286173) (lf 1286173)) (lf 106115691405471) (lf 140202699612375) (lf 141304358904033)) (node (node (lf 123708011454609) (lf 14228774996) (lf 123708011454609) (lf 123708011454609)) (lf 1646665) (lf 62129454243913) (lf 3326257))) (node (node (node (lf 40133852274697) (lf 14362001415) (lf 40133852274697) (lf 40133852274697)) (lf 11879702695) (lf 46734747664404) (lf 508967238281003088)) (node (node (lf 46732801187861) (lf 13892911144) (lf 46732801187861) (lf 46732801187861)) (lf 855784546461073558) (lf 53332555817045) (lf 16980599019)) (node (node (lf 2080595991) (lf 117660227125306) (lf 2080595991) (lf 2080595991)) (lf 9371806279240076607646) (lf 141302345474265) (lf 3162371)) (node (node (lf 55528088969221) (lf 139652204838996) (lf 55528088969221) (lf 55528088969221)) (lf 972891882211803272) (lf 7449976939) (lf 3227975))) (node (node (node (lf 112711552966797) (lf 85772107743256) (lf 112711552966797) (lf 112711552966797)) (lf 62125695672361) (lf 119311441649815) (lf 1007715)) (node (node (lf 10256777031044682629126) (lf 109962706092076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8389140539) (lf 105181121517887267174711324) (lf 139105000063196)) (node (node (lf 18144022470681) (lf 131954281152576) (lf 18144022470681) (lf 18144022470681)) (lf 581699) (lf 55531981545509) (lf 3211535)) (node (node (lf 1035923583082487942) (lf 136354743648356) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7315497029) (lf 68727060930661) (lf 3277149))) (node (node (node (lf 1187857) (lf 131951596797976) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 136903762043033) (lf 8121147495)) (node (node (lf 119307817394327) (lf 109963242962996) (lf 119307817394327) (lf 119307817394327)) (lf 8388976669) (lf 8265136760400524181660) (lf 141304358887615)) (node (node (lf 87046201075363972919820304) (lf 15436636262) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 97926681079912863791333380) (lf 56631493189671) (lf 3277089)) (node (lf 96768366002312) (lf 1958095) (lf 132507057823917) (lf 3285391)))) (node (node (node (node (lf 73735) (lf 12885426183) (lf 73735) (lf 73735)) (lf 96768634470540) (lf 6107619411) (lf 140203907735783)) (node (node (lf 15944596496403) (lf 131951865233436) (lf 15944596496403) (lf 15944596496403)) (lf 3557187621) (lf 8255168603) (lf 17181909208)) (node (node (lf 6241361941) (lf 15436529766) (lf 6241361941) (lf 6241361941)) (lf 140200686117047) (lf 9371950412022486253726) (lf 141304224751841)) (node (node (lf 6644080675) (lf 16107044943) (lf 6644080675) (lf 6644080675)) (lf 44535120437257) (lf 57731273269289) (lf 3277117))) (node (node (node (lf 79791760605864921497911300) (lf 15301640199) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452267) (lf 121510599237781) (lf 132507191877809)) (node (node (lf 117110136316053) (lf 125355600674856) (lf 117110136316053) (lf 117110136316053)) (lf 1107989974220062870) (lf 51133398294557) (lf 17114816731)) (node (node (lf 10805829787) (lf 131953878499386) (lf 10805829787) (lf 10805829787)) (lf 4362477601) (lf 9445746397716005126304) (lf 3252619)) (node (node (lf 88255274378863047984037892) (lf 131955757547606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1679555) (lf 7449960491) (lf 3244363))) (node (node (node (lf 253959) (lf 12215058456) (lf 253959) (lf 253959)) (lf 62126769446953) (lf 9076770979996205891734) (lf 811059)) (node (node (lf 819742003801809030) (lf 123156845821996) (lf 819742003801809030) (lf 819742003801809030)) (lf 3959791645) (lf 121510733455517) (lf 69827243663423)) (node (node (lf 53330676293663) (lf 13423370312) (lf 53330676293663) (lf 53330676293663)) (lf 1630403) (lf 468429893160960036) (lf 3326223)) (node (node (lf 57727112241161) (lf 136354877866086) (lf 57727112241161) (lf 57727112241161)) (lf 15906480325) (lf 68727060930605) (lf 3318163))) (node (node (node (lf 5435957257) (lf 92369446043676) (lf 5435957257) (lf 5435957257)) (lf 132504104607917) (lf 136903762026697) (lf 7986798679)) (node (node (lf 972865490711134356) (lf 123157382692916) (lf 972865490711134356) (lf 972865490711134356)) (lf 1564735) (lf 69825498701915) (lf 9445881521099734106302)) (node (node (lf 106113677910169) (lf 16912449603) (lf 106113677910169) (lf 106113677910169)) (lf 125908377247941) (lf 4353900032388126785574) (lf 3227941)) (node (lf 32438613270563) (lf 62128917192781) (lf 139104127590573) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 10470088732) (lf 155653) (lf 155653)) (lf 10994736881380318601250) (lf 101553901283135817486237712) (lf 69826572574827)) (node (node (lf 14026940557) (lf 105563585773596) (lf 14026940557) (lf 14026940557)) (lf 132504104607889) (lf 136904298930329) (lf 17114783975)) (node (node (lf 10404224882845128286226) (lf 138550545711156) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823350956063) (lf 69825364418591) (lf 141304359002361)) (node (node (lf 123705863938201) (lf 123158724870216) (lf 123705863938201) (lf 123705863938201)) (lf 98530627489893313900199942) (lf 135255433986214) (lf 3195179))) (node (node (node (lf 1237127) (lf 13422362631) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 14698602707) (lf 8855513644349823500462)) (node (node (lf 15944596496389) (lf 98967321215016) (lf 15944596496389) (lf 15944596496389)) (lf 12148162708) (lf 16846135515) (lf 8389615675)) (node (node (lf 990879889489084564) (lf 105565599039546) (lf 990879889489084564) (lf 990879889489084564)) (lf 140200551866551) (lf 53332555735073) (lf 141303956250849)) (node (node (lf 55528088969251) (lf 117661971955796) (lf 55528088969251) (lf 55528088969251)) (lf 119310502125765) (lf 66527500738601) (lf 3350935))) (node (node (node (lf 756688309946753158) (lf 16107233392) (lf 756688309946753158) (lf 756688309946753158)) (lf 26941189365801) (lf 990910679573102740) (lf 9445818464107209818288)) (node (node (lf 116560313417877) (lf 139649252048936) (lf 116560313417877) (lf 116560313417877)) (lf 855786745484361882) (lf 53332555702301) (lf 8389501021)) (node (node (lf 12819095707) (lf 109964048269376) (lf 12819095707) (lf 12819095707)) (lf 140750441922736) (lf 6778806307) (lf 3178761)) (node (node (lf 56628003282983) (lf 126458870415456) (lf 56628003282983) (lf 56628003282983)) (lf 1925339) (lf 16040943787) (lf 3211601))) (node (node (node (lf 1187975) (lf 109961363914776) (lf 1187975) (lf 1187975)) (lf 91882494649641645491191824) (lf 136903762043093) (lf 2023603)) (node (node (lf 17593863946260) (lf 138550008840236) (lf 17593863946260) (lf 17593863946260)) (lf 8389140533) (lf 123709890863261) (lf 572024230805094494)) (node (node (lf 53330676293661) (lf 14228676692) (lf 53330676293661) (lf 53330676293661)) (lf 55531042054213) (lf 15839568068) (lf 3162395)) (node (node (lf 468396903785332744) (lf 139654083887216) (lf 468396903785332744) (lf 468396903785332744)) (lf 663631) (lf 110016382146554406048989228) (lf 3260771)))) (node (node (node (node (lf 872488965) (lf 11543830572) (lf 872488965) (lf 872488965)) (lf 1417261) (lf 8855446076609906966728) (lf 69826572574767)) (node (node (lf 14027202705) (lf 10469629980) (lf 14027202705) (lf 14027202705)) (lf 3557187603) (lf 9150593986187843240088) (lf 16577781943)) (node (node (lf 120409073885339) (lf 1597622) (lf 120409073885339) (lf 120409073885339)) (lf 11732696719620923834398) (lf 140202833862875) (lf 141304358969585)) (node (node (lf 106113677861009) (lf 136352864600136) (lf 106113677861009) (lf 106113677861009)) (lf 7896134315035445444742) (lf 57731273498697) (lf 3211569))) (node (node (node (lf 22541666164741) (lf 1695879) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 51132995510293) (lf 62129856946225)) (node (node (lf 46730922074117) (lf 11274838056) (lf 46730922074117) (lf 46730922074117)) (lf 105015642742935) (lf 14967070875) (lf 8255266875)) (node (node (lf 2214846487) (lf 12482895930) (lf 2214846487) (lf 2214846487)) (lf 140200551833759) (lf 53332488618016) (lf 9482770506747171700960)) (node (node (lf 55528357437477) (lf 131955623329876) (lf 55528357437477) (lf 55528357437477)) (lf 936859236700815496) (lf 62129453998121) (lf 3293509))) (node (node (node (lf 9887797112474236461060) (lf 16912539772) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62126769446959) (lf 531472590289027094) (lf 974947)) (node (node (lf 47830836387863) (lf 105564659515436) (lf 47830836387863) (lf 47830836387863)) (lf 4362559541) (lf 68725718556701) (lf 1153060609606910172)) (node (node (lf 14966841503) (lf 123158187999296) (lf 14966841503) (lf 14966841503)) (lf 140750441808032) (lf 1876069) (lf 3178765)) (node (node (lf 127005875314855) (lf 139653010145376) (lf 127005875314855) (lf 127005875314855)) (lf 7315529805) (lf 62129722712109) (lf 3178845))) (node (node (node (lf 1433735) (lf 123155503644696) (lf 1433735) (lf 1433735)) (lf 106114751783081) (lf 123709622509721) (lf 137455463973042)) (node (node (lf 84122774184073) (lf 105565196386356) (lf 84122774184073) (lf 84122774184073)) (lf 3557138461) (lf 139103053717661) (lf 572022031244836926)) (node (node (lf 53330676293649) (lf 15033983072) (lf 53330676293649) (lf 53330676293649)) (lf 46734412128261) (lf 1892455) (lf 3326235)) (node (lf 96768366002312) (lf 1712335) (lf 139104127639781) (lf 3309933)))) (node (node (node (node (lf 4630683653) (lf 1491079) (lf 4630683653) (lf 4630683653)) (lf 3984712917445207425036) (lf 5839167571) (lf 110620845065368920025317422)) (node (node (lf 3422724115) (lf 123155772080156) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 6376104027) (lf 17181909238)) (node (node (lf 18143888236565) (lf 14362787926) (lf 18143888236565) (lf 18143888236565)) (lf 140200686117051) (lf 140202699579551) (lf 141304358904001)) (node (node (lf 8264866511433774596240) (lf 14362001487) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 44535120453701) (lf 62129454243881) (lf 3178813))) (node (node (node (lf 40134926082057) (lf 14362402902) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 414377900465750036) (lf 508967238281003056)) (node (node (lf 46732801122309) (lf 116559507521576) (lf 46732801122309) (lf 46732801122309)) (lf 1107989974220161190) (lf 68725987057755) (lf 16980599003)) (node (node (lf 4228112407) (lf 123157785346106) (lf 4228112407) (lf 4228112407)) (lf 1581121) (lf 9445746397716005191888) (lf 3187075)) (node (node (lf 55528894341157) (lf 123159664394326) (lf 55528894341157) (lf 55528894341157)) (lf 745549) (lf 7315742819) (lf 3342663))) (node (node (node (lf 139271) (lf 92369177608216) (lf 139271) (lf 139271)) (lf 62126769446957) (lf 9076798002144061571270) (lf 1007699)) (node (node (lf 100615985504407) (lf 11543371820) (lf 100615985504407) (lf 100615985504407)) (lf 3959857197) (lf 139103322218715) (lf 140754468831452)) (node (node (lf 53328528793629) (lf 136352327729216) (lf 53328528793629) (lf 53328528793629)) (lf 680003) (lf 59930162274341) (lf 3244303)) (node (node (lf 1035927981531652230) (lf 138553766936676) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 5167947789) (lf 62129722662989) (lf 3211615))) (node (node (node (lf 1140957193) (lf 136349643374616) (lf 1140957193) (lf 1140957193)) (lf 97318390276241) (lf 123709622493385) (lf 8121147479)) (node (node (lf 119307280507017) (lf 12080242740) (lf 119307280507017) (lf 119307280507017)) (lf 11658630516849915559964) (lf 9298167940976811278492) (lf 141304358756543)) (node (node (lf 88521357631641) (lf 16107044931) (lf 88521357631641) (lf 88521357631641)) (lf 97926681115943859833552900) (lf 61029808136231) (lf 3293473)) (node (lf 11812544648) (lf 1712209) (lf 139104396091597) (lf 3309935)))) (node (node (node (node (lf 188423) (lf 12886007872) (lf 188423) (lf 188423)) (lf 1062946280693907596) (lf 5839151123) (lf 132507192058031)) (node (node (lf 29138736029715) (lf 136349911810076) (lf 29138736029715) (lf 29138736029715)) (lf 3557187605) (lf 6376087579) (lf 2056315)) (node (node (lf 3394345040695296950284) (lf 16107618416) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 140200686117039) (lf 1843297) (lf 141304224751809)) (node (node (lf 2886000675) (lf 16107823216) (lf 2886000675) (lf 2886000675)) (lf 468418346611163204) (lf 66528037642341) (lf 3309885))) (node (node (node (lf 92919001391241) (lf 15301927012) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 990910679573217476) (lf 141303419347121)) (node (node (lf 117110136348821) (lf 126455112319016) (lf 117110136348821) (lf 117110136348821)) (lf 9076653868811560468630) (lf 53332555767885) (lf 17114816699)) (node (node (lf 10805829783) (lf 138550948364346) (lf 10805829783) (lf 10805829783)) (lf 35738289045536) (lf 9445746397715736690848) (lf 3285391)) (node (node (lf 88255274414894044026257412) (lf 136353804124246) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1794253) (lf 7181459499) (lf 3260747))) (node (node (node (lf 385031) (lf 102264782405656) (lf 385031) (lf 385031)) (lf 62125695639569) (lf 9076798002144061472918) (lf 679987)) (node (node (lf 963857191877664902) (lf 125355869110316) (lf 963857191877664902) (lf 963857191877664902)) (lf 8389091373) (lf 139103053766813) (lf 69827243532351)) (node (node (lf 18143888220177) (lf 1695811) (lf 18143888220177) (lf 18143888220177)) (lf 1728707) (lf 486444291670442020) (lf 3211543)) (node (node (lf 26940786647049) (lf 138553901154406) (lf 26940786647049) (lf 26940786647049)) (lf 13758931085) (lf 62129722466349) (lf 3342687))) (node (node (node (lf 3288604689) (lf 94568469331996) (lf 3288604689) (lf 3288604689)) (lf 132503030833297) (lf 119311307448473) (lf 17114800375)) (node (node (lf 972861642219094152) (lf 125356405981236) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738356244527) (lf 69825498701911) (lf 9445881521099733975230)) (node (node (lf 123705863954585) (lf 16913031292) (lf 123705863954585) (lf 123705863954585)) (lf 954875284611965122) (lf 4353927054535982366758) (lf 3211559)) (node (lf 58827831877675) (lf 62128917192777) (lf 139104127393965) (lf 3219847))))) (node (node (node (node (node (lf 286739) (lf 11274616839) (lf 286739) (lf 286739)) (lf 102816082665643) (lf 132506252353737) (lf 62129856929839)) (node (node (lf 10805715081) (lf 10469531676) (lf 10805715081) (lf 10805715081)) (lf 1466419) (lf 136903761928345) (lf 17114783959)) (node (node (lf 10404368998033204142098) (lf 139650057355316) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705583) (lf 105784551419033653416149022) (lf 141304359002353)) (node (node (lf 106113677893777) (lf 125357748158536) (lf 106113677893777) (lf 106113677893777)) (lf 98531217785703672605851654) (lf 1108016365720617126) (lf 3260715))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (lf 4228243499) (lf 981902380739748034) (lf 9372026984762365821102)) (node (node (lf 29139004497941) (lf 12215189544) (lf 29139004497941) (lf 29139004497941)) (lf 12148162708) (lf 14832853147) (lf 8523833451)) (node (node (lf 990879889489084556) (lf 12482797626) (lf 990879889489084556) (lf 990879889489084556)) (lf 140200551866543) (lf 53332622934096) (lf 141303956250817)) (node (node (lf 55528894275619) (lf 123159530176596) (lf 55528894275619) (lf 55528894275619)) (lf 110514274869385) (lf 57731139051561) (lf 3178821))) (node (node (node (lf 900803498022609030) (lf 16643981319) (lf 900803498022609030) (lf 900803498022609030)) (lf 62125695688749) (lf 1761367) (lf 1153054011731607728)) (node (node (lf 1237015) (lf 98967589650476) (lf 1237015) (lf 1237015)) (lf 1126004372998078634) (lf 68725987057693) (lf 68727664902236)) (node (node (lf 14966579355) (lf 12885549120) (lf 14966579355) (lf 14966579355)) (lf 140750441922720) (lf 7181492323) (lf 3211529)) (node (node (lf 10846892702916925472774) (lf 131956428636256) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1053962173398220994) (lf 1941613) (lf 3244369))) (node (node (node (lf 1302673) (lf 13892780056) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 119311441764505) (lf 2056403)) (node (node (lf 13745371906056) (lf 139649520484396) (lf 13745371906056) (lf 13745371906056)) (lf 4362444829) (lf 139103322218653) (lf 572024230805094462)) (node (node (lf 35736342700049) (lf 14362001475) (lf 35736342700049) (lf 35736342700049)) (lf 46734143692805) (lf 1876164) (lf 3195163)) (node (node (lf 468400752277372936) (lf 138555109113976) (lf 468400752277372936) (lf 468400752277372936)) (lf 647239) (lf 110016824881924623630434348) (lf 3178861)))) (node (node (node (node (lf 2483101701) (lf 12080021511) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 8265082710607389065360) (lf 69826438324327)) (node (node (lf 7674638256168252833928) (lf 13892812828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959840803) (lf 9150593986187843141784) (lf 16577650871)) (node (node (lf 119857371906203) (lf 13423263816) (lf 119857371906203) (lf 119857371906203)) (lf 106115691405495) (lf 140202833862871) (lf 141304358969569)) (node (node (lf 123705863905425) (lf 138551887888456) (lf 123705863905425) (lf 123705863905425)) (lf 8486430125394151096454) (lf 57731273498665) (lf 3244337))) (node (node (node (lf 40133852209157) (lf 14227767303) (lf 40133852209157) (lf 40133852209157)) (lf 7449600047) (lf 50583239802948) (lf 62129856716849)) (node (node (lf 46732801155093) (lf 13087604776) (lf 46732801155093) (lf 46732801155093)) (lf 135802505322663) (lf 9224371956933029675162) (lf 8255135803)) (node (node (lf 4228128799) (lf 13893058618) (lf 4228128799) (lf 4228128799)) (lf 7084410014100092207262) (lf 141302345490653) (lf 9482770506746634698944)) (node (node (lf 29139809902597) (lf 136353669906516) (lf 29139809902597) (lf 29139809902597)) (lf 972888033719779464) (lf 66527500509225) (lf 3342661))) (node (node (node (lf 9887797121270329483268) (lf 17046683655) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416605737) (lf 531476438915268630) (lf 974931)) (node (node (lf 47830836371475) (lf 11543273516) (lf 47830836371475) (lf 47830836371475)) (lf 4362559533) (lf 105180088500219139439820828) (lf 140754468946156)) (node (node (lf 8191210140627843104918) (lf 125357211287616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1597507) (lf 59930162520133) (lf 3326221)) (node (node (lf 127005875364007) (lf 126459138850916) (lf 127005875364007) (lf 127005875364007)) (lf 5436448781) (lf 68726792478821) (lf 3195229))) (node (node (node (lf 1433759) (lf 125354526933016) (lf 1433759) (lf 1433759)) (lf 132503030849705) (lf 136903762043081) (lf 2023543)) (node (node (lf 119307280507029) (lf 12080144436) (lf 119307280507029) (lf 119307280507029)) (lf 8389042221) (lf 139103053652125) (lf 141304358985967)) (node (node (lf 87045020344130017658339344) (lf 15301640259) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 55531042021381) (lf 61029808365639) (lf 3178785)) (node (lf 11812544678) (lf 1695943) (lf 139104127639725) (lf 3211631)))) (node (node (node (node (lf 4630814725) (lf 12482723847) (lf 4630814725) (lf 4630814725)) (lf 97318390292621) (lf 6107603027) (lf 110621361574202983892762670)) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (lf 12550856883) (lf 6241869907) (lf 140754200477912)) (node (node (lf 2214830101) (lf 15033876576) (lf 2214830101) (lf 2214830101)) (lf 106115691372719) (lf 8265145767599913156766) (lf 141304358772929)) (node (node (lf 2617548835) (lf 15033172047) (lf 2617548835) (lf 2617548835)) (lf 40136939708425) (lf 66527500755017) (lf 3195197))) (node (node (node (lf 79790579942186610048679940) (lf 15033171975) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040468655) (lf 50583239688212) (lf 508967238012370992)) (node (node (lf 99516339658901) (lf 117659019165736) (lf 99516339658901) (lf 99516339658901)) (lf 1107989974220161174) (lf 53332555816989) (lf 16980598971)) (node (node (lf 6375596055) (lf 125356808634426) (lf 6375596055) (lf 6375596055)) (lf 4362592305) (lf 8302034753247350751392) (lf 3195139)) (node (node (lf 55528894275589) (lf 125358687682646) (lf 55528894275589) (lf 55528894275589)) (lf 876635) (lf 7449960547) (lf 3162443))) (node (node (node (lf 253969) (lf 94568200896536) (lf 253969) (lf 253969)) (lf 62125695672337) (lf 8191327264458147414166) (lf 1007667)) (node (node (lf 118209782161559) (lf 116559775957036) (lf 118209782161559) (lf 118209782161559)) (lf 3959857181) (lf 123709890977949) (lf 2089087)) (node (node (lf 35736342749209) (lf 138551351017536) (lf 35736342749209) (lf 35736342749209)) (lf 811075) (lf 486445941139456068) (lf 3260687)) (node (node (lf 1384489) (lf 139653278580836) (lf 1384489) (lf 1384489)) (lf 7315628109) (lf 62129722662957) (lf 3244383))) (node (node (node (lf 2214731785) (lf 138548666662936) (lf 2214731785) (lf 2214731785)) (lf 132503030833321) (lf 136904298930389) (lf 8523800679)) (node (node (lf 720660063086346376) (lf 116560312827956) (lf 720660063086346376) (lf 720660063086346376)) (lf 11658900736126495326236) (lf 1826911) (lf 140204578693311)) (node (node (lf 106113677910173) (lf 16107724912) (lf 106113677910173) (lf 106113677910173)) (lf 117111747322053) (lf 4353927054535982596166) (lf 3326241)) (node (lf 1400875) (lf 53331750395977) (lf 139104396091565) (lf 3342703)))) (node (node (node (node (lf 319495) (lf 1597447) (lf 319495) (lf 319495)) (lf 129754184654988) (lf 102157552558725185994768402) (lf 140203907735727)) (node (node (lf 46730922074131) (lf 138548935098396) (lf 46730922074131) (lf 46730922074131)) (lf 3557072917) (lf 4501428942933745877018) (lf 8523849851)) (node (node (lf 88521223397517) (lf 16644489336) (lf 88521223397517) (lf 88521223397517)) (lf 140200686117023) (lf 53332690051153) (lf 141304224686305)) (node (node (lf 3615787041520735256611) (lf 16912449615) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 468414498119122952) (lf 62129454227529) (lf 3326269))) (node (node (node (lf 110511187435657) (lf 15435874311) (lf 110511187435657) (lf 110511187435657)) (lf 16040452263) (lf 990910679573217428) (lf 1153054011731837136)) (node (node (lf 98966516727957) (lf 131952670539816) (lf 98966516727957) (lf 98966516727957)) (lf 1531963) (lf 68725987057749) (lf 16846250171)) (node (node (lf 12819112095) (lf 139650460008506) (lf 12819112095) (lf 12819112095)) (lf 141300197744817) (lf 9445746396616225063072) (lf 3293443)) (node (node (lf 1368103) (lf 138552827412566) (lf 1368103) (lf 1368103)) (lf 1925325) (lf 4501501009324950700074) (lf 3293515))) (node (node (node (lf 385055) (lf 105563317338136) (lf 385055) (lf 385055)) (lf 62126769446929) (lf 9076798001593970114710) (lf 549504032302579762)) (node (node (lf 963870386419851398) (lf 126455380754476) (lf 963870386419851398) (lf 963870386419851398)) (lf 8389091357) (lf 139103322218709) (lf 69826975227967)) (node (node (lf 35736342732825) (lf 1597519) (lf 35736342732825) (lf 35736342732825)) (lf 1613893) (lf 486445941139210276) (lf 3227927)) (node (node (lf 57727649128457) (lf 139653412798566) (lf 57727649128457) (lf 57727649128457)) (lf 15906611405) (lf 68726792429645) (lf 3162467))) (node (node (node (lf 5436088337) (lf 98966515908636) (lf 5436088337) (lf 5436088337)) (lf 106114751733905) (lf 136903762026649) (lf 16712130791)) (node (node (lf 972865490711134344) (lf 126455917625396) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738356244511) (lf 53332690001951) (lf 9445881521099197104318)) (node (node (lf 123708011454623) (lf 17047249022) (lf 123708011454623) (lf 123708011454623)) (lf 1026932878649893058) (lf 135255904018630) (lf 3227943)) (node (lf 58827831861283) (lf 53331750363153) (lf 8855504637150434525356) (lf 10200743943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275395112) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 123709085524113) (lf 69826572574823)) (node (node (lf 11879456905) (lf 13087506460) (lf 11879456905) (lf 11879456905)) (lf 3959857203) (lf 9150593986187843240136) (lf 17114783927)) (node (node (lf 10404369013426501148690) (lf 12483739706) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823216705567) (lf 105785658223678075989245982) (lf 141304359002337)) (node (node (lf 123705863938193) (lf 126457259802696) (lf 123705863938193) (lf 123705863938193)) (lf 98531217821735768159698950) (lf 62129454243941) (lf 3309867))) (node (node (node (lf 1630343) (lf 1695751) (lf 1630343) (lf 1630343)) (lf 7449468971) (lf 1744981) (lf 1974385)) (node (node (lf 46731190542357) (lf 102265856147496) (lf 46731190542357) (lf 46731190542357)) (lf 12148162708) (lf 14967070931) (lf 8523833435)) (node (node (lf 990879889489035404) (lf 13087752250) (lf 990879889489035404) (lf 990879889489035404)) (lf 140200551866527) (lf 53332622934048) (lf 141303956119745)) (node (node (lf 29140078370853) (lf 125358553464916) (lf 29140078370853) (lf 29140078370853)) (lf 119310502125705) (lf 66528037642313) (lf 3195205))) (node (node (node (lf 900812294115631238) (lf 16644104312) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622121) (lf 531476438915366982) (lf 1153054011597390000)) (node (node (lf 17044108140563) (lf 12215222316) (lf 17044108140563) (lf 17044108140563)) (lf 1126004372998078618) (lf 68725718556749) (lf 139105067180253)) (node (node (lf 12819095703) (lf 116561118134336) (lf 12819095703) (lf 12819095703)) (lf 1153027620231053472) (lf 6913024035) (lf 3227913)) (node (node (lf 10847144907794593103878) (lf 136354475212896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5436448837) (lf 62129722712165) (lf 3342673))) (node (node (node (lf 1433745) (lf 116558433779736) (lf 1433745) (lf 1433745)) (lf 106114751783085) (lf 123709622509769) (lf 2056371)) (node (node (lf 17593863946248) (lf 12215287860) (lf 17593863946248) (lf 17593863946248)) (lf 8389140525) (lf 139103053717709) (lf 572024230804963390)) (node (node (lf 53328528744465) (lf 14362894422) (lf 53328528744465) (lf 53328528744465)) (lf 55530236715013) (lf 15839568068) (lf 3244315)) (node (node (lf 468400752277356552) (lf 139654620758136) (lf 468400752277356552) (lf 468400752277356552)) (lf 778319) (lf 110016824868412175078228012) (lf 3195245)))) (node (node (node (node (lf 4630585349) (lf 12080701492) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 8855378520966094717072) (lf 69826438324271)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 9150593986187708924056) (lf 2039929)) (node (node (lf 119859250970779) (lf 1491023) (lf 119859250970779) (lf 119859250970779)) (lf 106115691405487) (lf 140202833862815) (lf 141304358969537)) (node (node (lf 123708011454617) (lf 139651399532616) (lf 123708011454617) (lf 123708011454617)) (lf 8486466157489704943750) (lf 66528037642343) (lf 3309873))) (node (node (node (lf 22541666230281) (lf 14228185172) (lf 22541666230281) (lf 22541666230281)) (lf 11879702699) (lf 50583239802900) (lf 62129722499121)) (node (node (lf 46731190509573) (lf 109962437656616) (lf 46731190509573) (lf 46731190509573)) (lf 135801968320663) (lf 1810525) (lf 17114833147)) (node (node (lf 6375612447) (lf 116560715481146) (lf 6375612447) (lf 6375612447)) (lf 9371810785588751483038) (lf 123710025212065) (lf 9482770504547611443392)) (node (node (lf 55528894308389) (lf 138552693194836) (lf 55528894308389) (lf 55528894308389)) (lf 972891882211819656) (lf 1925227) (lf 3211591))) (node (node (node (lf 95118293082253) (lf 17046757502) (lf 95118293082253) (lf 95118293082253)) (lf 26941055115281) (lf 119311441748167) (lf 974899)) (node (node (lf 10256524826167014998022) (lf 13087637548) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4362559517) (lf 105181121531399715726917660) (lf 140754468946140)) (node (node (lf 1318945) (lf 126456722931776) (lf 1318945) (lf 1318945)) (lf 565315) (lf 59930162520101) (lf 3162383)) (node (node (lf 819750800968704134) (lf 131956697071716) (lf 819750800968704134) (lf 819750800968704134)) (lf 6241755205) (lf 59930565189677) (lf 3244381))) (node (node (node (lf 927837191354318982) (lf 126454038577176) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607919) (lf 119311441666201) (lf 8523817079)) (node (node (lf 88520954929289) (lf 13087703092) (lf 88520954929289) (lf 88520954929289)) (lf 8389042205) (lf 9298167940976811344076) (lf 141304358887647)) (node (node (lf 87046200935750735069642768) (lf 15302418532) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 97926090784102505085681668) (lf 61029808365607) (lf 3244321)) (node (lf 11342758024) (lf 1827023) (lf 139104396091621) (lf 3244399)))) (node (node (node (node (lf 1105927) (lf 12483354682) (lf 1105927) (lf 1105927)) (lf 130304007577741) (lf 5704933395) (lf 132507192090855)) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 6241869851) (lf 16712122584)) (node (node (lf 6241394717) (lf 15302312036) (lf 6241394717) (lf 6241394717)) (lf 106115691372703) (lf 9371954918371161129118) (lf 141304224751857)) (node (node (lf 2885984291) (lf 15301640271) (lf 2885984291) (lf 2885984291)) (lf 44535120453641) (lf 66527500754985) (lf 3244349))) (node (node (node (lf 79791760533807327459983364) (lf 15033491552) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745452199) (lf 121510599237829) (lf 508966138500743216)) (node (node (lf 117108525703317) (lf 123156577386536) (lf 117108525703317) (lf 117108525703317)) (lf 1107986125593821334) (lf 68725718605909) (lf 17114816747)) (node (node (lf 6375858207) (lf 126456320278586) (lf 6375858207) (lf 6375858207)) (lf 4362592289) (lf 9445746397716005191840) (lf 3227907)) (node (node (lf 88253503491431971867082756) (lf 126458199326806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12175328519692063703106) (lf 8255299691) (lf 3195211))) (node (node (node (lf 385041) (lf 98966247473176) (lf 385041) (lf 385041)) (lf 35737416572945) (lf 9076798002144061571222) (lf 811091)) (node (node (lf 118209782210711) (lf 117659287601196) (lf 118209782210711) (lf 118209782210711)) (lf 8389091381) (lf 139103053766869) (lf 69827243663455)) (node (node (lf 53328528793625) (lf 139650862661696) (lf 53328528793625) (lf 53328528793625)) (lf 1614019) (lf 486445941139456036) (lf 3293455)) (node (node (lf 26940786663433) (lf 131956831289446) (lf 26940786663433) (lf 26940786663433)) (lf 14832738501) (lf 68727060930637) (lf 3277151))) (node (node (node (lf 3288473609) (lf 139648178307096) (lf 3288473609) (lf 3288473609)) (lf 106114751766673) (lf 123709622493337) (lf 8523800663)) (node (node (lf 7969714099905612644488) (lf 117659824472116) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11658900736126092673052) (lf 53332690034775) (lf 9445881521099734106334)) (node (node (lf 123705863954589) (lf 16644595832) (lf 123705863954589) (lf 123705863954589)) (lf 125908377215173) (lf 4353927054535982596134) (lf 3178789)) (node (lf 32438747504683) (lf 62127843418185) (lf 132507057627309) (lf 3252619)))) (node (node (node (node (lf 581639) (lf 1105987) (lf 581639) (lf 581639)) (lf 3288719399) (lf 14430150867) (lf 140203773485287)) (node (node (lf 46731190509587) (lf 139648446742556) (lf 46731190509587) (lf 46731190509587)) (lf 29140413874196) (lf 14967087323) (lf 8389615723)) (node (node (lf 121506572230805) (lf 16912924796) (lf 121506572230805) (lf 121506572230805)) (lf 105015911309487) (lf 53332690051105) (lf 141304224686273)) (node (node (lf 24741763391523) (lf 17046683727) (lf 24741763391523) (lf 24741763391523)) (lf 468418346611163144) (lf 62129454227497) (lf 3277119))) (node (node (node (lf 110512261177481) (lf 15436144742) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 972894631594852500) (lf 1153054011731837104)) (node (node (lf 116558702772373) (lf 136350717116456) (lf 116558702772373) (lf 116558702772373)) (lf 8254906427) (lf 53332555767837) (lf 16846119099)) (node (node (lf 14966595743) (lf 12885450816) (lf 14966595743) (lf 14966595743)) (lf 141300197630113) (lf 6913040483) (lf 3326211)) (node (node (lf 25841275035683) (lf 139652339056726) (lf 25841275035683) (lf 25841275035683)) (lf 1794243) (lf 16040960235) (lf 3342667))) (node (node (node (lf 647199) (lf 10201096216) (lf 647199) (lf 647199)) (lf 91880723694654925561987088) (lf 123709622509781) (lf 2056439)) (node (node (lf 1253401) (lf 131952938975276) (lf 1253401) (lf 1253401)) (lf 4362510381) (lf 123709890928797) (lf 69826975096895)) (node (node (lf 53328528777241) (lf 1695939) (lf 53328528777241) (lf 53328528777241)) (lf 46734412161093) (lf 15839568068) (lf 3277079)) (node (node (lf 468400752277372964) (lf 136355548954736) (lf 468400752277372964) (lf 468400752277372964)) (lf 14832738445) (lf 68726792429613) (lf 3195235))) (node (node (node (lf 5436219409) (lf 12215091228) (lf 5436219409) (lf 5436219409)) (lf 132504104607913) (lf 136904298930377) (lf 16712130775)) (node (node (lf 972865490711117960) (lf 131953475846196) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823350956091) (lf 69825498701855) (lf 9445881518900173848766)) (node (node (lf 88521223381137) (lf 116561655005256) (lf 88521223381137) (lf 88521223381137)) (lf 1630279) (lf 135255904018598) (lf 3309863)) (node (lf 10994520702001000833058) (lf 62128917192721) (lf 1957999) (lf 10201653272))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27ae2cd858913ad 0x27ac4e6858f139d 0x27b61bb843a93d7 0x27be25a84f70a4d) (w 0x130e1fc84c30a55 0x7c24f8c3630859 0x5dc03749f38396 0x1fe43c44177830e)) (q (w 0x1d0439f41878e9e 0x1374365473f800e 0x1cdc3fb87b893eb 0xa9a4fbc007076e) (w 0x19c19649f9812e 0x17bc2b049fb80ca 0x135c27383c493fb 0x1cde39c873689cf))) (q (q (w 0x1fec3a84739800e 0x27fe00380610e6a 0x256641289590011 0xa92500c03b03e5) (w 0x28161488a038172 0x1a52503c0b50549 0x104c32e4a0988fa 0x283601d81f09417)) (q (w 0x1582507c67b0d25 0x6f40f64a118be2 0x5f40c8806e9427 0x285e027808c942b) (w 0x1d6603087410eb1 0x2e41544a198f66 0x2876027821c9437 0x1d0a50fc0bb054d)))) (q (q (q (w 0x18401c874f0ff2 0x288e0c6806e9443 0xf12512c41f08a5 0x1b32271c4e309aa) (w 0x72c2c14a278b8a 0x28ae27586d09453 0x13ec2934a2d8bf2 0x28c635a866a945f)) (q (w 0x1a5a519c2910541 0x58c2934a3588fa 0xa9251cc4bf146f 0x1a0434b4a3b8cd2) (w 0x28fe2df857c947b 0x1a4a520c41f08b1 0x1abc3664a438cfa 0x291e27586ce948b))) (q (q (w 0x1b3436785ed09cd 0x29261ec86d289cf 0x1a42525c4df0879 0x19f43484a4d8cc2) (w 0x294614882a4949f 0xedc3a887fb0f6d 0x18243008a5380c2 0x19fc231869494ab)) (q (w 0x2966340869494af 0x23ac481871b1201 0x1b3c33382a094b7 0x1e163f8878494bb) (w 0x252a52fc3770abd 0x205c0044a618e0e 0x101429e4a63924e 0x20bc4c8806e94cb))))) (q (q (q (q (w 0x121423d89ac9323 0x29a638d869894cf 0x1a62535c7190d31 0xa4c1504a6d890a) (w 0x22b4403800894df 0x29c62fc8560915b 0x1e0a539c3770ac9 0x17e436647838ff6)) (q (w 0x237a53bc6b514eb 0x254253cc8cb04fe 0x29e653c827104ea 0x25de42389770011) (w 0x29ee42189750011 0x10d23b2c7fb0ec9 0xe242c14a7d897e 0x206c4a0800894ff))) (q (q (w 0x2a0634284569283 0x1b32541c4130861 0xd5c2b24a858bea 0x2a2616c893a950f) (w 0x233c0044a8b85e2 0x9ac03748cf9016 0x2a3e2428a68951b 0xac2548c1c903e1)) (q (w 0x4f40374a93862a 0x2a5e33182b8952b 0x724549ca93062a 0xc46188806e9533) (w 0x241ab83590759 0xc6434386f89537 0x14fc2c48558953b 0x2a8635a82c6953f)))) (q (q (q (w 0x1ffe3ff88610011 0xad4430c65f058d 0x139e35784e69547 0x22543ca870011) (w 0x1a2422c48ef91de 0x186437c4aa58712 0x29ae2418a6a954f 0x1b2a554c1cb03dd)) (q (w 0x7ca555c3d907ae 0x17d43234aad84ea 0x17d43694aaf84ea 0x2ace2f785689563) (w 0x279255ac5f90abd 0xb8c4714ab785c6 0x20bc0044ab985be 0x2aee1718874905f))) (q (q (w 0x2af633d87030d21 0xad255fc1c900dd 0xb2c4644ac1861a 0x200c0044ac385be) (w 0x2b1627286ce9007 0x227c43d870709cd 0x14f2273c893113a 0x13940c184050902)) (q (w 0x23be40788ee958f 0x20ba401c8871005 0x258e23d882f92c6 0x1ac4564c6b30789) (w 0x20dc4b580089597 0x110a566c18312d7 0xc7c1584acf86ee 0xc8c15a4ad18392)))))) (q (q (q (q (q (w 0x2b5617088ee95a7 0x13ec3734ad79006 0xc46187831095b3 0x2a8a3a0c7410f7d) (w 0x2b6e14a81090642 0x2b7635a86bb13d1 0x2b7e275841f0879 0x242c0044ae1816e)) (q (w 0x2b8e25e84349217 0x1bea548c2651521 0x22572c50d0d0a 0xc9c037495f92be) (w 0x16ec1604ae7864a 0x241c16988c68b77 0x2bae34382b495d3 0xb12576c7030d9d))) (q (q (w 0x1edc1db4aef863e 0x29163848a4495e3 0x7c2579c6070c61 0x8145774af58476) (w 0x42419082c695df 0x2be6577806f15ef 0x1b9a57dc71d1509 0x1ba257ec64f0caa)) (q (w 0x1122374c6eb0c92 0x12ac28b46eb8826 0x1d419d4aff828a 0x17cc5644b0180ee) (w 0x2b2636986cf0bd2 0x189411f82390589 0xffc31b4b038b7e 0x1cd2583c25d160b)))) (q (q (q (w 0x14fc2ab4b098ff6 0x181c27d86e89617 0x3541c48458961b 0x1ccc3da83b6961f) (w 0x22411a806e8e67 0xa0c137806e846b 0x2a9e3578aa69623 0x9fc589c04103e5)) (q (w 0x2c5e1c4857c962b 0x1ba58cc1cb0afd 0x34c037426d84da 0x2c762f585609637) (w 0x1ba58fc4210881 0x2c8e09f8b218112 0x2c963aa87f10f3d 0xf12593c4a50219))) (q (q (w 0xb1a2e0c3dd0b82 0x2c7a594c295061a 0x1fe43a544d789ae 0xffc1db804b0f6a) (w 0x1c9434947b587f2 0x1b341eb8aca963f 0x1a2453f4ac99592 0x2cae1fd839e9597)) (q (w 0x5ec5114b2d8b56 0x2cbe32885569447 0x3922b1c5f10ac5 0x213c0044b318066) (w 0x14410e497d92fa 0xedc39d87ba9667 0x1b4a3ddc7d10e77 0x3bc0f54b358bf6))))) (q (q (q (q (w 0x2cde120834081df 0x10c259cc6af12f9 0x35415a4b3b815a 0x2cfe38d86d2967b) (w 0x1a425a0c03301d1 0x57c5a04b4388fe 0x2d1e2388694968b 0x2a0a5a4c3630869)) (q (w 0x11b43484b4b86c6 0x156432b8430969b 0x2d4625f8b48969f 0x11c434b4b538162) (w 0x2d5e0b480e296ab 0x15725acc02903cd 0x11625adc3630b3a 0x199432f8b5d81aa))) (q (q (w 0xf7e1ef821c96bf 0x15525b0c71b0d25 0xcc0f34b638a7e 0x1ee41db4b6584b2) (w 0x2d9e1fd852a8f73 0xad25b4c7170d25 0x29c5a24b6b85f2 0x2dbe209842e96db)) (q (w 0xaca5b8c65f16c1 0x1fe43a74b738396 0x1a425bac0610f82 0x5140874b778e32) (w 0x2dee29f857496f3 0x1d440304b7d8702 0x97c0c380608ea3 0x9dc133806e830f)))) (q (q (q (w 0x2dfe1c0857884bf 0x1c9c5c0c4690d29 0xa7c32d842e9707 0x2e1e1fd83a0970b) (w 0x10ba5b1c36316c5 0x12f42174b898ca6 0x2e3602083ac9717 0x10fa5c7c0ad01d1)) (q (w 0x2ca25c8c2a50cd2 0x8ec54a4b938d7a 0x10f254ac2b7056a 0x17143684b9589d6) (w 0x6bc2cf81e6972f 0x2e6e14982a69733 0x255a3dfc7bf076d 0x107c2464b9d85c6))) (q (q (w 0x2e7e27584410886 0xd0a5d0c67d0d2d 0x1a043494ba384e2 0x116c2118516974b) (w 0x18642be442388b2 0xa745974ba78d06 0x1fdc3a34ba98d8a 0x1ea63fb87a88e8f)) (q (w 0x2eae3fc8731000d 0x2eb6027817f024d 0x111a5d7c69d0dcd 0x7c25d8c41909ee) (w 0x2ed61408bb3807e 0x1ba5dbc5c30411 0x72c5654bb9902e 0x2ef61fd86369777))))))) (q (q (q (q (q (q (w 0x3544b3c9670011 0xefc2774bbf8046 0x104c22544ef8772 0x2f0e02081ee9783) (w 0x19125e2c6530859 0x2dba5e3c3f107d6 0x197c37e4bc98162 0xec04646fd8dfe)) (q (w 0x2f2e06a80fc8dff 0xcae194832b00dd 0x20925e6c27d1519 0x261a403c8070b5a) (w 0xea2412c8af0b2e 0x22ea5e7c35706b2 0x209641285ad0b2a 0x2f460d981a71171))) (q (q (w 0x2f4e18b831500dd 0x2a3258bc689162d 0x2a361a2834b028e 0x1286250849f08a5) (w 0x25f25eac14700dd 0x169c4c34bd78cde 0x16fc1e24bd98b1e 0x2f6e322864707ba)) (q (w 0x2afa5eec1c90565 0x2afe15a82b301a6 0x224b8c9710011 0x204c48544ef89de) (w 0x2f861ae856497bf 0x10a632b84290ab1 0x10b25f1cacb129d 0xa41d74be58826)))) (q (q (q (w 0x2fa6056842e97cf 0x18643224beb8826 0x249c27188808c8b 0xefe1df800897db) (w 0xd2a5e7cbcf17b5 0x102450b4bdb8e52 0x24f427d8930942f 0x19cc4894bef9266)) (q (w 0x128c25282c697e3 0x1b0421384ee8947 0x2fce16b8906894b 0xb0a5fac1af11b5) (w 0x2e9a161c2c90cce 0x1fc43aa42c98712 0x2c9659280608eab 0x116a5fbc02901ed))) (q (q (w 0x200a5fcc6890712 0x198422d4bfb85de 0xfac29d445588aa 0x304090445b87de) (w 0xc4408482c3042a 0x9dc133818900de 0x10542eb89f68183 0x1b1400a81a1082e)) (q (w 0x1a745c2842f086a 0x1b0440d84ee97fb 0x1fe43b644ef884e 0xe4c223476d8e9e) (w 0x1db40304bff8a4a 0x30060de81f08edb 0x1d061db87410ee9 0x10b23bac37f1659))))) (q (q (q (q (w 0x10544fb4c038852 0x10bc0d681a1082e 0x2fdc0f34c05970a 0x301e189897c97ef) (w 0x273a604c0411559 0x2b45c24c0b835e 0x303e16b885a981b 0x30462eb85c91809)) (q (w 0x205c14a830d0561 0x1294011802505ae 0x1b12252cbdf09de 0x81c16244ef8d3a) (w 0x2c62103c2950d7a 0x170410c4b198d16 0x249c5e9804f043a 0xc3426a892d102e))) (q (q (w 0x81c27144d585ae 0x2ff2271c9751272 0x24f44538bed0b5e 0x12bc49288151256) (w 0x2b460884ee8b83 0x266c4d088651162 0x205e1f0882712b6 0x13560c484d50681)) (q (w 0xb5c432c92d1771 0x3e2493c30d062e 0x536069814d023e 0xa5401180250561) (w 0x17024bac86500de 0x534060885b015a 0x14c4296897500d2 0x109c14b83450e2a)))) (q (q (q (w 0x9dc49384e30222 0x135413c827104ce 0x2d6407f40c18312 0x17246028097053a) (w 0x14c44d084ef0bae 0xf8425783450e2a 0x5362d4895b104e 0x1c5434386bb0df1)) (q (w 0x266c458814d102e 0x90406083f1125a 0x9c41338277124e 0x12bc0c484d504f2) (w 0x2f7c252894105ae 0x213c34382ba8183 0x1bea0a6c023004a 0x35c15a43e18cce))) (q (q (w 0x3045fd44a58d1a 0x1fb2060c2ed119e 0xedc30987b70ff6 0x138e203853489ab) (w 0x41400387370ecd 0x14c61ae842c8a5b 0x1ba2e0c03d142d 0xa7a134c27b04d2)) (q (w 0x1fe43bb45c98cb2 0x1cc600381b90e62 0x43a39bc4bd1709 0x1ede0278125077e) (w 0x1b123f6c3630ab9 0x13d43804817897a 0x180c12d8a52904f 0x273a458c6310c6e)))))) (q (q (q (q (q (w 0x2f4a493c5a30b52 0xd0418683170f6e 0x1ede4a080c11216 0x1eda1cec3630739) (w 0x1a7440b47b792be 0x1cd639a80069217 0x1c02496cb250611 0x1d6a4adc6870d76)) (q (w 0x1824cdc0071612 0x16c437147558eaa 0x285e1c48b8c9343 0x1ede17787b71005) (w 0x2c2638a850d0a6d 0x15da4b7c96f0011 0x2d663038b258a7e 0x2bfa5c6c40700dd))) (q (q (w 0x8e45db4aff87de 0xe361ac838c976f 0xe3a1c5c3590715 0xfbc28a438f86b2) (w 0x14661f785188a2b 0xdf2312c3f10c49 0xd6c212437d86ae 0x145e1f78516884b)) (q (w 0x73a0e9c02503a5 0xfc431141cf804a 0x74601281d08c47 0x37206cc02301b1) (w 0x8c06d40dd8046 0x102e1f5840a81b7 0x103a206c3eb0819 0x8402243eb87d6)))) (q (q (q (w 0x10e0108042808b 0xdea023c021008d 0xfbc591437b86ae 0x8d61f8823487df) (w 0x342207c32312b5 0xf8c20040d18036 0xe0e00f83828803 0xe1a1c2c01f0709)) (q (w 0x6401a4387803e 0xde00c8036806b 0xdba01cc0190071 0xd3c1b9436f869e) (w 0x14161f3850486e7 0x1852283c3e70a0d 0xfa4309461587d2 0xdc61a783708c27))) (q (q (w 0x1522201c3e30805 0xd4c20e454986aa 0x33e00d80ce883b 0x71a0e2c01d0389) (w 0xa5456841c7803a 0x2b4614a8aee92b7 0x2a8a577c5891615 0x645104aa3852a)) (q (w 0xfc61f88b029443 0x1352564c3571591 0x221c27344d587d2 0x221e14a8af889cf) (w 0x2d923dac3e30f69 0x2f1c5e74af98b56 0x2a360118a8c9607 0x182003c73d000d))))) (q (q (q (q (w 0x1d3c030473d8ea6 0x1863ab80608e9f 0x10721dbc7bd076d 0x1f7c2a4441d8f92) (w 0x1d5e3f185488ea7 0x15223dec7dd0a91 0x1fe43b145498fc2 0x1d3e3fc874e8ec7)) (q (w 0x1e523dec7f90f79 0x1fec3d347958ff6 0x1f263fd87cc8f4f 0x1cd23e6c7fb0fcd) (w 0x1fec57847358ff6 0x1d4e3fd87528fbb 0x1d723d8c7f70f61 0x1fdc3bc475d8fee))) (q (q (w 0x1df63fb877c8ef3 0x1d5a2a4c7f70a91 0x1f643b947578fe2 0x1eae3ec87aa8ee7) (w 0x182003c7d9000d 0x1f641db40618fb2 0x1d263d18748876f 0x1d823a6c7a30e99)) (q (w 0x1e8c3b547618f46 0x1e063d187808ed7 0x1e723c8c7a30f21 0xd5c004479d8f46) (w 0xee61dc800886af 0x221adc35b0011 0xd3400443c18782 0xd661ac8008869b)))) (q (q (q (w 0x223d1c81d0011 0x25ec00447d992ba 0xf1641083c48013 0xe121c1c3510705) (w 0xd441c3438586a2 0xe0e1f28382870f 0xe1a1c2c3e50709 0x20ac4af438787ca)) (q (w 0xe361f6838c8fbf 0xe3a1c5c3ed0715 0x207c1a6438f87da 0xd660138358869b) (w 0x1f6200bc0170f45 0x20ac1e243ed9052 0x1e8e41d896e878b 0x259a3ecc83f12e1))) (q (q (w 0x212c00447e19066 0x139e44684e68013 0x1ba3f1c68b1451 0xd5c22047e78fbe) (w 0x21e40d788948fe3 0x1fe633484408fef 0xc4403781090585 0x20762a1865c8ff7)) (q (w 0x1efc39d841d0e7e 0x218220ec4f909f6 0x9dc3fd481f8cc6 0x1aec162482184ce) (w 0x1ce2414c2950646 0x12b2415c2890516 0x1a2c0e844ad8d7e 0xa5415882b51077)))))))) (q (q (q (q (q (q (q (w 0x2236138834090c3 0x99c12f80d310c1 0x2576186888d0682 0x996139826512e9) (w 0x14d629e86f30a69 0x22da4afc6650879 0x1a424b3c9c10b46 0x25c633e896f8e2e)) (q (w 0x25d616782e51191 0x15942b083d906f5 0x19f433f89b692f7 0x21ec166888095e3) (w 0x17142ab497592ea 0xf9450c83869647 0x2ee6128863696cb 0x2f1e38d87191295))) (q (q (w 0x200a596c0331659 0x2fb65318bcf859e 0x2ff646282cd11d1 0x233a602c583107d) (w 0x2da447f4c11859a 0x30466088a629827 0xcea29cc53912d5 0x305e0b48c1584b2)) (q (w 0xe7260cc9a51356 0x9c1ad4c1b8b4a 0x294a60ec45508ae 0x1fcc3094c1f87f2) (w 0xb0411385b900c2 0x15f2610c6a90dca 0x2d6a377c4550dde 0xb2c5314b5b8baa)))) (q (q (q (w 0x309604b82a89847 0x59c17b87950ea1 0xa9a613c15f02ae 0x293a614c6cf0cce) (w 0x6bc14f4c2b88d2 0x30be538894c985b 0x233a618c417085d 0x2ce43674c3385a6)) (q (w 0x30de01581e2986b 0x30e634483890b09 0x30ee01985ab03cd 0xbc61ec16701d1) (w 0x13e427f8a52987f 0x2e0633f8b809883 0x1694621c363169d 0x311e056829e988b))) (q (q (w 0x312639e87b10709 0x312e33a86070dc9 0x2b62626c46d0d2d 0xdfc1cd4ad98cee) (w 0xd6c3354c4f86ba 0x314e30187dc98a3 0x1efa62ac56b03a1 0x31662588c578976)) (q (w 0x27da62dc3630ab1 0x156262ec0a10166 0x8f43124c5f86ba 0xcea630c57d0b06) (w 0x2454490816905fe 0x318e12c87030e32 0x940e683c10c49 0x31961c48acb0afa))))) (q (q (q (q (w 0xcec633c16912d5 0x28cc4824c698e32 0x31a63818c6905fe 0x2b62635c6a91895) (w 0x8ec0e84c6d8d52 0x9646348c6298df 0xe8c2b24c638ffe 0x29c25f842e8747)) (q (w 0x35c28b845298d3 0xad463782b681af 0x24245198a5a98e3 0x23a252dc71b18c6) (w 0x29ec52d89071466 0x19fc5a64a5b8e2e 0x318e0b4833a969b 0x31ce0b4815d1125))) (q (q (w 0x155a63ac0c501c9 0xbfc56c4c778356 0x2e945ef4c798d52 0x1f0252dca5b18f7) (w 0x155a63ec4030e66 0x1cf263fc53f0b1a 0x342640c3010606 0x320419d4c8389fe)) (q (w 0x321e5388934990b 0xa7a644c385088d 0xac0178c851056 0x5a412c81af1732) (w 0x24cc49e8ac3190e 0xb2c40a89251256 0x24f63818719015a 0x1c6c1698a711195)))) (q (q (q (w 0x321e616894c990b 0xa1c38d80ad190a 0x35e06b8458990b 0x1c6c49e8c851245) (w 0x24e41658950927b 0x24f638d8717127a 0x392642c0331731 0x2fd2645c01b0032)) (q (w 0x17d453d4bf5834e 0x25045b886ce991b 0x31415d493d927a 0x24f2648c1bd191f) (w 0xc5c12f493d9846 0x296a649c34b068a 0x24f641787ff127a 0x296e35885eb0da1))) (q (q (w 0x18ca183c3070dcd 0x1ba264ac6030b8e 0x10ba64bc6350a42 0x38a64cc4150962) (w 0x15042ab4c9b818a 0x1b8a64fc5c7193b 0x25da650c6070cea 0x2f84218493d927a)) (q (w 0x32963928ba49947 0x22653c3171621 0x1c6c5d2493d927a 0x32ae17f86e69953) (w 0x22b2656c5d30f71 0x182c4ff493d927a 0x32c64e78839195f 0x17e446f8809195d)))))) (q (q (q (q (q (w 0xd3c20b8cb10ace 0x147c21a842f06ba 0x32be37386e507ce 0x10c4658c4bb06e1) (w 0x1cd4659c417085e 0x25b465ac7510f4e 0x32d241cc839132e 0x17e446688d31012)) (q (w 0x20261c888390ac2 0x32bc38f8c2f1195 0x29c44e04839860a 0xda43ee499791b2) (w 0x32be64f855d185f 0x105c32e85510861 0x32de0d181b10e6a 0x32dc64f8c2f169d))) (q (q (w 0x10c41b68734985f 0x30bc32d828d051e 0xc1430586e4985f 0xfe46294cb98d52) (w 0x1f72629c6370c66 0x94462985cb0bb6 0x150c214865c8b97 0x13fc18345db8346)) (q (w 0x32cc0684cbb8d52 0x1d543d38c2f0ebe 0x326461f802b0ea2 0x176a659c0e301d2) (w 0x180c37145db851a 0x10bc25d851f0fba 0x32643a88735082e 0x6c5988822997b)))) (q (q (q (w 0xd4c1aa865c997f 0xfa41f386e29983 0x202465f8cbc9987 0x6841698cc31972) (w 0x330414f81af035a 0x30fc65d86a9050e 0x1f72404c0ad0cde 0x71c25d8cbd8a8a)) (q (w 0x105c0f2865d085e 0x1cd42d6803304c6 0x1d4465a87890efe 0x3264660874f00c2) (w 0x1aa466188091072 0x6bc0d681a105a6 0x32ec6458287053e 0x2026056866f187e))) (q (q (w 0x3084296c0950a59 0xc1465c86e50c22 0x20245a080e3196a 0x330c65d8c99187e) (w 0x6bc0d681a105aa 0x1aa41438cc1053e 0x202633780ad1916 0x1b9a41cc76d02e1)) (q (w 0x197265ac12d025e 0x105c308860f0eae 0x1dc418287390dca 0x32d40b888390ede) (w 0x5c63548cc11986 0x10bc21883cf06e1 0x1d443d28735082e 0x4d418347578e9e))))) (q (q (q (q (w 0x126c29643078d52 0x1b9c37286111842 0xc1c3ab83051972 0x330c0b88b4101c6) (w 0x5c664586a91982 0x1b8c2cb856f03c9 0x133c1da84930f7a 0xdc43d287a90f9e)) (q (w 0x19742178431079e 0x266c068449b8cde 0x15be20984170a5b 0x1f243a983b5099d) (w 0x7942b881c70ef6 0x126c1e785ad073e 0x15bc32e842f0862 0x394074807b00fa))) (q (q (w 0x5c402b8055005e 0x6bc6608c8b1012 0xa7c16a81a1035a 0x19bc35480ad050e) (w 0x126e0cf82f682e3 0x105425884f90939 0x24f40b888ee8ae3 0x1dc664c8c2e82e3)) (q (w 0x27405585db0e69 0x13ec06845db8ee2 0x197429f8c208f7b 0xa3c20b80950eae) (w 0x1d543af80d1000a 0xcec313802b048e 0x2d5c3978b4101d2 0x1b5428d816918f2)))) (q (q (q (w 0xbfc19986a91986 0x1054249842e8f93 0x2dbc1e78a829013 0x266e3ee87d70a0a) (w 0x30be0aa813501c5 0x32fe12b81650675 0x5c4662c2cb11dd 0x32d418380e282e3)) (q (w 0x41461043078d52 0x24243908914998f 0xe1c65e865c9993 0xe7c20b80c906be) (w 0xcc59883fb0742 0x1cf43ab87350f62 0x32646608c8b0ea2 0x17e4368435f8b52))) (q (q (w 0x239647289d5197b 0x1c244658cbd1299 0xb4c14f81af11ca 0x1c244754ccb850e) (w 0x1c7c4f14ccd920a 0x1c144a84ccf8e12 0x3332668cccf12ae 0x3440724ccb9996)) (q (w 0xc669c02b199b 0x1d543d2875f06e2 0x332a66acc8b0e9e 0x23ba665cb39198a) (w 0x5c46658cd7815a 0x22c44d087dc82e3 0x12ec291851f069e 0x3264661842f0862))))))) (q (q (q (q (q (q (w 0xd4c2e582f69163 0x16a414b815f1162 0x32e43a8874f0f26 0x322c18386a91986) (w 0x2a0a4d0c66f1932 0x1dc46598b6f1962 0x1d442d486a90cde 0x2d04645874f0f4a)) (q (w 0x10c2658c0e90056 0x32c2665c353069e 0xc1c3548cc31342 0x33663378cb91996) (w 0x1272664ca331991 0x105408084b91012 0x127608b842e8203 0x336e146828f0e69))) (q (q (w 0x1b8a664ccd91991 0x12ec28f87dd0b6a 0x332c661842f0cba 0x28cc48d4cd99932) (w 0x98c0ef4cdd8e3e 0x2f8a0cdc1f90336 0x66c0ce81bd0382 0x7e4465419b8936)) (q (w 0x7644a6819d14e2 0x250c4a4819b0b46 0xac39a849b19ba 0x105c0688b3101ca) (w 0xa5c66c86570826 0x1e4c3c4815f1996 0x1d543af87510e9e 0xc1c3548cc31916)))) (q (q (q (w 0x1834644419b8cde 0xdb43ee8cd50dc6 0x1cd425d851f06ca 0xa34147842f0862) (w 0x1cf43d8819b0cb6 0x322c3548cc30ea2 0x19bc64c8ccb060e 0x1ce40cf82128337)) (q (w 0xdac1e983d105ee 0x1da43b1873b0f26 0x105c61081050ece 0x88c21a842f0cb6) (w 0x147c30882270c1e 0x66c18286e70dca 0x1aa4661829702be 0x326466583071916))) (q (q (w 0x15043ee419b8cde 0x1d5c218865d06d2 0x1d446658005082e 0x1b8c2b68384833f) (w 0x104c27d84470cba 0x1d7c64c819f01a2 0x330c39e87b10eaa 0x1aa4661875119b6)) (q (w 0xf1c295419f9996 0x1f7408284bb14fa 0x254068875b0eca 0x315a04acc991996) (w 0xa34147842f0e7e 0x183c04a82c10cb6 0xc143728c6d044e 0x38c074802b033e))))) (q (q (q (q (w 0x330c64c819b1682 0x332c1838c8b0d52 0x1c7c4e2419b8cde 0x1c744a8419f8e42) (w 0x66c0cfc19f1296 0x1d4c3bd419b9992 0x10c432e81c70aa6 0x71a0ecc195082e)) (q (w 0xf542f3436b8ef6 0x1cd400a81a9086a 0x7641b587cd196e 0x6a60ca8ccb0d52) (w 0x71c00a87350ef5 0x6a432d828f0862 0x79c2d88607032a 0x16a431b81e50c6a))) (q (q (w 0x1ec02b8ccb1916 0x19bc01780e900fa 0x66c61f819f00af 0x1d5428d899a8337) (w 0x32e4301872f0ea2 0x330c36a868f0c4e 0x1f220cfc66f0d52 0x32fc66583071916)) (q (w 0xf3c26741a985fe 0x14142098a83085e 0x1d3c3aa87cb0fae 0x1f4426741d99012) (w 0x10bc1e783d38e76 0x1d4e66584131506 0x1d8e21783cf0861 0x1d8c32d8417198d)))) (q (q (q (w 0x14143e987650fba 0x764308860f0ea6 0xb3c404819f0352 0xbfc37386e5197e) (w 0xc1c665819b0666 0x19bc3548cc31916 0xa3c1af419b8d1e 0xbda0cfc0050006)) (q (w 0x16cc31981a984a2 0x19743b187dd0b6a 0xd7e64c8ccb18d2 0x183e1fc84bb0a49) (w 0xc2e082830b0581 0xc2c5b6837114f9 0x3264665873503fa 0x1f7466987651916))) (q (q (w 0xd7c20985070c1e 0x332c2d487711932 0x6a40f3430b9916 0x31a439a80150056) (w 0xc2c32d828d0862 0x16a46658771033e 0x1e843a787a50f26 0x1d7c3eb875100c2)) (q (w 0x1f720d4cc8b0eaa 0x194c355830b8ec6 0x326466587510352 0x1c244a241a99916) (w 0x15440ef435f933e 0x924304822b0a92 0xfec2a683708a93 0x1e942a486350c66)))))) (q (q (q (q (q (w 0x152612487330f72 0x15242da85b30c65 0xc147865d0a93 0x77a2a6c249000a) (w 0x79a2d9c1bf0332 0x15223a9c02b002a 0xdc22a4c2490b66 0x18d431983fb0b8e)) (q (w 0x2eac3dc87a50c0a 0x152432e828d0e72 0x10c43b1854d0ea6 0x9246458c991996) (w 0xdc453e849a8a93 0x7940ef80330346 0x1e74665873f037e 0x332c3df87330f4a))) (q (q (w 0x2e5c319449b9932 0x126a2d9c6050a9b 0x141c666860f0056 0x32642a48413082e) (w 0x1d6c12485a91916 0x6ac17b449b8fa6 0x31a411581df0a93 0x1d4c1b887bf0f3a)) (q (w 0x1e9421885a90492 0x326466587630e66 0x1e262ea82f68ecf 0x31a41b887670c66) (w 0x16a412484310ea6 0x1ccc3d287bf0f3a 0x1d9e64c8ccb0ec6 0xfec0f2822b0c69)))) (q (q (q (w 0x1d9a3d0c2490066 0x16a43d0849b0ca6 0x18dc1e884348937 0x126c3ee83f90976) (w 0x16a40d482490b66 0x2ce414b835f19a2 0x2a0a0d4cc991996 0x1e943b8849b86e2)) (q (w 0xfe43a787511966 0x1714319863707d2 0x96419d82bf0da2 0x2d046458ccb0b52) (w 0xafe0b480e90056 0x1974064828d0e71 0xdc429485410a0e 0x10c43b187dd0806))) (q (q (w 0x3423b3cc991996 0x1f723b8c413082e 0x1dc43b187670d56 0x1e943e087d70ebe) (w 0x1d3c3a887550e7a 0x1d9e0b48c991996 0x1f261f183e70a51 0x322c59c82bf0ecd)) (q (w 0x3a40158b4116ae 0xcea15fc1690f92 0xafc3b3c24705f6 0xdc20d4c1a902d2) (w 0x1e9415fc28d103a 0x1f363df87330e7e 0x327a2ddc5bb0cb9 0x1e941b885498a92))))) (q (q (q (q (w 0xa3439c8bab0f2e 0x332c21887cd0b76 0x1cfc0fc82f68b77 0x1c3cd41f98f3a) (w 0x7ec0fe82f7000f 0x196c16081f90f7e 0x155a0fdcccb0b76 0x1e941b881a30f12)) (q (w 0x1efc399879d0e7e 0x194432986ab0862 0x332c66885a903f6 0x1aac0fe82c083f7) (w 0x1f0c39c87dd051a 0xcec12c84030f8a 0x149c25f84bb03f6 0x31c098802b0a52))) (q (q (w 0x38c0748133026a 0x6a402f81571682 0x326466582971916 0x8ac2a981de80bf) (w 0x6a612486350c6e 0x8b40ef85530c65 0xbda0fdc2490452 0x2540fd82c103ee)) (q (w 0xdc40d4852301c6 0x1d443ce87a50f42 0x332c3ee87bf0e66 0x2562d48c8b1932) (w 0x15241b880331655 0x1d3c5b287930f4a 0x9242d941a99916 0x2ce414b80950352)))) (q (q (q (w 0x92466a40958b52 0x2543a9836d06ca 0x19243278cd10b52 0x10c421786710ce6) (w 0x17c326876318d2 0x6a60a68c50812b 0xbe43368bdf0522 0x7ee59c82590676)) (q (w 0x1f5c20185070a51 0x1d9c3a787550f82 0x21020fec1691682 0x3a21b2c84d0e0a) (w 0xd940fe45078056 0x326404a816903f6 0x17c32687630ce6 0xd7c0b487c8812b))) (q (q (w 0x155c3d4837083f7 0x1b4420185c50f8a 0x30bc0ed81dd0a52 0x55c19d8b4101d2) (w 0x55c17e8c151672 0x7f62fc89ce83bb 0x1b44472870511be 0x30540ee836d059a)) (q (w 0x7760ab8b3905fa 0x16e464f81db0c65 0x17143d687bf06e2 0x3a401586d103f2) (w 0x31c09882c11682 0x33442d480e30266 0x25402c815703ba 0x19342188c690ec6))))))))) (q (q (q (q (q (q (q (q (w 0x17c32786490c96 0x2ce414b8ccb1932 0x100431b405f83f6 0x25636887c10b8a) (w 0x2d0460a82fb0e9e 0x4c62d48c8b04b2 0x1f443aa86050e75 0x77612c854d099e)) (q (w 0x6ea0fccb970c6d 0x30ec30a81e50382 0x2543f9803306c6 0xa5c3a780610eee) (w 0x2520ddc7531672 0xa3414780331756 0x89c11582c103ca 0x1b442e286330376))) (q (q (w 0x1ab424b8337059a 0x10c43a981dd076a 0x9646658b39085e 0x1dc459841bb82ba) (w 0x1d3c3aa80950ebe 0x25612c85a91916 0x1efc160876b0209 0x17143198605044e)) (q (w 0x105c04a82fb0da2 0x6ec32d8653082a 0x332c59c813102ba 0x2562d48c8b04b2) (w 0x4c61e483c70869 0x25436885c50c6e 0x2562d482591672 0x6ee17e81551829)))) (q (q (q (w 0x7761f183e90c69 0x16a412c81bb012a 0x1c1c38289c4812b 0x278c38e89ca8377) (w 0x29844ab41bb8376 0x1c2439089ca83f7 0x89c04a81fa844f 0x3a202fc05f0376)) (q (w 0x89c0fd809582ca 0x66c02f802f187e 0x25f202fc171127a 0x64073419b8e12) (w 0x12c429341bb8036 0x89e01981e283f7 0x17e0b88c2500bd 0x10bc0b8c76307a5))) (q (q (w 0xffc3a8428f9012 0x14aa17dc63718a6 0x17c3ff42fd82c2 0x256017809480bf) (w 0x155a1afc13301c5 0x17c53143658346 0x94412c88ca80bf 0x25341438c2c87a7)) (q (w 0x17e4619449791d6 0xad224bc49711d6 0x2682291c449018a 0x15c6658cb102d2) (w 0x32e418386a91986 0x40441c45498cde 0x10043018b410fba 0x1aa431b86330262))))) (q (q (q (q (w 0x1d643e387511996 0x104c18541019916 0x1b9440485050c06 0xc2e6658cc30dce) (w 0x40412083471281 0xbe417f86d30b8a 0x1f6c3a885490616 0x322c65c80570eb2)) (q (w 0x16a43548cc3060e 0x68460645498cde 0x147c3018c270402 0x1e0c37386e50582) (w 0x67c08281690b96 0x32640af87650bb6 0x332c65888b10cb6 0x32e466180570ea2))) (q (q (w 0x16a418386a91916 0xd1c24b41058cde 0x1b4c2e28c530482 0x32c40b4810505f2) (w 0x15c3a88ccb1932 0x322c18386a91986 0x4162d4866f1972 0x125c0808241068d)) (q (w 0xbe417f86d30b8a 0x1f6c2a481050616 0x322c18387510eb2 0x1aa46618cb900ae) (w 0x30a202bc66f0b52 0x40605688ef012e 0x236a02bcc3500ae 0x1baa082c8df0bde)))) (q (q (q (w 0x17d40fe419f8ce6 0x23fc2f788fa83fb 0x7dc02582128403 0x1efc3a8874d0486) (w 0x322c2588c3f0fba 0x71c12781de8097 0x1fbc3fa877d0eb2 0x1b8c37383050c26)) (q (w 0x1504217804b051e 0xda41b686570a86 0x6ac5a78aef0aae 0x322c18386a91986) (w 0x29ea025c66f1996 0x12c46741f78bde 0x7dc3d185c5191a 0xb64467404b8da6))) (q (q (w 0x12e369804b191a 0x56e017815b01d1 0x12a127c24f03cd 0x7dc3d1404b8202) (w 0x12c2d186d30203 0x1b2a025c057186a 0x12c53140578bde 0x20bc3ff805f127a)) (q (w 0x17e5ba84008097 0xa3e31986370456 0x10c2025c04b0011 0x1efc39f8417013a) (w 0xb062e985c70aa6 0x31e04e80c701c5 0x327c65785d30fb9 0x125e30286328617)))))) (q (q (q (q (q (w 0x7922a4c1c703c9 0x6540f2454d8456 0x6c40f3419583ce 0x59439e45b38056) (w 0xd2c65383448b73 0x172e30085748b77 0x176e3268be11675 0xd92302c04b1159)) (q (w 0xfa431843658a86 0x1d4c1b846ab87c6 0xd4c1a7842c8d5b 0xf8c1f385248e9b) (w 0x131c2eb86c48ea7 0x1d9e5198bde8baf 0x13323b5c31915d5 0x129412f44cd8f76))) (q (q (w 0x180c37247718682 0x1e2612086328f07 0x25aa3c9c4150859 0xedc3f547298e52) (w 0xb5c47545e38bc6 0xb5c47747ad85a2 0x1e3c13181948f77 0x1f063a880610e6a)) (q (w 0x18143ddc7670f75 0x1f5e0e381e08fa7 0x1f6e1b681b1169d 0xe0a3e9c7d314c5) (w 0x1ee43d88a530a06 0x1fae13c87b68a07 0x1fce3dc85430e71 0x20260ef81bd0565)))) (q (q (q (w 0x15e224bc249092d 0x2b2c4eb484d8cae 0x1552458c9891372 0x88c26a48e58a82) (w 0x8ac11181de927b 0xa36146881c928b 0x4d609581350a4d 0x10c24cdc54118ed)) (q (w 0x2844465499f882e 0x29861ac8ba69343 0x205a507c70f141d 0xf0c3124aeb8ba2) (w 0x15f42c180d7047a 0xfe452a4b758712 0x295631b863307fe 0x26da5f0c5b50cb9))) (q (q (w 0x31325c1c9c31706 0x25c5c54be38cfe 0x2d0e3938b429843 0x309e2aa86570859) (w 0xd2a614c5df18ed 0x13ec3714c3584f2 0x9e41a34c538cee 0xd8c328855498af)) (q (w 0x2892644c5d115d6 0x1e9c3a24ca78a1a 0x3244ff4caf86de 0x106c4fb49ff8196) (w 0x173c4cd44198832 0xad40e68b1a9337 0x3a258dcbd30566 0x2e32051c02b0146))))) (q (q (q (q (w 0x2e3629b853d0a1e 0xe0a658c37d0875 0x15dc2ba81c31432 0x32ce0d785589433) (w 0x32de1c187b10f71 0x17260d785c91965 0x9b2560c2951581 0x6d414f426d8502)) (q (w 0x32fe11b82089967 0x2892661c7af0705 0x1eb2663c67f08c6 0x298a664c9231466) (w 0xb444744ccd85a2 0xd5c2b34cd385c6 0x28fe51f856099ab 0xdf266cc3bb06f9))) (q (q (w 0xf5c1be4aab9556 0x1c643674cdb887a 0x2b242af4cdd89ba 0x57c0714ac98bde) (w 0x19ec357866a99bf 0x338e38c8b8099c3 0x1722672c1691681 0x13ec29245c9815a)) (q (w 0x33a62ea863299cf 0x33ae1fd85ab0c69 0x317625884bb18b9 0x31fa676c1db01d1) (w 0x2945a24c7f835e 0x307e1ff8c1e99df 0x15d2678c6a70dc5 0x1a9c5294cf38cae)))) (q (q (q (w 0x1ba43528c4099eb 0x10ea67bc6071896 0x171c6564cf9883e 0x33ee125833a995b) (w 0x104c2234cfd8602 0x23a40d7893499ff 0x33d63528cf49a03 0x129258ecb1d18c1)) (q (w 0x116421186690296 0xf542924d0388aa 0x1a9c52982fb183e 0x5640b5860b0c06) (w 0x341619d86e915b2 0x18b460f86a50dc9 0x312c32885749a0f 0x114c0a480d89a13))) (q (q (w 0xfec2944d0b88b2 0x343e12f83429a1b 0x2e421f0c3e10569 0x19443624b918172) (w 0x19dc3038b7c9a23 0x2d662c38b5896fb 0x161c33a860716f5 0x19a437982b49a27)) (q (w 0x1bce06a8b5d08aa 0x1a5a047c08f019d 0x2d7634080cf88c6 0x2bca68ac1bd0af5) (w 0x294a68bc3fb0b22 0x1a5a68cc60b0c06 0xc0c5294d1b88f2 0x1b8a68fc3011a3b))))))) (q (q (q (q (q (q (w 0x140433b8d218c0e 0x348e14587348a03 0x34962cf81af03bd 0xd8c2e44d2784b2) (w 0x34a668885548b93 0x6140ba8bd31a1d 0x4ec09f83e09a1f 0x17440d78b0a87c3)) (q (w 0x34b6257843c9a57 0x13de27e84f714a5 0x2822697c14f01e9 0x1a62504c67b0e1e) (w 0x53c1a04d3188e2 0x2dc2214d3385f2 0x34de05d8a4a9a6b 0x34e62e681a313ed))) (q (q (w 0x107c231867f1a15 0x1bbe1c486ee9a77 0x199406c81470df5 0x34f6286845308aa) (w 0x2e02626c67d1899 0x59c0734b818e4e 0x35061c0844c9a7f 0x10f2067c67f019d)) (q (w 0x111a6a1c41f08c6 0x1d42944d45909a 0xf8411a4d4780f2 0xc6434383450686) (w 0x1dc03c863687c3 0x41e083811a9a93 0x2cca08dc17500dd 0x185c2bf4b3384ea)))) (q (q (q (w 0x46e0c2811a8c2f 0x352e27685f30da1 0x1ce26a6c1af0ab9 0x1c745574d4f834a) (w 0x1c143418aa69aa3 0x88c10f8576954f 0x35563be873c9aa7 0x15642ab83d106dd)) (q (w 0x356606980fc9aaf 0xdba653c389194d 0x2c6a6adcbab0f4a 0x12bc3694b1b8d16) (w 0x1a342328a409abb 0x34c15c4d5f81aa 0x9f41358bd300de 0x358633284408573))) (q (q (w 0x14923f9c5410fe5 0x13e42934d6387f6 0x19642ab44b5896a 0xb0420a84309acb) (w 0x195c2aa42c18aa6 0xa7a6b4c4311acf 0x35ae0d7828b0136 0x29926b6cb890d89)) (q (w 0x1ad40044a6588e6 0x2c8609c8b209adf 0x32c241dc83b039d 0x35c620f845f09ba) (w 0x13ec2ba86510dc5 0xac26b9c3810cee 0x28fc63042b1952e 0xb1a54bc67d147f))))) (q (q (q (q (w 0xd645144d758526 0xbbc17089549aef 0x7b404381ee9af3 0x17262d285c89af7) (w 0x26ea6bec14101b5 0x1a1c34689e709f6 0x14fc2c3857693cf 0x36063928a7a9aff)) (q (w 0x360e387872513c5 0x155a5acc67516b1 0x1b9a6c2c53f0b0e 0x187437c4d8789fe) (w 0x1c0c3494d898636 0x363618683429b17 0x363e010802503e1 0x10ea5e3cbc71391))) (q (q (w 0x1c944dc4d9186ae 0x1e443df4d939292 0x255c38589508f23 0x1c5c4aa470b9b06) (w 0x1c6c4f04d8392a2 0x28a26c1cd830e4a 0x1a5c0e581f1074e 0x46c1a043a78d02)) (q (w 0x253c12988dc9b2b 0x252412988d69b2f 0x26bc38b89aa84a7 0x366e25786ce9b33) (w 0x33326cec70d12d5 0x1c0c0044d9f94de 0x368e5b089409b43 0x312a6d2c67b1b15)))) (q (q (q (w 0x12fc2934da78d3a 0x2dae14a8b6a9b53 0x1fec0a08b930411 0x3654138827d00de) (w 0xc3415a82b30392 0x21342254141852a 0x1fee6be82b48413 0x9415b484d858e)) (q (w 0x336c21f4b938046 0xadc0a382b299b7 0x11602281ee9b2b 0x13ec56c8653088d) (w 0x162c29f8b7e9b57 0x36b61fe852896ff 0x36be1fe816b0a55 0x298a022cd7b0089))) (q (q (w 0x36c61508d7b8526 0x35ca6d9c0a716a1 0x36126dac5910c0e 0x36e60d98db78baa) (w 0x2ca26ddc6a914c5 0xaca6dec2950ff6 0x36fe14a81c9063e 0x37065e984a500dd)) (q (w 0x33526e1c0270715 0xe2c2be8c610b7e 0x33566da87e08717 0x36f618686b51b79) (w 0xb026e2c025150d 0x336421d42c1834a 0x1a04231841f01ae 0x3364627843a99b3)))))) (q (q (q (q (q (w 0x313e1c88463083e 0x1b1266cc5c50c61 0x372634e8dc78ba2 0x1b04302830d0689) (w 0x175412286328c0b 0x13ec27c8cb6848b 0x372e3468d7c996f 0x373618682950565)) (q (w 0x112a6e7c3630861 0x112e2c8838119e6 0x129e0a584a70a2d 0x33ce4d6841f1375) (w 0x37464788db511ed 0x156233dc67b12f9 0x1b321b3c367036a 0x25c07d4dd38bda))) (q (q (w 0x14fc2c58c5a9bab 0x376638b8a849baf 0x172a6edc25903bd 0x1cfc3d987bf0706) (w 0xe322e5c415082e 0x9c1c7438d804e 0x377638f8ab0871f 0x1ffa082c1fd0209)) (q (w 0x2ec41741fd816a 0x279e34089e69bbf 0x2d926f0cc8d119d 0x1a9c2b84b65803e) (w 0x33266668cc88ae3 0x2d8a6c4c7131b11 0x17dc5994b638b16 0x2cce16d8a628bef)))) (q (q (q (w 0x2c3a5bec58716f9 0x2e4c54a4b0f88de 0x35e34680d6952b 0x15ba025c1d50095) (w 0x2bc45c1456f8036 0x10661a9841895e3 0x1bba280c6a70a01 0xd3c6ad46ef8d06)) (q (w 0x34ae2c98d2a9707 0x310265bc3e7196d 0x16ac3d04c4187ce 0x116e22d8b8c8f43) (w 0x13da4ffc01b13fd 0xf8c60f44f787ce 0x307e1f48d18971b 0x319268cc6771b55))) (q (q (w 0xf9c2814c658d16 0x2dd63468b748a07 0x76252ac1dd14a9 0x77414741d987ce) (w 0x1d5e6658756851f 0x34123e6c34f0f99 0xf9c20e4d0589f6 0x940138580883b)) (q (w 0x36ae35d8a629ab7 0x2c3a6f1c68b1aed 0xd4c2b74b0f8d1a 0x32de1a88cb68adf) (w 0x140a644c59d1911 0xbc69f450386a2 0xa3e00e828e9a7f 0x2f7a683c3e31a0d))))) (q (q (q (q (w 0x330420e4de58522 0x12b608584ac883b 0x14d626f84730a69 0x1eca3b6c76d02dd) (w 0x351c1c280370e92 0x1ce2660c4fb088e 0x29626f3c1ad0342 0x26a26f4c72708ea)) (q (w 0x37ae313859318ca 0x2f526f6c293143d 0xd2c1a28233010e 0x42c16340878042) (w 0xbb446342338d7e 0x37be2e4891697ab 0x1b8a6f8cd7b054d 0x35a26f9c6e7045a))) (q (q (w 0x37de2d08df586c6 0x84a658c41f1961 0xc3c16147b58f6a 0xdae39a836a861f) (w 0x14926b0cd610da1 0x1a9c27c86e30c52 0x96c1248c409bf3 0x27604e8c309bf7)) (q (w 0xa7a6fec0ab0fb5 0xb060568cb30582 0x230a6ffcd65053d 0x252a700c8bd1b6a) (w 0x1b3a386c9570e1a 0x370a701c6cd07ba 0x2a1a702c471090a 0x371433e8583004e)))) (q (q (q (w 0x381e2e8855c9b8b 0x38264e785a51311 0x38242cf85ab1309 0x22f42c388ba9c13) (w 0x167c4eb4e0b9172 0x164c4e74e0d8b1a 0x382e7058e0d139a 0x22bc45a8e011175)) (q (w 0x2aec42b4e01916e 0x167445c4e0d82d2 0xcea707c6271c12 0x1a7456c4e0d9c1a) (w 0x22dc12c89c49c23 0x385635a8a469c27 0x302e45e8c0b11fd 0xcea70bc2e31211))) (q (q (w 0x28439a4c97992e 0x1a046e64e198e9a 0x387633b88f69c37 0x387e4e681af11f9) (w 0x370a710c0b50551 0x1ba711c47f08d2 0x370a712cd951b7e 0x2b12713c0cf1a36)) (q (w 0x19f42be4ac58e32 0x49e09388029c53 0x74a715c2f91c21 0x6bc0f141d38ad6) (w 0x34f63428d3c9c5b 0x13ec56c8d330a4d 0x38be10f81e29a67 0x1562718c4651449)))))))) (q (q (q (q (q (q (q (w 0x2bf4328829f0856 0x1b4a719c4fb15b2 0x1a3459e4e3589ca 0x38e605b88029c6f) (w 0x113271dc37b0ad1 0x150c0ce4e3d818a 0x38fe7108802833b 0x1ee2720c4fb1471)) (q (w 0xd940e34e439bce 0x391e0b48d0c9c8b 0x2942724c6b50da1 0x45424e4e4b816a) (w 0x12766aa81c6822b 0x37fa6aac1110219 0x6041a04e4d835e 0xacc6e582b09c9f))) (q (q (w 0x39461c084469b97 0x1eca729c2710f6d 0x3141584e558e7e 0x396664d84549caf) (w 0xbf272dc79d05e9 0xa5459e42fd87fe 0x1a2c2c24b3d8d1a 0x39761b18b3a8b0b)) (q (w 0x279444d8e1514c5 0x397e17182e10596 0x355a730c295056d 0x4143684d578c96) (w 0x350c4d74e638d6a 0x17d43684e65937a 0x279447089df0d6a 0x1c5c6a189b89ccf)))) (q (q (q (w 0x399435a86cf1b32 0x13ac4014e679cce 0x235454289aa9cd3 0x1ad47348a859b32) (w 0x36660048e69135a 0x25c0568e679cce 0xa7c3378a630cee 0x193c17182e10596)) (q (w 0x14a2126c259049a 0x221e4c5270792 0x193c14f4e6b9cc6 0x226c27589e49cdb) (w 0x17e446b4e6f935a 0x31944c64e71936a 0x39ce4de89db123e 0x26b44c5846116e9))) (q (q (w 0x27644dd891d19e6 0x350c6f5897e96eb 0x26d423c8ace99e7 0x2442567c9a31302) (w 0x2dd45678d4319e6 0x2dd63138af903be 0x27644dd8acb1315 0x25fc632891099e7)) (q (w 0x2b3c6a189a91bd7 0x189c5ba81bd19e6 0x29fc4bf4acf95f2 0x2a6a53fcd431352) (w 0x260423c8583004e 0x29fe53f89b71346 0x29fc4d6872f1cbd 0x2e646928029037a))))) (q (q (q (q (w 0x19bc36a866d159e 0x146c19986770cea 0x268a53fcaf90c4e 0x2222567c9a91bd6) (w 0x39cc56784eb1a36 0x19b457c8a7f1cde 0x19dc33a866f0daa 0x39b405280ad012e)) (q (w 0x936313824d05c6 0x247c48884eb10fd 0x1b3438b889894ff 0x25c25bac10509d6) (w 0x9347334cf388c6 0xb2c53182e305be 0x39b404b80ad014a 0x298a126c6770cde))) (q (q (w 0x69c33782cb1b32 0x31944444d43849a 0x2b3c2758891112e 0x189c14e8ce51ce6) (w 0x19d436a8d4314fe 0x2fa4171824d0cee 0x29fe32684af05c2 0x208a567c64d17d1)) (q (w 0x20f4408883118ca 0x189c67583ff0eae 0x27842b189d2907b 0xd7441e8e6311c6) (w 0x19d436a864d1676 0x1f2429480ad0cee 0x6840d681a7035e 0x298c1718a7f049a)))) (q (q (q (w 0xc0c18086dd0596 0x33b40b4833b0dbe 0x1b761268169015a 0xb2c53182e31cd5) (w 0x6bc0d38a7f04b2 0x28444e8483d849a 0x2782675c8e113be 0x238e08288e30be2)) (q (w 0x3994739809719c9 0x233a676c6270daa 0x238c6768d438bf2 0x33b60d381af0ac2) (w 0x298c6ccc2951461 0x26d44d3841f0596 0x19b4676891713a6 0x9340d786770cea))) (q (q (w 0xcea53fc6dd14fe 0x29cc4c58e470dbe 0x19bc4d689d119d6 0x9340d381af02d2) (w 0x29fa126c83d0dba 0x3642126c24d05c6 0x265a06bc0d7093e 0x26aa36ec5c905be)) (q (w 0x19bc4bb46df8b92 0x265e1708890907b 0x11b44d286dd1305 0x1ad465e46dd88c6) (w 0xb7c53188e114ff 0x29246b84ceb8596 0x934671896a9493 0x33b45bb89b299db)))))) (q (q (q (q (q (w 0x33b612686770cda 0x17244da8ac9152d 0x11fc38c89a31302 0x1b544d98e2308ea) (w 0x1b726b8c7df0cee 0x9346768d7108d2 0x26dc67189c28dbb 0x19dc33a883d0dba)) (q (w 0x9361718009049a 0x1a5a36ecdc51381 0x29cc4d14ced88d2 0x37161ab8cf89ae3) (w 0x244a6f5c59f0aad 0x1c6c5a68e63974a 0x273c36f89889ccb 0x24445648dee8dbf))) (q (q (w 0x3994654891b121a 0x261a654c7df0e36 0x275a6f7c9cd0b92 0x28445ea4e65963e) (w 0x244448685c9122e 0x244c48d8725169a 0x17244da4a11923e 0x311a5eac9811346)) (q (w 0x20f2733c1af0c9e 0x12f45674e6b994a 0x278423489c51ce7 0x26ac5d086771372) (w 0x20f46548a111cd6 0x19d43368e650cee 0x193c6164a11907a 0x268617689a09953)))) (q (q (q (w 0x25c44aa8e67129a 0x2b244aa4e6592a2 0x17244a689a11b06 0x2544732846d1286) (w 0x28444a78949128e 0x20f412686770cea 0xcc3ba49a18fbe 0x189c6328943152e)) (q (w 0x2844676894a9423 0x251c0568c870cda 0x193c4a789091292 0x93433b86750daa) (w 0x343a508c9a1107a 0x1b3c30286671726 0x274c38d8acf095e 0x26145b687f71ce6))) (q (q (w 0x2fd44da8917189a 0x193c336829f035e 0x20f40ea867701be 0x18163ef80ad1422) (w 0x32a44da8ced1381 0x20f433b866d0c0a 0x2d0c36e4605815a 0xb5c53146dd8a96)) (q (w 0x31962288ac11687 0x24545d28ba1178e 0x189c54b8dc3049a 0x181436e86d51342) (w 0x2e04336883d1422 0x19b436e8a971b86 0x28444d086270daa 0x2ba236ec83d0c0a))))) (q (q (q (q (w 0x1b3c36986b50bf2 0x2b3c25784bd123e 0x2b02574c83d174a 0xb5c5d08a6308a2) (w 0x1c6c596890d131a 0x2a5c1bf8dc315d2 0x284431386d50cda 0x181441e86dd1342)) (q (w 0x28fc1d18ba088a3 0x1b54336860508a2 0xe8e4d08627107a 0x192c228c5d10aad) (w 0xe8c4174605835e 0x39b40d388dc8747 0x276c38d86d30bf2 0x2bc45678e73095e))) (q (q (w 0x26a40568e67139a 0x19d441e8a110746 0x1c6c52b41a78cee 0x1b764db89db0747) (w 0x20f60678b611379 0x346c1c580250b05 0x26da4d0c0cf1c4e 0x19b458f89a1019e)) (q (w 0x69c33b86750daa 0x19bc4bb824d1282 0x27b623089ec9343 0x2602508c1890179) (w 0x346c4a1898d0746 0x1b7636e894e8747 0x13ac44180a5053d 0x25344aa81af189e)))) (q (q (q (w 0x383c32789091292 0xfec28d83911342 0x75412681a70746 0x28fe33686d50cee) (w 0x1acc1e28d0f1925 0x224446b85ed0bf6 0xb5416986d30d9e 0x1c6c6de8a630fbe)) (q (w 0x19dc3368913137a 0x19dc41e8a3e95d3 0x10ea51fc1a70cda 0x118c38c84dd1492) (w 0x25244aa894b083e 0x37a45e38a589493 0x296459f891e94b3 0x118c21d837d07b2))) (q (q (w 0xe445248ae9083e 0xf6633686770746 0x2ba64898de91365 0x296448f84dd1229) (w 0x29241ec8ae908c6 0x19b41d18391147e 0x9340d389a101be 0x33cc4a843a38cee)) (q (w 0xe8c41e894912aa 0x19dc33a866d0dba 0x18121d1c1a7049a 0x26841d189b50b3e) (w 0xe2469d43d98cee 0xf6236ecb5d121a 0x114241ec1a716ba 0x383c41e8917035e))))))) (q (q (q (q (q (q (w 0x37c32586dd0722 0x69c4d083a303aa 0x382c22843d987b2 0x189c1ec8e1f139a) (w 0x75433a82970c96 0xa7a1d1c3a31342 0x364c73143d9812e 0x1b7633b8b5d08a3)) (q (w 0x1b7448d87250d21 0x19dc22884630cda 0x69c12683a31282 0x193c1ec843c834f) (w 0x19bc0d38976849b 0x39c0ab87c0834f 0x28f45ef43a39a7e 0x193472e88b887b3))) (q (q (w 0x229c4508a7f115e 0x2b3c16582df095e 0x2d844544451834e 0x118c459866d08a2) (w 0xf6433b88b508da 0x389c2c14451834e 0x11623680448dbb 0x9cc5c98d9500dd)) (q (w 0x298c46b82951b7e 0x25241d382cb05be 0x37c0e586dd0912 0x19dc1ec845116c2) (w 0x72c02287df0cda 0x1be06f83d908a2 0x2e4c0e6811b0ee1 0x228414a8e1b061a)))) (q (q (q (w 0xbb44548879114e 0x230417182ef05ae 0x69c33b866d116a 0x298a1d3c7df00de) (w 0xb8c4a482d71c36 0x37c0228677137a 0xe9c0e5806f07b2 0x388c51488b4808b)) (q (w 0x19dc336804508d2 0x3142022c3d9034e 0xe9e35a806f9726 0xb2c53183d9852a) (w 0x1143368b61129e 0x2e4c0a044518cea 0x253c44b8a63052a 0x19b417182ef05ae))) (q (q (w 0x276a3e0c7df0cea 0x11445d87c108a2 0x1165ef81a70cea 0x25da0d3caab0875) (w 0x2e7a022c66f008a 0x2b45ab445186ba 0x20f6022897c8f83 0x220c45dc2d514c5)) (q (w 0x28a656288029343 0x128c51fc3c518a1 0x29665ce89e89493 0x35e444e82e31105) (w 0x2aae17180089107 0x298c66482cb12a9 0x255417688ca959f 0x187c3ec4ae99572))))) (q (q (q (q (w 0x245c73389108c3f 0x18942bf4af1914a 0x2cfe35d897c963f 0x25025aece17123d) (w 0x12f44f84b8185c6 0xb8c4a749f18c9a 0x1eb44aa4b9d93b6 0x1aec5cfca630596)) (q (w 0x233a5e3c2970d5e 0x1f7c0bb4c4f85be 0xc463ef831082ef 0x2852443c7df110d) (w 0x1f7c5114a158fbe 0x2c463ef8b109447 0x2a52211c7df0845 0x1f7c1344a958fbe))) (q (q (w 0x2afe3ef8abe84d3 0x2b9a546c7df1519 0x1f7c1954ae78fbe 0x2f4e3ef8bd28657) (w 0x20824aec7df12b9 0x1f7c13248218fbe 0x97e3ef825e84cb 0x16ea643c7df1925)) (q (w 0x1f7c3b845bb8fbe 0x9b63ef826c8ee3 0x2b2258dc7df1635 0x1f7c08d4ac98fbe) (w 0x324e3ef8d028237 0x502664c7df1b81 0x1f7c15c41418fbe 0x2c863ef8b208573)))) (q (q (q (w 0x21a5e6c7df1799 0x1f7c71240878fbe 0x137c20f89ec8fbf 0x33ce0a6835a99db) (w 0x2282681cda11079 0x291a450cbd117ea 0x19e44ed4bd18d5e 0x4042af4bf5937a)) (q (w 0x225c0528b409a1f 0x2f444e94d83930e 0x110a6dec1af0fee 0x13740d34dc1895e) (w 0x252433c894e834f 0x23543578a749bd3 0x1c0c4d74e0b935e 0x35f41634e0f9362))) (q (q (w 0xa54191884c9c47 0x11b45078acf178e 0x1c0c06f866d0d2e 0xb8c3864a0f907a) (w 0x18144ea470d8e1e 0x1c2c39285ab0716 0x213c36082e314b2 0x19e44ee866d131e)) (q (w 0xe2e0678045137e 0x26c22d5c679137d 0x114461838b1ce6 0x21821c5cd03141e) (w 0xc8c56880cf1c46 0x2f1c4a388cb052a 0x1b0417182ed159e 0x37c1c5870f1a06)))))) (q (q (q (q (q (w 0x1c2e17c82b08717 0x39cc1c548cb837a 0x1c9c52c438b9a06 0x340c36080451396) (w 0x340c1c5870d0716 0x114490838b808a 0x385a507cda10e1b 0x1c343878a0f0716)) (q (w 0x1c362348ba08717 0x340a36ec1cb0db9 0x16ac4ee4a0f85c6 0xbbc0a0889e8b57) (w 0x283c4ab82d714c6 0xe2c022866d109e 0x1b743ec41419a06 0x25c1ae8dc08717))) (q (q (w 0x1c3c50789408dbb 0x941ab41418282 0x2f1e09980e693bb 0x283c490870f1211) (w 0x223a0a0c0450282 0xac2507c9a509ca 0x26ba681c023004a 0x1a4a6d0c9d30b92)) (q (w 0x116a0a0c66d0282 0xf8454e417782ee 0x23046d0898c87c3 0x272c4f8898e88b7) (w 0x36864f489d51362 0x1be4289861d0fcd 0x11626e0c32b0df6 0x25da70bc023004e)))) (q (q (q (w 0xb7c7384e238282 0x155a712c54b14be 0x29444884eb172e 0x26d40d785a31952) (w 0x388c33989491c4a 0x2f2712c6af0c96 0xddc4f6843f09d6 0x317a1bbc461083e)) (q (w 0x2b7c21f88950fee 0x192c0718097014a 0xaac2c04c5f883e 0x249c48b8aa70c32) (w 0x5a462f4e278b46 0x13ac17088929cc7 0x398c4e081af049a 0x3141bb8e271282))) (q (q (w 0x37c14b8389154a 0x20f47128461083e 0xb8444b43779c46 0x107c4f684eb1c4f) (w 0x13ac052889693db 0x273470f824d1952 0x19c41bb894f13da 0x389420f84611c46)) (q (w 0x936456883d052e 0x1b041708e6f19d5 0x27b60a0842706ef 0x33ae12c83fb03f1) (w 0x33ac4ef87051cbd 0x27442d282e11cde 0x254c4e3898b13da 0x1abc36084270282))))) (q (q (q (q (w 0x16b42d4898893db 0x17145de88d099d7 0x2222712c6d1197a 0x389425784eb16ce) (w 0x5a412c82e105be 0x27f46758a7b1cbf 0x25ac4a089ed0d5e 0x222404b84509cc7)) (q (w 0xb840d78ca90ab2 0x249c0a0864b130a 0xa7457c4e6581be 0x2264228855895f3) (w 0x29457c89cf1816 0x249c7328ce5012e 0x37c0a082970c96 0xc8c165892888a3))) (q (q (w 0x366c2934af9921a 0x1c1430c86f709ea 0x1abc336816908a2 0x93473189ed1282) (w 0x30ec4e249ed907a 0x1c145234d9b9c26 0x6bc17088931b36 0x27b44e0894b1306)) (q (w 0x93441e86af1cc6 0x5041bb895293db 0x15c2758d8286ef 0x397c0b489d70e0a) (w 0x19c4412894f1386 0x20f4357842706ee 0x225a1bbc9ed049a 0x11441708705148e)))) (q (q (q (w 0x388c338894f1386 0x20f435789ed06ee 0xb2c453424d849a 0x93612688ac86ef) (w 0x2b74228c2950cd5 0xb8c1658b5d1276 0x11426c1c41f13db 0x1eb449144518d76)) (q (w 0x366e5d389268f5b 0x39a709c2e313b5 0xb8c4e44e5f818a 0x25041268aaa9cc7) (w 0x39962ed882e849b 0x39ae4d182c91355 0xacc4d581bd1a4d 0x24bc14a8323154e))) (q (q (w 0x2182693c9a71222 0x326e1918ad11936 0x32a448b88db126a 0x9343368d27015a) (w 0xb2c16f883d0d5e 0x26a473389cc9cdf 0x9347328e6f0ce2 0x326a732c1691c46)) (q (w 0x26bc49d80ad15ba 0xb8c1658ab916ba 0x5a4126883d008a 0x254264dc8ad1cca) (w 0x25024a8ccd11592 0x81c5244c9b9936 0x334614a832309da 0x224c46c8933197a)))))))))) (q (q (q (q (q (w 0x1abc17082df0596 0x399e48a866d1ccb 0x22dc7338ca91381 0x252c73189a5015a) (w 0x93641e824d1936 0x227205ec0bd087d 0x326e4d789bd19da 0x2fe456582ab1a79)) (q (w 0x14342338ae50712 0x35c638386af1ae2 0x26a44db8ced112d 0x2c8a64dcc9b1ae2) (w 0x268c4da89f51b7a 0x27d638386af0c96 0xca44478a0f02ed 0x2fe45128d3d0046))) (q (q (w 0x119c286851b0712 0x5de38386af15ca 0x26a444b83f30a69 0x30540bb8635029e) (w 0x2b9437b82f90bfe 0x1abc38389f50a1a 0x37c3368c9b1556 0x19cc338824d107a)) (q (w 0x388c2d482e104b2 0x26bc6c189bc82ef 0x139a29ac6730cda 0x1c1c16f8e0b148e) (w 0x146c02285350d5e 0x32144c644e785c2 0x2f44693453593a6 0x30ec1658e1f0fee)))) (q (q (q (w 0x1c1c4fa8ae515f2 0x5dc27385350d5e 0x93441e82970cda 0xb8412c86730ce2) (w 0x5de1718e230b52 0x139e383871113c1 0x14d65398e6b1351 0x370c4db8ba71371)) (q (w 0x27d626e86ce8e23 0x18644d54a0f8d5e 0x283e37b8a0f1352 0x15fa591c50d0d5e) (w 0x186454086fd0556 0x276c4f0841f08be 0x143459189af123e 0x14d627385350e22))) (q (q (w 0x19142998d5b07dd 0x101430c8a650652 0x26e423984dd154e 0x19c44d18bf1136e) (w 0x143450743298ce6 0x19b4357832907df 0x11cc65343298ce2 0xca44d789db137a)) (q (w 0x139c33986710cda 0x19cc4fa8bd48653 0x19c433686af07de 0x139c29a83290012) (w 0x19c4126883d0cda 0xb8c0bb8e230ce6 0x18dc1da85e682ef 0x1f3c3f48401099e))))) (q (q (w 0x1ab43d387a90f86 0x245c65e88c68653 0x12c56e8e6116ba 0x7940a780c5037a) (w 0xca40198b411662 0x2fa459d8763095e 0x32a417182df012a 0x19b412c85a905c2)) (w 0x109c02280df0c9a 0x4b815a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,11695532999000167858180),(4,2064508),(11,7),(26,9740061028098951421956),(27,9740205143287027277828),(28,9740205152083120300036),(33,92369178460297),(34,69826974752793),(35,109962438246537),(37,31903926365063907848294989622556303385),(43,9445872513900143747292),(47,1947311891813782304172406491709446),(48,14942214005766452543494),(55,137455463751858),(67,1153027618217582729),(71,1252017190694215701),(74,292756517445337105),(78,50583239335955),(81,184665178854596613),(94,65289853518029061671321752),(96,8154023897059201384501),(99,382823562593116179),(103,16711868629),(104,1252047977422446610),(107,42207532678108844387468964806379626630),(108,100066162573463),(109,117658348617879),(110,117659959279767),(119,6494015113553058668695),(128,139104126632036),(130,1139541005369638956),(131,46857153055948558150017808277369405452),(138,46734747377693),(141,869290396399935622),(147,990879888884989980),(152,46734680629268),(154,53332488216599),(160,136897184047129),(166,855784546460819582),(173,184663529318678545),(184,168797668211071234014984479319514989953044),(187,475419754360713267635858776089),(195,1582186420220897410657437207363590),(202,468400752277348360),(205,141304224292990),(206,3726467505962992566307),(207,544987237797502998),(211,5192923331760982485590207970820296),(212,9224480026828995969150),(221,2147688455),(226,1324083581899038754),(227,1324114368627269666),(231,100067236446375),(232,126455515512999),(233,100067236438119),(236,20604981281222445425494349635869868038),(238,62129386938416),(251,139104127590512),(252,76473782453516197484429360),(253,436900847009046560),(254,99516339626008),(256,9335119953372283437108),(259,1058450378587562157),(260,35667149065317487313469462),(275,3837251552646923583513),(281,986392784549593245),(282,1076457628526428294),(290,4169459613798752444461),(294,8265006128517297381401),(295,3837125451857222836232),(297,7896071249241727221809),(303,869292046472691846),(306,57430728737258116637507642),(308,1085464828586475654),(310,1085464828318040198),(326,4501537034272000925731),(327,18777536198219676280431294076728623120),(344,104465886920854),(348,609124836751509062139663032454),(351,53836208575439373411277148594419032068),(352,18777556473198315224145453590945931270),(353,104466155389082),(356,1148550411634532553),(381,1416251145683230387555718943855657895103545350),(382,508960090381066257),(387,4686004451915929427988),(389,7971266780119782930207345771823140),(391,869297544165146778),(392,869299743993495686),(405,1148522920622030982),(422,67),(427,1613958),(428,199),(429,1728646),(431,283744370790965268),(434,486445941138989091),(435,3837377684774920298501),(437,252559716987517331320455872516),(439,11953868503918762827780),(440,11953940561512800755716),(441,11953940565911115702276),(443,837761894030155816),(445,116561924391109),(446,125358017413317),(449,179226167279687),(450,179227241021511),(451,179227241136199),(453,9187586551325960511590),(454,15436677319),(455,15436792007),(462,3837377677628094857224),(465,686635833208326299689649238079496747414691985553321148420),(467,1139545958205808818),(475,14942340130748496445506),(476,1679494),(479,1794182),(480,1925254),(482,128657491853447),(484,53332622811168),(489,864785694038827049),(492,139104731226295),(495,1062971021853065389),(496,9445881521096176885894),(501,1080978823225868432),(502,79),(504,76776013998561125484421298),(512,12396644407632368042000),(513,12396716465226405969936),(517,1080987069898653896),(518,1008921229187940496),(519,1148548761762881719),(524,262469585527588075253608267780),(526,11602029752402043787644045980056605914803732529156),(529,628947897159993720095179522198),(530,119861130461395),(532,3837377677628765667349),(549,35667481138244808711151638),(552,1148553159004086455),(554,999917878962077846),(557,623990696393869991957739511833),(587,4169450608248966471721),(589,802215371812533100444062482436),(590,252563343764976175208785379334),(592,9076793500193768792262),(593,995415926924337330),(594,968378385771675807),(595,1144037465621422271),(598,8191345281055680061597),(602,572010485097168925),(609,508960089374457885),(614,2150173130585465956269840052797468),(618,277332120402588647808542720046),(619,1139531116543770772),(625,68010268698602296885641361),(627,1157565307067269232),(631,69827377856604),(635,2150175607069896720337866078683142),(640,572019281995980887),(641,21103644603739337658805854290623725574),(642,12913153249393756520478),(643,184665178586120197),(650,1008928926708973726),(651,1144037465621479582),(652,1144036915530088606),(657,609123930057148826725030486098),(662,212945635287622766310694371332),(664,108308070047826),(668,9445732885816805687392),(676,727940178934465571109608898568),(678,4095645585116200509448),(689,132506520682669),(695,3136320309993406652420),(696,572010485097603098),(706,1071983718196240550),(725,1144040763551629431),(729,3837377657284981891077),(732,980472087565787576298069237766),(733,9445818439364641030278),(736,596747853952022052270171693201),(740,3726625148993387438105),(741,723422461428338222297947442793271527132944177917847453700),(747,563017031214604365),(749,1031389741314383897),(753,2271899778577775274351287710793772),(763,1085480221749354653),(770,37783322697010643858792489),(775,508960090515742797),(777,13503521126143666995246),(778,13503584176538450182190),(779,1108018015256764582),(783,140203773485158),(785,1080995317913796782),(786,1144046262788374702),(829,16712130686),(853,62129655578703),(878,972894623742074901),(879,594280135451020834569070125081),(884,69826371108926),(885,531476438915391510),(887,77682892790167791954632854),(889,636378258290456873903437832345),(894,1153061708313116862),(895,62870636635070971071570060),(901,100616455241791),(902,136904701649111),(904,9408803357870808416342),(916,141303418986592),(920,2028404381750012634529708617285636),(921,14352044320389790793794),(922,14499438098204019703812),(923,4612122914324044087316),(924,14647012050793696116740),(925,14794766178158820032578),(926,14610172612439680614406),(927,15089733908562725355524),(928,10662695505647880470594),(931,3252489),(932,3350793),(934,6174711875),(935,14351918195407746891782),(936,14462598659850004201478),(937,6510313551),(938,14794640053176776130566),(939,136127071398036826470888273034426607255556),(940,15089787958356128956422),(942,3252503),(944,3350807),(945,46734747738132),(946,3219739),(947,181),(949,1148524020133937302),(950,1947304454500553425822304321011718),(952,532372554574096928673887420550),(953,3318049),(954,7342313101425507639304),(956,3252517),(958,3252519),(960,3350823),(961,4686022498755535527998),(962,3285291),(964,797199263834407016),(968,11252991316006586122306),(969,50583642480708),(970,3219773),(974,3350845),(976,4169401049957542469657),(977,1867876),(979,3219781),(980,3252549),(981,3318085),(982,864793395117137984),(984,3252551),(986,10323059698186064803007398237336947566836132839428),(987,3570132465858263811203232050970677),(988,14610298737421724516418),(989,1024059),(990,84025030373112842538901522),(991,15053020595190753755202),(992,3579051192005664382998),(996,6510207008),(998,11145265872909527110849665386693454350641667293188),(1001,8117522257819062239384),(1003,5963285945831141958529916231499784),(1004,1884262),(1005,3837377677625946963973),(1006,14499618272979467206722),(1007,609123023362784143795528269958),(1008,1753174),(1009,127006882062505),(1011,95668115996806),(1013,40046908306449711013435598026268213301),(1014,3984965149813551734820),(1016,990909030103941254),(1017,2048768509300306193827614299308036),(1019,8412471988114417819676),(1020,990909029164671124),(1021,74356833968547788393504920),(1023,1245208),(1025,1277980),(1027,900812293511520361),(1028,609123930057148819025361707044),(1035,563017030879158357),(1038,4501537034272000852003),(1039,135802438246554),(1040,58337570675921678262050950),(1042,1035937876733272169),(1043,9408965512754617630815),(1044,140200283398314),(1045,14647012061241271173124),(1047,1736788),(1052,1947304459941199242945950717706246),(1053,135801364349095),(1054,139645963116569),(1062,619044376476658687437314605208),(1072,7010605021756940157078),(1074,837765198806908986),(1089,138551351279669),(1091,75564763632451740893315206),(1094,869299193298362528),(1104,1026915284315185189),(1110,1376296),(1112,8855184814498225242184),(1117,12482682909),(1125,100615380787239),(1127,1409068),(1137,8744788083430233243692),(1138,486447590608248900),(1143,1474612),(1157,572025879401341013),(1171,1080989263015518249),(1174,193137991266184144307630505990),(1182,277332120402588647808542720049),(1184,1572928),(1186,499956736397221924),(1192,9335083931173273862208),(1196,1638472),(1197,842273747377660054),(1198,58337570702943275355152518),(1199,1130524467246309524),(1201,119310501748820),(1203,8412724196295184293984),(1205,1835104),(1207,1139547611433148632),(1208,1139547611097522392),(1210,102266125385793),(1211,2031736),(1213,15369666760),(1214,2080894),(1224,954858789118541908),(1227,963856087936147509),(1229,481942341511651369),(1231,46733807747091),(1232,864793393506025525),(1262,1613991),(1267,1112489721328312415),(1269,1080990369707925609),(1270,76171403379667386426204213),(1271,436899197472735261),(1272,4612222002314892451913),(1273,1040432131049070728),(1275,2150158270771006118228631549427716),(1276,12148162581),(1277,864796144299327633),(1278,16980517093),(1279,1764762774112797123438590556241924),(1280,96768365895825),(1281,117110136520857),(1282,117110270763161),(1283,99517748977817),(1284,1148554808472903833),(1285,4501537032623069241394),(1286,792726454291079313),(1288,8301904126864233005205),(1289,11812544551),(1290,1013416030708703366),(1291,69823436044569111323549849),(1292,1315893708236805254329856215789287278739849222),(1293,14295670937),(1294,1062946280693801105),(1295,117110136520861),(1296,193140408490553001469529890820),(1297,1013405584475758726),(1298,9076798002144061595846),(1299,140754468946029),(1300,1139548161390157852),(1301,1139548160517644445),(1302,9335178527112252727453),(1303,572010485164728352),(1304,1139545959749345458),(1305,1499317),(1306,136905708183705),(1307,436900847075991581),(1308,436900846606229533),(1309,14161453204),(1310,16711876791),(1311,9224480051020600803506),(1312,9076770979996407218326),(1313,17181909223),(1314,140204713017537),(1315,1153060609606721693),(1316,619044377214668071320463827122),(1317,8302007727800892760212),(1318,140754200232147),(1319,140754200355032),(1320,12282405012),(1321,2150158270771006118235229424582662),(1322,18777536198221792675459945463086825478),(1323,140754200223957),(1324,1144052856703139893),(1325,139103993372892),(1326,140754468700341),(1327,129757741752521),(1328,17114734823),(1329,1523770),(1331,977391630326628436),(1332,139104932790465),(1333,139104932864153),(1334,140754200109209),(1335,1532085),(1336,16980418733),(1337,15369674953),(1338,1153060609606852781),(1339,1153060608197222573),(1340,797230050293841964),(1341,1966192),(1342,436895897662758932),(1343,1139536614571597997),(1344,9408839395470833500310),(1345,47834460618772),(1346,626473226929561713427973046316),(1347,1876102),(1348,1135009369000615965),(1349,138550947717149),(1350,9445602253386844135568),(1351,1139547608412856473),(1352,824254950687449224),(1353,869295345141858454),(1354,9076622340864248823952),(1355,9372067517708566831302),(1356,869295345141883030),(1357,118760745795718),(1358,9445881521099196866743),(1359,544992186539212836),(1360,1139515171880190106),(1361,855786745819775126),(1362,8523368657784919367830),(1363,1148557009375518910),(1364,127005875314824),(1365,16911966261),(1366,132502762365064),(1367,9445872508950126370985),(1368,1153060609002799277),(1369,139104396026052),(1370,139103590449325),(1371,1135043453592805429),(1372,138550008356917),(1373,1134990673343586328),(1374,140204713124056),(1375,609123930057148854766536884358),(1376,1107991623756079254),(1377,102266124640309),(1378,1139548161390157981),(1379,77380587593328782958895257),(1380,140754468872421),(1381,127008023060646),(1382,88521223381088),(1383,1135012671697379381),(1384,1126002723462176941),(1385,9408947465916824043670),(1386,12080128029),(1387,12080873537),(1388,572024229395619902),(1389,842273746303819926),(1391,9335025397028340605076),(1392,9335025397028340605081),(1393,563003285440069652),(1394,9445881521098324631742),(1395,1148522920890466438),(1396,138551351410741),(1397,4612235519711112863829),(1398,1148557009979646172),(1399,544994935452770340),(1400,68916593957268614952689689),(1401,4685981960860727042128),(1402,860284297596444808),(1403,9224214310602354712733),(1404,9408740302525538246709),(1405,1139548160853287085),(1406,69825297104947),(1407,139653010940059),(1408,35738288791561),(1409,633898146049189266215732322480),(1410,4169450606599229276177),(1411,4169450606599229415441),(1412,77077323026176458893041824),(1413,486445941273698340),(1414,4685981958111478079550),(1415,8523364151435908800665),(1416,1085473624947933318),(1417,110512731136153),(1418,1085478024068276377),(1419,130857387614409),(1420,130857387352233),(1421,69822587350213885338714246),(1422,76776124706047714859458758),(1423,76775866424605786626179238),(1424,797232802361991302),(1426,4353927054535982620710),(1427,121506639347867),(1428,1126006022265561242),(1429,4169432588350818664456),(1430,4169401049959085973529),(1431,554002134774620196),(1432,328785314464317460),(1433,12483272749),(1434,1153060607593390253),(1435,106115624075313),(1436,16980598910),(1437,382851052867067929),(1438,968378386040152217),(1439,16845856894),(1440,328785314934104084),(1441,12483272757),(1442,3578997135614385790996),(1443,1153058410315047065),(1444,454914145604149268),(1445,454911396825079828),(1446,140754200223945),(1447,3837377677627759034388),(1448,3726679198787327729684),(1449,3726679198787327926301),(1450,136905708200089),(1451,436884899660742676),(1452,572019281996062758),(1453,4169419070954866581540),(1454,138551351492661),(1455,9261238420732495978649),(1456,139104933036225),(1457,486445391383535689),(1458,3763523139640452431888),(1459,508960090381426720),(1460,139104933036273),(1461,1107988324952490047),(1462,3579051196402905620505),(1463,50583374045204),(1464,139105067278529),(1465,9076838520244908998825),(1466,5132068675007301998615649877065756),(1467,1139547611433017560),(1468,122610177753243),(1469,4353927054535982620742),(1470,4685981958111746515017),(1471,4353895527688249614374),(1472,12885925941),(1473,207996898847158477818741964804),(1474,414377898519330836),(1475,4169432588350818648072),(1476,67626139820052),(1477,563003285440184340),(1478,2292174757820739162940200003551238),(1479,382835107532316680),(1480,972894630655205529),(1481,135252212596871),(1482,9335025395928627650708),(1483,139104999932013),(1484,4169419053361002782728),(1485,12550840468),(1486,1135033562820296757),(1487,1135012671697354805),(1488,16711999704),(1489,1153027620231028905),(1490,17181909175),(1492,37782916828106975730901013),(1493,14351864145614343290884),(1494,8117346601489669456017),(1495,572025880072405054),(1496,531478088451285062),(1497,905320293467472017),(1498,1085478022457639057),(1499,16040427691),(1500,4169450606598088400937),(1501,1040449724912951465),(1502,4169450606599229481008),(1503,100615582834774),(1504,531472590490353686),(1505,110512261349529),(1506,67626139820100),(1507,283744370790965256),(1508,414379000178581533),(1509,7969961814378463568008),(1510,869292046204256390),(1511,10469515323),(1513,869299743725060230),(1515,17046642807),(1516,1035937873579090025),(1517,1085491218207867040),(1518,9076653868811560542377),(1519,182),(1520,4501537039771236974642),(1521,16711868617),(1522,50583374045252),(1523,972891882211819529),(1524,414377900465627161),(1525,414379000178581529),(1526,12483526721),(1527,9371954913421210411066),(1528,117659958976631),(1529,102266796220469),(1530,1135033564296872055),(1531,4381396661448279423332175472566308),(1532,8523395679932774949014),(1533,10470006837),(1534,837768498280669236),(1535,292183169190877664491053064261),(1536,96768365756455),(1537,31435797966661147397750805),(1538,1107994371125469286),(1539,106115691405438),(1540,1085478022726099097),(1541,8855464075062946955301),(1542,414377898519330841),(1543,837753101963665432),(1544,12483657793),(1545,9335174032856259100724),(1546,508942496181854240),(1547,4169401045560502591513),(1548,594278926524678776545201168409),(1549,3726625148994528288776),(1550,1108007568621101206),(1551,2576145827663652890332513010057222),(1552,671105070465196114),(1553,12482781237),(1554,1482773),(1555,3984965149814021595204),(1556,4612154448320548675625),(1557,1153058409308496087),(1558,454892702778335252),(1559,427877700808679444),(1560,50583239294995),(1561,11543207989),(1562,1153054008711422112),(1563,3837107435809445978117),(1564,1071983719337238694),(1565,4169292949822187536409),(1566,436862909092601864),(1567,436871705521192977),(1568,2576128492272046993798200480104454),(1569,3837377677628094578708),(1570,3726625148992582090772),(1571,382835108740366361),(1572,252563344724350988826827685894),(1573,572024230469492798),(1574,136904701567177),(1575,11543257141),(1576,137455463710854),(1577,572024230268117079),(1578,95668787273831),(1579,9445818439365110898848),(1580,123314344747336099095494722),(1581,3837377684775725768740),(1582,17614238568164229386743450646725435398),(1583,2821354641026272854953696647465239365401387030),(1584,9372054006909886062790),(1585,436884902143983641),(1586,609132091487117463019204878389),(1587,123149664657433),(1588,436895898602283033),(1589,572019281995743291),(1590,572010484828979259),(1591,126456656363687),(1592,9076834012796655304854),(1593,1008892082800304153),(1594,83014805782536),(1595,3984965149814423920681),(1596,572010484829003835),(1597,2097401),(1598,2271892346101135253292025345753104),(1599,486445391383273513),(1600,119688341966159519812812806),(1601,84025030373112846296997906),(1603,9445602261084298018950),(1604,4612194980717128228937),(1605,1677885447),(1606,139104127131760),(1607,9076653868811560468503),(1608,9076653868811559428119),(1609,628947897159993720095179726998),(1610,4685981960310971211824),(1611,314470926191642827006587420720),(1612,53332421550100),(1614,486447590608248868),(1615,508965588745101348),(1616,572024230469492830),(1617,125899786305556),(1618,136905372475575),(1620,535983884551397396),(1621,4686022498754260115515),(1622,119687825596956837415600194),(1623,9777152703221035737092),(1624,68916889258322026468835528),(1625,454892702778163205),(1626,572024230804463647),(1627,38387305919409498479984711),(1628,572022031445876783),(1629,572022030372134943),(1630,1139548160047939757),(1631,128654404575399),(1632,21103888009987858054903997273445834756),(1633,215510050996295),(1634,12080128059),(1635,1121518367436087494),(1636,64986884071755370049175686),(1637,5704802324),(1638,12483272769),(1639,1157564205408174192),(1640,5172640922157994879922570821738653),(1641,102266662002753),(1642,7895778482829684121673),(1643,98961750958101),(1644,1067415241476603984),(1645,8412688192243150422164),(1646,1139548161390158037),(1647,436865108451442708),(1648,1148557009912217778),(1649,139104932864215),(1650,3578997148809330630676),(1651,572010485164728400),(1652,4169459613798752452653),(1653,1080973869852729385),(1655,3578997142212260896793),(1656,572022031244836955),(1657,950363987262193790),(1658,2576170576490284032236265043787782),(1659,172882219830605574496700169146098136514566),(1660,990910679707459780),(1661,508942496181903392),(1662,572019279445483552),(1663,531476438915391558),(1664,8412553066102185599013),(1665,12752183431),(1666,172882219850887986820508720680906210541574),(1667,1416257952161194309489453994390389930370252806),(1668,314472437459624835183918235710),(1669,74356907868128918665347224),(1670,508960090515644448),(1671,1139536612960370788),(1672,68726725304412),(1673,572019281996062790),(1674,6161744005855139651654),(1675,4685981960860659884105),(1676,572010484829044798),(1677,136905708183753),(1678,172881056492390895521514969161321307832326),(1679,21103644591356310488466182758950109190),(1680,4686022498755535495262),(1681,118779396986073866154590212),(1682,4169419053361002782758),(1684,4612172464368527310916),(1685,4612194981816908029993),(1686,972894631594459229),(1687,689133216292995105),(1688,140754200223897),(1689,58337164622344032837402711),(1690,8117540287062857719961),(1691,8302007727800892956829),(1692,1393944954803470532306562123364968728857985028),(1693,9187446939738518765720),(1695,436871705521209361),(1696,4353895523839958917142),(1697,139104127590444),(1698,35667149065321336745279526),(1699,53332622319625),(1700,508966138500227081),(1701,1139548160853123229),(1702,3984965149812410720297),(1703,982954919004746136508650536964),(1704,9335137992516247593129),(1705,4353900032388126613551),(1706,119857371897885),(1707,802221114837437630430851661828),(1708,7969817686545936883848),(1710,140754468831325),(1711,968391031162069145),(1712,9335115471769667403924),(1713,508960090515800137),(1714,486445941139071012),(1715,486445941139333188),(1716,3984965149813551693844),(1717,454892702174224403),(1718,563009333223923732),(1719,16845856892),(1721,38387453524891685003911241),(1722,1126004372998103194),(1723,135255433863337),(1724,138551350435869),(1725,12148170810),(1726,117658147291287),(1727,4353940568633399615526),(1728,141303955857520),(1730,508966138433806372),(1731,4686022498754461417503),(1732,9408965512754818982063),(1733,140204713124086),(1734,1153027620029784240),(1735,11812544647),(1736,990910679573217414),(1737,9482747967849185853504),(1738,1107986125593821343),(1739,8486367059600433004593),(1740,1139545959749345463),(1741,77077544423124238513020969),(1742,141304358969440),(1743,12147728449),(1744,628949710696333121776503472247),(1745,139104933036096),(1746,17114833145),(1747,572025879736934462),(1748,436900846605959197),(1749,17114816570),(1750,436900845800652817),(1751,436899746289295377),(1752,1482810),(1753,3726679198787327729689),(1754,4685981958111478079561),(1755,508963389520060452),(1756,508963389520125997),(1757,12483289211),(1758,42540468444131278521572301095615897628),(1759,1107988324952694953),(1760,5192928283521803781955003379482758),(1761,14362935495),(1762,990910679707459718),(1763,563017031214735452),(1764,572025879736918108),(1765,7010587004609114628248),(1766,1107991623756079270),(1767,454910297112125460),(1768,529898789746523374932995088436),(1769,1153060609606901933),(1770,972861642218995733),(1771,463926292661215268),(1772,1139548161390289069),(1773,4169432570756484874276),(1774,1139543211641413805),(1775,99516339626068),(1776,139104126631980),(1777,15503646889),(1778,1482931),(1779,119988322805682997972582406),(1780,1035945574925262912),(1781,4169450604950028886052),(1782,117110539198621),(1783,569521334222150003695169118233),(1784,12147916858),(1785,572024230804963375),(1786,3984965149813551734804),(1787,4464598510128509558804),(1788,38387748713332559537995867),(1789,21103786607843360405955800021114101766),(1790,3837377677625947004933),(1791,3984965149811403948052),(1792,628946083992661255283329531944),(1793,140754468946125),(1794,136903761911961),(1795,4612194982366663966756),(1796,1080989268317118505),(1798,76168968148188647481917488),(1799,9482747966750614061140),(1800,572025878663061566),(1801,1135033556780195893),(1802,1153060607123480733),(1803,1108004270019068039),(1804,973048679308345234545711300612),(1805,1121502422638190758),(1806,963869284827586612),(1808,12147990681),(1809,65978684055577),(1810,42041906536141913690178449025423245356),(1811,1035913683047817269),(1812,136905171460294),(1813,860257356205531223),(1814,3837377660033761067016),(1815,3837143469554602901512),(1816,9076798001594171441305),(1817,21103604053777527074330755494157131812),(1818,1153060608667295901),(1819,968378385771675801),(1820,117108257234972),(1821,1062975420369567944),(1822,680108421227929670),(1823,12147957788),(1824,4685909891720541642781),(1825,17614096554156082120614530692296097798),(1826,727941387934315386650405183527),(1827,4169401061504159588377),(1828,139104060407995),(1829,100617461932185),(1830,3984965149811403989012),(1831,869299193499590809),(1832,4353895523839958990921),(1833,32071134673644622428321234520367431733),(1834,12064467880474358890500),(1835,104465886920727),(1836,67103352950434535405985812),(1837,15089995133836471926812),(1838,3726625153942532038681),(1839,83015275585544),(1840,1107988324952621206),(1842,5172640920948441884518029541777461),(1844,139103053717532),(1846,65424498917396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fe2194c6730fc1 0x275c48d88b10556 0x1abc5728ac90722 0x2782155c4670a1a) (w 0xaac1f7c9db0592 0x302c73642ab89ce 0x388c0bb804b015a 0x14d612682970a36)) (q (w 0x186429984e51c4d 0x1abc37b8535080a 0x143471186710cda 0xfbc1268467107a) (w 0x19cc33883290556 0x388c0bb804b09ce 0xaae41e824d0a36 0x2b9419182cb1271))) (q (q (w 0x139c48d89e10d5e 0xfbe33886730e22 0x2435785ef0d99 0x37ba1f7c4e707de) (w 0x1b7c35786f70c32 0x1c4428683ef08b6 0x20f433684e70556 0x12c21386730ce2)) (q (w 0x93428d8e2302ee 0xa54569404b85c6 0x22b4025894082ef 0x15fc54e81ce8097) (w 0x9366c487130c32 0x2d92155c295191d 0xfbe61f8b4102ae 0xdcc25783d10d89)))) (q (q (q (w 0x25c054844106e7 0xd743d787a707de 0x1e8459683a1070e 0x19cc338864907f6) (w 0x291a22dc0330b5a 0x14d600484e78e12 0x179e4488cef1301 0xb5448684511251)) (q (w 0x107c40180a5168a 0x29cc339866d0bce 0x12c29a8e2312d6 0x2946544535907a) (w 0x179e3398891136a 0x179c62f815f1005 0x249c062804b09ce 0x107c23082c9154a))) (q (q (w 0x1f6402584e70bce 0x171452245e78ce2 0x192c6de88950aae 0x2612322c04b0e12) (w 0x19140528ca9168a 0xc6455346458b52 0x2622356c89910fe 0x241a388c0a5168a)) (q (w 0x2a9c54e831305aa 0x1c2435687110c32 0x33bc44b46ad8096 0x179c32286ad130e) (w 0x179e02584e70ce2 0x224c4e080a51859 0x12c32784e70bce 0x186454e44e79c46))))) (q (q (q (q (w 0x139c00445e78e26 0x2cb2273c83d0a6a 0x11421f7c7a107de 0xfbc4c08929083e) (w 0x1e9c1b943ef85ae 0xe1c1ae87af0886 0xcc1fd8b2d0742 0x37c3248981091a)) (q (w 0x107c22d895886e7 0xfbc04b80a906e6 0x19cc33881410cda 0x116a1b9c5a90a96) (w 0xdcc5f8890d083e 0x139c2a5883d14e6 0x93453d43739c46 0xd5a126c04b0cda))) (q (q (w 0xde61bc83ef878a 0x19c41b9824d0fb1 0x9364b5883d1c46 0x388c2d486050f45) (w 0x26e21b9c4e7049a 0x116e3398bf10bce 0x1f0c246c4030a49 0x155c3d385dd0d86)) (q (w 0x32a40548d3f1aae 0x273c60580c509ea 0xb245528a25124e 0x19b41c884610712) (w 0xb2620f82970c96 0x87c49c82ab0745 0x79c0f182d7037a 0x32a401980a90136)))) (q (q (q (w 0x26644b9898905da 0x38244e78c0b1082 0xa5c33683190bce 0x2f7c155c04b0666) (w 0x12c1b9845b0592 0x388c273824d107a 0x315c0a6811a86e7 0x24dc3898d89052a)) (q (w 0x237430282d713ae 0x273418c85a305da 0x11433683731232 0x20f471186710096) (w 0x27121b9c24d09ce 0x27044b385e70c0a 0x12c1b989c3122a 0x139c41e8e230ce2))) (q (q (w 0x181444a4373849a 0x21fa1d1c5a905de 0x116c17782c90556 0x179c4e242ab8096) (w 0x20f402582ab122a 0x139c12683730746 0xbbc44b424d9c46 0x19c42738373049a)) (q (w 0x941ad424d9c46 0x93441742ab9596 0xb263578008849b 0x24c21b9c83d049a) (w 0x168c4c243a385ae 0xb5c6d5445b8b5a 0x93641e824d06e6 0x9340568ca90f45)))))) (q (q (q (q (q (w 0xdcc2ed824c86e7 0xdce18c8bde849b 0xb2438a832915ca 0x12c1268e23107a) (w 0xc6418e80d88593 0x1434540871515ca 0x2b9419444e788be 0x107c27345358e2a)) (q (w 0xc645f884e79222 0x235a29ac0df0a6a 0xbb41a3814d04be 0x143c0c487d3052a) (w 0x2b9437d8bf11122 0x1c5402280df0cda 0x14d417784270ce6 0x12c126883d1c46))) (q (q (w 0x28543e945db8592 0xc6c322c8130c0b 0x109c2ed83190626 0x93441e80df0a6a) (w 0x139a189ce230096 0x3041948ae50632 0xb2419980df0626 0x12c126883d0e2a)) (q (w 0xca471143139c46 0x117c1bc8cf889cf 0x1bf431086048a6b 0x176e29a87150a1a) (w 0x176a324c2d7126d 0x19243108645029a 0xb2402280df0a6a 0x1aec3338e230ce2)))) (q (q (q (w 0x1bf418986b90d6e 0x20f438a84e70a1a 0x2f229ac04b049a 0x20bc26f845f06f2) (w 0xa5c27385350182 0x934025833301be 0x1adc3328e230592 0xdcc41e83130d72)) (q (w 0x257a05ec04b107a 0x2b9422f8b091422 0x1c5406f82970652 0x18840a686048627) (w 0x1aec65489cd122e 0x143437e8ae50cce 0x19c418987150652 0x93405e883d1c46))) (q (q (w 0x11606f80450096 0x2b41b9c2d7125d 0xca457286bb008a 0x1c541648e230626) (w 0x116025824d107a 0x2bc20a0c1411239 0x143450a853708be 0xc6c0a08bf11026)) (q (w 0x1c5405e80450632 0x116025824d107a 0x2f622f83591449 0x143457286bb06e6) (w 0x30438a866d0652 0x2f20a0c3331c46 0xc645f889110a1a 0x11471180c10282))))) (q (q (q (q (w 0x19b412682c9107a 0x116456804b0666 0x1f9a025c32314c5 0x39a400441418392) (w 0xb266bb8bde849b 0xc4e19182950575 0x6a619182950351 0xb22273cc8d0da1)) (q (w 0x35da022c0450cda 0x19c43ec42c98cda 0x251c165892e8a6b 0x251c17189ae8bb7) (w 0x27b43d689548c0b 0xa5c33286af0d76 0xdce1b989ae8c43 0xf821d1c3a31379))) (q (q (w 0x22021f0c7090d5e 0x2684322c2e10596 0x193e14b8b9e8c93 0x388c33880450fb1) (w 0x2a5c227866a808b 0x21a442d86b5052a 0x21dc42e86770596 0x113e5d080450cda)) (q (w 0x113c356ce05152d 0x19d4437444f9742 0x19dc4db46b990ee 0x324a2d5c5ab0cea) (w 0x11c406a8be3071a 0x113c33686b90b56 0x1ffa227c717008a 0x2eb44434711808a)))) (q (q (q (w 0x1eb63368a348f43 0x26023f4c66d0d2d 0x167c3f4848518b6 0x22d44dc89b5035e) (w 0x263a41ec64b1346 0x167c3f4848518b6 0x383c4f189d5035e 0x1b0432586771186)) (q (w 0x1c443d6844f0e2e 0x21045aa883c9083 0x1c5c33687110f5a 0x2d542d5444f889e) (w 0x2aec42e47ad8d72 0x26f41718d92907b 0x296433b883d16aa 0x1cb431380450cda))) (q (q (w 0x290c35c444f889e 0x2d1c2d54841808a 0x113c4208a430cda 0x21dc33b8868889f) (w 0x19dc38688689083 0x1c3602288770d72 0x1fa2437c4831741 0x113e227870d0906)) (q (w 0x1c36443827b1439 0x238453185f50d6a 0xb8416f82cb1136 0x169462d4847908e) (w 0x113e22789769163 0xb2c4708a7714c5 0xbfc53148c385be 0x22c632588b0918f))))))) (q (q (q (q (q (q (w 0x210451e8e050b05 0x160e33685ab0396 0x1ae60228de30d71 0x1ae4470c4711479) (w 0x113c4bb80450b06 0x248433b8912889f 0x248433a89188b07 0x113e2278bde8d73)) (q (w 0x20f2490c66d1b15 0xefc2124927808a 0x1b54171884b13da 0x24843368927146a) (w 0xf43f34967889e 0xb1c08584249333 0x2b3c441829508a2 0x38142be86ed0de2))) (q (q (w 0x28d45218ba10e06 0x259c336804510ba 0x22c44c44425889e 0x2aaa376c9ab139e) (w 0x2e82378c44f1242 0x1094378885d08e2 0xb8c5fa4425808a 0x249a378cde91242)) (q (w 0xe3437949219242 0x2484238869517c6 0x357a378c6f10cda 0x1094378492186b2) (w 0xcac55f4425889e 0x10944bb432b9726 0x113e3a0816e884b 0x18fa35dc6bb0f41)))) (q (q (q (w 0x17bc6e0863d0116 0x170231ec6af0c32 0x34d213dc27b02fe 0xec55445c189d6) (w 0x1d0613681f28de3 0x199415a86f508ad 0x13641bc46f58cce 0x10c414e85588f43)) (q (w 0x2f7a325c64d0c96 0x5fc3f34425884a 0x157c276837a924f 0x2e84356884092cf) (w 0x21d46328a968d5b 0x2e84356847110b2 0x1c3c38d87250cda 0x19dc4de46ad808a))) (q (q (w 0x19dc4d9472593d2 0x35456049a19396 0x31344f888629397 0x27d6436886b10ce) (w 0x268c4da89f11301 0x121423e8da10cee 0x210642087251342 0x11c423189f510e9)) (q (w 0x1c9c35687e91082 0x114212870f0e36 0x114336870f0f5a 0x19dc4dc4425884a) (w 0x19b434946ad93c6 0x1fa60d788b08f5b 0x1f9a212c4250f59 0x25da3d6c18b02f2))))) (q (q (q (q (w 0xae40f84425884a 0xa0c32348418396 0x278e5eb84249343 0x2a4a4f8c3591925) (w 0x29024fac7ad039a 0x28b446b4a0f86b2 0xb8416f89bd1122 0x19cc4f1862105c6)) (q (w 0x268c33684250cde 0x1912508c4250ce6 0x19ac5ef8ae1052a 0x19b420f862113da) (w 0x1c444f184250cde 0xaae1558b0e93db 0x27b650889ed105d 0x25244848921128d))) (q (q (w 0x1c44212867313da 0xca6194842493db 0x3543778a75119d 0x24a40a78b668ddf) (w 0x6f4014831301ee 0x25c14e81df03ce 0x16a471284af085e 0xb7c326866d04b2)) (q (w 0x24e2508c4250596 0x1c1444c88df19a2 0x284447186cd0da2 0x278c3368e650dde) (w 0xb8417180d50a96 0xb8c00482cb05be 0x1094337866d0c42 0x1c444f6832913c6)))) (q (q (q (w 0x127600e849c8ddf 0x33ac40387050c79 0x12bc298463d83aa 0x1bbc5ef45318ace) (w 0x17e41e986368acf 0xa43ba43d38b8a 0x53c27a80f708aa 0x10bc5b38525012e)) (q (w 0xfec1e986d1095e 0x19bc4a885ad0c9a 0x1aea22ac90901aa 0xc8c14a814d1842) (w 0x193c4418ae90182 0x19b4310845512aa 0xaac4a1866f0c9a 0x10944f187111212))) (q (q (w 0x27b419485671296 0x1156570882e8557 0x191469281bd0625 0x35412c8455112a) (w 0x19b44f1871105c2 0x22641918aa68acf 0x278c2b384550c8a 0xaac5ef871105c2)) (q (w 0x12bc29344558652 0x115c27a843d0acf 0x115455546ef883e 0x24d41918cf288ab) (w 0xce45fb47758cd2 0x25c2158527029e 0x1dd40d78ca90c96 0x2c3c5fc8d9b09ea)))))) (q (q (q (q (q (w 0x3544f1866f0712 0x2622325c4250596 0xc4c55381bd1bb6 0x6bc458892915f2) (w 0x19b4325845b0f46 0x109416580d513c6 0x1dd617088028c97 0x1c445ef864b12d5)) (q (w 0x2aac22a83290556 0x143460e42ab9282 0x115406a8bde88ab 0x1c444f1866d0652) (w 0xc4c53142ab8556 0xb2c12c81df037a 0x1c140d4893888ab 0x10ba0d4c1050d9a))) (q (q (w 0x389422a84af053a 0x35473281a904b2 0x152c5ef863d105e 0x19bc4f186210c9a) (w 0xb2c16f866d084a 0xaac388846f08ca 0x22c449a41a98652 0xc4c2ed892908ab)) (q (w 0x19b412c81df037a 0x116c23282cb13c6 0x35421282ab08de 0x176a310c7110652) (w 0x2a9c1918af908aa 0xb2c4f186210dda 0x1c4423781a908ca 0x24d222ac3290556)))) (q (q (q (w 0x35422a81af02ee 0x6a416589e30cda 0x243222ac3290e22 0x115448b89110fd2) (w 0x1c4423781a908ca 0xb8c00483290556 0xf4c29886d08353 0x19bc326895107f6)) (q (w 0x252c4f186af0b5a 0x11bc4a18465128e 0xca4155804510ba 0x25321e9c4250352) (w 0x11944a383d30fd2 0x11442e846f1286 0xf4e0d483290556 0x255416b81771245))) (q (q (w 0x217448480d507a6 0x278c022866d0352 0xb2c42d41a98652 0x1abc3838ae50646) (w 0x11ac42e8859107a 0x11415583290352 0x340c1f041a993c6 0x6a45ef82ab8632)) (q (w 0x6044ae43d393c6 0xbbc176889111ae 0x328a1d1c9bd0746 0x24841b981df053a) (w 0xac40de89cb0c9a 0x33ac4fa83410482 0x35415a8669161e 0xc6468183a30cda))))) (q (q (q (q (w 0x1094388867307a6 0xf860d489e30bce 0xa744e08b8b13a5 0x33ac1f081df035e) (w 0xac40de864d0bce 0x24841b983410482 0x19a458789cb13ea 0xe8c33680d5056a)) (q (w 0xf4c4f183191a06 0x1c4421286730352 0xe8c06a82b50cce 0xf4c21286730cda) (w 0x6a418c87111a06 0x1bd21b9cbdf13c6 0xca406a8ae508d6 0x11433683190ffe))) (q (q (w 0x6a44f183730e2a 0x30405e89108653 0x1434235818f1612 0x19b45f88859123e) (w 0xdcc1998425008a 0xca41e981a913c6 0x2f60208aa8808b 0x2f7c16480451159)) (q (w 0x742022c4250a6a 0x387448241a9840a 0x1c5c5d242c9808a 0x227c33b88908653) (w 0x263c33b898086e7 0x26c433b89a28747 0xf8605d8ade87a7 0x3142212c17f1529)))) (q (q (q (w 0xa5434584558d6a 0xa545c980090a63 0x14c229ac2e30d16 0x179e34582951726) (w 0x3182310c2e31181 0xcdc293463d8bda 0x37cc26a86e28c97 0x26d472088948ddb)) (q (w 0x1c46170888e8deb 0x1b323f4c2e1113d 0x308c47748078d6a 0x22c61bd8ab290bb) (w 0x21721bbc3771145 0x2aac4774951852a 0x334c327890293c7 0x27d60ac852693db))) (q (q (w 0x2846559872f14e9 0x28561b18c031691 0x31142a0854318b9 0x6bc1b18559142a) (w 0x29665618bfc945b 0x2312310c6211145 0x299655c890305ce 0x14d6477853510b9)) (q (w 0x24ac4948a2d1269 0xb2c22d8925102a 0x189c6f0481586ee 0x29ce05b882e9257) (w 0x1b44540c5f50e5d 0xdf61ed837c9527 0x23221edcc7911ed 0xaea54bc8d718f2)))))))) (q (q (q (q (q (q (q (w 0x9442587e11c56 0x19943f84a9d8046 0xa545d68a9d110e 0x299419b8567016e) (w 0x26f463c893a953b 0x33d41cb854c954f 0xcdc56c8d190dd2 0x149c1fa833902b2)) (q (w 0xe5e27d8daf0a4a 0x12bc1faca930d9d 0x16b444883970a9b 0x2004445887b08ca) (w 0x223c4448879110a 0xe5e34782e105be 0x2844458c3d71161 0x3204123833a9423))) (q (q (w 0x284465e4a938e7a 0x2ae61678e689423 0x22064488c791101 0x21f255dc2cf10f1) (w 0x2b4e441890305d2 0x32643b186a50f71 0x56419b808f15b2 0x2f044184add8826)) (q (w 0x2592572c01b003e 0x3122578c3511a32 0x13ec67f4af987ca 0x15042d885569613) (w 0x1bd43fb8c530b46 0x12c43ee8cbd0d4a 0x2b7429383c9095e 0x1ebc3d987b10ec2)))) (q (q (q (w 0x13ec584819f070a 0x222c44886b510f6 0x223c44f8879110a 0x220c170864905be) (w 0x14d629a89408deb 0x2f220b0c1611b59 0x392c29a47f7897e 0x2ebc1688bee95bb)) (q (w 0xe9e14883a69647 0x2fb25a3c2cf14c5 0x225c5c68b074e 0x2e9e4018b9f85d2) (w 0x14d629a8add1716 0x250256ec4fb033d 0x8fc2bf45358a6a 0x2f56134872e97a3))) (q (q (w 0xb145ebc23703a1 0xb8443d4bed8576 0xb9443e4bf185be 0x22525f8cbf1118a) (w 0x222c4478889145a 0x2fd643e88851002 0x17e453a8bd50439 0x1916322887c97ab)) (q (w 0x2fde167864911d1 0x31bc15a4bfd8c8a 0x14d43468c70983b 0x24bc65e88149843) (w 0x145c35484db11d2 0x13d417c814b0dce 0x145c26d83f4902b 0x205415881d100da))))) (q (q (q (q (w 0xa5422e8a5917fa 0xe3461086670cd2 0x14d4346846508de 0x313c477406d8d1e) (w 0x5ac3ae8c80902b 0x2dbc0cf8527011e 0x30863a9830309f6 0x26aa616c2df11a9)) (q (w 0x26a44c88b0d04f6 0x7c1f28d0484f7 0x3412624caf11a32 0x2662626c2590b52) (w 0x95c63e49998042 0x95e19d83c90a52 0xc7c15882370589 0x1f643088a52863f))) (q (q (w 0x5ac07a80970ec6 0x313412b814f02b2 0x1a94353801f07ca 0x346413d86e90ca6) (w 0x20543f084fb15b2 0x266415882f915e2 0xe4429a831f03a2 0x2bdc036868f090e)) (q (w 0x23d262dc8ad0d6a 0x1d7c0474c5d985a 0x1d5667a87550ec6 0x23dc3afc2cb1261) (w 0x5640b5875498bf 0x31be63c8a6298cb 0x2a043674c7198be 0x323e32f83f4990b)))) (q (q (q (w 0x326e4538c791169 0x316e0368c5b18e1 0x95c123838109a9 0x95e1f2833b0792) (w 0x1b3c39785f51029 0x135627586b50da2 0x323c212804701e9 0x13ac05b847b175a)) (q (w 0x1a3c26a8a58808f 0x1a3c62d8047084b 0x20564cb88f6808f 0x95a52cc71111e9) (w 0x1a94353861118ca 0x13ec5868ad90dd2 0x316e1f283510826 0x30842578c8f17d9))) (q (q (w 0x1ad43478c5b05f2 0x23f2632c4fb033e 0x2b945848c650dea 0x29645f8881517fa) (w 0x319634784870722 0x328e00d801f0899 0x329e44b83811111 0xf94626825702c6)) (q (w 0x346437486a50d4e 0x2bc627d8af115b2 0xb8444086b5072d 0x1d641e487be872f) (w 0x5840b1860d1762 0x23c443e8d730702 0xe5c47688f311fa 0x328c57883030602)))))) (q (q (q (q (q (w 0x11ec412881509f6 0x14d406f8c65084e 0x21e2412c04700da 0x11c41288a305c2) (w 0x11c14a8c70808f 0x1db2023c97d00da 0x11c4b5406d80ea 0xb7c56e88d6808f)) (q (w 0x9ea212c42518ba 0x9ee3f084fb033e 0x9ec3f08c21105d 0x2b444438bad095e) (w 0x121c63880df0d6a 0x31c213dc68f0a6a 0x11c06a868f09aa 0x9ec572882c8edb))) (q (q (w 0x8c06284250eda 0x11c07680d301aa 0x23d423d88f081db 0x13ec226819f0702) (w 0x3b413dc8fd11ee 0x11c06a80c50a6a 0x67c38840ed92fa 0xe5a212c81509f6)) (q (w 0x314212842708f6 0x9ec02380d501da 0x11c06a80c50a6a 0x11c3f48904808f) (w 0x1cba023c96b01da 0x3b636886cf0bde 0x11e55580471281 0x111a13dcd6f110d)))) (q (q (q (w 0xd441a9896509f6 0x10966a381e6872f 0x2eba3b6c4fb0fc1 0x12f4610464b8c96) (w 0x250402388ee8fd3 0xfec3038634808f 0x277c2cc8259104b 0x11bc4ec88471316)) (q (w 0x2da446f459988e2 0x1baa440c8d11b6a 0x2b440e882b7018a 0x22040e8c4fb052a) (w 0x1ad424386810fc2 0x289c63f4881884e 0x211c39788c313a2 0x211e1658a630d6a))) (q (q (w 0xb7c42384851101 0x14d42cc82cb14c6 0x2764340806e8b33 0x14d42cc82950d6a) (w 0x27622ccc2cb14c6 0x36d45424847908e 0x299c4d189a912fe 0x11f423886b50d82)) (q (w 0xb7c53188470b32 0x2fb22ccc5350596 0x2f5c1594847852a 0x1662440c295058a) (w 0x2da47004599808e 0x22fc2388681090a 0x25f402385350b32 0x230e17189bc8b33))))) (q (q (q (q (w 0xb8c5328d6f03a1 0x74623888c30d02 0x2b3a4b2c2e31319 0x20ba0e8cab703a2) (w 0x7444bb8a6588fa 0xa5460e8e6083a3 0x17c4134821c94cf 0x16640e8897c84d3)) (q (w 0x192a0e8c0470a6a 0x104c7284599897a 0x23c447a85f189f6 0x11c4242847d11ee) (w 0x744480890511fa 0x7464b580470a6a 0x25244a185f1128d 0x253c238848508fa))) (q (q (w 0x7444a989571296 0x11e5198535008e 0x27941748e4b1135 0x251e05c882e83a3) (w 0x223a542ce4b1005 0x280c4d782e91c96 0x1aa46554acf8522 0x145a60ec93717db)) (q (w 0xefc42e845d0642 0x1a345c982b506b6 0x121c06a838d12a2 0x389c47e4c5d884e) (w 0x317629a8c5c98cb 0x1b5e32886d70aed 0x32a65c9845510b9 0x1a9c308879104c1)))) (q (q (q (w 0xcec1e482df0d4a 0x222c58686e70dd2 0x1e4627d887d110a 0x50668181410561) (w 0x313a4a8c9511951 0x13ec29384af191e 0x53c654c7e111de 0x32ae4a88c5d08de)) (q (w 0xb1c65f811f191d 0x9415683c1058a 0x25440f7865f0cc6 0x31740208cab01ea) (w 0xcea08fc85d008e 0x14a425f879100fe 0x1d52156c4fb0a4e 0x112437386e90c22))) (q (q (w 0x58c44288011116 0x13ec156815902d6 0x8042af42ad8826 0x36a443e420191f6) (w 0xcdc40a84fb0eea 0x47c40a8c65055a 0x11bc0ea853501be 0x1d0208fc04718ba)) (q (w 0x1a9c68f42ad8082 0x328430786e90d4a 0x264c15689b90c0e 0x1c41cb8ae5033e) (w 0x36fc5f689308abf 0x157e2af87e7033e 0x325c36b82411801 0x15ea36bc6071896))))))) (q (q (q (q (q (q (w 0xacc3d881bd0706 0x163c36b82f91902 0x1c415689b90c0e 0xe4414a8dbf0fce) (w 0x1d7c27d83e70082 0x2b942af84fb11ee 0x157e56e89b6855b 0x157c15682af03dd)) (q (w 0x34c29a846f018a 0x3174020811f0046 0x240a08fc977008e 0x23da0f7c2e105d2) (w 0x47c4f142ad9186 0x1b5e232882e823f 0x5fe01d817f01e9 0x1cbc3f3863b1b1d))) (q (q (w 0x1ad45238adb0da2 0x1fc23c8c4eb12b6 0x254601087f186b6 0xbe44c9c3811a31) (w 0xb2c0a089291262 0x5fc4a880f502e6 0xf6c4744951816e 0x5fc3c8895107b7)) (q (w 0x1b5c24380b709d6 0x29624a8c11f008e 0x264c3f04a5988ca 0x12bc51b499392b2) (w 0xbe468187f11006 0xf2468e49939326 0x184468c8bb102c2 0x16540b18d730c1a)))) (q (q (q (w 0x23c443e88f70702 0x58640688ed11e6 0x1b4444c85f510f5 0x1ba430382df05c2) (w 0xe042ca8d4491e7 0xac44ac87e1037a 0x264c21c88f305f2 0x121c5fe81610d6a)) (q (w 0x23ce08f895114b2 0x1e4605b817f0f21 0x23f44d48c1d1c4e 0x47c023853511e6) (w 0x1e441658bee91e7 0x11c36b848711ee 0x1e4647984fb023e 0x1e4427d8a591029))) (q (q (w 0x47c4b1811f11e6 0x1cbc31d81f28f23 0x13ac35a8a470da2 0x1aa422489308c77) (w 0x350449848f38ca6 0x23cc37382ff1252 0xb2c47b48f3983a 0x23ce4798bef09f6)) (q (w 0x11344a8c2e1194d 0x258e6328161132e 0x121c479863b0eda 0x32843a089aa8c77) (w 0x26a427d84490ca6 0x3cc31d847b1346 0x31401180d501a6 0x47c02385350f22))))) (q (q (q (q (w 0x5fc56d81408c77 0x1f9c5d7884a8edb 0x256c3b682f90642 0x5823c8c0b702fe) (w 0x384c47e48f39106 0x1e464f6879111e6 0x1e44479c4fb0559 0x11c29a86d7090e)) (q (w 0x23d236bc63b023e 0x25923c8c47b0c0a 0x2e74461844d0702 0x23c46a088f69187) (w 0x35447988c311fa 0x18ec3c886d7018a 0x314a08fc11f0a6a 0x47c4bb463b8c1a))) (q (q (w 0x232c2bc411f9282 0x111c32986570dce 0x47e519811e8daf 0x1e4639a877b0389) (w 0x25aa0f5c26d03d5 0x2e4c3f3411f823e 0xa544ad876d0642 0x36d453d476d82fe)) (q (w 0x11c463c87e09187 0x11c340876d14c6 0x3904401476d823e 0x11c43b687e1105e) (w 0x23fa3b6c11f08fa 0x1db44a048cb9ba2 0x23ce23887e08edb 0x16623a0c74114f5)))) (q (q (q (w 0x36d43a0459989f6 0x34c011848512b2 0x47c02388f301e6 0x11e29a87d90eda) (w 0x2dbc5b484bd0011 0x20bc4ac8db514f6 0x11f424288f3012e 0x1a0429a80470fb2)) (q (w 0x11e4be896b023e 0x7ea08fc3590845 0xbfc49841fb89f2 0x1ea4047849a8847) (w 0x1a9462c87b90ec2 0x6bc0d685730dc6 0xf9427d81e703ca 0x12c425d85970702))) (q (q (w 0x1d5431d8a52811f 0x12ec258808f1a8e 0xc0c1808c21066a 0x11141cb841318b6) (w 0xf9427d819f1946 0x12bc076408f9612 0xa7c21788a10937 0x3da29ac6550ca6)) (q (w 0x1a943538257029e 0x2c3468c86e91332 0xbe41908af115b2 0x223a12bc4fb0ad6) (w 0x39a421e45739cd2 0x112420882e1111e 0x165e062881509f6 0x1dd231dc29508a9)))))) (q (q (q (q (q (w 0x1fc294474194e6 0x1b4454088c48eab 0xfd23b0c2e50d9e 0x2b842758a9712be) (w 0x145c09f80f68edb 0x10f421f849f074a 0x290420f838d08ae 0x1db432443a58d1a)) (q (w 0xe9224fc2df0bb6 0xf445c143a581aa 0x13ac4af86d087a3 0x3e40428a948c93) (w 0x1db634680d501f6 0x1dd606f808f0fc1 0x2662479c2950eda 0x31445780fb063e))) (q (q (w 0x13ec584819f0702 0x23cc43c88b515ee 0x23ce14a876d0d6a 0x3e418f80850fcd) (w 0x25da4b2c29501f6 0xb84417804711e6 0x1a3406a89f091e7 0x23ce4798c229327)) (q (w 0x3e4010817312c9 0x28e4062887d01f6 0x1ad447b84fb0dd6 0xa8c47a82950eda) (w 0x264c47b4173852a 0x1bae02388e918f2 0x11c479817314a2 0xab404788c082e7)))) (q (q (q (w 0x2adc302829705c6 0x240c3f48e108c0b 0x37c528880d11ee 0x23d23f4c2950eda) (w 0x24023f4c7e9159e 0x1db430287e903a2 0x18120e8c0df052a 0x11c0b980df1326)) (q (w 0x16642118b228c0b 0x31e44974423954e 0x1db421185999346 0x181402386eb0522) (w 0x5ce023817303a2 0x74634680d514cd 0x74447787751159 0x223a211ca330ad6))) (q (q (w 0x23d2302c2e114e6 0x5cc2118605128e 0x11c4c9417392ee 0x23c63c88e88847) (w 0x37c5198c9b18be 0x5cc4bb84230b32 0x1db412b8860811f 0x2fc45688597052a)) (q (w 0x13ec65183970d6a 0xa54151876d102a 0x58c2b3876082e7 0x109c0b9825790fa) (w 0x135440a84fb0d6a 0xa8c023876d011e 0x34b20b9c8ad052a 0x384454e864b0cc2))))) (q (q (q (q (w 0xab427d8aab1206 0x2b4c02382950eda 0x23c0b982950546 0x1634614417392ee) (w 0x1a3403742ad8a7e 0x95a211c6b5052a 0x13ec21386b50e82 0x2e405b84230fc2)) (q (w 0x2e45698173011e 0x5ce0478173016e 0xe94528849f07b5 0x23c213856b008e) (w 0x29444f6425782e6 0x2ff212bc17304ae 0x23c12b80b9016e 0x27bc529408f82e6))) (q (q (w 0x23c4a041738792 0x35408f408f92d6 0xa5435a8af70d1a 0x23bc0238aab0fc2) (w 0x29d4508872e84af 0xe9644485ad17ea 0x2fe457f84a7058d 0x108e06a8295161e)) (q (w 0x107c24fc5730879 0x108c1d244a7884e 0x21ec44186b5094e 0x225c43e889105be) (w 0x95e047804704ae 0x2b6437486a51279 0xf240fd833b182a 0x3dc15d814f05f2)))) (q (q (q (w 0xa542988021004a 0x3de417868b09f6 0x3dc062819f105d 0x1f641cb84fb008e) (w 0x278c047844509aa 0xe4437a40f784ae 0x127a253c87d074a 0x3134273449f884e)) (q (w 0x1ad416382f91cd2 0x4340348c5089ab 0xa5424f842109aa 0x21ec35a868b1116) (w 0x13ec65186b5094e 0x21ec44b8445072e 0x3dc43e82df1106 0x23c02380df04ae))) (q (q (w 0xe245af842281ef 0xd741b1820084af 0x1044478842d16ce 0x12fc27a845717f2) (w 0x23d2100c1631472 0x1a2c06a82010dde 0x58c17088fd11ee 0x12bc17087608847)) (q (w 0x1ad421184fb0a4e 0x3dc0b1804703de 0x217414a82a5011e 0x58e2ed88f481ef) (w 0x3da211c11117ed 0x2ffc5f240f794a2 0x3dc45644578826 0x11c57b811e81ef))))))))) (q (q (q (q (q (q (q (q (w 0x1ad414a80d50d1a 0x95c1d2887a823f 0x11c17086b505be 0x95c100887c84af) (w 0x23c023811f18ca 0x217441780d50d1a 0x11c34680d5141e 0x330419a81e6823f)) (q (w 0x168c51687db1c66 0xf94209842f035e 0x25c06f87a31612 0x10bc25780ed11de) (w 0x1ad404b8ae50826 0x23c41787e1072e 0x38e2100c11f01ee 0x3dc10088ef05c2))) (q (q (w 0x80408f8c708403 0x13ec4db411f93c6 0x225c4d481d11472 0xb3c49b41d18bce) (w 0x2e9c0e88b8b112e 0x23c08f80b50172 0x25044bb88ad01ee 0x3de0998448811f)) (q (w 0x13ac324895f1909 0x23c4b5411f816e 0x23446da88de811f 0x354649413391ae) (w 0x1a04023869683a3 0x36d4444408f811e 0x1b5a100c8971132 0x1a041d342579c7a)))) (q (q (q (w 0xe964b386d2872f 0x2092099c13311b9 0x26e44c089b704a6 0x7dc6da895884a7) (w 0x24e21d3c6b50d9a 0x31e449443e598f2 0x1cbc1d383e51b6a 0x3145b58c4887cb)) (q (w 0x275c6cb855f183a 0x13ec1f289d91352 0x232c47e425384a6 0x127e637875e87cb) (w 0x1b344bb8bd903ed 0x1cbc1298c710d6a 0x1b2c2f5837884a7 0x170421e895f0842))) (q (q (w 0x1cbc12980b709d6 0x11c1c681d113fa 0x17dc1bd856284a7 0xdec39783a486f7) (w 0x11c129811f0bf2 0xe0412b411f811e 0x13ec1bdc59504a7 0x2734210c985074b)) (q (w 0x47c253c9b513a2 0x47e023838d03a2 0x135663c82df1191 0x1ac6818e61065d) (w 0x14c6011802500d2 0x47c2b1c0411535 0x47e0478531008e 0xad417c89511a31))))) (q (q (q (q (w 0x25dc27d8963018a 0x23f22b3cbfd052a 0x159c27d890102c2 0x11c1c681d10fc2) (w 0x14c4023811f0ac6 0x18ec24f411f811e 0xe0427d825682c3 0x23c447b8589093f)) (q (w 0x5842b3c90111fa 0x11c1c681d10a62 0x14c42b1411f823e 0x11c047811f02c3) (w 0x3f418f8926823f 0xc7e32f866315ee 0x67c226838112fd 0x53c3468ca8889b))) (q (q (w 0x3142b9c04701fa 0x1a343f084fb089a 0x1f8427d844c8b2f 0x2bdc3f3895b018a) (w 0x84346865f0cc6 0x17c449445998076 0x16643af8c79125e 0x165e346808f0b2e)) (q (w 0x261c27d849b08ad 0x165c4d489cd136e 0x115e08f868d0cbe 0x38ea24dc0b71729) (w 0x277c07686c91a96 0x26ec6378db5074e 0xe9e4ec89d11316 0x23f447883a511ed)))) (q (q (q (w 0x1a3432f83a708ae 0x11c08f86610936 0x15cc0118a9a874b 0xe94023808f0082) (w 0x1a343f043a5823e 0x24a42cc8572874f 0x31e412b80c50702 0x16241d384fb089a)) (q (w 0x8407d444d811e 0x31456d809712ca 0xd8c2af89371506 0x26a44db89870596) (w 0x159c32f8047089a 0x162c129444d8d1a 0x27644c589bb13ce 0x26aa129c68d089a))) (q (q (w 0x11243298ca103d6 0x31401182af033e 0x197c331857315ee 0x7ae27d808f0082) (w 0x12bc07d809716dd 0x13540cf8c8f018a 0x13ec63c81eb125e 0x94c0208047074e)) (q (w 0x20fc18f40fb811e 0xb2c2af8937018a 0x10402380fb1352 0x3ee346808f04a6) (w 0x23f447b81eb07b5 0x25dc129868d01f6 0x1984023849b074a 0x95a07dcad7023e)))))) (q (q (q (q (q (w 0x47e4448ca70b2a 0x3ee0478de301f5 0x25020f5cbd10fcd 0x250a07dc9e301f6) (w 0x2502129c37b0ac6 0x11c51e896b01f6 0x256446187d881f7 0x10844da42578fc2)) (q (w 0x27e45a842af93a2 0x268c4c08e4b1122 0x3146ea431f8522 0xe961b1819f1506) (w 0xa040698a951ab1 0x95c14881f304da 0xe340e8853101f6 0x95e4b58047011e))) (q (q (w 0x1a3418f897b1369 0x28e4503811e84db 0x13ec148898b12fe 0x262a140c49f023f) (w 0xabc14085890b16 0x26a41d289868503 0x25ec14089d9139a 0x25ac346826d09f6)) (q (w 0x95e02380fb04ae 0x9b62bb86511941 0x95c0238161011d 0xeb44ee8bc282c3) (w 0x392c51c889a8503 0xa02157c4fb135a 0x95c0b0868d071e 0x280c5548047011e)))) (q (q (q (w 0x58607d8291011e 0x256212bc04112f5 0x25dc3ec84fb06f6 0xe72140c0410fc2) (w 0x26cc4e085890702 0x271c4e189a51306 0xa412b8281063f 0x584020838d03a2)) (q (w 0x22420e8c047011e 0xa9404b80b516a2 0x47a140c9a31302 0xa043ec84fb06f6) (w 0x26ea08fc4a70522 0x95c18f811f055e 0x74434680410052 0x47e047816101f6))) (q (q (w 0x72c55f8d9503d5 0xec501811f0d16 0xa4404781610042 0x13ec129402181f6) (w 0x252c40d89931292 0x23c010894f12a6 0x28f40478de3008e 0xda010c97d008e)) (q (w 0xd8c54f40478e8a 0x3ee1b68558811f 0x2f7a08fc2cd14c5 0x1ec3aa40218042) (w 0x7462d28a2c82c3 0x15720f5c2931461 0x1ad4531425387aa 0x1a742eb8c1e84af))))) (q (q (q (q (w 0xabe72a83848503 0x239a18fc6b507e9 0xa4c22a439d96ba 0x3ee0d880fa874b) (w 0x184683878f04c1 0x1c5c564406180fe 0xe9e5c6863484c3 0x108647e897111fd)) (q (w 0x30c2226c26114f5 0x33d437244558142 0x181c1364457983e 0x126e33e8b1c84db) (w 0x37c224fc2e110fd 0x7dc2b044a78172 0x1356174880283ef 0x1e8a2afc5ed0789))) (q (q (w 0x212c1ad4561997a 0x129e16784a68acf 0x1ba22b9ca9f129d 0x267a1f3c3e907ce) (w 0x2cc65943e98142 0x14ac11180608b17 0x13fc4fa40618676 0x16662c48b7a8b2f)) (q (w 0x23ba2e0c0b51005 0x2f8c4c645d79c7e 0x36d448645e7937a 0x17c648c891b1226) (w 0x3422100c2010fc1 0x6842b745f78c0e 0x30343e08be9035a 0x219a0d6c7ff105e)))) (q (q (q (w 0x4c3f98d6b0142 0x6bc6ff855d0aae 0x325c2f246058b46 0x1f941238301128a) (w 0x2022123c73314a6 0x1b942f2c2f9066a 0x1c412386a50b62 0x91e14a8531110e)) (q (w 0x840d6c5970359 0x20b43e087fc8c77 0x16c437246498036 0x1cfc41587bf1902) (w 0x30fc30282891bfa 0x14d414f85a31ad6 0x236c05684bb0962 0x215446a88cd1142))) (q (q (w 0x8432481d505be 0x287229ac4af01da 0x305463181050482 0x1f04062886105f2) (w 0xb7c43689a702d2 0x192e35a8ad103aa 0x12c430285c51c91 0x8432484af0976)) (q (w 0xb7c12386048d2f 0x91e2d181af0c92 0x1b9a129c3cf04a5 0xc0c27f873b0d4a) (w 0xb8426882470fa2 0x1a5c0d785a304a6 0x91e35a80210d82 0xd3c4b08b3b10bd))))))) (q (q (q (q (q (q (w 0x234c29a435386a6 0x13e437343cf85be 0xf9c12385358d4e 0x192c0d785a30bca) (w 0xf3c6478531110e 0x12bc14a86b501da 0xb2c531802106a6 0x320427f8afc848f)) (q (w 0x25da1e7c82b1526 0x2a4a123c63b048e 0xa7a2f2cc0d1bce 0x3b448b81af079e) (w 0x2b435a802f0056 0x241c4878169171e 0xb2c32488591222 0xd4c12381ad095e))) (q (q (w 0x2742f241ad8042 0x1ee2123c1690b2e 0x91a1e7c6e50b62 0x2e3c35a802f0a9a) (w 0x1914445887b02d2 0x19240d68851111e 0xb84010829706a6 0x6942b741ad85be)) (q (w 0x16c601087fe848f 0x6943ad87a706e1 0x15bc09880d10732 0x14ac0068b6f086a) (w 0x1f040568c0d17d2 0x11542d88169171e 0x21522f2c82f0b2e 0x1ad416f802107ea)))) (q (q (q (w 0x1ef46a343f5895e 0x1d143ad803900aa 0x397459d836d0e6a 0x18ee32d82890516) (w 0x1d1432e86a50fb9 0x397459d80390aa2 0x194c6c3856e8c8b 0x1f045c78b010c8a)) (q (w 0x6942c581690f92 0x1972325c0ad053e 0x19142a88d470db6 0x192c181856f1676) (w 0x18ec2c5829f034a 0x1f2405687c1171e 0x2c24641464582d2 0xdc41cc83950a52))) (q (q (w 0x1cd45d5875b0f4a 0xa241458b3b001e 0x19143d143718cb6 0x3b425884bb07ea) (w 0x24d2076c4af0d6a 0x216c5618a710c8a 0x8425d84b101da 0xc7c46a40ed8596)) (q (w 0x179425780ed0bb6 0xb7c01083530c92 0x30bc28240ed835a 0x1ce43ea8c810dce) (w 0x13c5ea89c1034a 0xa5457b888700e2 0x25a44ca802110d6 0x224c35a8837106a))))) (q (q (q (q (w 0x245416f88d905c2 0x10d43298415002a 0x2746068be916de 0x21ac1658933015a) (w 0xb7c46c854d0042 0x269416589330d6a 0x18437240ed81da 0x20ac64083ce80c3)) (q (w 0x18ec302802f0056 0xa7c25d865506e2 0x5a40748b57181a 0x182015c0ad1932) (w 0x5a45f485970ca6 0x276a030c0ad1932 0xfc467e8cf71632 0x13c50e826911c6))) (q (q (w 0x21244bc8af7110e 0x274c14a884b133a 0x18425d86451ade 0x2c0412081db0c42) (w 0x25e416f82971c1a 0x5a4074899d1092 0xb8c48f80ad1932 0x1e40d08a2080c3)) (q (w 0x10d4295856f0732 0x6b600680ad17d2 0xbc01981a10ead 0x68600680ad035e) (w 0x140cc8a0b01a1 0x33d43ae87790372 0x1618083031902 0x1914002807104f5)))) (q (q (q (w 0xc040d684bb0342 0xb7c48f80610606 0xa6464c8b571096 0x21244ce802b001a) (w 0x2b407482e312f2 0x193c4e489e502d2 0x20f4171888315d2 0x1641780ed0042)) (q (w 0xae27685fb0da1 0x115a030ccfb19ed 0x72c0f640d199f6 0x32c5f189b681db) (w 0x27341b18b57130e 0x2cec3b180d100c2 0x17e4076866b0822 0x14c44438273143a))) (q (q (w 0x313c35a8c17115a 0xb2c53182950d02 0x2b464c83e702d2 0xcea030c0ad1996) (w 0x1840b480d184ba 0x142d880210c92 0x3234724406197be 0x8720d6cb85095e)) (q (w 0x221c0278273191a 0x6e635a86810a62 0x246a0edc3690869 0xa5c0d68c0b0372) (w 0x313c2268dd9015a 0x1841658a630d6a 0x294a030c0050b62 0x1a9427f876319f6)))))) (q (q (q (q (q (w 0x181c62586e90ca6 0x305c43c8de3112e 0x2214445880102d2 0x3440568c991132) (w 0x376443f889902d2 0xb2c53186b510f6 0x16c417082df00c2 0x42c51f4061800a)) (q (w 0x1a0414a8207058e 0x233c5ef86b50056 0xb2c531806105f2 0xb7c1708803000a) (w 0x1f3c267400592d6 0x22c455940618e72 0x14417405780ae 0x20aa002c9411556))) (q (q (w 0x1ad4367410b86da 0x6e63cb82f4835b 0xe4134c7490f8d 0x1e409883990806) (w 0x4c621a852b01d2 0x1232139c2290aed 0x9ee3ac8c410f8e 0x2b464c809d1c85)) (q (w 0xdc600288ee8533 0x29f4074800f0261 0xf3e12b86ce872b 0x1f621b8c76706e1) (w 0x5c45c443f18396 0xfd613a864682e3 0x1b12201c5dd0d89 0x16b40f3444d8b9a)))) (q (q (q (w 0x2ac28344578066 0x123617f8db08157 0x1b54199842706e1 0x133e38b8b4c86e3) (w 0x31da282c68b16e5 0x36da283c53f0b1a 0x1b842bd454d8356 0x15be1bd85950702)) (q (w 0x2e922c6c7231749 0x7f405f45978e32 0x7f61488427054a 0xa961a883550ae9) (w 0x3fa1a8c7e30fb1 0x359c21945b18076 0x109c06f80be8867 0x179617188ee8bb7))) (q (q (w 0xe72302c0091466 0x247c3028d9f0666 0xcc02f439d8c0a 0x2aac481405f805e) (w 0xd3c1aa85548c0b 0x6560ca85488c43 0x32fa0aac1550b71 0x220416186bd0352)) (q (w 0x6b20d4c2950566 0xb94467454989ca 0xb8451445b99006 0x2f7a12bc2cb04ae) (w 0x138459a45978b2e 0xe742cb83708c77 0x19166f086d28b2f 0x18ee2fc863b1c75))))) (q (q (q (q (w 0x30442dcc5490b71 0x100231dc7190c76 0x2dda134c03704d2 0xca445246498d02) (w 0x290c5d289188c97 0x1a5e2fa88068c9f 0x23ba201c4c70805 0x1b5e5ef86c99466)) (q (w 0x1b236dc59712ed 0x3244073406d8032 0x20ac0d0829e8dc3 0xcdc64080ab171e) (w 0x194c0b84095812a 0x6fc39c876e8157 0x762036c06d02de 0x5be37286e70c16))) (q (q (w 0x5c635286a70155 0x23ba0d0c68b0fb1 0x59406846eb94de 0x2b419b80e281a3) (w 0x1b9c617816e82cb 0x2c9c25584e282df 0x288c6ac810d0fce 0xa5435a8ad1058e)) (q (w 0x28cc42b44e38082 0x9642d481e48dcf 0x1bbe00c801d100a 0x2f7c37ac2e10d91) (w 0x1d062d488ac8e7f 0x34945cb8c7f1c89 0x1d5619a86b50602 0x1d5e44a8cbd10f5)))) (q (q (q (w 0x1d543adc561119d 0x200a3aac2df0d6a 0x1df43aa475d89ca 0x1d7419a81dd1902) (w 0x1e40fc475586e2 0x1d6c19a86b51732 0xb7c3ae86b50eaa 0xdc43a086ef0d92)) (q (w 0x1cfc36d839d115a 0x25620fcc2ff14c6 0x101c3ec87a316fa 0xec027808d0fc2) (w 0x60c35a8cbd110e 0x329c24084e2811b 0x225c44887571a26 0x2cf43ae86b510f6))) (q (q (w 0x60e14a85051a06 0x2bdc46782650119 0x2cf468185050306 0xdc416f875d0ffe) (w 0xbfc36482950d6a 0x14143ec408d85f2 0x1cfc046839c8307 0x2365ef88c703f2)) (q (w 0x228a0fccb6f0fc1 0x2a1447742659466 0x32d407d806c89c7 0x1d5632a86590516) (w 0x15641858363008d 0x1b465a86510d4e 0x1d5414f858b0142 0x6bc6928b991602)))))))) (q (q (q (q (q (q (w 0xcec1f383710a36 0x313c271404784b2 0x1562036c6f50ffe 0x6bc023834f06aa) (w 0x200c2728560808f 0x11c45645618d6a 0x1bbc271806d0ac2 0x165c1b887ff12ee)) (q (w 0x11e37a839d011a 0x2f7a036c5f50011 0x1a1c0bb44e3852a 0xc4e343831282ef) (w 0x23ba3aac4dd12d5 0x1a1c22840b5816a 0x1d5e3318d7688a3 0x2be23afc67916fd))) (q (q (w 0x11bc50b4761803e 0x1db633b8b088ec7 0x1f4a3b7ce15105d 0x1a34379477583aa) (w 0x112e33c844a8de7 0x1fca33ccb930fbd 0x19d42fb477d86aa 0x9b633a826c8bef)) (q (w 0x140a2dcca770b71 0x340c3b84503803e 0x17e00c805e8ee3 0x5c23c7c47b0ac5) (w 0x1f240b941718d3a 0x172e32685ca82e7 0x272a13dc75304f5 0xccc211464d8d1a)))) (q (q (q (w 0x1d4e38f8ac88847 0x19e2195c6870655 0x16843f64679852a 0x1ef634588408f4b) (w 0x386202fc3e300bd 0x104c2e543e38166 0x23c2e985028b97 0x1a9c055829d0aae)) (q (w 0x312c2fb86e90d4a 0x25da047c6070a7e 0x11e2cb80470e82 0x11c055cc230d91) (w 0x1f4097844e808f 0x1ba435286a70796 0x312c31a8633054a 0x19e2097c3e70c0e))) (q (q (w 0x237434581cb0de2 0x14c41e08b1e889f 0x2b443ec868b0396 0x1b54097844f0a07) (w 0x4be35a851b0c4e 0x158446880bd11b9 0x2f62c7859b0b4e 0x2f4199812f0675)) (q (w 0x2344bb86c905be 0x1ffc37a80470b2e 0x233a097c371073a 0x181c152808f0ac2) (w 0x23e1f386c10a36 0x1a2c0e58a0d0cf1 0x23c281824111ba 0x2f4097825d0496))))) (q (q (q (q (w 0x1b5419986c905be 0x1bd402389770d6a 0x189c1ce808d0ffe 0x11e05583710b2e) (w 0x2361b485d30865 0xdca023c04717bd 0x160a047c66d16aa 0x23842d540ab96aa)) (q (w 0x290c437872c817b 0x2f605e8333025f 0x2dda1b9c62712ee 0xb3c047443388d2) (w 0x23e1cb8a631c96 0x11c42c80450dcd 0x189c36a80bc872f 0x1ae205ec397008e))) (q (q (w 0x1b5419980bd025e 0x2f61cb80470c4e 0x1b5405e83731239 0x23c1cb80470cde) (w 0x25dc02383970daa 0x23e5ef80470cde 0x240405ecb550591 0x1143378397011e)) (q (w 0x11e36a80470cda 0x21fa047c04511dd 0x4be12c833b02ba 0xe74360817102dd) (w 0x3441f383710a36 0x322c66580470cde 0x166c2ac40d1808e 0x5761a7835512da)))) (q (q (q (w 0x23e3b3808f0db5 0x20ec15a80c502c9 0xb141638dcb046e 0x37c17c86b5052a) (w 0x243c04a88a482cb 0xc04181839d02ca 0x322c06f842706a6 0x25602386d7015a)) (q (w 0x328431a807903b1 0x72c15d40798c0e 0x163c03c41658d16 0x5be46988dd02e2) (w 0x7740b880790fb1 0x5940b78cbd13d6 0x1b0431382950eba 0x3145ef851b0d6a))) (q (q (w 0xcd419b80e3171e 0xd4c645809505be 0xc0c18086d7015a 0xe7406f842705f2) (w 0x19bc02383710e7e 0x335c0684079811e 0x1d9c39f804700f2 0x34203cc8c7011e)) (q (w 0x1b5c056808f05c2 0x2472023c04700f2 0x1e633688590156 0x1fd2047c5dd0aa9) (w 0x28cc03c40958f02 0x215a03cc6db0daa 0x19b436a8079017a 0x15e203cc9770db6)))))) (q (q (q (q (q (w 0x2a12055c01f003a 0x192205ec1fd173e 0x1e441740d188ea 0x336a0b2c29700f3) (w 0x286c0b2416f8cd2 0x10466d41658ffe 0x120c164802082e3 0x95c4d741cb88e2)) (q (w 0xccc36a802105c6 0x1ffc03c80450b2e 0x7660b285e480f3 0x227405b85671495) (w 0x840e582e104ae 0x23bc19980450daa 0x7640b287ff00f2 0x5961bc843a80f3))) (q (q (w 0x38d203cc07912ed 0x16442ba41cb8bea 0x11c35641d98c0e 0x2e6a0eec6d507a6) (w 0xba4497888f1bbe 0x30ac2c141fd85a2 0xc0e391858d0d72 0x20ba19acddf0551)) (q (w 0xa4450f43378b2e 0xdce05d880286ab 0x298a1bccded10fd 0xdf422143978dd6) (w 0xf9e0de8b5887a7 0x113e47a82c90b2d 0x246a0d4cd7d0351 0x1140024469808e)))) (q (q (q (w 0x140e2a2857488e3 0x14c669d8ba10719 0x107c70b80d7198d 0xd6469d40d78d02) (w 0xa540d482b48ac3 0x159e1be84408353 0x1c422bcc2e11111 0x1b5419980050a92)) (q (w 0x11412b80048b1b 0x95e36a833311de 0x69a2c8c4eb1b21 0xb8444c41a78e32) (w 0x1642334c7170c93 0x23622c8c41f1c2e 0xa5442641338266 0x29340d346798d6a))) (q (q (w 0x11c60946ad88ea 0x10cc00246b991ea 0x1b5419986b9008a 0x29dc61644338cfe) (w 0xccc47a80050e32 0x15a35cc5970daa 0x23d402388ff0e2e 0x15e35a86b9008a)) (q (w 0x1ae620f867f1b31 0x2f7c06f86810cf1 0x10cc35c85608cf3 0xbfc531848d0cf2) (w 0xe7403c80df05f2 0x10ce2cb891085ff 0x1b54246ca330b06 0x1438c858c8ac3))))) (q (q (q (q (w 0x1584164859711ea 0x260a2b0c6d50666 0x16364578989182e 0x19e635a87190d59) (w 0x1ab612c8c730675 0x23e436dc4fb1c8d 0x2e644e046f191ee 0xcc3788c1502d2)) (q (w 0x1b6c45b46f584b2 0x237a37ac6f5116a 0x19a416f84eb09ce 0x163435a86f511fe) (w 0x139e2b087670cf2 0x163637a864911fd 0x38542c6857911e1 0x15843b3867909ce))) (q (q (w 0x1b3c1708e6889cf 0x139c47787170d6a 0xcda273c5610ece 0xc0c19b456183ba) (w 0x26aa181c6d50ac2 0x25fa19bc1dd0b2e 0xe8e36a83a30b2e 0x165c4d186db1349)) (q (w 0x26920eec1dd066e 0x16ac2cb89a318f2 0x122436a81dd12e2 0xc0e06f83a30606) (w 0x34da19bc2cf1131 0x122623a8ac50cca 0xcda2b0c303179e 0x15e6639833b04b2)))) (q (q (q (w 0x15e419ac4270669 0x22da2c6c5610606 0x15842c688b518f2 0xca4167887e8ac3) (w 0xc0e1818561066a 0x3312194c2cb11fd 0xb2c37843038606 0x1b5400288f4866b)) (q (w 0x163616588f08ac3 0x1e4273830314c5 0x18ea181c2ff073a 0x17c448a44e799ba) (w 0x28cc24dc49b0b57 0x9842738dc30daa 0x1c642dc44e78d6a 0x17c46338c148be3))) (q (q (w 0x29fc1708b748be3 0x1ad42a582df11be 0x15c13085f111fe 0x343445e405789ce) (w 0x22d445b84fb115e 0x15e02b88ac89cf 0x344244812f1235 0xe8a068c9fd0c76)) (q (w 0x294424d412f83ba 0x370c36a85790176 0x34613080d1025e 0xb242cb833302c5) (w 0x1acc0b2412f8daa 0x137466e86650d62 0x15c097816388ea 0x12f81a2)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,76775054641742657115570229),(3,11695532999000167858180),(4,2064508),(11,7),(16,1144037463540572278),(21,1139548158436941981),(26,9740061028098951421956),(27,9740205143287027277828),(28,9740205152083120300036),(33,92369178460297),(34,974901),(35,69826572361793),(37,140200551833658),(43,344407132190560228557716723246864882188313),(47,237708971094752496350132379657),(48,168796006615221842187011064880922290601988),(54,132507057365116),(55,137455463751858),(60,69827041959960),(67,1153027618217582729),(70,34155991781794751376367636),(71,4612154448320548937796),(74,3006759),(78,50583239335955),(81,184665178854596613),(85,531481937547378695),(90,86321931657268),(94,9297983271392929914904),(96,8154023897059201384501),(99,382823562593116179),(103,16711868629),(104,2821383226905069392343000495196656300575760409),(107,628948803854358431068067512503),(108,100066162573463),(109,117658348617879),(110,117659959279767),(118,127005875372201),(119,6494015113553058668695),(123,4353854987594686259231),(125,3837377684775725506565),(128,139104126632036),(130,1139541005369638956),(131,46857153055948558150017808277369405452),(133,982954919705794484848919207942),(138,46734747377693),(141,869290396399935622),(143,12482781229),(147,990879888884989980),(151,23112771394808156434568852882369542362270582251545),(152,2271870063785038429046003174899716),(153,594280740356715598433968185388),(154,53332488216599),(160,7010586999660775391376),(166,855784546460819582),(170,119686534126683053747281926),(173,184663529318678545),(174,1026887243077804068),(176,53332622581777),(177,1139547610292166869),(183,8412688192242479161492),(184,564565947767651419570452988041),(185,144295842370688724872495736458395047297030),(187,140200283398294),(191,6235706646178032681105),(193,855784546461098086),(195,1582186420220897410657437207363590),(202,88859885123836129285840904),(205,141304224292990),(206,3726467505962992566307),(207,544987237797502998),(208,16577388646),(211,5132068675007560307133059528540360),(212,609136020459097186721422704792),(214,140754468700347),(220,14610379787920023584796),(221,2147688455),(226,1324083581899038754),(227,1324114368627269666),(229,9445872508951267221661),(231,100067236446375),(232,2048763556028991764277431701413894),(233,100067236438119),(236,38387748713329261070065734),(237,454914145604182036),(245,1139545959749345461),(247,138550545227805),(251,16980418672),(252,117653918883860),(253,572010485097603104),(254,954862635194155073),(256,594280739987717642372718010396),(259,1058450378587562157),(260,35667149065317487313469462),(275,3837251552646923583513),(281,986392784549593245),(282,1076457628526428294),(290,4169459613798752444461),(291,250089580671711853758600372228),(294,121510330073116),(295,3837125451857222836232),(297,468429892825489444),(299,9335174014164561551425),(303,869292046472691846),(304,139104932995301),(306,100616588656680),(308,237708971094869580593655521284),(310,4685981958661636603942),(313,35667370430758769427734575),(317,1416249784221313715604778705854924835998793734),(320,21104030014093995831937954097104289798),(326,4501537034272000925731),(327,18777536198219676280431294076728623120),(332,1182071540368334500109677942478795286432129030),(338,531485236149411907),(341,140204712665271),(342,563006585048506409),(343,252561531298705554139634515972),(344,104465886920854),(348,609124836751509062139663032454),(351,53836208575439373411277148594419032068),(352,18777556473198315224145453590945931270),(353,104466155389082),(356,139652339499127),(381,1416251145683230387555718943855657895103545350),(382,508960090381066257),(383,1121466134257213503),(385,616563056231944686603384848449),(387,4686004451915929427988),(389,7971266780119782930207345771823140),(391,869297544165146778),(392,869299743993495686),(393,1148520721598955670),(399,628950013665657792779689353389),(404,1080962874132144187),(405,9408663734191557648528),(410,4543789643961136182321770630963225),(411,1080949679992610875),(422,67),(424,108863933456486),(425,116558433640501),(426,117110270763165),(427,1613958),(428,199),(429,1728646),(431,283744370790965268),(434,486445941138989091),(435,3837377684774920298501),(437,252559716987517331320455872516),(439,11953868503918762827780),(440,1008876143438897217),(441,117110136283164),(443,837768498012233768),(444,959369537182408732),(445,453124442237865492314275373129),(446,125357748953229),(449,179226167279687),(450,179227241021511),(451,179227241136199),(453,9187586551325960511590),(454,15436677319),(455,15436792007),(458,2271870063785038429046003443376148),(459,475188),(462,2064449),(466,1139545958205792390),(467,153825908883399166913718010793817719160838),(475,14942340130748496445506),(476,1679494),(479,1794182),(480,1925254),(482,128657491853447),(484,53332622811168),(487,140754468700218),(488,269896318663066720822047588356),(489,68916889258320926084333709),(492,139104731226295),(493,64684394348895839225126964),(495,1062971021853065389),(496,9335025397028340801693),(497,118780356360881986638880774),(498,594280739987717655566857543732),(499,752170964343382117),(500,46733808017427),(501,1080978823225868432),(502,79),(503,128657491853509),(504,100616656707686),(506,9445818463005818855593),(512,12396644407632368042000),(513,563017030409297997),(517,1080987069898653896),(518,1008921229187940496),(519,1148548761762881719),(524,262469585527588075253608267780),(526,11602029752402043787644045980056605914803732529156),(528,76473745542050485732425780),(529,102266661511197),(530,31435650401695414199025681),(532,3837377677628765667349),(537,9187433411892441169985),(549,4169459613248057319446),(550,563017030812082268),(551,628948803485405515948141060148),(552,140201826934967),(554,50583239565331),(555,4464440855001540362265),(557,1026930674324283433),(564,1080963974650568769),(568,9371954912322101698613),(580,9335174021313602166941),(582,76775976987964540588122177),(587,4169450608248966471721),(589,345768926677954448590660380306601858744447),(590,30830486299435568262791184),(591,100066027642933),(592,9076793500193768792262),(593,995415926924337330),(594,968378385771675807),(595,959366236700418077),(598,8191345281055680061597),(602,572010485097168925),(609,508960089374457885),(614,2150173130585465956269840052797468),(615,1139547611097391305),(618,10470006849),(619,1139531116543770772),(625,1532083),(627,594278926598988227026025250848),(631,69827377856604),(635,2150175607069896720337866078683142),(640,572019281995980887),(641,4353927056185317187654),(642,1040435979809603753),(643,486445391383207977),(650,1008928926708973726),(651,1144037465621479582),(652,1144036915530088606),(657,609123930057148826725030486098),(662,212945635287622766310694371332),(664,75263602232841539948036248),(666,572022030372397118),(668,9445732885816805687392),(676,1153060607928787101),(678,508963389520060457),(687,9335119974269178978439),(688,67707668182696579658858580),(689,972888031773270150),(691,68916889244808477934780557),(695,3711995430812594113034694626369574),(696,572010485097603098),(697,69520318722556566826385444),(705,139652339515511),(706,1071983718196240550),(709,454910295165779973),(710,900818886352969787),(712,9335160505567052210333),(715,1121466134123159617),(716,4464643551073793777734),(725,72544035688075634574540927),(728,7969754636150751002769),(729,3837377657284981891077),(732,9445872502354197569601),(733,9445818439364641030278),(736,99516071190556),(740,3726625148993387438105),(741,10323015092612445390802234088533407480576980598788),(747,10268082204),(749,85771906883609),(753,2271899778577775274351287710793772),(754,12080619585),(755,1135044003617226824),(763,4685981958661636407358),(770,138550545711169),(775,508960090515742797),(777,13503521126143666995246),(778,13503584176538450182190),(779,1108018015256764582),(783,140203773485158),(784,59380608049219),(785,1080995317913796782),(786,1144046262788374702),(798,628950013591942883427355246765),(802,1153060607592628268),(805,1139547611097006120),(806,968380035307593881),(807,17181909094),(820,77682819084223298146934837),(829,16712130686),(843,1153060609002528941),(853,62129655578703),(854,67705601791512727345504281),(860,9335174015816044077239),(861,5172559199072495879951453772742790),(868,1499188),(875,52),(877,38387564173822132165812249),(878,972894623742074901),(879,594280135451020834569070125081),(880,609123930057148783290159931400),(883,100615514914840),(884,69826371108926),(885,1531956),(886,21103969179244888091607775611196112962),(887,756671265435557895),(889,77682892722613246647263385),(894,1153061708313116862),(895,62870636635070971071570060),(901,100616455241791),(902,619042866131027395395489865862),(914,1144052858179518583),(916,141303418986592),(920,2028404381750012634529708617285636),(921,14352044320389790793794),(922,14499438098204019703812),(923,4612122914324044087316),(924,14647012050793696116740),(925,14794766178158820032578),(926,14610172612439680614406),(931,3252489),(932,3350793),(934,6174711875),(935,14351918195407746891782),(936,14462598659850004201478),(937,139104396026049),(938,139103053717600),(939,127005875396777),(940,15089787958356128956422),(941,1139548159442976812),(942,139103322218524),(943,463926292795432998),(944,3763460089245669244944),(945,8523364146487770816665),(946,3219739),(947,181),(949,1148524020133937302),(950,572010484829167686),(951,1153060605378404436),(952,64986884103283316488511648),(953,3318049),(954,8117522257818525302825),(956,3252517),(958,250093812170447533423001124868),(961,4686022498755535527998),(962,3285291),(964,797199263834407016),(967,959377232891158662),(968,163421989308510949497330778116),(969,50583642480708),(970,3219773),(974,3350845),(976,8634107672321068671133),(977,1867876),(978,4464598510128509558820),(979,3219781),(980,3252549),(981,3318085),(982,869290396399902854),(984,3252551),(986,10323059698186064803007398237336947566836132839428),(987,3570132465858263811203232050970677),(988,14610298737421724516418),(989,1024059),(990,69822587350208937536323718),(991,15053020595190753755202),(998,11145265872909527110849665386693454350641667293188),(1003,5963285945831141958529916231499784),(1004,1884262),(1005,3837377677625946963973),(1006,14499618272979467206722),(1008,1753174),(1009,127006882062505),(1011,95668115996806),(1013,40046908306449711013435598026268213301),(1014,3984965149813551734820),(1016,120960574455942),(1019,436896998315434013),(1020,990909029164671124),(1021,74356833968547788393504920),(1023,1245208),(1025,1277980),(1027,140754468831419),(1035,563017030879158357),(1038,4501537034272000852003),(1039,135802438246554),(1040,58337570675921678262050950),(1043,9408965512754617630815),(1044,140200283398314),(1045,14647012061241271173124),(1047,1736788),(1052,1947304459941199242945950717706246),(1059,619044377066954497796020174998),(1070,12483723329),(1074,837765198806908986),(1088,75566940559930968969240744),(1094,869299193298362528),(1110,1376296),(1117,12482682909),(1125,594275903767840261855075115060),(1127,1409068),(1138,486447590608248900),(1143,1474612),(1157,572025879401341013),(1168,118211795673241),(1173,139104396091436),(1174,193137991266184144307630505990),(1184,1572928),(1186,499956736397221924),(1196,1638472),(1198,58337570702943275355152518),(1205,1835104),(1207,1139547611433148632),(1210,102266125385793),(1211,2031736),(1213,15369666760),(1214,2080894),(1224,954858789118541908),(1228,905319193217540233),(1229,481942341511651369),(1232,9445818463005819019409),(1265,16912908353),(1269,1080990369707925609),(1273,1040432131049070728),(1275,2150158270771006118228631549427716),(1277,864796144299327633),(1278,16980517093),(1279,1764762774112797123438590556241924),(1280,96768365895825),(1281,117110136520857),(1282,117110270763161),(1284,1148554808472903833),(1289,11812544551),(1290,3837377681477190885412),(1292,1315893708236805254329856215789287278739849222),(1293,14295670937),(1295,117110136520861),(1298,9076798002144061595846),(1299,140754468946029),(1301,1139548160517644445),(1303,572010485164728352),(1304,1139545959749345458),(1305,1499317),(1306,136905708183705),(1309,14161453204),(1310,16711876791),(1311,9224480051020600803506),(1314,140204713017537),(1315,1153060609606721693),(1316,619044377214668071320463827122),(1319,140754200355032),(1320,12282405012),(1321,2150158270771006118235229424582662),(1322,18777536198221792675459945463086825478),(1323,140754200223957),(1325,139103993372892),(1326,140754468700341),(1327,129757741752521),(1328,17114734823),(1329,1523770),(1330,136903761535060),(1332,139104932790465),(1333,139104932864153),(1334,140754200109209),(1335,1532085),(1336,16980418733),(1337,86321931657300),(1338,1153060609606852781),(1340,797230050293841964),(1341,1966192),(1342,436895897662758932),(1343,1139536614571597997),(1345,47834460618772),(1347,1876102),(1348,1135009369000615965),(1349,138550947717149),(1350,9445602253386844135568),(1351,1139547608412856473),(1352,824254950687449224),(1354,9076622340864248823952),(1356,869295345141883030),(1359,544992186539212836),(1360,1139515171880190106),(1361,855786745819775126),(1362,8523368657784919367830),(1364,127005875314824),(1365,16911966261),(1366,132502762365064),(1367,9445872508950126370985),(1368,1153060609002799277),(1370,139103590449325),(1372,1139532216054325307),(1373,756690503667769384),(1374,140204713124056),(1376,1107991623756079254),(1379,77380587593328782958895257),(1380,140754468872421),(1381,127008023060646),(1382,88521223381088),(1384,1126002723462176941),(1386,12080128029),(1388,572024229395619902),(1390,4686017983609291055126),(1391,9335025397028340605076),(1393,563003285440069652),(1394,117655663714311),(1395,1148522920890466438),(1397,4612235519711112863829),(1398,1148557009979646172),(1399,544994935452770340),(1401,4685981960860727042128),(1402,860284297596444808),(1405,1139548160853287085),(1409,633898146049189266215732322480),(1410,4169450606599229276177),(1411,4169450606599229415441),(1413,486445941273698340),(1416,1085473624947933318),(1417,110512731136153),(1418,1085478024068276377),(1419,130857387614409),(1421,69822587350213885338714246),(1424,797232802361991302),(1426,4353927054535982620710),(1428,1126006022265561242),(1429,4169432588350818664456),(1430,4169401049959085973529),(1431,554002134774620196),(1432,328785314464317460),(1433,12483272749),(1435,106115624075313),(1436,16980598910),(1437,382851052867067929),(1438,968378386040152217),(1439,16845856894),(1440,328785314934104084),(1441,12483272757),(1442,3578997135614385790996),(1443,12482781213),(1444,454914145604149268),(1445,454911396825079828),(1447,3837377677627759034388),(1449,3726679198787327926301),(1452,572019281996062758),(1453,4169419070954866581540),(1456,139104933036225),(1457,486445391383535689),(1458,3763523139640452431888),(1459,508960090381426720),(1460,139104933036273),(1462,3579051196402905620505),(1463,50583374045204),(1464,139105067278529),(1468,122610177753243),(1470,4685981958111746515017),(1472,12885925941),(1473,207996898847158477818741964804),(1474,414377898519330836),(1475,4169432588350818648072),(1476,67626139820052),(1479,382835107532316680),(1480,972894630655205529),(1481,135252212596871),(1484,4169419053361002782728),(1487,16911966237),(1488,16711999704),(1489,1153027620231028905),(1490,17181909175),(1492,37782916828106975730901013),(1494,8117346601489669456017),(1495,572025880072405054),(1497,905320293467472017),(1498,1085478022457639057),(1499,16040427691),(1500,4169450606598088400937),(1501,1040449724912951465),(1502,4169450606599229481008),(1503,100615582834774),(1504,531472590490353686),(1505,110512261349529),(1506,67626139820100),(1507,283744370790965256),(1508,414379000178581533),(1509,7969961814378463568008),(1510,869292046204256390),(1511,10469515323),(1513,869299743725060230),(1515,126455314186407),(1517,1085491218207867040),(1518,9076653868811560542377),(1519,182),(1520,4501537039771236974642),(1521,16711868617),(1522,50583374045252),(1523,972891882211819529),(1524,414377900465627161),(1525,414379000178581529),(1528,98967590502465),(1529,102266796220469),(1532,8523395679932774949014),(1533,10470006837),(1537,31435797966661147397750805),(1538,1107994371125469286),(1539,106115691405438),(1540,1085478022726099097),(1542,414377898519330841),(1543,837753101963665432),(1546,508942496181854240),(1548,594278926524678776545201168409),(1549,3726625148994528288776),(1551,2576145827663652890332513010057222),(1554,1482773),(1555,3984965149814021595204),(1556,4612154448320548675625),(1561,11543207989),(1562,1153054008711422112),(1563,3837107435809445978117),(1564,1071983719337238694),(1565,4169292949822187536409),(1566,436862909092601864),(1568,2576128492272046993798200480104454),(1569,3837377677628094578708),(1570,3726625148992582090772),(1571,382835108740366361),(1573,572024230469492798),(1576,137455463710854),(1577,572024230268117079),(1578,95668787273831),(1579,9445818439365110898848),(1580,123314344747336099095494722),(1584,9372054006909886062790),(1585,436884902143983641),(1588,436895898602283033),(1589,572019281995743291),(1590,572010484828979259),(1594,83014805782536),(1595,3984965149814423920681),(1597,2097401),(1598,2271892346101135253292025345753104),(1599,486445391383273513),(1603,9445602261084298018950),(1604,4612194980717128228937),(1605,1677885447),(1610,4685981960310971211824),(1612,53332421550100),(1614,486447590608248868),(1615,508965588745101348),(1616,572024230469492830),(1617,64877494984711),(1618,136905372475575),(1622,119687825596956837415600194),(1623,9777152703221035737092),(1624,68916889258322026468835528),(1625,454892702778163205),(1626,572024230804463647),(1627,38387305919409498479984711),(1628,572022031445876783),(1629,572022030372134943),(1630,1139548160047939757),(1631,128654404575399),(1633,215510050996295),(1634,12080128059),(1636,64986884071755370049175686),(1637,5704802324),(1638,12483272769),(1639,1157564205408174192),(1642,7895778482829684121673),(1644,1067415241476603984),(1646,1139548161390158037),(1647,436865108451442708),(1648,1148557009912217778),(1649,139104932864215),(1650,3578997148809330630676),(1651,572010485164728400),(1652,4169459613798752452653),(1655,3578997142212260896793),(1656,572022031244836955),(1658,2576170576490284032236265043787782),(1659,172882219830605574496700169146098136514566),(1660,990910679707459780),(1663,531476438915391558),(1664,8412553066102185599013),(1665,12752183431),(1669,74356907868128918665347224),(1670,508960090515644448),(1671,1139536612960370788),(1672,68726725304412),(1673,572019281996062790),(1674,6161744005855139651654),(1675,4685981960860659884105),(1677,136905708183753),(1680,4686022498755535495262),(1681,118779396986073866154590212),(1682,4169419053361002782758),(1684,4612172464368527310916),(1685,4612194981816908029993),(1687,689133216292995105),(1688,140754200223897),(1689,58337164622344032837402711),(1692,1393944954803470532306562123364968728857985028),(1697,139104127590444),(1699,53332622319625),(1700,508966138500227081),(1702,3984965149812410720297),(1703,982954919004746136508650536964),(1704,9335137992516247593129),(1705,4353900032388126613551),(1706,119857371897885),(1710,140754468831325),(1711,968391031162069145),(1712,9335115471769667403924),(1713,508960090515800137),(1714,486445941139071012),(1716,3984965149813551693844),(1717,454892702174224403),(1718,563009333223923732),(1719,16845856892),(1722,1126004372998103194),(1724,138551350435869),(1725,12148170810),(1726,117658147291287),(1727,4353940568633399615526),(1728,141303955857520),(1730,508966138433806372),(1734,1153027620029784240),(1736,990910679573217414),(1738,1107986125593821343),(1742,141304358969440),(1745,139104933036096),(1746,17114833145),(1747,572025879736934462),(1749,17114816570),(1751,436899746289295377),(1752,1482810),(1753,3726679198787327729689),(1754,4685981958111478079561),(1756,508963389520125997),(1757,12483289211),(1759,1107988324952694953),(1761,14362935495),(1762,990910679707459718),(1763,563017031214735452),(1764,572025879736918108),(1765,7010587004609114628248),(1766,1107991623756079270),(1767,454910297112125460),(1769,1153060609606901933),(1771,463926292661215268),(1774,1139543211641413805),(1775,99516339626068),(1776,139104126631980),(1777,15503646889),(1778,1482931),(1781,4169450604950028886052),(1784,12147916858),(1785,572024230804963375),(1786,3984965149813551734804),(1787,4464598510128509558804),(1788,38387748713332559537995867),(1789,21103786607843360405955800021114101766),(1790,3837377677625947004933),(1791,3984965149811403948052),(1793,140754468946125),(1795,4612194982366663966756),(1796,1080989268317118505),(1802,1153060607123480733),(1803,1108004270019068039),(1805,1121502422638190758),(1808,12147990681),(1812,136905171460294),(1814,3837377660033761067016),(1815,3837143469554602901512),(1816,9076798001594171441305),(1819,968378385771675801),(1820,117108257234972),(1823,12147957788),(1828,139104060407995),(1829,100617461932185),(1830,3984965149811403989012),(1831,869299193499590809),(1833,32071134673644622428321234520367431733),(1835,104465886920727),(1836,67103352950434535405985812),(1837,15089995133836471926812),(1838,3726625153942532038681),(1839,83015275585544),(1840,1107988324952621206),(1844,139103053717532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98419483350b19 0x2aea068c0d1025e 0x19dc2cb88b30912 0x5a4273412f916a) (w 0x4bc1bb4165916e 0x984068805702ca 0x1e4181805714c6 0x262202bc2ff073a)) (q (w 0x23fa068c97f008e 0x338c1ce412f8dbe 0x318c4d2416580ae 0x2d020eec04704b2) (w 0x5a42348a51012e 0x3440ee89c51356 0x107c70b83a481a3 0x7aa181c4630cfe))) (q (q (w 0xcd633f80d1083e 0x23fa097c1dd025d 0x295c2c886ad0cd2 0x19fc19a812f08c6) (w 0x118c1f086ac83bb 0x34423183e1066e 0xcd616588f881a3 0x1ab456f809719ca)) (q (w 0xca4097858d08c6 0x5940ee8a6301a2 0x1e402b82ff073a 0x11433a842081a3) (w 0xe7438b8c7a825f 0x1582068c0d102cb 0x22f20eec8f5008a 0x2aea19bc0470c96)))) (q (q (q (w 0xc0c531846307c2 0x15c1d1c3371166 0x21e21d2c0d1073a 0x118c33f82e10b22) (w 0xe944518045000a 0x34467186d50666 0x29ea068c057073a 0xbfc60c83a5808e)) (q (w 0x1e41ce805719c6 0xbfe068839d13fa 0x4be023812f0b2d 0xf841818a7112e9) (w 0x3441ce82ff08c6 0x118c29840d180ae 0xca459683348607 0xdfc4ac867f12de))) (q (q (w 0xc0c35c80d714c6 0xbfc23180d119c6 0xe7403c80df0daa 0xe741d180d180ae) (w 0x1ae41bb40d780ae 0xcdc45980d70606 0x1e406f805701a2 0x1d9c12b4057873a)) (q (w 0x197c0d340d1873a 0x1c6423a86910cc2 0xf6206bc0d1073a 0x31820d3c5ab0d02) (w 0x13ac3688e290b7e 0x1ad447b82e11122 0x1b4212bc6d50cfa 0xb7c27588d90c7a))))) (q (q (q (q (w 0x1b5447c82e11126 0x19f412b86db0d6a 0x69c6f1890d1236 0x127c47341a79b86) (w 0x69c38b8ba50ede 0xf6c47c41a7884e 0x69c53182578596 0x15c1ce807901ae)) (q (w 0xe7203cc76701a2 0x35e03c80d102c6 0x29fa0b1c3e511f1 0x4ca0d3cab5086e) (w 0x2da40b181a705be 0x370c34087e3147a 0x370c36a849a8267 0x95c099c2610266))) (q (q (w 0x1e406b813314c6 0x1d9c0688057073a 0x15e4bb80d1019e 0x1e633686810865) (w 0x1b544d787250b2d 0xeb42048042819f 0x1436a844e81a3 0x1636a83330592)) (q (w 0x1b542c1859703f9 0x3642067c0cf1466 0xde453140d786b6 0x28f448f82d105d2) (w 0x179402b80cf08f2 0x33e02b8be30012 0x11fc38c80790d21 0xfba03cc0cf00ae)))) (q (q (q (w 0x1acc099c43b06ea 0x137466e86650d62 0x33c02b807908fe 0x1b54246800480f3) (w 0x11a4488400580f2 0x15c0678005099e 0x28cc09781dc82c7 0xccc002846d02c6)) (q (w 0x1603c80cf00ae 0x15a03cc41b0891 0x2f7c00286811a36 0x15e3aa86ce800b) (w 0x38da002c00512ed 0x168c45640cf8522 0x841b88866825f 0x1433786d50666))) (q (q (w 0x29ec38e864482c7 0x69e47782df0eba 0x776023816315aa 0x2b1a0fec1af1159) (w 0x28cc0ee42578e3a 0x7764178bdf073a 0x2f655580bd11dd 0x17142148d5d0859)) (q (w 0x168c1b187a5188a 0x72c4684261835e 0x1b4a164c71d1112 0x95c43d85f50eba) (w 0xb7c17082610592 0x35a2130c71d000a 0xd8c2d087a5053a 0x10b414e842885ff)))))) (q (q (q (q (q (w 0x171436984af086a 0x142d0836305fe 0x354443d42ff8e3a 0xb24202825710f2) (w 0x98417082ff05be 0x2f40b183a50d92 0xb7c46d42578ffe 0x392c27288fb1562)) (q (w 0xb8447d4261912a 0x1c7413082571466 0x2f43ff8257139e 0x1e4a05ec04702c6) (w 0x1c740e54163896e 0x29bc17089028397 0x2f7a12bc2cf1276 0x278a05ec82f017a))) (q (q (w 0x19bc1b88047034e 0x1ad457d41a7800a 0x108c0f788ff118a 0x11c0d382e105ca) (w 0x69e002866f06e2 0x1552130c0291cbd 0x58c3be85591a72 0x152438e8a7a82c7)) (q (w 0x143378371008e 0x3334164c803073a 0x72c53d42ff8012 0x19bc1b882ff008e) (w 0x47c6f041cb800a 0x47e272871d0da6 0x24e416681cb11bd 0xdc416482ff023e)))) (q (q (q (w 0x200c02380050cde 0x47c08885da823f 0x2d1c0d38293054e 0x1524401411f823e) (w 0x1df42ac41a78e3a 0xb263438c508397 0x7e6153809703f1 0x25f2166c2910305)) (q (w 0x4b41af42ff823e 0x380c52486ce8607 0x167c0d581de8653 0xcde20a842e866b) (w 0x8e62e182390c45 0x28fa1afc02b147d 0xdd670186cd0b7e 0x209a1bcc20b176d))) (q (q (w 0xdfe31a85290bfe 0x2ac21d1c3ff0a55 0x163c2bb43a58e0a 0xf661488b92875b) (w 0xeaa1edc1a30e69 0x29843ec403f807e 0xf9609e832c87c3 0x76a1f7c287120d)) (q (w 0x12a428c41db8976 0x108633d86928837 0x72a211cd110aad 0x72e25d84b10856) (w 0x2ce40a682950591 0xa54191811f073a 0x1d9c6628a6317be 0x6d46a7411f85fe))))) (q (q (q (q (w 0xbfe3308440829b 0xe7621f87a10879 0xe82219c47512d5 0x2f1a016c02d06c2) (w 0x6bc0f34361825a 0x113e14882b2886f 0x11a60c687ad0041 0xc344f4800512a9)) (q (w 0x15cc4a644758646 0x1be148806e88ff 0x28405981cb1429 0x12261b185a1169e) (w 0x33d2049c0930cb9 0x123637186e90442 0x33e219ac2510669 0x166c703449b88be))) (q (q (w 0x46c102830e893f 0x12a63008502861f 0x1132267c7a90f89 0x924529444d8d3e) (w 0x11c44ab44dd84b6 0xf461e8855888e3 0x11c638c870308e1 0x139e30481c30af5)) (q (w 0x140e1b787ab0efd 0x35a298c661147d 0x1abc57640d7878a 0x15ce0c5834a8ac3) (w 0xd2c1a1818b0621 0x33e18c80ce8af3 0x1972282c7570a09 0x160e02282870d52)))) (q (q (q (w 0x79a2c6c4ab16f1 0x59c017852b00fe 0x83c10884568b23 0x111c06482ae8423) (w 0xa41d042af8892 0x1584010444983e6 0x4922cbc71b0e32 0xc5c5e645ab861e)) (q (w 0x149a2e1c34b068a 0x1c4200415382a6 0x17c62658dc88bb7 0x2ee22fac18917b5) (w 0x12cc36246018bb2 0x119421e46098d42 0x47410d443d883e 0x86e08d830f040a))) (q (q (w 0x2a82187c2830621 0xc3c1a546238212 0x165c1e7430f868a 0x9dc1884597857a) (w 0x2f2a31dc34b068a 0x1234319463d88de 0x12fc0a94649983e 0x192e0a687b882a7)) (q (w 0x1b3a334c14d193d 0x3c454c46778e12 0x19a452940f18f5a 0x17446b646698e7a) (w 0x17445d484bd0cf3 0x2a3c010469f897a 0x18da356c045157a 0xb1235cc3ff04b6))))))) (q (q (q (q (q (q (w 0x1eb236dc30d052a 0x1b7e35a895d15a2 0x35431e8a990f59 0x25430a46f18082) (w 0x20fc2ff8584812b 0x9c0128ca10dc6 0xc7c16f880a8b0b 0x1bd668188128c2b)) (q (w 0x2f4421871d0b71 0x16e6417811f008e 0x25041708a6f101d 0x13ac30a880e8e07) (w 0x18c1b88991143e 0x213c4a0806b00d2 0x12b4015855e86e3 0x1ba416f84f5119e))) (q (q (w 0x28ac421880f0c0e 0x16e427281a7143e 0x1984381880306e2 0x25043ec866d0cbe) (w 0x47c6ef41a7909e 0x203c71082a30ffe 0x69c42584d505c6 0x1bd417c830d1282)) (q (w 0xc4c14a868b0d02 0x1a4031806b10ca 0x69e4098023004a 0x69c01180251cc1) (w 0x1ac034806310ca 0xf6440940639026 0x69c16b880e834f 0x2172189c0631096)))) (q (q (q (w 0x9401182b70522 0x250403182bd1026 0xf660c0880286e3 0x1b3c6e984db0789) (w 0x312c602402b8056 0xbe4015871f1086 0x200c15b82b10cce 0x1aa416982d5119e)) (q (w 0x204c01380250046 0xdc40d3880f0626 0xb4c405402780c6 0x18c0d3880f0056) (w 0x25f418987090d5e 0x200a013c02706e2 0x203c013802b85aa 0x203a013c063034e))) (q (q (w 0x18c40182d51466 0x161442141a79026 0x25ac1e284fb0bd2 0x1b3c70184e509b6) (w 0x20cc336865f0d9a 0x1a1c42786a90d1a 0xc4e0318813004e 0x25ac42184fb0b09)) (q (w 0x19b418987210e3e 0x213c354868d1066 0x18c40980270d0e 0xb6c4054313834e) (w 0x2b6441b85f504f2 0x210c0d3868d1066 0x9415882f91896 0x1a1c42786a90046))))) (q (q (q (q (w 0x1f64189884b00c6 0x8e40980270d16 0x1a4011832f1a05 0x18c15e80270d0e) (w 0x200a011c81300d6 0x59c29540258246 0x18e0548cb2804f 0x78a034c59b0c69)) (q (w 0xbca035c1df00ee 0x12dc19b40778f32 0x69e38385488247 0x1f62189c2dd1005) (w 0x15ac1c6432f93e6 0xe362b5838e86e3 0x27aa1c7c6190fb1 0x15f43ec43c58ad6))) (q (q (w 0x136e2bf87d8895b 0x1f622a4c5810fb1 0x1a243ec455f8cfa 0x15fe34187d88afb) (w 0x1f622c0c61b0fb1 0x7343ec43898712 0x161652787d8839b 0x1f622dccaa50fb1)) (q (w 0x2c6c3ec45f59596 0x18665d087d88c2b 0x1f6230dcaa90fb1 0x2c5c3ec46178c2e) (w 0x198661c87d88c6b 0x1f62336cbbb0fb1 0x15ac5eb467d97f2 0x1a263de87d88d07)))) (q (q (q (w 0x1f62345c7630fb1 0x15ac42346f58eae 0x1c262b588808e07 0x1f62100c56b0401) (w 0x15ac0d440ed81da 0x11fe2b5847e8353 0x8e2282c5050fb1 0x19bc00242398ad6)) (q (w 0x15a66a185688ad7 0x23ba388c00512f9 0xfdc016471785de 0x7143bd87dd0e6a) (w 0x112c2bd85470192 0x14040ec84a90602 0xb61c085f70c0e 0x112c062870b0bed))) (q (q (w 0x7161c085950c0e 0x2f7a01fc409007d 0x233c18f81d988a2 0xd6c347851b05be) (w 0x47c41786c1049a 0xd7a180c0231282 0x1e8c2fe8b7d0342 0x29ec1dc83bf0782)) (q (w 0x94431943f78046 0x233c303802d0897 0xfdc51885f90342 0x25642d38bdf09c6) (w 0x11cc53d87e112fa 0x25ac38e849b034e 0x385436885c50602 0xd5c401824d1b22)))))) (q (q (q (q (q (w 0xd6c1f68017069a 0x250408f882f008a 0xb8401186c11ade 0x250442e88ef1282) (w 0x69e3578677005b 0x69e0d3856112ed 0x20bc3f88ddf179d 0x69c33b8941023e)) (q (w 0x69e0118a630d5e 0x146c23b875501ad 0xc060ec8a6281af 0x200c1688d7b143d) (w 0x2408f882f05d2 0x39621fbc0090bca 0x35ec15380970872 0x28bc16784f50fc2))) (q (q (w 0x1d5473481690a4e 0x5a608f882f06b2 0x25645be81a117bd 0x126c23987a30fc2) (w 0x392418f8a7f1bc2 0xb9453188cf03d6 0x1fc46ef8803059e 0xccc1ad83571b22)) (q (w 0x8c08f882f0daa 0xa9c2578168854f 0xccc34783f7005a 0x39a41678300805b) (w 0x8c08f882f06b6 0xd6c0ec81a682d3 0x25f20ecc02312fa 0xb601681d902d2)))) (q (q (q (w 0xb40048df10bc9 0x377c26a416985a2 0xb8c477811f02d2 0xd541898daa82d3) (w 0x20bc17188ef00de 0x25f44bb867b023e 0x1be5ef8169000a 0x7ac6bd8ab9034d)) (q (w 0x338433d811f105e 0x25f41ad806f0012 0x5a6011868f000a 0x5a45ef845110b9) (w 0xd6c347800512fa 0xb44bb41698046 0xb6037800902d2 0x2f4023854b1a1d))) (q (q (w 0xefc1e080d7105e 0x1b5401083b906ae 0xccc01687ff0ad6 0x29cc3f8406f8046) (w 0x8c2138803049a 0x1ffc36082e101af 0x37941644169805a 0x23ba0d3c02317be)) (q (w 0x1b0406b8169094e 0x337a06bc02d0ffe 0x11842294169814a 0x13fc65a852683b3) (w 0xa9e00d852c83d7 0xc42164c0230fcd 0x8c58842d18046 0x8d601182348603))))) (q (q (q (q (w 0x2b9a188c023077d 0x8c5e943138046 0xd5601187b6863f 0xee21dfc02312b9) (w 0x8c41043b98046 0xd6e011835a87ef 0xd5a1e0c0230781 0x8c12f43578046)) (q (w 0x11460118c8684bf 0x185224dc0230b75 0x8c08d44a78046 0x12a60118cc88237) (w 0xae226ac0231b21 0x8c59042b98046 0x14b60118bcc8a03 0x1eb22a3c0230d11))) (q (q (w 0x8c35d456b8046 0x16ee011878e8af7 0x158a2fbc0230fe1 0x8c38645638046) (w 0x18560118a868bf3 0x15e233bc0231ca5 0x8c6e245798046 0x11a601184688d13)) (q (w 0x86a2d5c0230b55 0x8c187421b8046 0x18ee011863a861f 0x1b7a078c02301e1) (w 0x8c37846bb8046 0x170e01185c28dbf 0xaea011c0230fd5 0x8340f246f18342)))) (q (q (q (w 0x9f437f470b83c6 0x15e40bc825e8e1b 0x22416447238c76 0x2261a282310276) (w 0x1df2118c0b90879 0xb2221ec3e90166 0xfc45e1472581a6 0xb1c084852c8e5b)) (q (w 0x34540e2473f8682 0x716303858f0702 0x14b43a0c0d30561 0xec18f4757867a) (w 0x15aa2a3c5470a0a 0xc5624d8343062a 0x15ac54c81c901dd 0x1d7616882c681df))) (q (q (w 0x3640a3813b068d 0xadc0148c7481b3 0xfc40d086f5065e 0xade6ae8b848053) (w 0xc7a3b1c7550da1 0xec07e476f9402 0x1e063aa81ac8eff 0x14023c7c7550265)) (q (w 0xc34594834504d6 0x342a280c6b51b1a 0x1e4e20f83890afa 0x16e23d0c111017d) (w 0x45419d47a588c2 0x5e60bc8300822b 0x52c1a24315862a 0x85408485aa8f57)))))))) (q (q (q (q (q (q (q (w 0x141210ac3f704be 0xfde1f88bb5063e 0xd4430d80411b85 0x16ae0c584a68a0b) (w 0x10022d8c18b0b61 0x133e1e3836f099e 0x373221fc357087d 0xd5c220461b8342)) (q (w 0x4ec09c8aa28f5b 0x1e340aa82628f6f 0x192c2f1407b80f6 0x1ffc016894082ab) (w 0x8602280210bc7 0x12bc26ac35b09a9 0x121453586ac8c97 0x1ab63878a6c890b))) (q (q (w 0x2d8434987190041 0x1acc3c7478d9b4a 0x1a2359c6650d62 0x1c74010478f84b2) (w 0x11cc4b540218e0a 0x1c16390896a88e7 0x25aa38cc71912d5 0x1c544b541898312)) (q (w 0x1c86393896a8e2b 0x25aa383c70712d5 0x120c4b5471d8e3a 0x11de23b896a8907) (w 0x25aa272c4e512d5 0x13844b544df89be 0x1436286896a89c3 0x25aa285c50b12d5)))) (q (q (q (w 0x14bc4b5450f8a1e 0x1016202896a8a5f 0x25aa203c40712d5 0x119c4b544818902) (w 0x11ae235896a88cf 0x25aa22fc45f12d5 0x134c4b5418f831e 0x1426284896a89a7)) (q (w 0x25aa0bec17d12d5 0x6444b5417b82f6 0x6360c6896a8323 0x25aa29ec53d12d5) (w 0x14dc4b545338a66 0x14ee29d896a8a6f 0x145a28ac51b0a29 0x146c20545178a36))) (q (q (w 0x103628d840c8817 0x13c2393c51b0e5d 0x146c27944f18a36 0x64e28d819289e7) (w 0x123a245c51b0915 0x146c243448f8a36 0x146e28d872a890f 0x11a2010c71f0041)) (q (w 0x11cc359446980ce 0x62e0c5870c8d67 0x139a386c13d0f6d 0x743c844e78b26) (w 0x7461f681d08e57 0x122233bc3330ced 0xccc011448987da 0x71633a81c48047))))) (q (q (q (q (w 0x15ba1bdc67506f5 0x1aac324456f8cea 0x1aae35980568c93 0x110a323c4050c8d) (w 0x1eac28c472f86ae 0x1eaa28cc4d30a5e 0x1464367841b027e 0x7661c481d88837)) (q (w 0x35b228cc4810ac5 0x104c08a4791984a 0xc5618a849a822b 0x25023d5c06f1281) (w 0x1c6c23847b7800a 0x1ef60de844e88e3 0xa7a3e0c191063d 0xfb439e47c9850e))) (q (q (w 0x1ee61f687b88e7b 0x1d423a7c3ed0e9d 0xfb43ac475187da 0x1efe1f687be8eb3) (w 0x1cea3e7c3ed0fb9 0xfb4399473b87da 0xede1f683b68e67 0x1332185c3ed0615)) (q (w 0xfb43e644cd87da 0x1f461f68a528f9b 0xbea3e9c3ed1071 0xfb450c42fb87da) (w 0x1f661f689fe8fab 0x33da20cc3ed0831 0xfb462c47dd87da 0x61e1f681868fbf)))) (q (q (q (w 0x172a160c3ed0581 0xfb449645cb87da 0x1df61f6877c8fc7 0xa623f2c3ed19e9) (w 0xfb44fb429987da 0x58e1f681628fcf 0x31f20e5c3ed0395 0xfb424647e987da)) (q (w 0x13761f684dc891b 0x12723f5c3ed1959 0xfb4334449d87da 0x10f61f6843c8cd3) (w 0x55203dc3ed00f5 0x1d43e9415587da 0x2c1e6804c80eb 0x13665780388017))) (q (q (w 0xdbe1b787a90f71 0x7662be841f03b1 0xf3614881a10cd5 0xfb601e831f1c6d) (w 0xb42309c7ef0c25 0x18ee31d83430322 0x2bba335c405075d 0x1ccc3e547a98bbe)) (q (w 0x19446f544d189a2 0xb223e5c5d10d8a 0x12823e9c17d0322 0x12b23f7c57d0712) (w 0xe6426747f19b86 0x157431b8d49001e 0x17540d5825103ce 0x6442e143998b36)))))) (q (q (q (q (q (w 0x4a429644cf863e 0xdee27d837a8fe7 0x18f406a84691529 0x18f620283b088d3) (w 0x12a23fac7291869 0x2006346831f17ba 0xc345948e4f1b95 0x202e020898e9013)) (q (w 0x30da393c0210e4d 0xfc430d480f8362 0x38c03a80e49027 0x39615e877480eb) (w 0xd0a3bac729099d 0x1dd613f87750e52 0x133c0be852d0685 0x1a5a267c7050b86))) (q (q (w 0x13ec0b048158042 0x794385826282c3 0x1f603e852483cb 0x3fa131c0b90ffd) (w 0x314a385c04108f6 0x10922b6c6510ada 0x149a0b0c4fb02c2 0x814467407d80fa)) (q (w 0x10961ac84ac840b 0x1ee2135c26b0ad5 0x15b42da83850f62 0x1f3a2b6c6d90cba) (w 0xe1462987af0d4a 0x85449c456d8ada 0x1efa2dac89911be 0x101429e46d99cb6)))) (q (q (q (w 0x11dc397481b88e6 0x634203853a9043 0xb7c08286cc904b 0x47c21380bd0a96) (w 0x8ce1918232820b 0x47c21381dd1671 0x6340bd82c883bb 0xc7c077834082f7)) (q (w 0x7a415c418d8076 0x298a0c6c663031a 0xa4413888ef1866 0x6360c681f3052a) (w 0x268c34e856f1895 0x26c44d7897f1356 0xac428d81bd08ee 0xae671b868f0ed6))) (q (q (w 0x1f844ac837b12f9 0x26145ac898e8adf 0x71453d48279312 0x26d2416c547038b) (w 0x20ce4dc89bf16b2 0x25f427d826d14f5 0x163c0fb83c4906b 0x1a3c28d8547106a)) (q (w 0x1d5c19581bd0fc2 0x1b7c0c68b1304fa 0x357c2b741f7962a 0x1dbc1a0456f86e2) (w 0x121a3b7c0f10dbf 0x9f419588010ade 0x6342a381f70ede 0x20b44ea41f78d1e))))) (q (q (q (q (w 0x151c41388331696 0x3d415c809712f6 0xcf406981bd03d2 0x6342a3852d0eae) (w 0x1ca438a846b01e2 0x7dc38284770902 0x25da078c0f10dbe 0x63407882b50d02)) (q (w 0x3d629681f281e3 0x3c607880d301e6 0x3c418f833d1401 0x3ce3ab81ec81e3) (w 0x15ac2d8872501f1 0xec40087e083d3 0x15ac0c68bbf01fa 0x7de07880f30392))) (q (q (w 0x151c1bd87290389 0x3f4020895903ee 0x3c407981c90ad6 0x34c07580f4838b) (w 0x7240f481c501a7 0x822075c0f101e6 0x3d61c085950ce2 0x3d4062876b12f9)) (q (w 0x151c07981bd031a 0x202c07e40f581d6 0x63407a80d30ed6 0x3cc0e481e90ad6) (w 0x1f82069c0eb01e2 0x1dfc40040f58de6 0x3d44df41c581aa 0x7141c680eb01a6)))) (q (q (q (w 0x3c407981c90ad6 0x146a069c547031a 0x3ae0788627147a 0x34c0758d8112ed) (w 0x3ac38d897681d7 0x1c844bb40eb81a6 0x25da075c0d301d6 0x34e06980eb0e1e)) (q (w 0x34c2e1826b01dd 0x10424080fc81a7 0x3be328857681d7 0x1a52078c201113d) (w 0xc5c3a040f38e36 0x120c6ce869881eb 0x21f405a817e831b 0x24037897c816b))) (q (q (w 0x1c9c023810482ff 0x3540bb817e820b 0x11c55688fe82ff 0xb845f8890511ea) (w 0xb8c0bf40478222 0xec4908047016a 0x5dc6df83210592 0x298c34680d5167a)) (q (w 0xb2c36440479466 0x34c4a04047808e 0x149a023c7e1008e 0x17fc26d40b59a5e) (w 0x104240866a82ff 0x13f4066819e838b 0x7a638386ce819b 0xc5c18f852d1765))))))) (q (q (q (q (q (q (w 0x8066e5881e83ef 0x298a104c2951b9a 0x9ae16b8341061a 0xae639487d30691) (w 0x1a42190c7050695 0x1c418f432b8866 0xe0623c8618867b 0x11cc38e84050a65)) (q (w 0x10ce27a84fb0eaa 0x18c2243c3230e05 0x181c68985550726 0x2c941f843938a7e) (w 0xf9c1594533837a 0x1c1402b43e78306 0x1fe03f81868a8f 0x15be239845f0fe1))) (q (q (w 0x7da2bbc7290c8d 0x8dc40441f787e2 0x1b6c14a833f0236 0x8de0be83008237) (w 0xd0a19fc13b0591 0x8dc1a140898112 0x89a11bc729068a 0x1fc31842278b5a)) (q (w 0x23c0b1407f8c66 0x16b632b8417011f 0x113436285dd0f7d 0x170e38286d28b63) (w 0x159a0f4c4e503d1 0x159e33286b30c2a 0xe8a05ec11f0179 0x17fc3c443a382d6)))) (q (q (q (w 0x16de2db8be08c33 0x18fa335c58f14a9 0x145231fc62714f2 0x1aaa0a2c4ab028a) (w 0x57c5b344ab8e0a 0x155c260877c8a2b 0x108e14e809b0846 0x1f9a348c0ad1bed)) (q (w 0xb0434846959932 0x1ace16988ee8d57 0x13ac2fb46df8176 0x6cc2ae40bb8176) (w 0x1c0e1e085fc8de7 0x1cfa392c35b0881 0x46e08d830d052a 0x298a30cc619068d))) (q (q (w 0x2ec417472785a6 0x1c7c3818a2a8177 0x1cfe39388ee8e07 0x233c30a87030d6a) (w 0x1d0633287ac8e07 0x2c12379c59b0de5 0x1c0c417425584aa 0x2ee4a080bb0772)) (q (w 0x291c3a086df14c5 0x13ac46780bb1c2a 0x34c45740bb905e 0x8b413944eb921a) (w 0x105c20a87e684e7 0x12c421646df885a 0x83c1068aee8e07 0xff424985288eaf))))) (q (q (q (q (w 0x13e467843fd9b5e 0x173c2f087ce8ed7 0xd0409c810c8edf 0xc34594811b0946) (w 0x32f41388a75052a 0x1294188810c8273 0x1ad459485010236 0x20ca086c30d052a)) (q (w 0xf14267810d106a 0xaac38d881312ee 0x1ad45948dcb037a 0x1c7c069830d052a) (w 0xbac46543c58a02 0x14544c744a38e3e 0x3c42518877199e 0x12bc278810d14be))) (q (q (w 0xef41e185eb14b6 0xf1409c88cf197e 0x1b6c594811b1b96 0x204c35a871f1466) (w 0x34c14a8501061a 0x25f2078c4cf0556 0xd746b0410d8556 0xd8c1b485ca8237)) (q (w 0x37cc13d41398a7e 0xc9416242ab80fa 0xf0e2e28806877b 0x233a0cbc197036d) (w 0x114446743c584f2 0x37cc03e875088a3 0x12cc6fc86088947 0x1ba4096848c8a03)))) (q (q (q (w 0x18ac6fd825b1a1a 0xcc1d0855308ae 0x171c2d4866f07f6 0x15b4223412d8ba6) (w 0x1dac37486550ca6 0x3da1d0c4fb18a6 0x169c5de40f789fa 0x3be33880ee891b)) (q (w 0x200a28ac5d90c65 0x172e004856d89ca 0x29bc2ecc2dd14c5 0xcae390832a8bd7) (w 0x1e8a315c4610f25 0x13741d346558c2a 0x171410d8354874f 0x3060608817042a))) (q (q (w 0x15146208cb709cd 0xfe427d84ff0faa 0x164c30383fb07fe 0x1f3c07b8cc2842b) (w 0x194c35287e50aea 0x1ba437181c30ca2 0xfe43b5821504da 0x164c30383fb07fe)) (q (w 0x86e3388598842b 0x88e31b82230c61 0x100a136ccbd119d 0xd0a1ffc369178a) (w 0x17545dc44dd863e 0x1d447178b9889cf 0x1f6a2a2c745006e 0x94467445758166)))))) (q (q (q (q (q (w 0x9e41ef8ddc8b27 0x1d643e342798bf6 0x1666342897c87bf 0x233a2fdc24103bd) (w 0x194e0c786518fea 0x1e0a286c50d12f9 0x19bc69046858d4a 0x1ce415f81028dd3)) (q (w 0x1d9400981130122 0x1f4293873d0f4e 0x128c64c87031ac6 0x1b8c305857103d6) (w 0x13e435383b30cde 0x11c4544091882a 0x193445341039212 0x233a089c047116a))) (q (q (w 0x34c5ef42198432 0xece3908698857f 0x4c22b8c677119d 0x1cdc25e8b8f001a) (w 0xdb43f3400d815a 0xfae1f5853a8263 0x93a33bc30d0e11 0x300c571424f805e)) (q (w 0x30945714699897a 0x9de13b88ce8e13 0x233a13ac275119d 0x144467421d843a) (w 0x9c613888ce80a3 0x233a2fec20b0bf9 0x99c46745ed8bda 0x85e10b88ce84cf)))) (q (q (q (w 0x233a027c04f119d 0x2b444674737955e 0x1d965d688ce8e7b 0x233a103c207119d) (w 0xefc467435586aa 0x1dfe6ee88ce877f 0x233a12fc25f119d 0x1dc44674783911a)) (q (w 0x1e2662b88ce8ee3 0x233a3d3c20b197d 0x1b446747ad9746 0x15ee2bd88ce80db) (w 0x233a2fcc5f9119d 0xd7c46743a5874a 0x8e01188ce86bf 0x233a35dc6bb119d))) (q (q (w 0x1a5c46747238e46 0x1f1e40a88ce8d2f 0x233a1fac3f5119d 0x3024467463b8c76) (w 0x1f9654888ce8fab 0x233a05dc20b0175 0x9e446740c18182 0x250434787108417)) (q (w 0x1c4601687fe84f3 0x174c0e585430dbd 0x327c2ae8b4f0ab2 0x1fc66e487a28dbf) (w 0x1fd64a1871b1319 0x27e20b809f085d 0x204440c80d31009 0x32945ef48098ffa))))) (q (q (q (q (w 0x74e0e981f09017 0x20561a281790af1 0x20542bc828305a1 0x2056485882e8af3) (w 0x5960b2880b1281 0xc3a3ddc7bb14c5 0x23ba187c2d10322 0x22ec477480b85da)) (q (w 0x32404c80e2904f 0x1f8421c8a248133 0x149c5178a5109ea 0x57c1ac84af17be) (w 0x280c3ff87551cd2 0x13e46f987e28193 0xa542d544398a6a 0x5944bb45ab877e))) (q (q (w 0x8c0c087fe905b 0x10720c0c2ed105a 0x1f3c2518155181a 0x1ee4415804503d6) (w 0x8b403e87e28947 0x128c29a84f90ed6 0x1cc2251c04503d6 0x1b120ccc1990efa)) (q (w 0x1b7614f8d4d0dba 0x1f42398c23f02f5 0x171c2e987dd06c2 0x1a4579825b03ae) (w 0x2d6410a876b0386 0x70e2c486710c0e 0x75e179879d0f7d 0x2b472686c31709)))) (q (q (q (w 0x30a42ef8d10842b 0x340a7835486c3 0x166c6128df4801b 0x1e9620f87a486ab) (w 0x8da3dfc66f1971 0x1e22187c729061e 0x71a3c4c7290fa6 0x25144cd8365012a)) (q (w 0x2562ea81ab066a 0x7860f08d490801 0x16b23eec1891005 0x12f434c842d0362) (w 0x16b60588c98885b 0x200a34cc7710ff5 0x2ec40144df89be 0x1fac58340bb85d6))) (q (q (w 0x1d1401a816b07fa 0xfa40d2814d0e6a 0x166c1b18489170e 0x5ae2378562806b) (w 0x3a205dc2df0175 0x2e3a1fec1671a92 0x110a2b1c1671a92 0x1b1425784c51c72)) (q (w 0x15542e8869d06ba 0x1dc62e8853f0b0e 0xd6c1e0839d0f45 0x23bc1778803016e) (w 0x59453d439d8ece 0x1dc42af8a348ff7 0x97a1cec39d12fa 0x29ea135c26b05da))))))))) (q (q (q (q (q (q (q (q (w 0xecc4178165073a 0x9cc09b807e873b 0x29941ce82788ee3 0x250423e8a690012) (w 0xe764be868f000a 0x20ba23ec2710695 0x36d44de439d873a 0x21c07c4833931a)) (q (w 0x2b34401408781fe 0x120c1d9827881f3 0x9e61f6846881ff 0x3fc004869d15d5) (w 0x3fe32a839d12fa 0xe0c32e8d230f5d 0x14fc33a8d130272 0x15540da81a50b0e))) (q (q (w 0x14fc5b18d850c42 0x4e63038c530b0e 0x40c69887ad1169 0x15641a783a68707) (w 0x13fc30385870a7e 0x298c65c8383035e 0x171c2e983c30baa 0x1421384710272)) (q (w 0x1b8c3b58c530d1e 0x181c33a86e505f2 0x4e469888308273 0x109c238860718a6) (w 0x4e636b868f000a 0x15541b484550fcd 0x2ac6c281a5036a 0x161c30382a50a7e)))) (q (q (q (w 0x19d42cb84af0cea 0x1a9435384710786 0x1aa4531876711de 0xe7421380ff0272) (w 0x19544be868f000a 0x1c643918940854b 0x36140d983968707 0x1415e83c30706)) (q (w 0x1c644be86550d1e 0x14da15ec0ff054a 0x120c0c78d310836 0x1a3c00289410e32) (w 0xe0e4be80ff054a 0xa941c184e50055 0x1b5c15e8a6301fe 0x1a3c0028da28057))) (q (q (w 0x25f407f802b0abe 0x184a015c16514f6 0x1a2c48940ff9be6 0xaf6356802a854b) (w 0x9e20c6c18d0055 0x33e14880cf0d1a 0x22bc4598035117d 0x22ac4028a7b1172)) (q (w 0x9e638281ac806b 0xd5c0d785690f45 0xe5e5e488ee8707 0x7121cec5ef0f45) (w 0x71638888ad06b2 0x256406b8b63105d 0x24ac2e28507038a 0x35e4a083e1073a))))) (q (q (q (q (w 0x1abc06b871d0d99 0xe5c3f040d7948a 0x1b0425785cb105e 0xe5e16a88a6838b) (w 0x1abc17581a711dd 0x35c49586c10b96 0x69e62380ba81af 0x1c7435780d70d9d)) (q (w 0xe7606988ac81af 0x63c38e849b17bd 0x6242a380be874f 0xa8415483210cce) (w 0x6cc45688ef04fe 0x24ac2e28b0b0a0e 0x6261d386270202 0x28cc6b281a711dd))) (q (q (w 0x17141a888ad0356 0xd6431381011256 0x1ffc0c48bdf034f 0x63c1a54189874e) (w 0x1e8c0538b488643 0x12bc2e58755105e 0x256436086d30ea6 0x1ffc38e827f0c8e)) (q (w 0x1c7413f81890642 0x185468043a7915a 0x23bc5c282d5061e 0x1ffc05f80a70546) (w 0x172c27284af074e 0x2fe3aa882f0d82 0x30c0e2846b010d 0x63c3aa84e50e3a)))) (q (q (q (w 0x1b32043c0bf0542 0x62438e80870cce 0x21e0c4871d0da6 0x191a05fc0ad056d) (w 0xdb43e640c384fe 0x25620c4c36306d2 0x16542c481010186 0x30e043871d0c4e)) (q (w 0x30c1ac835117bd 0x30c09780868187 0x5944bb86150f46 0x253405e89a6810f) (w 0x25f404387aa8187 0x1eac4be408781ae 0xad40e6833e81af 0x2f441741018566))) (q (q (w 0x23ac3488942825f 0x200a05ec0c3017a 0x21c4c640c389b2 0x262c2d289d0839b) (w 0x372150ce0902ca 0xf41d780fd0712 0x2fea01ec065080e 0x2682032c0df0302)) (q (w 0x1f0411b40dd8812 0x14ea07ec7290936 0x1bc20c0c4670a12 0xc341944237837a) (w 0x1522151c6b5052a 0x9bc1a185810476 0x30606088028477 0x302048c4b10121)))))) (q (q (q (q (q (w 0x306199869d05de 0x78a137c2f11c7d 0x2f9a159c019003a 0x31429480e707e6) (w 0x7641c485b909ea 0x156215bc461083e 0xf2c2ae430f9706 0x8141de4329878e)) (q (w 0xb241898622867f 0xe265e080468627 0x774199810512f9 0xcfc3b28312820b) (w 0x25c257857a8627 0xcfe665874d124a 0x8e412c81831159 0xa54191840f06fe))) (q (q (w 0xe9e31386871052 0x30541bfc2f906fd 0xdfc19d43af84b2 0xa2c2db863086ff) (w 0x97427b86690b8e 0x104c27e837f0496 0xe9c1d788a7008e 0x147c28e875b0b36)) (q (w 0x13d425784b10976 0x1a1c3ff833f03ba 0x1143478105023e 0x97641782e11006) (w 0x1cd420a84991039 0x298a1bfc7510fa2 0xce403485ff081e 0xdfa034c4f50a56)))) (q (q (q (w 0xce60228669076a 0x35423784870cf9 0x305401a88b506ee 0x13d427e8137008e) (w 0x2f7c34387ff03ba 0x47c34788ef020a 0xd7a01ac627105e 0x1a1c0ee82950466)) (q (w 0x187c531882f020a 0x8b411487011afe 0xce4125833b05f2 0xcfc27a858b006a) (w 0x152c02284550746 0x1a41fc85210b36 0x1ffc170880304ba 0x4145ef811f0d0e))) (q (q (w 0x23bc16581dd0d1e 0xa6c2174035905e 0x97441780350cb6 0xd647782cb17be) (w 0xa5419182071491 0xd43ad84ed14c6 0x2f7c34381dd0596 0xb84401868f020a)) (q (w 0x1bba01ac82f11de 0x1a600d801f0712 0x11403482df0069 0x47c4778bdf0ffe) (w 0x12c37d4035905e 0x1a1c01a8a7b0042 0x1a3c0ee810517be 0x23bc16584f5105e))))) (q (q (q (q (w 0x361201ac5e50012 0x3dc1c2833b0c5e 0x3434294841319fe 0x15d401b404b82b2) (w 0x11c4568259086e 0xc2c3d787450096 0x1ffc0ae875b0b36 0x9b42588055023e)) (q (w 0xe9453d8d0d03ba 0x1a3c0828527095e 0x564417804505be 0x1560fe875a8097) (w 0x1ebc31683ad0709 0x1cd439581990676 0x104c67f80cd01ee 0x6940d781b5008e))) (q (q (w 0xb2c19f875b00aa 0xe9453d8d0d0096 0xf2429484af0962 0x16402e81590a4e) (w 0x77402282e11006 0x47c34781050ffe 0x298a025c2df105e 0x1a3c082805582ee)) (q (w 0x67c06282cb105e 0x20bc08f87ff008e 0xb7c1c188ac80bb 0x23bc01a89e300ba) (w 0x32640df83e280bb 0x1d24185874f0fbe 0x15d401b85450e86 0x9640ef84371a8e)))) (q (q (q (w 0x1ee2066cc9f023e 0x326414f8b4f0216 0x2840e580b481ab 0x10406a80970166) (w 0x67c06281771252 0x122406688ad008e 0x166c3078069193e 0x7741d2875b14f6)) (q (w 0x1ffc165833f0096 0xb7c3478105023e 0x20bc1708803008a 0x67c0628054816b) (w 0x6fc3a74047808e 0xdc3a287430e6a 0x16a412c81df03ce 0xde08f806907f6))) (q (q (w 0x29ec6f085f914c5 0x2cc02388ad006e 0x1f42928455170a 0xb2c19f80b5095e) (w 0x1ffc16f804b00ba 0x1141708803023e 0x278c08281dd006a 0xd6417868f11de)) (q (w 0x2f7a01bc4e30625 0x22415a4035806a 0x1b92023c291089e 0x1aa43378945060a) (w 0x156383897c8097 0x15844bb803503d1 0x200c5558a630d6a 0x17614b82cb05c2))))))) (q (q (q (q (q (q (w 0xd41ad8ce112ed 0x298c271805d09ca 0xb2c17088031556 0x2dc01b4035852e) (w 0x1ad41718035049a 0xb2c170880314c6 0xccc06b8aab05be 0x25f201ac7111556)) (q (w 0x20b44ef40378a16 0x262c0b2898880bb 0x12bc0fc88ee80d3 0x1b3c02b81c48113) (w 0x2de0438a7a816b 0x33647382df1211 0xa82015ca090055 0x1cc00540d788b6))) (q (q (w 0x1ce24088248017 0x16d2082c27f0aed 0x3c026410b878a 0x4de2ea86f2809b) (w 0x1c0a0acc30d0411 0x167c2c94177882a 0x67e2cf84e68333 0x2e1a0dfc34f06dd)) (q (w 0x68408041c58b4e 0x72e33883ac8203 0x112a0eec4c707fd 0x19bc37141e78b52) (w 0x1d6645807483d3 0x1b720fccca3055d 0x1a1c4be41fd835e 0x82635b897c840f)))) (q (q (q (w 0x25f2116c57f12f9 0x1c4c4be42338e1e 0x9761c7897c8497 0x25f2136c61d12f9) (w 0x144c4be42a18632 0xb2e288897c855f 0x25f216fc31b12f9 0xc9c4be42e1863a)) (q (w 0xc16192897c85c7 0x25f2189c61f12f9 0x143c4be43198e2a 0xc7637e897c8637) (w 0x25f2191c6f912f9 0x1bdc4be43258df6 0xce636a8624864f 0xcc219dc6d50a2d))) (q (q (w 0x1b5428d43318daa 0x47608e8802867f 0x200a084c1091005 0x13a4401435f89da) (w 0x146028880286df 0x200a0c2c1851005 0x5d4401404f809e 0x496092880282eb)) (q (w 0x13ca090c1211005 0x44427843778222 0x446088819286ff 0x1e420c9c26d0645) (w 0x11c42c24383897a 0xe3e2ff831c8713 0xa6605682991709 0x11640a4c1490675))))) (q (q (q (q (w 0xbc41b98df08677 0x137c22143a385b6 0x24417d43a59c72 0x168c2ea82511972) (w 0x1ce217dc66f1976 0xa3c3e28cb5018e 0x2cbc1b283290802 0x2d6c1288335033e)) (q (w 0x19bc1278dfd0baa 0xe32147c1ab0b46 0xd7c369433588de 0x82c38f85f305d6) (w 0x874041840c8417 0x12240d9892b0e6e 0xd340e888ad04fe 0x5941058977002e))) (q (q (w 0x18543d180870e3e 0x1d9c4ac88ef105e 0x20e09e8330802f 0x9fc0e8c3d90695) (w 0xcc635a88ba8417 0xd7e00b84270175 0x1a5c3bf88bb0499 0x1c7c00b86c106be)) (q (w 0x199c32f80c8849b 0x93447786cd0da6 0x2f7a064c71f002e 0xd7e1ad86c7079a) (w 0x8ec1a580830685 0x2d04456827f06a2 0x25c1b9826302be 0xd641af81ad0bee)))) (q (q (q (w 0x23bc04380c912b2 0x5e38f8017049a 0x17fc3f0843303d1 0x10ec1ac84ad08c2) (w 0xd5c332865f0d36 0x23ba041c82d0d9e 0x1c7c18f804705aa 0x1b1c53180dd17be)) (q (w 0x20c734865f0d6a 0x762064c71f002e 0x209a0a4c7a50292 0x2f7c0d083cd0546) (w 0x32436685e906b6 0x5c38f80831cd2 0x122c06883a88107 0x5945ef831506a2))) (q (q (w 0x20c00b80870e3e 0x5d431c83468193 0x10c164837f0756 0x69c06e86d3063e) (w 0xd443ff88ad0b46 0x1604043871f062a 0x52c09f83468087 0x5ac16480d908ba)) (q (w 0x10c0e7803f04fe 0x15f431a85f50b02 0x25dc1dc87a30192 0x5941ad835906ae) (w 0x20c00b871f1592 0xde426d40178622 0x8b4212403f8f4e 0x20e00b804384ba)))))) (q (q (q (q (q (w 0xd82064cb3313c9 0x4bc4a040d18b46 0xb8416f82c881b3 0x2e41ad843e81bb) (w 0x21c004414b88ee 0x3f607e8bde82d7 0x69e2868599064d 0x49a0e7c4af09dd)) (q (w 0x1fbc0a4423b86fa 0x220a4c4610d12 0x166c53d406f80de 0x11842dd8792849b) (w 0xa8e3d5800884c7 0xb7e35885ed0ec5 0xe92188ce390e5d 0x6141a0423b8476))) (q (q (w 0x278415c816906a3 0x36fc1f3827d018a 0xc3414a88011582 0xae634680d310ea) (w 0x117c3ee83d3024d 0x204c48f435989be 0x8046df435b9276 0xb120e4c2950392)) (q (w 0x92c1a44201840a 0x2540cc42838506 0xd8633386ce86bf 0xdfe48f82db120d) (w 0xe3615082070645 0xb1a155c1eb0555 0xc1410042c78212 0xb8c1634201967e)))) (q (q (q (w 0x163409242c7967e 0x9f406e41258a72 0xd1413387d2874b 0x61416442678686) (w 0x61412f84dc874f 0x11a1d4c45102ea 0x39a023c2a1040e 0x42416440e79cae)) (q (w 0x7dc16643ad8eba 0x163c3038514875f 0x1d465a80e28767 0xdbc028812680eb) (w 0xc8c2cc814480a3 0x8020a2cb3f063a 0x8e4116436f8526 0x2cfc18e82c5064a))) (q (q (w 0x12cc27c82aa876b 0xb8418043b98d3a 0x92c1ec83450696 0xf0e1808572877b) (w 0xf1e22887c104cd 0x7da1e5cc070645 0x97a1e6c2f918d6 0x137c18843d38636)) (q (w 0x11dc71c823a8623 0xb8412f423b89be 0xf641f0c34b068a 0x8621f3c23307c7) (w 0xb2410282c3023a 0x43a08ec18502ea 0x30e09381210186 0x18f2090cc070589))))) (q (q (q (q (w 0x1f4a102c04106ae 0x34c18687830392 0x2cfc18281928433 0x8fc17182c88327) (w 0xc1601a894085c7 0x75a0c6c18d12ed 0x11341b486a10d46 0x23a0ebcd290d8a)) (q (w 0x23e32b841701f6 0x250407dc03511dd 0x6da1ffce3f07db 0x150c21e87330eee) (w 0x15742aa88e50022 0x461b185a11bee 0x69c1f985ff0f1d 0x178a0dbc50d0a76))) (q (q (w 0x1cc419243ff87fe 0x2ce428681a70a6e 0xba41ff440780aa 0xdc6aa44099282) (w 0xbe41da8d750636 0x24ec08a8293167e 0xde1678627137a 0x2ce43678d7b0111)) (q (w 0x96414b82cf006e 0xdbc0bd81b6806f 0x226235893b167e 0xc9c2698d7b06e9) (w 0xb3c0448b39080e 0x11ac286859905ca 0x2f9201bc7a3006e 0x2261b18b4b0232)))) (q (q (q (w 0xdc08ac0b70011 0x25041ff8409031a 0x2e7a01bc3ed105e 0x25041ff803700aa) (w 0x2504417811f0ffe 0x2ce402a8056806f 0x250401b83ff03de 0x250438880370296)) (q (w 0x51c0754037915a 0xc9411f83e5065a 0x15e2cc850d034e 0x2cfc0d382e30649) (w 0xfaa08cc50d0b32 0x138411f83e513f6 0x11ac20381a7064a 0x15459c85990a1a))) (q (q (w 0x8041644147810e 0x38fc07d417b858e 0x38fc302418d85d2 0x47c3ff818d04ae) (w 0x25da0c6c941105e 0xb9c4a041a78ff6 0x2ce471f80b4836f 0x14644ac40b580aa)) (q (w 0x1ffc3f080b50112 0x2504417818d023e 0x51a044c7a3006e 0x46402b40b58dd6) (w 0x143459c80b500e6 0x1ffc044803500aa 0x6344a0882f023e 0x28cc07d4037806e)))))))) (q (q (q (q (q (q (q (w 0x81201bc941006e 0x52c01b405588ee 0x250401687ff07da 0xde1f38976805b) (w 0xb43ee831907c1 0x1ce17688c080af 0x1082044c04717bd 0xed205ac02d0632)) (q (w 0x1f4c3c4834707a6 0xc64603829306de 0x2d605a897681f7 0x97c319831b071d) (w 0xf1453d41198482 0x51e45d88e8823f 0x8b410483130645 0x63628380428297))) (q (q (w 0xc6413382a117bd 0x1f741a341ef805a 0x81662a80f48403 0xb460382a106fd) (w 0xc641a241ef83de 0x1ffc0f7802d031e 0x8fe17780568413 0x95e26580a70cf1)) (q (w 0xb460385d900ad 0xc6408c820080af 0x4663d185a3005a 0x239c07d82dd120d) (w 0xb411f80570232 0x15e3d185d1016a 0x18cc094822b00bd 0x349421b82530c6e)))) (q (q (q (w 0x1f2c100824104be 0x17442d181af05de 0x15c150804711de 0x2d43d1802d0632) (w 0x1c5c10040578412 0xc645ef82a1008e 0xb402b811f005a 0xa844834057915a)) (q (w 0x241a02fc2db180e 0xc8c59f88e9008e 0xb6c0cc85ff00be 0xc641768aef045a) (w 0x246a02fc1ab0bbe 0x17c2ef85070086 0xb208cc2a101f7 0x29ea07dc7a301f6))) (q (q (w 0x141c12e411f80be 0x195c14885228413 0x19cc1768c2911fe 0x14340c685a31372) (w 0x46402f85df09ea 0x3ec10387a3005a 0x47a02fc0b500ae 0x46402f831d0412)) (q (w 0x177c05a802d0632 0x2445687a300ae 0x17e6aa82c280af 0xd141a1817d0469) (w 0xc643ee8344816b 0x202c138863a81f7 0x3ec2ec831914de 0x240f78057005a))))) (q (q (q (q (w 0x3ee12687a280af 0x17f208cc2d914c5 0x17f208fc8071c06 0x5f63668e030b7e) (w 0x9da092c56d0249 0x22c04081250232 0x301c06e81910696 0x206016831900ae)) (q (w 0x2d418e852f0d9d 0x2d659c8319068a 0x2d208cc3c10bf9 0xb602b802d0102) (w 0x1b5a02bc0db0561 0x5944dc4081860a 0x56c3f440b59376 0x2db412b81dd0246))) (q (q (w 0x57c295844d014e 0x1b8411340db898a 0x12fc5c241238066 0x10844bb41258162) (w 0x6462118dfe831b 0x88a0eec369184d 0xe1c5b287b10fd6 0x5dc0e2839b0062)) (q (w 0x7162cd836307f6 0x5dc61384bb0021 0x14c422041ef86c6 0x1552104c4d70ff2) (w 0x11ec3974223809a 0x2bbc2e280be8457 0x8fe57a81d2817f 0x9361d883350755)))) (q (q (q (w 0x9fc125823f0691 0xd141d281d084af 0x29b20e8c3d90336 0xbb42eb42598466) (w 0x9660e8825913ca 0x301c33587f30681 0xb6c35088e9041a 0x20342ea8aeb15de)) (q (w 0x1c2a106cdb911da 0x83447a425d9c72 0x97471f8db91206 0x95c53d81d104b2) (w 0x83602080d307b2 0x284a12bcb150101 0x17fc15781cb0a5a 0x1e8c29f8323064a))) (q (q (w 0x72e2cc8a7b0102 0x1b3c12cc3dd0231 0x66c133cb390d9a 0xbc448f42938102) (w 0x83412b829301a6 0x83601687a30102 0x92c12bca2715dd 0x2043d181b31672)) (q (w 0x2bbc2ef891e855f 0xaf44bb42b18366 0xa0c10282c8858f 0x22b2102c2a10ad6) (w 0x9b4102420d841a 0x9b61258314840b 0xa0e17083c301b9 0xb3e04082bd00b9)))))) (q (q (q (q (q (w 0x95e0cd8b3904ad 0x95c28385df0011 0x1e8c167820d0356 0x141c10642578102) (w 0x8363d182570baa 0x69a12bcc070681 0xb3e47787a31b72 0x2792102c2050719)) (q (w 0xbb44f042d985da 0x122405d42e182ca 0x22bc40288a30366 0x83416782eb03a2) (w 0x23bc3d1802d0102 0xabe1578a7a85c7 0x239c59c819b0409 0xb8c0ea82af11fe))) (q (q (w 0x23da102c081059e 0xec3af80dd0396 0x9040f681f3037a 0xfec2a688a30c6e) (w 0x189c2ea8db911e2 0xb40cd8b39040a 0x1e8c2c4820d0102 0xbac105403b859e)) (q (w 0xbc410541cb8496 0x72e12581cb1206 0x29ec0e580731145 0x247c13689e080e7) (w 0x1ea448141cb85da 0x1ce03981ab0396 0x90447483d904ad 0x240c24682db05e2)))) (q (q (q (w 0x1cc2ea8db911e2 0xb43d182cf0076 0xd1201dc20d0102 0xa4c141834302f2) (w 0xd2a039c0810336 0x2a2c1ec8345074a 0x286c4d6417994de 0x5e411989e51912)) (q (w 0x1cc4168a7b12b2 0xb4040820d0076 0xdda0bcc8ad0f46 0x38c41658b9107ae) (w 0xb42cc84650462 0x81617880088397 0x82e0408073077a 0xec106826f1319))) (q (q (w 0x72c4de423180e6 0x1d7c71f82f1135e 0x18dc12081ed037a 0x175411883fb16c6) (w 0xdc4016820b14f6 0x1624039803b041a 0xee45681790f46 0x5e604082330841)) (q (w 0x2a220e5c2ad13c9 0x278412583bd0af2 0x5e40e5854d0f52 0x204039803b0356) (w 0x4fc1d3403b8f46 0x301c0c98347064a 0x8d2039c24b167e 0xc941a28343027e))))) (q (q (q (q (w 0x4fe59f8c070796 0x5e60be83cb0e7d 0xe3414a82390241 0x189c169891d14c6) (w 0x17659c819b00ba 0x1740b2867b02f1 0x2ce4040819b11de 0xb646dc82e080bb)) (q (w 0x1763d188ef00ba 0x6cc3ff80bf0175 0xec02e88ef0336 0x1a5201dc0810f46) (w 0x48625f80a7013e 0x207c16283790289 0x301c59f80730cc6 0x42459440738496))) (q (q (w 0x278403983010562 0xb4c49d8b3f05d6 0xd42039cdb905da 0xa5408483ad0a5a) (w 0x2cfc1038dbf1652 0x1cc4774145980e 0xb43d1805d0076 0x20b408c403b8102)) (q (w 0x8fa02ece030d9a 0xd2c1a180dd010a 0x372023c04704fe 0x66c0234073830a) (w 0x1b342e28507115a 0x1e8c08c819b1672 0xec0cd8e030d9a 0xd2a023cb390102)))) (q (q (q (w 0xd12039c34300e6 0x14b408cc0dd02ea 0x25da0bcc07304fa 0x2040c681938466) (w 0x8140bc88ac831b 0x51449741798496 0xaa41c18bdf06e6 0x175400482db115a)) (q (w 0xec023817914f6 0x51601687a30102 0xec0a28a6f1515 0x92c0444145808e) (w 0x5e62a689e08113 0x5140d580890f52 0x1e8c01d8047031a 0xf2c393403b8102))) (q (q (w 0x66c477822d02fa 0xec04080831672 0x301c0a5811e808f 0x47e01d80428113) (w 0x8cc359813f14c5 0x8b4040804705b2 0x222023c8ef0076 0x2040418b390336)) (q (w 0x18641e540898076 0x175416988a7180e 0x22449c414594f6 0x20401d808305a6) (w 0xf640e8814506be 0x2ce40cd87a3045a 0x11c01d808301f6 0x22442d41458102))))))) (q (q (q (q (q (q (w 0x196416980bb188e 0x3ec53d85d50aae 0x6cc01d80810106 0xbac02381450f46) (w 0x22608f8a7a808f 0x11e02382ed0011 0xe9a08fcb3f0795 0x11c477414582ea)) (q (w 0x177c04a81e6808f 0x20c12c40958b46 0x66c59c86cd0d9e 0xb32041c03b0102) (w 0xec0238bdf0542 0x2792023c8ad0102 0x66c4f2414b8d26 0x189c133417d8466))) (q (q (w 0x2040be814b0112 0x3220a5c03b045a 0x1a4c0cc85ff023e 0x2040c986c1045a) (w 0x52c3d180470076 0x20c00440c98112 0x1e8c01d8089012a 0x20201dc0470192)) (q (w 0x2f7a01bc03b006e 0x4345ef40478752 0x13c10e40838102 0xa1c41581b88113) (w 0x20e0418008812b 0x33bc32c828907a1 0x35ac726829f0146 0x4360d781248193)))) (q (q (q (w 0x10e2c4804301f5 0xf8c039827110a5 0xec0408193023f 0x10e02187a28297) (w 0x1a7c2e888ed03ad 0x10c08f824b14f6 0xccc01684bd0296 0x1e8c041803b0102)) (q (w 0x37402786fe8087 0x9741a080510816 0x52e13883d91c72 0x62a08ecc070239) (w 0x374028840b009e 0x23d43c18e3904ba 0x1e0a0bec3d91146 0x62e459892f180e))) (q (q (w 0xf640c5814b1159 0xd020a5c17d05ae 0x303c08ecc07023a 0x52c42b885304e2) (w 0xb4021811f0496 0x10e041803b0102 0x23bc08fc2ef0105 0x47c01b40438086)) (q (w 0x4fc5a1403791de 0xdc439867b0466 0xde041808111de 0x47e1f1824b14f5) (w 0x13c24680dd166d 0x25c0098127037e 0x12bc2608659053e 0x127c64f86090aae))))) (q (q (q (q (w 0x47c34f85d10f96 0x4e0d785a307b2 0x37612583c500e5 0x23bc17780130ffd) (w 0xb43d18043006e 0x4e041803b0102 0x1cc13b811904bd 0xde01d80810326)) (q (w 0xf1449c829502f5 0x2a40c8404384ee 0x18242cd8dff00e7 0x9c445241198ba2) (w 0x1f9208fcbf3023a 0x614164814104c2 0x229c3c1814f02ea 0x61434c413f85ae))) (q (q (w 0x2cfc14a8b2902f6 0x47c10382a1027e 0x10c5ef411f81be 0x10e06e8939023a) (w 0x7c0008b2d037d 0x327c08c86090982 0x10c2e887cb093e 0x47c0d7821505ae)) (q (w 0xb401b80dd01f6 0x1e8c041803b0102 0x23bc04182ef0026 0x4e1b1842c8003) (w 0x2016c37314a1 0x3fc3b540018ece 0x150c3be841d0e72 0xde00087a30a82)))) (q (q (q (w 0xfcc0818d5d19cd 0xd744a18041049a 0x2bbc2e2847f1bae 0x8445487a30366) (w 0x1b2a01dc001010e 0x38e457785c50e82 0x8401d882f1cd2 0x1bc3d181b312aa)) (q (w 0x1c7c24d403b8002 0x2f7c1ec80d31182 0xee53d803b0087 0x242408184450a09) (w 0x10c000806f1152 0xee0d3803b14f6 0x1ffa021c2a30001 0x352040c71f017e))) (q (q (w 0x20443a8083815a 0x17842e780ab06a6 0x14fc0d9842715de 0x39a441740818b12) (w 0x1714004871f0da6 0x19bc021808115de 0xec53d80010366 0x2f7a01dc1a70f46)) (q (w 0x35646080bf8eea 0x1bc01d808712aa 0x24ea01dca7b0002 0x2f7c460881305a6) (w 0x29ec0008043002e 0x1c7c18a403b8076 0x77c0de80f481bb 0xc341a082410602)))))) (q (q (q (q (w 0x3d61ec80dd1276 0x26244cc808b0499 0x4241bd822f0592 0x1b6c59489b90682) (w 0x24e435a864d061a 0xf645ef80f513c2 0xd7416985a30086 0x1e8c0d98001153e)) (q (w 0x16cc0e08b828117 0x2ac0d9875703be 0x31fc2f085a30a7e 0x2ec43a82111ad6) (w 0x2a7c3378c7f0102 0x2063d181b30002 0x5e443880830175 0xd3c04580430102))) (q (q (w 0x31fc54f80ab0bc2 0x19bc4cd81b30a7e 0x2063d185a30002 0xb4c0d980f517bd) (w 0x22e02187a30b46 0x186c1a081bd0bf5 0x22c49c8bdf061a 0x168c0d9804307b2)) (q (w 0x22e04087a305a6 0x20e05681db0105 0x196414485b3061d 0x393414f85e1041e) (w 0x3d60d985a31ad6 0x19bc63b8b2f006d 0x3fe00087a30b46 0xadc6be803f0585)))) (q (q (q (w 0x6f407086f10c2e 0xa540d081df086e 0x26bc169893b061a 0x25e404180f5131a) (w 0x21d40d985a31336 0x7ac3a8403f9092 0x2cbc07f873504a6 0xfc121820f06ca)) (q (w 0x2f7c07a80a90536 0x21d40418d6b049e 0x20400b884912f2 0x19bc4cd808b0086) (w 0x1e8c0d985a30002 0xd9429a876e807f 0x55c24e87e30ea2 0x115c11381230486))) (q (w 0x68414a830d007e 0x21d449d824f17be 0x6cc00b884912f2 0x1e8c16985a300de) (w 0x10c04080010cde 0xec08a8a7b0116 0x1dc2ed034e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1867902),(2,8523808833),(3,11695532999000167858180),(4,2064508),(5,1207009233309114377),(6,239579557954223707518969252503280784048153),(8,164714612216423537548925493369577270476806),(9,2535558722513586158556376673361926),(11,1139543209828933734),(16,141304224686133),(17,596745435509870818425693446188),(18,990879889287708700),(19,436899746758729745),(20,6752301057427690954772),(21,136903493427353),(22,117110270763036),(26,532533),(27,170621000401341361357529146505253208824518186641702916),(28,9740205152083120300036),(29,1026882291248767004),(30,534850852209055416765477863520),(33,15302393980),(34,974901),(35,140750440726556),(37,38387859353237114002415652),(38,25390246441303525526994953),(39,79724055724060),(40,7859236301294742634524),(42,8892290020760895037536),(43,7896062248093343793304),(46,9445872513899270438957),(47,8043636202882311897117),(48,168796006615221842187011064880922290601988),(49,454892702778204165),(50,8892199922377115213877),(52,109959216758856),(53,468396903785332753),(54,132507056963628),(55,8523841601),(57,170159130148033020083452654315839990964230),(58,21103969179240050838550577035515969556),(59,14757683521233120231452),(60,531476438914875411),(61,980482362844958496334863867910),(62,53332622934033),(63,18777576772944821306855459870476582918),(67,16980516960),(68,1062946278813827100),(70,34155991781794751376367636),(71,2535558722513143427688659610312710),(72,314473344153930992212609875974),(73,4501537032622733172755),(74,2515182218282761501179397982437380),(76,391830761713639443),(78,50583239335955),(79,50583239368723),(81,184665178854596613),(85,531481937547378695),(90,117655798153302),(91,16979460192),(93,139093858492461),(94,37887298245940127326781880411114610713),(95,132504104542304),(96,3914968081467472127816422385950764),(97,64382162803937235237437468),(99,382823562593116179),(100,1159776240518421765031945235004452935783579654),(102,105565331554349),(103,64987179264699294924611702),(104,4612231009513811320873),(105,106115154387097),(106,9298244486771004669992),(107,125357748199465),(108,125358554218623),(109,309515538777341530666057310233),(110,1139543209829392537),(114,8117522243524336508969),(115,7010586998003051208712),(117,7416352313939464470624),(118,100617126486118),(119,4538444038167581220902),(120,1139516821147672745),(121,1139547611432943809),(123,4353868498393568370719),(124,88520954478620),(125,131956697145449),(126,16174817376),(128,7010587004608778993766),(129,864775246866546728),(130,8892393603553935302752),(131,46857153055948558150017808277369405452),(133,66498041319215767084171292),(134,3726679198785985650717),(136,5940563244048148340765),(137,7121267455302107086888),(138,8322416736),(140,2535600816101846948314398842888198),(141,9335115471769667010629),(144,17614238548354468232217247180847628292),(146,436895896656183325),(147,990879888884989980),(150,172883549261455172962130883881838143807494),(151,125358553686081),(152,17614319690375003683939406437205295110),(153,70730277996751719241498825),(154,53332488216599),(155,4464621028125505396781),(156,42041886065537313664132107117016129621),(162,106114550341660),(163,102266661453853),(164,7933059328925179363425),(166,119989614136321549866778630),(169,436900846605951005),(170,152464613262181271276534353499174926958598),(172,869297544701984920),(173,184663529318678545),(174,1026887243077804068),(176,38387232132428803246161937),(177,170158465473148278385631907805168402481156),(178,2040049),(180,436878302859436054),(181,16174252128),(183,8412688192242479161492),(184,564565947767651419570452988041),(185,144295842370688724872495736458395047297030),(186,106113677910044),(187,53332421550148),(191,135251071197286),(192,77379333097628834548940896),(193,855784546461098086),(194,106113677795356),(195,158471136067117589551607054342),(196,166077403320541306758232108489573891457030),(199,106113677860960),(202,88859885123836129285840904),(203,88253503491433621335875588),(206,3726467505962992566307),(207,508962288599146537),(208,16577388646),(211,983152),(212,609131183870361499667753271399),(214,140754468700347),(219,12885925933),(221,2147688455),(223,32039855012065095822385156),(225,21103948884453163779499441867626586118),(226,164715443004230551033008454811391988318233),(227,1324114368627269666),(228,7010605021757007274136),(230,1085477469681352776),(231,121504558719084),(233,6715407572033548124263),(236,999917329072070758),(237,454916894383251476),(238,3984965149814021595213),(240,3746679018929680503367601267922563509627699236),(242,6166129849513340434471460557422600),(243,4464621033075992010793),(244,572024231006421086),(245,4686022498754461663263),(247,164714612277298004667854283244681101115398),(251,7416460417374965014630),(252,19608181976366106143532830172054233092),(253,572010485097603104),(254,35893476348960192418011556118106882089),(256,9445602264932789518364),(260,626473226376195468948147830932),(267,130304007315500),(268,7121285486198861332524),(269,544996034964398150),(273,17946687563788653775548177312309706761),(275,4464440851153048338457),(277,990909029500002452),(283,7010587004608040452135),(285,68916630931817159900004380),(287,7047475988057595904103),(290,4169459613798752444461),(291,250089580671711853758600372228),(297,468429892825489444),(298,4169450606599229251601),(305,7933059328928870899814),(306,100616588656680),(308,237708971094869580593655521284),(309,7121267459155230171189),(312,106114751733804),(313,4353900032388126728239),(314,132503030800428),(316,1139531664957333600),(317,1416249784221313715604778705854924835998793734),(320,21104030014093995831937954097104289798),(326,4501537034272000925731),(327,172883549261435364409902289884641996513286),(332,17614238565688349234385713802558775302),(338,60755754379060061355688022),(339,25994340245071138465660932),(341,1416263397510136817633414597568765735285047302),(345,57177356402695),(348,41875043063191014304104350224869007413),(350,136902688120985),(351,12953395353),(352,2292182186669716159834600509743110),(355,110513871855736),(360,106115691405456),(367,1139539912635973676),(381,172883549261435364712133744795996140150790),(382,508960090381066257),(383,1112510068535361684),(385,34636696854548),(387,4686004451915929427988),(389,973055026870090689722576289828),(392,972894627768827932),(394,1153054008711504025),(399,106115691372688),(400,1153027619291340896),(404,468429892020183076),(405,1121531561441239136),(407,824255500174557286),(408,139105065672733),(411,50583642480660),(412,1080995317913337983),(413,4990024949650259334720143267717217),(414,106115691372561),(415,9482761497348355907681),(422,67),(425,116558433640501),(426,54708357958593946166403145),(427,197),(428,564565645536151493110689169436),(429,9298028300794751402042),(432,140754468700339),(434,486445941138989091),(435,3837377684774920298501),(437,252559716987517331320455872516),(440,13423403111),(441,117110136283164),(445,55313042265356193239851081),(446,125357748953229),(448,136903493492838),(450,179227241021511),(451,179227241136199),(452,76473745542068077247070261),(453,9187586551325960511590),(457,38387564223371075929284681),(458,2271870063785038429046003443376148),(459,837761893224742941),(460,36574175462419535453593641),(462,106115154255912),(464,2576158206762257105676513871200322),(465,117110136086573),(467,869290396399943708),(468,1153027619760209948),(471,7416460412976784285798),(473,38388007003780587916230701),(475,1824016129241743426),(476,172884213976872542589718755775333335056390),(479,7121285486198257819692),(482,132504104607788),(483,1153027619760635948),(484,53332622811168),(486,497710233510999764173241327675),(487,140754468700218),(492,106113677860892),(493,973051398690409051113929097220),(495,1517738365204692998),(500,46733808017427),(503,102266795630643),(504,100616656707686),(506,9445818463005818822700),(507,8892235973168259735654),(510,34156139369260884686962705),(512,12396644407632368042000),(513,563017030409297997),(514,132505178546272),(524,32039744327097051387052036),(532,3837377677628765667349),(534,2535558722513586158553627894292486),(540,21103969179240354066210741959428014086),(548,6494015079462761734212),(550,68726658211932),(552,1153027619761160236),(554,50583239565331),(555,4464440855001540362265),(563,119311441666144),(569,119311307448416),(570,9298019303495060914296),(571,119311307055200),(574,1153027618821636140),(576,119310501748832),(578,1139547608412528693),(583,9150562458240732561505),(587,4169450608248966471721),(590,3763342978062366261264),(591,4612231016111485255716),(592,9076793500193768792262),(593,428039346854966105814751755025409368820727469903204619408014997241860),(594,968378385771675807),(595,7121267469050499432550),(596,7932969247040450445456),(597,1139527817203556448),(602,572010485097168925),(609,508960089374457885),(614,262472305979671137239836409884),(615,1139516820879122528),(616,307041169708493863709141647388),(618,14765719765),(623,121510329843740),(629,900826038614425640),(631,69827377856604),(640,4686036009554417557595),(641,10883957347643608834052),(665,55314591999032214910992485),(670,9445723876418527690848),(678,508963389520060457),(687,16712130662),(689,279807093712985200343161970705),(691,76473819347059323438211168),(693,106114550341785),(694,139103052759068),(695,9076870060287720210528),(696,477895938183556624260329283628),(698,3837377677626752442373),(700,1153054008711536793),(705,572011034249224245),(709,454910295165779973),(712,31435650392684366317953041),(725,7121285486197787639852),(726,436899197338689565),(728,123315045836205289259089986),(729,3837377657284981891077),(736,99516071190556),(737,1139540462862344288),(740,3726625148993387438105),(747,10268082204),(749,12396865092260781981768),(753,1573016),(755,1135044003617226824),(757,12147728413),(760,4686036006804833083421),(763,14765695124),(768,4612194982365254492201),(784,59380608049219),(789,7933059328928870760550),(799,77380144857966260213252140),(802,1153060607592628268),(804,1416257952161417450661345157176223869744316422),(805,14497259613),(806,968380035307593881),(807,17181909094),(808,1085473623806574636),(809,1085473623336812588),(816,1071974922304405606),(820,1260133677964948369733295594953540485322506246),(822,968384433085554790),(827,75566940393296133220532327),(833,94019519832167),(834,572022031446270014),(840,36573990994972750305992729),(853,20106865598621645519263515703135903750),(860,4169450606599229218833),(861,9334921798841734996012),(868,1499188),(875,52),(876,2515281261344770776888861727752220),(877,1126006022265561258),(879,153824911860972945420415869905207971332100),(883,100615514914840),(884,4686022500404802936926),(886,21103969179244888091607775611196112962),(890,100617327812710),(898,141304224292960),(900,815220258541051972),(902,102816619438239),(904,1245249),(907,12080619549),(912,141303955857504),(913,1153027620029538348),(914,120960574849172),(916,141303418986592),(918,905324141758062694),(921,1751958535203815490),(922,14499438098204019703812),(925,1806001730732261442),(926,1126002723462176812),(928,138003474981012),(931,3252489),(934,6174711875),(936,1765436344710070278),(938,139103053717600),(940,1841997538375368710),(944,3763460089245669244944),(947,181),(949,572022031244861531),(950,572010484829167686),(952,10779834717161314134741336747588283192256057638918),(953,3318049),(954,1085473625350676576),(956,3252517),(958,30529029805961730265759748),(959,1139543211641413676),(960,1153060607123480672),(961,869299193029853228),(962,3285291),(964,8892199942721368752172),(966,139104933036085),(970,3219773),(974,3350845),(976,116558434312221),(977,1867876),(981,16980115583),(982,1153027620230996012),(984,3252551),(986,10323059698186064803007398237336947566836132839428),(987,12885942392),(988,1783483732595408962),(989,1523837),(990,1107989974220185639),(991,572023680713318447),(995,1139543209425674284),(996,32439150084116),(997,4612194980716792324132),(999,1769972933713297474),(1000,262470491963644309505084358662),(1002,1085478022457532460),(1003,5963285945831141958529916231499784),(1004,215421515808933400127878594564),(1005,3837377677625946963973),(1006,106113677393948),(1008,1753174),(1009,19345137664821423367127046),(1011,262470491963644302907209203716),(1013,14610330273066020192322),(1014,3984965149813551734820),(1016,1026890542418370652),(1018,9482747960153409650752),(1019,436896998315434013),(1020,990909029164671124),(1021,2039920),(1023,1245208),(1028,35187056640007),(1029,12080619565),(1031,3837377653436489867269),(1033,869297544702009446),(1034,954832948380401761),(1035,563017030879158357),(1037,77380144776888824685133920),(1040,990909026278735968),(1045,14647012061241271173124),(1047,1736788),(1049,623986464710450696023807156321),(1110,1376296),(1117,12482682909),(1138,486447590608248900),(1143,1474612),(1157,572025879401341013),(1173,139104396091436),(1184,1572928),(1196,1638472),(1211,2031736),(1229,481942341511651369),(1281,117110136520857),(1282,117110270763161),(1293,14295670937),(1303,572010485164728352),(1305,1499317),(1309,14161453204),(1323,140754200223957),(1326,140754468700341),(1329,1523770),(1340,797230050293841964),(1341,1966192),(1342,436895897662758932),(1345,47834460618772),(1350,9445602253386844135568),(1376,1107991623756079254),(1388,572024229395619902),(1390,4686017983609291055126),(1394,117655663714311),(1397,4612235519711112863829),(1399,544994935452770340),(1409,633898146049189266215732322480),(1417,110512731136153),(1429,4169432588350818664456),(1430,4169401049959085973529),(1431,554002134774620196),(1432,328785314464317460),(1437,382851052867067929),(1440,328785314934104084),(1441,12483272757),(1442,3578997135614385790996),(1444,454914145604149268),(1449,3726679198787327926301),(1453,4169419070954866581540),(1457,486445391383535689),(1458,3763523139640452431888),(1459,508960090381426720),(1463,50583374045204),(1464,139105067278529),(1470,4685981958111746515017),(1472,12885925941),(1474,414377898519330836),(1476,67626139820052),(1484,4169419053361002782728),(1495,572025880072405054),(1519,182),(1521,16711868617),(1522,50583374045252),(1524,414377900465627161),(1525,414379000178581529),(1542,414377898519330841),(1549,3726625148994528288776),(1551,2576145827663652890332513010057222),(1554,1482773),(1565,4169292949822187536409),(1566,436862909092601864),(1568,2576128492272046993798200480104454),(1569,3837377677628094578708),(1571,382835108740366361),(1573,572024230469492798),(1577,572024230268117079),(1588,436895898602283033),(1589,572019281995743291),(1590,572010484828979259),(1605,1677885447),(1610,4685981960310971211824),(1614,486447590608248868),(1615,508965588745101348),(1616,572024230469492830),(1624,68916889258322026468835528),(1627,38387305919409498479984711),(1628,572022031445876783),(1629,572022030372134943),(1637,5704802324),(1642,7895778482829684121673),(1644,1067415241476603984),(1655,3578997142212260896793),(1670,508960090515644448),(1673,572019281996062790),(1675,4685981960860659884105),(1677,136905708183753),(1682,4169419053361002782758),(1685,4612194981816908029993),(1689,58337164622344032837402711),(1700,508966138500227081),(1702,3984965149812410720297),(1705,4353900032388126613551),(1710,140754468831325),(1714,486445941139071012),(1716,3984965149813551693844),(1717,454892702174224403),(1719,16845856892),(1724,138551350435869),(1726,117658147291287),(1738,1107986125593821343),(1747,572025879736934462),(1752,1482810),(1753,3726679198787327729689),(1756,508963389520125997),(1757,12483289211),(1759,1107988324952694953),(1763,563017031214735452),(1767,454910297112125460),(1776,139104126631980),(1781,4169450604950028886052),(1785,572024230804963375),(1787,4464598510128509558804),(1788,38387748713332559537995867),(1789,21103786607843360405955800021114101766),(1790,3837377677625947004933),(1791,3984965149811403948052),(1795,4612194982366663966756),(1805,1121502422638190758),(1814,3837377660033761067016),(1820,117108257234972),(1823,12147957788),(1828,139104060407995),(1830,3984965149811403989012),(1838,3726625153942532038681),(1844,139103053717532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xfe25d85e103b9 0x51201dc03b11dd 0xbac01d40818392 0x614168403b91de) (w 0xea041c34b0686 0x12fc1ca403b8ece 0x5c2045c0a702be 0x206a054c0b91476)) (q (w 0x38639487dd09be 0xea07ac2c71281 0x19b446040ff9b72 0x4262368389123e) (w 0x250438d8b7100b9 0x25dc0048001000a 0x202c16d8db0800b 0x1e344c64005800a))) (q (q (w 0x1e8c2c3859d0abe 0x47666a895880bb 0x67a08fca331219 0xa94452412387f6) (w 0x1db41698113027f 0x24418587af070a 0x188457780df1012 0x1754000813706ba)) (q (w 0x189c00280fb0366 0x1ffa0a0c7a30076 0x155c32c8141188e 0x6cc037862701f6) (w 0x1401d85d50002 0x3dc3b041418f46 0x3de12a8657088e 0x7a43058ad90aae)))) (q (q (q (w 0x3ec33784fb165e 0x40d98aef0c4e 0x1e8c002803b0baa 0x24441318912828b) (w 0x19b44de414b914a 0x5140a580bb1182 0x17540d98aef0282 0x23bc01d80050f46)) (q (w 0xa1c62341418086 0x34c05d892910c6 0x22bc48681b301e2 0x1e8c0a088f1131a) (w 0x28428141418086 0x3c726836b038e 0xd943108137003a 0x182c1fc8d251732))) (q (q (w 0x3ec2ea81e7033e 0x42a682510c4e 0x5163d180050076 0x310410181530f69) (w 0xdb43c3860b183e 0xedc0f38255033e 0xbec1b2899b0aba 0x3ec2ea8091007e)) (q (w 0x6ac00080050c4e 0xfe01d82510f46 0x182c56c80f71bd5 0x175427d8b2f03d2) (w 0x6ac31380fb0cde 0x1401d80010a9a 0x52447b40f78f46 0x23c401f88f501ee))))) (q (q (q (q (w 0x15340a2880d11da 0xec00087a30282 0x3de07f87a2807f 0x63c01e8a8d01d5) (w 0x311a01ec7050902 0x3fe3ff80eb9aca 0x229448f80f7007a 0x189c07d85d5019a)) (q (w 0x1e8c0d9803b000a 0x3fc39688a8807b 0x189c00280fb0baa 0xe743d181b30076) (w 0x1ffc037803d01ee 0x189c07d81b301d6 0xec2ea80050002 0x13ac4a1403d8f46))) (q (q (w 0x175407587ff007a 0xec313800501f6 0x1e8c0d9800100de 0x2ec48f403d807e) (w 0x2304409893a819b 0x10c57782d30176 0xec00285d5019a 0xf601e87a30366)) (q (w 0x4dc6a4800f04d1 0x3ac0cf83291732 0x6cc01e82510732 0x189c07d87a30baa) (w 0x23bc01f803b000a 0x25541ad88c0807b 0x17541698aef0176 0x140d98b5b00de)))) (q (q (q (w 0xfe3d1803b0002 0x2d6c01f81230731 0xec00287a30366 0x91201ec03d11de) (w 0x1d9c01e403f8c16 0x2ee00e828e807b 0x3ec3d185d50725 0xec00080050c4e)) (q (w 0x3ec01f87a2819b 0xec00080050c4e 0x3de1aa882e807f 0xf207fc0d90001) (w 0x202c01e4137836e 0x51617688a28283 0xbe41a082410765 0x1a7401d80051896))) (q (q (w 0x2f7a0a9c001007a 0xbc43ee8153075e 0x204c4864171807a 0x1f7416d81531252) (w 0xf440a817105e2 0x401d87a30baa 0x54e09b8141115a 0x5040a983a30079)) (q (w 0x23a440988e68283 0xf416d80cd05da 0xf40a28141026e 0x1e8c2ea80f6819b) (w 0x3340a0803b000a 0x280c05c816e81ef 0xbc41b985f68173 0x175407b84ef095e)))))) (q (q (q (q (q (w 0x401e803b0f46 0x176c25340cd819a 0xc2c47387c3052a 0x1fb414784b710ae) (w 0x203447488f515d6 0x1534176869d11d6 0x175431082db05ce 0x180406881ab04a6)) (q (w 0x1407d80010f46 0x33401e803b0c4e 0xedc25b882e81ef 0x12410982030f0e) (w 0x9442e080f9024e 0x188416d82f1095e 0x6ac129899b06ca 0x2054066803f01a2))) (q (q (w 0x1407d803d01ee 0xec31387a30baa 0x71c0f040498002 0x12dc185877b0f86) (w 0x18842a6825110ce 0x3440d5825306ca 0x2054066803f0c02 0x175400280fb007a)) (q (w 0x401d86270f46 0x2ec0ef40f78092 0x188412881ab0732 0x189c07d8001019a) (w 0x1e8c01d85d5000a 0x219c3f680f68177 0x175440a80490176 0x4002862701f6)))) (q (q (q (w 0x3340d5803d0076 0x1dec3eb40498f46 0x14040df87cf001e 0x18842a682510246) (w 0x127c4cd85d506ca 0x6ac31380fb04a6 0xec01f803d01a2 0x1433787a3019a)) (q (w 0xe6402484270002 0x140668049084e 0x262a002c7a30076 0x10411f400f8fea) (w 0x141388b128077 0xf6000812f1282 0x3c09c87231b75 0x1e8c01e898b131a))) (q (q (w 0x40978941034e 0x12144bf403d800a 0x3d201fc9ad135e 0x193a024c001025e) (w 0xf4024898b001e 0x23bc000812f007e 0xaf4457400f8ece 0x4bc4a0800f117e)) (q (w 0x1a6c366400f8002 0x43d1871b0272 0x1fec5b185c50012 0x4097894112ee) (w 0x3e417800f0f46 0x25dc2af878d0011 0x3e007876711de 0x1e8c2e8890b0001))))) (q (q (q (q (w 0x25dc3fd882f007b 0x1dac3e8400f801e 0x20c6358a62807f 0x1eb417c800104e2) (w 0x74a024c0050e36 0x11f4042806704e2 0x22ea033c0050e36 0x44403388ef01e2)) (q (w 0x11f409e87670092 0x2504002871b0f5a 0x26f2024c001025e 0x43548c5317c6) (w 0x19e4c680010c0e 0x2b043c1813b074d 0x19c53184751b7e 0x19e002891f0d02))) (q (q (w 0xfa041c0311879 0x1140008cbb1972 0x1e0c0c284a8807f 0x298c23a8dbf052a) (w 0x19fc48f8083007e 0x2d8c41985d30b8e 0x1e8c4a080670722 0x44bc88490c0e)) (q (w 0x1d9c4778875015a 0x36cc2f3403f800a 0x26bc43a803f0fee 0x4bc00787a30092) (w 0x1d9c47780010ff6 0x365402b403f92ee 0xfc4024c1f70dea 0x157c3c6891f0212)))) (q (q (q (w 0x23bc0978941007e 0x25dc0008767001e 0xd8c1fd844880cf 0x26bc033898d00ba) (w 0x23bc01f855f0f1a 0x9c44bb87670ff6 0x4bc4a080050f46 0x201fc8ad0002)) (q (w 0x1763d185d11a2e 0x181c5f18c531345 0xf44bf80010d3a 0xfc4336804880cf) (w 0x1a0401e897f00ce 0x12402e80ec8093 0x25dc3fd803d1222 0x4bc4a0800504e2))) (q (q (w 0x22b401f800f0002 0x1431081ee801f 0x7a201ec7a30b42 0x17fc2c481bd01de) (w 0x13ec31f832f03e2 0x40c49580210082 0x144aa89431212 0x1eb2020c0010f46)) (q (w 0x243438f80170076 0x402080d3123e 0x1aa436c4017800a 0xee00280010d4a) (w 0x2f7c1d480210011 0x5c4a087ff0116 0x4bc53c800f14f6 0x2f9200bc0050002))))))) (q (q (q (q (q (q (w 0x255408180211aba 0x202401e85c5057e 0x1e8c1b18a7b01be 0x114c27a81e88083) (w 0xdc40aa868d0c1a 0x76c01d8411137a 0x397454180291886 0x212443a803d015a)) (q (w 0x25045ef83a90042 0xfa4020848f06a6 0x16841b18b5302ee 0x1453c80170722) (w 0x43d1868f025e 0x1b5c456800f14f6 0x8619d8452802f 0x5c41740298942))) (q (q (w 0xee00287d4802f 0x25641b1870911cd 0x1e8c06980650076 0xee07f801714f6) (w 0x1416b80c110b5 0xf14006803d8002 0x2162006ca7b000a 0x9a020c8571466)) (q (w 0x18443208c4107e6 0xaac65b821b0bfe 0x17342ee80ab0e9a 0x14fc2c488170b8a) (w 0x434e866f0f46 0xfdc5ef4027897a 0x141e28041004e 0x9c08f88f0804f)))) (q (q (q (w 0x3fc01d800d14f6 0x4097800f002e 0x25c15488ee804f 0xec00680271692) (w 0x3c00087a3025e 0x3607f8017097a 0x22b2007c3630e11 0x1b4082400d801a)) (q (w 0xee05f8a7a804f 0x3e411d40418bc6 0x17647582ef0093 0x45402e80a903e5) (w 0xec0028a7b04ea 0x12201dc04108ee 0x10408a803b05d2 0x22b453d804100aa))) (q (q (w 0x369c3b88ca08077 0x1a74002853f0c0e 0x4337859b0ba2 0x8645ef40418f46) (w 0x25040028b4300ab 0x17ac1b9405d91de 0xcaa02ec05d0552 0x133c00440678d02)) (q (w 0x137c2b381268107 0x20e0418bde810b 0x22e26f82790011 0x144042837d0411) (w 0x1416f8755024e 0x174041894080a3 0x20e382878080bb 0x247a02ec71100b9))))) (q (q (q (q (w 0x1413883210e0a 0x11dc05c871701a6 0x10a024c05d0092 0x12405c88ef1702) (w 0x22024c05d08ee 0x216024805d8956 0x2143dd800500a9 0x192c27740858086)) (q (w 0x43d185d108e6 0xee024803b010a 0x1260fa86030b79 0x4ca01dc03b1159) (w 0xa9a042c6650d7e 0xd9c12487d90256 0x168c22b8b311682 0x20c4c640a9835e))) (q (q (w 0x56c32c82890152 0x35ac45d80a5053e 0x1e8c01d81af02ba 0xa1c1b389288153) (w 0x322c14f8659012a 0x89a05cc0050f46 0x1fe418f8b7d046e 0x13c6be89bd131a)) (q (w 0x941ac805106fa 0x22c05c8097024e 0x2f7c05484df0fba 0x1ffc2d18333000a) (w 0xec0d7800102ba 0x1ea02ec05d0f46 0x2d041b3821f1056 0xd3c0028457044e)))) (q (q (q (w 0x168c0d786590ab2 0x7344c4407b8f46 0x7403d829e8117 0x1ee3d181af044e) (w 0x278418f87290401 0x1f740938051009e 0x1ec04b80a509be 0x2f7c04584570482)) (q (w 0x1e8c01d81af000a 0x247a028c05d0ffe 0x1cf2054c0510956 0x22ec18687891ade) (w 0x1425589e10152 0x2784070805100ba 0x14602e80510956 0x25c2ff82ff0add))) (q (q (w 0x124c14f81fd0dc6 0x37ac1ae84cd0cb2 0x57464f84af04a6 0x17441778e071a56) (w 0x6bc33784270f96 0x1e8c2d180010d3a 0x1ca453d405d8076 0xc7a054c30d0402)) (q (w 0x25c1008127009e 0x24a449c807b0e52 0x42c3ee803b0152 0x80201dc4df000a) (w 0x21c442d8729061a 0x1740858bdf0076 0xbbc26f82d7000a 0x38453d403b80a2)))))) (q (q (q (q (q (w 0x14402e82ef0076 0x20c004403b8dae 0x1c143aa864480a3 0x19c5ef405d93c2) (w 0x22ea01dc03b12ee 0xd82028c2ef00a2 0x2450187050eaa 0x11dc26a406791de)) (q (w 0x174400081cf0076 0xec02880670f46 0x19e50288ee80a3 0x1ee01d8a1b11dd) (w 0x144002816b00b9 0x144177807a80a3 0xee01d84770622 0xec4a040438086))) (q (q (w 0x74716880c8077 0xba401d40518032 0x1c4401d40438086 0x17635e80848077) (w 0x137c01d8e391041 0x406c803b8086 0x31c34287e68087 0x19bc0a8807b8606)) (q (w 0x12e43f34083814e 0x171c1608c0d0512 0x39340d78d6b0ba6 0x2162cd80a71bfa) (w 0x2fa459d84b90261 0xb0432d82890516 0x1982054c5d30b8e 0x1f9c4a485af0672)))) (q (q (q (w 0x24fc22a8b6f066e 0x17c43d140b99032 0x2bc3ed40bb8002 0x2fe1df8bde815f) (w 0x297205bc0b71205 0x11445ef40c18e0a 0x14004818f0e0a 0x194c53d80bb0086)) (q (w 0xf3a05dc043000a 0x23c44c682d50e0a 0x170c48140c78086 0x322c35540cd8b8a) (w 0x37dc6e7865b019a 0x10c3d18ccb018e 0x31e05d87ff014e 0x31c53d808701a9))) (q (q (w 0x22ea063c043095e 0xd8c47888af00aa 0x10c3d18005086a 0x31c05d87ff014e) (w 0x228c0d6839680ab 0x10c3828bdf099e 0x86448f40c7895e 0x1446089031176)) (q (w 0x31e06380d18086 0x1014460806d07e9 0x1b653d80870e52 0x2a436d80490f71) (w 0xe5c6068331029a 0x195c5ef84cf1146 0x332c5c48337011a 0x344645809d085e))))) (q (q (q (q (w 0x29c3d180010b36 0x31c02180bb0ffe 0x10c002805500da 0x322c04288ee8093) (w 0x29c3d180491996 0x22a02ac0bb0ffe 0x1e8c02a80b70b92 0x1b602480bb0ffe)) (q (w 0x18cc200824907bd 0xd940418c1f0c62 0x37f40218085019a 0x168c665815b1916) (w 0x29c3d180010092 0x132425c80bb0ffe 0x20e257806d0722 0x1cf411e865f0575))) (q (q (w 0x101418686430f12 0x247c06283c50e52 0x45c2e180e313c2 0x22ec62385c5050a) (w 0x20c05b81af1c9a 0x10c00284af00da 0x1243d185a3014e 0x2e12036c0bb0ffe)) (q (w 0x1b402a80b7035e 0x1e8c3ff80a70092 0xaa2024c7170176 0x2ec024803b0f42) (w 0x302024c03b105e 0x15602480090ada 0x180c2de8015032d 0x1cec2a08c9f11ca)))) (q (q (q (w 0x43cb87990ef2 0x563d18621000a 0x684140833d0569 0x1d4020807f018a) (w 0x4bc0028c8b060e 0x188434e80490076 0x166c3378cb90ba2 0xeba036c0010f46)) (q (w 0x214c3fe88630082 0xa441aa8c2500da 0x131c00a82f317be 0x166c2e884ef096e) (w 0x1a743d180050092 0xec097829700aa 0x560248e3f0002 0x10c00a80fd14f5))) (q (q (w 0xa1c355898c802b 0x25e4481893b079a 0x1e0c10c87ff1092 0x545ef80d3099e) (w 0x1e8c02487dd000a 0x182020c8ad0002 0x6940da8415082e 0x16841b18c430862)) (q (w 0x17141ea8105131a 0x15604389791092 0x15434880270115 0xc843ff80ad0f46) (w 0x140248729078a 0x14f40c08b02804f 0x26f40458467080a 0x2b40438beb1692)))))))) (q (q (q (q (q (q (q (w 0x230419087ff004e 0x2dc04383c50e52 0x543d1804114f6 0x9e02487dd000a) (w 0x1447385711149 0x9c02487dd002a 0xf3400888f08083 0x8642b888e9101a)) (q (w 0x1f7400280150f06 0x166c31080010092 0x22b43d180270ba2 0x174427784b7098e) (w 0x10400080270f46 0x8c3ba88a28023 0x54020801114f6 0x9c02487dd000a))) (q (q (w 0x401d812f1282 0x5635a873c8023 0x196c59d836d0129 0x8e3d180050582) (w 0x242b680c111dd 0x322c04a40278092 0x146fe80ad188e 0x1063d181af0b46)) (q (w 0x85c08781430401 0x1f9c09380250922 0xa7c1b480970142 0xfbc1b28d4d0b16) (w 0x170c1d485c51022 0x1400487050ada 0x5742d18c9f0fba 0x443d18027035e)))) (q (q (q (w 0x1043ff80bf0092 0x1401381af02ba 0x44000803b025e 0x45402487dd0f46) (w 0x16f424b81fe804b 0x1e1439d85410c06 0x9e00280010f46 0x168c6a6842b1c99)) (q (w 0x14013807680ab 0x23bc0248e3e804f 0x942e884ef00aa 0x39400080110f46) (w 0x12bc25b8055004e 0x1744277862106ca 0x1243ee803b025e 0x1e8c00885a30806))) (q (q (w 0x4601280010d3a 0x1f74008865114f5 0x4602180050092 0x23c0b180930861) (w 0x168c0d8854f0aa6 0xec008882e804b 0x2f7c39083c68023 0x444a0800512ee)) (q (w 0x46000803b025e 0x29ec013c7f10001 0x1946e389de8077 0x1a743d1876711de) (w 0x10e00884bd0002 0x13e40fd807d02d9 0x1e643cd873b0ee6 0x12f40008427025e))))) (q (q (q (q (w 0x22418f40498022 0x141ec834100ab 0x23dc326814680c3 0x24c4067892880db) (w 0x1d432687e080eb 0x18416e806d001e 0xf140328bdf1a66 0x17143608005067e)) (q (w 0x4434e84bd09de 0x4021866f0f46 0x10e0028046801f 0x29ec18a8579120d) (w 0x2bac007804305ba 0x44000869d0f46 0x1e8c575800c801f 0x434e84270022))) (q (q (w 0x4bc0078940801b 0x42007c001084e 0xc7c3de403d807a 0x12c13d807100d6) (w 0x1401e885705e6 0x7ac0248427025e 0x2f7c346842d0aa6 0x4c15584fb10d2)) (q (w 0x168c27785dd0b9a 0x1d343fe869d15d6 0x12f43d1866f001a 0xbca01ec0010022) (w 0x16c4620879d0096 0x941dc82ab0b22 0x4bc00282990026 0x173434e8aeb084e)))) (q (q (q (w 0x1d342d184ef0bba 0x12f43d180010cde 0x1f3a009c00d0022 0x7942a9878b02ee) (w 0x74029805b03c6 0x4bc01e80130032 0x173434e8aeb084e 0x1d342d184ef0bba)) (q (w 0x12f43d18001001a 0x36c3ff40138022 0x1e8c4bb874d0026 0x3c0068011097a) (w 0x4213812f1282 0x4425e803a801b 0x247c006c00d02ca 0x250438d8042801f))) (q (q (w 0x25dc0078001025e 0x34004400f884e 0x3c1d4871b0027 0x109c097894112ee) (w 0x6bc09280050002 0x3401f876711de 0x3e3d18011084e 0x1436f83690db1)) (q (w 0x327c0068427025e 0x1e8c2cd815d0122 0x76008800f0002 0x9614580a1053d) (w 0x327c21481890dbd 0x19bc05080b3053a 0x166c00080910d52 0x1f24008800f0f46)))))) (q (q (q (q (q (w 0x940ae82b3003a 0x1e8c2cd81af0aea 0x2f7c1ce801d801e 0x109c09789410ffe) (w 0x42012c6d70002 0x243201dc7a3021a 0x1b941398859027e 0x27c4088c1f0cd2)) (q (w 0x2d4c2d682fd0e9a 0x10bc32b81db0fee 0x2e240f5843506ba 0x433784bf0162) (w 0x166c012803b0022 0x214a01ec00f0f46 0x1ffa01fc1131026 0x9cc531803f0206))) (q (q (w 0x307c33486e51972 0x7ac01d803d1012 0x76c2178b890cae 0x4bc2d680b10fee) (w 0xbf43a6809f084e 0x442cd8025097e 0x4007866f0f46 0x1d441ed830a807b)) (q (w 0xbf43a6809f0122 0x32ec65c80af097e 0x19bc3d180110b36 0x208a01fc001001e) (w 0x2b944068c1b019e 0x298c01f801f0032 0x1e8c00280130d76 0x94000800f0cde)))) (q (q (q (w 0x4bc4a08bdf007a 0x963ff8001084e 0x2f7c01e80d304c9 0x109c0978941004a) (w 0xf45ef86e70002 0x7601d801c804b 0x1d44017825b0329 0x74364402f8ef6)) (q (w 0xcfc1d4401d97be 0x3c34780110002 0xf60028bdf0c4e 0x19b201fc0f11159) (w 0x1fc31989311aa6 0x4bc3248c1f09f6 0x229c0488bdf084e 0x166c00e81ef1252))) (q (q (w 0x1400780010cde 0x1ea021c7a30022 0x76c048802502ae 0x4007866f0022) (w 0x32e403f40478f46 0xfc0238c1f0086 0x35a40d281b50aa2 0x8c0ed856301d6)) (q (w 0x109c0978005015a 0x74012866f001a 0x166c000809117be 0xf4008800f0f46) (w 0x32543e8403d8dae 0x109c0978005030e 0x32ec65c8091003a 0x19bc3d180110b36))))) (q (q (q (q (w 0x672021c001001e 0x325431981210aa6 0x1f8c1148221044a 0x7ac0218c1f0dca) (w 0x2e24261865b06da 0x29c6348a7d05fa 0x24401e84bf02be 0x442cd8427025e)) (q (w 0x4007866f0f46 0x714411403d804a 0x2b9456e8d130cda 0x6c00f8059100a) (w 0x19bc3d18011007a 0x740128001001e 0x28cc476401b97be 0x354c05c401f86a6))) (q (q (w 0x1fc29986330a3a 0x5460f86490c62 0x6d42a88923008e 0x2f46b48043034a) (w 0x189c011856301d6 0x2b40ed88190122 0x25544548a3311d6 0x2f7c00f801b025e)) (q (w 0x109c00680df003a 0x442cd8025000a 0x1e8c000800f0cde 0xdb409a8246802b) (w 0x31a453e8169181a 0x23ac0568015097e 0x2f7c00f801b1466 0x4bc3d1802501be)))) (q (q (q (w 0x560088001084e 0x3743ff401b94f6 0x104477401b8036 0x4bc00987670036) (w 0x109c0068015002e 0x2f7c000800f0022 0x3c01d86d6801f 0x109c0068015002e)) (q (w 0x12bc3bf400f8022 0x3c4bc89730e9a 0x25040068015000a 0x360008427025e) (w 0x39a4115400f905e 0xdf439240139c72 0xf6471c81270026 0x13c06140139cd2))) (q (q (w 0xf141a0831f062e 0x4c0074015867e 0x38e400a40138ffe 0xf641df800f0056) (w 0x1400880010752 0x4e00987ff17be 0x128a00ac4af00b9 0x14277844d0bba)) (q (w 0x400882d70d3a 0x2043c1401b8f46 0x37c0028a63061a 0x1b5c5ef82d7115a) (w 0xb4477401d8026 0x1b0c0398e4c803f 0x440d782b30966 0x203a011c7a30b46))))))) (q (q (q (q (q (q (w 0x10e43e885b3043e 0x7ac2c8801b0bba 0x46401186c5089a 0x6bc6b582d70566) (w 0xccc00e85a3003e 0x4433787a317be 0x3c000869d0026 0xbc01b401b8012)) (q (w 0xa342c180630e6a 0x440008cbb050e 0x7e3d18d6b001a 0x13d427d81d90169) (w 0x3441780110002 0x20bc68d89768047 0x7400d800d01ae 0xe7a012cbdf0342))) (q (q (w 0x8c1c380690066 0x4400084fb0a3a 0x43dc87b10dda 0xe044bb4023808a) (w 0x1b0c64e80228067 0x130425980010d3a 0x6bc00980250022 0x7400d876711de)) (q (w 0x37ec61d40238f46 0x4400088451316 0xee0c28100806f 0x6f469282410682) (w 0xa540d780371c36 0x4c16b8a63061a 0x2f7c00d87a3003a 0x9aa01bc0110982)))) (q (q (q (w 0x37cc18481290076 0x1e7c0198037175e 0x12cc34e83330e76 0xc3414a80450982) (w 0x401182d714c6 0x6c3b388ef0022 0x6bc0128c9f17be 0x8c00e876711de)) (q (w 0x69a007c00f0f46 0x3e007801b004e 0x23bc695801b034d 0x1e8c00e800f0ece) (w 0xd040ba8056801f 0x2600780088037 0x1dfa007c6810715 0x1400b8a7b1cd2))) (q (q (w 0x1a00bc6c10022 0x18c17a809b0a86 0x146b28dff0aae 0x10640fc40078f46) (w 0x24340a584fb0792 0x44000866f001a 0x2f7c01f8a62803b 0x1540c140238012)) (q (w 0x1b4433388ad04e2 0x247348bdf000a 0x352418f80e6804b 0x1fa013c07102ce) (w 0x208a019c00502fe 0x6441881491656 0xfc40138b650066 0x32ec00b87bf0666))))) (q (q (q (q (w 0x44734877f01f6 0x684000866f0026 0x8c01285c517be 0x664568009000a) (w 0x22b413883f10035 0x642228c6d05f2 0x140118bdf01be 0x6600080130022)) (q (w 0x3104268816716cd 0x1fc2e985c7196e 0x86c37480ab0ed6 0x32ec00c853f0c0e) (w 0x5c01186a90f7e 0x3ec3608333001a 0x240028e690efe 0x19bc3d180130022))) (q (q (w 0x10e439d40178002 0x1e640b08ad90606 0x1d0417a8931012e 0x1b44494869b0292) (w 0x17142e9812d1c92 0x6bc1598c9f000e 0x1b0419986c914f6 0x14734877f01f6)) (q (w 0x19bc3d180110012 0x2f7c00980170002 0x125400f82f6800f 0xbc3ca87cf1bf2) (w 0x1efc65d86a9000a 0x174c000866f0022 0xccc53d87a30b8e 0x4c00b80510d82)))) (q (q (q (w 0x24734877f01f6 0x1e8c0028bdf005a 0x25c08d4019800e 0x23fc7268d4d1bc2) (w 0x6e3d180fb000a 0x23dc596814911e1 0x7e0088001070e 0x7c27d87d900f1)) (q (w 0x1ecc40787351ad6 0x1ae40178759093a 0x641b2801b0f7e 0x5c02880071976) (w 0x433780130022 0x24734877f01f6 0x1e8c0028bdf005a 0x1c0e18a7a800f))) (q (q (w 0x1dfc07d801700a2 0x240028e69005a 0x4400087a317be 0x1e006882f0026) (w 0x2f7c4bb871b0751 0xd3400280070012 0x2606f85e3000f 0x1ffa003c0071281)) (q (w 0x2004c0090bae 0x1a009c011145e 0x156a003c009006a 0x1f9c31481bf0346) (w 0x26429486030efa 0x18ac48984fb0742 0x3448d890d0986 0x57c25a81bb0146)))))) (q (q (q (q (q (w 0x433787a3000e 0xbbc48f40098022 0xc0834017800e 0x14ac09a80390016) (w 0x12bc3b4874b05fa 0x1b4439d87330e8e 0x142e285c70fd6 0x1c26184b50f46)) (q (w 0x72001c0110002 0x1340d281b511ca 0x3400183fd1bfe 0x38c16a88110f46) (w 0x130c07d80a501d2 0x1445d87c714f6 0x2e008800702be 0x12bc60f8cd91c91))) (q (q (w 0x34345b3803109fe 0x426184b507f6 0x66008800702be 0x2c1fe853f0445) (w 0x29ec26180190006 0xb5440887a3001a 0x57c05280e901c6 0x4445d87c701f6)) (q (w 0x22001c005000e 0xc5a2891b0386 0x204419888bb0f8e 0x4400087a3014a) (w 0x1436b8017000e 0x18440b940038ffe 0x13ec06580710c1a 0x162438681110a66)))) (q (q (q (w 0x204c3c18159137a 0x57c42480050572 0x21d43d1866f02d2 0xbbc16a893b061a) (w 0x2600380010022 0x23042d181af0191 0x21d40af80a50012 0x1c00682ef1092)) (q (w 0x22ea004c0110f46 0x2e0048007007e 0xa7c41587eb14f5 0x29405184b51c9a) (w 0x168c02881af02be 0x1e8c45d87c7052e 0x140088001000e 0x26004800b0ffe))) (q (q (w 0xc00487ab1af1 0x20bc36b80070002 0x16ac45d4003801a 0x2f7c0338007000a) (w 0x193445d40098006 0xbbc4de400b800e 0x5439e4017800e 0xefc0a7856b0026)) (q (w 0xbbc4c688bb08f6 0x1c002801706f6 0x19c00580110002 0x2c35d88ba8017) (w 0x1c00280670012 0x20bc4a08bdf0006 0xba40374003801a 0xa002c001000e))))) (q (q (q (q (w 0x25dc001c005069a 0x261778006800b 0xc4bb800f1159 0x841dd8cb08017) (w 0x20cc231841f0052 0x440008d1b06e2 0x11e408e400f8ff6 0x4438d80f314ae)) (q (w 0x4e00080030f6e 0x2c00982ef001d 0x1c4bb87fb0d02 0x2e001876711de) (w 0x1d9c47788bb000d 0x1ffc6778958801f 0x44002802b0702 0x1edc3b388ef000e))) (q (q (w 0x2f7c00580030002 0x1a0c35f805e8023 0xa5470d8677094a 0xc3db800708ea) (w 0x1c45d86810002 0x6a2003c00903aa 0x24003800f08ea 0x2c0ea876711de)) (q (w 0x1edc340802b0022 0x2f7c00280010006 0x40098a7a8003 0x4400281650d02) (w 0x1594006882f17be 0x6ae 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h58 h64 h66 h73 h81 h82 h92 h113 h116 h122 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3897,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1046 u5 5),Z2033,Z2807⟩,⟨⟨(R u71 Z363 71),Z3964,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1227,Z2267,(R u121 Z3029 121)⟩,⟨⟨Z609,Z4031,Z609,Z609⟩,Z1562,Z2394,Z3263⟩,⟨⟨Z796,Z4106,Z796,Z796⟩,Z1773,(R (R Z2643 u113 113) u116 116),Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3914,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1137 7),(R u121 Z2096 121),Z2850⟩,⟨⟨Z450,Z3980,Z450,Z450⟩,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R u101 Z2307 101),(R u57 Z3111 57)⟩,⟨⟨(R Z699 u94 94),(R Z4049 u27 27),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1591,Z2444,Z3306⟩,⟨⟨Z866,Z4131,Z866,Z866⟩,(R (R Z1844 u44 44) u164 164),Z2661,Z3611⟩⟩,⟨⟨⟨Z187,Z3931,Z187,Z187⟩,Z1182,(R Z2168 u122 122),(R Z2908 u116 116)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3997,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R Z1473 u157 157),Z2343,Z3158⟩,⟨⟨(R u71 Z742 71),Z4066,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1653 u92 92) u94 94),(R u57 Z2493 57),Z3328⟩,⟨⟨Z921,Z4147,Z921,Z921⟩,(R u101 Z1899 101),(R u101 Z2736 101),Z3689⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3947,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1205,Z2251,(R u121 Z2937 121)⟩,⟨⟨Z557,Z4014,Z557,Z557⟩,(R u30 Z1512 30),Z2369,Z3231⟩,⟨⟨Z773,Z4085,Z773,Z773⟩,Z1725,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3430⟩,⟨⟨(R Z993 u148 148),Z4163,(R Z993 u148 148),(R Z993 u148 148)⟩,Z1958,Z2772,Z3769⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3901,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R (R Z1072 u69 69) u81 81),Z2056,Z2813⟩,⟨⟨(R u71 Z368 71),Z3968,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1244 57),Z2271,(R u121 Z3039 121)⟩,⟨⟨Z628,(R Z4035 u27 27),Z628,Z628⟩,(R Z1574 u27 27),Z2409,Z3294⟩,⟨⟨Z800,Z4110,Z800,Z800⟩,Z1799,Z2649,Z3545⟩⟩,⟨⟨⟨Z141,Z3919,Z141,Z141⟩,(R u7 Z1146 7),Z2126,Z2862⟩,⟨⟨Z454,Z3984,Z454,Z454⟩,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R u101 Z2316 101),(R u57 Z3118 57)⟩,⟨⟨Z705,Z4053,Z705,Z705⟩,Z1597,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3310⟩,⟨⟨Z876,Z4135,Z876,Z876⟩,(R Z1865 u116 116),Z2665,Z3635⟩⟩,⟨⟨⟨Z247,Z3935,Z247,Z247⟩,Z1189,(R (R Z2193 u44 44) u171 171),(R u57 Z2919 57)⟩,⟨⟨Z497,Z4001,Z497,Z497⟩,(R Z1497 u94 94),Z2347,Z3198⟩,⟨⟨(R u71 Z749 71),Z4071,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1657 u92 92),Z2511,Z3359⟩,⟨⟨Z948,Z4151,Z948,Z948⟩,(R u37 Z1907 37),Z2755,Z3703⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3952,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1212,Z2255,(R u121 Z2944 121)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4018,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u30 Z1516 30),Z2373,(R (R Z3235 u64 64) u191 191)⟩,⟨⟨Z777,Z4089,Z777,Z777⟩,Z1729,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3446⟩,⟨⟨Z1002,Z4167,Z1002,Z1002⟩,(R u37 (R u7 Z1974 7) 37),Z2781,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3905 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u30 Z1094 30),Z2064,Z2824⟩,⟨⟨(R u1 Z392 1),Z3972,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1265 121),Z2276,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨Z652,(R Z4041 u27 27),Z652,Z652⟩,Z1582,Z2420,Z3298⟩,⟨⟨Z804,Z4115,Z804,Z804⟩,Z1818,Z2653,Z3551⟩⟩,⟨⟨⟨Z159,Z3923,Z159,Z159⟩,(R u71 Z1161 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z459,Z3989,Z459,Z459⟩,(R Z1388 u92 92),Z2330,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z716 7),Z4057,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1605,Z2473,Z3317⟩,⟨⟨Z880,Z4139,Z880,Z880⟩,(R Z1870 u116 116),(R u37 Z2703 37),Z3645⟩⟩,⟨⟨⟨Z293,Z3939,Z293,Z293⟩,Z1195,Z2205,(R u57 Z2923 57)⟩,⟨⟨(R Z519 u27 27),Z4005,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u30 Z1504 30),Z2354,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z759,Z4075,Z759,Z759⟩,(R u37 (R u1 Z1672 1) 37),Z2551,Z3384⟩,⟨⟨(R Z966 u81 81),Z4155,(R Z966 u81 81),(R Z966 u81 81)⟩,(R u37 Z1911 37),Z2764,Z3746⟩⟩,⟨⟨⟨Z334,Z3956,Z334,Z334⟩,Z1219,Z2259,(R u57 Z3001 57)⟩,⟨⟨Z579,Z4022,Z579,Z579⟩,(R u30 Z1520 30),Z2377,Z3246⟩,⟨⟨Z782,Z4094,Z782,Z782⟩,Z1735,Z2610,Z3472⟩,⟨(R (R Z1021 u92 92) u116 116),(R u101 (R u71 Z2000 71) 101),Z2792,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3909,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1123 u82 82) u94 94),(R u57 Z2076 57),Z2837⟩,⟨⟨Z441,Z3976,Z441,Z441⟩,(R u30 Z1293 30),(R u37 Z2290 37),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨(R u30 Z671 30),(R Z4045 u27 27),(R u30 Z671 30),(R u30 Z671 30)⟩,Z1586,Z2434,Z3302⟩,⟨⟨(R u1 Z821 1),Z4124,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1831,Z2657,Z3602⟩⟩,⟨⟨⟨Z164,Z3927,Z164,Z164⟩,(R u71 Z1171 71),Z2156,Z2895⟩,⟨⟨Z482,Z3993,Z482,Z482⟩,(R Z1392 u92 92),Z2336,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z733 71),Z4061,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u30 Z1620 30),Z2485,Z3322⟩,⟨⟨Z887,Z4143,Z887,Z887⟩,(R u101 Z1890 101),(R u37 Z2716 37),Z3665⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z3943 u27 27),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1200,Z2220,(R u57 Z2927 57)⟩,⟨⟨(R Z540 u73 73),Z4010,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u30 Z1508 30),Z2362,Z3226⟩,⟨⟨Z768,Z4080,Z768,Z768⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u58 58) u178 178),Z3390⟩,⟨⟨Z980,Z4159,Z980,Z980⟩,(R u101 Z1937 101),Z2768,Z3756⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3960,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1223,Z2263,(R u57 Z3013 57)⟩,⟨⟨(R Z595 u92 92),Z4027,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1553,Z2385,Z3259⟩,⟨⟨Z790,Z4099,Z790,Z790⟩,Z1755,(R Z2618 u179 179),Z3491⟩,⟨Z1028,Z2025,Z2797,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3898,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1049 u5 5),Z2034,Z2808⟩,⟨⟨(R u71 Z364 71),Z3965,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1228,Z2268,(R u121 Z3036 121)⟩,⟨⟨(R Z620 u5 5),Z4032,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1563,Z2401,Z3291⟩,⟨⟨Z797,Z4107,Z797,Z797⟩,Z1787,(R (R Z2644 u113 113) u116 116),Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3915,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1139 7),(R u121 Z2102 121),Z2855⟩,⟨⟨Z451,Z3981,Z451,Z451⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u101 Z2310 101),(R u57 Z3112 57)⟩,⟨⟨(R Z701 u94 94),Z4050,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1592,Z2450,Z3307⟩,⟨⟨Z868,Z4132,Z868,Z868⟩,Z1846,Z2662,Z3613⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3932,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1183,(R Z2169 u122 122),Z2909⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3998,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R Z1494 u94 94),Z2344,(R u30 Z3178 30)⟩,⟨⟨(R u71 Z745 71),Z4067,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1654 u92 92) u94 94),(R u57 Z2497 57),Z3351⟩,⟨⟨Z924,Z4148,Z924,Z924⟩,(R u101 Z1901 101),(R u101 Z2742 101),Z3690⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3948,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1206,Z2252,(R u121 Z2938 121)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4015,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u30 Z1513 30),Z2370,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z774,Z4086,Z774,Z774⟩,Z1726,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3441⟩,⟨⟨(R (R Z994 u28 28) u148 148),Z4164,(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩,(R u37 (R u7 Z1962 7) 37),Z2776,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3902,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1076,Z2058,Z2815⟩,⟨⟨(R u71 Z370 71),Z3969,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1245 57),Z2272,(R u121 Z3040 121)⟩,⟨⟨Z635,(R Z4037 u27 27),Z635,Z635⟩,(R Z1578 u27 27),Z2411,Z3295⟩,⟨⟨Z801,Z4111,Z801,Z801⟩,Z1813,Z2650,Z3546⟩⟩,⟨⟨⟨Z155,Z3920,Z155,Z155⟩,(R u7 Z1148 7),Z2135,Z2863⟩,⟨⟨Z455,Z3985,Z455,Z455⟩,Z1384,(R u101 Z2317 101),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z710 7),Z4054,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1598,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3311⟩,⟨⟨Z877,Z4136,Z877,Z877⟩,(R Z1867 u116 116),Z2666,Z3639⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3936,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1191,(R (R Z2194 u44 44) u171 171),(R u57 Z2920 57)⟩,⟨⟨Z500,Z4002,Z500,Z500⟩,(R u30 Z1501 30),Z2348,(R Z3205 u122 122)⟩,⟨⟨(R u71 Z751 71),Z4072,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1658 u92 92) u94 94),Z2541,Z3372⟩,⟨⟨Z952,Z4152,Z952,Z952⟩,(R u37 Z1908 37),Z2757,Z3742⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3953,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1213,Z2256,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z574,Z4019,Z574,Z574⟩,(R u30 Z1517 30),Z2374,(R (R Z3236 u64 64) u191 191)⟩,⟨⟨Z778,Z4090,Z778,Z778⟩,Z1730,Z2594,Z3449⟩,⟨(R (R Z1017 u82 82) u92 92),(R u101 (R u71 Z1988 71) 101),Z2784,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3906 u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1099 u150 150),(R u57 Z2067 57),Z2829⟩,⟨⟨(R u1 Z395 1),Z3973,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u121 Z1268 121),(R u37 Z2278 37),(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨Z653,(R Z4042 u27 27),Z653,Z653⟩,Z1583,Z2427,Z3299⟩,⟨⟨Z806,Z4116,Z806,Z806⟩,Z1819,Z2654,Z3598⟩⟩,⟨⟨⟨Z161,Z3924,Z161,Z161⟩,(R u71 Z1163 71),(R (R Z2142 u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z460,Z3990,Z460,Z460⟩,(R Z1389 u92 92),Z2332,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z722 7),Z4058,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1606,Z2482,Z3318⟩,⟨⟨Z882,Z4140,Z882,Z882⟩,(R u37 Z1875 37),(R u37 Z2706 37),Z3651⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3940,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1197,Z2217,(R u57 Z2924 57)⟩,⟨⟨Z525,Z4006,Z525,Z525⟩,(R u30 Z1505 30),Z2358,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z762,Z4076,Z762,Z762⟩,(R u37 (R u1 Z1677 1) 37),Z2560,Z3385⟩,⟨⟨(R Z969 u81 81),Z4156,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u37 Z1912 37),Z2765,Z3752⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3957,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1220,Z2260,(R u57 Z3002 57)⟩,⟨⟨Z581,Z4023,Z581,Z581⟩,(R u30 Z1521 30),Z2379,Z3247⟩,⟨⟨Z785,Z4095,Z785,Z785⟩,Z1737,Z2613,Z3473⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z2011,Z2793,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3910,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1126 u94 94),(R u57 Z2080 57),Z2839⟩,⟨⟨Z443,Z3977,Z443,Z443⟩,(R u30 Z1294 30),(R u37 Z2291 37),Z3105⟩,⟨⟨(R Z674 u142 142),(R Z4046 u27 27),(R Z674 u142 142),(R Z674 u142 142)⟩,Z1588,Z2435,Z3303⟩,⟨⟨(R u1 Z823 1),Z4125,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1839 u44 44) u164 164),Z2658,Z3603⟩⟩,⟨⟨⟨Z184,Z3928,Z184,Z184⟩,(R u71 Z1172 71),(R Z2164 u122 122),Z2900⟩,⟨⟨Z485,Z3994,Z485,Z485⟩,Z1393,Z2340,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z736 71),Z4063,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2486,Z3324⟩,⟨⟨Z889,Z4144,Z889,Z889⟩,(R u101 Z1891 101),(R u37 Z2719 37),Z3666⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3944,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1201,Z2221,(R u57 Z2928 57)⟩,⟨⟨(R Z541 u73 73),Z4011,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u30 Z1509 30),Z2365,Z3227⟩,⟨⟨Z769,Z4082,Z769,Z769⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2566 u58 58) u178 178),Z3424⟩,⟨⟨Z982,Z4160,Z982,Z982⟩,(R u101 Z1938 101),Z2769,Z3757⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3961,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1224,Z2264,(R u121 Z3026 121)⟩,⟨⟨(R Z596 u92 92),Z4028,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1555,Z2388,Z3260⟩,⟨⟨Z791,Z4100,Z791,Z791⟩,(R Z1760 u66 66),(R Z2619 u179 179),Z3500⟩,⟨Z1032,Z2028,Z2799,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3899,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1051,Z2054,Z2810⟩,⟨⟨(R u71 Z365 71),Z3966,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1235,Z2269,(R u121 Z3037 121)⟩,⟨⟨(R Z621 u5 5),Z4033,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1568,Z2404,Z3292⟩,⟨⟨Z798,Z4108,Z798,Z798⟩,Z1788,(R Z2646 u113 113),Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3916,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1143 7),(R Z2112 u73 73),Z2856⟩,⟨⟨Z452,(R Z3982 u27 27),Z452,Z452⟩,(R (R (R Z1338 u82 82) u92 92) u122 122),(R u101 Z2311 101),(R u57 Z3116 57)⟩,⟨⟨(R Z702 u94 94),Z4051,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1594,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3308⟩,⟨⟨Z873,Z4133,Z873,Z873⟩,Z1848,Z2663,Z3632⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3933,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1186,Z2170,(R Z2910 u116 116)⟩,⟨⟨Z493,Z3999,Z493,Z493⟩,(R Z1495 u94 94),Z2345,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z746 71),Z4068,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1655 u92 92) u94 94),(R u57 Z2499 57),Z3352⟩,⟨⟨(R Z938 u27 27),Z4149,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u101 (R Z1904 u69 69) 101),Z2753,Z3691⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3950,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1209,Z2253,(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4016,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u30 Z1514 30),Z2371,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨Z775,Z4087,Z775,Z775⟩,Z1727,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3443⟩,⟨⟨(R (R Z995 u28 28) u148 148),Z4165,(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩,(R u37 (R u7 Z1971 7) 37),Z2777,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3903,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u30 Z1087 30),Z2059,Z2817⟩,⟨⟨Z386,Z3970,Z386,Z386⟩,(R u57 Z1253 57),Z2274,(R u121 Z3041 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z4038 u27 27),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1580,Z2414,Z3296⟩,⟨⟨Z802,Z4112,Z802,Z802⟩,Z1814,Z2651,Z3547⟩⟩,⟨⟨⟨Z156,Z3921,Z156,Z156⟩,(R u7 Z1149 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2869⟩,⟨⟨Z456,Z3986,Z456,Z456⟩,Z1385,Z2325,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z713 7),Z4055,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1600,Z2464,Z3314⟩,⟨⟨Z878,Z4137,Z878,Z878⟩,(R Z1868 u116 116),Z2667,Z3641⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3937,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1193,(R (R Z2195 u44 44) u171 171),(R u57 Z2921 57)⟩,⟨⟨Z506,Z4003,Z506,Z506⟩,(R u30 Z1502 30),Z2351,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z754,Z4073,Z754,Z754⟩,Z1659,Z2547,Z3380⟩,⟨⟨Z961,Z4153,Z961,Z961⟩,(R u37 Z1909 37),Z2758,Z3743⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3954,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1215,Z2257,Z2999⟩,⟨⟨Z576,Z4020,Z576,Z576⟩,(R u30 Z1518 30),Z2375,Z3239⟩,⟨⟨Z779,Z4091,Z779,Z779⟩,Z1732,Z2606,Z3469⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R u101 (R u71 Z1997 71) 101),Z2788,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3907,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1105,(R u57 Z2070 57),Z2832⟩,⟨⟨(R u1 Z398 1),Z3974,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1274 121),(R u37 Z2281 37),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R u30 Z664 30),(R Z4043 u27 27),(R u30 Z664 30),(R u30 Z664 30)⟩,Z1584,Z2430,Z3300⟩,⟨⟨(R u1 Z814 1),Z4118,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1822,Z2655,Z3599⟩⟩,⟨⟨⟨Z162,Z3925,Z162,Z162⟩,(R u71 Z1165 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z478,Z3991,Z478,Z478⟩,(R Z1390 u92 92),Z2333,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z723 7),Z4059,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u30 Z1608 30),Z2483,Z3319⟩,⟨⟨Z884,Z4141,Z884,Z884⟩,(R u37 Z1885 37),(R u37 Z2712 37),Z3661⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3941,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1198,Z2218,(R u57 Z2925 57)⟩,⟨⟨Z529,Z4008,Z529,Z529⟩,(R u30 Z1506 30),Z2359,Z3211⟩,⟨⟨Z764,Z4077,Z764,Z764⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u58 58) u178 178),Z3386⟩,⟨⟨Z970,Z4157,Z970,Z970⟩,(R u37 Z1913 37),Z2766,Z3753⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3958,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1221,Z2261,(R u57 Z3010 57)⟩,⟨⟨(R Z593 u92 92),Z4025,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u30 Z1524 30),Z2382,Z3253⟩,⟨⟨Z787,Z4096,Z787,Z787⟩,Z1749,(R Z2615 u179 179),Z3475⟩,⟨Z1023,Z2022,Z2794,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3912,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1128 u82 82) u94 94),Z2086,Z2841⟩,⟨⟨Z444,Z3978,Z444,Z444⟩,(R u30 Z1305 30),(R Z2299 u173 173),(R u57 Z3106 57)⟩,⟨⟨Z680,(R Z4047 u27 27),Z680,Z680⟩,Z1589,Z2437,Z3304⟩,⟨⟨(R Z833 u145 145),Z4128,(R Z833 u145 145),(R Z833 u145 145)⟩,(R (R Z1842 u44 44) u164 164),Z2659,Z3604⟩⟩,⟨⟨⟨Z185,Z3929,Z185,Z185⟩,(R u71 Z1174 71),(R Z2166 u122 122),(R Z2906 u116 116)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3995,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1447,Z2341,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z739 71),Z4064,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1641,Z2487,Z3325⟩,⟨⟨Z917,Z4145,Z917,Z917⟩,(R u101 Z1892 101),(R Z2722 u181 181),Z3668⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3945,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1202,Z2222,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R Z545 u73 73),Z4012,(R Z545 u73 73),(R Z545 u73 73)⟩,(R u30 Z1510 30),Z2367,Z3229⟩,⟨⟨Z770,Z4083,Z770,Z770⟩,Z1712,(R (R Z2567 u58 58) u178 178),Z3425⟩,⟨⟨Z989,Z4161,Z989,Z989⟩,(R u101 Z1939 101),Z2770,Z3765⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3962,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1225,Z2265,(R u121 Z3027 121)⟩,⟨⟨(R Z597 u92 92),Z4029,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1556,Z2389,Z3261⟩,⟨⟨Z794,Z4102,Z794,Z794⟩,(R Z1761 u66 66),(R (R Z2641 u113 113) u116 116),Z3501⟩,⟨Z1041,Z2029,Z2802,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1058,Z2055,Z2811⟩,⟨⟨(R u71 Z366 71),Z3967,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1242 57),Z2270,(R u121 Z3038 121)⟩,⟨⟨(R Z625 u5 5),(R Z4034 u27 27),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1569,Z2408,Z3293⟩,⟨⟨Z799,Z4109,Z799,Z799⟩,Z1791,Z2648,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3918,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1145 7),Z2117,Z2859⟩,⟨⟨Z453,Z3983,Z453,Z453⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),(R u101 Z2313 101),(R u57 Z3117 57)⟩,⟨⟨(R Z704 u94 94),Z4052,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1595,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3309⟩,⟨⟨Z875,Z4134,Z875,Z875⟩,Z1853,Z2664,Z3633⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3934,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1187,(R (R Z2191 u44 44) u171 171),(R Z2911 u116 116)⟩,⟨⟨Z494,(R Z4000 u27 27),Z494,Z494⟩,(R Z1496 u94 94),Z2346,Z3192⟩,⟨⟨(R u71 Z748 71),Z4070,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1656 u94 94),(R u57 Z2503 57),Z3353⟩,⟨⟨(R Z943 u27 27),Z4150,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u37 Z1906 37),Z2754,Z3696⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3951,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1210,Z2254,(R u121 Z2941 121)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4017 u27 27),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u30 Z1515 30),Z2372,(R (R Z3234 u64 64) u191 191)⟩,⟨⟨Z776,Z4088,Z776,Z776⟩,Z1728,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3445⟩,⟨⟨(R (R Z996 u28 28) u148 148),Z4166,(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,(R u37 (R u7 Z1973 7) 37),Z2778,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3904,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u30 Z1091 30),Z2060,Z2821⟩,⟨⟨(R u1 Z389 1),Z3971,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1254 57),Z2275,Z3052⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z4039 u27 27),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1581,Z2418,Z3297⟩,⟨⟨Z803,Z4113,Z803,Z803⟩,Z1817,Z2652,Z3550⟩⟩,⟨⟨⟨Z158,Z3922,Z158,Z158⟩,(R u71 Z1158 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2875⟩,⟨⟨Z458,Z3987,Z458,Z458⟩,Z1387,Z2329,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z714 7),Z4056,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1603,Z2465,Z3315⟩,⟨⟨Z879,Z4138,Z879,Z879⟩,(R Z1869 u116 116),Z2700,Z3644⟩⟩,⟨⟨⟨Z287,Z3938,Z287,Z287⟩,Z1194,Z2198,(R u57 Z2922 57)⟩,⟨⟨(R Z514 u27 27),Z4004,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u30 Z1503 30),Z2353,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z758,Z4074,Z758,Z758⟩,(R u37 (R u1 Z1666 1) 37),Z2548,Z3382⟩,⟨⟨(R Z964 u81 81),Z4154,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u37 Z1910 37),Z2760,Z3745⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3955,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1217,Z2258,(R u57 Z3000 57)⟩,⟨⟨Z577,Z4021,Z577,Z577⟩,(R u30 Z1519 30),Z2376,Z3245⟩,⟨⟨Z780,Z4092,Z780,Z780⟩,Z1734,Z2607,Z3471⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R u101 (R u71 Z1999 71) 101),Z2790,Z3821⟩⟩⟩,⟨⟨⟨⟨Z88,Z3908,Z88,Z88⟩,Z1118,(R u57 Z2074 57),Z2833⟩,⟨⟨Z440,Z3975,Z440,Z440⟩,Z1288,(R u37 Z2285 37),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨(R u30 Z668 30),(R Z4044 u27 27),(R u30 Z668 30),(R u30 Z668 30)⟩,Z1585,Z2432,Z3301⟩,⟨⟨(R u1 Z817 1),Z4120,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1825,Z2656,Z3601⟩⟩,⟨⟨⟨Z163,Z3926,Z163,Z163⟩,(R u71 Z1167 71),Z2154,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z479,Z3992,Z479,Z479⟩,(R Z1391 u92 92),Z2335,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z725 7),Z4060,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1609 30),Z2484,Z3321⟩,⟨⟨Z885,Z4142,Z885,Z885⟩,(R u37 (R Z1888 u5 5) 37),(R u37 Z2714 37),Z3663⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3942,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1199,Z2219,(R u57 Z2926 57)⟩,⟨⟨Z538,Z4009,Z538,Z538⟩,(R u30 Z1507 30),Z2361,Z3225⟩,⟨⟨Z765,Z4078,Z765,Z765⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u58 58) u178 178),Z3388⟩,⟨⟨Z976,Z4158,Z976,Z976⟩,(R u101 Z1936 101),Z2767,Z3754⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3959,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1222,Z2262,(R u57 Z3011 57)⟩,⟨⟨Z594,Z4026,Z594,Z594⟩,(R u30 Z1526 30),Z2383,Z3258⟩,⟨⟨Z788,Z4098,Z788,Z788⟩,Z1752,(R Z2616 u179 179),Z3488⟩,⟨Z1025,Z2023,Z2795,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3913,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),(R u121 Z2093 121),Z2843⟩,⟨⟨Z447,Z3979,Z447,Z447⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨⟨Z685,(R Z4048 u27 27),Z685,Z685⟩,Z1590,Z2439,Z3305⟩,⟨⟨Z865,Z4130,Z865,Z865⟩,(R (R Z1843 u44 44) u164 164),Z2660,Z3610⟩⟩,⟨⟨⟨Z186,Z3930,Z186,Z186⟩,(R u71 Z1175 71),(R Z2167 u122 122),(R Z2907 u116 116)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3996,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u30 Z1451 30),Z2342,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z740 71),Z4065,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1652,(R u57 Z2490 57),Z3327⟩,⟨⟨Z918,Z4146,Z918,Z918⟩,(R u101 Z1898 101),(R u101 Z2729 101),Z3670⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3946,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1203,Z2250,(R u121 Z2935 121)⟩,⟨⟨Z546,Z4013,Z546,Z546⟩,(R u30 Z1511 30),Z2368,Z3230⟩,⟨⟨Z771,Z4084,Z771,Z771⟩,Z1723,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3427⟩,⟨⟨(R (R Z992 u28 28) u148 148),Z4162,(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,(R u101 Z1940 101),Z2771,Z3767⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z3963 u27 27),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1226,Z2266,(R u121 Z3028 121)⟩,⟨⟨(R Z598 u92 92),Z4030,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1557,Z2392,Z3262⟩,⟨⟨Z795,Z4105,Z795,Z795⟩,Z1765,(R (R Z2642 u113 113) u116 116),Z3505⟩,⟨(R Z1044 u5 5),Z2031,Z2806,Z3896⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
