import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1809945 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131956697071716) (lf 155653) (lf 155653)) (lf 99517413499013) (lf 128107132035271) (lf 139104127590605)) (node (lf 14026940553) (lf 1062946280693907596) (lf 119311307415701) (lf 3195139)) (node (lf 101715094462613) (lf 12148048020) (lf 139103322218709) (lf 3350935)) (node (lf 53330676293663) (lf 35738356244511) (lf 127558517047462) (lf 3539321))) (node (node (lf 13221666949) (lf 26940786663433) (lf 1679437) (lf 62129454063665)) (node (lf 46732801122323) (lf 12819226791) (lf 15101272277) (lf 3244303)) (node (lf 102815008792731) (lf 4362543145) (lf 192420910940190) (lf 3162443)) (node (lf 88521223381137) (lf 96716463925156082222497824) (lf 15638241449) (lf 1245208))) (node (node (lf 756688309946753156) (lf 32438613270563) (lf 8707854109071898083468) (lf 25233784888)) (node (lf 99516339658901) (lf 62125695639569) (lf 16846135515) (lf 3195163)) (node (lf 121506840682651) (lf 1414164371881811994) (lf 141302345441441) (lf 3195229)) (node (lf 11208532131) (lf 1153027620231053472) (lf 15906726059) (lf 98967589650476))) (node (node (lf 385055) (lf 59926403915789) (lf 132506252353681) (lf 1153060609606910172)) (node (lf 17044108140563) (lf 106114751733905) (lf 68725987057749) (lf 3522857)) (node (lf 4228112407) (lf 33539064438813) (lf 1603340847951945764) (lf 3162479)) (node (lf 55528088969221) (lf 125908377247941) (lf 68726792233005) (lf 1523770)))) (node (node (node (node (lf 1335443) (lf 2064508) (lf 1335443) (lf 1335443)) (lf 8412490009117514285188) (lf 7969930299079227113608) (lf 9298240007368016167116)) (node (lf 1204243) (lf 4228259887) (lf 972894631594852500) (lf 3293443)) (node (lf 6789122479188201341064) (lf 12752191638) (lf 139103322218653) (lf 3522881)) (node (lf 53330676293661) (lf 106115691405487) (lf 7584161893) (lf 3391869))) (node (node (lf 22541666164741) (lf 57727649128457) (lf 6241755205) (lf 13577312604388730732592)) (node (lf 29138736029701) (lf 26941189365801) (lf 15101272217) (lf 3391763)) (node (lf 120409073901723) (lf 12416622761) (lf 1843297) (lf 3293515)) (node (lf 123705863938193) (lf 11806208974138999439392) (lf 132506789388489) (lf 105563585773596))) (node (node (lf 9887797112474236461060) (lf 102815948431523) (lf 62128917192777) (lf 16846250171)) (node (lf 117110136316053) (lf 97318524526761) (lf 14967070875) (lf 3522845)) (node (lf 121506572181645) (lf 138001260044443) (lf 9445746397716005126304) (lf 3318163)) (node (lf 1017906985415508131) (lf 46734143692805) (lf 62129722712165) (lf 125355869110316))) (node (node (lf 1433759) (lf 90673421238059478307651596) (lf 14295916691) (lf 140754468831452)) (node (lf 1253527) (lf 8855301943827497287824) (lf 68725987057693) (lf 3178801)) (node (lf 10805829783) (lf 35738221977629) (lf 128108474179749) (lf 3342703)) (node (lf 95119098552483) (lf 1026932878649892996) (lf 132507057873125) (lf 131954281152576)))) (node (node (node (lf 2483134469) (lf 161631296610338) (lf 745549) (lf 62129856929839)) (node (lf 10134659219) (lf 4228243495) (lf 14564253847) (lf 3416479)) (node (lf 7969822190145161576584) (lf 1515577) (lf 139103053652125) (lf 3227973)) (node (lf 53330676293649) (lf 12819325103) (lf 7047258153) (lf 3539325))) (node (node (lf 40134926082057) (lf 89464347826477860678565896) (lf 14832771277) (lf 141303419314353)) (node (lf 83418980840616371454885892) (lf 62126769446959) (lf 1008925627771322520) (lf 3293463)) (node (lf 981886983952621714) (lf 12416524441) (lf 1585320401323032608) (lf 3244369)) (node (lf 123708011454617) (lf 141300197744817) (lf 1080992018976014504) (lf 1277980))) (node (node (lf 112710479126669) (lf 129205167022243) (lf 12396716473473078755344) (lf 208915598770268)) (node (lf 117110136283269) (lf 132503030849705) (lf 1810525) (lf 3359011)) (node (lf 990879889489084556) (lf 137451504222362) (lf 15772459235) (lf 3514795)) (node (lf 55528088969251) (lf 11953868503918762827780) (lf 68726792478765) (lf 116560312827956))) (node (node (lf 3288473609) (lf 95119232770189) (lf 1744981) (lf 141303419248833)) (node (lf 1253401) (lf 1387141674337476644) (lf 105181121517887267174711324) (lf 3473717)) (node (lf 14966579355) (lf 68723839311901) (lf 1044961022799544484) (lf 3482023)) (node (lf 125905692565667) (lf 1646665) (lf 130307900350637) (lf 1638472)))) (node (node (node (lf 13221568645) (lf 1384615) (lf 1794253) (lf 16175194287)) (node (lf 1220629) (lf 16040468655) (lf 122060287918230) (lf 3547567)) (node (lf 50031738724379) (lf 31339638497305) (lf 9298154428528259072156) (lf 3227975)) (node (lf 123705863954589) (lf 35738356260913) (lf 62129453998121) (lf 105563317338136))) (node (node (lf 92919001391241) (lf 8560118005452542083208) (lf 13758931085) (lf 2056419)) (node (lf 99516339626131) (lf 35737416605713) (lf 6376087579) (lf 3424537)) (node (lf 85837127663781805736280076) (lf 864792845361676440) (lf 141302345490593) (lf 3490133)) (node (lf 1335331) (lf 141300197630113) (lf 7449960491) (lf 123156577386536))) (node (node (lf 112711552966797) (lf 1417261) (lf 123709085556881) (lf 1711436585126035516)) (node (lf 7822230218758660702340) (lf 132503030833321) (lf 68725718605909) (lf 3211559)) (node (lf 2214846491) (lf 68723839311931) (lf 1876069) (lf 3359083)) (node (lf 24741763391493) (lf 125907840344261) (lf 68727060930637) (lf 109963645616186))) (node (node (lf 9731940489) (lf 130304007577765) (lf 186923151433748) (lf 141303352131776)) (node (lf 10330428896601853558792) (lf 11363464596172608667668) (lf 139103053766869) (lf 3178813)) (node (lf 8191210140627843104918) (lf 68723570745373) (lf 15235342503) (lf 3424633)) (node (lf 125905692598437) (lf 12101532530700077023240) (lf 132507057823917) (lf 1736788))))) (node (node (node (node (node (lf 141839281831940) (lf 1867876) (lf 141839281831940) (lf 141839281831940)) (lf 125906229502117) (lf 128107668906183) (lf 139104127590573)) (node (lf 11879587985) (lf 1062944631225090188) (lf 121510330671253) (lf 3227907)) (node (lf 101715631349909) (lf 101167217803412) (lf 123709890928797) (lf 3408193)) (node (lf 18143888220177) (lf 1432179870104141854) (lf 130857454583974) (lf 3187075))) (node (node (lf 13221798021) (lf 57727112241161) (lf 5436448837) (lf 13577312605488510992464)) (node (lf 15944596496389) (lf 16040452263) (lf 14564368585) (lf 3260687)) (node (lf 102814874558611) (lf 4362543129) (lf 15101321435) (lf 3195211)) (node (lf 106113677893785) (lf 11806208975238779568176) (lf 16175145161) (lf 92369446043676))) (node (node (lf 900803498022609028) (lf 58827831861283) (lf 1712209) (lf 16980599019)) (node (lf 117108525703317) (lf 62126769446929) (lf 14832853147) (lf 3277083)) (node (lf 121506572230805) (lf 1414163272302936090) (lf 9445746397716005191888) (lf 3277149)) (node (lf 11476967587) (lf 1153027619828400288) (lf 16040943843) (lf 105564659515436))) (node (node (lf 148437157003280) (lf 90671650296583557193433100) (lf 1080987069898621072) (lf 140754468946156)) (node (lf 152834129715218) (lf 132504104607913) (lf 53332555767837) (lf 3309867)) (node (lf 6375596055) (lf 68723570860077) (lf 13134568226422339960868) (lf 3211631)) (node (lf 55528894341157) (lf 117111747289221) (lf 110016382146554406048989228) (lf 109964048269376)))) (node (node (node (lf 10872832132) (lf 8412526037914533249156) (lf 8560226109437932765320) (lf 9298240007368016167084)) (node (lf 1543675923) (lf 7449485359) (lf 990909030104334484) (lf 3318163)) (node (lf 7969714099905612644488) (lf 12349390998) (lf 139103053717709) (lf 3547567)) (node (lf 35736342700049) (lf 106115691405471) (lf 62129454227529) (lf 3416479))) (node (node (lf 40133852209157) (lf 89464347826477860678582308) (lf 7315497029) (lf 141303419363565)) (node (lf 46730922074117) (lf 35737416622125) (lf 14564270233) (lf 3227925)) (node (lf 120409073868947) (lf 12416622745) (lf 53332555735073) (lf 3342667)) (node (lf 123708011454621) (lf 106115691389105) (lf 132506789388457) (lf 116558702215196))) (node (node (lf 9887797121270329483268) (lf 129204227498147) (lf 62128917192721) (lf 16846119099)) (node (lf 99516339626117) (lf 106114751783085) (lf 14698569883) (lf 3178785)) (node (lf 720662262378037388) (lf 104466155389082) (lf 9445746397715736690848) (lf 3408225)) (node (lf 1351717) (lf 55530236715013) (lf 68727060930667) (lf 131952938975276))) (node (node (lf 11678236816) (lf 90673421238059478307602444) (lf 1794259) (lf 141304224686305)) (node (lf 10671546515) (lf 1482805) (lf 68725718556749) (lf 3309873)) (node (lf 12819112095) (lf 68723839311925) (lf 130307497435301) (lf 3408241)) (node (lf 99517145063587) (lf 1630279) (lf 139104396091627) (lf 1572928)))) (node (node (node (lf 4630814725) (lf 11342766243) (lf 876621) (lf 201218144985134)) (node (lf 10403094675) (lf 7449468967) (lf 14967005383) (lf 3449251)) (node (lf 7969822190145161560200) (lf 35737953542185) (lf 9298167940976811344076) (lf 3260741)) (node (lf 87046200935750735069642768) (lf 12819325087) (lf 57731139051561) (lf 3383707))) (node (node (lf 84122371432581) (lf 6789194545579406164104) (lf 15906513101) (lf 9445818464107210014896)) (node (lf 86321931657363) (lf 35737416605737) (lf 1794139) (lf 3326231)) (node (lf 1286173) (lf 106115288703145) (lf 123710025212113) (lf 3391829)) (node (lf 123708011454609) (lf 141300197744801) (lf 1925227) (lf 94569274638376))) (node (node (lf 112711552868493) (lf 1053937981860438178) (lf 123709085556937) (lf 208915598770236)) (node (lf 6641530511650192507012) (lf 132504104607919) (lf 53332555817045) (lf 3457315)) (node (lf 990878240020267148) (lf 35738222026805) (lf 15369789603) (lf 3391845)) (node (lf 29140078338083) (lf 11953940561512800755716) (lf 68727060930661) (lf 123157382692916))) (node (node (lf 3288604689) (lf 130303739125925) (lf 51132995510293) (lf 141304157569248)) (node (lf 18143619768329) (lf 1387141674337476628) (lf 123709890978005) (lf 3506485)) (node (lf 12819095703) (lf 33538661785629) (lf 1062975421309026468) (lf 3252619)) (node (lf 125906229436579) (lf 44535120437257) (lf 139104127639725) (lf 123159530176596)))) (node (node (node (lf 11074117765) (lf 1368227) (lf 1925325) (lf 16040943791)) (node (lf 15944596496403) (lf 11745452199) (lf 118761350283414) (lf 3326221)) (node (lf 50031738707987) (lf 3825639465) (lf 9298167940976408625308) (lf 3342663)) (node (lf 106113677910169) (lf 35738356260897) (lf 7047028777) (lf 123155503644696))) (node (node (lf 110511187435657) (lf 8560118009301034123400) (lf 15906611405) (lf 2056403)) (node (lf 117108525670547) (lf 62126769446957) (lf 1558297154291458074) (lf 3473689)) (node (lf 85837127663781805736230924) (lf 1531963) (lf 141302345474265) (lf 3539285)) (node (lf 2617548835) (lf 869299194036617376) (lf 1630363545496281130) (lf 125355600674856))) (node (node (lf 918820095555379332) (lf 26941055131661) (lf 132506252353737) (lf 141304224768237)) (node (lf 7822230220957683957892) (lf 106114751766673) (lf 51133398294557) (lf 3326247)) (node (lf 2214846487) (lf 33539064504365) (lf 59930430971973) (lf 3457387)) (node (lf 55528357437477) (lf 125908377215173) (lf 68727060930605) (lf 123157785346106))) (node (node (lf 10805715085) (lf 130303739076749) (lf 186922681532436) (lf 1157563658807279808)) (node (lf 10330428900450345598984) (lf 101716973625493) (lf 121510733455517) (lf 3326269)) (node (lf 1318945) (lf 95509714830349899516968988) (lf 16040648871) (lf 3449251)) (node (lf 99517145063557) (lf 12101532530700077006856) (lf 139104396091597) (lf 125359358771296))))) (node (node (node (node (node (lf 1204357) (lf 138554572243056) (lf 1204357) (lf 1204357)) (lf 125905692565637) (lf 128107668906181) (lf 130307497500845)) (node (lf 14027202705) (lf 1062946280693858444) (lf 990910679573217476) (lf 3252619)) (node (lf 119307817394325) (lf 12416508055) (lf 139103322218701) (lf 3440961)) (node (lf 35736342732825) (lf 1432179320012783646) (lf 130857051930790) (lf 3219847))) (node (node (lf 7231862348606289805445) (lf 26940786647049) (lf 6241787981) (lf 13577312605488510992432)) (node (lf 29139004497941) (lf 16040583343) (lf 14564368537) (lf 3293455)) (node (lf 120409073885339) (lf 3825541145) (lf 15101321375) (lf 3244363)) (node (lf 123705863938201) (lf 11806208975238779568160) (lf 16175145129) (lf 94568469331996))) (node (node (lf 900812294115631236) (lf 10994736874783114616866) (lf 53331750395977) (lf 16980599003)) (node (lf 99516071190661) (lf 91882494582086001678942224) (lf 14967070931) (lf 3391773)) (node (lf 88521223348365) (lf 1414164371814563866) (lf 8302034753247350751392) (lf 3162463)) (node (lf 11476983971) (lf 1613893) (lf 16846282987) (lf 109962706092076))) (node (node (lf 1302673) (lf 90673421238059478307651620) (lf 1745107) (lf 140754468946140)) (node (lf 10268893331) (lf 132503030800529) (lf 68725987057741) (lf 3391789)) (node (lf 6375858207) (lf 68723570860061) (lf 1603338648727093284) (lf 3285391)) (node (lf 55528894275589) (lf 125908377182341) (lf 110016824881924623630434348) (lf 116561118134336)))) (node (node (node (lf 2483101701) (lf 1368103) (lf 8560262138234951729288) (lf 9298240007368015970476)) (node (lf 1812127763) (lf 4228243499) (lf 990910679573102740) (lf 3326211)) (node (lf 7969822190145161576596) (lf 104465954029718) (lf 121510330736797) (lf 3178821)) (node (lf 53328528744465) (lf 12953575599) (lf 62129454227497) (lf 3441021))) (node (node (lf 22541666230281) (lf 89464347826474012186542088) (lf 7315628109) (lf 141303419363505)) (node (lf 46732801155093) (lf 35737416622121) (lf 123709622493385) (lf 3211543)) (node (lf 981871590655615122) (lf 12953526441) (lf 1585320401457348640) (lf 3178833)) (node (lf 106113677861009) (lf 106115691389089) (lf 128108474212521) (lf 123155772080156))) (node (node (lf 95117487743109) (lf 129205167038635) (lf 12396644407632368042000) (lf 2072701)) (node (lf 117108525670533) (lf 132503030849709) (lf 16846119067) (lf 3211553)) (node (lf 8117288054694580748428) (lf 137451705688234) (lf 9445746396616225063072) (lf 3440993)) (node (lf 24741763391523) (lf 55531042086981) (lf 68726792478821) (lf 1409068))) (node (node (lf 1187857) (lf 97318390292645) (lf 1728659) (lf 141304224686273)) (node (lf 1237139) (lf 31339638464533) (lf 68725718556701) (lf 3391797)) (node (lf 10671579287) (lf 35738221912093) (lf 1062977070778040516) (lf 3441009)) (node (lf 125905424130211) (lf 2670663) (lf 132507057873069) (lf 123158724870216)))) (node (node (node (lf 10000343173) (lf 11342766243) (lf 876635) (lf 201218077835310)) (node (lf 10403111059) (lf 7449600047) (lf 14161600663) (lf 3482023)) (node (lf 1269787) (lf 35737953542169) (lf 8265136760400524181660) (lf 3342661)) (node (lf 87046201075363972919820304) (lf 1581121) (lf 7584161865) (lf 92369177608216))) (node (node (lf 92918464454789) (lf 8560118009301034123428) (lf 14832738501) (lf 8892402629997261095088)) (node (lf 99516071190675) (lf 26941055115281) (lf 6376104027) (lf 3375385)) (node (lf 85837127537679366701088780) (lf 106115288703129) (lf 141302345490653) (lf 3424597)) (node (lf 8264866511433774596240) (lf 141300197695665) (lf 7449976939) (lf 102265856147496))) (node (node (lf 95118293049477) (lf 1053944579064430763) (lf 132505178579145) (lf 208915598639164)) (node (lf 7822122132367603810436) (lf 106114751766697) (lf 68725987057755) (lf 3506467)) (node (lf 990879889489035404) (lf 35738222026797) (lf 1925347) (lf 3424613)) (node (lf 55528894275619) (lf 11953940565911115702276) (lf 62129722662989) (lf 131953475846196))) (node (node (lf 5436088337) (lf 130303739125901) (lf 186923151433796) (lf 141304157569216)) (node (lf 18143619751945) (lf 1387139475112755220) (lf 139103322218715) (lf 3522869)) (node (lf 14966579351) (lf 68723570810925) (lf 1062977070777794724) (lf 3375481)) (node (lf 99517413531813) (lf 12101532530700077023300) (lf 139104396091621) (lf 125358553464916)))) (node (node (node (lf 13221601413) (lf 1433767) (lf 1925339) (lf 131957436268718)) (node (lf 29138736029715) (lf 12819226795) (lf 122060287819926) (lf 3162383)) (node (lf 10404368998033204142098) (lf 3825639449) (lf 1826911) (lf 3457353)) (node (lf 123705863954585) (lf 35738356228129) (lf 16175145189) (lf 125354526933016))) (node (node (lf 110512261177481) (lf 1400875) (lf 14832738445) (lf 1859795)) (node (lf 117110136283283) (lf 35737416572945) (lf 14967087323) (lf 3490073)) (node (lf 88521223397525) (lf 33539064422427) (lf 141302345474257) (lf 3359067)) (node (lf 2886000675) (lf 1153027620231119024) (lf 16040960235) (lf 131952670539816))) (node (node (lf 918828891648401540) (lf 59926403964965) (lf 123709085524113) (lf 141304224768221)) (node (lf 7822230220957885309060) (lf 132504104607917) (lf 68725718605853) (lf 3408169)) (node (lf 4228128799) (lf 33539064504349) (lf 59930162274341) (lf 3178861)) (node (lf 29139809902597) (lf 117111478853765) (lf 68726792429645) (lf 125356808634426))) (node (node (lf 10805715081) (lf 792728653582860428) (lf 1531274456545656852) (lf 3162371)) (node (lf 10330428900450345582600) (lf 12349513892) (lf 139103053766813) (lf 3277119)) (node (lf 35736342749209) (lf 1564735) (lf 130857454813382) (lf 3473785)) (node (lf 125906229469349) (lf 128106595147973) (lf 139104396091565) (lf 131956428636256))))) (node (node (node (node (node (lf 1335429) (lf 1966192) (lf 1335429) (lf 1335429)) (lf 125906229436549) (lf 8560262142083443769540) (lf 139104127393965)) (node (lf 7674638256168252833928) (lf 3288719399) (lf 990910679573217428) (lf 3285391)) (node (lf 119309428007061) (lf 12752191654) (lf 123709890863261) (lf 3506497)) (node (lf 53328528777241) (lf 12953575611) (lf 1908841) (lf 3375485))) (node (node (lf 1122313) (lf 57727112224777) (lf 7315529805) (lf 13577312605488242360368)) (node (lf 46731190542357) (lf 1450033) (lf 15101272265) (lf 3326223)) (node (lf 102815008776339) (lf 12953526453) (lf 123160269373598) (lf 3260747)) (node (lf 106113677893777) (lf 11806208975238511067168) (lf 15638012073) (lf 102265050841116))) (node (node (lf 1155085) (lf 102816082665643) (lf 62128917192781) (lf 16980598971)) (node (lf 117108257235077) (lf 91882494649641645491191824) (lf 16846151899) (lf 3440925)) (node (lf 121506840682645) (lf 105015911211163) (lf 9445746397716005191840) (lf 3277151)) (node (lf 15235113123) (lf 55531042054213) (lf 1941613) (lf 116559775957036))) (node (node (lf 1433745) (lf 90673421184014633310388236) (lf 14698586323) (lf 139105000063196)) (node (lf 10671562903) (lf 132504104607889) (lf 53332555702301) (lf 3522861)) (node (lf 10805829787) (lf 35738221977645) (lf 13134568226422339960868) (lf 3309935)) (node (lf 88255274414894044026257412) (lf 954875284611965060) (lf 110016824868412175078228012) (lf 125357211287616)))) (node (node (node (lf 4630585349) (lf 25841275035683) (lf 8560262142083443769480) (lf 9298240007367613317292)) (node (lf 1234000593027235859) (lf 7449468971) (lf 14564352199) (lf 3350935)) (node (lf 7969822186296669536392) (lf 12752044182) (lf 139103053717661) (lf 3195205)) (node (lf 53330676293657) (lf 12953575583) (lf 7047258185) (lf 3506557))) (node (node (lf 40134926016521) (lf 89464347826477860678582280) (lf 14027432133) (lf 141303419347153)) (node (lf 46732801187861) (lf 62125695688745) (lf 123709622395033) (lf 3277079)) (node (lf 981886983952629915) (lf 12953526425) (lf 1585320401457250336) (lf 3211601)) (node (lf 123705863905425) (lf 141300197744825) (lf 132506789159081) (lf 125354795368476))) (node (node (lf 95118293082253) (lf 129205167055019) (lf 12396716465226405969936) (lf 68726792364093)) (node (lf 117110136348821) (lf 106114751783081) (lf 9224371956933029675162) (lf 3277089)) (node (lf 990879889489084564) (lf 137451705688218) (lf 1876195) (lf 3490145)) (node (lf 29139809902627) (lf 55531042021381) (lf 59930565189677) (lf 105565196386356))) (node (node (lf 1140957193) (lf 97318390292621) (lf 14698569875) (lf 141304224555201)) (node (lf 1302679) (lf 11363464596172608667668) (lf 105181121531399715726917660) (lf 3424565)) (node (lf 12819095707) (lf 68723839311917) (lf 1062977070778040484) (lf 3457393)) (node (lf 99517413499043) (lf 1646791) (lf 139104127639781) (lf 131954818023496)))) (node (node (node (lf 11074084997) (lf 11745435815) (lf 181426532859980) (lf 16175194347)) (node (lf 945840594210685075) (lf 12819243183) (lf 122060287918278) (lf 3514795)) (node (lf 32437673631771) (lf 4362543157) (lf 9298167940976811344028) (lf 3211591)) (node (lf 106113677910173) (lf 35738356260921) (lf 7584161833) (lf 102264782405656))) (node (node (lf 110512261111941) (lf 8560081976655523119240) (lf 15906480325) (lf 9445818464106941382832)) (node (lf 117108257235091) (lf 62125695672361) (lf 6241869851) (lf 3408153)) (node (lf 85837127663781805736280084) (lf 106115288604825) (lf 123710025212065) (lf 3473749)) (node (lf 8265006124671624741008) (lf 141300197695649) (lf 7315742763) (lf 105564391079976))) (node (node (lf 112710479093893) (lf 1053944579064422562) (lf 132506252353741) (lf 1711436585126035516)) (node (lf 7822230220957885309074) (lf 97318390276241) (lf 53332555816989) (lf 3227941)) (node (lf 1302559) (lf 35738222026781) (lf 1859747) (lf 3457381)) (node (lf 29140078370853) (lf 117111747322053) (lf 62129722662957) (lf 1474612))) (node (node (lf 5436219409) (lf 97318390243469) (lf 1531274456545656852) (lf 141304157438144)) (node (lf 10330428900450345598996) (lf 1387141674136010772) (lf 123709890977949) (lf 3359035)) (node (lf 14966841503) (lf 68723570810909) (lf 15637995687) (lf 3408249)) (node (lf 95119098552453) (lf 12101532526851584983048) (lf 132507057823949) (lf 131955623329876)))) (node (node (node (lf 11074183301) (lf 1384489) (lf 15705260236) (lf 1974385)) (node (lf 46730922074131) (lf 16040452267) (lf 122059885166742) (lf 3211535)) (node (lf 87421711769747) (lf 35737953443865) (lf 53332690034719) (lf 3490121)) (node (lf 123708011454623) (lf 35738356162593) (lf 15638241481) (lf 131951596797976))) (node (node (lf 110512261243017) (lf 32438747504683) (lf 15906480269) (lf 16779067602)) (node (lf 86321931657349) (lf 62126769446953) (lf 14832853203) (lf 3522841)) (node (lf 88521223397517) (lf 1414164371881812010) (lf 141302345474209) (lf 3178845)) (node (lf 1306066984232058915) (lf 1153027620231119008) (lf 16846266603) (lf 1376296))) (node (node (lf 385041) (lf 59926672416781) (lf 132505178546321) (lf 141304224653533)) (node (lf 1237015) (lf 132503030833297) (lf 53332555767885) (lf 3457321)) (node (lf 2080595991) (lf 68723570860085) (lf 1603340847951945796) (lf 3309933)) (node (lf 55528894308389) (lf 125907571875973) (lf 68726792429613) (lf 131953878499386))) (node (node (lf 11879456905) (lf 1062946280693907620) (lf 117112149942421) (lf 3187075)) (node (lf 88520954929301) (lf 12349513876) (lf 123709890928845) (lf 3309887)) (node (lf 53328528793625) (lf 35738356244527) (lf 130857454813350) (lf 3506553)) (node (lf 125905424130181) (lf 119311039013063) (lf 132507057627309) (lf 1835104))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1212405c2bb0745 0x139c298480d87b6 0x144420f480f888e 0x70c005481189fa) (w 0x20561e384749027 0x205e2d282190475 0x7ee0f581fb0015 0x6660d4819900d5)) (q (w 0x1ba240cc3470501 0x1bb2374c69d0f06 0x20763bb881b8f16 0x207e3c4878b0eed) (w 0x1c92410c6930ddd 0xc20b86830ee6 0x13d4282841e9047 0x209e3c58732904b))) (q (q (w 0x142e27c850b083d 0x1d5a384c6990e11 0x20ae37888298ee2 0x1a14341482d8ac2) (w 0x1e1434f46838006 0x1a1600180630d02 0x1de4417c77b0e09 0x1400482089063)) (q (w 0x152623085489067 0x1c0c41ac78b0f11 0x63c1d28655106f 0xa040e182569073) (w 0x1a5c39c483b850a 0x20fe410878c907b 0x15ba420c1df05e1 0x80c2b748438bf2)))) (q (q (q (w 0xf1423d48458bf2 0x67c0d9806a908f 0x212616e83c0833f 0x21a425c1e305e1) (w 0x75c178484d809e 0x2146274852c909f 0x1c6c031868f0d4d 0x1a9e02782848d1f)) (q (w 0x1aa429c0cf0601 0x13b432a4855835e 0x216641e86f290af 0x216e376878b0d6d) (w 0x1bd242ec465092d 0x13dc20f485f8d32 0xf842b648618a0e 0x199a431c65b083e))) (q (q (w 0x191443148658a1e 0x2a431c6390c86 0x21a60f98867840e 0x1de2435c1850751) (w 0x191c31f486d8ef6 0xbfc05e81fa90df 0xc7c1d3487185fa 0x21d605e82fe90e7)) (q (w 0x1d2a43bc4650935 0x21e629687890f16 0xea23a7c7510e9d 0x1404243487b906e) (w 0x21fe287866490fb 0x1c8a440c503090d 0x18c20b869f0f0a 0x12bc0d881109107))))) (q (q (q (q (w 0x221e3bd8754910b 0x15ca444c8270eed 0x206c381488b87b2 0x223e3018662911b) (w 0x1f2e3e182e30f95 0x1f2c16a82d90fd1 0x224605a82fe8f97 0x1b02449c78b0dc9)) (q (w 0x138c23e46c18f0a 0x22561f7858088fb 0x21a244bc831074d 0x226617e82ff016a) (w 0x198c33486430a15 0x14c4349874c9137 0x1a2e34586b0913b 0xbf2358c5fd0cc5))) (q (q (w 0x1e2c3a941eb83d6 0x18a42b3876b113f 0x2286167806a8ed7 0x1bc2364c6990d91) (w 0x85c11d48a38d2a 0x5ac03548a5859e 0x1e3a454c297114f 0xe3418648ab8ea2)) (q (w 0x1d5c3b88736915b 0x22c61c5806a915f 0xbd4459c82b0ac9 0x20c641883a8916b) (w 0x1df245bc3ef0935 0x10d433048b98d2a 0x17d42b748bb886e 0x1b163c586c4917b)))) (q (q (q (w 0xc0245fc1ef05f9 0x153c2b648c183de 0x231644683a89187 0xc22463c29d00d5) (w 0x191420f48c9870e 0x1532466c6431197 0x5ac46348cf88a6 0x59c463c34f06a2)) (q (w 0x22c61c488b091a3 0x107a469c6471011 0x119424348d5824a 0x236606188d78a1e) (w 0x8ca46dc24906a1 0x48403548dd83d2 0x2386323867291bf 0x238e348873308f5))) (q (q (w 0xd32472c3a90e06 0x1c8c20b43918722 0x239e1f7849e8e47 0x237a474c3db0ad9) (w 0x91c1c848df848e 0x4841c9834e8723 0x23b61c8806b11d7 0x1ac2477c52500d5)) (q (w 0xb5446e46b18cd6 0x23c63bd873491bb 0x166c32048f38f1a 0x20ae41582f091eb) (w 0x163c40148f78aca 0x2b417948f98c82 0x5c4264852691f7 0x22dc31e858082e3)))))) (q (q (q (q (q (w 0x17ec46548fd87de 0x232e33486650bd6 0x1874152829f0699 0x1dec3c648ff8b7a) (w 0xbdc41f86529203 0xd4c178490386be 0x241e07488b6920b 0x1c8633f8721082d)) (q (w 0x2426041829900d5 0xb4e17382d300d5 0xb9e28583d70909 0x242e1f782190b01) (w 0x24362f485510ad9 0x18fa168c2d100d5 0x6c42a6490f8b8a 0x39c03549118ce2))) (q (q (w 0x121429984069227 0x2456232885d07b6 0x245e291846b092d 0x24660ff83e50ae1) (w 0x2a48dc4670915 0x8e248ec20503e2 0x207c329491f83fe 0x1a8c3b286fc903f)) (q (w 0x1132490c063070a 0x1b2c39681930062 0xa44031869d0cfe 0x19fe03a822b0462) (w 0x24c491c4c30259 0x10ec2e0841e924b 0x24a61ba82f0924f 0x246a495c387069d)))) (q (q (q (w 0x2074178491b89f2 0x198c21a88cc925b 0x1d4c2b0492f9196 0x24ce2d082349263) (w 0x160249ac81d05e5 0x24de2a783ef0b3e 0x19a433186431049 0x24ee074830a9273)) (q (w 0x24f618883250f42 0x166449fc44907f1 0x6760ce88549283 0x15c421b801907cd) (w 0x24640ff82390ade 0xe8c1be830e90ab 0x93414149438566 0x251e1ad884e928b))) (q (q (w 0x1bbc349878d0cad 0xa5c03f806a9293 0xa5e0fd8239046a 0xe84417c82f0d71) (w 0xc1c06f837d01ee 0xf7c2b843a18616 0x61419587a09297 0x1de434987050752)) (q (w 0x1d4435e494d8c82 0x3dc4a8c77f129f 0x254407c49538c82 0x99a4a8c0310c82) (w 0x1643e681db0bae 0x5b40984955808e 0x255e2b7880282db 0x200a4acc5870b22))))) (q (q (q (q (w 0x15cc40382b312aa 0x16421c866b0f9a 0x1a440a887ff0dca 0x254c3bb817b031e) (w 0x25564ac80990c82 0x256e3d8818512a5 0x25640e4823d12aa 0x256a4aac0990f42)) (q (w 0x25644aa800b0196 0xc9c18287bf0fd6 0x37c18880990652 0x18e417d81010f42) (w 0x234c0b6865d119a 0x40604886450c9a 0x9fc14d81c504ad 0xacc1be87cd061e))) (q (q (w 0xd5c4a683a5054e 0x19043bc86930e0a 0x190c188863912b2 0x1212182c6470fc2) (w 0x255631d83d70946 0xc144adc3270fd5 0x18e44ac895301be 0x16414243058622)) (q (w 0xd5415387cd12b3 0x255a4aec3a5074e 0x255e31c85870b12 0x1a1e20b86870e4d) (w 0xaec393c3550745 0x114c22080590f9a 0x200c23d83c70fe2 0x1ccc38288470ae6)))) (q (q (q (w 0x1ddc3bc86910d26 0x19ac40389570c82 0x233431c818f0ffe 0x255e32188110cd2) (w 0x256a4afc1d90461 0x3043fc87a112ae 0x26418882fb019e 0x256e1f0857292af)) (q (w 0xc1a49ac9350c81 0x18ec17342138426 0x19a2173c8cd0c86 0x1ec43e688110c0e) (w 0x233a4b0c35d06b6 0x209641281b1095e 0x146035805102a1 0x200c4b1c3d90ad9))) (q (q (w 0x129c1f7840692cb 0x16243f8880708aa 0x11562c3880311f2 0x1ffc22a86010ad9) (w 0x11e423d84e3078a 0x1a4434b87770e72 0x24d437686f30b0e 0xd74466863905e6)) (q (w 0x115605786470fc2 0x1e844b3c2191275 0xc4418d831d0f7e 0xc2a22ac45512d3) (w 0x171c334496b8432 0x25be2b0896d89a2 0x1e84483c4ab120d 0x1f5c22a87b092e3))))))) (q (q (q (q (q (q (w 0x19c042883a88ab 0xee40aa446388c6 0x15a423d82850132 0x1642318441078a) (w 0x16843df89470f9a 0x5b40a743b98fc2 0xc2c04c83b301da 0xcb410c847b060e)) (q (w 0xee440185b1078e 0x1ddc34886ed0e66 0x1914334866f0c82 0x20444b488cd0c8e) (w 0xee62c387f10c86 0xf1c0f1882b0abd 0x181c4b088030f9a 0x190c2e3865b0c02))) (q (q (w 0x118e32387e1119a 0x118c334866d0771 0x190c40889690b0e 0x19b446543b98fe2) (w 0x160410c87be8ad3 0xfd42b283eb03be 0x1e821fac639078e 0x26405681550346)) (q (w 0x15b40e5843905ea 0x1c741fa88030ade 0x1a4434a86ed0ea6 0x1ffc3bb877d0892) (w 0x118c334866f0c82 0xee42b488070b2a 0x20444b488cd0c72 0x19021dcc7f10c86)))) (q (q (q (w 0x1bb434883f58eee 0x72c4b9c9051057 0x191c3f086390ade 0x22cc482497592d2) (w 0x18b4164861c9167 0x86433482850afe 0x77c3e687bf00b2 0xf1c45981cb03c6)) (q (w 0x18e423189751006 0x25a446686470fc2 0x11ea4bac6431022 0x1ce43d08977815a) (w 0x1bcc18586970662 0xf14005890501da 0x8640f681ff0396 0x1efc300856f0ada))) (q (q (w 0x25d42c7859b1006 0x233432387e10c72 0x1640aa473992d2 0x251c1d487cd02f6) (w 0x1a4434986ed0e0a 0x24d43bb87790132 0x201c3df82bf11ea 0x161c1a9859d0b42)) (q (w 0x66404c815492eb 0xa1433c82c9126a 0x1efc02c85a50cd2 0x72c0f181df0f9a) (w 0x25d440183c71166 0xd4c39c858708c6 0x1f8446683b90fd6 0x190c40889690c8e))))) (q (q (q (q (w 0x72c17a41998fe2 0x200c42587cc8593 0x196c300860712c2 0x11540cc87d68773) (w 0x118e2d6856e8333 0x18ec17980ad12e1 0x191c3f0835312d2 0x118e31c84628e73)) (q (w 0x169c425c6391215 0x161c2c889649217 0x1ddc48587bf0c82 0x18e439c86ed0d22) (w 0x6643eb8969119a 0x242e40e89048e73 0x1f342c481e312e5 0x180430388071006))) (q (q (w 0x191c3f087390bf6 0x1ce63eb8969119a 0x161c2cb884b0f7d 0x20b417849658c82) (w 0x201c4b4896492e3 0x190c1dc45698ad2 0xee632387e1119a 0x1efc02c82d50509)) (q (w 0x72c0f181df0f9a 0x25ce0d1815492cb 0x2b43e687a100b2 0xbc417a835b0132) (w 0x222e445880292eb 0xee44ba81cb12ca 0x15a43bb86910dda 0x20440cc87390fd6)))) (q (q (q (w 0x190c31c896908aa 0x1f5c46686470fc2 0xee601880fc8333 0xee222ac3c508ed) (w 0x3a41844569830e 0x25d640886688e73 0x5b24bcc3c708ed 0x63c07b416d812a)) (q (w 0xf1c2c5856692f7 0x1b7644f86dc8b17 0x25f636f87710d75 0x15924bfc7530ac9) (w 0x11ec39b86950eae 0x1d5e04c81cb0e6f 0xbf44c0c3110c81 0x238c3bb49838332))) (q (q (w 0x2642c387571306 0x1ddc348897e8eaf 0xc040e5898111c7 0x1d5c2c3819905fe) (w 0x25fe0c283a48eaf 0x1d5a392c725082d 0x2444b54757878e 0x260e17f82fd03f6)) (q (w 0xa5a4c2c1990622 0xc2c18380ed01de 0xca43ab81990432 0x3b418542978332) (w 0x66404c8300930f 0x262e4ba87b09313 0xfdc10683eb0b01 0xcac3d08031045a)))))) (q (q (q (q (q (w 0x2644c482ff0396 0x1d5c1e381990c72 0x1c7436f82970f7e 0x156447c877d0d2a) (w 0x1ddc348873308f6 0x1d5e1e3855911f2 0x2d400581c11279 0x1e8417e82ff003e)) (q (w 0x1d5c49ec311064a 0xa5e0cc82970f7e 0xa5a3abc4490a61 0x1ccc23c42978b1e) (w 0x263e35b898d8d22 0x2643d083250ad2 0x15a24c8c2ff1132 0xacc4a64993814e))) (q (q (w 0x264c3d083350fd6 0x26043bf86970d7a 0x1efc1b089910622 0x161c10181fd0f9a) (w 0x1ffc3d8856d0ae6 0x24e42688811086a 0x1f8432186390cd2 0x200c30081990c8e)) (q (w 0x23d24c8c8cd052e 0x15ba4cac3211062 0xacc11849978b3a 0x80c3d087cd0062) (w 0x266617e88990396 0x72c2b98989108d 0x233430086390462 0x1b7c3bb86910e66)))) (q (q (q (w 0x166c47a877d0d2a 0x1e8401882971006 0xa1421c85729313 0xa9c15987cd0406) (w 0x80c180499b8c72 0x266c1958988933b 0x1df434a86df1332 0x18040cc859b11ea)) (q (w 0x262646682971006 0x7f44ccc32905f9 0x6644c487bf133f 0xbf24c4c2971006) (w 0x1e824d0c1fd0666 0xf1419a83fb0062 0x1efc31c857305fa 0xcd444c49a39342))) (q (q (w 0x8c401887a1134b 0x72c10187cd056e 0x1c744d087bf1346 0x19043be86950dbe) (w 0x201c3ff85950892 0x26243f5866d0cde 0xa5c40186010332 0x1efa4c4c991119a)) (q (w 0x22640fe87a1064a 0x200c4c4831105fa 0x15b214bc199052e 0x180444cc3d90b3e) (w 0xa5c3f888cd0c72 0x1a543be86409313 0xa941de49918dbe 0xfbc2c2861d0532))))) (q (q (q (q (w 0x1fc42d186430c72 0x2644115820d052e 0x10c433449a18396 0xfbc20549a38866) (w 0x1fc433484350817 0x269e46689a3052e 0x26844d384370815 0x8c401382970fe2)) (q (w 0x23344d181cb1322 0xecc02880d48817 0x5b40488173071a 0x11c4322830b060e) (w 0x102c32e801f041a 0x2644115832705fe 0x72c0cc8647119a 0x5ce271847880a3))) (q (q (w 0x14406089a18f62 0x1ffc3bb86910e66 0x102c04c866f0c82 0x1460cc832705fe) (w 0x10f40da80671075 0x82430386691272 0x6d600f80d50012 0x181c40382b70f99)) (q (w 0x102e40889751196 0x3fc08285270931 0x5ac20581b5104a 0x190c31d83bd0786) (w 0x11c446686470c8a 0x14417f82a7043e 0x6644c488030b22 0x268207fc2970fe2)))) (q (q (q (w 0x1ccc45f800b0172 0x1ddc15b86910f9a 0x19bc32088070ffe 0x26400f80ff0cda) (w 0x200c2c8805105fe 0x66419381991312 0x3fe19382fc80a3 0x66449e819900a2)) (q (w 0x1efc199898280a3 0x2662028c19900a2 0x6d63e6810583ea 0x1a443a985610bae) (w 0x102e0cc86410eee 0x19023a9c66b1271 0x20c60c488259062 0x102c40385af1095))) (q (q (w 0x212a205c2970fe2 0xa5c3f8840b0b0e 0x102c0e589988817 0x118a205c9850332) (w 0x200a0fec60103fa 0xa5c3f881fd0816 0x201a0fec8cd0332 0x161c4a6440b9196)) (q (w 0x18041ec899b0ada 0x1fc40cc88cd0c72 0x191c3f08357052e 0x1efc02887eb0642) (w 0xafc4a6446383fa 0x1a722d7c32106ae 0x212e031872d0f06 0xe942988381089e)))))))) (q (q (q (q (q (q (q (w 0xaf415687050e9a 0x138c0c488310d26 0x1d4c4c087ff0ef2 0x16442d788070bf6) (w 0x233421084631006 0x1f841ab82970332 0x1443f583210c8e 0xc22231c1fd0f7e)) (q (w 0x2c1d2809106fa 0x1f3434981ef0e0a 0x20c432082b30ef2 0x7c19083570312) (w 0x24e62fd87528b5f 0x8ac1be820d060d 0x24e440382bf0746 0x1a4c34a87050dbe))) (q (q (w 0x1ffc32087790efa 0xd5c0e588cd0b5e 0x1fac19086470fc2 0xbfc0fe87bf00a2) (w 0x258a2d7c19908c6 0x161c2c888030c02 0xa5c3f888cd0c72 0x16bc49ec1fd0f7e)) (q (w 0x253634a86de8b5f 0xe822d7c5af0f61 0xe861598355063e 0x24c638186911261) (w 0xc1a4b1c5d70b1a 0xc7c1d1498586fa 0x66417f80c10f42 0x1443f581fd0f7e)))) (q (q (q (w 0x1ffc0c783a09313 0x258c40385fb0ea6 0xd5415989851312 0x200c0f781c10f9a) (w 0x32c434800b0f42 0xbfc04c80b90182 0x1fac46686470fc2 0x72c0fe87bf00a2)) (q (w 0x26021d0c1990b5e 0x18041ec856d0b0e 0xa5c3f888cd0c72 0xcac0cc47538742) (w 0x24f441249818742 0xe8418880510fd6 0x200c2eb826a930b 0x24e43a987cd100e))) (q (q (w 0x5543ff804700b2 0x1e844c2817b031e 0x1a4c37287791302 0x233438187050d22) (w 0x20440e580510fd6 0xe8417d85af0c86 0x22e436f46e58332 0x22e64c8822a8ea7)) (q (w 0x704104856d0b0e 0x5b43e68943041a 0x10fc21c805900ae 0x191431c8155029e) (w 0x1443f588cd0c8e 0x20440e581fd0f7e 0xbec18885af0c86 0x15e37281990742))))) (q (q (q (q (w 0x1b9402b817b0751 0xe8418880510fd6 0x83449e88b880af 0x7f43df837d061e) (w 0x54c0b683110396 0x15c1aa87cd00b2 0x233402887eb0fc2 0x20440cc83a105f6)) (q (w 0x191c32285af0c86 0x22e649e86408dcb 0xe9c38286930ef2 0x1640aa817b0dca) (w 0x1f8402b83550f9a 0x1443f588cd0c8e 0xc442d786431022 0x15e0cc83a105f6))) (q (q (w 0x5b414d829d061d 0x1640a9883b0502 0xacc40387cd0bf6 0xbec02b82a7057e) (w 0x190c2d788110742 0x66446686470c8a 0x7f43df80510fd6 0x256423187b080af)) (q (w 0x233415382b30f9a 0x7f43df80510fd6 0x66402b82fd0cb6 0x1f844ab895c82db) (w 0x1443f588cd0c8e 0x66402b830105fa 0xe8602c8282853b 0xe843e681db1115)))) (q (q (q (w 0xc3c10681c50456 0x1b7c080829d06fa 0x1a4c34a800b0e0a 0x1de43be80b90196) (w 0x5b423186410f62 0x18e432d82fd0602 0xa5c3f88199119a 0x1443f5832100ae)) (q (w 0x40649e81fd0f7e 0x5f41d1867f0c51 0x258c3b686df031e 0xd543498695104a) (w 0xafc3bc877d03b6 0x201c45c88030f9a 0x1e842e386010c0e 0x204406086691196))) (q (q (w 0x191c3f086430f62 0x1fac19088cd0842 0x24f40fe87bf00a2 0x66402b83010202) (w 0x15c0cc82fd08c6 0x1534217848480a3 0x1214083848a80af 0x242c47c41018c76)) (q (w 0xf843f8880303be 0x4043f587d707ae 0x41e188832f0656 0x226a02bc63b00ad) (w 0x33c245816d886e 0x1fac0c287b10672 0x41c3d0821f0c76 0x1443fc86430a16)))))) (q (q (q (q (q (w 0x66632387e1119a 0x1ffc0fec4a100ad 0x10dc4ba87b1030e 0x1443fc850b119a) (w 0x24d214bc17b0c86 0x180440388030b12 0x61c3d889750bf6 0x122c04c84a10ffe)) (q (w 0x1f5c4b08297090a 0x41c3d08199064e 0x233432387e10c76 0x190c02887f90a16) (w 0xcb43f541078622 0x17ec2b64199831e 0x16542c788071006 0xa5e46686390b0e))) (q (q (w 0x66414ec4a10ffd 0x121408083a18f42 0x1443fc850b0c76 0x40608387bf0c86) (w 0x1ffc0cc83310f41 0x5ec28584810a9a 0xcc43df4199885e 0x66424383a1020e)) (q (w 0x1efc321850b0c76 0x1443fc8101020e 0x24c0984101919a 0x5440b78155020f) (w 0x1fac4ba83bf087e 0x5ec0c3818f0f62 0x1ffc0bd81fc8333 0x1fe428581010332)))) (q (q (q (w 0x191432388cd00a2 0xf8440141018c86 0x1fe4466858f052e 0xf142b2419980a2) (w 0x12940b6848483fb 0x4043d082978c76 0x1443fc86430a16 0x32417f4101919a)) (q (w 0x108615989948743 0x1fe446686011135 0x1294242446380a2 0xa5c46645af8c76) (w 0x190c02887f90a16 0x23344b08934852f 0xc7432387e10c86 0x102a372c2970f42))) (q (q (w 0x264372840b8b12 0x1fe4285863b0916 0x118c401864300a2 0x1b94052898a9117) (w 0xf5c21b87f10332 0x1443fc88cd1116 0x1b9614b87a10c86 0x1443fc816d1199)) (q (w 0xc8c15d883082db 0xcce19988709117 0x8ac10683270615 0x1df406f86950dbe) (w 0xadc192864112a6 0x1fac19987bf03b6 0x201c3e683611116 0x1ec444d88cb0c0e))))) (q (q (q (q (w 0x5b42458099019e 0x233432387e10c76 0x190c02887f90a16 0x200c14b87a10202) (w 0x102c37287d708c6 0x1fe428584631006 0x18a080c64300a2 0xc8c412416d8d3e)) (q (w 0x1a6435f42978576 0x102e3c080fd0667 0x118e21b84a10909 0x118a34ac0cf0f61) (w 0x1443fc850b0c76 0x190c46681010ffe 0x40602887f91136 0x24d2231c0bd10d1))) (q (q (w 0x1ec43d0835d063a 0x1a6604c80bb016e 0x1efc1ad831b1269 0x2c48e81ed0f9a) (w 0x26423187d70d32 0x15cc2c3848b003e 0x18ec31c886307c2 0x142c46686470fc2)) (q (w 0x196c32180510ff2 0x25543f844638202 0x233449a81990d3f 0x190c02887f90a16) (w 0xc742d787a08dcb 0x1fe4321850b0dca 0x20ac17a45af80a2 0x201c18e85891057)))) (q (q (q (w 0x30c4b2866d0f42 0xd741a987b10fd6 0x40432d88cd0b5e 0x200c32387e10132) (w 0x16be02887f908c6 0x30c3d8835d0dc9 0x1fe432387e10132 0x259417a46e580a2)) (q (w 0xd4c34887eb0dda 0x1a6449a877701a6 0x40432d86e50c82 0x200c32387e10132) (w 0x1fc40cc83e308c6 0x23343eb85af07ae 0x1f5c4b480510ff2 0xc9443887be81a7))) (q (q (w 0x19bc3f541998622 0x37c3ff89430b5f 0x70404c89510ad2 0x22fc3e6836105fa) (w 0x1ec406880bd0016 0x1c1432387e1019e 0x1a5c35e87790d26 0x1efc2c886410efe)) (q (w 0x3243d0819910e2 0x1443fc810101a6 0x233434f84631006 0x1443fc86430a16) (w 0x19744aa88cc86c3 0x1a4602887f90202 0x6142d7c5af0ffd 0xca43df83050ad2))))))) (q (q (q (q (q (q (w 0x23e43c0870b0d7e 0xd8417d86910fe2 0x196c23180990332 0x1e8406787b10202) (w 0x1443fc80d30192 0x34e3bd86b88193 0x18a0ccc8ab0d79 0xb2c03542fb8dd2)) (q (w 0x4841a5430585b6 0x200a348c38b06c3 0x834117469383be 0x1a6647984788d2f) (w 0x228c36f469f8cae 0x1af6106830a8d73 0xbca35fc4e10ffd 0x155420f46df86be))) (q (q (w 0x1b961f789170afa 0x3f2374c4e108f1 0x1de2376c31d015a 0x218e2248641113a) (w 0x1952434c2b31049 0x207c320487186be 0x229a445c5890ba6 0xa8618583090542)) (q (w 0x227623284a3090d 0xbca451c31d0f41 0x171c33348a786a6 0x3f442d82f29157) (w 0x3ec41783a890b7 0x77c2c682309173 0x1cae39584169197 0x1faa42dc0a510b5)))) (q (q (q (w 0xda43f548cd86d6 0x13a432a48f38f62 0x24e6232848a9217 0x10f402d493d8a1e) (w 0x250e42c847880b7 0x11ac293495785e6 0x18fa4aec49b093a 0x1dcc38849618aae)) (q (w 0x1e0c33e80028e23 0x13c0d081548cfb 0x259612481c892c7 0x25d606f851d0931) (w 0x1bbc480c9010ca9 0x250a4c0c2f30ddf 0xc7417984d1015a 0x26261ba80ad130b))) (q (q (w 0xc3248fc037123d 0x106428b498b8432 0x16a42b645178a36 0xc6c377884e8a37) (w 0x1bbc178499186ea 0x183420e85128ddf 0xbb423c460d8876 0x1e243c587770c82)) (q (w 0xbb63c6877b0e6a 0x11d23bcc9010ef1 0x161c2ba8901878a 0x72c0f182ed0f3a) (w 0x26563c6877b0e6a 0xc224ccc5890ac1 0xe4043499b81ce 0x268e17083c29343))))) (q (q (q (q (w 0x22824d3c33112cd 0xe1c3da48a185c2 0x1b7c17c830903ae 0xcbc074810d0132) (w 0x19643c8870b0dea 0x6c426883750bb6 0xe3403542f9895e 0xec18489a9871e)) (q (w 0xbe418880e90222 0x221217cc4af0362 0xbe419b803f01d2 0xdf406f830c807f) (w 0x10d4218840685f3 0x186c489849c866f 0x1b9420f853308ba 0xfbc48b8337081e))) (q (q (w 0xfc3f54533895e 0x1e7201fc9890f42 0x26544cc8219126e 0x1e343bd87550f2a) (w 0x26441ba85db0cb2 0x12fc25e84968c37 0xfbc19b85130dcb 0x186c2d383378956)) (q (w 0x11c412c803f0c1a 0x1efc26889890c9a 0x1efa01fc4d11322 0x190418d860d92d6) (w 0x1fc419780e90b2a 0x1e2c3bb87eb0f42 0xdd42ed86590f12 0x201c4c484d1007e)))) (q (q (q (w 0x68c0d88516807f 0x1d5618d884e8c37 0x127401d821d11dd 0x3a4299832f1276) (w 0x168c255833707de 0xcde238864d0f42 0x1e0438586f50ea9 0x14ce1ba831b11ea)) (q (w 0x14cc19789670f7d 0x1fac19b87a10fe2 0x268201fc989007e 0x192420f4337809e) (w 0x10f402785188a67 0x19c41e14519810e 0x117e22f884c8f13 0x1e7626084c3069d))) (q (q (w 0x10f40a588df0501 0x213628b879d0a26 0x1e74426843b0a25 0x1ac123834a909b) (w 0x145c4268141032e 0x21c417686ee909b 0x1a8a477c59706be 0x24dc3e446a38eca)) (q (w 0x2626390870c92cf 0x2214089809101b5 0x13425e854b075e 0xec0438519009e) (w 0x36e257861b08ba 0x1f82089c3ef0939 0x26021d7c4d110e2 0x2182257c377015e)))))) (q (q (q (q (q (w 0x22c4090834b049a 0x221616d82cb00d6 0x52c14281231239 0x1a743c186ca932b) (w 0x51c42646cb80c6 0xd7c3d34147834e 0x5c28c47a786ee 0xf142fc85748a33)) (q (w 0x146628c82849333 0x82a4a1c94305e9 0x10c442689950a32 0x10ec14089590386) (w 0x70e0a38513087a 0xcb40e180991285 0x25640e581470776 0x144c21d84d105d6))) (q (q (w 0x193423883870f3a 0x250c0ef8800828f 0x52c13680990ae6 0x65c09086910c72) (w 0xb6c3de806b11da 0x51c16e82d50596 0x10f421d843509a2 0x11c41c3879d0a26)) (q (w 0x2b44a141c38c9a 0x9f426189268a33 0x2640e5814b050a 0x1f841af89810dde) (w 0x13444d481a7009e 0x213605689808ddf 0x26ae3d0899586be 0x26543cf49ad8fc2)))) (q (q (q (w 0xcbc4d647df8fbe 0x186c4d649af8776 0x193423884d1135e 0x26be3f581c30dde) (w 0x1f7c4d8c32f1335 0xb2c16d806b1352 0x13440e189af05ba 0x1e520e1c9690fd6)) (q (w 0x1ba23efc79711de 0x19043bb878b0e66 0x26041af87b50b2e 0x24d2399c7df015a) (w 0x1f7e1af80ad0b2e 0x1ccc3ed879b0f72 0x1f6e196832f0e67 0x1ac3998217060d))) (q (q (w 0xeec30d81a7032e 0x13440a386ef0fb6 0x70c3f5864d08e2 0xbb4328414792d2) (w 0x250c40185d30b12 0x52c21a80990ae6 0x249c136826f0a26 0x484348879d0c72)) (q (w 0x65c4d484d111da 0xb6c326847100d6 0x266c39946ef8596 0x1ac4d486ef0fb6) (w 0xb6c16582d509a2 0x1ac4d4899a8ddf 0xc4418e831b0f2a 0xb5416582db0dde))))) (q (q (q (q (w 0x51e3f581c3028e 0x19240e1c24d0699 0x1cce1c387e08ddf 0x52c3edc04f1351) (w 0xd0436f81150132 0x1e4c38586f70dea 0xd7c43887870f22 0xdf40d584d10e66)) (q (w 0x1ed419b89a88e67 0x240a19bc3870f2e 0x9f404c85c70396 0x8f43ed814b0502) (w 0x1bdc1a0833f022a 0xd7c43887870f26 0xc6c1e1853d066e 0xdf43998311063a))) (q (q (w 0x218229ec1ab09a2 0xcbc4d587e10dde 0x134429e83bb0622 0x50c086453d8356) (w 0x1f82073c0e702f2 0x1aa0bcc53d110a 0xefc29d853501ce 0x1e52073c1ab065e)) (q (w 0x39c4d5831d0636 0xb6c4d4817909a2 0x1fac29e82d50596 0xc744ab40e7828e) (w 0x1edc18d84ae828f 0x13444c28799134e 0x39c3d480af06ee 0x14d634c865482f3)))) (q (q (q (w 0xbda29dc32f0f11 0x1fc4057859505da 0x1c2c37a88070f62 0x36c29d83af0f22) (w 0x186c28b84d105d6 0xe1c3d3864d08e2 0x186c19783bb1352 0x51a06dc64d08e2)) (q (w 0xe1c3d387a1015a 0x14fc1de414789a2 0xddc4c042ed8776 0xbde3d087b1015a) (w 0x145c26882ed0622 0x36c0a3864d08e2 0x10ec21e828081b7 0xbb61978308828f))) (q (q (w 0xb6c4d489b100d5 0xbda06dc0db0596 0x3bc18442f79146 0x36c26882f6875f) (w 0x1dda06dc0e702f2 0x1aa073c641131a 0xb3c1df8179832e 0x36c3e642f785c2)) (q (w 0xd1c13e403f807e 0x17c420f40db82a2 0x117a29ec6050a77 0x19241a6445f8076) (w 0x54446f827c8a7f 0xd3409285328c37 0xd3213ac2750696 0xb3403546998492))))))))) (q (q (q (q (q (q (q (q (w 0x192c1a742cd85be 0x154005841f0246 0x25641428249049a 0x10cc04346f584fe) (w 0x170406c841f002a 0x54413e81250246 0x9d230dc61b02aa 0x13b4257427580b2)) (q (w 0x7c09180d8895f 0x36c399c15502a2 0x13b44c040db809e 0x9d430d478986ee) (w 0x4941a542758dea 0x1ccc02c8271083e 0xc2213ac6ef04ea 0x2640a7461b81da))) (q (q (w 0xce418347338dd2 0x1e5e04188a88f2b 0x1bda3ccc4e11285 0x20a42b347b78f26) (w 0x164447a83c70efa 0x1ed43ee87d903be 0x16442cb88008f6b 0xd7c35f89808fb3)) (q (w 0x17e422f89a10f6a 0xf0c32686730c5e 0x107441d85c70132 0xe3c4b180b30262) (w 0xe341c3803f02a2 0xcbc1dd89a9009e 0xe446e47b58fd6 0x18242a9863e8fb7)))) (q (q (q (w 0x20ec00587b50ce2 0x106420e84cd0996 0x54405980bf0262 0xe3c4d4804f12c6) (w 0xf0c1dd8387071a 0x1fac01f864d065e 0xc441c383ba8f6b 0xd0408a87328fbb)) (q (w 0x1e4c3bd86f70e6a 0x138443887870f1a 0xcdc4d087b906be 0x3c432686730c5e) (w 0x1efa19bc04f06fa 0x247413e81c50fb6 0x2c19b86710c12 0x4c420c841d1076))) (q (q (w 0x258c0a880b3017e 0x26a41c6838f009e 0xf0c18d864d0fba 0xfc3da83110776) (w 0x36c45840bf8fd6 0x95e12b827c81b7 0x9d219bc6810005 0xfc23882eb070e)) (q (w 0x26b213ac0bf0fd6 0x18be13a80bf0d7e 0x5440aa84c9020d 0xe3c4d4804f0a92) (w 0x95a083c6710782 0x4c4003801f083a 0x5440aa809301b2 0xe341c789a9009e))))) (q (q (q (q (w 0x1efc3ef880684af 0x18bc08387e10f42 0x9d412b83bb065a 0xbac238803f017e) (w 0x36c12b41078fd6 0x2fc08383110776 0x1fac01f847105d6 0x36e3518062817f)) (q (w 0x1ec2083c3ef0af9 0x1fac3ee84af017e 0x13b4057853484af 0x2fc12b87a70f62) (w 0x95e19688a4817f 0x251213ac3171209 0x13fc02b45498be6 0x18be253891480af))) (q (q (w 0x218a340c32512a1 0x1a3400146a38b2a 0xe34480028d1b 0x18a344c6a100c5) (w 0x1a94031469d8d3a 0x23e354808e80c7 0x6fa350c6d3037d 0x1b540df46a58da2)) (q (w 0x105e3948416837f 0x16ea25dc73d0975 0x1d642dd46a98eb6 0x1a963c986a48b77) (w 0x16ea25dc7930975 0x1dc438e45bb8f26 0x1b463b8876e8d7f 0x1aa2350c7710d41)))) (q (q (q (w 0x1d4438f46a98ee2 0x23e3c5808e8da7 0x1b8236ac70b0dcd 0x1e0c3a246e18e16) (w 0x1bde3c187608dcf 0x1c3a34ec7830d39 0x1e143a0470b8f0a 0xcde3c283368e1f)) (q (w 0x1c6238ec7850e45 0x1dcc35547198ee6 0x1b5e3b986d68d57 0xa389c7650e25) (w 0x1d2403140038e92 0x105e3a4841680c7 0x1aca34dc7010d35 0x1c0436d46b38e02))) (q (q (w 0x1bee38086fa8db7 0x1a02346c7010d19 0xc5c45946818b36 0x19fe0ae867e8e03) (w 0x17b614085ed083d 0xd42095c12b0015 0x1aa38fc4c30c96 0xb2c16d88b106c2)) (q (w 0xd601a80868597 0xd8609083930695 0x122a1c9c21b0015 0x122a391c43b086e) (w 0x1c8c0a382810872 0x494325892a8e47 0x151422d86748e53 0x14fc20f45458a8e)))))) (q (q (q (q (q (w 0x182414247338492 0xc12304c3e50046 0xe1c19783bb1336 0xac42e588828e6b) (w 0x1cf631d84868563 0xfb23a0c1db0461 0xc44a0468f8d1e 0x1914303841e8e8b)) (q (w 0x19a633286690c86 0x4c2393c2b30e4d 0x1d260aa81510172 0x5523a8c0b905fd) (w 0x1afc35d47598196 0x1d6e2f9841e8d77 0x166411847618c0e 0x63407e47658062))) (q (q (w 0xf1c2b2476f805a 0x11243b547718b26 0x18723b5c2b70bae 0x1dce2be85810546) (w 0x5ca3bdc2071295 0x149c24b4173814e 0x209c0b9478381de 0x1e2e0ed85608f0b)) (q (w 0x264c35b882712f1 0x1cb23c9c0a709c6 0x126a3d3c44f0e42 0x37c187449b8f06) (w 0xc123dac20d0f07 0x1f6e1e183bf071e 0xbc23eec85f05e9 0x17bc33347df911a)))) (q (q (q (w 0xa9430e48618c86 0x146e1ec851a90c7 0x1582442c4d308f1 0xe3c16948a38b92) (w 0x22a61008302914b 0x228c2b383cd0e39 0x1b2e36581949167 0x11e423d842907a5)) (q (w 0x11e246ec69d0e1a 0x58c07b48df896a 0x62c1d348ef82fa 0x180c3334903857a) (w 0x24563e68803120b 0x24764a382f503be 0x1fac493c66d100d 0x1ddc32085971283))) (q (q (w 0x24763eb891d1036 0x250e156837f0745 0x401480e301f1 0x36c38686af07a6) (w 0xe041d240018d3a 0x250c000894582fa 0x20f4381847b0852 0x206c2c8859b129e)) (q (w 0x229c49a89570de6 0x3f24a5c32506a6 0x1bcc016818b129e 0x24743eb88a71296) (w 0x1f5a48ec051064a 0x12ea48ec91d015a 0x12ee08c84db11be 0x137c23e84230a61))))) (q (q (q (q (w 0x1ab4360871d023a 0x11f6442808d01c6 0x136e23c842908f5 0x4e01480130461) (w 0x137e30888ab0c49 0x112411782930c4d 0x1b443c086e10062 0xe9a360c2af0efa)) (q (w 0xdea4a5c2ad06fe 0x254637d868d0482 0x18a4149855d0455 0x18924b1c2af0c4e) (w 0xa4414a822b0aba 0x8fc1bd4969855e 0x11f44b483450682 0xf4c4b1852b01ee))) (q (q (w 0x5b437d870d0d82 0x221438e872b0e42 0x1d3c37087750f6e 0xccc3be86d10efe) (w 0xc942cb86410f02 0x189411280f8847f 0xcfc1a085b9011a 0x7440ed833706f6)) (q (w 0x24fa1bdc8a30b92 0xe0c1bd83d30062 0x1a3c37c870d0dfe 0xdee34e806302da) (w 0x8fc1bd82af09bd 0x1dd43db805105d6 0x1ddc44f87810666 0x1df4368877f0da6)))) (q (q (q (w 0x8fe19285970c82 0xf3c1e482af0001 0x1b84199823f0026 0x25042cb86410f02) (w 0x5cc23d8479064a 0x187c33c401389b6 0x1484297423f872a 0x36c3968747089e)) (q (w 0x1d3c1bdc94b0d3a 0xe0e3c0877f0e12 0x1484227874f0a5d 0xe9c373872f0e0e) (w 0xf4c1bf870d0e16 0x19042c882290002 0xc941dc80fd0706 0x23d41bd4383831e))) (q (q (w 0x34c383877f0e9a 0x63c1928383129e 0x1c1c3a6837a8707 0xf2407e894f01a6) (w 0x63c11f83830052 0x221429483250026 0x1902009c4db08f6 0x225c320423f90da)) (q (w 0xf4a1bdc597057e 0x171c39885610e22 0x8a42978667089e 0xee407e88ef044a) (w 0xccc44f874f074e 0x1e043bb877f0e12 0x90c0df438382fe 0x88c297867d0e9e))))))) (q (q (q (q (q (q (w 0x3f447780e1044e 0x23a0dfc17f12f6 0x14bc33e833d02c6 0x1c1c3a68243074a) (w 0x1adc4a780d30b76 0x184c22781bf0d6a 0x171c37b87210e5e 0xf4c333870d0e16)) (q (w 0xe0c32088f50b22 0xe041bd806100a2 0x24520dfc32502fe 0x3f44a787070e4e) (w 0xe040df8029079e 0x6fe0bf8051064a 0x16e445182250c49 0x171c38a872b07a6))) (q (q (w 0x3f4014866712a2 0x1b441a083450772 0x57c3db8333113e 0x1ddc3be816101c2) (w 0x19044a987750f02 0x5fc0df89410b2e 0x11ec0b984db0026 0x1441758325110a)) (q (w 0x6fe1aa89148027 0x3f411482238752 0x16442cb8941031e 0x1c24199877f0c82) (w 0xc94009873b107a 0x1134314401380a2 0x1a74333872d0b8e 0xafc1dc837b06fe)))) (q (q (q (w 0x1e04199877d0da2 0x89e19285970c82 0x19fc2ae825d0bcd 0x18541a186250c4e) (w 0x1d9c2778415096e 0x1a74031873f0eba 0xcf615f837f0736 0x1d0c06d86110d0d)) (q (w 0x1d9c30a438389de 0xd1414783c980c6 0x18941c18415096e 0x61419e86670b8e) (w 0x11e423d84db044e 0x1dd43db82bf00a2 0x1e043be86d10dc2 0x89e19285970c82))) (q (q (w 0xa3e212842308ed 0xc941c0817d06f5 0x1ffa113c227067b 0x109640383838cd6) (w 0x1faa23ec66f0ffd 0x1ddc23e8827044e 0x4c21285970c82 0xaf41114013864a)) (q (w 0x19042c885971282 0x1dbc4a787070efe 0x88e0288325031a 0x1fac320818b0815) (w 0x88c212847d0b2e 0x24741928013005a 0x9ec0aa87ae8027 0x259c3e242238406))))) (q (q (q (q (w 0x72c2e385610446 0x8ac118820d0062 0xd5433383010396 0x1440538099104a) (w 0x1ddc44f87810dc2 0x2452111c3250c82 0x72c33385c70ac2 0x227c11182b30602)) (q (w 0x63c19286410eee 0x2452111c09900a2 0x11c2e381cb04d6 0x1ec40aa86670602) (w 0x89e1d487031126 0x6fc11382b31229 0x6fc2c88222837f 0x29c04c8325031e))) (q (q (w 0x147c29641bf80a2 0x1a0c26986890447 0x16e44a881bd0e56 0x1f0c149826704d6) (w 0x72c023827b0456 0xbac3d4830102aa 0xc9c17f40478b8e 0x89e13d8300837b)) (q (w 0x189422381bd008d 0x14433385c70c52 0x1d3c3c086e10daa 0x19043be86d10efe) (w 0xc02023c9410b2e 0x11c07a82310396 0x1b84055809f0132 0x25042cb86410f02)))) (q (q (q (w 0x11e05381bf064a 0x1ec43e6822702a9 0x18a42258046844f 0x199c2e38227056e) (w 0x165c320877d0da2 0xc9402881bf1282 0x1852023c0a70132 0x1cb43b3844d0826)) (q (w 0x8ac149869d00c6 0x72c31486250eca 0x6fe33383010b8e 0x10fc00d806d00b9) (w 0x199c18081bf04f6 0x1b8436887b102aa 0xafc19e87810efa 0x11f42cb87eb0c82))) (q (q (w 0x6fe1928051084a 0x89e11880f5074d 0x2640538047037d 0x2a009c91d0026) (w 0x6fe05c80478196 0x36115800d045d 0x99e0f78959083d 0x3f2009c0130f41)) (q (w 0x1582135c02d0316 0x4c3f0427b83a2 0x102e02886648027 0x3f2209c7850e05) (w 0x1af20c1c02d0306 0x8c221fc22d01be 0x61441242b5856a 0x112e2fa8660888f)))))) (q (q (q (q (q (w 0x4e00981010cc9 0x1a403282e904cd 0x2e406581310016 0x107c02c815502a2) (w 0x4e00987f880d3 0x1132133c357088d 0x18a414984479096 0xa4c1e444d38c4a)) (q (w 0x3cc08d808e8793 0x83c1d382270d06 0x1cc4396869d06fe 0xb41e48627089a) (w 0x1d9411582310052 0x105420882bf064a 0x27c070895281e7 0x83e29486728237))) (q (q (w 0x1c72113c08d0685 0xf2645188b30baa 0x202220ac0990379 0x1ed411740138026) (w 0x90c1e685e489b7 0x6ec11744df8aca 0x78411841bb8462 0x154c2b944ef8052)) (q (w 0x136c07d452b87ce 0x1576014895e89b7 0xc9c1e188a5077d 0x107c235863e8b77) (w 0x4e00987be8b93 0xc042b98099108d 0x172c26c88828bab 0x250c32986550bb2)))) (q (q (q (w 0x1ddc0c58709106a 0x190419e88250f02 0x179e1ac82bf064a 0x79c0e4820d0019) (w 0x154400581b90496 0xc0403480b90196 0x1f1c25980f30406 0x17642e586d70e3a)) (q (w 0x1a240b685c70bb6 0x20d436889430ca6 0x1eac0c587090dc2 0x1e043bb877d0fea) (w 0x222c19e8267104a 0xe5430f83250c82 0xbac2f38359057e 0x153c2cf856e801b))) (q (q (w 0x19ec294800c80d3 0x3630f864d072a 0x1c7407086110d39 0x1cc4397872d0d06) (w 0x3ce3148625089a 0x3cc0dcc2250ac1 0x254c07e8029005a 0x227c3c083330772)) (q (w 0x19043be86d10eee 0x184438e41e7864a 0x99e0ca86cb0d9a 0x1134398808f0d05) (w 0x99c0ad81590d02 0x13bc314862500ea 0x1b443c086e10eee 0x23e19286410efa))))) (q (q (q (q (w 0x1b2c0ad81b901f1 0x23e04782af0582 0x1c540dcc3d308f5 0xabc46e811b0d1a) (w 0x11542b940f381e6 0x19d208dc5c70c9e 0x115630f833d8c9a 0x1ddc44f827b03cd)) (q (w 0x157a0f3c3250c82 0x227c0f384ef88e6 0x13ac19286410eee 0x174c32884e109b2) (w 0xc943208777106a 0xf4a309c80303cf 0xee407e84770052 0x1e04199808e88ef))) (q (q (w 0x19043bb889f04f6 0x227c047c4ef064a 0x13ac19286410eee 0x174c32884e109b2) (w 0xc943208777106a 0x13be309880306ca 0x3ca0dcc70d0371 0x1df43688777104e)) (q (w 0xb401489530772 0x19043c0833301fa 0x57c1a240f3864a 0x884352461382c2) (w 0x1cb42268629044a 0x1aa430886130d3a 0x1dd43db80f30486 0x254c1dc877d0da2)))) (q (q (q (w 0x1e0419980fd005a 0x6e2079c3250c82 0x209c07981b98e42 0x3f401483b90eee) (w 0xc9432087810666 0x2c05c87a481e7 0xbf4103820303e6 0xd12308c327037a)) (q (w 0x99c2dc815d02b2 0x1b443ba87b70c4a 0x56619286410efa 0x99e16080750c51) (w 0xd1627585d90ca1 0xd8c22a861109dd 0x9dc1dd445586ca 0x79c07942778606))) (q (q (w 0x20d432884d9068a 0x3ce19286410eee 0x32c00585530ba9 0x80c277c3010172) (w 0x6e22dcc7c30f52 0x184440141b98052 0x1ddc41388030b72 0x176c27683250c82)) (q (w 0x222c32986550b8e 0x19043bb883508aa 0xebc1824455864a 0x26a413b45b98776) (w 0x1fe213bc04f064e 0x36009800d08aa 0x1cb4018845107f1 0xe0434e80010d1e)))))))) (q (q (q (q (q (q (w 0xc94135833f08f6 0x16a44ac83e68003 0x154c2b9856f0c62 0xc0405c80cb0016) (w 0x201c3e687b10406 0x171c2e885cd1006 0x11560c583a888a3 0x251444185d5857a)) (q (w 0x13b421684d908a2 0xd644a186530caa 0x20d43c08709064a 0x154c00544518eee) (w 0x26405c80cb0236 0x1faa08dc2030602 0x1146192864108a2 0x13843ff8671100d))) (q (q (w 0x1ddc41a86510ce7 0x39a33dc3250c82 0x9dc0aa467f864a 0x1aa63d887cd0d13) (w 0x1ad604c836506c6 0x178c35ec4170ebd 0x18c37582c68bc7 0x193c35a867e8d97)) (q (w 0x19c43ff467b8cf6 0x19ec33986548cff 0x19043bb883508a2 0x4c00687f9064a) (w 0xd641af87ce801b 0x23ec2f387ce88a3 0x19043c0885f08a2 0xd7c3eb4673864a)))) (q (q (q (w 0x1ad647d87d68cf7 0x19043c0885f0cf6 0xb1c0dd46d7864a 0x5b403183370dd6) (w 0x2a40e7833680c7 0x1b7c178816d013a 0x217c4a189450baa 0x1902163c35f0e12)) (q (w 0xb1e3f282c70f02 0xd0c1a0828d0489 0x1a0c3718725096e 0x2a40e7842d0006) (w 0xbc44388653013a 0x217c41a89470dbe 0x1dd43c087770f6e 0x1b5c3fc400386be))) (q (q (w 0x1592006c013001a 0x78644f83cf03c2 0x1e82122c20305f9 0xf1c23d400d801a) (w 0x155c10d857e896f 0x3600687e08daf 0x194c371c3590fd5 0x19043bb88350026)) (q (w 0x13bc3d446e7864a 0x19043bb882709da 0x1f9c10185c7064a 0x179c2ed87c30ba6) (w 0xd9408d87a889df 0x1f9c3e184ef0caa 0x209c2f385d30bb6 0xc943208777106a))))) (q (q (q (q (w 0x63db80008237 0x404f811d0685 0x36c2db85cd0d86 0x193c3db80019106) (w 0x13ac26c84e109da 0x1c242ea8943128a 0x1dfc369811b0c9e 0x1e041998777104e)) (q (w 0x1fac19286410eea 0x6e208dc0130dce 0x47619280fd0772 0x4c08d86e30ca9) (w 0xc943208777106a 0x227c04781e68237 0x1364270865306ca 0x1ddc41a865109d6))) (q (q (w 0xf0a047c3250c82 0x56415381b9864e 0xd941ca80f304ce 0x13ac26c84e10ca6) (w 0x1b443bb88350ca2 0x56619286410efa 0x79e34486110f5d 0x2640f386110f91)) (q (w 0xe54047815903cf 0x20d4329836506c6 0x23e19286410eee 0x1a0422686150c45) (w 0x1d8c0ca806102b6 0x1c7413386cd0e5e 0x1384329836501e6 0x20d432884eb09b2)))) (q (q (q (w 0x19043be86d10eee 0x157c0f34061864a 0x227c047806108e6 0x194c1b28363072a) (w 0x19043bb88350ca2 0xb744034061864a 0x23e19383c30f9a 0xc94340815b0771)) (q (w 0xd8c030808e81e7 0x19043bb88350ca6 0x3cc1e94061864a 0x474366870d032a) (w 0x3e2079c71d0e42 0x3cc014819502b6 0x1c743668325023a 0xb0430a862681e7))) (q (q (w 0x1d8c079807500be 0x1b4423d871d023a 0x1e0419983950efa 0xc943208777104e) (w 0x3ce079847a80eb 0x13b427084d900e9 0x11e42ec85d30b96 0xc943208777104e)) (q (w 0x29c04c86a880eb 0x23a03ac0750bb6 0x215a0acc0610bbe 0xa2c115419586ca) (w 0x89c34141e78526 0x8c407c825d03b2 0x3cc039802d0376 0x1dd43db8725023a)))))) (q (q (q (q (q (w 0x209c3c083330dc2 0x174419286410eee 0x138426c84eb011e 0x65403083950c9e) (w 0xc943208777106a 0x1ddc413847902b2 0x1d420a83250c82 0x4c006811b00c2)) (q (w 0xdf442440618ff2 0x16dc2e8833f0f8e 0x56c0b1852c80eb 0x18603087a0811f) (w 0x17544a189450001 0x1f3c27084d909d6 0x23ec0ca86550ca6 0x217c41388350da6))) (q (q (w 0x1dfc3db87090666 0x19043ba87810eee 0x622883250ce6 0xc9400082c70fa1) (w 0x4c030867a8003 0x19043c0885f0d6a 0x194a079c061064a 0xc41a811b8b96)) (q (w 0xc94320835f0eee 0x20d403a8652823b 0x1dd43bb80030f6e 0xd7c08e87f70c82) (w 0xc9400080f30fa2 0x1e840308013001a 0xb6c35340018fc2 0x3610180688007)))) (q (q (q (w 0x1f8c3f487c30bf2 0x1861ac83630fce 0x11ec1e2854f0ae1 0x1d6101899d0132) (w 0x14c423a8423089d 0x200a079c18f09c2 0x161c3c688f100ea 0x343f740758b22)) (q (w 0x153c422400d9002 0x340acc803023b 0x161c03a86530b8e 0x16442cd859700c2) (w 0xf7c03c8040801b 0x101c20785250e92 0x129c1f78545122e 0x200c33b87f108b6))) (q (q (w 0x1d632684ed0f62 0x17544a2884b01e5 0x17544a2868480f3 0xa343e687eb0482) (w 0x53c08a83430682 0x29c04f80ab0f62 0x1c2403a869f0132 0x194c3c387910f6e)) (q (w 0x166c2cb80610b0e 0x1d20ddc3250b22 0x16442cd833d0b0e 0x15b203ac0130002) (w 0x1e34478854f1202 0x171c40180750caa 0x1842c3833d0376 0x342c8859b0b2e))))) (q (q (q (q (w 0x1fb2006c0130002 0x129c2a6407587de 0x6ee3ff87f108b6 0x165c40384e10b36) (w 0x1fac03c81ba844f 0x4541a18341051a 0x26405387b1029e 0x1c24478874f08f2)) (q (w 0x1e443c6878f0f6e 0x201c11386550f0e 0x165c0308325001a 0x4c00085910b36) (w 0x1054374400d8f42 0x18632a878d11e2 0x1f3203cc58702b1 0x186270806106c6))) (q (q (w 0x201c33880790ffe 0x6e203cc5910b2e 0x1840dd415985ba 0x166c403807902b2) (w 0x4c000800d0b2e 0xf6420f400d8ff2 0x15f448b84070c2e 0x153c22d84a707de)) (q (w 0x171c2b640618fe2 0x1e344bb8653078a 0x1b7c3798821107a 0x2004056835f0a9e) (w 0x1843ff40798faa 0x26520acc8030b0e 0x1e40ac87d709c2 0x165c19285870b36)))) (q (q (w 0x343fc87a10b22 0x63f080010026 0x20e2006c87b0ca9 0xafc435407989c2) (w 0x6e605c830082b3 0x89e076846d116d 0x1e2a12ec5531089 0xb741e142678bbe)) (w 0x194c41f82f08517 0x184a149c5d303be 0x2418482 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033769),(1,8707732492637753811089),(6,37782326356633689153470496),(9,66498742336053757865033852),(26,62870636635070970534658181),(31,995364242830393397),(35,815240603533222034),(40,16980598869),(43,77380513734289947086135456),(45,995381289220677764),(48,1085495068914884680),(49,27039029273920921300669617121026153939164301688836),(52,129757741654180),(58,123158657761352),(60,309514329408709984077557989401),(71,1585320401322631191),(95,53199119357137852752724021),(100,16980598933),(105,3449113),(109,220455168622608),(115,468424944486121492),(121,479174071629701361171314466984464421691408),(127,12953493668),(128,17181942011),(130,12148121769),(131,130857454813385),(137,122060287844502),(141,1711436585461702716),(142,1085495068914524333),(149,986391133604241540),(163,995408229403304106),(172,792315779695394465558586171417),(182,215507366297616),(184,15034212507),(185,1531277205324406809),(188,869290396399935632),(193,84626873593023827017891857),(202,1711436583582261277),(204,3121433),(206,123706736386201),(207,123708011561121),(218,12148088876),(220,99516809453715),(221,9445818454206503977032),(222,12953493652),(223,99516675235989),(225,1126029112211103917),(240,15385052987366054371333),(243,89464606297072073175277604),(245,101167217844387),(253,99517145063570),(254,1603389776219381796),(263,141304157569121),(265,104465954054307),(273,12986944727639021322271),(275,14497161363),(287,28253683768),(288,11584821015408973963287),(290,125906430894253),(299,1044941228167471240),(302,8892375604547783336099),(307,13134644787616005070889),(309,84627205701977745270145041),(314,1387144423317872676),(315,58337349296971247539880077),(317,13134568226422339739683),(325,9445818439364708245664),(327,1531270607986597908),(329,37783101282014371540017193),(331,34155991619647569920262169),(334,14564368480),(336,101165875511440),(344,2535581007851886639676755439501328),(346,732891937394493123879929782280),(356,1387199398697934868),(357,7121285482900595490973),(358,132503030833310),(360,1085464828318040208),(361,132504104607902),(371,1139548708931281097),(374,106115624018070),(379,77378373754333815217922205),(380,101166210342935),(381,167678610489360),(386,106114751766686),(409,3547417),(411,216056316706820),(418,1711436585461522509),(432,102815747006621),(445,4169256928722756640800),(449,141304224686176),(456,137451504263341),(457,11208376452),(464,117110337872025),(471,12752191647),(476,84627500849882925092773908),(484,973128469445687188618243383332),(506,27918139448),(517,140754468700245),(521,1445708812404367385),(523,222658218901580),(528,2693517401725742686240),(530,141304223629408),(543,732916117681822387135441985544),(547,29017208385604198326321168),(549,9445872513900143747292),(554,96716463916146683407441937),(559,596747853952022052270171693201),(561,16980599013),(571,3791567736222743791548801064851199639081394196),(574,141304224292960),(589,1008926177795653830),(599,562996686424023069),(603,1531279404348022804),(605,124834135071054884078067732),(617,500914421643819637894367853433639535886352),(621,49187115389179558831165582860662022152),(623,33253131950722045235819658856919021496438337339427),(645,139103926198485),(651,1135030266232471708),(652,3394583746320766631961),(653,8892393618949312979145),(661,584376917368210758811641995396),(665,138003340689595),(666,563000536660934676),(669,1067479020399591597),(670,130307497607341),(671,129205368479914),(676,9335110950025413558412),(686,732891937394506636878170759173),(692,693275741144415467583658205204),(709,107598567396306945705582628),(727,141304223498304),(732,869299194036592800),(733,1153054008711487648),(740,137454658797772),(746,96716463916146682937679889),(753,33853944816854227697106988),(758,72845824331028637758603404),(772,41875550224950047609983005364206010501),(774,12349259816),(781,12752191635),(791,8560320698225253753030),(820,140754468700333),(830,213857293451268),(831,141303418986592),(832,328785314464317460),(833,218255339962372),(835,220459195646028),(837,3318039),(838,224852409729028),(839,39035750039568),(840,869297543829512349),(841,125347882672165),(842,117110136283164),(843,89466672332408328712167432),(844,1126004372998037667),(845,3350797),(846,213858098855952),(848,1914052933927075875),(849,4169401060404647886880),(850,1860009738398629923),(851,8707655931444088512657),(853,3252501),(856,1139548160853287085),(857,3350807),(860,2531625),(861,2695449),(862,200667986346060),(863,3481929),(864,7646748226461208552894461410353177),(866,3416349),(868,3547421),(869,33852284353152725176008720),(872,3481969),(873,3514697),(874,3547437),(875,15973810339),(877,3350823),(878,2924841),(879,11363757331797856657428),(880,3547433),(882,121510733480134),(884,1531292599292960788),(886,10330559516384881221640),(887,129205368479917),(890,71333633962281029889982621),(896,31435797858563760620740644),(900,3547457),(901,3219781),(903,3219805),(904,3252549),(905,3285317),(908,3252551),(910,216061149134924),(911,121510733242538),(913,64383048450324653810204820),(914,217710416576588),(916,120409476784285),(917,224307486343244),(921,8043699254927503499427),(922,869297544030847129),(923,3837377677627759034388),(924,12752191641),(926,1130524467246309524),(928,732891939054749633958585376776),(930,99136086609449551411879961),(935,3514721),(936,101167217746067),(937,3088681),(938,1387141674136084521),(939,12987016787981905764384),(940,8117382631936224231557),(941,1139541012484030637),(944,139104127500461),(946,732894658104826098746225098777),(949,2292169807269766059423063941128228),(951,84628386293598462681448465),(952,13134536690777708634148),(953,1080992569000476870),(956,207266331197500),(957,8560320698774204096645),(961,12752044055),(964,4612068855185596981268),(965,13134568226422339772457),(969,250093207523047756379608817689),(970,7084405507200990363800),(971,12819243169),(972,37782510914144219571716116),(974,121510733267131),(979,33853834064321745101848592),(987,3383611),(997,797230050293841964),(1004,131956697014313),(1005,1153027619828375712),(1006,1950089428534067220),(1007,1445688469493293092),(1029,96718234826099057001693229),(1030,8449599696438547857609),(1031,12987016787980898795549),(1032,139103926198429),(1033,94019318333572),(1034,1531279404817883209),(1035,1085468677078589576),(1036,71333670855769177309012108),(1037,3416373),(1038,3088693),(1039,207266331328572),(1040,3449141),(1041,3911115109376611991556),(1042,3837215534296473141280),(1043,3416405),(1044,3481957),(1045,468405151129174036),(1046,1391671665465532452),(1047,2629913),(1048,31435650271097623081779229),(1049,1026915284316102803),(1050,3416445),(1051,3121473),(1053,71335257271255916770336908),(1054,3514709),(1056,11363649245956555579433),(1057,8892375604550803234980),(1061,185270796533776),(1062,37782326446705681700921369),(1063,11363464596172608741417),(1064,12987070831177568092189),(1065,117110136406173),(1066,574473397570418527482049511557),(1067,1711436583582269469),(1068,2793781),(1069,18135953568264067473416200),(1070,122060287942854),(1071,3547445),(1072,139103993372892),(1073,131957436268735),(1074,1139548160517644445),(1075,1031423831544447122),(1076,31434469656956707772112928),(1078,3449209),(1079,139103389237435),(1080,1711436584052023349),(1081,96716463925149484145967129),(1082,117110337872019),(1083,118761551610006),(1084,1715924790651093024),(1086,9335065929974743187604),(1087,1153060609606721693),(1088,8302007727800892760212),(1089,3911115109377417396240),(1090,1531277205727518740),(1091,3449189),(1092,3088725),(1093,563012082606768184),(1094,2629941),(1095,1153060609606852781),(1096,101167217713299),(1097,3416365),(1098,127558517072038),(1100,1062975421309100233),(1101,140754468831445),(1102,120960574890132),(1103,3416421),(1104,106114751733918),(1105,13134590746069945851940),(1107,11363487115820214427668),(1108,828761848849531013),(1109,139104999932013),(1110,869295894897672342),(1111,2924885),(1112,106115691405456),(1114,31435797858558812415623188),(1115,118761350307990),(1116,160950341060645181805954252808),(1117,1153060609606656197),(1118,9335137996365948010660),(1119,101167217877155),(1120,99517413482644),(1121,129757943210180),(1122,11400380604517389303840),(1123,1126002721985609872),(1124,106115422945430),(1125,732894659137843769623208861704),(1126,105561505374261),(1127,77379554481080115515695264),(1128,1126002721985650832),(1129,16845856892),(1130,1053954475541373083),(1131,1139529467276009620),(1132,1139529467276009625),(1133,1126002722790989978),(1135,1531276106215890964),(1136,1157563109051465915),(1137,1697914240901873700),(1138,210470360815795071778252128276),(1139,122059885191318),(1140,8707908163813708046537),(1141,137451504132253),(1142,1126002722790940816),(1143,84628312547162811229478932),(1144,3449173),(1145,105563585749045),(1146,206713085427753),(1147,31435797858561011640344612),(1148,206723487440952),(1149,11363577188362517651481),(1150,1044953874295996566),(1151,1126031864278917307),(1153,96716463925153882192420881),(1154,1139548160047939757),(1155,14094508185),(1156,131403519107230),(1157,1711436584387575837),(1158,1085496718383685828),(1159,131407411953874),(1160,72846082657525256311808153),(1161,95667780509840),(1162,1139548159442976812),(1163,123709756735686),(1164,8560320698775009304709),(1165,1139531116543770772),(1167,70126147051758942621581445),(1168,283758665448800272),(1169,995382389537726610),(1170,995382389537726613),(1171,141304224292976),(1172,11363757330148387823652),(1173,137451907014810),(1174,1697890048626040868),(1175,1153060609002930373),(1176,1445714860993978404),(1177,8449437544858776813732),(1178,468407350353895444),(1179,15369576614),(1180,120960574849172),(1181,12349391001),(1182,1139527816867717268),(1184,141304223629376),(1187,11363460092572981370921),(1188,1391681011582730300),(1190,3481897),(1191,3514649),(1193,3837174986504583430164),(1194,1130524467044917449),(1195,3394583748519991353364),(1196,8707786537483153735837),(1197,8707894651364686012580),(1198,1008925077075640470),(1200,16778936483),(1202,8338770589565932830883),(1205,12349415574),(1206,140754467790941),(1207,107603843818135622947414052),(1208,32644834507258870775586852),(1209,8117436673482216865932),(1210,118761349439511),(1211,1531270607113986073),(1213,84628386334139105665007636),(1214,2433305),(1215,96716463925156082222342169),(1216,4612100382582213353492),(1217,12349513897),(1219,12349390995),(1220,178677753790540),(1221,104465954054294),(1222,229254349103124),(1223,154487558414356),(1224,563000534513328169),(1227,1085497267938148516),(1228,8892375604547246391365),(1230,125906229502100),(1231,15369412777),(1233,9445602261633785397393),(1234,125907034874009),(1235,1384601),(1236,12953575568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1809945,get4 s1809945 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1809945 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244a160c5cf0f15 0x26a41838309043a 0xd7417942c7865e 0x28c07e433d814a) (w 0x115c2a640a38052 0x841f4433f89fe 0x3dc4ba852c87d3 0x22d220ac94f0e9e)) (q (w 0xb42228c31903be 0x71412942d185ca 0xb96091834e84a7 0x22f2129c29b04a5) (w 0x404225429b8b56 0x115e2a785808897 0x13be18f82bf0ec9 0x1516118897d01f5))) (q (q (w 0x198c49786390ad9 0x17cc285457d8bea 0x11422d5c89b0cd2 0x22bc23a4451815a) (w 0x172e0d389a28b6f 0x35e06b800501b9 0xbca06ec18f10e5 0x166431345cf911a)) (q (w 0x119424245e78892 0x25740bb83ae8c23 0x143c455449d893a 0x188e1e389768c27) (w 0xc3a313c3050779 0xdbc1d1464f8436 0x19ce4c6874a8cd3 0xccc1d282f901f5)))) (q (q (q (w 0x21e432a42f98e12 0xac615886528cf7 0x2662342c3c708a1 0x26a431346898396) (w 0xc22313c1a7032e 0x274179469f82d2 0x121a354c16d066e 0xea235ac09909a2)) (q (w 0x1c92361c2bd0322 0x1954329842d09aa 0x1b8e26a86548d9b 0x1892373c1cb0469) (w 0x138429646eb8da2 0x72c2b846f7831e 0xbcc35a86548df3 0x1bee0c783a88d6b))) (q (q (w 0x15fa383c5d10ca5 0x41a38ac6170aaa 0x5e2390c6170aaa 0x17ec3334179834e) (w 0x167408e41a78a22 0x1c9e2ce88c2823b 0xf420eac1d50d05 0x1cda1e8c67d0e1a)) (q (w 0x1644415467d878e 0x137626e86548e1b 0xddc18e80a51301 0x129443b473f89d2) (w 0x2074494474381d2 0x194a3a4c1e30c82 0x27417a474b8b9a 0xcd4448474d83be))))) (q (q (q (q (w 0x7ce0f982fc8ec7 0x1d9e3f083650f61 0x160e2d383ef0b05 0x1e1615f83130745) (w 0x206c17847a586d6 0x7fc0f6800a8f53 0x7fe487861c83db 0x19ea3d5c3150749)) (q (w 0x1fc11c467b89d2 0x2410547b5846a 0x164c342420b800a 0x1fcc3dc87fb0d0b) (w 0x195203ac0750f36 0x5408847c389c2 0x86c18547c5821a 0x1f46250887c8f8f))) (q (q (w 0xae054802b01f9 0x1f8e0c7831f0771 0xef2339c6730a59 0x2f400547e5870e) (w 0x191c1a747e7890e 0x2c05c87ae8fd3 0x62427186728fdb 0x8ec01e89a88ce7)) (q (w 0x5c11d403d860e 0x20d432a47ef846a 0x20ae3a586cc9003 0x127a41cc12302a5) (w 0xef241fc46d01da 0x24400542f785ee 0x211624284870042 0x8e63da80430471)))) (q (q (q (w 0x1ed64d483af00d5 0x211e033804304ad 0xb3c42380170469 0x198a10bc257042e) (w 0x168422b42578bde 0xbdc2e589a888af 0x172e05d800a85ef 0xf610c85a70079)) (q (w 0x1ed22d6c5ad123d 0xf601e82e1059e 0x1612167c387060d 0x155c1c6846503fe) (w 0x12c20ffc2190426 0xb8624f849d08ca 0x21c22081410259 0x5c1368273069e))) (q (q (w 0x5e02680050046 0x2132026c31f02b1 0x15920acc4e106d6 0x198a0f2c3cb03ca) (w 0x20402047b58be6 0x211e12683508083 0x1aee1fc86bb01f5 0x23ca35cc6b905e1)) (q (w 0x2022424c1b1034a 0x21361b58367122a 0x53c02a81230015 0x17d4393486b82aa) (w 0x1c862d187208e4f 0x146a439c06511a1 0x153c44c451b8bee 0x21e62a7899690ef)))))) (q (q (q (q (q (w 0x1752135c31f04d5 0xd94485431f863e 0x85e196821686cb 0x21522eac3190e99) (w 0xc841bd45ad8b5a 0xbde19682f686f7 0xf23a6c63d1089 0x1664360403d865a)) (q (w 0x7600e86088d83 0xac22ccc5990ed5 0x106c30742b18586 0x11943e842c38c16) (w 0xcf618e833c8c13 0x166200ec3e30039 0x78c3e643e383b6 0x171c2fe856103c7))) (q (q (w 0x182e09281528b33 0x2592307c5930e81 0x162a3a0c55703d2 0x73c341458b8dba) (w 0xc8432041dd83ba 0x1dae1b587a88dbb 0x1abe06d86af01c5 0x14fa3d4c4fd0cc9)) (q (w 0x4941a7453f8b82 0x91c13e45c18c96 0x211641a86508fa3 0x21560c6802d01f5) (w 0x54243dc0550509 0x80c429487d824a 0x74c34186cc911b 0x142420541d38e0e)))) (q (q (q (w 0x1b361c4834a8817 0x165c448c8870ac1 0xcdc36c8210912f 0x159c13d82af0796) (w 0x1b8444f8765045a 0xc432087810eee 0x1d4c3b242af8b2e 0x11e236cc5970c82)) (q (w 0x2b423c4753813e 0x49432588da8ecb 0x54c03d805c9133 0x10ec332405d829e) (w 0x334244489b8cc6 0x174c2b348a587ba 0x12140a184888acf 0x22be0f788529157))) (q (q (w 0x17b614085ff0bd9 0x191c28787610ccd 0x192447648b39132 0x226402c804f083e) (w 0x2346286841e917b 0x22f444c82cd0bd9 0x9241a6835102de 0xdac3ef83a291b7)) (q (w 0x7c429e828291bb 0x10dc25088aa91e7 0xf0414085ed11c2 0x16434c863b060a) (w 0xd2c09088990e66 0x8543a048ab8492 0x122c20285b0842b 0x242409e857f0e7a))))) (q (q (q (q (w 0x30c3ca44058c76 0xb2c166840502aa 0x1e52202c34b0242 0x1c8c061813d1156) (w 0x18ec1a58215080a 0x155c399850d0d32 0x226412488bd11e6 0xfcc1e840c3915e)) (q (w 0x241c9400f801e 0x2022061c0c3000e 0x119431f43d19166 0x1fac46e87d687e7) (w 0xc8418d87ce880b 0x72c1be84048e47 0x101639185570392 0xdac2c689310f09))) (q (q (w 0xb2c20283d08e47 0x8543df88af054e 0xf46124821b0186 0x101640187230fd5) (w 0xa042e3837d070e 0x86c0e481cb07a2 0x226447980c30aae 0x85445e87bf0492)) (q (w 0x17b440388af0fae 0x226412488bd07a2 0x2022061c8b31012 0x1c8e14083d18ec2) (w 0x226412488bd0596 0xa0a3e7c7eb0e83 0x226412488bd07a2 0xf440f487be87a3)))) (q (q (q (w 0x55404c82f483d3 0x142433c86629157 0x187c3c0885f1156 0x165c32048ab8642) (w 0x22ac46ec3211167 0x234c3eb834d0f2e 0x9e40e587411012 0x92445e83d103de)) (q (w 0x22f439187cf03d2 0x201a0f4c8990492 0x236a1e8c64711b6 0x7a41e8880511a6) (w 0xf4614c861c83d3 0x1012391c6490c39 0x10162e986ef06fa 0x1e623a0c36b0525))) (q (q (w 0x1ff43cf80ad0632 0x1e5e3fb87d50f7a 0x138432887dd0f21 0x37c4a9479f815a) (w 0xc643cf87f88f7b 0xa042e387a10fae 0x1f3e3df827d0396 0xc6405687bd093d)) (q (w 0x1fcc3cd80750b1a 0x1f3c3fd87d30f72 0xe2434c863b0f2e 0x6ac0d181790a4e) (w 0x30c34881e902f6 0x7bc2f681cb11e6 0xb2c10a88bd04fa 0x55203ac8990492))))))) (q (q (q (q (q (q (w 0x1cd439980d9028e 0x9f40f78075070e 0x1c44c80090596 0x1d606188bd0492) (w 0x18ec15289070f29 0xfbc2c288ff0e46 0x22f42f6828100ea 0x86c0e481ef042a)) (q (w 0x36644c82490aae 0x193c18380e90671 0x1b5c47f8723054a 0xa042f680d90b62) (w 0x85444c88bd11e6 0x86c0e481ef00ea 0x1fea06cc2490aae 0x1efa24fc7f50f32))) (q (q (w 0x1f5c24f8807080a 0x144c18881550132 0x1254247854b0616 0x106c042863f0926) (w 0xf4448482e90e46 0x16c436b85810532 0x8540f4864d0cea 0x23cc0f781cb00ea)) (q (w 0x7240618899117a 0x36416685570436 0x1f5a042c24906c2 0x155c10d81c903de) (w 0x22443c640c38492 0x100422084d10ca2 0xf4436b858507fa 0x10142e9858d083e)))) (q (q (q (w 0xd8416681cb00ea 0x36413c80c3010a 0x23cc2ab821b0392 0x7a444c8249117a) (w 0xd8406c82cd100e 0x22f447988030492 0x8543df82491132 0xb342ff828080eb)) (q (w 0x30e3ef83a8810b 0x220a06cc4fd083d 0x3040de41e98572 0xa6606781bc84f3) (w 0xbfa174c1f710f5 0x75c17743118656 0xf460c3885a86c3 0xc421fec4690015))) (q (q (w 0xcd41d044018182 0x10161b8804c8743 0x196211fc23f0e09 0xd9c40544418bb2) (w 0x124e2d2867888d3 0x25dc17a83c50df1 0x209c3c0885f015a 0x12f43a644958eee)) (q (w 0x128c45b885d0936 0x127e2ab863d07de 0x2941b485cf0099 0x1ae411845b18632) (w 0x168c22d84068bdb 0x175c2c6878a8bff 0xf7e1ef88c28d23 0x253c4a6843f01f1))))) (q (q (q (q (w 0xc6417a86f30de2 0x1ae62688666887f 0x16342e9882d05e9 0xadc2f646d783be) (w 0x203237cc1d706b6 0xf1445a47238946 0x1cce24284870132 0x1b2a263c4c70c7d)) (q (w 0x3e407e815b00e6 0x3ec0bf806280e7 0x231447d406390aa 0x8e207cc3670576) (w 0x56e2a781ed0b5a 0x121424388bb07d1 0xec4077830c8473 0x8424342bb9142))) (q (q (w 0x21643114021890a 0x56e2d0815a861b 0xc56056831512f5 0x23ea1d8c1ed1265) (w 0x11842a6430d861a 0x1186466880887d3 0x9f40a3801f02a9 0x5c424c448580b2)) (q (w 0x1b2e2e985608b5b 0xdd4404479583be 0x13f43ad43758f9a 0x77c2c689708eb7) (w 0x171c2fe8803100e 0x1c8a3cbc663111e 0x1e6e281872388ca 0x1ee63f585b1100d)))) (q (q (q (w 0x32432e873d0ff1 0x153c42147bd80a2 0x26439e47cf83f2 0x217c47d82f30ff2) (w 0x194c20f87910982 0x15bc2e386050b7e 0x15ba0fcc63903f2 0x12d429045bf8b8e)) (q (w 0x20d435a44b58a62 0xf642ba46b59036 0x16fe0e585be87b3 0x1ec239ec16101f5) (w 0x21fa3e9c7ff0a12 0x17cc3e647d58202 0x1ec420f83730fbb 0x200c34287f88fbf))) (q (q (w 0x5fc34746858f7e 0x1f340eb85188fe7 0x255a3fac7bf0ff2 0x20243fc80ad09c2) (w 0x1a1634287f08fef 0x1fee232849f0c7d 0xbd42fa81cb00d1 0x1adc2c8881b1006)) (q (w 0x1fe4056831512a6 0x19e433b87bd0ff6 0x37c3f587ff031e 0x77c2c8873280d3) (w 0x12f43fec80d1006 0xfbc232885d0936 0x200c2be8806900b 0x20242c385910b2e)))))) (q (q (q (q (q (w 0x1fe4056815912a6 0x127406f8069100a 0x1fac3ff818f07de 0x15dc2bd863680d3) (w 0xbe44038443054e 0x11843a283f9104a 0x127446b83eb0cee 0x29406f87f90f62)) (q (w 0x1f8c07d86ed0132 0x1e043bf83330da6 0x1fc42cd86dd0062 0x1fac3ff818f00d2) (w 0x153c28d85c880d3 0x77c38642f98e42 0x15ee4598806893b 0x153c17c8637892a))) (q (q (w 0x14424e88030b3e 0x1fe405681591012 0x55c29346778946 0x14b427880e30966) (w 0x1c6c28e870f0d66 0xfac1f682e10e2e 0xf141fd83f7088a 0x37c238864d127a)) (q (w 0x73c0b086a885c3 0xbc418f87ab055a 0x1ec41708461104a 0xac04c80a5013a) (w 0x1b4c3a787e301f6 0x1dfc384885f0666 0x166c36e80310f02 0x1a433b87f10962)))) (q (q (q (w 0x1fac07887ff031e 0x129c28087fc8057 0xf5c20f406988ca 0xfbc39085ff039f) (w 0x1e6c40142e1894e 0x201c3dc82930f62 0x1a4404846105c2 0x1a61f784a7122e)) (q (w 0x24d4222c7d31099 0x2b42cb85b1093a 0x164422844b380a2 0x17fc17c83c51006) (w 0x14a402884b3100e 0x201a228c4a707de 0x165c278c80300c2 0x118449a849d0b0e))) (q (q (w 0x1a43fc80ad08a2 0x1a4a034c7eb07e2 0x32431f843f0a9e 0x10fe23286090132) (w 0x23d4228c6b50eed 0x128421f880908c2 0x1fc4018859b08ca 0x15f221fc02b00d2)) (q (w 0x1094403857d8b3a 0x118449a44b38966 0x1fe434280ad0966 0x1a43f8859b087e) (w 0x1fac3df802b0a52 0xae07882eb0672 0xaba034c5971049 0x153c31f43398c26))))) (q (q (q (q (w 0x134404c8980887f 0x229402044b38912 0x128c1f7840d080e 0x10623283db0b3e) (w 0x20aa1eec3dd0919 0x27441a876b03aa 0x75649a87770152 0xea2034c2bf00d1)) (q (w 0x1ddc47a440d8452 0x102601384088b63 0x18161f086050ae9 0x1ec2309c465087d) (w 0x1274052809d0672 0x200c0ef87fb0fe2 0x13e43ef43398c26 0x21fc332889b0cc6))) (q (q (w 0xf4443f87b089f3 0xc419c892709f2 0xce63ff87fb0fe2 0x227c3ca843f1005) (w 0x11942cb86410eee 0xf4601583391012 0x12741c9809907b9 0x126c401858109f6)) (q (w 0xfbc02085a3044e 0x1194078849f0946 0xce4404873f0f62 0xf4440387ff0056) (w 0x18c1c3878287bb 0xd7c10682870fc2 0x175411882f1045a 0x200c0ef874903ca)))) (q (q (q (w 0xccc370889f087e 0x23d43c0877710be 0xf743f8859b0062 0xe5419c880907a2) (w 0x18e23287ff0056 0x16441e288e30c81 0x324401848b03be 0x119423181010cba)) (q (w 0x1dbc3f983b883cb 0x134421586508673 0x264054848b07aa 0xf1438b870b0672) (w 0x1b043a283fb07da 0xccc018859b0892 0x1b4c3bb88350f02 0x107a1e8c8f50efe))) (q (q (w 0x1ca437783dd87c2 0x17e43f0856d070e 0xf86404837506be 0x194c0e585c710f1) (w 0x201c2ce83e105e2 0x1ddc42f883507a2 0x1043f888f50f02 0x119401580f10ab2)) (q (w 0x202439f87b10ff2 0x1ca437788d08083 0xf143f0848b070e 0x227c178856506be) (w 0x1f343c0877710be 0x12743a486410132 0x10440181df0b22 0x794404873f0f62)))))))) (q (q (q (q (q (q (q (w 0x1fe423280630c72 0x1d12020c02b0ffe 0x1e0419986c10672 0xfd2031c77f0da6) (w 0xa1c03941e5913e 0xa1e2f68073845a 0x14417c859f0c6d 0x18c47a43398a9e)) (q (w 0x13443fa40639282 0x1fc40318665111e 0x11c401583950672 0x10402887ff015a) (w 0x18c24e880280c7 0x18e02080ad1012 0x20f4414896f0ec9 0xce617a86f30de2))) (q (q (w 0x171c3f8858707b1 0x194447a8641083e 0x1ddc1c387290dde 0x209c3f088030f1a) (w 0xd7c24e81cb11e2 0x1e6427086e906ea 0x2b423887ff0fee 0x10401580630c9a)) (q (w 0x138c1ae895687a3 0xf8639f87b087b3 0x18c1f087890f59 0x10602080ad07a2) (w 0xe4c031c5ef07bd 0x24dc1f782270ee6 0x153c25382f90b3e 0x223c3e643d188c6)))) (q (q (q (w 0xdce231837307bf 0x17b422582b7100d 0x255c3e684d103ae 0x166c01883730f2e) (w 0x102c3d883d10fe2 0x118c1f987f9015a 0xdce404854f0cde 0x140423284a10e65)) (q (w 0x1fe4056833887c3 0x19bc0ef859107c2 0x1041b988091006 0x128402b43398056) (w 0xdce16d88ec80af 0xdd40d587e1017e 0x12bc49a87b106be 0x165c30987f9015a))) (q (q (w 0x19341ca8671100e 0x117410e806a87c3 0x1bbc3f043f5926e 0x10ae326835f06ea) (w 0x1fc42cd845d926a 0x1494291841f07ea 0x117224dc54d0a8e 0x172422ec59b015a)) (q (w 0x153c24d84a70fe2 0x1fe401f80ad07c2 0x6ac1ca83390c26 0xdd227cc02b0082) (w 0x1ac00089350722 0x1fc422c85250b36 0x1934467854d0a8e 0x6ac1ca87f9007e))))) (q (q (q (q (w 0xf041b987e08adb 0x24d4326835f06ea 0x15b425387f10b36 0xf8407881ab09f2) (w 0x184c3fc80ad0056 0x21b9c0410672 0x11743f843e1870e 0x149429183f5083e)) (q (w 0xdca1fac54d0a8e 0x1e243d881ab07c2 0x184c3fc80ad007e 0x104015839501e2) (w 0xe4c3c143738672 0x8404c80bb0d02 0x1e6c28188810fe2 0xddc49a40bb8942))) (q (q (w 0xd7c3f0445d814a 0x13e604c8387126a 0x11743d888810176 0x19c440385970942) (w 0xe1c1da85b88177 0xdd40d587e1017e 0x12bc49a87b106be 0x165c05d87f9015a)) (q (w 0x19341ca8671100e 0x15c04c849a8177 0x2ec0d585031102 0x18ba02bc4a10c76) (w 0x16c21dac59f07de 0x2941bb82f31036 0x15a179c3b50fe2 0xbcc3d8888109f2)))) (q (q (q (w 0x12841da87f10b36 0x233c1fa40578c76 0xa9c34b42f3894e 0x37c1e086e1061e) (w 0x166c47a86810f02 0xf8417987f10062 0xfc3c487b10356 0x2ec02b87f9015a)) (q (w 0xe5407883730c76 0x15e19c80410056 0x2ee25083dd0c21 0x23da179c4ff083d) (w 0x26424683c50856 0xc4039823086e7 0x253441487f104ce 0x1bcc3788721129e))) (q (q (w 0xdcc36b82f5100e 0x1fc2039c59103be 0x27424682af07ae 0x201c2e986d70132) (w 0xdce25081df0ce2 0x5ec1dac3b90fe1 0x1bcc19f82e1129e 0x77c36b82f5100e)) (q (w 0x6ac2a643c18942 0x29424687b1085e 0x107c1b983c10132 0x174c15743738942) (w 0x19c424e8807013a 0x1aea157c7f103be 0x151c2a1817b0886 0x37c3f88031055e)))))) (q (q (q (q (q (w 0x245c24c83eb07de 0x128403983730a46 0x1ce2c8839508ca 0x1cdc40383c50bfd) (w 0x2b425383ef0dae 0xce402087f90d0a 0x15c401859103be 0x201c33883e8855f)) (q (w 0xbc437888290f2a 0x26a43f081b306be 0x16440ef8073070e 0xc414340738942) (w 0x253c4a685df0fe2 0x1bcc378894905c2 0xddc36b82f5100e 0x13cc26887b1014a))) (q (q (w 0x164415780730a06 0xac1ca880303be 0x1efc02b83390082 0xf7432582548057) (w 0x7b40e48571053e 0x124407681f90016 0x118c404857f0b8a 0x115c2d089190c7e)) (q (w 0x11942a7802b0432 0x1f340e982f08083 0x206c41a80a9013a 0x187438185cf0f9e) (w 0xc3c1be82a5074a 0x171440484610082 0x63c232863f08c6 0x8642d0857f0fd6)))) (q (q (q (w 0x18fa02bc54f0056 0xa6c0f6807388da 0x12543208595100e 0x1fe40ac880908c6) (w 0x153c49b87f100ae 0x1fac01582190b42 0x1c54285866680af 0x86433c84930b32)) (q (w 0x2763fd87f10b1e 0x13442cc8757100d 0x1d3c04e86650cc6 0x163c3bb877f113e) (w 0xac3fd87f111f2 0x15c40187eb031e 0x78c380409d8ffe 0x18b430c858f1076))) (q (q (w 0x15fc21c87f1078a 0x1f8420f89551272 0x197406486790926 0x234c32186450cb6) (w 0x202404e86390202 0x200c3f5802b0432 0x75204ec7ff00ae 0x15c40188f90b1e)) (q (w 0x2252054c7eb06d6 0x169405487f1093e 0x2741b5888b100e 0x200c3f5802b0432) (w 0x8da04ec7ff00ae 0x9c3f882d70b4e 0x1bb431188ed0396 0x209c3d887e105ea))))) (q (q (q (q (w 0xda41a9885f0666 0x190449a87810eee 0x86407c85890f9a 0x8da054c0ad0056) (w 0x1adc01b881b0592 0x37c07683150016 0x199a01bc0ad0056 0x19cc29387b109fa)) (q (w 0x239c187851d02ee 0x2b4316862b006e 0x16042ab863d0b06 0x201c2d2821907de) (w 0x56440480510152 0x15c401809d0ff2 0xac3f587ff031e 0x3bc168803681f3))) (q (q (w 0x1ea43d840378056 0x14740bb86730a4e 0x3e401b88e7061e 0xfbc2c0863d0aae) (w 0x201c2d280ad0432 0x56440480510152 0x15c401809d0ff2 0xac3f587ff031e)) (q (w 0x23e44448622806f 0x2743fc80370fe2 0xde3ff80571006 0x2c1fc83eb03fd) (w 0x24f411980cd004e 0x157c2b083c50396 0x143c15d86670b8e 0x1b4c19e87b105ee)))) (q (q (q (w 0x1ddc3bf885f113e 0x201c22488f90f02 0x163c16787e10ffe 0xcb44c3815b1006) (w 0xf43f880f10432 0xf0a02bc02b006e 0x8ec3f7804300fa 0x15c2d2866d05c6)) (q (w 0xf4196821901e2 0x161202bc02b006e 0x19b41c684910c3a 0x190c183830b0f7a) (w 0x86402b86390202 0x15e0158037065a 0x217c2d286e705e1 0x1e043a488070f96))) (q (q (w 0x200c47c858f1116 0x15c404835f02b6 0x1fc44c3839501e2 0xcb416787e1007a) (w 0x15e01b802b0432 0x1d9431184d11229 0x24d43bb835b104e 0xf43f885950c82)) (q (w 0x86419682cf0fc2 0x14405680370056 0x19f204ec0570ff2 0xec40e588030b1e) (w 0x2a62d282e3046a 0x27449a835f1011 0x2b405488070b2a 0x1fc43f080570ff2))))))) (q (q (q (q (q (q (w 0xcb401e8987059e 0xde0158219006e 0x54c0b4807b036d 0x13443514057829e) (w 0xbc42df865280f7 0x1e043bb885f106a 0x2a60b28920813b 0xd42a48459083d)) (q (w 0x494091800b03ee 0x6a416b804f02a2 0x1f84469821511da 0xd4c3d887d30f9a) (w 0x14a43f5836906ce 0x118401b802b0c9a 0x18fc2ab874c806b 0x3e628084a108ca))) (q (q (w 0x165440183d10fe1 0x14a421289350b12 0x255c268866502b3 0xc3a0b4c7f9015a) (w 0x114c20f40f981f2 0x160c20389170b7a 0x6a625385a707de 0xd401b80f902d1)) (q (w 0x8e207cc02b0432 0x155c005822702b2 0x2641f98021087e 0x182428084a108ca) (w 0x218c2bf4169806e 0x16842a7844b0bde 0x6a43f886231006 0x20f44bb83c50cc2)))) (q (q (q (w 0x255c0ac86f309a2 0x5a43fc80ad11f6 0x86401a803701f2 0x18243fc40f98056) (w 0xdc07c80510192 0x107c27f874c81f3 0x160448b85550aae 0x12842d383ef11fa)) (q (w 0x119422888f882b3 0x148c17980ba8353 0x1042bf85c50932 0x6a42d0854f0c26) (w 0x128423281590fe2 0x1060158219006e 0x171c2ad88c31005 0x1e344bb8653078a))) (q (q (w 0x1bcc4108587107a 0x1fe405688fb126a 0x3e401a88090082 0xd7c4458802806b) (w 0xaec40388090762 0xe5429486710b5e 0x86416787e1130e 0xf40ad4041865a)) (q (w 0x2b61968219130e 0x2ee1ae82f70f61 0x2b4401830d0fe1 0x3c401e80410176) (w 0x86416787e1006e 0x3e60158035065a 0x10405d810102d1 0x86416787e1006e))))) (q (q (q (q (w 0x1fe40158035065a 0x2042a5415981f2 0x228440b87ef0086 0xcb410c849901de) (w 0xf42d28217033e 0xcfc291841e8087 0x1c5410b819f0086 0x202444588070b4a)) (q (w 0x1fe4250846502b2 0x2b440180bb01f2 0xf416787e10082 0xac0788219065a) (w 0xae18e8035006e 0x1f343f081a111d9 0x1ec43ad87cc806b 0xde332889b0cc6))) (q (q (w 0x1844321864507b9 0x25aa01ec50107e6 0x62406140418662 0xec035404386d2) (w 0x20341ed84b2815b 0x86c2c040bb88ca 0x1b3c26e819281df 0x5742ec80db1106)) (q (w 0x1e94329811b0522 0x2534382878d0456 0x30c3788821005e 0xc4c01582f10bda) (w 0x1c92017c36b057e 0x117a07cc11b068a 0x3e20acc2df0342 0x232207cc65509b2)))) (q (q (q (w 0x110c1fd416981d2 0x67e0ef87708327 0x66e0d6819b00d5 0x11ec01380990211) (w 0x686369883d07f6 0x41c01d82a300d5 0xee2a7859f126e 0x2412083c3690889)) (q (w 0x213c05787cd0fa6 0x1e0442f8107126a 0x1ef43fc87f111ea 0x19d4294803d07a2) (w 0x1fac30f83170cf2 0x1dca0d4c5590b2e 0x89c2cf800b00c6 0xf7a031c54f07de))) (q (q (w 0x171c33141ad909e 0x1df436886290367 0x18c3f888f50892 0xafc30f83170202) (w 0x27432040638b2e 0x74e2a7859f0393 0x9c14a868f07f1 0x1b4408587a50bce)) (q (w 0x6040c887090da6 0x1e043bf877d0132 0x23d4224893500d2 0x118440481d30fe2) (w 0xac3d080e900c6 0x165c3f582bf062e 0x6b2031c54f0352 0x41c320878110be)))))) (q (q (q (q (q (w 0x41e2ac83170202 0xc5c2cf809d11b9 0x14ec2b741818a9e 0x15dc18741918c0a) (w 0x1d0c24c85230322 0x6462a780e908ca 0x28441a81dd01f1 0x1fe432089350eee)) (q (w 0x72c0eb87cd0322 0x20240c087f1005e 0x18c3ff810708c2 0x1fac18b854f0352) (w 0xac3d080e90c9e 0x9c465402f8b2e 0x1e0404c86e10216 0x1e840748641093a))) (q (q (w 0x200c050c5970056 0x1fac18b82bf005e 0x3e6198898a805f 0x2022085c4630cc5) (w 0x200a0c0c4610f86 0x6040858191833e 0x20d436886290b8e 0x1ddc3be8449113e)) (q (w 0x1fe43f886790ffe 0x129425584a90c82 0x1efc15f8597005e 0xac3d080e901f2) (w 0xbe3f5861f062e 0x18a440485c70215 0x1df438486d10f4a 0x1fc422486dd0f02)))) (q (q (q (w 0x165c031821b126e 0xbc1be87eb057e 0x18e3ff861f0cf2 0x18c085c0410f7d) (w 0x18e01587a101d2 0x41c230823f0f09 0x1fac18b85970352 0x153c03185290216)) (q (w 0xdf401587a101d2 0xafc0504063805e 0x18c0858803062e 0x1fac01587a101d2) (w 0x28602883de80c7 0xf1c40a896d0abd 0x11a40c080a11006 0x1c24413889f106a))) (q (q (w 0x165432087810eee 0x1fe43f886790ffe 0x18c25284ab0952 0x1e8430f802f06fa) (w 0xbe3f583170056 0x8c031c0730015 0x17d4393846310f2 0x166c36e40738a9e)) (q (w 0x2ec04e87f1020f 0x1a2423a409d862e 0x217c47887cd05e2 0x13843c8878d1322) (w 0x202404e87f90302 0x2763f5831708c2 0x23d41b3881d109d 0xbe40f887f10f9a))))) (q (q (q (q (w 0x17d4231807310f2 0x16742a78317013a 0x1c1f3409d8fd6 0x1c9c23180731176) (w 0x1e2a7803d0cd6 0x1c23081c91011 0x1ffc03083f10b36 0x167402087bf013a)) (q (w 0xac3d080e90a9e 0xbc40387eb062e 0xda449688f8807b 0x236448387b10fe2) (w 0xc5c01587a108ca 0x1f340ac88ec8083 0x1dc41b387e10fe2 0x227c3d882f104ea))) (q (q (w 0x1e043bb80af10be 0x1fe40288641093a 0xc5c01587a10082 0x10640181df0b22) (w 0xbc440d87770db9 0x16440ef804108c2 0x42c3f58803062e 0x10601587a101d2)) (q (w 0x201a05dc1e50ee1 0xf601e802f0082 0x86c31f848f0b01 0x1ce2a7859d00e6) (w 0x20d40c080510322 0x166c3208777113e 0x12a43fc87f10ffe 0x1efc01e84a50956)))) (q (q (q (w 0xc5c0178807134e 0xbe01587a10fd6 0x2cc3fc83d90f61 0x1ffc1858393016e) (w 0x3a419788c90fc2 0xf604c802b0f42 0x3a405b83930615 0x165c18d86f88167)) (q (w 0x56633787da816f 0x67e197838f075d 0x1f340ac80bf1011 0x23243f08395016e) (w 0x2cc3fc8111004e 0xcbc07487c5021a 0x202205bc02b0f42 0x201c0038911007e))) (q (q (w 0x11403f8081016e 0x1fe408883950076 0xf40cf821f0166 0xcbc3e2810d0636) (w 0xac3d0802f01d2 0x1fc445680ac800f 0x20a41168771041a 0x77c17a86f1129a)) (q (w 0x67c00388030b22 0x26408880270636 0x1f1408680b30ff2 0x1e84017832f01d2) (w 0xe44d440078056 0x44400387bf01f2 0x1e84017832f01d2 0x81403140078056))))))))) (q (q (q (q (q (q (q (q (w 0x144301857303e2 0x20242708870804f 0x251c1e287cd004e 0x1dfc42f88350342) (w 0x112432087810eee 0x1ffc01587a101d2 0x1ca013c59b0636 0x1de4320403980a2)) (q (w 0x166c18d835f09c2 0xe401388068077 0x1ffc01d88090a9e 0x1fe425587f10952) (w 0x23243f08007094a 0x1e84074802f065e 0x77c05d40278056 0xc6c2cd80271006))) (q (q (w 0x12ac3f884a50ff2 0x183401587a1000e 0x1e84074802f065e 0x1ec3f840078056) (w 0x9e2328907090e 0x1a423083670141 0x2ca017c7eb0636 0x9c01dc103018e)) (q (w 0x201c33c802f0ff2 0x5ec01587a1013a 0x9e3ff831b000e 0xd9c1a981010069) (w 0x10c06188090f62 0x201c33c82bf0e82 0x9c401804103be 0x5ec01587a10ffe)))) (q (q (q (w 0x9e3f5831b000e 0x121c01081030165 0x3a423284990a6e 0x1fe40578934806b) (w 0x24dc3f8859b006a 0x67410e88490636 0x1c01381a50f62 0x123201ac02b0f42)) (q (w 0x119424c85370076 0xa94187403b81d2 0x241c1f7863d0b0a 0xec3fc83c70fe2) (w 0x16440ef88f7078a 0x212410e80351006 0x1e840748027033a 0x9e18d80070056))) (q (q (w 0xcbc0cd821d1159 0x201c33c802e806b 0x20d40c0817b0072 0x1fc42cd86dd0eee) (w 0x12a43ff87eb0956 0xd401384a50ff2 0xac3d080e9000e 0x1b743bb889f0322)) (q (w 0x12ac3fc87f10b36 0xd43f58027094a 0xac3d080e9000e 0xac3d080e90216) (w 0x9e2f88572800f 0x25a015c3ed07ed 0x1c3eb402f8246 0xee2ab80ee8073))))) (q (q (q (q (w 0x11b407685ad012d 0x25c0b8883e807b 0x2a020c46d01da 0x8040f78311016a) (w 0x191c331404385fa 0xf9c0118878808b 0x11d2031c7270bea 0x19e2039c3c7104e)) (q (w 0x1ee33286670bfa 0x1fe05a80c50015 0x20619082b30751 0x2760c483710cf5) (w 0x28618781c50699 0x199c33285f50cf1 0x43403e82a0815b 0xd8203ec0e9021e))) (q (q (w 0x1afc3be40af86ce 0x1d405787cc8167 0xba057c8a70fc2 0x1ae4296402f88da) (w 0x2ee1598668816f 0x179203fc07f05fd 0x80418040bf8d7a 0x48c423841e8187)) (q (w 0x3be06288a8818f 0x2fa07cc16f0259 0xdc41d240bf884e 0x3e41a841038312) (w 0x10b42b140f9869a 0x181c333410b8852 0xb12087c511021b 0x1e7428a411185f6)))) (q (q (q (w 0x56627e887c825b 0x4b6332889b0259 0x7a2014c02901f9 0x1804333416f8e0e) (w 0x606159860e82e3 0x6fa0c4c32905fd 0x14440b8419180ea 0xc42cd823082e3)) (q (w 0x11b407684988337 0xa60558028833b 0x1fb2055c1450509 0x5163d787c900ea) (w 0xa0a0cfc6af01f5 0x13f440887610496 0x11bc06341498292 0x20e404b80590c76))) (q (q (w 0x2a02bc12300ae 0x136432a41a1803e 0x6a61b88856834b 0x25a0d6c5050cc1) (w 0x6a2075c0eb023e 0x66407b411f906e 0x31e29980c68333 0x31a0e2c4f70a0e)) (q (w 0x16402788c70c96 0xb401884468393 0x756018822e83a7 0x53e09181c5029d) (w 0x3d607a828f03a5 0x6a20e9c58b09dd 0x6660c280a70332 0x220a0d4c2a70c65)))))) (q (q (q (q (q (w 0x3da0ebc8ef11be 0x23520eec185014e 0x14241a7817110c2 0x165c2c487a30f76) (w 0xcbc0b441e38c8e 0x7a61b8890a82d3 0x21aa000c21f0001 0xc9436c41ed80ea)) (q (w 0x5e032801683e3 0x14620b7c36f02dd 0xc8403441f9863a 0x7fe2e9889680d3) (w 0x5ba00bc419002d 0x3b4017416f8556 0x74e0ed81d2805f 0xc220fac1f50601))) (q (q (w 0x3b40d0420d8652 0x83417e82ff03d6 0xca44b541a18652 0x57c04686ae83d7) (w 0x57e36d8768811b 0x172a10ac6471209 0x843f342178042 0x87606681548043)) (q (w 0x1caa10bc217090d 0x1a32116c5e10ba2 0x37c106422f813e 0x20e40e4814e8467) (w 0x1924423414f8172 0x8d61be81a08393 0xe14071868b0dfd 0x1efc01682bd1172)))) (q (q (q (w 0x8d604f833b046a 0x190211bc4eb0881 0x8d449042398b22 0x267440142358676) (w 0x8a42b2823b8f9a 0x26423987bf044a 0x3ec0da889f1002 0x19043c087770666)) (q (w 0x2643df823b0b22 0x164411d41b58342 0x6d441282558f7e 0xdf411a81610342) (w 0x6843df41b58132 0xc7a13ac37d046b 0x9d4490826b105e 0x8ea135c1b50676))) (q (q (w 0x11ec2ad87cd0322 0x209c41a87b10ca6 0x58407b89530d6e 0x113a0c8c1b504d6) (w 0x19620dac5210822 0x1d2c44184eb0bba 0x68412a423b834a 0x156c461814484ab)) (q (w 0x26406588e5078a 0x194c2c385c704aa 0x1c0c41a88250f62 0xdf40c882890752) (w 0x1c406d41458646 0x1bf440086b701fa 0x1c627680a7070a 0x6640b084ed001a))))) (q (q (q (q (w 0x47c1d4400d8646 0xc8c00682890323 0x200a006c33b028a 0x194c2ef87bf133e) (w 0x2640c487be828b 0xccc490816101ee 0xae415981450f22 0x1ffa12ac00d0676)) (q (w 0x177c0a2842109e2 0x20d432987c30bb6 0xea441287030b0e 0x8ba12ac00d04aa) (w 0xf4c13188e5039a 0x1c9434d87110092 0x1c1c0d28893045a 0x20d432985df0bc2))) (q (q (w 0x34c01484210e06 0x20d40a283a90e0a 0xa2414683a90e06 0x36006825500be) (w 0x1c202fc5e10cb1 0xcec144819902c2 0xc8c0068191001a 0x9940088048801b)) (q (w 0x1643ac401184d2 0xb9420f800b0a0e 0x1ec434c824d0b82 0x11a024c7ff0f9a) (w 0x1640f681510126 0x1ec420f80750a0e 0x192432587ff0f9a 0x17e275805e80e3)))) (q (q (q (w 0x165c47a859109e1 0x19042c381a10f7e 0x32c10383008127 0x26434087f08323) (w 0x107c18080df0a36 0x204c12881c70142 0x267c3df81910016 0x176c2ef88071006)) (q (w 0x17c395869b0022 0x1b5441a81a50e0e 0xb9404987810eee 0x8f43ff87b10b82) (w 0x62c0c2837d069a 0x341ce839f031e 0x1fc42cd81d48023 0x177c40388030a36))) (q (q (w 0x20d40a286530bb6 0x24c3c087770dc2 0x1ffc20f89210522 0x4431c86490c96) (w 0x62c0be833b06fa 0x341ce839f031e 0x1c4024834c8023 0x5ec0c2818f0022)) (q (w 0x30a006c37d001a 0x2e401740118196 0x1ec403a80110016 0x341b8836f0f9a) (w 0x220c1588454801b 0x20d40d2811b046e 0xc8c3c087770e12 0x5bc22a88828093))))))) (q (q (q (q (q (q (w 0x1f0a02fc3230e0e 0xc8c37d8703106a 0x267410180aa80e3 0xba4076800a8143) (w 0x2ae1948213041a 0x411d80a11005 0xa9c05587bf057a 0x171c32a84d108e2)) (q (w 0x6543d883590ca6 0xb6405540a18fc2 0xea40bd80010f7e 0x6543d884710142) (w 0x194c2e3865509a2 0x17c3e687e106b2 0x201c0d2865509d6 0x1ddc0248709106a))) (q (q (w 0xd6419180f10f02 0x8a40cf40498fc2 0x27c38483330d86 0x68429a87910f7e) (w 0x63c27080710f86 0x12404986410ffe 0x17e11486408093 0xccc43683a901f6)) (q (w 0xc8c3c8878d0e12 0xe04191804880e3 0x343f0835906fe 0x1902006c03906fa) (w 0x21b438180fd081a 0x12636386c501a6 0x8aa050c4e3026d 0x11a055c58d03b6)))) (q (q (q (w 0x80c4ce81b90292 0x1df414a86ea808f 0x14fc20f411b9242 0x226c33184f5028b) (w 0x51433141498cca 0x1fa409681251136 0x4ec037808c825b 0xccc36481dd026e)) (q (w 0x198a037c0a7030a 0x236006880900a2 0x107c03485eb100d 0x199444d87bf09ea) (w 0xd5c0c2808d0342 0xdf402881490fc2 0x34404840b0f62 0xccc03780fc826f))) (q (q (w 0x1cec0b9406f814e 0x1644434406f80de 0x17d42fe88030f9a 0x8d4034c069100e) (w 0x20240c7808d0277 0x4dc3ff837d001a 0xd541ab8036811b 0x4b43f0808d006f)) (q (w 0x144238837d026e 0xe4191800d1012 0x4b63e98666811b 0x1340ee82330f7d) (w 0x1e043848333025a 0xdf43ff84250126 0xc8c006880900a2 0x1ddc083404d811a))))) (q (q (q (q (w 0x11e439088270fe2 0x4de1be81a10f7e 0x10840a2c7210fe1 0xb342e186348293) (w 0x18fc258840307fe 0x104236803d01d6 0x1f3400888c10016 0x107c09b80990292)) (q (w 0x199c3df84d109fa 0x11c407881a70342 0x34404805106fa 0x1342948679031e) (w 0x1ba01ec08d072a 0x4543f487e106fe 0x6843df80490142 0xf43d880a709c6))) (q (q (w 0xdf4191804d031e 0x1f3201ec00d1012 0xdb420f87e10386 0x4b427a850506ae) (w 0x2a2020c6670ffe 0x1d3c115852d0522 0x19043c0877f0dc2 0x64403688030b22)) (q (w 0xc04005806b0396 0x23ac0a18251049e 0xcec3f4834d05ca 0x200a024c4d106fa) (w 0x512023c7b1008e 0xccc37084db0062 0x11c2c886410f02 0x1243f083550f9a)))) (q (q (q (w 0x1ec40d384fd083e 0x19e41cd8399072e 0x14a40d087bf072a 0x344048051011a) (w 0x18c4142404986fa 0x39a026c2030aea 0x10f402688030b22 0x1f343ce8515086a)) (q (w 0xd5c053836d0fc2 0x6843df80490266 0x23423883950cf2 0x14a433384d1072e) (w 0x2024028803d0082 0xf601c837d001a 0xcec0f1811b0125 0xe7c00987ff084a))) (q (q (w 0x5ec0be818b031e 0x3c40d087bf00d2 0x197c2e3837d08e2 0x34404808d007a) (w 0x61409d40418646 0xf41be83230082 0x1512020c00d1012 0x37c25383ef0812)) (q (w 0x76c0e9830f0fe2 0x94c40386790fb2 0x10cc21b88030f9a 0x107c0b886070bf6) (w 0xe542e0834d0a7e 0x20242e3805106fa 0xe641cb808d001a 0x4f446040498736)))))) (q (q (q (q (q (w 0x67423584cf0016 0x4429c8541083e 0x1f3403d85f30c0e 0x1243f0801306aa) (w 0xe5407881a10f7e 0x197c028837d08e2 0x34404808d007a 0xa5442540498082)) (q (w 0x18a431283cd089a 0x209c368847b096e 0x1ddc3be816100da 0x4a4320895300d6) (w 0x14a4403841f0b12 0x17f430382471006 0xd3429f890500f6 0xdb43f087cd0fd2))) (q (q (w 0x1243d88357014e 0x171c028837d072a 0x2024046803d0cbe 0xe6c1cc8397001a) (w 0xbf2006c0390082 0x62419480b903f6 0x37c06981dc807b 0x165c11f83a28083)) (q (w 0x3403c4049857e 0x48c0e2814e809b 0x1be2eb81d280db 0x6b203cc11f0749) (w 0x3403c408d8bf6 0xf43d84079830a 0x2a049c03900f2 0x80c05c89590a56)))) (q (q (q (w 0x44401899d0bf2 0xa9c15687cd0476 0xe8c18f80bb02fa 0x1ddc3848835074a) (w 0x11c43f888f50f02 0x12440380790f62 0x1e600680930f7e 0x1343ff85a900c1)) (q (w 0x24c3df8049100e 0x13603c83f1001a 0x103c01d80190015 0x129c1f782270bfe) (w 0x8ea01dc5a308b6 0xe8c18f817d055a 0x1ddc3848835074a 0x342c886410f02))) (q (q (w 0x200c026803880c3 0x13604987bf00c2 0xec41384b70fe1 0x61405383a50e06) (w 0x34335840b0f62 0x7aa030c04d1012 0x6141d287050082 0x106006803d0f62)) (q (w 0x18401d80631005 0x144238866b011a 0x1043df8049100e 0xee0268809001a) (w 0x69c333872101b1 0x21b43d888f50fe2 0x1a41d287050826 0x201c01d87ff031e))))) (q (q (q (q (w 0x2024028800d0092 0xe402087bf009a 0x23c357403b8646 0x147c2e6871c8083) (w 0xf34341869d04f6 0x11d4398872f0e5a 0xdec37b803101e6 0x13843a9800d031e)) (q (w 0x10407d4049855a 0x72c35340498092 0x157c2b281b70b8e 0x134423981570026) (w 0x13623880410d5e 0xcdc13d84df0d49 0x18634e816d0eba 0x1a82031c4730ac9))) (q (q (w 0x1cc405f86830486 0x147c211844f0ac2 0x18c296853108ea 0x894110803100c2) (w 0x13407d4061813e 0x75c05b404d80c2 0x18602885b30be6 0x1d403680110015)) (q (w 0x1d4c156804880c7 0x7843a780dd1206 0x1c241998827113e 0x19043c087770efe) (w 0x200c0fa87bf0b22 0x63c27081bf133a 0x1f3403a80630ffe 0x12601d800d06de)))) (q (q (q (w 0x21ba031c1e701e9 0x21842a9841f08d6 0x1424469880302e2 0x134c05540699012) (w 0xa3c03482b300de 0x62c0be8099037e 0x1ddc413800d06f6 0x1b4431487810dc2)) (q (w 0x4b42e386410efa 0x165c15988d30266 0xf43df8529084a 0x1a602488090816) (w 0xc040e580630461 0x1b44314862500d2 0x1ddc3be86e1104e 0x165c0be86410f02))) (q (q (w 0x4b421285c706f6 0x4cc00685290816 0xf43df82b311a6 0x2b2031c0491012) (w 0x1fc4401872101b2 0x69c32081070b22 0xdec382880710da 0x18c3ff818f01ba)) (q (w 0x234c00683950566 0x124404803d0f7e 0x15c27e80c680c7 0x440df800b00da) (w 0x18c3e68075021e 0x3c4024880911a6 0x4143df4011872a 0x34358880706f6)))))))) (q (q (q (q (q (q (w 0xdb43e688d3030a 0x443d883711012 0x17c07e40498076 0x1cec41383330eee) (w 0xe9c08287bf02e6 0x1f3402487ff0826 0x1ec40c280a706da 0x4601d800d0022)) (q (w 0x1efc009817b06f5 0x14a42848425007a 0x1ec4006847101e2 0x2024028803706ae) (w 0xec00887e106b2 0x19042c880468027 0x107c1478060808f 0x1e04199810f09fa))) (q (q (w 0x1d3c2988777104e 0x13440c780470efe 0xe541aa87cd00f6 0xaf400987ff00a2) (w 0x1ec401e87bf055a 0x1f841ac880906ae 0x132024c03b0022 0x2644ce88030b22)) (q (w 0xa9c15e82ad0092 0x1dd433c861f01e2 0xccc014889f0efa 0x1ddc41387530f02) (w 0x1efc023877f0e9e 0x13441ab87b1007a 0xe541aa87cd00f6 0xd644048051006e)))) (q (q (q (w 0x63c01d80110fc2 0x1c241d380130ffe 0xf43df80470f02 0x4c3ff807b031e) (w 0x20243e687b100a2 0x1f841ac835506ae 0xec00683950022 0x9f2006c3230072)) (q (w 0x154012801d049a 0x4e27d860a8023 0x4c200ec15d0e79 0x7a2012c6470c8a) (w 0x3f201bc703106a 0x8a403880410136 0x68429887b300ee 0x1e443c783330e9e))) (q (q (w 0x13a40c7864103d2 0xc8c1b880370df6 0xdf43bc873f0f82 0xdc37d828909d2) (w 0x4e201dc32306e2 0x148425c834304b6 0x1b2406d89210e8e 0x1e1c3c881650f6e)) (q (w 0xec15c81e9013a 0x1bec14484e9031e 0xee1918371006e 0x23d43a3872d0369) (w 0x188408880db0d3a 0x5943a7853100ee 0x19040f4809d0f1e 0x1bec14484e9031e))))) (q (q (q (q (w 0x9641918371006e 0xdc427487790076 0xf605e83008077 0x2aa020c59304cd) (w 0x192407c4047856e 0x13644386908093 0x1b3202bc9410fa9 0x194202fc179048e)) (q (w 0x7cc00540618b9a 0xbfc031c0cb0ea2 0x7340ec882280d3 0x14c403b823080db) (w 0x195a037c18d005a 0x227c1334071906a 0x1e648d841e80ef 0x87203dc05f02a1))) (q (q (w 0xdc081408d80aa 0x18ec1a640378076 0x49400d805c8077 0xa02009c4190026) (w 0x5e402f8247027e 0xefc16d88b08037 0x4f402f405d8786 0x24e1c3834c811f)) (q (w 0x7f204ec15f0c29 0x1544013409f8396 0x136423c40278406 0x2a625184968143) (w 0x91c1a4801700d5 0xc1424282851032 0x10ec02a81210282 0xc1400840178862)))) (q (q (q (w 0xf9401180190586 0x22c41a74011819a 0x8e25188b68033 0x1ea02ac36d052d) (w 0xb2c182826f0242 0xde427686568157 0x9b416540ad906a 0x5e418287d0816f)) (q (w 0xcd407740b9832e 0x91c01d848a8177 0x65c0bc801b0022 0x30a008c0ab011a) (w 0x12b43ff403b81a2 0x30e0d587fe811b 0x1ffa063c5010ffd 0x13fc3ff40cb8a06))) (q (q (w 0x34e22d87fe819b 0x1ffa06cc4a90ffd 0x13cc3ff40db8362 0x39e27a87fe81bb) (w 0x1ffa075c5230ffd 0x15343ff40ef835e 0x3d6294851681e7 0x19e207cc5290a4d)) (q (w 0x14a428940fd8a52 0x41629481b68207 0x1a7a087c08d05cd 0x13ec009411182d6) (w 0x46e06386648027 0x23a208fc2bf03e1 0xee2094c59f0a9e 0x73c203412d864a)))))) (q (q (q (q (w 0x23407583ef0e42 0x1b940e740eb81a6 0x23d2098c3ef0e42 0x133431f4133864a) (w 0x131426341378996 0x4f631387da8277 0x207a0a0c219130d 0x3da0a1c36f0bb6)) (q (w 0x1fc447380df131e 0x1ec40c38793014e 0x12fc25e84fd01ce 0x17d42f58803083e) (w 0x1994331889b09a2 0x344a08051064a 0xd543f04145900e 0xacc2c88013104a))) (q (q (w 0x17ac3e68803083e 0x69c43285fd0bea 0x20c41d88328027 0x59c082802500ce) (w 0x107c21c815302aa 0x191c32186450916 0x4c31d84630cb6 0x249c1c18301031e)) (q (w 0x143c06787d500ae 0xc94403821f01e2 0x1c3eb81450ff2 0x201c4a0857c8027) (w 0x2a42d180ea804b 0x107a02bc46507de 0x2032033c0cd01ba 0x15ea041c46701ba)))) (q (q (w 0x1dec00540a9864a 0x86c20f813b107e 0x24dc1f787210a36 0x1c09987d70fe2) (w 0x2a6054854f0b3a 0x200a066c0c30b75 0x2a619280a90472 0x44c235817701f1)) (w 0x37607484ab120e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117522257818525302825),(1,8707732492637753811089),(3,53),(6,5704785945),(7,25390430926758660729356297),(8,343044507158837052245053185190648997904517),(9,1139497024904044569),(11,547231461933678811951114969221),(12,1126006022265323664),(13,71333744642745472147267741),(14,10330460438842279403528),(16,8117540287063797440674),(17,117112082866326),(18,139103589761088),(19,1058471819668267181),(20,84627943571740694122012677),(21,12102532343011492790280),(23,102814874501267),(26,106113677861014),(27,4612122903329129078809),(28,180),(29,117110136479877),(30,117110136406163),(31,995364242830393397),(32,13134644785964858581033),(33,101167217877145),(34,140754468831419),(35,89464680070537568997154854),(36,8670951602178003009682),(38,1896077572308312105),(40,16980598869),(42,34155991619639322710614041),(43,132505446981728),(45,995381289220677764),(46,9445602263284059578528),(47,7121285480700766822554),(48,1711436585059000412),(49,1031425481885589653),(51,128657693253728),(52,125906430894237),(54,32039854976019254292553746),(55,58492035665299827319150884659315023889),(56,1878069771338743868),(57,1878056576125411401),(58,102815948365981),(59,15385147564608570368041),(60,9335106460721517985940),(61,66498041364285305107202188),(62,118759605084308),(63,101167217787033),(64,11806208974138261184544),(65,8449595192838920413280),(66,8892253976570780434572),(70,119311307448416),(71,7121285480700766822549),(73,137451907014826),(78,162185415049262),(79,1603389780313047141),(80,1531292598890307604),(81,84626873593025476553809925),(84,25233268761),(85,8117436689976502100125),(86,15385147566806519881757),(87,762620333719513949387190771732),(89,3088713),(91,7121285482900595450013),(92,58337570657902331346264204),(93,869294245495906437),(95,37480832969676654895570988),(97,106113677893728),(99,139103053717600),(100,16980598933),(101,121510330343520),(102,9445818439364506787936),(105,132505178546272),(107,954862087519273109),(108,14563876960),(109,106113677860960),(110,110513737637985),(115,139103053766752),(119,88520954880096),(121,9445723876418527690848),(122,1135028616360591457),(124,122610177523809),(126,141303351869537),(127,12953493668),(128,17181942011),(129,9298154428528259072097),(131,206713085501481),(133,13134550210374026240036),(134,1139548159443837101),(135,1139548708729856096),(136,12349350047),(141,1153060609606721632),(142,132506520559789),(143,4169292959168036372505),(148,129757741752521),(149,986391133604241540),(150,10330505466592283009044),(152,8892326057807204393157),(155,15168397467),(158,1153027619828375709),(160,12349415571),(161,1697925786579247149),(162,1139472284080480281),(163,995408229403304106),(172,9335038892430503157900),(173,69218382699322255382610066),(180,12953542809),(184,1139548160047816861),(185,1531277205324406809),(188,106114550341789),(192,732891031327407791653662302216),(193,84626873593023827017891857),(201,12102005421855090442248),(205,89463204128345290686365721),(206,14899937427),(212,9445818464107210014769),(217,140754468946029),(221,9445818454206503977032),(222,12953493652),(223,99516675235989),(228,129205167038618),(242,23958716472),(243,89464606297072073175277604),(246,8117409660681015500948),(248,4169292949822187536409),(249,125906430894243),(252,414377898519330841),(255,15532721522146049073188),(261,1026919682362613907),(263,141304157569121),(266,1139536614571597997),(267,8117540287063797285021),(273,12986944727639021322271),(288,11584821015408973963287),(290,125906430894253),(299,1153060609606901989),(302,8892375604547783336099),(307,13134644787616005070889),(315,58337349296971247539880077),(316,106115020071065),(317,13134568226422339739683),(325,9445818439364708245664),(329,37783101282014371540017193),(332,117110941851805),(334,14564368480),(336,101165875511440),(346,732891937394493123879929782280),(352,13134563722822712401961),(355,12953264272),(361,132504104607902),(374,106115624018070),(386,106114751766686),(399,11806208974137992618001),(409,3547417),(434,1711436584387567645),(442,138550008324149),(449,141304224686176),(456,137451504263341),(457,11208376452),(464,117110941851801),(474,84632186322877647318884372),(476,84627500849882925092773908),(484,973128469445687188618243383332),(497,34155881083305464107999273),(510,117112149655684),(512,12147990681),(514,96718677764131256136867865),(522,8701688573535722508632412739805204),(523,222658218901580),(560,138551350501429),(561,16980599013),(571,3791567736222743791548801064851199639081394196),(574,141304224292960),(578,61963942288379895728021637),(602,106398385283840360086503454),(605,124834135071054884078067732),(645,139103926198485),(670,130307497607341),(686,732891937394506636878170759173),(691,107599010140684363212816420),(692,693275741144415467583658205204),(725,140754468642989),(727,141304223498304),(731,196269000269892),(732,869299194036592800),(733,1153054008711487648),(753,33853944816854227697106988),(755,111225344864155832655675433),(776,120960776315076),(781,12752191635),(831,141303418986592),(835,220459195646028),(842,117110136283164),(845,3350797),(849,4169401060404647886880),(853,3252501),(855,207182077077110800),(868,3547421),(869,13134644792564009181220),(872,3481969),(873,3514697),(879,11363757331797856657428),(880,3547433),(881,1711436584387829820),(887,129205368479917),(890,71333633962281029889982621),(900,3547457),(905,3285317),(908,3252551),(911,121510733242538),(913,125908847075529),(914,217710416576588),(916,120409476784285),(917,224307486343244),(922,869297544030847129),(923,3837377677627759034388),(924,12752191641),(927,563003283292266521),(935,3514721),(936,101167217746067),(937,1531274456545304595),(938,1387141674136084521),(945,106115020038291),(947,102265051390013),(951,84628386293598462681448465),(965,13134568226422339772457),(969,250093207523047756379608817689),(975,309517654397525850770360270873),(979,33853834064321745101848592),(986,1153060609606901933),(987,3383611),(993,1711436584387780668),(994,7969822190145161576581),(995,12349366422),(1006,139104127639596),(1010,1153027620029792432),(1031,12987016787980898795549),(1032,139103926198429),(1041,3911115109376611991556),(1043,3416405),(1048,31435650271097623081779229),(1049,1026915284316102803),(1050,3416445),(1053,71335257271255916770336908),(1055,14899789971),(1056,11363649245956555579433),(1058,229256563884124),(1064,12987070831177568092189),(1065,117110136406173),(1070,122060287942854),(1071,3547445),(1072,139103993372892),(1074,1139548160517644445),(1075,1031423831544447122),(1080,1711436584052023349),(1081,137451504148639),(1082,117110337872019),(1083,129757741686985),(1084,132506990715044),(1089,3911115109377417396240),(1090,1531277205727518740),(1094,1031441424804323485),(1101,140754468946125),(1102,120960574890132),(1103,3416421),(1105,13134590746069945851940),(1111,959366238043398301),(1112,106115691405456),(1115,118761350307990),(1119,101167217877155),(1120,99517413482644),(1129,16845856892),(1139,122059885191318),(1158,1085496718383685828),(1165,1139531116543770772),(1169,995382389537726610),(1170,995382389537726613),(1171,141304224292976),(1173,137451907014810),(1181,12349391001),(1184,141304223629376),(1190,3481897),(1191,3514649),(1193,3837174986504583430164),(1197,8707894651364686012580),(1200,16778936483),(1209,8117436673482216865932),(1215,96716463925156082222342169),(1217,12349513897),(1220,178677753790540),(1230,125906229502100),(1234,125907034874009),(1236,12953575568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1809945 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1f43e280b50725 0x1f6195893b01d2 0x4ba075c4c901f1 0x20fc2bc81370ea2) (w 0x11b405a809701d6 0xe3c0b4893b0726 0x1f5c074832b0e72 0xcc08440b5800e)) (q (w 0xb1c01a80b5018a 0x3743f881070fd6 0x1f5c19580e90e72 0xce05487a1000e) (w 0x1c3eb80d900f9 0xcac07482a0806b 0x1c01a87d701de 0xce05487a10066))) (q (q (w 0x174c0ff878d0ca1 0x1f61b8897e806b 0x1741de81110609 0x4f202ec387064e) (w 0x3044b940b5864e 0x1f9408882d2818b 0x6f206cc3270b76 0x118c12b406380c6)) (q (w 0x18e193806281bb 0x1ec2075c67f0515 0xca44c140ef8196 0x202401f87f8820b) (w 0x4260ac84fb020f 0x107c2868511020d 0x1ec0df87d70212 0x41e03a87eb0296)))) (q (q (q (w 0x4940058485083d 0xc1408383470246 0x13c1c481790716 0x42603a87eb1162) (w 0x1efc088c1050071 0x4c20087a08227 0x1c3eb81050f7e 0x21d400540138c3e)) (q (w 0x9c241899c825f 0x118c30186670a16 0x4ce45f800a804f 0xc640ef85d30f3d) (w 0x48c00b800a826f 0xe54083401780ea 0x107a05bc0b70036 0x2da00bc125002e))) (q (q (w 0x42400b834b04e2 0x9bc08340b7872a 0xc45886f50696 0x5c02f8395016e) (w 0x10ec394841e8007 0x4dc3fc40038006 0x200c3df88090022 0x7dc30388070fae)) (q (w 0x107c0428201040a 0x91c1c480b90016 0x4fc3d08123024a 0x30c0b3801b02f2) (w 0x1d40f681a300be 0x1aa008c0030156 0xa141238433010e 0x2c00f8485002a))))) (q (q (q (q (w 0x1640a881230242 0x13c00c401580ea 0x107c325812500f6 0x2ac008808f002a) (w 0x93404940038006 0xe00186490023 0x1ed420f82730e3d 0x56323889b008a)) (q (w 0xd3c17f88731249 0x130c1a540178c8e 0x1143da841f04e6 0x191c1db83ad1136) (w 0xecc00b80388033 0x560018019002a 0x5e0fc87350f41 0x1f5c19383870b71))) (q (q (w 0x134400a81cb002e 0x19fc3658806802b 0xcc3bb889f00ba 0x80c3df88030b22) (w 0x3d401f87d7020a 0xe540e580151012 0xe200ac4710006 0x142a00ac01501fe)) (q (w 0x191c00a87f90022 0x107c21d82828023 0x924032804900b6 0xec01e800b1246) (w 0x1fe400184c30072 0xeac0a34017802a 0x92438f834b083e 0xf417e81c90016)))) (q (q (q (w 0x5c00a87f90076 0x1c7c0e4841e8033 0xd2c45882db028e 0xc643d0401b802e) (w 0x1efc4038293058e 0x200c16d82d505ba 0x10d421e8573050a 0x18e4260841f0876)) (q (w 0x1f5c1bb80171256 0x202400187b10032 0x4600d824d0022 0xc9c01d81ef025d) (w 0xe400880150ff2 0xbb439f87a08023 0x1cfc07287a0802b 0x256c06b4015802a))) (q (q (w 0x192c04b841f0a7a 0x5e1a786390c76 0xa14123805300d5 0x107c29e830504fe) (w 0x200c00b812b024e 0x217c17781cb03be 0xcb43df80330f02 0x29418e80ed0612)) (q (w 0x1bbc00480050f42 0x1ec41c3837705d6 0x36c39a40178006 0xc3d88015002e) (w 0x82c1424015870e 0xc240298607065a 0x254035841f060a 0x24ac1c8812b024e)))))) (q (q (q (q (q (w 0x5440488d3042a 0x24002801105d6 0x6f2002c3870dde 0x1f5c19383090122) (w 0x1ec2002c387000a 0xddc1ba87e10006 0x3ca004c64d06be 0x1fa008c08d01a6)) (q (w 0x5619580e90f8e 0x22dc42e817501f1 0xab4357401787de 0x6e14e86108033) (w 0x5e23284a3002d 0x20a01ec17f0445 0xa74243403f811a 0x218403c404588ca))) (q (q (w 0x15ac42940498a1e 0x21940b880cf0092 0x26241ea404988c6 0x16603787a680a7) (w 0x56a02dc2dd0f99 0x1f3202ec1410432 0x12d4297405f917e 0x1ae07587cc80cb)) (q (w 0x26326800908c1 0x1dda03ac7130e8d 0xb415a407980ee 0x1d8c05d8132805b) (w 0x26743e6407b866a 0x20e10087cc80ff 0x1f32042c1ef0f99 0xa043e640878bfa)))) (q (q (q (w 0x24641d87cc811f 0x1f32049c2590411 0x13c3e640958496 0x25e46087cc809f) (w 0x1f32052c2770f99 0x9743e640ab848a 0x2e645787cc816f 0x20ca05dc88d0f99)) (q (w 0x4743e640d384b2 0x36e3da87cc81af 0x1f3201dc03b0f99 0x16ac3e64027804e) (w 0x1600287cc81cb 0x1f3205ac0b50f99 0x4343e640438086 0xe00187cc81d3))) (q (q (w 0x36a03dc07b0f99 0x20c1fe40db8c86 0x3ae24580970602 0x26426881150299) (w 0x1b7c4388341009e 0x1edc004831b0eaa 0x20d43c0885f0eea 0x552076c0330eee)) (q (w 0x107404a8103037e 0x171c048808f0836 0x13841b18651009e 0x1f5c14c87f90f86) (w 0x1f841b287b101da 0xdf41c689a9070e 0xcc3bb88350776 0x17dc43b404f9012))))) (q (q (q (q (w 0xf6c01f890d083e 0x13b423c403f8b52 0x2a43bb8827014e 0x1efc30f81451012) (w 0x23e00387d7020a 0x23c048c0cd0f61 0x1fe400687eb0cfe 0x202047c0070fae)) (q (w 0x33c022408186de 0x1f5c04ac08f0196 0x35c3eb40cb800e 0x26c35740ed800e) (w 0xc409680fb003a 0x15c3f8401d864a 0x1f4199808f003a 0xdc41d482ad063e))) (q (q (w 0x1e0438480cb0f62 0x4143df83250152 0x763f580070fae 0x34405e80850015) (w 0x23c00e81bd01fe 0x46a00ec0070fae 0x1f61c180578202 0x76047801d1012)) (q (w 0x1e2a03ec07d011d 0xaa444140f58b22 0x208c016819b0482 0xb62cd832500da) (w 0x4e412f82610335 0x16cc2f0802d0232 0x11426880670cae 0x28c07d80990136)))) (q (q (q (w 0xfc3f88031025a 0x1ec41bc808f064a 0xccc3ba87b70196 0x1ddc41a86e10d92) (w 0x1efc00e80a90f02 0x202400387d7020a 0x177c07a402d80fa 0x227c00e802d1006)) (q (w 0x1f440480a90eee 0x1c3eb81050f7e 0xb406c87e0805b 0x1c2404087eb0cfe) (w 0x2024054801d0f02 0x1f5c08287bf00fa 0x6f43f5401d800e 0xc409681810132))) (q (q (w 0xb608287bf064a 0x1f5c08280f50f7d 0x164419281e5000e 0x1c3eb81050f7e) (w 0x1644192864080db 0x5a03ec1050f7e 0x227c2b283c51236 0x76c2c8807d0eee)) (q (w 0x4143df81450ff2 0x119401140178fe2 0x5c04c80f701be 0x187c0a287f90fe2) (w 0x1b42ef8809003a 0x1f5c08287bf064a 0x1df403e4017800e 0x1f5c00b802d129a))))))) (q (q (q (q (q (q (w 0x1dfc03e4017800e 0x1c3eb8017129e 0x166c09487f0802f 0x1fe41b682b31062) (w 0x51401285f50f62 0x1efc192861f0026 0x5c401801d020a 0x1fc2011c0070fae)) (q (w 0x21e409481cb0336 0xde432a4025864a 0x2a43bb84e9106a 0x1c3eb81050f7e) (w 0xb600e80231012 0x1fac01680630f61 0x2a43c087090102 0x5c40180231012))) (q (q (w 0x1c3eb81050f7e 0x105425187f0802f 0x3ea011c4650772 0x1fc4018819b0032) (w 0x1bc005819d0946 0x25c18081cb0106 0x147401180990136 0x1b843a7803d0a5a)) (q (w 0x164432087810efe 0x9c07288031282 0x5143d887f909ae 0x1efc192861f0026) (w 0x7400387d7020a 0xbc3f04019802e 0xdc1ac800b0f62 0x25c18087eb0106)))) (q (q (q (w 0xc940118099037a 0x4143df80a90efe 0xecc30d800a8047 0x2d402780850106) (w 0x1ec402d83270606 0x2840b987eb0132 0x1b8c01187f9001a 0x13543bb8827106a)) (q (w 0x1efc00c88090152 0x7400387d7020a 0xcc3df4019802e 0x3840324023820a) (w 0x1dbc1dc80f70f4e 0x164413d88230136 0x9c3d888030146 0xc9440485e50026))) (q (q (w 0x1ddc44f81050f7e 0x1a1c3a3877f0e9e 0xccc00c84170ebe 0x7400b80230f02) (w 0xb630f80070fae 0x1e9c03281630a5d 0x1d1c3b783b901ee 0x4c4244402f8d0e)) (q (w 0x11943f884a3113a 0xf60b18520806f 0x214405883cb0055 0xc407d808b007a) (w 0xc940178099006e 0x1c643bf874f0da6 0x1a1c3a387250d56 0x8c3c083330032))))) (q (q (q (q (w 0x1fe4016861f003a 0x1f5c08287bf0b22 0x17c005402b800e 0x1fa016c0d1017a) (w 0x34403f402f817a 0x2642d483b4806f 0xdc0058097016e 0x4143df8325005e)) (q (w 0x1f5c01187810666 0x200c017c017000e 0x162015c7f90056 0xc942c8807303a2) (w 0x178c328403789c2 0x14c43a98823006e 0x514014880909c2 0x1efc19280190056))) (q (q (w 0x1e043708333020a 0x1d3c3bb8835104e 0x7400b80230efe 0x6630f80070fae) (w 0x138403080d71005 0x4143df81451012 0x5c0118777106a 0x187c00387d7003a)) (q (w 0xae00b80ec8053 0x1344274869501d5 0x17342af8061078a 0x1efc01588030b22) (w 0x1ddc41a889f020a 0x1fe400e80170046 0xae00387d70052 0x324180809f01d5)))) (q (q (q (w 0x142c40186670b22 0x4143df8087004e 0xac40440378b66 0x227c01487f9006e) (w 0x1f5c00b80230eee 0x109c3284029800e 0x1ddc41a84e50a62 0x74011877f0e9e)) (q (w 0xa400c80070fae 0x2fc211855e8057 0xbc40185910a62 0x5143d887f909ce) (w 0x104401588090026 0x227c3a780290032 0x5c01187770efe 0x1f5c08287bf003a))) (q (q (w 0x15a00bc61f000e 0x1ec40c381850b5e 0x44a00cc0170026 0x187c00c87f9028a) (w 0x61407787f88033 0x185c0d4401d801a 0x1e04370859d004a 0x19fc03385e90152)) (q (w 0x1c3eb81050f7e 0x8e00b801d0fd6 0x11e2012c67f0199 0x2a43bb8827014e) (w 0x244014c1050f7e 0x1c3eb80230ff2 0x134400e87eb0cfe 0x943f54023802e)))))) (q (q (q (q (q (w 0xae3d88039001a 0xac27680290071 0x64a014c0191012 0xa7400d80f3078a) (w 0x85c05787d68057 0x264240847f019e 0x217c00dc01b008a 0x4443df80a90f02)) (q (w 0x5c19181850f62 0xbe01487f90046 0x2a43bf86d30055 0x1fac33f80310b36) (w 0x1fe401f87f1005e 0x5c0bd80230052 0x1efc196805c8047 0xfc01787eb0046))) (q (q (w 0x8e07880290ff2 0x743fc801b0f61 0x217c192800d030a 0x6ea00dc0a90f02) (w 0x200c0bd84ed00e6 0x1fac33f80a90eee 0x8c08887bf0036 0x7600b80191012)) (q (w 0x443f880310055 0x2543d8801d0ff2 0x1b4c401859102f6 0x1fac33f80a90efe) (w 0x8c08887bf0036 0x177c0384011802e 0xc9c06c806b0ece 0x4426880250cfe)))) (q (q (q (w 0x2a43bb880302f6 0x4443df801b0fd6 0x5c00c88090046 0x1f5c00488408023) (w 0x2a43c0885f0022 0x200c08887bf064a 0x2600c88090046 0x99c193805b009d)) (q (w 0x1ddc44f80070fae 0x20240bd85910152 0x240c787eb0032 0x1f5a008c113002e) (w 0x44401800700c6 0x63c0c387eb0f62 0x3a003c0170012 0x9ec2b380350216))) (q (q (w 0x262cb85d30c52 0x226a007c44907f5 0x274108401188c6 0x11c0f382c104f6) (w 0x1e043bb86e1113e 0x189432085d703b6 0x175c2c8804d0eda 0x9e43eb4017856e)) (q (w 0xc9418d87eb0f42 0xe843f540198642 0x31406080a48037 0x30c32884d10002) (w 0x20d405a8003041e 0x640480330eee 0x43d884ed1089 0x1ddc238861f0ba6))))) (q (q (q (q (w 0x2024019859100f2 0x1c02187a08003 0x164403c8001100e 0x64048033064e) (w 0x176c03480ad0f61 0x26943d08007100e 0xc9c00088030156 0x640480330eee)) (q (w 0x107c23389610041 0x43c33380e90fba 0x39407e808d018e 0x543d08007072a) (w 0x22400482308007 0x214c01d800b0396 0x1b4420287b10172 0x1df438486e1113e))) (q (q (w 0x202401987810eee 0x11c419085910006 0x201c08287bf057e 0x5c00a87a1000e) (w 0x543d08007100e 0xe08287bf0642 0x34004c0150f41 0xe40180030ff2)) (q (w 0x43fc802d0379 0x7608287bf064e 0x17c04180050015 0x38a002c32705fa) (w 0x61c09a8953022e 0x199c23e804b09a2 0x171c0d986ad0d36 0x228c2b083c90e56)))) (q (q (q (w 0x1b24413889f0976 0xf341e787810eee 0x26407f81cb0e6e 0xccc0c18775037a) (w 0x2f43fc86410f02 0x264064800b0112 0x3fc0de805f0106 0x164400287e1064e)) (q (w 0x201c08287bf064a 0x7403d87a1000e 0x17c0df40058fd6 0x143d88327037a) (w 0x5c40340058fd6 0x400980190017 0x4143df82990ff2 0x200c00180050fd6))) (q (q (w 0x3540e0893a8027 0x6f400f80d30126 0x1fac082832701fe 0x4c4018003000a) (w 0xc00d401388e2 0x2a009c0130ff2 0x4c3d08325000e 0xc00281050f7e)) (q (w 0x10403d40039006 0x1fc440180070f42 0xcc3bb889f0006 0x1efa002c1050f7e) (w 0x744038105002e 0x1efc40187a1064a 0x164048005020a 0x1644002807700f5)))))))) (q (q (q (q (q (w 0x202401987771006 0x1ec2002c1050f7e 0x47c20281cb10a6 0x1c00688070ff2) (w 0x1e0438480030fe2 0x1fac08287bf0066 0x160048809000a 0x33c09681850f61)) (q (w 0x1e0419983010132 0x1fe408f86410396 0x1e84003800d100e 0x200c2c88321002a) (w 0xc3f881050f7e 0x1a8c26880ea8017 0xc942b481870132 0x33c28780ea8027))) (q (q (w 0x3c1e280130f62 0x1e043bf83330da6 0x1644072847d0c82 0x1400587eb1006) (w 0xc3f88031064a 0x1c40381050f7e 0x76c15b81f08027 0x1efc00388070026)) (q (w 0xc3f88803020a 0x158a004c7f90012 0x198c26885c70b6e 0x1fc41e385910cca) (w 0x1400480510006 0x4143df880303b6 0x249c1f1847c8027 0x1408287bf0026)))) (q (q (q (w 0x241e3800b0fd6 0x4e40180030fe2 0x11f432080b3001d 0x1ec43c980e6802f) (w 0x199444d8811083e 0x514018801701b6 0x4c03d87a1064a 0x1fac00483c700a2)) (q (w 0xc3f880050016 0x4143df88030b22 0x1fc406f88e68007 0x61c05386a312a6) (w 0x1fe407384bf097a 0x2044285841f0f62 0x199400880dd09a2 0x165c192800308c6))) (q (q (w 0x4143df8007100e 0x61402a40058f42 0x1fe401380490f62 0x165c00187eb001a) (w 0x1efc3d08007100e 0x1c8c0014009820a 0x2c32f81288017 0x14a005c003000a)) (q (w 0x3c26b86290b6a 0xc435184490bce 0x61c407800b0fe2 0x12415b87b10aba) (w 0xc2ac87f9004e 0x1d3c36987810dc2 0x19043be86d10efe 0x165c192800908fa))))) (q (q (q (w 0x1efc3d08007100e 0xa005c005020a 0x46004800f80c6 0x254c23b80750079) (w 0x29c296880f110a 0x443d884e3030e 0xccc413874f0016 0x19043c087770efe)) (q (w 0x165c002800908fa 0x1e841928007100e 0xc2ac81050f7e 0x50c05d4005802a) (w 0x3c3f5800d0ff2 0xc3d08007100e 0x1efc00288090066 0x2600a87b1020a))) (q (q (w 0xbf40f9887510cd 0xc19380010ff2 0x600281050f7e 0x1e840038405100d) (w 0x2400087eb002a 0x202401987810e12 0xe408287bf000a 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h59 h60 h64 h89 h91 h94 h122 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u107 := (R (R (R Z4146 u43 43) u63 63) u127 127)
  have u115 := (R (R (R Z4161 u51 51) u63 63) u127 127)
  have good : Claims4 f s1809945 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4154,(R u1 Z5 1),(R u1 Z5 1)⟩,Z907,Z1850,Z2796⟩,⟨(R u71 Z367 71),(R Z1126 u94 94),Z2158,Z3319⟩,⟨Z575,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2367,Z3613⟩,⟨Z768,Z1556,(R (R u115 Z2644 115) u123 123),Z3864⟩⟩,⟨⟨(R u65 Z70 65),Z976,Z1905,Z2878⟩,⟨Z450,(R u71 Z1172 71),(R u107 Z2250 107),Z3385⟩,⟨Z628,(R u60 Z1412 60),(R (R (R Z2408 u39 39) u43 43) u63 63),Z3661⟩,⟨Z795,Z1627,(R u115 Z2677 115),(R (R Z3959 u63 63) u127 127)⟩⟩,⟨⟨(R Z188 u67 67),Z1028,Z1957,(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64)⟩,⟨Z478,Z1201,(R u101 Z2310 101),Z3443⟩,⟨Z682,(R (R Z1470 u25 25) u61 61),Z2480,Z3743⟩,⟨(R u65 Z840 65),(R Z1656 u94 94),(R u101 Z2736 101),Z3999⟩⟩,⟨⟨(R u7 Z314 7),Z1095,Z2057,(R Z3205 u122 122)⟩,⟨Z494,Z1225,Z2341,Z3515⟩,⟨(R u7 Z722 7),Z1508,(R (R Z2563 u49 49) u58 58),Z3818⟩,⟨Z880,Z1755,Z2773,(R (R Z4064 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4167 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z913,Z1866,Z2800⟩,⟨Z387,(R u7 Z1137 7),(R Z2167 u122 122),Z3325⟩,⟨Z593,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2371,Z3619⟩,⟨Z774,Z1581,(R u60 Z2658 60),Z3874⟩⟩,⟨⟨Z155,Z989,(R u37 Z1910 37),(R Z2885 u64 64)⟩,⟨Z454,Z1183,(R u107 Z2256 107),Z3403⟩,⟨Z641,(R u91 Z1422 91),Z2435,Z3668⟩,⟨Z799,(R Z1632 u64 64),Z2685,Z3965⟩⟩,⟨⟨(R Z269 u5 5),Z1054,Z2028,(R u121 Z3149 121)⟩,⟨Z482,Z1209,(R u101 Z2317 101),Z3458⟩,⟨Z696,Z1493,Z2485,Z3756⟩,⟨(R Z859 u89 89),Z1727,Z2754,Z4011⟩⟩,⟨⟨(R u71 Z330 71),Z1100,(R u121 Z2100 121),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u107 (R u91 Z529 91) 107),Z1233,Z2345,Z3545⟩,⟨(R u71 Z736 71),Z1512,Z2583,Z3825⟩,⟨Z891,(R Z1761 u97 97),Z2780,Z4075⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z943 u3 3) u27 27) u51 51),(R u37 Z1875 37),Z2810⟩,⟨(R u65 Z415 65),(R u7 Z1146 7),(R u107 Z2205 107),Z3331⟩,⟨Z597,Z1394,Z2375,Z3635⟩,⟨Z778,(R u91 Z1590 91),(R u60 Z2662 60),Z3879⟩⟩,⟨⟨Z161,Z996,(R u101 Z1933 101),Z2903⟩,⟨Z465,Z1191,(R Z2275 u124 124),Z3428⟩,⟨(R Z651 u69 69),(R u91 Z1428 91),(R (R Z2461 u44 44) u64 64),Z3691⟩,⟨Z803,Z1641,(R Z2699 u124 124),(R (R Z3979 u63 63) u127 127)⟩⟩,⟨⟨Z288,Z1067,(R Z2035 u39 39),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z486,Z1215,Z2329,Z3477⟩,⟨(R Z702 u94 94),(R (R Z1498 u89 89) u94 94),(R u121 Z2519 121),Z3763⟩,⟨Z868,(R Z1734 u33 33),Z2762,Z4025⟩⟩,⟨⟨(R u7 Z340 7),Z1108,Z2117,Z3310⟩,⟨Z546,(R (R Z1310 u25 25) u58 58),Z2354,Z3568⟩,⟨(R u71 Z746 71),Z1516,(R Z2591 u122 122),Z3830⟩,⟨Z897,Z1818,Z2786,(R (R Z4113 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u115 (R u91 Z952 91) 115),(R u101 Z1891 101),(R u115 Z2839 115)⟩,⟨Z440,(R u71 Z1165 71),(R (R u107 Z2219 107) u123 123),Z3339⟩,⟨Z609,Z1408,Z2380,Z3645⟩,⟨Z788,Z1608,Z2666,Z3945⟩⟩,⟨⟨Z184,Z1020,(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨Z472,Z1196,(R u37 Z2291 37),Z3434⟩,⟨Z676,(R Z1446 u124 124),Z2471,Z3713⟩,⟨Z811,Z1652,(R u37 Z2716 37),Z3992⟩⟩,⟨⟨Z293,Z1076,Z2052,(R (R Z3184 u58 58) u64 64)⟩,⟨Z490,Z1221,Z2335,Z3500⟩,⟨(R u7 Z707 7),Z1504,Z2541,Z3801⟩,⟨Z876,Z1750,Z2767,Z4053⟩⟩,⟨⟨(R u71 Z361 71),Z1115,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3315 u124 124) u127 127)⟩,⟨(R Z570 u44 44),(R Z1314 u58 58),Z2361,Z3598⟩,⟨Z754,Z1520,(R u115 Z2636 115),Z3860⟩,⟨Z903,(R Z1843 u44 44),Z2792,(R (R Z4139 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z4157 u63 63) u127 127),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z908,Z1852,Z2797⟩,⟨(R u71 Z368 71),(R Z1127 u94 94),Z2161,Z3321⟩,⟨Z584,(R (R Z1340 u94 94) u122 122),Z2368,Z3615⟩,⟨Z769,(R (R Z1578 u27 27) u63 63),(R (R u115 Z2645 115) u123 123),Z3866⟩⟩,⟨⟨(R u65 Z71 65),Z980,(R u37 Z1906 37),(R Z2880 u64 64)⟩,⟨Z451,(R u71 Z1174 71),(R u107 Z2251 107),Z3386⟩,⟨Z631,(R u60 Z1413 60),(R u107 Z2409 107),Z3663⟩,⟨Z796,(R Z1628 u64 64),(R u115 Z2679 115),Z3960⟩⟩,⟨⟨(R Z189 u67 67),Z1041,Z2011,(R u121 Z3136 121)⟩,⟨Z479,Z1202,(R u101 Z2311 101),Z3446⟩,⟨Z685,(R (R Z1472 u25 25) u61 61),Z2482,Z3746⟩,⟨(R u65 Z843 65),(R Z1658 u94 94),(R u101 Z2738 101),Z4002⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1097,(R Z2062 u103 103),(R (R Z3206 u94 94) u122 122)⟩,⟨(R (R (R Z519 u3 3) u27 27) u43 43),Z1226,Z2342,Z3524⟩,⟨(R u7 Z723 7),Z1509,(R Z2564 u49 49),Z3820⟩,⟨Z882,Z1756,Z2776,Z4067⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z914,Z1867,Z2801⟩,⟨(R u1 Z389 1),(R u7 Z1139 7),(R Z2168 u122 122),Z3326⟩,⟨Z594,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2372,Z3620⟩,⟨Z775,Z1582,Z2659,Z3875⟩⟩,⟨⟨Z156,Z992,(R u37 Z1911 37),Z2887⟩,⟨Z455,Z1184,(R u107 Z2258 107),Z3415⟩,⟨Z644,(R u91 Z1423 91),Z2450,Z3670⟩,⟨Z800,Z1637,Z2686,Z3971⟩⟩,⟨⟨(R Z270 u5 5),Z1056,Z2031,(R u121 Z3150 121)⟩,⟨Z483,Z1210,(R u101 Z2320 101),Z3469⟩,⟨(R Z699 u94 94),(R (R Z1494 u89 89) u94 94),Z2486,Z3759⟩,⟨Z864,Z1728,Z2755,Z4013⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1102,(R u121 (R u107 Z2102 107) 121),Z3304⟩,⟨(R u91 Z531 91),Z1288,Z2346,Z3550⟩,⟨(R u71 Z739 71),Z1513,Z2586,Z3827⟩,⟨Z892,Z1765,Z2781,(R (R Z4078 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z945 91),(R u37 Z1876 37),(R (R (R Z2831 u39 39) u51 51) u63 63)⟩,⟨(R u65 Z418 65),(R u7 Z1148 7),(R u107 Z2207 107),Z3333⟩,⟨Z598,Z1405,Z2376,Z3637⟩,⟨Z780,(R u91 Z1591 91),Z2663,Z3881⟩⟩,⟨⟨Z178,Z1017,(R u101 Z1934 101),Z2907⟩,⟨Z467,Z1193,Z2276,Z3430⟩,⟨Z652,Z1431,Z2463,Z3708⟩,⟨Z804,Z1642,Z2700,Z3980⟩⟩,⟨⟨Z289,(R Z1072 u69 69),Z2048,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z487,Z1217,Z2330,Z3483⟩,⟨(R Z703 u94 94),Z1501,(R u121 Z2523 121),Z3776⟩,⟨Z869,(R Z1735 u33 33),Z2764,Z4027⟩⟩,⟨⟨(R u7 Z342 7),Z1109,Z2135,(R (R Z3311 u124 124) u127 127)⟩,⟨Z551,(R (R Z1311 u25 25) u58 58),Z2356,Z3569⟩,⟨(R u71 Z748 71),Z1517,(R Z2592 u122 122),Z3854⟩,⟨Z899,Z1831,Z2788,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u115 (R u91 Z958 91) 115),(R u101 Z1892 101),(R u115 Z2845 115)⟩,⟨Z441,(R u71 Z1167 71),(R (R u107 Z2220 107) u123 123),Z3380⟩,⟨Z618,(R u60 Z1409 60),Z2381,Z3651⟩,⟨Z790,Z1609,(R u60 Z2667 60),Z3953⟩⟩,⟨⟨Z185,Z1021,(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨Z473,Z1197,(R (R Z2299 u41 41) u61 61),Z3436⟩,⟨Z678,Z1447,Z2473,Z3715⟩,⟨(R u1 Z814 1),(R Z1653 u94 94),(R (R Z2722 u49 49) u61 61),Z3993⟩⟩,⟨⟨(R Z295 u69 69),Z1079,Z2054,Z3186⟩,⟨Z491,Z1222,Z2336,Z3506⟩,⟨(R u7 Z710 7),Z1505,Z2553,Z3806⟩,⟨Z877,Z1752,Z2768,Z4058⟩⟩,⟨⟨(R u71 Z362 71),Z1121,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3316 u124 124)⟩,⟨(R Z571 u44 44),Z1328,Z2362,Z3604⟩,⟨Z758,Z1526,(R u115 Z2639 115),Z3861⟩,⟨Z904,(R Z1844 u44 44),Z2793,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4163,(R u65 Z21 65),(R u65 Z21 65)⟩,Z909,Z1858,Z2798⟩,⟨(R u71 Z370 71),(R Z1128 u94 94),(R Z2164 u122 122),Z3322⟩,⟨Z585,(R u91 Z1375 91),Z2369,Z3616⟩,⟨Z770,(R (R Z1579 u27 27) u63 63),(R (R u115 Z2646 115) u123 123),Z3868⟩⟩,⟨⟨Z87,Z982,(R u37 Z1907 37),(R Z2881 u64 64)⟩,⟨Z452,(R u71 Z1175 71),(R u107 Z2253 107),Z3388⟩,⟨Z635,(R u60 Z1414 60),(R u107 Z2415 107),Z3665⟩,⟨Z797,(R Z1629 u64 64),(R u115 Z2680 115),Z3961⟩⟩,⟨⟨(R Z190 u67 67),(R Z1046 u5 5),Z2022,(R u121 Z3137 121)⟩,⟨Z480,Z1205,(R u101 Z2313 101),Z3452⟩,⟨Z689,(R (R Z1473 u25 25) u61 61),Z2483,Z3750⟩,⟨(R u65 Z849 65),Z1712,(R u101 Z2740 101),Z4005⟩⟩,⟨⟨(R u71 Z320 71),Z1098,(R u121 (R u107 Z2093 107) 121),(R (R Z3207 u94 94) u122 122)⟩,⟨(R u91 Z522 91),Z1227,Z2343,Z3528⟩,⟨(R u7 Z725 7),Z1510,(R (R Z2565 u49 49) u58 58),Z3823⟩,⟨Z884,Z1758,Z2777,Z4070⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z917,Z1868,Z2803⟩,⟨(R u1 Z398 1),(R u7 Z1143 7),(R Z2169 u122 122),Z3327⟩,⟨Z595,(R (R u91 Z1392 91) u123 123),Z2373,Z3632⟩,⟨Z776,(R u91 Z1584 91),Z2660,Z3876⟩⟩,⟨⟨Z158,Z994,(R u37 Z1913 37),Z2894⟩,⟨Z456,Z1187,Z2260,Z3424⟩,⟨(R Z647 u69 69),(R u91 Z1425 91),(R (R Z2458 u44 44) u64 64),Z3689⟩,⟨Z801,Z1638,Z2689,Z3973⟩⟩,⟨⟨Z285,Z1058,(R Z2033 u39 39),Z3158⟩,⟨Z484,Z1212,(R u101 Z2322 101),Z3470⟩,⟨Z700,(R (R Z1495 u89 89) u94 94),Z2487,Z3760⟩,⟨Z865,Z1729,Z2758,(R (R Z4016 u63 63) u127 127)⟩⟩,⟨⟨Z334,Z1103,(R u121 (R u107 Z2106 107) 121),Z3305⟩,⟨(R u107 (R u91 Z535 91) 107),Z1302,Z2348,Z3564⟩,⟨(R u71 Z742 71),Z1514,(R Z2588 u122 122),Z3828⟩,⟨Z894,(R (R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43) u51 51),Z2783,Z4107⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u115 Z947 115),(R u37 Z1885 37),(R (R (R Z2832 u39 39) u51 51) u63 63)⟩,⟨(R u65 Z424 65),(R u7 Z1149 7),(R u107 Z2211 107),Z3335⟩,⟨Z599,Z1406,Z2377,Z3641⟩,⟨Z782,Z1606,(R u60 Z2664 60),Z3940⟩⟩,⟨⟨Z179,Z1018,(R u101 Z1936 101),Z2908⟩,⟨Z469,Z1194,(R u37 Z2278 37),Z3432⟩,⟨Z674,Z1432,Z2464,Z3710⟩,⟨Z806,Z1650,(R u37 Z2703 37),Z3983⟩⟩,⟨⟨Z290,(R Z1073 u69 69),Z2049,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z488,Z1219,Z2332,Z3485⟩,⟨(R Z704 u94 94),Z1502,(R u121 (R u115 Z2525 115) 121),Z3778⟩,⟨Z873,(R Z1737 u33 33),Z2765,Z4030⟩⟩,⟨⟨(R u7 Z343 7),Z1112,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3312 u124 124) u127 127)⟩,⟨Z557,(R (R Z1312 u25 25) u58 58),Z2358,Z3570⟩,⟨(R u71 Z749 71),Z1518,(R Z2593 u122 122),Z3858⟩,⟨Z901,(R Z1839 u44 44),Z2790,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u115 (R u91 Z961 91) 115),(R u101 Z1901 101),(R (R Z2856 u103 103) u127 127)⟩,⟨Z443,(R u71 Z1169 71),(R (R u107 Z2221 107) u123 123),Z3382⟩,⟨(R Z621 u5 5),(R u60 Z1410 60),Z2382,Z3656⟩,⟨Z791,Z1612,(R u115 Z2674 115),Z3954⟩⟩,⟨⟨Z186,Z1023,(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨Z476,Z1199,(R u101 Z2304 101),Z3437⟩,⟨Z679,Z1455,Z2475,Z3733⟩,⟨(R u1 Z823 1),(R Z1654 u94 94),(R u101 Z2729 101),Z3995⟩⟩,⟨⟨(R Z296 u69 69),Z1083,Z2055,Z3187⟩,⟨Z492,Z1223,Z2339,Z3509⟩,⟨(R u7 Z713 7),Z1506,Z2560,Z3810⟩,⟨Z878,Z1753,Z2770,Z4059⟩⟩,⟨⟨(R u71 Z365 71),(R Z1123 u94 94),(R (R Z2143 u44 44) u58 58),Z3317⟩,⟨(R Z572 u44 44),(R (R (R Z1336 u89 89) u94 94) u122 122),Z2365,Z3610⟩,⟨Z764,Z1553,(R (R u115 Z2641 115) u123 123),Z3862⟩,⟨Z905,Z1847,Z2794,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4164 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,Z910,Z1865,Z2799⟩,⟨Z386,(R u7 Z1135 7),(R Z2166 u122 122),Z3324⟩,⟨Z588,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2370,Z3618⟩,⟨Z771,(R u91 Z1580 91),Z2647,Z3873⟩⟩,⟨⟨Z141,Z986,(R u37 Z1908 37),(R Z2884 u64 64)⟩,⟨Z453,Z1182,(R u107 Z2254 107),Z3390⟩,⟨Z637,(R u91 Z1421 91),(R (R Z2432 u103 103) u127 127),Z3666⟩,⟨Z798,(R Z1631 u64 64),(R u115 Z2683 115),Z3964⟩⟩,⟨⟨Z247,Z1051,Z2025,(R u121 Z3138 121)⟩,⟨Z481,Z1206,(R u101 Z2316 101),Z3454⟩,⟨Z691,Z1487,Z2484,Z3754⟩,⟨(R u65 Z856 65),Z1726,Z2753,Z4008⟩⟩,⟨⟨(R u71 Z321 71),Z1099,(R u121 Z2096 121),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u91 Z525 91),Z1228,Z2344,Z3534⟩,⟨(R u71 Z733 71),Z1511,(R Z2567 u58 58),Z3824⟩,⟨Z889,(R Z1760 u97 97),Z2778,Z4073⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z918,Z1869,Z2805⟩,⟨(R (R Z410 u25 25) u41 41),(R u7 Z1145 7),(R u107 Z2198 107),Z3328⟩,⟨Z596,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2374,Z3633⟩,⟨Z777,(R u91 Z1585 91),(R u60 Z2661 60),Z3878⟩⟩,⟨⟨Z160,Z995,(R u101 Z1932 101),Z2899⟩,⟨Z459,Z1189,Z2267,Z3427⟩,⟨(R Z649 u69 69),(R u91 Z1426 91),(R (R Z2460 u44 44) u64 64),Z3690⟩,⟨Z802,Z1639,Z2692,Z3974⟩⟩,⟨⟨Z287,Z1064,(R Z2034 u39 39),Z3178⟩,⟨Z485,Z1213,Z2325,Z3472⟩,⟨(R Z701 u94 94),(R (R Z1496 u89 89) u94 94),(R u121 (R u115 Z2516 115) 121),Z3762⟩,⟨Z866,Z1732,Z2760,Z4019⟩⟩,⟨⟨(R u7 Z335 7),Z1105,(R u121 Z2109 121),Z3306⟩,⟨(R u107 (R u91 Z538 91) 107),(R Z1309 u25 25),Z2353,Z3566⟩,⟨(R u71 Z745 71),Z1515,(R Z2589 u122 122),Z3829⟩,⟨Z895,(R u115 (R u107 Z1799 107) 115),Z2784,Z4110⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u91 Z948 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u115 Z2833 115)⟩,⟨(R Z436 u89 89),(R u71 Z1163 71),(R (R u107 Z2217 107) u123 123),Z3337⟩,⟨Z602,(R u60 Z1407 60),Z2378,Z3644⟩,⟨Z787,Z1607,(R u60 Z2665 60),Z3944⟩⟩,⟨⟨Z183,Z1019,(R u101 Z1937 101),Z2910⟩,⟨Z470,Z1195,(R u37 Z2285 37),Z3433⟩,⟨Z675,Z1437,Z2465,Z3712⟩,⟨Z809,Z1651,(R u37 Z2710 37),Z3984⟩⟩,⟨⟨Z291,(R Z1075 u69 69),Z2051,(R (R Z3183 u58 58) u61 61)⟩,⟨Z489,Z1220,Z2333,Z3491⟩,⟨Z705,Z1503,(R u121 (R u115 Z2529 115) 121),Z3780⟩,⟨Z875,Z1749,Z2766,(R (R Z4033 u63 63) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z1114,(R (R Z2139 u41 41) u44 44),(R (R Z3313 u124 124) u127 127)⟩,⟨(R Z569 u44 44),(R (R Z1313 u25 25) u58 58),Z2359,Z3589⟩,⟨(R u71 Z751 71),Z1519,(R u115 Z2630 115),Z3859⟩,⟨Z902,(R Z1842 u44 44),Z2791,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z970,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2859⟩,⟨Z444,(R u71 Z1171 71),(R (R u107 Z2222 107) u123 123),Z3384⟩,⟨Z626,Z1411,Z2386,Z3658⟩,⟨Z794,Z1614,(R u115 Z2676 115),Z3956⟩⟩,⟨⟨Z187,Z1025,(R u101 Z1941 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨Z477,Z1200,(R u101 Z2307 101),Z3439⟩,⟨Z680,(R (R Z1469 u25 25) u61 61),Z2477,Z3742⟩,⟨(R (R Z833 u25 25) u49 49),(R Z1655 u94 94),(R u101 Z2734 101),(R (R Z3998 u63 63) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z1092,Z2056,Z3198⟩,⟨Z493,Z1224,Z2340,Z3512⟩,⟨(R u7 Z716 7),Z1507,(R (R Z2562 u49 49) u58 58),Z3816⟩,⟨Z879,Z1754,Z2771,Z4061⟩⟩,⟨⟨(R u71 Z366 71),(R Z1124 u94 94),Z2152,Z3318⟩,⟨Z573,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2366,Z3611⟩,⟨Z765,Z1555,(R (R u115 Z2642 115) u123 123),Z3863⟩,⟨Z906,Z1849,Z2795,(R (R Z4152 u63 63) u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
