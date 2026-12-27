import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2471843 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 139654083887216) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 8892402629997261095088)) (node (lf 14161191059) (lf 91882494649641645491191824) (lf 1794259) (lf 572024230805094462)) (node (lf 102814874558611) (lf 9076653869361651925158) (lf 1053968771944571042) (lf 94568200896536)) (node (lf 15235063971) (lf 106115691405471) (lf 15906726115) (lf 102266795671606))) (node (node (lf 40134926082057) (lf 1053944579064430763) (lf 1513271053890756624) (lf 1859763)) (node (lf 99516339658901) (lf 132504104607889) (lf 1843357) (lf 141304359002305)) (node (lf 10805813389) (lf 833265998702641304) (lf 531485236149411878) (lf 102265050841116)) (node (lf 99517413499043) (lf 9371810785588483047582) (lf 132507057873069) (lf 125356808634426))) (node (node (lf 1155085) (lf 1062946280693907596) (lf 14698569875) (lf 17114783927)) (node (lf 100615582834835) (lf 6863008549520194945170) (lf 140202833862871) (lf 3195149)) (node (lf 8191210140627843104918) (lf 35738222026781) (lf 57731273498697) (lf 1376296)) (node (lf 56628003282983) (lf 141300197630113) (lf 8855504637150434525356) (lf 1835104))) (node (node (lf 3288473609) (lf 16040452267) (lf 8191327264458147414166) (lf 17114816699)) (node (lf 88520954929301) (lf 101167217803412) (lf 6510215200) (lf 3309873)) (node (lf 87046200935750735069642768) (lf 68723570745373) (lf 7047028777) (lf 125355869110316)) (node (lf 1384489) (lf 127008023060679) (lf 1080995317913796782) (lf 131955757547606)))) (node (node (node (lf 10000343173) (lf 8560118009301034107016) (lf 15705260236) (lf 1007735)) (node (lf 14161240211) (lf 106114751783081) (lf 16846151899) (lf 141304358985951)) (node (lf 120409073868947) (lf 9076653868811560468630) (lf 59380608049188) (lf 105563317338136)) (node (lf 12013887651) (lf 140200686117047) (lf 16846282987) (lf 117659958689846))) (node (node (lf 92918464454789) (lf 33538393350181) (lf 132506252353737) (lf 1040503)) (node (lf 12147957909) (lf 3959857203) (lf 2072781) (lf 141304224686305)) (node (lf 6375596055) (lf 4501284810151336230954) (lf 131407143526567) (lf 117658213859356)) (node (lf 95119098552453) (lf 35738289143840) (lf 139104396091621) (lf 139650460008506))) (node (node (lf 95118293049477) (lf 4228259887) (lf 1777861) (lf 1144050110474928310)) (node (lf 118209782161559) (lf 32988906012708) (lf 140202699612319) (lf 3244303)) (node (lf 53328528793625) (lf 68723570860085) (lf 62129454243881) (lf 125355600674856)) (node (lf 1324114369164197927) (lf 1153027620231053472) (lf 69826572574823) (lf 2064508))) (node (node (lf 5436219409) (lf 8781505959783715651750) (lf 9076798001593970114710) (lf 2072701)) (node (lf 119307817394327) (lf 34638307581975) (lf 123710025113761) (lf 3293521)) (node (lf 123705863954585) (lf 35738356211759) (lf 132506789404873) (lf 139649520484396)) (node (lf 468400752277372964) (lf 1646665) (lf 62129856946225) (lf 126458870415456)))) (node (node (node (lf 11074117765) (lf 102816082665643) (lf 1679557) (lf 2056439)) (node (lf 151736094490645) (lf 97318390276241) (lf 1843419) (lf 9445881521099734106334)) (node (lf 18143888236565) (lf 106115288719529) (lf 130307497435301) (lf 125354526933016)) (node (lf 29140078370853) (lf 105015911309471) (lf 1941613) (lf 131953610063926))) (node (node (lf 92919001391241) (lf 2213825486369090469900) (lf 1080987069898653896) (lf 8523800679)) (node (lf 12147925125) (lf 12550840499) (lf 1135030266031079580) (lf 1157564759124345056)) (node (lf 12819112095) (lf 855786745484361882) (lf 9076870068535266394278) (lf 131951865233436)) (node (lf 125905424130181) (lf 106115691389105) (lf 139104396091565) (lf 123158187999296))) (node (node (lf 918828892453707908) (lf 7449468967) (lf 1761367) (lf 8523833403)) (node (lf 819742003801809042) (lf 32988905898004) (lf 1144037465621479582) (lf 3277079)) (node (lf 53328528777241) (lf 35738221977629) (lf 7584161893) (lf 139649252048936)) (node (lf 127005338443943) (lf 125907840344261) (lf 140203907735787) (lf 125357748158536))) (node (node (lf 11879456905) (lf 35737416605737) (lf 123709622509769) (lf 8389607484)) (node (lf 7969714099905612644488) (lf 531454995955236886) (lf 17248821409) (lf 3285391)) (node (lf 106113677893777) (lf 34638576148527) (lf 132506789388457) (lf 1474612)) (node (lf 92919941079177) (lf 57179973951496) (lf 508967238012370992) (lf 126459138850916)))) (node (node (node (lf 7231862348606289805445) (lf 102816082649251) (lf 62128917192777) (lf 2056419)) (node (lf 99516339626131) (lf 132503030833297) (lf 1794205) (lf 9445881518900173848766)) (node (lf 270233571774595084) (lf 106115288703129) (lf 1062975421309026468) (lf 92369446043676)) (node (lf 1315106069726691365) (lf 140200551833775) (lf 68726792429613) (lf 1523770))) (node (node (lf 756688309946753156) (lf 130303739076749) (lf 1794259) (lf 7986798647)) (node (lf 47832447000599) (lf 12282388643) (lf 69825498701855) (lf 3211529)) (node (lf 14966579355) (lf 1126002723126591642) (lf 9076870067985174806694) (lf 98967321215016)) (node (lf 125906229436549) (lf 141300197744801) (lf 130307497500845) (lf 138551351017536))) (node (node (lf 1433759) (lf 12819243183) (lf 64877494984726) (lf 16980599003)) (node (lf 18143619751945) (lf 101167217918116) (lf 53332689952801) (lf 3227943)) (node (lf 35736342700049) (lf 68723839311901) (lf 7047258153) (lf 105564659515436)) (node (lf 127005875364007) (lf 125907571875973) (lf 140203907735727) (lf 139651399532616))) (node (node (lf 14027202705) (lf 35737416572945) (lf 15101272217) (lf 140754468946156)) (node (lf 7969822190145161560200) (lf 100617327796375) (lf 15369789603) (lf 3195259)) (node (lf 123708011454617) (lf 96114251527134608856825886) (lf 1049465172316979368) (lf 126455917625396)) (node (lf 101716168335497) (lf 7969930299079227113608) (lf 141303419314385) (lf 131956831289446))))) (node (node (node (node (node (lf 1335429) (lf 139654889193596) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 1794253) (lf 9445818464107209818288)) (node (lf 10403111059) (lf 97318524526761) (lf 2056411) (lf 572024230804963390)) (node (lf 120409073885339) (lf 9076653869361651925142) (lf 1876069) (lf 98966247473176)) (node (lf 11476983971) (lf 140200686117051) (lf 16846266603) (lf 105565330604086))) (node (node (lf 1188972293469110281) (lf 1053944579064422562) (lf 132505178579145) (lf 1728691)) (node (lf 10537345173) (lf 7084346957107568115856) (lf 16980385997) (lf 141304358904033)) (node (lf 720662262378037388) (lf 864792845495894168) (lf 64878166204454) (lf 105563585773596)) (node (lf 125905692565667) (lf 9371806279240076607646) (lf 139104127639781) (lf 126456320278586))) (node (node (lf 147336437301261) (lf 1062944631225090188) (lf 1777875) (lf 16577781975)) (node (lf 118207768879251) (lf 1482805) (lf 123710025162911) (lf 3260685)) (node (lf 1318945) (lf 68723839311931) (lf 57731273498665) (lf 109962437656616)) (node (lf 56628540153895) (lf 869299194036617376) (lf 9298240007368015970476) (lf 1867876))) (node (node (lf 5435957257) (lf 12819226791) (lf 9076798002144061571222) (lf 16846250171)) (node (lf 84122774184073) (lf 1499191) (lf 15101321433) (lf 3277107)) (node (lf 88521357631641) (lf 1564735) (lf 132506789404901) (lf 126455380754476)) (node (lf 26940786663461) (lf 14362935495) (lf 1144046262788374702) (lf 138552827412566)))) (node (node (node (lf 11074084997) (lf 1400875) (lf 14027432133) (lf 974899)) (node (lf 7748434236364146507923) (lf 132503030849705) (lf 14967070875) (lf 141304358887647)) (node (lf 981871590655615122) (lf 106115288719541) (lf 6980149284) (lf 1245208)) (node (lf 15235113123) (lf 140200686117039) (lf 16040943787) (lf 123157516910646))) (node (node (lf 92919001325701) (lf 26941055082509) (lf 123709085524113) (lf 974951)) (node (lf 99516339626117) (lf 3959873587) (lf 1679517) (lf 141304224686273)) (node (lf 6375858207) (lf 4501284810151336230938) (lf 127008828350631) (lf 123155772080156)) (node (lf 125905692598437) (lf 292768064666468384) (lf 132507057823949) (lf 1572928))) (node (node (lf 112711552966797) (lf 7449485359) (lf 1777813) (lf 2056315)) (node (lf 100615985488019) (lf 32988906012692) (lf 140202699579551) (lf 3260687)) (node (lf 53330676293663) (lf 68723570860077) (lf 7047274569) (lf 126455112319016)) (node (lf 100616656707747) (lf 9445602264933327044768) (lf 62129856897071) (lf 2080894))) (node (node (lf 9731940489) (lf 1450033) (lf 15101272279) (lf 68727732019261)) (node (lf 119309428007063) (lf 279253416822489110) (lf 15101272273) (lf 3277151)) (node (lf 123708011454623) (lf 35738356211743) (lf 132506789404841) (lf 100067638165556)) (node (lf 468396903785332744) (lf 6979977289) (lf 62129722499121) (lf 131956428636256)))) (node (node (node (lf 13221601413) (lf 102815948431523) (lf 1941709) (lf 2023651)) (node (lf 86321931657363) (lf 132503030833321) (lf 16980386011) (lf 9445881521099734106302)) (node (lf 33537319477269) (lf 106115288719513) (lf 1062977070778040516) (lf 131951596797976)) (node (lf 55528357437477) (lf 140200551866551) (lf 68727060930661) (lf 138550679928886))) (node (node (lf 110511187435657) (lf 97318390292621) (lf 1008921229187940496) (lf 8523800663)) (node (lf 6641530511650192507012) (lf 12148170915) (lf 1826911) (lf 1157564759124213952)) (node (lf 14966595743) (lf 1126004372998078634) (lf 8781695141208057757862) (lf 138548935098396)) (node (lf 99517413499013) (lf 106115691389089) (lf 132507057627309) (lf 125357211287616))) (node (node (lf 148437157003280) (lf 7449600047) (lf 7919616087) (lf 1702429936701104186)) (node (lf 963857191877664914) (lf 101716973740197) (lf 1144037465621446814) (lf 3178785)) (node (lf 35736342732817) (lf 68723839311925) (lf 62129454227529) (lf 98967589650476)) (node (lf 127005875314855) (lf 112713432342661) (lf 132507192090799) (lf 126457259802696))) (node (node (lf 14026940553) (lf 62125695672361) (lf 123709622509721) (lf 68727664902204)) (node (lf 7969822190145161576596) (lf 531458844581478422) (lf 9445746397715736690848) (lf 3309935)) (node (lf 123708011454621) (lf 34638576148511) (lf 128108474212521) (lf 109963242962996)) (node (lf 128104447402149) (lf 110514274869385) (lf 508966138500743216) (lf 131956697071716)))) (node (node (node (lf 1122313) (lf 129205167055019) (lf 53331750363153) (lf 2056403)) (node (lf 10537312403) (lf 106114751733905) (lf 16980336797) (lf 9408965512754617893054)) (node (lf 88521223397517) (lf 101716973658265) (lf 1062977070777794724) (lf 94568469331996)) (node (lf 95119098552483) (lf 140200551833759) (lf 1639371844329701420) (lf 109963645616186))) (node (node (lf 900803498022609028) (lf 792728653582860428) (lf 1728659) (lf 7986667575)) (node (lf 47832447049751) (lf 12282388627) (lf 1576329145188270110) (lf 3227913)) (node (lf 12819095703) (lf 9224227823600260169882) (lf 1908841) (lf 100066832859176)) (node (lf 6641602578041397330052) (lf 106115288670369) (lf 139104127393965) (lf 139650862661696))) (node (node (lf 11678236816) (lf 16040468655) (lf 122610110881991) (lf 16980598971)) (node (lf 17593863946260) (lf 101167217918100) (lf 6510329936) (lf 3309863)) (node (lf 53328528744465) (lf 33538661785629) (lf 7584161865) (lf 1409068)) (node (lf 819750800968704162) (lf 15369609413) (lf 140203773485287) (lf 123159664394326))) (node (node (lf 7674638256168252833928) (lf 62126769446953) (lf 14564270233) (lf 2089087)) (node (lf 1269787) (lf 105015642742935) (lf 15772475619) (lf 3219847)) (node (lf 123708011454609) (lf 96114251522628260181950494) (lf 1080992019110232232) (lf 131953475846196)) (node (lf 128104984289445) (lf 8560226109437932765320) (lf 132506789224625) (lf 138553901154406))))) (node (node (node (node (lf 1335443) (lf 8560118005452542083208) (lf 1925325) (lf 9445818464106941382832)) (node (lf 12013723795) (lf 106114751783085) (lf 1794203) (lf 572024230268092478)) (node (lf 102815008776339) (lf 9076626847213796245654) (lf 59930430971941) (lf 100065759117336)) (node (lf 12013854883) (lf 106115691372719) (lf 15906726059) (lf 1490998))) (node (node (lf 1188989885655154697) (lf 1417261) (lf 132506252353741) (lf 1126035161941164210)) (node (lf 99516071190661) (lf 1466419) (lf 15101173917) (lf 141304358904001)) (node (lf 4228128799) (lf 1531963) (lf 531485236149411878) (lf 1277980)) (node (lf 125906229436579) (lf 1581121) (lf 130307900350637) (lf 131953878499386))) (node (node (lf 147337511043085) (lf 1062946280693858444) (lf 1728709) (lf 16577781943)) (node (lf 100615985504407) (lf 33538661720085) (lf 140202833862815) (lf 3162383)) (node (lf 18144022470681) (lf 33539064504365) (lf 7584161895) (lf 117659019165736)) (node (lf 56628540203047) (lf 1153027620231119024) (lf 9298240007367613317292) (lf 1884262))) (node (node (lf 3288604689) (lf 16040452263) (lf 9076770979996205891734) (lf 16846119099)) (node (lf 101715094462613) (lf 34638307680279) (lf 15101321425) (lf 3277119)) (node (lf 106113677910173) (lf 35738356244535) (lf 128108608659657) (lf 131952938975276)) (node (lf 22542605918217) (lf 15436677319) (lf 1144045712696983726) (lf 139652339056726)))) (node (node (node (lf 13221568645) (lf 163831125229611) (lf 1712333) (lf 1007667)) (node (lf 1220629) (lf 132504104607919) (lf 14698569883) (lf 140204578693311)) (node (lf 981886983952621714) (lf 101717107974313) (lf 7248584740) (lf 109961363914776)) (node (lf 8338730055520019054755) (lf 140200686117023) (lf 15772442795) (lf 125356540198966))) (node (node (lf 110511187370117) (lf 59926672416805) (lf 132505178546321) (lf 974935)) (node (lf 10537312389) (lf 1378133375436881971) (lf 2072733) (lf 141304224555201)) (node (lf 10805829787) (lf 4501284809600976371738) (lf 131407143297191) (lf 125354795368476)) (node (lf 99517145063557) (lf 35738289045536) (lf 132507057823917) (lf 109964048269376))) (node (node (lf 918820095555379332) (lf 4228243499) (lf 1613973) (lf 8523849851)) (node (lf 118209782145171) (lf 29140413874196) (lf 1144037465621479638) (lf 3293455)) (node (lf 18143888220177) (lf 68723570860061) (lf 7047274537) (lf 131952670539816)) (node (lf 127004935774371) (lf 1153027619828400288) (lf 1648386740367253550) (lf 117661166649416))) (node (node (lf 10805715085) (lf 35737416622125) (lf 14564384969) (lf 8389607532)) (node (lf 119309428007049) (lf 531458844581576742) (lf 17248821465) (lf 3318163)) (node (lf 88521223381137) (lf 69823350956087) (lf 128108608430249) (lf 102266661453876)) (node (lf 468400752277372936) (lf 6979919880) (lf 508967238281003088) (lf 138553498501216)))) (node (node (node (lf 11074183301) (lf 129204227498147) (lf 1679501) (lf 2023635)) (node (lf 99516071190675) (lf 106114751766673) (lf 15101288605) (lf 9445881521099733975230)) (node (lf 270233571774644244) (lf 101717107875993) (lf 1062977070778040484) (lf 138548666662936)) (node (lf 55528894308389) (lf 140200551866543) (lf 62129722662957) (lf 139650191573046))) (node (node (lf 110512261177481) (lf 130303739125925) (lf 1080987069898653840) (lf 8523800631)) (node (lf 1237015) (lf 12148170899) (lf 69825498701911) (lf 1157564758318907584)) (node (lf 10671579287) (lf 1126004372998078618) (lf 9076843046387410583718) (lf 139648446742556)) (node (lf 125906229502117) (lf 141300197744825) (lf 139104127590605) (lf 126456722931776))) (node (node (lf 1302673) (lf 11879702699) (lf 64877494984726) (lf 17114833147)) (node (lf 963870386419851410) (lf 101716973740181) (lf 1144036915530088606) (lf 3195173)) (node (lf 53328528777233) (lf 35738221912093) (lf 62129454227497) (lf 100067101294636)) (node (lf 100617059360931) (lf 15369576645) (lf 140203907735783) (lf 131954818023496))) (node (node (lf 11879587985) (lf 35737416605713) (lf 119311441666201) (lf 8389492796)) (node (lf 7969822186296669536392) (lf 4353710854812276670486) (lf 15504023779) (lf 3252619)) (node (lf 106113677861009) (lf 69823216705591) (lf 132506789159081) (lf 117659824472116)) (node (lf 101716705222823) (lf 128107132035269) (lf 132507192107185) (lf 138553766936676)))) (node (node (node (lf 22541666230281) (lf 837765199746654370) (lf 62128917192721) (lf 2056371)) (node (lf 12147925139) (lf 132504104607913) (lf 1843405) (lf 141304359002353)) (node (lf 10805813403) (lf 106115288604825) (lf 1892455) (lf 98966515908636)) (node (lf 99517145063587) (lf 7084410014100092207262) (lf 132507057873125) (lf 117660227125306))) (node (node (lf 900812294115631236) (lf 1062946280693907620) (lf 14698602707) (lf 17114783975)) (node (lf 1252047979033116695) (lf 12550824099) (lf 123710025195735) (lf 3293449)) (node (lf 14966579351) (lf 35738222026805) (lf 62129454243941) (lf 102265856147496)) (node (lf 1368103) (lf 141300197695665) (lf 9298240007368016167116) (lf 1638472))) (node (node (lf 1187857) (lf 11745452199) (lf 122610110881943) (lf 17114816747)) (node (lf 17593863946248) (lf 828761849185206420) (lf 6510329888) (lf 3195179)) (node (lf 53330676293657) (lf 68723570810925) (lf 7584161833) (lf 109962706092076)) (node (lf 1035923583082487970) (lf 15369543813) (lf 140203773485231) (lf 125358687682646))) (node (node (lf 10134659219) (lf 62126769446929) (lf 123709622395033) (lf 69826438225983)) (node (lf 87421711769747) (lf 135802505322663) (lf 15504007331) (lf 85772107743256)) (node (lf 11208532131) (lf 106115691405495) (lf 1080992018976014504) (lf 138550545711156)) (node (lf 128104447385737) (lf 8560262138234951729288) (lf 9445818464107210014928) (lf 139653412798566))))) (node (node (node (node (lf 10872832132) (lf 8560118009301034123400) (lf 1925339) (lf 9445818463007429755056)) (node (lf 12013756563) (lf 132503030849709) (lf 14967070931) (lf 572022031244836926)) (node (lf 120407194820755) (lf 9076653869361651826838) (lf 7248609381) (lf 102264782405656)) (node (lf 15235080355) (lf 106115691372703) (lf 16040943843) (lf 109963377180726))) (node (node (lf 84122371432581) (lf 59926672416811) (lf 132505178579089) (lf 2023543)) (node (lf 10268876933) (lf 3691421747) (lf 16980385949) (lf 141304358772929)) (node (lf 4228112407) (lf 67624193450011) (lf 131407143526599) (lf 109961632350236)) (node (lf 99517413531813) (lf 35738289143856) (lf 139104127639725) (lf 138550948364346))) (node (node (lf 95118293082253) (lf 3288719399) (lf 1728661) (lf 16577650871)) (node (lf 118208171548823) (lf 270245118056103956) (lf 140202699612375) (lf 3211535)) (node (lf 35736342749209) (lf 33539064504349) (lf 62129454243913) (lf 123156577386536)) (node (lf 1324087980348211239) (lf 1153027620231119008) (lf 1957999) (lf 1966192))) (node (node (lf 5436088337) (lf 16040583343) (lf 9076798002144061472918) (lf 9372081034554964132026)) (node (lf 88520954929289) (lf 30239992635415) (lf 15101321377) (lf 3178833)) (node (lf 106113677910169) (lf 69823350956091) (lf 128108608659625) (lf 138550008840236)) (node (lf 216195324652584968) (lf 15436792007) (lf 1974385) (lf 125359358771296)))) (node (node (node (lf 10000375941) (lf 96218878664867) (lf 15906513101) (lf 8188248114)) (node (lf 29139004497941) (lf 106114751766697) (lf 16846119067) (lf 140203773386943)) (node (lf 1286173) (lf 101717107974297) (lf 59380608049188) (lf 117657945423896)) (node (lf 1351717) (lf 105015911309487) (lf 9224444023324234498218) (lf 126456051843126))) (node (node (lf 110512261111941) (lf 59927477755949) (lf 132506252353681) (lf 974903)) (node (lf 12147990677) (lf 12282405043) (lf 16980222109) (lf 141303419248833)) (node (lf 10805829783) (lf 138001528610971) (lf 9076870068535266394310) (lf 126454307012636)) (node (lf 125906229469349) (lf 35738154827808) (lf 139104396091597) (lf 117660629778496))) (node (node (lf 918828891648401540) (lf 4228243495) (lf 118761350267028) (lf 8389615675)) (node (lf 118209782210711) (lf 270245118056103956) (lf 1008928926708973726) (lf 3277077)) (node (lf 35736342732825) (lf 35738221977645) (lf 57731273269289) (lf 138549740404776)) (node (lf 100617059377319) (lf 13758963909) (lf 132507192090855) (lf 123158724870216))) (node (node (lf 10805715081) (lf 62126769446959) (lf 14564384921) (lf 68727664902204)) (node (lf 6789122479188201341064) (lf 531458844581576726) (lf 17248821457) (lf 3195245)) (node (lf 106113677893785) (lf 69823350956063) (lf 132506789388489) (lf 105565196386356)) (node (lf 468400752277356552) (lf 57179973951496) (lf 508967238281003056) (lf 139653010145376)))) (node (node (node (lf 13221798021) (lf 129205167038635) (lf 1712209) (lf 2023603)) (node (lf 10268876947) (lf 132504104607917) (lf 2072795) (lf 9445881521099197104318)) (node (lf 270233571774644236) (lf 106115288703145) (lf 1044961022799544484) (lf 139648178307096)) (node (lf 55528894341157) (lf 140200551866527) (lf 68727060930605) (lf 105565599039546))) (node (node (lf 110512261243017) (lf 130304007577765) (lf 1761491) (lf 7986798679)) (node (lf 30238650343447) (lf 12550856883) (lf 53332690001951) (lf 1157563658807279808)) (node (lf 12819095707) (lf 1126004372998013082) (lf 9076870068535266164902) (lf 94569274638376)) (node (lf 125905692565637) (lf 141300197744817) (lf 139104127590573) (lf 131954281152576))) (node (node (lf 1433745) (lf 11879702695) (lf 7919558678) (lf 16980599019)) (node (lf 1253401) (lf 101716973625493) (lf 1843297) (lf 3309861)) (node (lf 53330676293661) (lf 68723839311917) (lf 7047258185) (lf 102266124582956)) (node (lf 127005875298467) (lf 13490495621) (lf 132507192058031) (lf 138551887888456))) (node (node (lf 14027071633) (lf 62126769446957) (lf 15101272265) (lf 17249050861)) (node (lf 7969822190145161576584) (lf 105015642841255) (lf 15772459235) (lf 3187075)) (node (lf 123705863905425) (lf 69823216672815) (lf 1080992019110461640) (lf 125356405981236)) (node (lf 97318121824393) (lf 8560262142083443769540) (lf 132507192074417) (lf 139653278580836)))) (node (node (node (lf 40134926016521) (lf 1053937981860438178) (lf 1513271052884049936) (lf 1859795)) (node (lf 86321931657349) (lf 132503030800529) (lf 2072801) (lf 141304359002337)) (node (lf 10537361557) (lf 864792845495992488) (lf 64878568865895) (lf 100066027552796)) (node (lf 125905424130211) (lf 9371810785588751483038) (lf 139104396091627) (lf 123157785346106))) (node (node (lf 900812294652502148) (lf 8707655931444491223180) (lf 14430134419) (lf 17114783959)) (node (lf 87421443301523) (lf 12550824083) (lf 140202833862875) (lf 3178765)) (node (lf 14966841503) (lf 35738222026797) (lf 7047274597) (lf 105564391079976)) (node (lf 30239724216359) (lf 141300197695649) (lf 9298240007368016167084) (lf 1753174))) (node (node (lf 2214731785) (lf 12819226795) (lf 9076798002144061571270) (lf 17114816731)) (node (lf 17593863929864) (lf 99517749035156) (lf 53332622835744) (lf 3178801)) (node (lf 53330676293649) (lf 68723570810909) (lf 62129453998121) (lf 117659287601196)) (node (lf 1035927981531652258) (lf 1026932878649892996) (lf 140203773452463) (lf 126458199326806))) (node (node (lf 10403094675) (lf 91882494582086001678942224) (lf 1827035) (lf 572024230805094494)) (node (lf 102815008792731) (lf 7010591510958326464662) (lf 15772442787) (lf 92369177608216)) (node (lf 11476967587) (lf 106115691405487) (lf 16040960235) (lf 139650057355316)) (node (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 9445818464107210014896) (lf 138554572243056))))))
set_option maxRecDepth 524288 in
private def p2471843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x282e018805a941310642f94a0792420b22502c35d12422102501c60b05952806326867093ff02d423149e789ea279a4fec29d079527ee49082ca93f302d4259846293ef191c31249f58b16087a4f9c19b042608ea4f8c213031927be01a820693db193434149eb81ee03e403e80d48d771bd435d49e9858a14224f3c63d0baa14ba4f2c63d09fa189245ec3111179278e2328467087a13424f0c31705c1277e04780de93bb0ac416f49db837a0c224ecc2a9067a0b2a4ebc30303f20c224eac41b07dd22de182830304c622da4e9c34911952746227862305bd273e16e89cd8c46113a4e5c611060127263068672938f00dc1fe49c38036270a4e2c2a712c5270e0de81ec9103072c44049c1817218ec17749bf852a0a1402d49bd8b8e180a4ddc0b901b526e604e885e936f09dc1d746c78d8e014a163c2a9032a0b1a4dac277134926ce04682ca936309c41d749af81520b6a4d6c0af05b526ae32a87ca9353108c30349a783a60c024d2c157075d268e0d7831705b126860da82de933f158c28a499d883213824cdc0cd060926661a089948f2b18bc3ca4997845a141a4cac14f0751264e064846492f7020c4bd499181920c0a4c7c363060126360a8898b8042037a3fec62b0ff926262b3851481cf039c0ff49878182001a4c2c1cb0601260e1ed851893030cfc1d3497f837a148a1b8c04b048906fe0df837105d925f612e8183044525ee09a810c92f30f6428b4977868a0aa4420494189ea159c4a04975836222ba4b9c0f301ee002448549718abe10641f7496f81920c124b6c4f50c860f842b285348c7318e40e182ec92d70f141e6838d107925a62b3820092cf150c0e181e891ff19e420888fe92cb0adc1be833492c70d74164496180fe1214085495f82ea0a6c18e83ca92bb0ac416c495b80a60dec4acc6cb0de21b924abc5930cdd255603a805a92a706dc0d1800692a313d41ea85650a2d253e1ed8408929b06c41ee85169297173c27d852e929312f44a3c43d08bd2516062805a9287063c1644941833e145249fc28b00b524f62ce893b89ee144a49cc0a7089d235632a88d4851b0a84146805a926f10b402d49358b5e102212dc07504b6016a499c0c907c21192498c2a9067a0b22497c3e70ada0f8a496c64d0cdd24ae030805f075907960f281c6925304e424584d080c70fb403183ea8d0f058c02d46858d0e182434249278c16183434149258c6a0dd41774923854e1cea490c60d0ce1247e48a805b123b03fc1c88334922b084448a491b87aa144a2f6c5c90bd921ee350887a92330f84234491789f2145248ac38f0665244e19f87a692231904181490f872a0e5c02d490d898218fc34a490b85722162484c2130671241e1b1836d066a241632d866110050e061bf838091cf12d434141318262239a481c28300b524061c98302841b083411848ff8cae1964204487f8e561ccc39a871b0d3e21fa47ec34f067a1d5a47dc38b071a016a47cc20702fa082247bc37d060523d60e5830491e7073c02d48f186a61c52477c213047923b61a783530ecd23ae14981ab041123a615f82bd000d239e12f805a91cb13d428948e383420b7a470c5b70a29237e315862d0e960f843a248dd83420b6246dc5a90a2923660d382930411235e0e9820491ab175434948d387c2190c23248d18c9a166433748cf800e025c466c43b089d232e32786708a5b14b434d487f8caa21fa464c6110669231e1ea8516918b072c15c830491870a9c16648c18a7e142a45fc3890c821a4a1c0c38100b522f60e788b5916a0e1445dc617060d22e612c88b78262016a45ac38505fd22ce14481cf040d22c6144805a915f067c00348ad833a0b62455c2b305b122a633c88a78cae2082452c61f09f2225422748a38c7e118a450c3e10a69227e15a889d812a0b6a44dc28f034e0c5c0ff48998b6e19e244bc47b012e03d236ec6fb0db9225604b8006912710ec04548918d3e1ec2447c7430fa215c43ea488d86320c6c39f488b8b462152444c1390215221e054861705b522161ba86829107101c258488186020c1409d80d290ff19e443ec5a7104121ee32a867890f310dc2324877856a027416d4875813a001a439c2b5000d21c642f82dc90df196c312486d8876001a435c4f50ace14c2434c2b510cf0acc00340d1826a020c068486588c6118432183e490c712d426e4861829e0eba42fc1a50372001a42ec09d10b702c400348598576001a42bc43708c521562da8408894b129424a840890a710dc22f48518b2219ba427c54d0fa5213600d80dc909702bc16f484980e6080a423c04704892116054831b05c1210e0b3817500b521060c882c8907f060c0ef483d82e2016a41dc16b02f6016a113c3290cde089c1d348398b5a06d428a4837832a0b2241ac245048205fc1114833892220c624e8408905f05741d4482d83660684003482b862e0f12414c4410c49209e2b8829f041201cc303482583021402411c2a70595208624b881f89521022251c493094610221cec05500ae0e7236fc64f0cdd09fe029827f0d8a1bdc36f481d8cba206e32f8408903305cc1e44817833a06b400348158ad6074c103481382fe001a408c095000d203e31d880d8172115a257c49b095e1022405c80b0fe215143f9480b8aa214fc3fc48098f1a15443c8480784ee0e9a402c19d000d) (q (ReplayFast.packedGroup 6 0x2a225b0c2bf02020cd249fc183043d0a7e14f893e96bf0a9c1b682ee91ef0adc47b498f837a263a5aec1950a1527e606d89f909b9035604280d4830b06140ed4b5b811e2d661a382ca96af18343404b55862628a4180830303b225125a9c2af061e0c12525c647019221e2213c0b905e50a6614c842714952d4605489dc969f0f545948516969b13044294b298c3e113a563c35306ae0d643b687570e422ca40d981a1158d2d2e2e3851e96930a5c1e44b3f93ce175459f467f8c6612d433f4b478c66114a5a2c59915812d0e13281da968306d45324b3f88b61a5a41cc4f910712cf62cb866e9677033421f88d29673026416f486184f6218259bc2ab06ea18e259ac5ab0b3a1022220c441056a1892599c4f51071211e14a884693db12cc4f64b3184a2092c0f441bf855606fa1b9c2ab016e0dca597c62f0f092cb62e8865d0d212cae32284fd03ae14c2594c2d905c20ad415980aa964f06d416c432d85560cb2592c0cf00b52c8e1a183490edd1b8635787c0865b0dd4196428180a61b841404b2184f205641d74b1f80420fb2488c38912212c762c985069233190c48c4ae3879a2b8c1e34b1b89f214620a3c14707512c66315851e86e70dcc1774b178b8e163a58ac4b30d0524d60c9855d0a11215642a8934829b00740a680de926b24d43f94af38b622bca589c62d08a92c463b285a90ec12c3e317876a961b0abc18582d89617049c06d49db86c6276a0aac15509c12c26154833d06552c1e1a0815707512c1604c80ab8156001a4c0c36713011ab635687c0960700840f54b018c1e0aac3c24aff8b621d6a57ec6a10f952bee00382b505bd2be6157830b05b52bde16f82e1055e0c8a57ac6a10d5a1fba448c8910f752bce2db87f295e309ec1d64aef8d421aac4004aed8c521944575c2a90c1d2ba62db875a95cf06cc1704ae583c6142a571c38705192b8627c80068dc71724318867e8d0b1b8c36d44d98be213643424adf87a215942894add86ce266256dc3cd078e0e1c4df4ad9837a2b5e05a830895ab19441b388e695a705740a7872a95a3098c0ee4acf8ca22a62473c63311cd2a663188a98959b070c2a18522959700842af81ee959316ec2d384088d171184232868b0c3e14ba563c007056a026416d4ac58c3e117a4c0c271130125c60108970958712cc34a4ac1832614222f9c2770be52afe31a82ec957b18f42ed852e822b055c08a4abb8fce15643a34ab9826a020c06a4ab7837a0bc405a81f981e207e40794ab58bb613ec2c749038522240a558c37d06262acc1e18285137e03145584ab3851e0c741e14ab1856e0bfc18186110c8a0ccc10981dc955f084c543840894db0afc5368408955b13dc3124aab820619944b24aa9856e0e4c553c66106652326014807a8deb0a1414a86f48df7185c46446f9857e224a37bc7490b261d3205fc2bf087602fc082808a8deb0e0402d80ff066114de24286650a6e1bc615e83388ddf186c22746ed8e32065439645378cca001c08482bf067114ce29986130a6d042608480068dd3168420440538dda014a371c6ed0dd11af637686bc8d871bc436146d98dea1b62329c6fb0ca51b3637d86ee8d831bec36046c58dee1b12329c6f90ca50ab637182ac80a71b3402946c58d8a014a364c6c900a528ce18a8a32923f0adc48f49b586aa26d2552c53f0a11245615b891491c70acc471492585562492475c57111d522ce18888b291bb0acc46e483f84ba20fa4fac26113e9258608f896095470e2435283ca95431e8c2a5879a953f00c45144a9d8c860f8429749c787c2271a365c6cb00a52a6e01481fe953317243404a978c9a183a54ac5590aba1fca549c215047922e632783490cdd01d603a88b8952313e40c64a8f819a0c0a296c52d06112a36148805a850f0a64143805a9517001c4748a8984260cca543c66306652a1610a818c950716e42d28408950300c434c80f9082a003c0284a7f85360a241e3816500b529f632380cf060529ee30e869494f3120c23f869494ef104c20a824094eb0d7c4fd4a738c3a0c02538c0c908c124be497853094df0adc536c663042e0cca535c64d0cd929a620684130c05299e0ca87f294cb16b428d4187830e298e0c2862494c30d7c1a4872094bf0c841e646d38da6014a52ec1a9000d1b4e36286f70da5296e2d681ab0a3529662ed869288cf1724292446188c218542334a5786be280236ac6fb0da9295632183e108cd256600d80f086f30de44ac80528d971bc4365433785d2115a198c3370c3a0cc23cac6290f29294e153863894a3120c2428334949f18b43178788949b0a9c1764a4b8b66180a524c8e90c49291e1b183c8894b12943904a458ad217543024a43832a1422520c143079128fe1538836947b193c3d24a3b80360ffa51cc0c308c528de0188a3594520f0a519c303060203144794a31896a114a517c1cf060128b6209857f081128ae48583048903120423f845e8ffb18a43fe4a29870e0e1402d4a2786c618e2512c2a70591288e153884092470b4416581911245213e42785610a961d2a510c4130811213e4278742943f06444e24a1d92ee1c1a458c29b1161286e1cc839b00b5286606480f693d7015401889ea942f0a6c1e64a15863a0f3234cc03100f51a5e34c86110d2d284e502874094230d745064a0f8b2e1f1a506c5970ce9) (ReplayFast.packedGroup 6 0x1bca4c1c1a30b72260a487c64d11cd1bc6109800312121bc4131c4ab081108e6109800312120af4025804708120e0448784ff0de2198c09b891f0742098c13382390b1d324e0d0884a84b30964649453d8a7a32543f885490fe532562a185550ff114f63a4874d0a7a1d2a649c6f50741047e08f844e8a1f164c2874c9187ae02b42274c8f882619e24eac6090cdd007e00f89d48a9f153c0e1863b0a4532361ba8abe99170ac416d4883880a220a484c1030cca23a44844aa787062a9a644c61d183d321e302840f0bfd1bce374824086ff069416f415b8092091200ec15b003a0372029c0530de5086e1bf821b06651bc633186f0990b167428a4c83857e001a640c66502060cd2543c585150d28e621f8a388da30db43c240bd8d961b4405e4c7f8c7a14cc297861909fa22fc5ee81da8da70c4c18141618da605824f8c2bd09fa066c4f84c7d8a862d725afc63516bd1ba62d986e898f7085c2d085cf0b1d31e659485129267246c1ea847b1651171632389328b7f16fc20285c48c6718cc51844278c76109a63bc63708ad228618888a094ff0c4453f4c558a922eca5e5c56317951a2e31e868a989b0d445da4881800a220259fc563167d2abe15e8aae926711d44994c39862231525adc34d11950dc62d9837095370aa45ad411586b20452549c5a515250a461488a9a985b15cc6164c1f8d4a307a5e8c64118712f2631f8bc89327191c4c9499f89ea267a59cc2b516712b7e27a8ade9337191c4cd4bcf8c8e3132588c569179d2bd62d48bd091232bd44484af395e62c4255ac65d15692af627d8abc817f025c05f4bf98cc62fe2549c1a31525097e308861304be099c2c74c7583060772639c0a518e306b416e4c6f80de00f2636c217067131ae039803898d30f542274c678832151c1f54c6588320faa631c3810665318609f848709a1317e309851498bb074c3228b6c982b0a6c60a4c5b8b6e091262bc37d056e0c0254dc1a9153530be2c8850696f3191c09a48a18ada19140e983e1114214d414d828918ad22860e9856d1142188430981d30ada30ba49dc3d50ae624ea53fca7f16f228a25b6c56716d931662d1867898af18846294c559166073c1448c550016080262ac057007622ca629ca2914fa016a603cc0700760812628c2b7039e0e3c1804029853600a41044a7f94fe0f125cfc547173d313e27e81cd0a61313621f80cd08d1106e20d815f09c115062a0852298970c1409d830098930f341e2838b1079311e15d80d2988b10ec40b862305b9310e4a684f7188312ac61fc499081130f6227841107bd026615a809905b930ee0a884e09873073c1cc8300986f08040058206986b06a4104498585722612619cc330efa0d143b34c3386920d2c3a94c318b2e24b209ac083026930be1808207006a28a2616c02f185706c41044a998c9a2a62456c2b3115930a632d8c00984f0d5c4684c2587c20ff2611c41709b530861be83c4983f0e2c2ec8692983b164c60dc53d0a11306615d8a2900b6032c1814c17806e082260ac0350411304e0ae898a826b04d40694c11897e197c34a4b839706001a607c2b903ae0c12606c0f3001203da605c00303b9302619e83a8980f08040388204951b09645464c0586be0d443dc499b8576266a601c08f05953006158833497ff0d4c45dc27b074d0bfe45d82fe97fb18a41b6868297f704b44aa4bf98cca1022131c25f04c60632455c1a51155227615a831911392fde3aa81910e752fd61eb89d097e716645f8c1970a110c1e18e829b051228a402d80c5060d2fbe060889697db0324323846f10f12fae1af8be9811e27ea5f3c17514512f7631e8bdc97cb065c2cc8be39392258a5f0c11309c12d563228b5497bf16543ab4bdd8bbe0e2c34948d7862a235a5edc0a7000d2f6618a80c501ed1b6636c86c897af092c123852097ab074c322831506012f4e18286231145235634e863d11a92f462b188e49667158c5994bcf8b9e13ec54e4bcd8b9e13ec298437185260dc241ec16510792f2e27a85ad0356145249bca45178e24da53dc3890c820f1c1e28a7b04b5279e2b189e694970f845254bc989821a8c3484bc78baa18f4348813f0d252f160e1852297870a4c2ff4bc182ba0eba5dfc7570b321e82345c3e10d152ee61538bb9074d2ef627a84f903bd2eee30a844e97730bb40f182c8976f09e40af83ae976b023c1684bb38b26290a53dc12f026629ea5d8c555175f06540f44bad801200541024223847616141114bab813602b40034ba982a213725d3c9530ead2e9604689f8873f118c1828263027e0e7a5d1c53d174318c45ce4b9f8c662e762e4851e973706cc0034a7b94f60c0a5ccc357074d2e5e15c864503ae0c225cac41909bd2e4e1a883a8972306440f74b8f814a001a5c6c4b309bd2e2e230846513c6188c09f8a7c9713069c16c46bf8d8a1afc0214b8781420b6a5c2c4fb0c492e0e053844f001a03d25c0c3d7127117c6047898c8abf10642af85f096ff05741d64b7d91522dee2cf882096f305c450b4b7784e62b2a5bac59f08112dce053889491030acc186888096e3054406d48ff8b5219e447f86190a252dbe13d8aca96db13d429a4b6b816a12cc43248db8ae2236a5b4c47b089d2d9e1b58b6582960ea25b1c35306861db2563c343158d24fe12e893e95172d845454a89857a))) (q (ReplayFast.packedGroup 6 0x33bc2d787cf0fce1ec40ca8c4d19f91f3e67782cd0b5e1eac32a862702ba1f3c34e85d50d22277e25984dc8f9f05741618a950f9e304c4ef89678fe6259c28549df84f62dbc16283ae8f9f2a545ae87d08b5f16bc3d887cf0042277c67ec4ad0e5516be27a862f0c5a195431385af0f5e1e0c21b8625056e1e5c54d84ad0e4516be2d7869d0ac623fa2d7c5af0faa304c0478cb1895a1cc22d7c15d10c212b44ce8726884715842ae87d485f305741f187cd13ce1f8413d8acb075e0b1460942cd99de189c166873f0e8e18ac31688df02ba1d2c3a2843708da119422f80b5098e33e43a48cfb0a76154455e874d08121a742ea85af084617f2166ccb10c560b343da87e905f21fc465f8ba5895a023c39742f982ba11b421b862707aa2e9422742cd8c5e33bc658846d086e182c31383e111a6214c05a84c719f233f417c8cff0fce0654256872b011e0b3217cc6550c4e1e0c25484090bb613ec29c82f90c4933fe0ae8cfa99fb14ec2ac8a950f1a23542ea82fb0a6533ee06d808f095a1cb4376850a99f30f842b284a9157a1022658c62b0c5a1f7c3d787db02ba32c43ee8cbf19ef023c67ac4ad0e5132c6281856509ea246c6588cf3869e26c2678c3cf081133be31487ca94f729ec45f4ced856e0e4c52847ef8fde129c39a4ceb82fa076a674c26b082e181a673c5d50a6133961b1890c99c7065437684ad0fe933863048670972b1f4c397808f13152b0e5618b9499bf187c222851899bb203c25d4cdb8c160b240ca87c299b309ec1d74cd78872102266ac4f50b5a246a669c7fb06a61ed21e9c02f07a6309211cc2390f25279633082bd13c904360918485021933464948462999f23b43dc835d0eb13336602873306a61c8a528ca510811332e2568821042e1c6a4b4c97512d1331e2b38cc6999322c41db80cf05fd331e27a8975129a301a662c07300f2081a244c4890c49330e27d866318f533061a48956997f182c65ec195059932ee05a88f6926b165449a49df829e277a65cc3d9000d21861a88860996f2bcc3b385ad0ffd32d627d8c7a99671e4c256871e99631f742db875e988331043994c0986ce3022657c2b7060932b60ae89b69957055c4ce4ca9869e201a653c15f083b09f41d74155883a0552652c35b1045328e02f83f099430d8c5444c9986b2218264bc319135d325608984dc991b0aa45ac4b7986022de417f46d9862605bc1e141c98db2072262ac1a5037221b260ec0a505c1306e0c181da975f05444ef48db835e236a58bc36114012b16157830f05b92afe0c882d0956b0abc18782da9323191c4c84aaf86ca2c1a553c1b513b92a66562853894cf09c45e049f383860baa0adc1a902b527c60d389e092130aac646477f815e2be237bc2a706da2afa1d0c67b07411bd618b88ac8de70d4c4fd42f381420b82175c2f30c160baa378c5930aaa141a29ec64503ae2e5c072830089b301c401c42598aa2142a025c4ad0f92000c48482130096096437987c7057a324c3b8853d0ea2012c37b82bd0426000c4848ca114ce13f44f8818d031e096437982410b222a541b184d917fe1eaa26ccaa71949096615e82130a7a13f44f8818d14ce1d4402586f71926000c4848ca104d61bd411b86f1026e0a1c12c83630956136455a840889b313644f9877f17fe1dda4f9cc990ef51dfe2c98a6b19321dfa26cc7bb0f661edc197c59314d50966533804b0de204dc143832f057a084c29e84fd13e2063411b86f504d60d8c3a886f7095a000c4848ca10fea1ee43ff855904b22aa440183ad094212ac3f68409162e136212cc21314ce1bc409b853d0006242415e84fd13e2063411b8259156a098a4f8ca6706c614f43a8804b0dee12b415e8c93000624241098ca1037a05f40eb823b048609ac37a85910de204dc14389f10efa1fd45d887fe93e327c44f987b30f1a2a361a9862f177127ce2ac8bae93e31dac31782ed0c1a19b211cc3530f05012e0018909009608e45574751839a27c237bc0031212084c65084ad057a324c39c874f0ea21bdc07f86f08ea3000c484821319421d24379874d0aa227ca37bc26b0dea0a1c39f86f706a624b43a8866106660d8c1d3453d8a7a299e001890909562aba4f9c241047616440c785088a7b08e437881370a7a2a344f9453d857a324c11c84ad0de20cbc64a80031212084c650853d031e08ec13586f512ce0d8c53387390e9e326439f4a6786c61dc40ca8a990fe9259e3a68a670ef514f615e8c93047212b4378832f192a000c484821319420d8c4b38591048209ac37a853d0ffe1dec64c87b68a7b000c48482130472328415e8c930b22090437a83630a7a1ddc3fa874915332ffc3d9453d80062424109823919421bc41978c950a7a142a4b3c4ad19520d8c54c839312ce1d243a68c1b0e95259e60e896718aa1eda60ecc970e9d2a6660e8ca715321fcc55287f895332a643bc8bff0f692a6654c8ca2995314f42568aa7194a329e3ff87f518361fea652c66d0c9a14243fb4ca38f762ffc3bf4c1d8e921d3c3a68c1d0e9531563da876f18aa1eca64bc7b90ffe09ec64b4ca183462a0c121496792ce326c64e874f193f09ec3ff4c9d86a619d264dc77b04f61ce24b3cc9719321ddc3b5873912ce1de264cc353074d325e3a787930fea259c3fd4c95857a084c1998339026e08e40018909050e) (q (ReplayFast.packedGroup 6 0x8d6316862b19de002406b8627149e1f7c3f181d3026a18b467b8a02826b195419e879d07260adc09a83348393253c28b4135826a0c2208fc43f0c4900263a080090c4e047c67786a70c5618bc0e48389149e1e3c2608491106219742ed869083931a9c3138c11030a243432e8830830b18b43df411f99de047c33086550c56182c0c2823503920fbc5308beb0fa71bb416443ef99de047c32a81850cc21e9c54d8732846b1f4c3fd41c999de047c32e865f129e06143308655039208d43958a9b0f3d08d63308a610f620fba0e4c62d0fda1f8c3998baf003600843eb856508da30920c2c62b030a072468087f083930614677811f0cc2182c11a81c90fce22fc3cf41c98cc200240e487e916ba1fe43f486610c121e843f987d1069225dc35285d5004219bc3b0859107e20a5c20b86028fd315842ac87d08393279c3f481c893cf18b430587dd0f3a22fe0ca887b86920b223f4c55d17661e841a48ce0846b0614677811f0caa21ea0c2ccef023e198432a862b030a1fec4e987a2830b33bc08f865d0cc219543f4818501ae08d41f7c65d0cbe253c330861900121fe445f89d30f4a1e6c3528b3500420fba45fc53b0846144c2d584088ff325c43de47e9821e310226dc3e10aca13d421e843f000e10241ec8adf081e145c00583fa858f22fc34a8c8f1551047e31582c7023e136c3e9cbeb0e5d047e08f82c719de18bc31580090c4e136c3c787f1071215645f9876317661fe43528c1f107a2d2226dccef0c5e136c3c28009131a1f1a0e4c009058613640e447cf8c5a293c4c687e089b70b1c08f855d17661f0a08fc2c719de18bc316862b0012189c08f84db0fd21f6c3c5872b09ea10dc0478c6b191a1e7a26dc62f0c5a18ac3138beb0e521cbc38f843709ea2634635873114c21ec426d411f858e33bc317862d0c56189c08f87e90fb61e2c27a843718d606164e9879e823f0b1c677862f0c5a18ac0048627023e06143c787df0ff20e2435288bf0d2a17442638262830b18bc316862b0012035c304862709ea08d42388437030a18943c882b70f4a0d24338411f858e18bc316862b00121f3c3c787df086e25c43e983d508da338408f834912ca1e8a3e7c2c719de18bc06b84f5046a136c4b8878689b718b431384db086e25c463589d30f35136e4b887cc846b13d431687cf0f6225442b28a4f06920d7448d879d046a1d7a163ccef09b60b1c43d498d8d4a175445f487b9a021fd2163c60b095a0b1c39587e7011e32f2163c4ad0c5e18ac4f3887b164200243508a45011e26342ea88d5117e0e0c3c68781068e0b1a4c6c08f131a1f52522c7310e3e0e2446a487b8aba21ec0478cbf131a1f4243dc00919c61cb4284859110f5279e256862b148a1fc44f3872e948b00242568a45086e11b426c88d3152a02d42568cfb02a2338c285872c948b18b439487dd13cf023c65f44db99de18bc316862b0012182c31384db13ce1e4c3fd87e30e6613d421b808f18d62d643d349e78c5e18b431580090c4e2e544f38a44972b1a8425487e90fb61e2c1c488bf0d2a2aa62ed84c70811291600486a10c5e18b43158627148a10dc254849715522c86397815117292aa627a8aa9011e263454d878718d61e6a554c4090e3e176c45f4a458e5217c43e649e78c5a18ac4f387e90fb6125c67c49e78c5a18ac31389670fbe1cbc21b846d011e05444fc496789ea159448d85a30b6a240624b840889b718bc316862b01ae189c08784ad0fda1e4c3fd87e307121f3c21b87d7030a1ffc20c8c410bb61a6c25984da90ff13e43124185983e1a9427a85d50ac6189429888bf030921861ed85b90a35136635283e10baa15a463f4235846a2aa2166c5d51791002600482cd0e7e127c06c874e80130b34677800909b11ed615b890089b318b43d784c10c561ed4313846b10a60f8458f87ac83932a544b34009801203661a98ce080130364317862d0c560b3467780d70586189c004849f0ff61f8c3ff87f50baa06545e48c4d19fd00260e4800908e2130424f87930ff61ffc21b846b09ea158c2ea88a30d2e0bec298447187c61f7c4f387e08013072426c84710012127c3ff44d98fc211dc00441c98d3e1a8c3ff40d98c5e18ac305827b0aba13641a98bff075e0b2c590812501b207b412781c889b30b34430849f00f902ce256887e80fb1284399400987aa10a42b7840107ee13641f384370982128422788a3001201f405944d992a2291400584d887df17542b185fd082e0fba17cc35305950b363a082f9059a340e3d98d01832a33b62ac850a859b0be41668cef19b618bc648cc0506a60cf447682390f4e0e4c5378c4085f30b343e08cef05f21eaa635c66118251f3e21b83d50aca11b41f083fd07ee324463542f98c5605743e782f9163e1f4a17cc62902ba1f3c317862d0c4e13d417c843719a633843eb8ced004218945d78cff8cba310258fc561163d33b6281879305720aec1d789b1000e09ec3b383dd036e32dc28c4cd386a60cf411c87a7120a304e15b86248f9f18bc316862b07aa1f3c3fd8cd30fbe10dc236844f16df02344fd47cf8a06159427a891b0f9e1ec41d7827b04e232da3e7c4f50aca246c1a9833d11da08e43d385b90b4a33b23d8c6090aca13d4428891a859b0b343a045af895a1cba166c5af059a18ac3da87e902ba12b45ca45af859a) (ReplayFast.packedGroup 6 0x129426086910bb6128a252c471094a18b43d88cef0d3e19543168819032222643af44a599de1a7c32a862f0c4e0d4439684c10d22176c25284af0e3d129632a869f121a0cf41a8839309491cb631684a70e5111c6238872d1a051a36482868c8e5b11c4677862f0e5a324466d472d8fb611c4515862f0c161cb44b38837906e1e324b3c1e112ce2aec5ae87e692cf03240f0860b0c4e12b43e98157125f10dc4ef84628e5b19a43ed84710c5e0d44659835119de1cb425687ef0e620e4c46a472d8c4e33bc5158351019209ec256872d0fde2ec40de8a448fb711c431687b19a021f72346c8bf199a333c1c98a8b123e009e04f80270d1305b40784471945633bc317862d0c4e11c43d786890f0511c6346847089b70f842e2856512da2af40eb84da8d1b13d45158cef0c5e18a431387b10c5e189c6778689125e18bc3138cef0d121e2c256871f0d1a01e63c885d50d3a16a403c468d84f62692344c437127213d406484631216189432e86890d1a29e45cb88948f6310dc482835306a2334c3128cb3095a0adc3f7447199de18b43158ba50fb611c44b387b10fc51f6e3168ba50fb633843f147db84f618b43ed89a519e92e961a9835119ea1f8a5cac5a50a3128ae004870a916b0c4c42181d911691abe18a81d30d5e28aa5acc31503a60bfa49cc3dd12710c1e0e9830687a315941f083d107f901f632f807c94f3113c53c894e94b3197452c4b3b87961a5403884cb8996016a591c2a10c0d2c860e98307040d2b7e32f84c70d352b5e3308b6095870f74554c1b70a312a56227800d187929fe06488f694e700cc07c4a0b8ad62f0a501c65f098e1a4203cc4f50ac62bd454e85fd0bfe104403c843291c306ac470468b8ace11d41f0803712da1a2c1fe81cd018632e24edc0f301f2031c50548f18932253a450c29f102904d60e987fd00b618842ef8134907701e42ff48198c160b22401c1d70a691ff650d8a328f772ab44a747a9804e03e23cac03300b51e3e1a889a48d5f00ac18a81d305fe0c141e98bad00ea03ba25ec5671299079e0158c0d01ea01d400a81fe819f0e9c4ed81e6816723c4384407d898e1a52004c627001202cc03e862b0c5e033c35384bd01b21e3c260838906221a5434b861d0cba2a5225ec62f0c4e002403e80cf01661a9c06b84bd0982280c357860b0942300c38f46af8d4e130450186af0f260d241ae835f0f021d5438f8383051e2062357c6a70982280c32a890d07061e0425383470e3d12f6353862714e6293a067c62d00fa02cc004862901ae182431387950ffa1f940e9831118ae1ea435788910fee29fc23584370f76200c4ab88010ad62f34067849d097a1022067c8a10ad630e441d831103a6219406788b1102a30dc01d807309e529fe1a38a7f0e69224618881d31336228466346af8f2a0c4431387fd03a6315c3d4862d0fca266c1d284d70c121abc4488cc91002200c4b4834912ae1fda54acbd118a6178441d829b154529ce0e983890622280c17f8301098a311a501c1d307120c445398694925f33843c94135925e14e203ec7bb026a3384059860b0596023c03e453392ae1f842b585d50a651eee24f80b2826b04d43dd862f04711eee09a80b30c5e1e0c1a884a70e3d04d605981350f7522fe16188bf16460d4c3cb48bf917e1ee23ddc4a1199904d617180b3001218a406b86270cd21eec482869f026a24341c984a70e471c8c3f7c351067a1c823ddc4d70f760d443f749e98d42195453d49e78fc60d243ce49058586186430d86550cc2334c3dc8b230f2d22fe19e87a68fbf063c28547238f2e0d1c39141358c5a04d43d740b3816616be31587c4858b168c28c40d98c5618b43ef40b38c5e03640598cef0b5e1e1400480d70c12189c0e98389058a0c4417f899b18ae0c0405a80cf198e1874458898d106219c41a483c30f4a1e840a1859313d2036a2d7c62f016633bc30585af0f261a8432a84ad0e3e023c16587ed86b619e443e87548b5f189c0048cef016603643e4831103a60e24180861d0d420b1a1e9c1d3186e242a06cc0b319de002406b86090c4e18b452781d307120c4462b830105fe1e7430e8623057608d43e780d30fba04f434a86a119821f8a059c7ab01b202ca162c1d3086e11b459d83e10ada117c29a8abd098e13f400383d3081102ce05987aa846b159c27a894d117d02ce3158009016608d43f6800919de08d431782c50f161e4c46a8363105d0b16004856b046a189c0e98bcd05890fbe6438408846b18bc315862706a232cc1f781d30ad62f343fc41358c5a18ac3138a4f0fbe1f8c0e98134816718ac11a80b30b5e1fb63fd862b0c162e9416545af8c1616bc3f682cb011e33f245fc90b0c4916be677860b0b5e0b2c04787c902ba12b4270873108321c9a418c8bf0fe6155c3ea45af80120f842b68abd058b280c04787f8816718ac3148351069e0fbc16280b30fd90b1667782350b5e05743178351067a32cc21b80090c52189c41889e7058a241465887fe920b189c54a86b70f4e1f5c482839315852a5645f850b095a1cb24f3c15d03a6279c06d80b5148a29864ce879a948b0e4c15b830893cf1e941c982b715ae036a45fc55b0aa21f42418c33d0ace13d4669894d0caa189448588e90f0116be1a880090b5e0f842b68abd0ff3208462045af86a218ac1f7c5af0ff5)))) (q (q (ReplayFast.packedGroup 6 0x25c4738ca1000d1bb632d82b7069e1d6c0538097000e084c5448339072225820c1c65b011a0adc323818305a21bb40ab83a906c629120f1c2d10a9a26940f185228ddb196c3768437155a20820c1c34f06a21c6c0538097086e001c231821312520ce201ec03d01921d1a01ec03d03061e56666868994021f220c1c03d120a15344ac87470cb61474323875b122a29141b1839113c60f945ce805b0f2a03c40a1807500da0ea41a887310b62332c120403d861e12b415b851d120a29e43a3804b056e191c01e86890612264c0c14a798b5e29e43a3495984e20644679895903dd29e6323875b019f09c40c88cf3019e25660a18958948b196c0c1c2b70305264e0ee861b0cca016426884628d130e441c7805b0f2a1a22343cb4b0c0111860c788c0807b032432383e51326278c230862300b201540b18c6101e20c24605803c867b0d0419e871c850700ac34382830352073c0ff46878056027c515868701dd182e305876c945700c40b680ee84c70aec1314a1b950e1022501c8f305fd271e1b183a893670c3c4c6c2af135d25ce2d68287048925b615b8caf15a20c0a4b3c2b706660c044a3c25d18e924163e087cb11fb11bc388480982c6048a0b0c05f02c1060e0c188088d170d5434546098c121cf247ac275075d23b61b3879891bf16dc58d41838612060c19948d582ae2c1c1d488918e461db23f6c7ed11221d4c1aa871c9123206441bc3510e3504360868137024520661a78271074d2026184833304ba0772401c4b516251fb61d383a904e2055c38d47db812a2e3a3e7ca010e9e1e9c4c087668f6f28c43f147b186a61f223afc36f16c91d1e51887be8e2318cc3df470f86b22802380ca570f911bf635d815718121e6235dc72915aa1c82350c367160d1a2e13889a48887125c254844307fd195650087e315aa1e9a313c24f12b5182e56a87748c132b543a245c58c8a303a2d7c8ed0efa0d5c3a94533837a09ac0f444db8e720d4c3a744cb91fa1db419f8752894b052c26e44a396c622fc3be44718cb619e21ffc18508110a4632281d9071e0c22131c43f019a022c4948bce84730aec21f80cd19a2022a0c2c657170902ce27e8802801300242d7407d912e03d4053890b11ea001a004cb2f001233bc313860b03a606142608a2b01920c542398bd2801318bc004878480f30404045400980fa01e467780090c12189c30581d301660e2418882ff06020324448861d0e2a1c444c6826312ae1c4a059c60b03a601f431380b301920c544cd83050c460ae434640b380f2002405980790012338438a41358d76008e1f68063004501f603c823919de18b400486090c4e1c3c3f18745062a074c03e838918ae0c044f3861d097a1f3c4ab87dc80fb18b411c874503a601e43f180090e1e33bc30486270f5e0d4c03e83930f3a12941f18b6d0a661f7203ec0090c5a1c3c11c8745062a33bc313847116b21f8406281350062228203cc62f0522189c6778a4f00121c1411c873b0caa01e43c186a117ba0c74421807d071a22c41e6407d92be132c34a4079852218bc3138cef149e08e439d84db0f22002438283ff0f0e1e2c03e84a306c601e43c644db8caa17542b5869d178e0a7c6438a0316ea17fa251c55718c901e627a856711c21d54654807880fb18bc3138cef149e002438282390e760ffc3c388d500fa1e444048c6487ff11d41f080370ada271c55e83ff08161024263894680fb23543c8807d07a314b43c3407d8ace11d41f080370d160f4455e807d08110a466778a2b094628ac6778627030a032426d839b0c160c540e9899b060a188431182b90b8a12f438086fd000e1ecc0158a1b11420a443db87590e5b165428346fd83a60c54677839907260e6c1b186fd000e00ac45087c68e0314ec67388308dfb32a437e833d12620e9c0c7826b000e00ac0ff46fd8eae016c14880068d1b03242378b82897b188425e890a8c1708e43a044db94560614064823919de2d6446a874d0e8e136c3a485510c1631943a1460b81922d6411c88df17d9136e11c8cef11aa03245ac874d09b61d0c296c55b18c9129601b856d11ae063c49844718c5a08e43a281d3062a33bc3138b590602261406080c50c42001c09a84bd05221f743af82c78aa216545f84239965e11c411c8cef0c4e0e2418984a5058e032436982ff116a187431181bd131a1714211860b05960234077801b03da09ac1e142c78c5a0b1c3f186090ce21296238862d04720b1c67783890626129431380c90da622d4257c0c908de25ca252c7e313ce0d7c1ae87290ebe05bc5584471801233bc11c862f0e0a0b1c38a8ce104c70e241a4835f06ba1c1c37e8701155629bc13142c78c5e182c23884a5058e12bc41b8cef0caa08e435081e10c5e182c164889917ed12be67782390d4219545ee860b0c4e0e24064831310862cec4d980ee894b33bc11c86a10caa18bc16384a3095a1fb438f44a3862627a2163c47119de08e435086550c5e0024313870507120b1a238ccef04721a8432a862d0012293c387831314f508e611c8a2b08de0612166cc650f7908e6677862f0c5a28ac23882390f5e1e0c26080c9086e228a11cc6270c5218bc6778a2b094611c40c282390f0a189c67781850982032445184610c46186c166852d06c622ec3e342398472032434644a388e233bc31386550d3e) (q (ReplayFast.packedGroup 6 0x2a620c0c4ad0e49033e00b800680f3136c47e8437019e0bac3a787390e1e02a438c844f09561264204839f0e9201e43b1873c80f310dc03c82b10cc6212c0c78017000e324c0c087370c4a16643218aa50e950e7e500835706861cdc553873c85d7033c26d88fd004e10dc1cf836d11ae0f7c08781570e1e1df43fd80a90c86113c4418411081211fc22f846307c202d43eb8561133a060c3ff876716660bac1d68ae50fe90f7e46b836d086e1dc4054844f08220f7c39984b10e5e28041a1847f06ae1c8452a871b154e21645a843df87be02a421b88d706da1c7c29e87790ec230f43d183ff0f9d1e8e0548499036601244258a7b1252202426847798ff61e8c3b1c34314011c7e21b80a9089e0db403c82b11096216400b871f0ec3234c1f089268e3f1fc43fd8007184e324c3b143df815210dc49c836d07be297429e871f14021f3c1d38b33193d1c7e1ff81b513422ce4433453d926626043d343ff8ece0d0c3ab43df91ae1fec500834314ba1e8a1cfc7930ed628041ac834306ae1c7c3c08755009601e41588b9b1095033e3a0802709b623f440c836d11ae033c4488157095a10dc58389e3075a09ac13d853d0152113c24b84a9073e190c3b08ac907fe1e944108b1110b20f7c12243ff85620ffa3b0c7610ef21d5a1cfc0a90fe20e7c3bcc559120914f60ab83ad04f61de429e877b0fda196c24b84a9196a1022448c81906da235c06784371272055c25689e3075a22440548869089e268424b8763129e190c0c248918ef214f43f68c9b09ea196c57a8c7b0cab125c4a740cf895a1c743978643019e0ac44ff86550e41206625684370ed61c7c05488190f1a156448288d5160e1e0240cc0a902ae24e443481831121136e01384db0fa620644b047d393260db42568ae70e49136e01382c30fa6206426d8ad194021d3a40cc7850f920db44b647d3804e12b43e9873b0e320db457347d3804e1e141b687d306a22ee23e9c02711fa12b43c282a7103210dc161831f0fa6235c3f7872f0c86033c5af82bd057e02d45c14819804e12b43c2836d058620645688ae782ae2e4a568c36d0cd21c6c46b85b70e5e14f423884f50cb61ad463d87f8957b04dc0854813814a204a55dc0a515cd2aae15f882895330afc0808c6d08112a2e123824b16ae0bb2477c1a111dd29ee30b89ff854a188c4ff82ee94ab0f8452a8927816a249a53cc25105d9249e32182eb05de06f430689270d0212cc2e38a9894bb028415888bf00f3024c03c48fd91fa1f02522c2b10fb71f6c16d49e384e20d541d34993804e1e124b0c73b0e8a1d3c25a896087bf004c1ef496d86a62ee203cc2bf018601e24b0c64d17f9256615f8078926709c45cc492f8a6a14bc0be8b42920b0ac4473c7df05bd0396158886e80cb019407248d78a9a2f1246ac36d06ce1e0245fc85f05bd225e460818f05bd01e621f8078912326843aa4859987a005c227480583362972013c0270f951826157831510b218244024859806e00ac05482dd033a06bc4368c3c900b02a416e8c7310091bf60d782d88c13025406080f4804f009c3e041e78ace25d446b4027920a009c30486fd03a6191418a87bf096a115405a8b59118a0c140f388588dfb074c32283150192266c5ac88c503ce001a304c6090c8e1d1a350c03707fb0f542b983fc8c131d1c01383150192182401b86a08d77065c46046a1918a032421b88970d1918260138315120a0f9430487108d131cbc3988b9f0e4d19563288b148c1303245c540278f82009c3d5418d8416063201ec12708a9009e01380a900790e7e39786a10f4500f6013803d073d0fce0518724873f0e7c05187330e3a078e1a98a00807b1d1c013803d120a114432380a3014e025c21b890b000e078c1f9853d91aa1c921f9c36306ce14f43d141e390de13f43bc81e30e5d009e0138740852306e40d2886d089d009e55a80270522043c47688d485231c9401384ad09461a22013c905004e0adc1878932804f00f40138905073e28c4148439f873e1c3c3be439f86a21a22148c15703c61de43ba8645019224ba0f1c15706a20ea41b187c50f7e191415b80c9061221e421b852b10dd009e51880270e49033e21b81851041009e3b8803d095a1efc15b89050c8e032411c87c503c6033c50082b70522009c3b341e3856e0a442d780278096001c024802700b603fc404403d8f821eac4ac803d120a0fcc04680a90146029c1cf86bb0c16195430481e311cd19563ce89d90ee9182e1a08890873f191c064843712160e7c18143f392b200f428e89050c160fcc45f84a30ca9182e4ac803d0a3a24141f988bf0dfa182a4acc03d0a3a24143a382b70c8e032421b8caf060625b423181d518ea0e4449484d10cca0ce2499c7950e8d239e56a876c917f0abc16d47958c8e032407a80f300de22da01ec03d0f551bb62b78932807b0c3c01e86ed0f2a1db4051836711aa1c723cac08d13b21e62376c03d061e147448286ed0eda2b543ba83f381920fca376c03d0dda22fc4828655019214741f946ed807a1bb406486fd895a1bf2376c03d0a3a241425686fd07e7191c43c843707ca118c227847f07e6134409980f0807b0c3c01e877083070d544d8403d807a1d02072c06909bd00f6482803d01ca028c3ca851d0146023432d81830dda0b2c168860d03221d6c0f18729014e) (ReplayFast.packedGroup 6 0x201c3f5482586c61f9c2c38ad28fcf0d5c3abc9b70f8d140629385010eb51c6e158871b0c4a2e3c0ce881702022b5c19c839512c1140631f83570a0205745698227844e1e7c62387e70b3219d2280c62f06ae18fc1d783a904d60d8c1b287990cc21a4c34a85c70baa174426384090f8a104c28f86610c7e1a4c2e88695098e102429d89a90cc20ac431f86930ba21a5426384090baa10dc312853b0eae20cc28081af104920ce002818b11120cea412c7bb17251d5e31f86610d2617442ea8437056218943ab8825171d1d5e057853b086e18fc0d78b81188e23c459f8aa08a4f1f2429387538ea61e12113c64f05560d94113475586d209b45cc4753949e20343df458797a62e3a293c3a5191a149c2d785870eaa1d4c419836306ca2434330875690672c14250871a8b0f20cc2c3864f0cde165c63a87909067053c25089a70ce9161e50687a518fe0ea2293c46b098210dc451863f169a149c419865d121a1a441ce813b04ce016a293c4c10c7e1984158890d0d2218941ca85870a4e1782646c4c10c7e2cb44194c858b56181a63fc66119c921f643e847091e323c422747fb8b4a1fea63dcc43000d2a3e15d8a8e98eb0d941d44c7388da0f92636c57503560f545324459896611625c5c94f171531ae0cf820098cf1ef463387c498c3065c5124c4d995a1f1a623cb8f0562198442f81a508762b5c0808aad072a087c19c4b4d88d62d320adc15b000d30de38c89050e3520de61b88370ea530de1aa834f0e3930961ac8724845f2a0c28c4229845208bc2844c1d887a131c2314c1b963a1f1a608c2a705521e02607c82f0f81215644588550b3e1fca605c03507f5301e1868740980719843cc4bff882216d447245218a8a14825fec2a70f091e2e3cf83650f15069e16f81a705b52fde1b2879297e333643a042618b1609842f04be58b16102220ec15908392f760ae87c097ab064c0f44bd395ae205a5e8c5d50d352c2e0928b0a850f0a1c3014b018c9e2c02444c48b11112f2604680da978719843e549858c8226125dcc58b127d2eb63e087cb0f7e2eb43e34bb38b2615442834bad8d4624323d1c7a30eb5244e1a187988e6f198c63646fd86b22eb21ffc3ff05e70d5c48940998dfa02643a783430e7902660d7831b05e6026237ec2b10dfa1d3c38c835701422a9c39b48ff8ade23fa5d8c2870eb52ebe015890a91b30c6c2ba88d8975b0d443be4ba58aea18125cfc22d1181236601b88d8834f069c1914b4f87aa15cc0d78517169e13e442e486f84ee1d3226dc4db10dd2e6e15589c090df320c4374b938b56146a5c7c2b110952ab63318aac971716ac2894b878cca18925c1c665129d151e2a385490e851cbe328872f124926b615889ac970313dc642455387aa15cc13cc8c70aa62d3a0a9c27902a502ce27a8563133e144c05980ce8f53029c3d44b6d806e00ac61e4b6b814a06e416e4b658a9614fc3e84b638fc6032438a4b618f321944580425984b21f0a5afc58d031614025aec2b118520c3416c82db115a005403f80068f47069c4ee47338f46028418d82b50e660b82470c56711c12c863228b2096af0d745f242f386ae0bca357c6450d5d1ff632087fc8c170e9430548df8346237a53fc64714fd2c861888b2085e70d641794b4b8c62119a11ac64504691a3621b868c8d5f159c35743078c8a0c1a065c2bb019501e627a8078968718dc229491d856e247259dc47b1701182e087860a949711b45254a7f862629fa59cc56319a9260e27c8982949b002452649ff8c8e27fa56fc63f15bd1ed632087b494b318f452c40b38c8a02ca597c503196d2c561598c929627097460d48e189ea2382409c2b70cb60c3c55a8333113e204c4ae427d84fa054e0a983ae960b053c5c94ae797aa1f12572c5c90a8a147a56cc1a70eb5128e322830085e70e941a184a307fe0bcc3904ad595b203724b7c64712dd20a6332800711d220a22d8c5b108e12b260d989dc8ecb19945b040fd905a1d92065c0cb01fa022a55ecbad180d2a6601880f894f7257444f885e94d30d5c6184a5d820a016a2a1c5431581269e2cb8730922f2614003474b8c8a269a399c817105a1cda395c72b15a61d2a055c1a5122d0266399809905c222b4055873294ab1e4c186874e92e706dc4b94a1b8b5a181a4ffc43f019a118a4e8c0210ac207ba41aca77082a29a4130883493272c1439249618b1a087a494c2af061a0b6a493c2b106652416157830d1711143628687c28473191c11c48fd804e1c2a448cc290cf2323c2428a1a9107093c29048198b8e1802408c01b040520262d3821704791fee27b85148fe3001c05281b905c10a461ea829112a11fb61ea829113a1009e01387ca8aa7029c4524027804e1f0204ac2b5012a0b72162c4f7058901e62b38516804f1eac03c87630ee2009c2a987d38f0a1a26153871e8be71a24394455380f21f4c3b1877089732b543c042f38636069c17944198aa6165420c85f2894b12e4252415f82be0eb43e7c06909c11d8e18d88ad0ec606b443487ce8ec71d8c16c47cf90220b6a3d1c31b170d1bf618d86fc8ef30d3c51281970f851d9e0d58c5e8ec73074434476182ae1d2e1aa83a880f31f0403c87aa8e5f2dac341471f952e1f2229ec333157a0ce226dc4fd057a21ba03cc0790e210f7e0ab839f86b20ea2175c4090cc6))) (q (q (ReplayFast.packedGroup 6 0xf1c12b812f12a9300e527883302ce26fa5ffc29b0d3114f60028213009614f22dfc2250b7d0c26322830897c710dc321862497bb2fac3894bd3921603241898c0c97a30024317877b055e1e4255fc35b157d2f36236845e96e3023c5b84bcb8aea10b46054bc78a962e825afc08f121b0d7c411451d8a3a243211cc51d04711f1628e8b5e84c31474130432986521f1220fc41f0f8910f621e87c481e303c43e2487990f21f1222ec45d0f892efe28e8c66972f2ffc3e244db89b61f124a5c94b0f8902ce05987c4972b313c3e2474b8e961f125c9cc5d0f89238647087c485230a443e2407980f21f122f9c51d0be5259e28e89668887110c3e241e783ce1f12497c92f0f89292e52587c48b8b17143e24185830a1f12183c3070f89036628e80d890d721ac3e244bd897a1f121e9c3d30f89282e50587c4914322843e24b5996b21f1245ac8b50f89296652c87c4846b08d43e244d989b21f12590cb210f891abe35787c492d325a43e24b3996721f125c7ccc70f892e1666187c4923324643e247518ea21f12599cb330f892e0e5e587c4926f24dc3e24a9d953a1f12472c8e50f892d765cb87c496232c443e2499f933e1f1257acaf50f892d565e387c4969f2d543e24b2b96561f12427c51d109d25064a087c492a325443e248d391a61f120ecc1d90f8907460e887c4839b07343e241d783ae1f121f0c3e10f89175e2eb87c48bbf177c3e245db8bb61f122e7c5cf0f8913f627e87c483a7074c3e2463d8c7a1f12321c6430f8915ae2b587c48acf159c3e2456d8ada1f122bcc51d0af1191632287c48acb15943e245698ad21f1241fc51d107d077628e81dc8bc314742f041df8a3a077a29cc5390f8914c629887c48a6b14d43e2452f8a5e1f12405c51d101517562ea87c48a5314a43e244fb89f61f1227ac4f50f890f9e28e83e68bcb14742f245778a3a15da1f2c51d07c9205640a87c48ac7158c3e2457b8a3a15ea324c51d0c912d3614e85710c0d2cfe1e483c7051e0c820f5c1e900c207aa0a4c1b509ee2e5205bc0b70292036a59ec31d10660f1c14d83809393272442049598c9e256256bc35d18612b4e01b80c9143222f442149c386260f0c13589bf018a03bc4e182fe9583112422680f895470df415b833281d3210c07488bc8d4311ec3504aa184f61e3a50cc4751431293e1e683c7052a0e02520c15d069e26da43dc2a910f5286e1e383cd13cb0a841c049a9863a20ca4afc311053a1a94551864112be210c64487fc934f00ac61549a3839631aa2fdc6a5052e17ea13cc3d508f609e24c4c56f123525860848408910b194444245fb879220f42ec85ff0c061a5c25985fa92b30d2c59e45fb882e17ec52084de929316445354145816e051406d4947915621dc42f885a905b21dc41688dd10b7216c170491d8562268a486c2af1026196c614833316ba251c5bc48f5879a0f1c1c388b091e322f442180ee84c71664283423984c631cc11c48478b0e0f7a111c9bf00b6011c1118846915f0f0c48e88b091472a0c58d4161874e07a40f78125049e058220fc5690b9e17fa078c63d083d031e06380f091130d740c8859717c510f627a898880fb00dc23783150c8e032403e4027801210f422f8949098e009a014c1b1005121e62b583d30e9521be21f80c308c920ce1e683c502ea0e02412c1750799203660882c8900f154c2b9894d115d172e004862d0ee914962e581c10a491fae1ba872e8fcf06440f447b98c9e183a22dc45b07c51e2e3318b828e57165c38dc3610ce91bae21686048947198c3124329856e128a0c6c2ab05da0ca40de818c8dcf0aa40cb834505911b960ab8355075d1736331853c8b5f02744ee44bb8ae2286a1bdc15d09ba04ac36586e50dd612ec31685af06860dea2d7c6cb0dca19c4327837b901a0dea2c3c15d06b228045e0824916b62ea4270812b00d21b2c4ad86eb19b914ae3d0873d0a4f16642ac8ac08a1f09c443743ff87fe1ee43ac834b0f2d1406157830d18e111a633886750c9e2efa22ec85f12a1107e32e8b8488231544287422782ee210c013418b8c5a152c2914159855e0c2c18040d18f0a149c31f843701a20ffc2d7835706b2198438d40d18eb614041d286e70d6e03445ee8c0f06d60da41b281590bce10dc31f84510cf61e6436580530ee219843758beb18c212ec39287c3083e15c462184f514910346373863f01a220bc113872a81a31b9c1b180d102ba2b4c2c3878a81a30d941b186e7086e18fc06b87990cc20ac4312841108da14ac23480d108ba0cec34d818b0b1a176410f452b8c7e116c5e883e488d30d943cc84370c7e11a425987c117521c940578b8f12b2205a208c63f0cc210dc158862501ae14ac05a80d101b60cec046818b0b1a2ca44fa841115be1022295c67b0bce05643178755028e014c31f88790a561f141f287e70a3d014e02985cc8fcf2d3c29f87c28a5718fc60e8879086e198415886250ad627942958bcd10ba1e7e204841116511b9e35186c5941a1f1a280c7c90f0a1404293414786d6051a293c80f0f7d05660ac88f48a03149c28085af0d8a1d6c62687c08d8b18fc3ad8c0f06ca300c2f383630d261a542e385d509662f7420fc36b0c5e1d541d787c504ea1f0426f86c50a3e1b9c2a5841e8a03149c280875b0fd60d943f3882502ba1e7a3f5c357105e) (ReplayFast.packedGroup 6 0x29ec514803103fe08240e582fb0bf203bc34c800f112918b62a28ba0860f11fc26742f7862a2ebc18381ff01ce0bdc1e143d3978e1f5a183cbaf05720c544588167018a07f65b980ee83cf0c540e9830703ce07fc015803112162d3a0f3c307062a079c01881fd07a62d3a257c6810a1219445ef4305862a0f0a0f3c18f03ce0c1c3608b2104b218b418a864503a631c418387a5095e2b9c5a78305071200c4060880103fe194440b8aeb0ef512be3ea86af095e0f8c5c987f3060e074c18a82bb0572001c01587df03fd12be0e98315095d18b618a862b0c5a2f440e9896f0fc112be4b780c9116a12ba357c3151062152c5c981e715a61abc25e874b07c600c41338b2482d305dc0b4805a848f091c13f4cd18e060d2438a415f8dc2057a665c4290bf929ee18e89ad853a0f0a38cc73d135a1c62144c28910851c264468709062e1bfa3a6c5670ac61d32172c2e508a907160e287c68eef0c6453d46a18e061ce43b986a10eed332601b847b01f1331e228862f0e8d330e3708179079516c603085b099670c4435686b1196605ac45883c4997f0c4414e8cbf0dc20f1265fc6e1196531c618881d318e132f62d68a0a823f0ad408f4a5d857e29744af4cb986be281a629c46f12711d963b28408945f23740034a2b806e1f6236cc37d12ca1b645bc48ad8ae6231a455c647145228bc6294877835e2e0242dc877115a205c42d4205835e0c6c001802b134e2dac102828b03bd032e06080931456032c02d4095863602520f3c6af0182079a44fc54b0a3d1fc618c88ab113e1fc2205c513081617f265bc4bf184132d61aa899488a712d42294cb3945205ec3584cb186961b7a656c33f195904c6122823d00da04c22dec3e10af9100e20184070b79328632183e10901327e1ac8994993705ac0bd805a962319145884c938b322a92648c42f09e532360e1854d0c56148a644c057086520de2ba883698ff0a7c3024c77949e0f140bd838095a719145694c7589ea173c5c0893d0b3a198c2c78b85000a05fc06741c997020722632c3d5127a2f32630c2af0c8a1892623c17b05420f22610c63d184121e6321843710f130c605488e297ff08542d3823c979b12745c5c49108112d4e2cb8a6a962303045a94005800200140dd499b9726074c4cd83e295a7074c4354a998ab61d0a519ca290da515263cd8c650f491226308861d1465010e2a48042890f121c244448d891a123c31248398ae220e2533c42b02f613ca04ac1af0129296e236864307c22c442408cf091fb05e407948f58472311a442c56509ea246a43cc3e1179920de21486068e5f18d439744538c62114a3e0c4031715039e18e80e68d830c74360455388f6154a2a4c31310f114962a485248ebf0d5c533473383c21cca394c31d15311bde23a8c308d6f05d45ff46b58c6a2212359c31315a51ac618888f48d530d3c630422780ae089a353c57114b50186355806089af135c35846a389ae1aca258c4d709611a7e26b86b48b9b135c35b443389ae10ca21ac4d7086910c626b843089a3135c26844cf89ae133a269c4d709a5133626b84cc89e713cc3e0417782ee1f020bdc17b0f8105a60b487c082d705ac3e04495892a1f02249c4930f8113c627887c0892312443e0417982f21f02235c46b0f8111ce23987c088fb11f43e044ef89de1f02275c4eb0f8110be21787c089d313a43e0442b88561f02214c4290f81139e27387c089cb13943e044c389861f02262c4c50f8112fe25f87c0898313043e04425884a1f0224ec49d0f8113b635187c0894312843e044a7894e1f02271c4e30f81129627687c088f311e43e0449f893e1f0223bc69f0f810bae35387c082e705cc3e0423988ee1f02030c69d0d5201820e2c6ab053a26a20afc29d0791056e32183e10a6901fe3928407080a1d6c02582eb0b42056a030c7ab0f9631dc3e088fd02ba31d416187c900c220dc1a783510e46125c4108ccb10c612942d3872908e21ad42f38b8500fe32cc37b836d038607141d6815f04fd01fe15b85cd0e6e01fc11c406198ee1f0447e815d00121d7c41783af04920db4392874716e2023c22880df00c202f263bcc75095a1f2247ec00911f931d63d58353159328043e5418d86ea063255dc3d508f62292521c0b1159115562c985551485205618c8aba81cf210c0e780e711791b06360881490570a3c41547b5862a03043da4c178aea305a639c2af061a0b72638c64518ad31ae157830b05b9307e159819d062e0b725aac5c70a711ee615587b8953305d454c429188f60a4249bcc1f16aa0a3449b4c6784ae33aa62ec175169d23461ae88d0964315b401b8b208aa70f542a986a1033e06c41f38007086e025c2274c4f8c7a17543494c4d89ea1892623c45d013a0a4243cc8791887059c1464c3187c221ba615c5a9133d2dae18782af16d51e562378794984317543484c1d86aa26da137c26f06d20eb2607c46d11a5236e27c88da97f70c4432d8c2106fa25941e3828917f52f9e01880f6946728a4519480788f6201a571c4fd0c8a0ae4312407d80fa0f945f6434785520d1c1644a9f816a31da4afc381066921e60218be707891b0654f88788d730e244af404386262b8a012c02500861b0435c47e784e61f9a1dbc31d076e22c4605c0c505fd05861a783af03220582167c347059d255605c8924825f)) (q (ReplayFast.packedGroup 6 0x7f438b8aef079e1f620fec1fd0f7d15de5fd86ab00160c441be82b70cb625945bc81bd13d231c440587cb16961f1a2a0c31106fa0adc32d896517f609543238a7d151e12340854415851e06ac62d8415056e0df44048a508997155c1d78997118112be235885289471d145f686fe883301f45f6874484a3155c12885068757094c44141c7838e008c35e86da84a316643e481810c56155c20d841902ae0d5426e851f0a82142c128822d075604ac33e805285ff174417f8b2c891711ac3f54489823e219a233c83b086503d60798c6f01e90cf6157861f0c2a10dc21d843910be145428c894f07aa0f7400383e30af6075c19e8a90831b19440c6443f833e07ea21ac5c908cd0956188825506fa22ba215c65718b1109e3b58cc70ee910360e881fe87f3331c3c0424b8c8e092a1fac8410e810f5e30c84fb0cf2323c2e0428985122cf21a7c34f11510f3e0a8899c85cb109c17282f0878321a41dbc3d70162113a1c7c48b0272133a1c4c36914f10d3e249888a85df0dac177433f82ae0eb41d4892b00d22f8406f433d8b1614e2195c43708de2192182c4f9057a189217fc693027e133a17dc28d148d0bde36686c6859f15845814283914e3132134c6e1078e09a41e2412f825e0f12134c16b0519095655182b7078220f412e86d8825b074c2b6812c84970ae443f422784a6092c1d341c78a3e148c12881c6844312d424f41fb89f222b20fbc4fb094507ce23c88fc83e3100423683e683cf1b8464d83ca82fb2de437d412d86220e1c51488b113dd044627d858e820f0a4c60b40e98c46032e59d800680fb1efc23787bf020e01f40a180e90196271a083c07d0f7e032418a80f7181a00dc018890b12de073c0e9805b027e0f94538407d8f7e032403e8b5881d3002c3d540cb8ec6041c32380c900160c543b780cb01d21e5a065c107062a191c06488c500160c941a2872301961d62083c3150c8e03244628107064a0d0419f8111067a032c265411183c21ccc61b4107862a263418a864701922314083876d09961fbc065c0cb0506001a083c3150c8e0324074ccaf00fa074a015cc09005604444ec40cb85760c544b7843f039e032a015c65106ce2c2200bc02b1869003e00583150a7615142a5853f0faa1eb43e8800f002e23ac3ae80e9000e269c102826b053e1dcc062834f014e03bc0a183ae81d3002c2a587ad0a7e1f4404a877301820aec29d85450faa005c3158315012e224c077812d053e0824103818f039e24c402d879b0f6a089a00bc00f00161eb418a802b0062001c04a82bb01821dcc3fe87d9002e06ac0f8875d05fe0d3c1b18097112603ec09b805b071e1e6c15486510655005e015800f000e030415d8031062a025c449801713ae280c30981070391005e0188315002e04dc4798200802f030415d8315053e07dc62581370c2a025c045400f862a0ae40e5819f1522268c12a829f0526031417f839117020882005c1e7001e005c01b800b033e2d940f3801701d202d4064800f0016067c0be400b801e005c07480c10016001a0bec62b031e115c28587dc80a30e243e54017802e05f44598843001e0c54028801505ee031445882fb040d05f6007831502fa23e445880e3870e302a028c3b7000d005e0f3800f062a14ec0fd85770d6615d42b983e7002e11ec5f7805107f2105c07181f3081a001c39480a3011a1824007818f03ce066c134836306fa0c141e782cf0b2a0fd43b442cf801e063c3bd87a5059e1cc21fac62b0b9212ba1e7c7f70fe62b3c3d04305954a1fdc2f687f284d305d418240e383ce1acc1f3847b07f205e42158a2909de038a0f9c3150712190448b4051862a2fbc2b9800f03e607ec067890b07ea0f3c0bf819b086a01441c4898480a31acc0f3800f031e01440ba8843091228a413485c7066623043fb87dd0f42119e328867e80a30c5466480a300a21adc51a4435862a05e4560401787ce005c00a847b08ce1ca41fc840d881a10d22bbc3b70be61a6400381e7001e067c2fc85768d3317cc0f383e517da1efc1db83150d3211e423380a3000e05e400781fb03ce0c540cd819f0aee330c514842f15011a6622981e68be7003c18a801508ce079c00781b10aee17cc2fcc6b90f9517ce0f3800f03620f945f6818f08a623043ee446782f211e407c43b78182025c17bc31511e10b3e15482ce81d3003c18a81f1006228a417f40e78be61cd2007c00f0d620a2407340e3862a0f2c5ec88b0801f0bdc07483b7039e210c2fc86990396003c07184670fc917e618a80c917ce22aa233c315122203045ed40e381d20edc0e782f71086003c07185f9062a031423342fb85f60f0a2fcc315122228ac07b40e383ce0edc0de818a801f038c0f38a9f001d038e1db81cf10860c5407480f703ee28da007c00f01d20edc0e7884305ee0c5407180f717b2119e17d88b10785038e18a8037006222ac3e6400f81d20edc0e7884305ee0c5400780f7006222ac3df400f83ce152c31580e9076e073c34c8843039606f418a80c1018a032407188b100b6001c104800f119217e423387e08d33210c18a8729128a03ca1dbc315076e07fc0188a2901ce0f0a0fec4530d5903a623c80e9062a1a6445883b7018a072c0fb81fc8d331a6423d80e9062a0f0c514803103fe072c17d80ef112a003c464840d08611a660748315053a) (ReplayFast.packedGroup 6 0x9a2379c31710591b7658d8213057a1e2c631829504791ae648b80068d330d744fd45fb856621fa26cc3d508f602a446686dc891710e44b341f5923e07d434144858de61fe21c2c5ad133d0dce3d1875110b90bfe21b8c0e810313d44538b0d15f23184040885e84470a4c41b41bf862e2572086c3130aee210c1c28285078903c63ec82b718b9022635c87da80cb0b8c0f087cb01ae1a9414b8c8d0baa18f424584d900ca312419081bf071a23ec1c583b30532011c11182d705a6048c0868485011203c420441bf8d4a17ea032c1e1052e0bfc2ea86a50c7a122c1d2862f0bce1a6447d869709662ea4393872113a20dcc0df806505011a662ea862f0bce017414c86990e4e1c844e88373037e0a0226cc5d50d4a0b8c06b818f09b20e3447d838b0532088c3928699975212cc40e8c2084471754352863d09160a5c0f0896b0446224419044d983c20a5c26c818f0d4a0b8c06b8c4f0c3a202c1e281430642262c04682de8bf7313c52c85fb0cbe25e226cc1e1052e1ef417fc63d0baa1a942b484d90d32321c17f881a9353322430049a186fa202a391c1a30e45266e05889170c4222624cbc2b5013a22624c6c0b1013a1ae4003498586ae26c2212c4251909079e14e8571062230e40f34983842208f2452c56f18c920ce1c0817b143517ce0c8835b17690bbe2d685f30a2631e400a88a4817702ec17746198c32279441949798712102230cc3c7188620ca27fc5230e82070c3c24025804a07ba103c619040d0bfe203865d05fd085627f82150b1d25d62b88b8092e71b045748518814b0abc43480a50e0925be05881b317e906860d981a110d9259e30d89090a7a21b23adc7670eb60b7a4a9c1b3034221b442c475b836621b22f7c1a1019d05260a4875a8b7b17bc3ad422f845e1d6a12ec5bd0eb5005e00b875a844b089412e43d7844a0f5a083c1070eb520d641a875a927f08946194937997a1d6a143c2870eb524ae63b875a905b20b43ad491f97fe1d6a48bcac30eb52456618875a8b6316c43ad413182621d6a488cc030eb52426521875a907320e43ad453d8a7a1d6a481c9030eb520ae415875a800b089400247518ea21d6a482cb850eb523f6599875a91f32ce43ad48f394161d6a478cb3f0eb523be527875a91d7270c3ad422384461d6a2fdc5fb0eb511a611284688d071a0c3ad44bb89761d6a1ffc22507fd034611280d0834f069c3ad487d90fa1d6a3fdc7fb0eb51a9e353875a91c731b43ad47378e6e1d6a470c2251771236646c875a91bf23843ad4805900a1d6a404c8090eb523764b9875a919324143ad48c591be1d6a459c225199d2186430875a915f2e0c3ad404b80961d6a451c9f10eb5226e553875a913326843ad46e98dd21d6a44aca830eb5224658a875a91072a4c3ad485395121d6a41ec9830eb520ee5c4875a86e30dc43ad4831844a24fa40ac9530eb5202e5a4875a90032d043ad47fd964e1d6a3fbca6d0eb51fbe559875a8fd726fc3ad47e594ee1d6a3eccab10eb51f4611289f48f6b29bc3ad4769922a1d6a3b3c8e30eb51d76475875a8eb3247c3ad45c391361d6a023c0470eb5083e107875a846708cc3ad4285850a1d6a10bc2170eb5085610a875a8b8308942e14237846e1d6a2d3c5a70eb516962d2875a8b7708942e0404980921d6a109c2130eb50a3e147875a837708940dd404f844a013a151c2250545087e112821e843b089410e424384861d6a11fc23f0eb50906120875a8b7316e43ad45b38b761d6a11ec23d0eb50916122875a8b4316843ad43898b661d6a0d4c1a90eb5066e0cd875a834306843ad41b383661d6a0dbc1b70eb50a4e149875a852b0a543ad436b8e2e18e41c4836b00a51cd632d83328e670df44b3473191de1d6a341c4ff150919f60d782b105b9130e33e875a85f70c7402c816713b50846108875a85130a244d4423b84761d6a051c08d0146333441141b58dc212cc26182fb0d0505260da80a907aa1ca40a482310a3108be1ea8491045d1ca630f8b3b15751c8e451875a8dbb0c64054885f139d17be18c889d102a28ba2dbc5910b6e1b742f7471d8562224238bc54d0c5e147a1bfc2b306fd1b76139875a81cb0ac407287c506711b6e4848681037a2d5236cc86d0b570aec31244bd94520f12096c12d0979102e2b185ab08150a6614c875a8d9b16442cb85190d8306d43ad46bf837215944bc46b991ba1d6a359c1490eb507ee21b843b10da0f8c4ba81fa8b5b16b43ad46af8fba1dd43c48a3f0e8917e621485f88b7b15c43b3459f89f6190c2cf857f0a7216f429846998c7a1a9449b4655893a1022126c65515e9068e0d1875a846331a421c8a20841b13f4003402586a62edc0c88271041a09c41a98bc1176e0e9c372824f049a06440f48561004908361a983af02961b9449886c70dba1afc1064025804a08c233ec8a7113106ae0d5875a80e718146438433198a015c039861991f2077a304c5970bdd12f625e874a8ab7156c504403d896e00f2033c06719450cde3178337031517e60b484f28be729943ad45ed95521d6a2bbcadb0eb515064cd81d3171d122e33083830d250a5e14b875a882b2eac38e425d93ea087412e853084ab164433c41fd886e122a073ccb3062227a400582b717f60df4638865b0d562a8c4b2825516f215dc20a893f0b4613dc2a0893b01ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4f43d8c49709a111962328725827a134204fc1010e6d00b6016809f01f11a961c98ae68127027c049800687230e4407f81408d470a7c5d2469f8b420a1a258c5d90d25043e08784b0809b043c026410b821e042a091c1230e49125624a872482c7058c392416582ca1c92023c0470e490486090872480930124392409f813e1c92056c0ad0e4905c60b8872482db05b4392416f82de1c92049c0930e49026e04d87248143028439244ab89561c92081c1030e49047608e872481ff03fc392411b82361c92080c1010e4919ee33d869e89af19ec26b469d8cf61a8a1d1c67b0745199e33d86668c9319ec32444d18cf61342266c67b0999134e33d84d28bcb19ec2f245e38cf6178a26ac67b09a91a6e34d87ca8d231a443e546958d2a1f2a349c6930f951a5e34b87ca898b13143e542eb85d61f2a2edc5db0f95132626487ca8bbb17743e54395872a1f2a1cbc3970f950e361c687ca87170e2c3e5439987321f2a1cdc39b0f95131e26387ca8bbf177c3e5438387061f2a2ecc5d90f9517462e887ca8bab17543e5468f8d1e1f2a1c9c3930f95197e35287ca8cbb1a743e5463d8c7a1f2a320c65f0f9518fe32e87ca8c7718fc3e546358c821f2a202c46d10ad07f631a81fc831b18d40c64111807a0442172c63b05c9039632d80e486ef0ddc54541f5880a20d208cc0010231066e0cd81f483cf002c0f3459f8b46167a2a0c22b0a8118de31b889e8ecb158c63a4759829e3072290c62b0a4102ee31d80ba8dbb068c36e420f862a083a0a4c47b0291102e27a840a8bf311f42fc46f78c4622fa102c57104091b6e32686808dab056445d46bf8cca2aaa03fc66300fd08ee56c823a84f311ec13c41d583460752096c311025914f615e853c8d0b13d435f400f801e213a330c57110ed04c603a813089770a4c25d458782b22892280c00b187113b627b89d6897f140c428448b8562122a12ec5ad04b9038e18980e2895b02c428044a18c861bda242c647151d11462508c250ce90b9605c82e488431ca4403422b80fa2e4c22883e28233025c48f403d807a1f240ac849f0842057425683af0e4a023c08c822b05a111de25f87ca8843035c0f2441d8fba1e343d084370c8e304a0f2c49703ca12b4392870b02b2023c16582a90f31079625684a90812127c3928157042e169c0ac83af075209ac1b181e506621fdc02a810a86a311dc3e541598f620d440c0412f86160abc0ac812f06050cee267838f00b2087c19d4353880a1f02113c56309ee173c29841e584821f9411e80110099058641f823e822309c40b0402583220092068c12b192a2c2a03fc2170221012e27687ca807b00f44e7807f0f8600f402587c7114a1ef4004835305960b44411860d031e1b6c2a580630a3e148c1f683eb044e07943428420809701fc1a9841d00961c940a7808f19322c141d789b705a22c2c12481990daa1b1a025c4a1007b01fc3e18353105e161c0ae83630e4a00f43e38cd914821d040d589d30f32012c06887fb10c21d9463d40d18ae62efc2b3403d80120d4c417815d075e09242c3872501a21efc3a3803d101e1f2c3c289d30f32256c330805d04ea1d62068c353105e161c03f87c3090a1ef40688ac891a70fb40108740890b0f542b788fb127a023424240d180120d4c0ae83af04d620bc1b1807f0f8619a446985610a961d0445785d515a60342469c3ed07d6008420b87410ae2234c56f8b350c01234e2e3851f0ba90dc623684370ad221e41f088d3096602d426f80dd082e28ea17cc009152d01fe1a9892100120d4c5d987c716ae0be4164860f011e063c0ca864f0e4a1d043cc829300fe0dc461f44c189821f2a4e1c29d0dc2270a4f4cc1f000d272e30e89ca93c3023c0c0485590aa19e23adc1ad13c117f63708c4684770a3c11d446788ce17f2216c6230eb503be640872480d701ac077421b843629721fdc42d164507c60f883fa93cb13e40d288c68eff1dfc39249d78b4a245a4e6c8e50b9e12444a749a998ce26a4675497d9626163a428c855166a1ffa3d4c35d14011b6e1c2899f06ba214233fc0c301e90d3e356834e8cb30d7449645ef8fc6331c3c9449b89361c920d0c5ef0342113a110c221168d194621c865918c1187e15b8b868c2b193433f45d7893e1f5a2e1c4a1184a280224cc4990e4915f62e1828f12fa08ea29ac6150c3e194436d400d8c8a002c006884302ea07645a786210c4614e429a89390bae15f2006c0a706261ea407c8b4f001a27320e5c1cb157922ae18888aa8e5f0dd439745ed97661f0a1ecc3d90bd91ae621d86b8939f023c41649c798222102461c1911185270e0bc8a148e4f1c9c66149bf8a7e30ba4b5c77d17221d3a4b3c35d14461d024aec0090c6a1daa4a2c009161d02be05787249097212c3924279815231a462a8278923f030407a48fb886e11b463448cd87aa12443914891851a330a446ccb70f9521fe663874482772d5c3e440d595720ce4198813b01a920de2508ccc900f0f54403809708762da2419c265040508d61ad818083f72e4c2b384f5046a25340fd482d89421c92107c16901f203cc018894483ab07541078a9086d718bc1b544a7894e1c9240ec1a7064626320b9c1730e491f7e3ef8b5090371c543f18b9b0f4d1f6e3cc8195068d1c9e1d2831d111a1ce2390c6e11936202a134c6e11066) (q (ReplayFast.packedGroup 6 0x13ac301446997661f1a1ffc2b3056a001c05882b108d20ffc3ad82b10f920d2c29544698f920ac42344569898a22c229bc2670b7d14762608694894322fc15782b1094206043cc878506ca2662250c8bf09420ac448987c8894322fc15782b109421354279ca430ce113565fb87a6894320bc4ca882c883b174420444058baa1a4a1e0c63d0bb618fc4be853887430a8432f83ca86e3175432f869286df014417583ca86571c543f18b6306550d9e1088332867f002c188871515362dc465d87a685af22b427b87f882fb040419a402f856e073c0be8c5080571f2401787710f86127c01587c700c22df2106c06115fe22a2015c3a50bce0b1c33d887d030200ac3cc4137917e1c2a05ec43716761c9443c84a10c8623a41068486805f1f240c080bd0f9200bc24f8b070f3100be3e4865b017a00bc06d84970a7a21743d1874081b71d8424f402f817a278c1d287c91212196c25480db005e1fa40f082b10c52125c24f840902ae1cdc2d381370cf219ec27089051762105c2bc868681b70ac432d8c290666214c16b40bd805e1f241b1836d017a060406d87870e76235432d82b118520ccc16a82df02fe127c0ab8183036612a416bc21712c1036e0c0836311da196c409870b029e0b5c046885d10a60d544d887430e92132c06d80b516b90b5e0c0836311da204c38582af05be0b5c0a782ed83061d0216bc2af0cb60ccc0bf8c2903661ed4254896085ab02a426a870a817b0db43e480bd0f0908a627987a2817b0d9c1b1830d055e1d2c28e8798805f02f40178105861a216a017c7c9017a00bc24f81050a7e216c18d870b0da208a431482d50f462d8216ac85b10ba0b540d6c19b1041041624f81810ec61e341b6870b02ba041441783ad0f4209ac1aa8ad90952202448040df82ba0eb41aa833f04fd00be24f836f005e1d8c385402f8da205742b683ad04d6216c017808d10ba0b5c06f81cd102100be0ae83ad04d6035c2b68629074a00bc0ce8007056a0e840d3419d85660672017c02f035a080c16f81bd054a0ac41768781133206021b7c49f11920c34157874b06c61d8405782da833b067416f40bd8f9202f424f425f8aa21f1a05ec7c90c5228c4453825f0e16041412f870b02ba02f411087450f3a0ac41d284a9092e0604204818309f6122c630881c844311b4072cca10e4902f6072825f0e2211b421b83c10e1605741d2846d0ad2023405780db04421b943b0827504da0dbc1b680bc844310dc385815d074a207432389f881cb097c3858749093e08841b887dd08da10dc1db8105114e0392082cadd030103963ee84370e921c2c0ae8405074a1e84434841d16fe09ac138881d15e6191c4fb873101ca1f140038537020a13444ff441d8f420d8c1b683330f8a10721b8c25f0e16127c0ae88628443057420287f306e208843ee4405874a179c578867b06c60d9c453871d0f41097e24f840504be02a455a873b097309c43728180880b127c1b6825f07431d840c0425f88f602a424b83a50ece2ad44b7849f000e12a40c082b508120b7c32b85a7031e19e433d84090b4e12e41b68cc7160e10241d2859d11821f743d080c3017e1fdc1d084d104be10122cec4a1120a1e7225cc78d1182128448284b90f1115a62308af6821315a44848c0110a61ed408486548ad312745fc44f390a6217226ac08d015e053c4c5447f84ce13cc301847f09aa1a3a2a1c31301c62242277c2670bfe13bc30044af91a21f0a133c26700e101d615288aa80e312445168491166a1254214804b144212bc302807105420a3450e84c50d2d01c62d0849f0b2201d40388a410b22138c3d54071892a10a4025860504d616042d08583093e18f42988693037a0d8c03885590fea24cc3d940718b42127c0388bd50fe901c60f085810b42160c24f84950096164433a835d06ae0ffc038876e80eb1254214804b0c0a164424f84290096150c35184c50d2e01d411c84f28a871d3c39f84e386ae19d2257c4950ad215d451085a1166a16443a085430f851256257859d0826102425785ad0b22127c24a871b0f9112be3e1804b082630bc5b285570fd217544fa8a1b0e850e8e3eb889f0fe90a8e260863b0d21095e260863b095d07de31a883480e310a415885690c7a1814348853104ae138c1518071074611140fb4a4785620e0c5434a438c9e1e624fbc2af13ed29062a187f4947716444964a3786c224b251ac49f0f9128be1ac86749457164433a4267893e164453587c8840f099c2f28207006228761c6838b00b5286e2b5863d0d221a4c272813f18fd28560258a0b93ea22342044a09809618d43484a038dc2010a2fec4f518c1100631a80510d290e8e21485690801015602b8055074617f24fac6410c7e10224f8c6ff143a1c0a418c8310fa214c24f7c4fd14c5275e20b84e0939f1f6c3b6491f878a0f2442183208e4b0bfc39288788b9f1aac5be45a983b20872126c49f049a16a42b18b970b9e119a48cc31d02de0f32375c5690dd508a60ae882f04520eb245fc03d0ee1227e2ab850690cb10dc235863b098210144324877896602d448c48578ad2332a428c5631312119a427c3950726076a056c5910b2e06ac28a409b813602b4003483587261a4a403c3930f82098419947e5842614f408183388f970e3c19a47c197860e4c34d43cf879e060209ec2ff10f2) (ReplayFast.packedGroup 6 0x14de1758bc305621a543128335098a11dc21d810a8a532f0c49344f185d605e41898051078d132e175838305621b4464d872107921ecc36c44bd97861d2222ac29714bd103e31f85e087df0bac1c188f0824f0c4c25e4083893e020a084c1e50ee102ee2d985a71201020e3d58083017600f408481270efa088e0828792824f04243d580bb0f86020c416835909e216644ea882d0176035c3e180830f560d640a7810909e21d5c0258879117e049c1118c93031e103a093c04b0b32053c1ac83e3075e32c4135826d04ea327c337895b0c9604ac09383ef08aa132c3e644f1917e2ecc3e3804b10f2035c56c840f86a21e121ccc771072f23242fc410982121f220d3c1a7075103ae17180eb09a9069e2fc8ad90682069c3d3885d04162f0c109853d072e100c481823c82131eac05d87c3010604242cc8357105a053c4db87c7009621e40a38223058f14fc28342238096175429b8856828f1f1c025814f06ae0f8c1d7826b04da09d464f81470cde0d8c029864b0f7a2eb431b83ee8213042464f8365117e03ac3cc410985c6128401e80d70bf21dc205dc70b01061f0c27880bb0ee2042416387c70096088c3c988bd03ee1b9c3cc4223858e1f1c025819717e6324c2ab8398821313c405d85cb0f92020c3e18bb30f8e012c111804b0526078429481090ada103c2d08a0a8a5314fc0e387bc89e311e4041831b015231145b680f9179a05a427884e70c7e1774443869081771eac05d87790ee102ee3e487c30a521dc43d580830f862ecc3e382230176095c151849d07ca282a05dc7c705260f8c3df80bb021215b420789f507dd02ee153853f01761ef419b8063048d0fbe446863d0baa15ac4a583ee8d4702e45e487a28bf302bc0d3445988b21ef21ccc5d50f7a10a41cc456d8baa15ac3024529809611a20bbc177192112b62c98674888b11141b3805a81432b6418d80a0861318d418444598aae098a1ccc5f90d450d462568c730c6a220443a4309839e15b214cc009054e270405c836308b21a5a0bec17d000d04262ea88f281071d0404187c3032633b2041c39911220c2438587ab105a04dc041835100961ffc29483930211020e1cc889106121c2c3d5882d026e127c04187ff117a0c2441687ab112204dc24f870b0732020c3ff86350531020e24f85e7010614a60a787a7068233621ccc82d0f56224409b85290e16128440e43098f56224441683990612012c3e34309905a1eac44883090a53060c0a7870a86131f0c41687ab11220e6441a86350f8e14a431585d505330a6418445298f5622443e1882d06b215641cc88350e16053c3e3863507520d8c18485c70a3e1752184c693093a27d2041c635055e2f0c1c981f71212122c60087b506ce214c0038625010617842948308906b156409b8835168a244a41ac70b193e1e141b2879887333264385429987320e6c02d842f053211dc41a491385622072476c9b30f2522464488a3491a3127c3be48918f8622444d987850ab218bc3ef88cf96021e62448c7ab105a1f0c5d987c700961f0c45188910f0a07dc45ec5d11799228e3ed877091230d6451f877090f312745c582a38c7e174415142998d3e0a6241aca090d2e190431f839b106921ce2e884c509ca1a7a432c39310a5186e30d82a290ab0d343cb45f980b217e208ec11d00b520d64bc82869003129c3e445cb8b9620044a2429985321022412c7c31a021dc20fbcbc303ed204e5e187608de31bc43e144b197860e54258416b8622002c1be87c5005e326a069c05105d60c44005863502d6326c0e788bd0602272c15d84010982034a194c3930651088e133822290230c4c66145f9898a17e2400c0c910c90c0e15b8a9f06051a9615b86a48feb0a742b5857682bf05cc1c1815e8aef0bac2bb47f382e60bac1c183c68fd30e0c199423387261ed208ec211023a0cc2049c16f07861fac07f8331042608cc04981228fcb0f343eec3c7071a1faa3e2c28f06220f0a3ddc69507921ece26287ea8f43125c42a478d886e11bc39745818b0215fc54e4761857a1f923a5c3830d251d261c186948e6f11dc20047258eb621cc16d471d851a20921bbc2670c050a061bb828089d30f2427486028df3171c38b85d48db32f0c34b83330d2a098431e46d185620d9a347cbc30d2e1a4c31d838e8d0f0124003466d82e20f0a32dc95f01fe016a32bc0af19150bc631780b905e115de2ea8605190e10bc121412f80a218d409744bd8aee05940b887eb097916fe0b8805a8b3b0f141e382851935162e0bd8a168af315fc3488693071a0c1a181c63507260c0a2b6c399060103ae1b1836d0415000600081010df2027c0758499089e33c461e444597860e5c222436797860e541b3452b8cba2df2222c0ff0669091e0ac8a8d149a091c1d34011848208f4008804c872303141c8422f87aa1ca4248822f0346225448b88ce87ff18fc34a43bd80a218d434943b1888a0f7448587ba865b13dc0d189170db22052121c63d143a08a64fa837081430284170420b978608a20d9c56f07aa2002009c3ff10d206cc05882e10562187430b80130f42193c1a68049093212ac204866d0b22091412183b1077a0eec105858b02461a4c07d832c802721a405883ff114606cc152846900261d0438f806480270a5c3118491093a099c3708409048a08f4009858b089e))) (q (ReplayFast.packedGroup 6 0x37c02080a511922b6438284a105b20b7c0d6885c814b0424020c0d700822b6418d883b014a0b82020c82109521dc4004815702b20ea41b183af04d6169c08a8799055224c40c782450082045c193860e822b101c40487f71009041e3d5807101be00dc4d58001155e0454254810712022b64090870709420b6416f819b10b9048620389090b5e14f400341078cd2041c3b841158cd2041c3b88ad91089041e557815704de18bc0ac82a704fa2d9c36386530c1d03ae15f809e81bf060401b40b78b4e024201bc00100e21f0c3d5803701ae00f425081070efa0e5c08a8223007a1df456c815d03c218bc07589990f4e0ea41d6837313ba14fc0468bd7016e037a08ac037020e1eac01e877d000207842f3811514aa216a08ac03701ae1eac083803d0efa01c40ae84a100020b8c07581a6820f1eac0388037094200f406b8001108e0e6201bc7c90f56000403887c30bda00dc385853f0a76041c0ab87c70baa0a4c517859113ae1802083c0a10ee2056464e8505140d00de38587c7022a078401b810702421dc456c80a911b22b143c3412186b2055c1d783df04920482083c3590f8e2484164818f026a1ef40838784826b0d640ab83af07be09240f0812196ce1f3c13f40378a0e1644050877102b20a4c4e989210592063c01b8121026a091415f815482431e043cd8107862a041a01bc5070b2202843b8800902b22484164818f07e60a4c3de847b006e15d4122820302422ada08ac70b03c205b4050811482db055c1ac89a507be137420d824902c704ac13f4115822a1dc20aac0470889045620d81e10012274c08a87850f32071c352413590261a1c122411582b22d9c1238369026a1b22081c4ab01f7126420440ed833a2bea063c99d0e8500063a0800100e2031c25c87aa818f000406380d18a561f1a063c0c700e2035c00087ab09420574578827b075e12a407680d1068203ec40e82e30c6a0d8c4d584971752055420484b312b61a6c129824f0a42176a07dc4a906c612843058735042e2402076c1810001031e03887ab018e1a2c00087c3018e24d44d587c701d31974647867909362dd2065c63d0809031e3d5800100e21f0c063852b0ab20604065871301522ad43c88aaf0fbe1e92065c0010f56031c0c0870b00e2055c25487c30152245455a842d092e267420480cb08f625bc00382b505be063c460863d0309032e13d8787075a0d8c1b2879b0fee11a2063c0010f561f0c063818101961f1c32e887d1145032e038815713562a8413d89a50c1612a424b899d0a7a10243b98217075a0d8c3fb80e90e69031e0f2870280930e4c0244089855e0c3c04440918bb601fa000c74100021f2202ec02115aa0b3a000c0010f560174423807080bb00043d584a10f86156445f80af11cd000600087408093040c19a404590260fcc23d80450c460afc065404582da29cc222400180021f2200cc1e9131e0e9a000c70b104a26cc38588250f561f0c293800100320d64279401989e602a43e180710a4e10b42ac8343158e1e040228621054a0b4c434804916761e6c00c84990a0e2a5425585910b26106c20482450f8e0dac1e08bb107c6058c063401981da112400c404581521f0c2ac88e680030ac45e180a9058601c424589af06ce11a400080bf02ae0d6402d805d07be0d8c60080fb022a045c04880450d861b3a234c9151212001a0b6c16d0889057e175815f0ad21b9a1b7c679191e15fc2dd4071893e01c212fc25f0f8501c603887c883bb18ec28e4083851e1b9a038c07101061f0c0ee831101a60dbc14e846883bb0774038808305d617b43e3829d078a1f0c04180710bda1f1c0ee84e90b320c5c3fa8aa5032e1dc2274c083053a0bac2a88c9b0bb213a22a8c083062e0c7417588f084c70bac1e5826b1162131434b85c70c1107d6147892a83bb1f0c0388083071a22c40fa85510f8e0774131455183ea020c50e807105d61f0c2a8858a83eb020c50e8071071a22c41c182eb0bbe10bc1bb85d104ce07d45c545df905a020c1c187c30f8e1e642d9c64f069a255a2a8c551062e2fcc3b8417b82f611e42bb45a192b21e020afc2eb1786057c34a86170db115de18e89ea80e31f24038874083bb14ec29f857680e3077403844e78f2227043f044cb87061e62038c74101061bc426585a101060bac038840100a204bc3e186e70ee22f0c3ed44cb81060bac3788071025e1dc43e1808309961bc403882eb00a213143f586e7032a0d7c5da407181060bac03884e70d2e177c64d85b28bbf171c2ec85df0e2e1e42273c2eb098a1fac27383c880e3020c1c68a1d01060bac3c287c70df210bc038828689971f243a084cb03bb149c3e140e3818a038c0ee82b90da5132e26586d10e151b9e0b983c88da3020c17586d10b3a0c4c3c246d180a21e12265c7c90e821f0c29384ca8bc30e34146847e8997132c3e445cb8c7a18fc2ed86928997020c3e1882d0bc2132c3688707069a193c37f82eb12ae1c4c37c82970b96326c1c584e98d2e13a423b86e88b970a5c17583c90b962872368c2eb02f20c643f245e181060bac3e185e10dfe2ecc23c87c7052e11fc24e86d10d2e17445c546d181060bac24e847710e6102223fc17905d60e3423f8a1c8bc320b43e187710bbb06541af8a2488ff10bc0bb84c108fd172e21783768b670f242d0c2970f8d) (q (ReplayFast.packedGroup 6 0x36c46a8c9e81b71e0c06d879682cf1dc401e87aa82b7056c01b86f30ee1056e3e3815b197e1e120adc0010c52127c344413b890a2f3c1b189ec8263171c36d412f8902119422f411d8f4e0dd40fe881a81b725540fe87ae806f1f0c01b85950bce097c28340cb953a16040ad82650bc500de3e380db019600dc3e1411b87c2046a06dc7c301b6032c2cc812f026204742864133822e1c62098c0af01b504be06587c30002309c3d5411d831e064c08b82e082370dd435a89250a6a21da08ac3e1125d03fe017818481b71dc406d84af0001036e3e380cb822a01c6000802b0f5501b61be804984d61b9a022c3c9066a03fc14640018f8601c400080db02760114024806d0ab22c7406587c70cbe04ba065c0650f8d01b600080db008a04ec3e180cb00da097c60d806d822e197c14b806d078a0e0c5ad873c8197000409d80450f86032c12f8c1a822f0c5c3a040cb8cbe0672024c0db008a00042de870a808b1dc4022804917d604ea024c7c30276036c000804901ee097c07b8c1a8127046c19840498f8601c409d80450002036c5d980d7012607840ca832110f601240a1816502e20efc02d80cb023a1e92065c0510bb2277c34b4049819601441e4865f0f4a2f0c15b80490466042e255840881970a5414b87a5056e1112049c7c70cbe274c049814302ca05c41d9805b0bb21a5c25984df082e032c18881f70e79032e0b8816500b6176414b865f0c060e2434f83b30d2e035c3c281170812131c14c879c81270a5c32f84cb0791011609d80db00021f0c02280cb0ee2065465c8195012603dc208871281ef197c14b816c8127065443d84110262197c3d283830125032e065870a81c70e0c5e181e10cbe0a5c37c891f0d26185c1b340cb81961dc206fc09101f5032e3e180450ab20004189894517fa141c3e1813b008a0654164866b0c1d016606f80e300b20ef40998696808b01140f2870b027619a406d80010f86032c39c828f01d203dc3cc83830fde210c0b38367042223a415f83310352042c201823c81ef04ec3e1800101d216cc3e340cb86be12b43e3835f0cbe2444279404187960d8c50e803103fe010407b4045827619a406d800100e21f0c0f281db0cbe1f1c02286ff051e032c383864f19a2255a065c383023a0f0a022c7c70b260864022864f198101160b787c701961cf41c1804507861d0c135855a819705bc065421982de1ce4065c7ef019628742558431008e1ada0f2c1e50e1504761c1816502e2047208bc3830cbe045c478861702e211120f2c001063a1d020cbc617032d076e098816d051e1bfa098c16d02de1f72037ca1d078d01b656c828f062e20ac1e68383143a04c4036806f047616142be413b8f92000429587c304be04ea0e9c63d09f6176c29841ad851e24620d3c19504b104ee57e89ab04aa141a06dc13b0f8624d406d413b82761f0c29380da825f04bc3c2413b8f8e000408ac5cf0f91036e3a081a701b61f1c08a872b0f91036e09d8001062e036c32f85d50ad60a746438605048601dc1e6419b88de21645b682fb01f222c42068842822b000409d87c30336197c08a41a78276036c31e800100e22bf44d586790b9e104c1eb812f06de16ec3498691071a0e2c183811f17c60acc00380b10eb6076c2cf418582ca16fa09dc771030a04ec3e1419797861d2a0c2c0010b9e097c3e181970f8e165428440e98cbe03a2099c61d0c8226442674107899e23843e040db8f86061408387c3000204cc0c280db0f8e165416387c281b7197c06d819d8e82066e18b816d053622c450e8165078d05b61e2816d079906164d5800115fa19e44df87c282db05c450e4155862e1bd44c98724827f0e0c5e18635062231444b282b701fe196c458866c826f0a7409ac65f07062f0c08b83c90c2e1bec0b883330d1e196c10c87d082671f0c35d877082432f0c1c1874b0d2a0f1c1e2813304b5045e32f8bc3070612c41e48695026616fa084c08f1949041e0c98c930f9103a607483c518860f1a074c38d0e3a2872071c5d901bf0c4c028863510860e84071805a808302d402040db806e1f22068c00b02ea15da065c3f3199100de2cc871a80031eac074803700e226d406f807101d200dc3e187c70002032c0688117113d03463eb88470e19032e03887c301d200dc1aa815701960b1c5cf83ae81971f1c32e89ab01d200dc065836301b5000606f80710f86034401b8001020e045c03887c3000200dc06880df020e11641d14107863626ac32e81070c7a15ac2ea80cb172a1a44522813f053e15b46438433006204241ce410784a21ef206fc07101d200dc4da80710f86034407480370002037c08381178b321f22083c3550cea1f2206fc7c70aea0d540ab865d01be0b1c1d7859104d6125c2ff84a90839037e32e89ab0aea18f42ea80cb172a1a4442e813f01be125c26740d181d200dc00080710f8626d408380d1026d041e3e387c301d200dc3b8865d1356036c1b186bb019503a63e18107006e03a408ac7c704be1cb2074c9ab01d10426065839b1141041e01b87c30f56041c3e4410185c6135416f89070202205a083c59909c5037e21b846d14b6113a068c771032e2d5c35d80d10f260c540e9893106521e9a068c6a90ee102965e181010c4a0cd419c83950b1a087a020c1bd05e900de01b80d10f5600dc0008071020e) (ReplayFast.packedGroup 6 0x219cc3fd00010cd642f8000865f1bb400042c5858a0002193c8c500010c6649c8000862f337c0004307929e000217fcb2f00010be644d800085eb24ec00042e991060002173c83d00010b8662f800085bb231c00042d9985a0002169cba700010b3e57a8000859b246c00042c79116000215ac94d00010ace3ae8000853f0044447429b8b4a000214cc5a300010a5628b8000833f067c00041b1836200020dcc1b9000106960d28000852315bc000419980220662143c0110b350a062dc800084ff16d4000427987b60002137c5110001097e1ee800084b7144c00042598a2a000212ac5190001094628d8000849f13e4000424789ee0002121c5ad000108ee2b88000835f06bc000423387aa0002111c573000108864138000843f0004157830b0ffa2c5c3bf42198002158c1ea888508f624f4118413982721342108c6830bc614e2060c0010c8a13d42b1835311f216b41f189170166242c4a580970182224c246840883ff0bac320873683fb000424c84ab112a10244fa832d0a3103f600082b71786076c43280fd0c4907ce5ad882c83b710e430f412d800204b41888540838b000427a85190782253a0dfc59708a1069e00080a905210686000863d09ea158c2ea815b04f214bc31182b505660f8c62980068337000405484f50ace253418d81af012a219c16e419588de19fa0c9c7f10001063600080a909ea159c4a6809513d105d600082b11136122c312885d0f1619943914171800218f427a85630b5a17541c28353135214c20afc00108de0c741f9816f05f603cc4ed88b1018607444b440cb800213d4442856511f2032a0adc0010c7a13d42b185d506a627d42978be30c4a0f8c21d845c828b000431e84f50ac60d4c4a58a1481db02bc06b8133000213d42b3894d035e03b2099c0010d8202bc57b41318b2e28da082c001015e265c1bf800709da040a07fc00109ea0ac45e18be281fb225435c40e7800213d42b183530c7a175432f824313ea14c4297869100ae0a843758ceb07c6131c0e440bd870614da02ac947000100de1c1815e805704cc39c40118a06000607f80370f8600ac3d5801103ca1dc4000870b00161d040ca87db118203c2000c02b006e1eac00881e50ee21f0c07f800117d61f2457687990b62039c3e381a70e81004601587ab0022000431487c3006e1e1466387bf01fa1c2c23780550ee20a9c6808741017a2d8438f8ba3038902f6015878501fa1c2c3d580010022331c05e87be81fb00040088785198e1efc31487c301fe00dc5b080fd0ee20a9c5b8871f016a16c43e3825f17460bfc16640fd800200443e1802b198e1efc3d58629006e04c43de8105159a03f43a0413180561eac3e1855707da142c010818f037e1d02015c00101fe1c3c015411b80160c4c2378a4b019204642e2868c817b0c740008037086e11bc05e872f03361e6405380970ea2001a05ec011000218a405e811b0f3104160088221000103fe00880010f8603fc31487ab005604141f981310ee2340417c8741054a0a9c3c283150f2a1d1a098c0ff020a0fcc00087ab0056193401b8ab50142056c3a0410581fe1eac3e180370e1600f42508771015e17e40828af70e82063c67640ff83021f0c3e481310efe1dc40a280ff18fa1d0207fc03702621dfc3b8800b01fe05964e98798828b1f24098877f0ee21f0c0008aed0f3231c468087408263000432687c302b61d040a2853f0a0e000432686290b222d840ad8741028a00dc1478785000218a43e188c1031e183c11e82a7042604c20adc785000218a43e185590c1e2d84153850b0ee2063c0a6c0af13b905163c280010c5200dc3078b61054e1d44098c7710f46044e057841481ff0c441be80ff0f89024e0b281710fd60e0402d82110126090207ecad9037d03760ba88b680ff02843a040718b8e0a1a008c011032601c4008c0111059004e1c0880a802301fc0098037002211e402a817902b61f0c3ec87db14061dea03fca350026056c3e18037002211e402a87850bba1dec14b849d04ce2e2c5ad876d042e2414230823c80ab02a418c889d03420b82009c0010f86004401b8013065e16f4468401382b61f0c2aa8a348023056c01b87c30ab228d40f9882d002608e4089896f002210b43b384910a0e113c24e8cf10b22001c5ad8055056a225a02ac03700aa1e9414b86e1083d01560008629006e1fdc03f8363026100460ad8001006e07940a280dd052e1b84214805509221274133860317ca004206ec09d000200dc3c8885d01fa1e9415980dd166e13f20a2c09d047225bc3e3829704ce1cc4003411383b61dc2009c1db006e004c0f287708027004c38540dd869a0632009c78503fa056c0008a3503e619a431483a503fe11ac22584a509d6280400982df031e051408987bd0c5200844e882cf01ba09ac17382e90db6139c2e38376828b00043148037029a051414089d10f7907fe01b81fd000228d4334862909221274500801303fe254c16f41ff800218a401b80b1013a001c2048b610cc614f20fec15b0f86000451a81f303b6078401b877b06421dac14b86e11256273c1a6895503fa1aba0f9ca350de2056a0f2caf9061626320edc7c31a02056a0d4c097018207ca0cec35910a9056e0ad8a34823b04743c9415b8bda1d0451a815b03271eac2e1800082db24242d7800681b7)))) (q (q (ReplayFast.packedGroup 6 0x171c2af84b108b21dca085c0cb00f21c2c3e4815b0ee200f43d5812d0e8205b422c8591079e1c2c03c80cb02b61dc401e87ab025a1d040b6845902160a0414d81ff0811056e157815b08c21ef4232842311a50f3e1ae89c8843f0f5432f85d50486102c28341458a0a0512085c079025a032c10f810b05020a6c1e883cf17d603ea1e8c29b050219141ea83ad034606dc4368409000e19042d5410b825a087c22c810b079f119c4b887d682170f5424d864517d6242c17386250c7e1904085421f8c8a0f543a7821f0936242c173862517860efe4e9873c85cf10e443682e703ae068c3418408843f1644140829b117210240ed873c819701e438580cb114e07ec3a0854102d903b61ea8651058e0b4a065c70b00f21f24076803d0f5604b43a080cb02da141428888890f8d032e03c870b01da00f43d5812d0e82032c0b6cb1f0f7903b63e4870b00f21dc4076821f0f560d5c4968a690b221f1c22c838b0a1a05b210fc07903cb1dc410f87c881db1f240f283bf01da1eac3e3846106b2053c2328bf0867b102421c8651050612843b742d3914e07ec284843b067a0cd41f64211914e084417382b903ae068c3418cd715c508461ea80bb09361914436800705760a0a09cc3d5073a140c1c5825b1656001406740cd883e1022045c2bb086e12640668bcf0272022a09ec64507aa001c0ea81d7042103fe169818f10f5032e06584590b2219643e440cb8012032c28887b680f303fc3e4813d00f2127a09ec0ff0f92127c385878501fe1f2445383d5198e1efc09e8be30f7a12843d585cf0a5a1f1a03cc70b079e12fc03c823507a2278449143d1846a18f420689e110460f42206c3d507ba0ad41d6843f031e21b416482a5050501e625f83cf0c7a15042068079088211340c781a503721d04436827305062b2c25087ac889b1134220873f12e21eb2220cafd0856208203cc8a707aa0f7415a81af07ae01e414c830708721104268440d8a82103425f454188b214fe24b82c6897f03fc25f87c70a7b197412644cb914e004657e8010897f116424b84be879f02ec256845902e21f1c265803d0a6e0f3c3d6453795fa1292265c0bb08b212b40b883d505460c1605d849b060a132a29ac3210f4e0e0c2ce40a58f4e0afc05244678c7a0f543ff865f0baa0e7420589f508ce1a4429784bf098e0f8a222c65f0baa1114073444d89421d64425440d8a5a1dca182c4e9000e11343b342a38e721c0c3b989710ef505b620681af0f7a2c7c3a040ff8f0a18bc38583d50f72203c3cc87bf0c8610dc0b68bc301fe18941828771057e12845f580070f560e0c255849906e210243e38a1109d905b640787bf086e190c31787b90f3219a41ea871f054a0a9c1b386250ee219941c4816d162e042a0b6c799095e0e640b6423b84761f1a0a2c3d506a6012c0a28a1505460f8a295c3dd0c7a0f540a282950a5d074e0d583d5070a096c183863f0bb625f40e9452784aa0a6c204429587ba0f541eb82950afe09e42e0452186ba1476507892c8847108c3e3451b852a0dcc18345198b22196228bc19116ed145633283048847108c54c451394760952049c09311dd144622c82810536102452b849889a313440034465861a119227ec30708120a0412a446188b20eb41d984fd08c212bc43685090826160c2e0450d8e1614343af87aa8a1b301c232874080032ef400043b187620002056c0ad0001093612680008a172b8400042d785ae00020d9c1b3000108be11780008a1317f4000432d865a0002008c0110f41141e428800086a70d4c00044ed89da0002282c8a50001092e12580008a072734000434f869e00021ecc3d9000112fe25f8000844f089c000422b8456000227ec9e5000113ee36e800089f32d3400044f792ea000227ac91d00010dfe1bf800089d7266c00044e9932e0002273c871000107ee0fd800088431084000408181020002177c2ef00011096212800089c723ec00044d989b2000226fc8cd0001079e0f3800089a317ec00044cb92e600020eac1d5000106de0db8000835706ac00044c38e52000225dc899000105260a480008973205400044b18b6e0002257c6c1000112b646f8000894b130c000425d84ba000224dc9170001102e2058000891b2184000448b8cfa00020d1c1a3000108c61188000890b1acc00044818d9a0002235c7fd000111a6634800088cb150400044618d0a0002182c3050001117637b8000887f10fc00042838506000222cc885000110ae2158000867b0cf400044518eee0002102c2050001111649b8000887b1d340004431915a00020e4c1c9000110b63308000812b0254000442980221a8220fc7650001107641c80008837269c00044158aa60002208c93d0001103647a8000880f2dac000440591b60002201c98900010ff647f800087db30ac00043e1937200021eec56700010f6e435800087af10f400043d589ea00021e6c8e500010f1e4a08000878b2e5c00043bf91fa00021d9c56500010eb64a88000874723e400043a1934600021cec56300010e6e548800087331c8c000407980f200021cac8af00010e2e4cf8000816702cc00043898f1600021c2c89500010dde25d8000805300a40004375963600021b9c7fb00010dbe353800086d3238c0004367955a000204cc09900010d0e46e8000815702ac00043418fda) (q (ReplayFast.packedGroup 6 0x14004803d051219dc1ea83dd056a229c01e83c704b6125c2248007060e034415f821a801300f423784370632002200ac0050422001405d8459002a01ac29e8087093e0f5418284ad03021f1c048874115421eaa048c76f0ed61ce43b683651176182c0c04087800a01ac05b882080d70f540028305002a25740358b60810b018412640798ed61db4663878d0ee901ae002887d0952127c33d8497120a102200ac00507aa0c1429b895d16c212a424b80bb114e12941ea849b007a13ec4368009000e025c05f87f708121fac1c083b50772085c12080d500d500261ea864309b500160028009010a021c048807901fe22cc3d582c3002a143c171863d0f8e02f419282b707262f0c06183af19520494085874f0222054c31387e681870f5429d842308b20eb41998a8702fe20c203cc0050012021c04882c3002a03fc03c80bd8f8e0334059c74f12ee1e9a00ac0ff0c7a00f41ea85d5073a2cac29780b307c60eb400a8218816700f4237813880f302441618087010a0024002863d007a0f5415b81db07262f0c03c8be30b9a172c34a84cf067603145ae4091810e02140658008810f1f240028009007a02243b881650c7a0f5415b81db1786189417384ed09360a0420440858012001401e84f10f92001400480870122021402880b301fe037a059c63d07aa0e741a982288123014401e811b062618f41ea82b703b62f0c19488f7018a041c19940878f920024002808500a2021c10f803d01e203fc21180b306920d7c39e816f012102ce01e80f109e502b65ad879881230fcc4754087807a0c4c23d8459075a068c0db823710da0f0c23480e111690216004800500a200f431e87710152101c1578c6b0da606944c34009800a00240428091017a02cc3e48005010a021c0568091001220dc6088785017a18f401e89c50186063c0b4829503a20f6a061c3d507ba0ad401e8421017a11e431e89c50596063c04682950a560f6c5ca83e3000e030c0fc40df8f8e03361ae88890b2e1b7c39e40c1831e2032037c17905d60c742c5806e817b0e740a240ad8122002400282c300f202b4059c7c702161f22048c0850012001431e803d07aa1dc43e481a1105a1f1c2cb8cb10f3202f40df87aa802b00540dd40858012001404387c901220b0c45980b301ce03043e385970109030631e803d07aa17541ce83530a5e14c44fa83e308de10dc5f189ef044a0b0404b8a39089e131c0e4840904de163a059c091058601e43e388890e8202b65e1863d07aa0f7415a80ad052a067c0604079978618f401e83d50baa0e742978531015a033421c851500f2213c23d845b0d3502b61ea852f007a108415a8b9501660f8a048c03d0ee21f243d581a70336068428787bd0f8e165c2ad40878f920024002863d0122021c1ae8c11015a037c3e3884112b21cf2073ca2b08b1037e3e3872b0f8e0f7401e842107aa057c1f1852f052a063c4e285a0815b00f4073831d01d1024600480050c7a2f0c1c18371010e04b41ae83d507ba1f1c0568674810f00f40c9877080131f240028009010e07cc3cc4087807a11e431e83d500f20e141ea803d0c7a11e403c80910ca901e621c86bf0a2a0c64003400980f200140048164810b22e43cc4009801202143e3863d010e1eac0ac80df15421d0206fcbc30c7a0f544098a2b093603064368a48810f0f541ee82b503561d44414851a810b0e541d18170801318f401e800902f20594018c2eb17860e0c3dd4009888a00c4042842300120d241af85490956037c14d80fa801300240438c111486183a043c08507aa2f0c1c18853010e28ac1f1849b0167320c5f14087806218f41ea8bc30706214c515849b010e21b40c78625054a0b22043c63d07aa126c41481c4810b00f423d83b3075a074c0d181b70872001c04b8468806318f401e83d5063a0f7415a81ab051e146c10482010872190401881d1039a189450e805b1086001c04380850992050203cc0050c7a0f543b887850f9205d431788ce800b01e405980c1000a1f22066c3d5073a0d4c066412d8f8e042e4448740800b032c29080ff0586042c096800502730e741ea835301fe191401e80c9086e118c18c890b090e072420481bb03ae089a096c0ff058600f423780058cb20f8c2c880048217252422c40ff807a108411540cb807a1dc43d581a7033602a43a0840704e21ef45628561031e069400381e9037a2c42060c7c90c9a02cc01e807901121dc43d581590ce102ce3e4807903ca03041ae80b3147600f41ae82c3001604e428e40b38a320b0c01e811b0016191422c83e3019622243e380058716001405940cb87aa1d1430a85c715ae10f429740c18196164403c803d023603040f280ff105a0d7c49640ff89ae049c1af8674819701e401e811b018211641f183d5093603c40f283131216032c0d480ff0279032e26b8a57024d02061b0867080f31e143e4862900f21eac1b680810e82032c4b6877081971e141b68629007a02a45b0893305f1020601e819b0d121dc203cc629007a1e1438f82a5054e325c3b8403d82161c2c040803d0f56127c03c80cb02161c2c453864500a22bf434a84b317520602040c10b093e01e4065810b0e1619141ea8081025a09fc14c833c825b01e4065810b114e07ec22c82d30a7a0a8a040c211114e07ec0408afd09961ce41de82730aba) (ReplayFast.packedGroup 6 0x105c05c884d03e102b63e48009017a02b4119843709c611b41db809d0a1627dc241810f10ba104c1f08374815b02f4004870b000a02b45d484b3018e18ec1c18bc3097a14a434d865f04c1031e05682b1162e11ac08b804f809e1e12062c4f5015a002205ec00909c6023453a8770809f3234002402d85d6014437382850fd61314200840f0d2d00264168009032600b2017c045026a2f0c01785d90bea0a8452e8621057a0964067825a80670c4c32380c9143211d40198bd314650116074865f032e00ba016c009000a05bc016877d082a11ec1f9809b0e9e1ffc2a68045032209cc3f381ef0386006c3c9831301f100b60228005018a0c4c05e81e102de08cc23d83f30dde2eec24c802d01e603e439984ab12f600cc0278122816f0c4c074816f14fe0df405b84cd07860e4414640c5817a078404d87c71112030a05ec09b0f8e10842cb873906ba19d204dc291046611ec1f9832f082208c2022c23308f60fcc26184690956126421d84b90a4d00be09a865f07062f0c015c3bb008900761be813f062200bc0c286b1135a135a004c009000a05543bf801d0f2632343a7401d8efe055405784e30586041404d801d0696232a00ec005074a00ac3c087070f3a070c38b8cc70039029621d845c813704143bf80af09c605541bf82c3064a0ac401582df031e06e42558499014a024c04d40a596a60e0c5e1817c813700142a6878503861c5c0f481eb166209ac04d87130fc2331c17284b700a5026e20189490269002605280090f92026c3b88a1304660e6405b8164813f16442cb84030ef5026e04d8a130ee1026e04f809b0466138c2558499017a18d40498409053618fc1968254817b00144e9864d14d6164405e84090f3a091c25a84030dc61e9205ec37d0f6a102204fc0050466044c2718775095612641c28409048e13b405e80070806027c3bd876d086a18d40fe4009800a029411980090e2a1df43c9874f054e070c17887e309c61264046809b11860e62004c0a500120314271808d0d32030a062c0c30ea61c1450f86fe803b02e4172801d13e612dc12983788013029419082330186002424c83988013274c062809b0e0e00241c184ab0932040c3fb84ed000d031604d800513a6138c00484ab09321024276863f000e21b40638617013e1e0439e8c110189031e00280930c4a0a9415f87810e7a03163ce81c305e1024e12384088013138c11984ab0932280453580090b22024c26b829108221022061c0050ed6323439c40a5814a1f24060877113a61ea409f879881830c4421f8223051e06ac16c820105ba305400381cf0c263062052c005087e088c06080a50c26185c30882cd0862063c061877d01361e4c27186490ff216143f487a7127e2892061c0c1014a184c218818f087e031431d87710ea6271438240a5887e0294061809b09c61c443fc82f50b0615e2061c005014a030421f80c50ee20d744e980c30ea61c1c5e184bd0e9604dc1c1838f04c20cc2062c71109c628041ae8112814b030421f80c50efa026c3c984e305ae0a9c388818f0362001c43682c9068a0292062c0c10ee20d74500865f0d89030e5b784e28183088c0d5848d06e603ea05fc6330ee902f615d84b904a902de15b837d01dd02d62388493058d021e35684a4810b1b8422a40238332008c35e86d6807b25643cc4015928a1f4c3b8400d82ae0bb2004c5ef06920fe44f34005800a002400a800d093d00560768004801b00144538009007a125c322801507aa02f400683e30952021415c82b708120a642ed858f0b5214e2042c0050952229c01e84970c8a00541ea8283058e102418b85db0b1e14e40bf81d9043a0e4c3e587c0807b00f41ea846f086e2f8c18c890a801b02f40028009092e1914453818107620b3c00687c7010a1dbc6558772810b001400488a7092e19141d882cf001a1f1c0c080bd01fe1eac5508157018d00360048005114e125c32283b10952005400682a508120b140c78771046a0b22006c0bd007a002408d83e3062603fc00284970c8a06042218283058e04640068317088e001c0c780f503ae02d462b877110060d1c3ce406b92ee1e72004c06b0012001405e83e3016e002400280bd00d60f8c31e83d507ba14bc2ed8085060e0f3413f8408810b125c002406b801218f400288a7007a0f542378437063201ac08f84d080d700f400283d5001218f424b808508de10dc18c88a717c601ac00a88e90952102414c85db0b1e021c0c4831f000e025c0ca408787aa0f741e38224810b00f421080868013001424f8711000a229c01e83d508de190c21b8be30632122404283d5000a229c5f182a5001200f423780e5002a01e411a83f4810b001401e846f01ca01ac0cd83dd0ee2021433d83c5092e10ac20440b78a7e00141ea80b6817b150400240b7892e0f0440f406b800a01ac57e853f11520012043c3d5076604541d6406b800a127c0358005002a00f405b80bd010e064c2138235138d02f601e846f01ca02dc002806b002a229c01e83d508de10dc5f182a5032602f411a88410e761cbc39e40bd8ed61cbc3b640b780d6001400a80b7046a14fc05b80c107ad02de01e818d084e14fc321803d08de0f741ea83d7078e096c0678b7314720bec3d8406b800a005401e8451093e0024213823500d6021c048cbfd1081021e43f873a80d7))) (q (q (ReplayFast.packedGroup 6 0x63c0b283831306247a00ac0050cbe002418e823b053a005403985d9108500763e3801d005205bc00a802b02ca02ca015c65f008a04d430c85f7005d00a63e380050f0a2ff40b7865f002a0a5c1e48363070618e41df874e803b05bc3bd80c3002b001432f8009063a08ec14e83cb00e617441034001801e000400a863500521f1c00e802b0e2a17cc19f803480570d6c32f8671140a19d432580350b22100427c84b3184500a6007801500a200043b880650ffe197c0158029016501963e3800f02ca00ae32f863500a22f0c09a82b700560482014c009062208ec14e83cb0a02061200ac001001e005401480bd0e2a04243c94029800a00243be87730e061dac00e83610c7619c43ba860d066e270200ac7c70ee2000400787c917fa0d744208165026e1d02000c00f000218d400a801d00522f743ff40298012005400780010c6a0074032865f005200d42f8870a80cb1f5c5f5870c8053090c0048311047606ac1bb8221091a10ca00ec77d0ef61c0c32f8b5b17521db425984bc802b003c00087c700a2197c12182970792050c0c285d90c061a5c20b8b8c80030024007801d005200543e3865f052e000401a85f10e2a1c145ad80e30e0d00d63a78beb0dfd0006121823b03560ddc24685ff04b210cc2ec8001109100563bd87030ed630ec32f806504860052014c00f0f8e03dc190823b0161007600487730fae1c343ea878717d601943a1829f0161005620b84f90e71003e00e8015005200140048631001e1dc45ce800500120f945f6845308321f843558b7b021a11c40354029800a007400a800900521dc45df81810f8e1aac5bd84a508e227c454d809c805300143188ae50622229c00487c704761aac5bd829d092e12a401a8607076210cc03b8cc505fa0f0a00ec01d018a0054014808b000a00241f28bed017e114c05b8a570fc502de002800907ca2fb422984190fc225dc05b879c8117001400483e517da02fc0458a5708a61f8a045c00500120f945f6831301ae05bc09387d909ae0a5c1e18363070e134c04584530655022e500890f13cd00a63b8802901162c5c3e4408b800a18c43a3801d002a10dc32384ab0932284c204874f12ee1e9c02dc2b706cd00a63e3801d0ee200240148a57017500a600a8711000a002412183e5086e191c02d84ab093204bc049844b093600a202dc647086e090c14b824f057213ec0d1824b05d207541228667030a011c24784871452016c59281408053022c003401d810200540148701002a002c014801d000a18c43cc82a90e3d00a6002823b06221f1c14e83a10c6200241f2877d08a61dd409d800700520ad431088aa818b00142e480090a8e18c428f4015800a005400480c5177e1f1a062c0050c621aac5bd847116c1030620484ed01d6001a05dc7d70e2a17c43a740b9800a2ff4318871e8163001414e800904860dbc0d5824504be08f4023883f0076080a056c4c3046602ec19383d9000e21b404b8b68813b1db42f9873c801302742208008813f02ec18284e909d6142a04ec0810f8e002435583fc810318b4002403596f612a412d84970125002600487c880670bac3d38bc3070607743f1871502d60fbc3c981431375002601a8009006613c40028033082a14143e385450c5613fa004c035010200cc23e8009026208ba040c0330a0a1f1a01ac033001208cc2488505047200d4040849d013e02b411983410162027428584810ce902b61b084850811027e1198409048e12141b08341013a0cd412a8591148e28f43394081806600d424882330012193424e84090102121201ac033047214142488233001200d4056849d013e0d7c05c835f111227ec65c808d031e2ca429340b98e26102404782470be60b441c2818f04a9027e3bd840913ea2d6c395876d09da0e0c4748217066500d6002809f07ce0024056877106be00d45f486fe806b00cc24e82eb04721244119822306720fdc01a84e5143a1a5c204857f05e902b60568008813f00cc11c8009086e138c04f80ad076e0274285809d0466217419a84df06c2144a056ca570ee1027e11c849d09220bac260863b14ce102450e83fe806700cc3e4403988f608cc05640338072136401c8009006608cc23d84c3013e0d7c1b0834d0eda1f6415b884303aa1da45b986ee813f08cc50086350ce219d4327859104aa063c65c809f01fa1db2019c0050066036405c878511ae001205cc0330072002400283e701ae0fa41198415098610a439d835f054e19d42c8894304a900ce01987c8815b0a4417740338072002423a84d9086e0c6405683130066191c064890b01b902b600284e3011a105453a80c280731f2400280c1017202b406c870b000a002401c830b055e1d04235854d162e18d4028897f060100e6004815116b6138420b87bf10c600e43e3872b09d20154062878117860e0c4848853000d031600285451789015608b80548073001411981b30522197c1b081f10cea16441fd8251037200e2060c0c501731f24056800901722d6c060870b000a2fac5d487750eda12cc25a82b71786100431a865f100d030606180bd97d61c2a05cc005087e08cc1118009015a0f9c05c831101820d8450687c7053a2f2c16c800705762c5c31a8309183102e611980b90e0a1c0c153835f059219d40c7859104a102e6002823302a22fac61d87750ed6) (ReplayFast.packedGroup 6 0x32b43d38657029a02940d78323188218d402d402b8002003c2508009000600ac17982df05b6063c0d783230e9e18d41c9805c8057002400783a913621d3c49481010f2500a6119829108221fe2010c00f02ba00740018357105e0ebc136827506f5007600480af001e12ec250870a803712bc11984910472137c242885d165213f2006c5d10c7e2822001c00d0005004e04f87c8801b0034282800b001e0034282849f0012179c0d7823b00360074010830d0025008638584a10f260db465a884a803b0034282801b093e0024464841d003a047200dc0090bce08ec0d7800f0e1612840108357125a1644055801a80430004385800f094200342828009119210741cb80db003b21743d140139252072c42e400d80121c2c009800f003a00843e4800d03010086000870b0012004c007801d095e06cc04f87d70e9e0b5457b401d894206bc3e484050037217416f401380021c2c004800f108e128400981330ebe1d02009c0af035e0b7a008c0050bce08ec121837706de06ac149836904f213dc2ff843300ae1792007c0010f550026385800102cd000e04087c6800300040c9801100aa00060008003002613c40028001000600241f2800f0036008412b801c80430004007834f0f250076004849f000a1f5c3a7854f0fc5006e000800300de004a00bc00503861c5c2e3801b002e130431d84730c36117a00bc49f0fc5003e00280010026000c0048017001e179c00e857b02161e14153882d06be0b24248818f06e61234204401d803a00841c1803c8043001418e854500510076002831d02f20bac00483e5051e0f2c0108a1c801f005c007801d06ba00ac048873a8057005c0078967003b00741c687eb0f8e11e423f401d85d61f1c248849d081217444398696801f05e4175831d0f8e003c4fe4017802e030c175831d003a00ac2c58a1c8057001418e80090ee6152c014c17904c50076002831d0ed60bac315828f035607d400e876c8043095c0bd401d85560c740bc82eb08f2010200bc0050ed600243b982eb0ef6005c39c81c30df2006c3ba84c108e6178434b401b8316001200bc1e1053a003c39340138006000400480130e1600ac01780170bce006c010834f003a1d3a010c635001214dc01487d70e9e023c54d898b00421e9a00dc2eb0059005e01580130006000400d87c7093e005c3a7402f80022342015c00100261c2c00182eb005600bc3b8808f153632943c080b50f2500be015800100261c2c00182eb0a6e1df40478a9b006614d2015c0011002004e000800305d6004c015802d81a61ac2015c0090017002c3a04029805a0012009c77100261dc40018165000200dc19087f28043050c0184017801201440f340138f0a2d7c385400f85d6002450e842f092a13e2001c0050002000c2a68017001e2e84468801300420d3c3ff4021800a1b8424f81910a9a078405980210f260df440885330a850086002854d0322070c5298a2303d20d8c1ad80488027021c3e4400f802e000c0008005001e17242a68b18801f003c3b8819112c61f1c370804317f9003e007877106be1f1c496859102f2059400282970dc218ac405801306c610bc4de86da801f0014326862b00421f1c00286e1052e003c3738bfd144e1e12010c1e10ef61b8409380c2803b1df428b87d680370004385801b003a17cc468401d800a000400d870b0012175c01081e10a9a129c3be87ff12ee1b843d3826912d601b4190401b8012175c0f080870ffe1b8414b801b02e61b9c0428387145210bc023807b068600fa00dc0870efa1c2c37081e1011e2a6c4c587a702862684042401780060046004800a801f1b8414b86e704861b841b1838714521a042178070801705b43854003800a0004001862d0f8e127c00589c30e9d002e3b887a901021f1c3a08005052e090c370823b06ee003c005831d0356005c212842f040201340b040038002000c008834f000a00241e940118006004456b801a8007000c3e38741000232fc24f80b90e06203c3b54011800a18ac5728010803700140048bc70ee500463e38741052e090c00086e1001208ec1b78377035617fc217800504be13dc01d88330bc9000e002862d0ee2000400180110f8e127c416835b13862b42008c0030f8e1dc40088741000232fc1ad8001093e006c38a8793011e208a00dc64d06b619c2008c0011059000e00280010f8e1b841218297000605e400d8745047606ac005831d0bfe00441e5401b800a05e406b87c70dc2127c315800907ca11cc00d874f0c9a128c5b08013036a05da00dc005052e090c00483e5047609740d5800b063a17fc20d886f079608041038007086e16240c34003800a1dc400e87c70002002400d87cd0e8a152c001401b800a007400087c70052152c3a08003800a0a5c12186e104760ddc0d585ff084a105c21783f100360acc1018311107e09940ef823f00060132014c6e1093e00243eb870d0e860d7c0478377121a0b2c21780750f0d00763e38001001e1d02008c4f7040d003e3708377085e08ec0d68083145202c2000c001000a00245df40018002229c0078010802b0c1c1284001801e000400a87c7000a0144189800b0cbe016200ac001001e00743b887c7002a00a41ad802b0f26288c3a7402b86b624841fa4029801e00043b8801d0cbe005412182970f92003c1af89210592)) (q (ReplayFast.packedGroup 6 0x1a000c0050006000400480070bce002c0a484af0af60dcc5e640098ec6000a003c00b093e001400180070002002c0078009001a00443ff850500960f942eb801711d900460028003000e09c42a6800101520d5c4d88b990022004c18782af158a18d40c7801880270014092800b000e153431587910a0a1e1c03380210ce1004600282710a9a2e64092871703861d540f6805f00a5003600180010112013c0034009801e002c51a800b0b85001e00180130003000c000800907e602343b88abf0006002c0078009011a0fcc05380970002127c37e8771000a153431582cb054a0b440c787c902ca148c00e80068003002c24f800100060014004808d001e00343b889d9014600443a787a70f2610543de802500f90046001800907e6003c37e808d002100363b887410f92000c11d800907e6003c37e8097014e142c04682cb0c1a19bc1688591031e0962004c00b093e0024007800b001a20b437e87c9000a003c13d862b074e15341d78125001620b413e85c30ce2148c0e18020801b002c007882d0dfa1f2400180050036002c41687c704ce0024248800f08f2170c00a804b02a632e40f989210ce2063c325831706d6113c18382470ba221cc2c7800d042e1e0200dc0050016127441687c70012124400788d10812170c02585d102a607cc490836b0eda07dc3b54015800a06442a68cb902210026005849f0e82005400d80030012001420a87bd0a8a18ac0e3401b8f92000c0028009001e00542a287710b0e1054005882d0e56008c3de40158e820004001800b0f8e124423c823b003600540c7819f03621dc4459886d089e0c1c00f80270f26083c14585d309dd009e4908962803f161c007401d842606f41cd401b8f8e08ec001800b092211e427b879f03910056001800b08f20bbc0d584f7060d002e0058015003a027c00782770dca007a00ac00b003a027c00f800f02ae0d544d880030026002e00a801b003e002c13986e5001d002e00f801b002a002c007802719562a843b980ad0005009e550877c80370054007801b0d16007a00dc7c70ee2083400e40158e820054001801b0009005600f87c7002a003c1aa801d16f61dc4030874102ae08ec1d78ce909c100563e3801f001e055c00a877100c2138420b83770e810056002800300021f1c01c83e500160bfc3be874f0fae08ec12e836f0356096413c8093002a1f8c2378026804b0c545e38302803f060400ec7c90017002c00e801f0056009413d815706b20eba012c00b003a00ac39580030002002c00e802b01520be4012402b80021eac082802986ae283200fc01d0016007c0148359141a000c00f800b003a00a40ab80a902920be45ad8a608053000c004800101521c2439f848b004b1e5c0ce88ca803f000c00e800b0cd2007c04c8a0d00fe000a00fc0090006000405487090e7e122c05089590f2d00760018005001602a400e800f003e055c1ac8b5b140224840c18bb701120be41b58780803f0014315854d058619a40828357126626145db814b0a3e148c1d581c300a61b2c4c082ad0e3d0076001800b002702a43a0800500061f1c04a82050636219c273400b80060014005862b0a8a004c1f9800f02ae0d641d786750bd2147a009c005001615143158013001e1dc40ac86d5194e33640a5851f13a6148c29285c90386256a009c003000a002c00987710216006e20a8bbe8027002c00787710026055c517878f0bd61382009c005177e000c119842108f6274c37784990e7a1d8425580c08017000c000800b07e6023433480130ede30144fd401386b200464fd87708017002c0088001000a15343d5877104e20092008c0050c56002c2a6800f0022055c1ac839f02a628bc26e83ab02560bdc1434011800a002c009862b0a9a004400f8a310a3e148c22b8b43038204a4029401180161f1c00781e10036078c00887be80370014000800300720f943ba8bed086e11bc0088079063e113c18c83890ec20654003400b801e006c005877106ae19c4372860d12c608b4517400b801e006c00580030012001431587c701361ef42a581c7000a152c315835716ce1d5428f806300a5006e007801b06b2055c1ef83af09c201a4124816309b9006e00587c700221efc0098741002b00142a5824304760a4c1f58417103218da009c0030f8e00e43de4011800a000c01c83e5048618ec21b846f063221bc24c844f000e0c1c2e8863f0429002e00087c70cd21a74005801106ae2802008c7c700221d02005c0010ede1cfc3d480108013035c001c70b0006004c51a4003801e00540058355029e26c43a0800500260054007814f00160d544db87c70a0a000c02588790f7a327c1b183af04d600240d78351047610b421289f5081211dc34a869705c2171c2c881470c6e1e22005c0130012006c04f800b0fae007458f874e803b0014004809f0026006c005800307ca095c3f184af001e00540a783510f261a8c00e400b8026002400d800b000a003c00a862b0026000c004801b193e0d8c1f28257095e0d4410588ce803b1e9c3c984d51735005641680138e160074004800f00261a2c4da87c70e8206bc11d842d00522dec24b80148053003c00e88470f91004e00e800f108e004c004401d803a1c2a010c0050c9e0eac4ad401d8002007400480af001e000c0ae8181004200ac3eb80290ffe) (ReplayFast.packedGroup 0 0xb093e003c3e480010052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471843 : (runProg 6 (evenMask 217) (s2471843,get4 s2471843 0) p2471843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h33 h44 h58 h64 h94 h110 h122 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u46 := (R u110 Z2329 110)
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
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u42 := (R (R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u46 46) u58 58) u170 170)
  have u106 := (R (R u33 Z4085 33) u42 42)
  have good : Claims4 f s2471843 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4164,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1018,Z1870,Z2908⟩,⟨(R u65 Z422 65),Z1206,(R u110 (R u101 Z2307 101) 110),(R (R Z3233 u64 64) u191 191)⟩,⟨Z631,Z1389,(R Z2537 u97 97),Z3941⟩,⟨(R u65 Z847 65),Z1582,(R u101 Z2732 101),Z4034⟩⟩,⟨⟨Z161,(R Z1073 u69 69),(R (R Z2035 u38 38) u39 39),(R u121 Z2943 121)⟩,⟨Z478,Z1228,(R u110 (R u106 Z2368 106) 110),Z3294⟩,⟨(R u110 Z693 110),(R Z1444 u124 124),(R (R Z2616 u49 49) u179 179),Z3964⟩,⟨Z895,Z1604,Z2783,Z4059⟩⟩,⟨⟨Z247,(R Z1126 u94 94),(R u121 Z2109 121),(R u121 Z3038 121)⟩,⟨Z522,Z1282,Z2414,Z3373⟩,⟨Z754,Z1503,Z2650,(R u33 Z3985 33)⟩,⟨Z924,Z1652,Z2802,(R u33 Z4089 33)⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1171 71),Z2218,(R u121 Z3144 121)⟩,⟨Z573,(R (R Z1340 u94 94) u122 122),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3550⟩,⟨Z780,Z1520,(R u60 Z2667 60),Z4011⟩,⟨Z970,Z1799,(R Z2855 u103 103),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1022,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2919 57)⟩,⟨(R u65 Z431 65),Z1213,(R u101 Z2316 101),Z3240⟩,⟨Z644,Z1393,(R (R (R Z2563 u49 49) u58 58) u178 178),Z3945⟩,⟨(R u65 Z854 65),Z1586,(R u101 Z2740 101),Z4042⟩⟩,⟨⟨Z179,Z1087,Z2054,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u106 Z482 106),(R u57 Z1242 57),(R u110 (R u106 Z2372 106) 110),Z3304⟩,⟨(R u7 Z723 7),(R Z1469 u157 157),Z2633,Z3972⟩,⟨Z902,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2790,Z4064⟩⟩,⟨⟨Z290,(R u7 Z1137 7),(R u110 (R u106 Z2154 106) 110),(R Z3050 u124 124)⟩,⟨Z529,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2424,Z3385⟩,⟨Z765,Z1507,Z2654,Z3993⟩,⟨(R (R Z943 u3 3) u17 17),(R Z1656 u94 94),Z2811,(R u33 Z4099 33)⟩⟩,⟨⟨(R u7 Z344 7),Z1177,Z2222,Z3158⟩,⟨Z579,Z1358,Z2470,Z3694⟩,⟨Z791,Z1558,Z2679,Z4016⟩,⟨(R (R Z992 u28 28) u148 148),Z1818,Z2863,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1051,(R u110 (R u101 Z1936 101) 110),(R u121 Z2935 121)⟩,⟨(R (R (R Z464 u2 2) u9 9) u42 42),Z1220,(R u110 (R u106 Z2356 106) 110),Z3258⟩,⟨Z653,Z1425,Z2586,Z3954⟩,⟨Z875,Z1591,Z2753,Z4046⟩⟩,⟨⟨Z184,(R Z1097 u150 150),(R Z2058 u103 103),(R u57 Z3010 57)⟩,⟨(R u106 Z486 106),(R u121 Z1268 121),(R u110 Z2379 110),(R Z3311 u124 124)⟩,⟨(R u71 Z739 71),(R Z1494 u94 94),Z2642,Z3976⟩,⟨Z906,Z1637,Z2794,Z4072⟩⟩,⟨⟨(R Z298 u69 69),(R u7 Z1148 7),Z2170,(R u57 Z3118 57)⟩,⟨(R Z540 u67 67),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2432 u103 103),Z3427⟩,⟨Z771,Z1512,(R u60 Z2658 60),Z3998⟩,⟨Z950,Z1750,Z2834,Z4108⟩⟩,⟨⟨(R u71 Z366 71),Z1193,Z2254,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z594,(R (R Z1365 u28 28) u155 155),(R u110 Z2477 110),Z3823⟩,⟨Z798,Z1564,Z2686,(R u33 Z4020 33)⟩,⟨Z999,(R (R (R Z1844 u34 34) u44 44) u164 164),(R (R Z2884 u64 64) u184 184),Z4153⟩⟩⟩,⟨⟨⟨Z87,Z1060,Z2028,(R u121 Z2939 121)⟩,⟨Z472,Z1224,(R u110 (R u106 Z2362 106) 110),Z3262⟩,⟨(R (R Z678 u46 46) u142 142),Z1432,(R Z2592 u122 122),Z3960⟩,⟨(R (R Z887 u2 2) u17 17),Z1597,Z2771,(R u33 Z4051 33)⟩⟩,⟨⟨(R Z188 u67 67),Z1121,(R u121 (R u106 Z2096 106) 121),(R u57 Z3014 57)⟩,⟨Z503,(R u121 Z1276 121),Z2392,Z3352⟩,⟨(R u71 Z746 71),(R Z1498 u94 94),Z2646,Z3981⟩,⟨Z910,Z1642,Z2798,Z4077⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1163 71),(R (R (R Z2195 u35 35) u44 44) u171 171),(R u121 Z3137 121)⟩,⟨Z557,(R (R Z1336 u94 94) u122 122),Z2444,Z3501⟩,⟨Z775,Z1516,(R u60 Z2662 60),Z4002⟩,⟨Z961,Z1754,Z2841,Z4113⟩⟩,⟨⟨(R u71 Z370 71),Z1199,(R u106 Z2262 106),(R (R Z3206 u94 94) u122 122)⟩,⟨Z598,Z1381,(R u121 Z2523 121),Z3867⟩,⟨Z803,Z1577,(R Z2697 u124 124),Z4029⟩,⟨Z1004,Z1866,Z2902,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4167,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R u101 Z1891 101),Z2909⟩,⟨(R u65 Z424 65),Z1209,(R u110 (R u101 Z2310 101) 110),(R (R Z3234 u64 64) u191 191)⟩,⟨Z635,Z1390,Z2541,Z3942⟩,⟨(R u65 Z849 65),Z1583,(R u101 Z2734 101),Z4035⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),(R Z1075 u69 69),Z2049,(R u121 Z2944 121)⟩,⟨(R u106 Z479 106),Z1229,(R u110 Z2369 110),Z3298⟩,⟨(R Z699 u94 94),(R Z1445 u124 124),(R (R (R Z2618 u35 35) u49 49) u179 179),Z3965⟩,⟨Z897,Z1605,Z2784,Z4060⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u38 38),(R Z1127 u94 94),(R u110 (R u106 Z2144 106) 110),(R u121 Z3039 121)⟩,⟨Z523,Z1288,Z2415,Z3376⟩,⟨Z758,Z1504,Z2651,Z3987⟩,⟨Z926,(R Z1653 u94 94),Z2803,(R u33 Z4091 33)⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1172 71),Z2219,(R u121 Z3149 121)⟩,⟨Z574,Z1341,(R u110 Z2462 110),Z3559⟩,⟨Z785,Z1553,Z2674,Z4012⟩,⟨Z971,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2856 u103 103),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1023,(R u101 Z1932 101),(R u57 Z2922 57)⟩,⟨Z436,Z1215,(R u101 Z2317 101),Z3245⟩,⟨(R Z647 u69 69),Z1421,(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R u33 Z3946 33)⟩,⟨(R u65 Z856 65),Z1588,(R u101 Z2742 101),Z4043⟩⟩,⟨⟨Z181,Z1088,Z2055,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z483,(R u57 Z1248 57),(R u110 (R u106 Z2373 106) 110),Z3305⟩,⟨(R u7 Z725 7),(R Z1470 u157 157),Z2636,Z3973⟩,⟨Z903,(R (R Z1630 u64 64) u160 160),Z2791,(R u33 Z4065 33)⟩⟩,⟨⟨Z293,(R u7 Z1139 7),(R u110 (R u106 Z2156 106) 110),Z3105⟩,⟨Z531,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2427,Z3386⟩,⟨Z768,Z1509,(R u60 Z2655 60),Z3994⟩,⟨Z945,Z1657,Z2813,(R u33 Z4101 33)⟩⟩,⟨⟨(R u71 Z361 71),Z1182,(R u106 Z2250 106),Z3167⟩,⟨Z582,(R (R Z1362 u28 28) u155 155),(R u110 Z2472 110),Z3754⟩,⟨Z794,Z1559,Z2680,Z4017⟩,⟨(R (R Z994 u28 28) u148 148),(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),Z2875,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1054,(R u110 (R u101 Z1939 101) 110),(R u121 Z2936 121)⟩,⟨Z467,Z1221,(R u110 Z2358 110),Z3259⟩,⟨Z664,Z1426,(R Z2588 u122 122),Z3956⟩,⟨Z877,Z1592,Z2764,Z4048⟩⟩,⟨⟨Z185,Z1105,(R Z2059 u103 103),(R u57 Z3011 57)⟩,⟨Z487,(R u121 Z1270 121),Z2382,(R Z3313 u124 124)⟩,⟨(R u71 Z740 71),(R Z1495 u94 94),Z2643,Z3978⟩,⟨Z907,Z1638,Z2795,Z4073⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1149 7),(R (R (R (R Z2191 u35 35) u41 41) u44 44) u171 171),(R (R Z3129 u45 45) u53 53)⟩,⟨(R Z541 u67 67),Z1316,(R Z2433 u103 103),Z3469⟩,⟨Z772,Z1513,Z2659,Z3999⟩,⟨Z952,Z1751,Z2836,Z4109⟩⟩,⟨⟨(R u71 Z367 71),Z1195,Z2256,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z595,(R (R Z1366 u28 28) u155 155),Z2486,Z3824⟩,⟨Z800,Z1565,Z2689,Z4022⟩,⟨Z1000,Z1848,(R (R Z2885 u64 64) u184 184),Z4154⟩⟩⟩,⟨⟨⟨Z141,Z1064,Z2029,(R u121 Z2940 121)⟩,⟨(R u106 Z473 106),Z1225,(R u110 Z2365 110),Z3263⟩,⟨Z680,Z1434,(R Z2593 u122 122),Z3961⟩,⟨Z891,Z1598,(R (R Z2776 u38 38) u53 53),Z4053⟩⟩,⟨⟨(R Z189 u67 67),(R Z1123 u94 94),(R u121 (R u106 Z2100 106) 121),(R u57 Z3015 57)⟩,⟨Z512,(R u121 Z1277 121),(R (R Z2408 u39 39) u45 45),Z3353⟩,⟨(R u71 Z748 71),Z1499,Z2647,Z3982⟩,⟨Z911,Z1649,Z2799,Z4078⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1165 71),Z2201,(R u121 Z3138 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1337 u94 94) u122 122),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3505⟩,⟨Z776,Z1517,(R u60 Z2664 60),(R u33 Z4003 33)⟩,⟨(R Z964 u67 67),(R u106 Z1755 106),Z2843,Z4140⟩⟩,⟨⟨Z386,Z1200,(R u106 Z2264 106),Z3211⟩,⟨Z599,Z1384,(R u121 Z2525 121),Z3868⟩,⟨Z804,Z1579,(R Z2698 u124 124),Z4030⟩,⟨Z1009,Z1867,Z2904,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1020,(R u101 Z1892 101),Z2910⟩,⟨(R u65 Z427 65),Z1210,(R u110 (R u101 Z2311 101) 110),(R (R Z3235 u64 64) u191 191)⟩,⟨Z637,Z1391,Z2554,Z3943⟩,⟨(R u65 Z851 65),Z1584,(R u101 Z2736 101),(R u33 Z4036 33)⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),Z1076,Z2051,(R (R u121 Z2945 121) u122 122)⟩,⟨Z480,Z1235,(R u110 Z2370 110),Z3299⟩,⟨(R u7 Z713 7),Z1447,(R (R Z2619 u35 35) u179 179),(R u33 Z3966 33)⟩,⟨Z899,Z1606,Z2786,Z4061⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),(R Z1128 u94 94),(R u110 (R u106 Z2148 106) 110),(R u121 Z3040 121)⟩,⟨Z525,Z1305,Z2418,Z3382⟩,⟨Z759,Z1505,(R u60 Z2652 60),Z3991⟩,⟨Z935,(R Z1654 u94 94),Z2805,(R u33 Z4093 33)⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1174 71),Z2220,(R u121 Z3150 121)⟩,⟨Z575,Z1353,(R u110 Z2463 110),Z3610⟩,⟨Z787,Z1554,Z2676,Z4013⟩,⟨Z973,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2858 u103 103),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1049 u5 5) u17 17) u53 53),(R u110 (R u101 Z1933 101) 110),(R u57 Z2925 57)⟩,⟨Z440,Z1217,(R u101 Z2320 101),Z3253⟩,⟨(R Z651 u69 69),Z1422,(R (R (R (R Z2566 u34 34) u49 49) u58 58) u178 178),Z3948⟩,⟨Z859,Z1589,(R u101 Z2745 101),Z4044⟩⟩,⟨⟨Z182,Z1089,Z2056,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u106 Z484 106),(R (R Z1256 u9 9) u17 17),(R u110 (R u106 Z2374 106) 110),Z3306⟩,⟨(R u71 Z733 71),(R Z1473 u157 157),Z2639,Z3974⟩,⟨Z904,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2792,Z4067⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1143 7),(R u110 (R u106 Z2161 106) 110),(R u57 Z3106 57)⟩,⟨Z535,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2429 u103 103),Z3388⟩,⟨Z769,Z1510,(R u60 Z2656 60),Z3995⟩,⟨Z947,(R Z1658 u94 94),(R (R Z2830 u39 39) u53 53),Z4106⟩⟩,⟨⟨(R u71 Z362 71),Z1184,(R u106 Z2251 106),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z592,(R (R Z1363 u28 28) u155 155),(R u110 Z2473 110),Z3756⟩,⟨Z795,Z1560,Z2683,Z4018⟩,⟨(R (R Z995 u28 28) u148 148),(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),(R (R Z2880 u64 64) u184 184),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1056,(R u110 (R u101 Z1940 101) 110),(R u121 Z2937 121)⟩,⟨Z469,Z1222,(R u110 Z2359 110),Z3260⟩,⟨(R (R Z675 u46 46) u142 142),Z1428,(R Z2589 u122 122),Z3958⟩,⟨Z879,Z1594,Z2766,Z4049⟩⟩,⟨⟨Z186,Z1109,(R Z2061 u103 103),(R u57 Z3012 57)⟩,⟨Z493,(R u121 Z1271 121),Z2388,(R Z3315 u124 124)⟩,⟨(R u71 Z742 71),(R Z1496 u94 94),Z2644,Z3979⟩,⟨Z908,Z1639,Z2796,Z4074⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1158 71),(R (R (R Z2193 u41 41) u44 44) u171 171),(R u121 Z3132 121)⟩,⟨(R Z545 u67 67),Z1317,(R Z2434 u103 103),Z3489⟩,⟨Z773,Z1514,Z2660,Z4000⟩,⟨Z954,(R u106 Z1752 106),Z2837,Z4110⟩⟩,⟨⟨(R u71 Z368 71),Z1196,Z2258,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z596,(R Z1367 u155 155),(R u121 Z2516 121),Z3854⟩,⟨Z801,Z1566,Z2692,Z4026⟩,⟨Z1001,Z1856,Z2889,Z4156⟩⟩⟩,⟨⟨⟨Z158,(R Z1070 u69 69),Z2031,(R u121 Z2941 121)⟩,⟨(R u106 Z476 106),Z1226,(R u110 (R u106 Z2366 106) 110),Z3292⟩,⟨(R u110 Z682 110),Z1437,Z2594,Z3962⟩,⟨Z892,Z1600,Z2780,Z4057⟩⟩,⟨⟨(R Z190 u67 67),(R Z1124 u94 94),(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨(R (R Z519 u3 3) u9 9),(R u121 Z1279 121),Z2409,Z3357⟩,⟨(R u71 Z749 71),Z1501,Z2648,Z3983⟩,⟨Z917,Z1650,Z2800,(R u33 Z4079 33)⟩⟩,⟨⟨Z334,(R u71 Z1167 71),Z2203,(R u121 Z3142 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1338 u122 122),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3519⟩,⟨Z777,Z1518,(R u60 Z2665 60),Z4005⟩,⟨(R Z966 u67 67),(R u106 Z1758 106),Z2847,Z4141⟩⟩,⟨⟨(R u65 Z415 65),Z1202,Z2267,Z3231⟩,⟨Z626,Z1385,(R u121 Z2529 121),Z3939⟩,⟨(R u65 Z840 65),Z1580,(R Z2699 u124 124),Z4032⟩,⟨Z1012,Z1868,Z2906,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1021,(R u101 Z1901 101),Z2911⟩,⟨(R u65 Z430 65),Z1212,(R u101 Z2313 101),(R (R Z3236 u64 64) u191 191)⟩,⟨Z638,Z1392,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z3944⟩,⟨(R u65 Z853 65),Z1585,(R u101 Z2738 101),Z4038⟩⟩,⟨⟨Z178,Z1080,Z2053,Z2999⟩,⟨(R u106 Z481 106),(R u57 Z1239 57),(R u110 Z2371 110),Z3300⟩,⟨(R u7 Z722 7),Z1463,Z2632,Z3968⟩,⟨Z901,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2788,Z4063⟩⟩,⟨⟨Z287,(R u7 Z1135 7),(R u110 (R u106 Z2150 106) 110),(R u121 Z3041 121)⟩,⟨Z526,(R (R Z1309 u28 28) u154 154),Z2420,Z3384⟩,⟨Z764,Z1506,Z2653,Z3992⟩,⟨(R (R Z938 u3 3) u17 17),(R Z1655 u94 94),Z2806,(R u33 Z4095 33)⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z1175 71),Z2221,Z3155⟩,⟨Z577,Z1355,(R u110 Z2465 110),Z3689⟩,⟨Z790,Z1557,Z2677,Z4015⟩,⟨(R (R Z991 u28 28) u148 148),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2859,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1050,(R u101 Z1934 101),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185)⟩,⟨Z452,Z1219,(R u101 Z2322 101),Z3257⟩,⟨Z652,Z1423,(R (R (R Z2567 u34 34) u58 58) u178 178),Z3952⟩,⟨Z864,Z1590,Z2748,Z4045⟩⟩,⟨⟨Z183,Z1091,Z2057,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u106 Z485 106),(R u121 Z1265 121),(R u110 Z2375 110),Z3310⟩,⟨(R u71 Z736 71),Z1489,Z2641,Z3975⟩,⟨Z905,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2793,Z4071⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1146 7),(R (R u106 Z2167 106) u122 122),(R u57 Z3112 57)⟩,⟨Z538,(R (R Z1313 u58 58) u154 154),(R Z2430 u103 103),Z3417⟩,⟨Z770,Z1511,Z2657,Z3997⟩,⟨Z948,(R u106 Z1749 106),Z2833,Z4107⟩⟩,⟨⟨(R u71 Z365 71),Z1191,(R u106 Z2253 106),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z593,(R (R Z1364 u28 28) u155 155),(R u110 Z2475 110),Z3811⟩,⟨Z796,Z1563,Z2685,Z4019⟩,⟨(R (R Z996 u28 28) u148 148),(R (R (R Z1843 u35 35) u44 44) u164 164),(R (R Z2881 u64 64) u184 184),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1058,Z2011,(R u121 Z2938 121)⟩,⟨(R u106 Z470 106),Z1223,(R u110 (R u106 Z2361 106) 110),Z3261⟩,⟨(R (R Z676 u46 46) u142 142),Z1431,(R Z2591 u122 122),Z3959⟩,⟨Z882,Z1595,Z2768,Z4050⟩⟩,⟨⟨Z187,Z1115,(R u121 (R u106 Z2093 106) 121),(R u57 Z3013 57)⟩,⟨Z499,(R u121 Z1274 121),Z2389,(R Z3316 u124 124)⟩,⟨(R u71 Z745 71),(R Z1497 u94 94),Z2645,Z3980⟩,⟨Z909,Z1641,Z2797,Z4075⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1161 71),(R (R (R (R Z2194 u35 35) u41 41) u44 44) u171 171),(R u121 Z3136 121)⟩,⟨Z546,Z1328,Z2435,Z3495⟩,⟨Z774,Z1515,(R u60 Z2661 60),Z4001⟩,⟨Z958,(R u106 Z1753 106),Z2839,Z4112⟩⟩,⟨⟨(R u71 Z369 71),Z1197,(R u106 Z2260 106),(R u110 Z3198 110)⟩,⟨Z597,Z1378,(R u121 Z2519 121),Z3866⟩,⟨Z802,Z1571,(R Z2694 u124 124),Z4028⟩,⟨Z1002,Z1865,Z2892,Z4157⟩⟩⟩,⟨⟨⟨Z160,(R Z1072 u69 69),(R (R Z2034 u38 38) u39 39),(R u121 Z2942 121)⟩,⟨Z477,Z1227,(R u110 (R u106 Z2367 106) 110),Z3293⟩,⟨(R u110 Z685 110),(R Z1442 u124 124),(R (R (R Z2615 u35 35) u49 49) u179 179),Z3963⟩,⟨Z894,Z1603,Z2781,Z4058⟩⟩,⟨⟨(R Z191 u67 67),Z1125,(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨Z520,(R u121 Z1280 121),Z2411,Z3372⟩,⟨(R u71 Z751 71),Z1502,(R u60 Z2649 60),Z3984⟩,⟨Z922,Z1651,Z2801,(R u33 Z4087 33)⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1169 71),Z2217,(R u121 Z3143 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1339 u94 94) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩,⟨Z778,Z1519,Z2666,Z4009⟩,⟨(R Z969 u67 67),(R Z1761 u97 97),Z2850,Z4142⟩⟩,⟨⟨(R u65 Z418 65),Z1205,(R u110 (R u101 Z2304 101) 110),(R (R Z3232 u64 64) u191 191)⟩,⟨Z628,Z1388,(R u121 Z2532 121),Z3940⟩,⟨(R u65 Z843 65),Z1581,(R u101 Z2729 101),Z4033⟩,⟨Z1017,Z1869,Z2907,Z4163⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471843 ok2471843)
