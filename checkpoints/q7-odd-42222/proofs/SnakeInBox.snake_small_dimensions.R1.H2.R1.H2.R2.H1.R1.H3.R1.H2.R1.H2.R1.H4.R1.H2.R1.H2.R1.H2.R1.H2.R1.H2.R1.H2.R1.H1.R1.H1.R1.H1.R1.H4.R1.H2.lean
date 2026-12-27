import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17047486560) (lf 286725) (lf 286725)) (lf 1384489) (lf 5839167571) (lf 3440993)) (node (lf 1695903) (lf 97318390276241) (lf 121510330736797) (lf 102264782405656)) (node (lf 1261025489527685140) (lf 3959791645) (lf 131407076245678) (lf 123156845821996)) (node (lf 87045020344130017658339344) (lf 117111747289221) (lf 3260687) (lf 136352327729216))) (node (node (lf 4630814725) (lf 95669055742114) (lf 118761685827734) (lf 3506553)) (node (lf 7674638256168252833928) (lf 11437512784544503578662) (lf 123709823844560) (lf 92369446043676)) (node (lf 10404368998033204142098) (lf 34638576148527) (lf 2040021) (lf 117659824472116)) (node (lf 123708011454617) (lf 119310502125765) (lf 3309867) (lf 16912449603))) (node (node (lf 1122313) (lf 1062946280693858444) (lf 136904298930377) (lf 12080021511)) (node (lf 46732801122309) (lf 136902151184567) (lf 7584145509) (lf 136349911810076)) (node (lf 88521223397517) (lf 140200551866527) (lf 25233924214) (lf 117659958689846)) (node (lf 99517145063587) (lf 1794243) (lf 3440961) (lf 14362992726))) (node (node (lf 95117487743109) (lf 8781505959783715651750) (lf 53332555767837) (lf 15033491552)) (node (lf 30238650343447) (lf 9150449853405433495704) (lf 7583899689) (lf 126455112319016)) (node (lf 6375596055) (lf 869299194036617376) (lf 17114710206) (lf 126456320278586)) (node (lf 56628540153895) (lf 663631) (lf 3391829) (lf 14227996756)))) (node (node (node (node (lf 1335429) (lf 138553766936676) (lf 1335429) (lf 1335429)) (lf 101716168335497) (lf 1531274456545771588) (lf 3391845)) (node (lf 3288473609) (lf 3691421747) (lf 9298167940976811344028) (lf 109961363914776)) (node (lf 119307280507029) (lf 4362510365) (lf 62129722499121) (lf 136350985551916)) (node (lf 123705863954589) (lf 8412670172895966150788) (lf 3326229) (lf 1597519))) (node (node (lf 11074183301) (lf 7315267629) (lf 119311441764553) (lf 3375485)) (node (lf 82814444134824463330082835) (lf 93696104730988573316399126) (lf 6778806307) (lf 102265050841116)) (node (lf 102814874558611) (lf 106115691405487) (lf 2072757) (lf 12080513076)) (node (lf 2886000675) (lf 936859236700815496) (lf 3391797) (lf 13422420040))) (node (node (lf 79791760605864921497911300) (lf 4228243495) (lf 9150593986187843240136) (lf 12483354682)) (node (lf 99516339626131) (lf 106115288703145) (lf 7584145481) (lf 98967321215016)) (node (lf 121506572230797) (lf 9371810785588751483038) (lf 8389615707) (lf 12214730806)) (node (lf 99517413531813) (lf 6241787981) (lf 3178821) (lf 15302516836))) (node (node (lf 95118293049477) (lf 62126769446959) (lf 123709890978005) (lf 1106032)) (node (lf 100615582834835) (lf 104466155389082) (lf 68727060930667) (lf 17047027752)) (node (lf 12819112095) (lf 680003) (lf 3350935) (lf 17047175226)) (node (lf 100616656707747) (lf 1695943) (lf 3359063) (lf 123159664394326)))) (node (node (node (node (lf 1335443) (lf 138553901154406) (lf 1335443) (lf 1335443)) (lf 828755251310133384) (lf 1761367) (lf 3457393)) (node (lf 10805715085) (lf 3691405331) (lf 12913148743045081579550) (lf 117657945423896)) (node (lf 119309428007061) (lf 8389140509) (lf 974899) (lf 102266661453876)) (node (lf 88521223381137) (lf 98531217821735768159698950) (lf 3490073) (lf 14362001475))) (node (node (lf 73735) (lf 95119232770189) (lf 123709622509721) (lf 3506557)) (node (lf 84672462880915) (lf 101167352037526) (lf 13134568224772871192612) (lf 109961632350236)) (node (lf 120409073868947) (lf 106115691372703) (lf 1135043460841767092) (lf 102266795671606)) (node (lf 93469629776035) (lf 647245) (lf 3408183) (lf 125357748158536))) (node (node (lf 92919001325701) (lf 12819243183) (lf 14832853147) (lf 13422878792)) (node (lf 117108525703317) (lf 106115288604825) (lf 8121098341) (lf 13087604776)) (node (lf 720662262378037388) (lf 4362592289) (lf 8389501021) (lf 105565599039546)) (node (lf 125906229469349) (lf 15906513101) (lf 3424585) (lf 16644694136))) (node (node (lf 647199) (lf 62126769446953) (lf 121510733455517) (lf 16912539772)) (node (lf 100615985488019) (lf 12550750362) (lf 68726792429645) (lf 105564659515436)) (node (lf 1318945) (lf 46734412161093) (lf 3547567) (lf 12885549120)) (node (lf 127005875314855) (lf 62128917192777) (lf 3539287) (lf 136353804124246)))) (node (node (node (node (lf 1089541) (lf 2080880) (lf 1089541) (lf 1089541)) (lf 96218878664867) (lf 12618104422856248573974) (lf 3408249)) (node (lf 11879456905) (lf 12416622741) (lf 1585320401457348688) (lf 10201464856)) (node (lf 7969822186296669536392) (lf 8388976669) (lf 811059) (lf 109963242962996)) (node (lf 123705863938193) (lf 8486466157489704943750) (lf 3244321) (lf 15436636262))) (node (node (lf 1122439) (lf 792728653582860428) (lf 136904298930389) (lf 10470088732)) (node (lf 46731190542357) (lf 101717107974313) (lf 15973802182) (lf 123155772080156)) (node (lf 2214830101) (lf 105015911309487) (lf 7986798679) (lf 109963377180726)) (node (lf 29139809902597) (lf 1695949) (lf 3277119) (lf 17047289928))) (node (node (lf 110511187435657) (lf 16040452267) (lf 68725987057755) (lf 14228185172)) (node (lf 7822230218758660702340) (lf 7084382990303170461848) (lf 8120999977) (lf 116559507521576)) (node (lf 990879889489035404) (lf 869299194036617376) (lf 2089198) (lf 116560715481146)) (node (lf 8412526040113556504708) (lf 13758931085) (lf 3342667) (lf 2080975))) (node (node (lf 1433745) (lf 97318524526761) (lf 139103322218701) (lf 92369177608216)) (node (lf 7895918115861830975622) (lf 8389140539) (lf 130307430383788) (lf 11543371820)) (node (lf 35736342700049) (lf 97926681079912863791333380) (lf 3326217) (lf 123158187999296)) (node (lf 6715398561535624495238) (lf 123709085556881) (lf 3277151) (lf 126458870415456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126459138850916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 6107603027) (lf 3490145)) (node (lf 927837191354318982) (lf 106114751766673) (lf 139103053717661) (lf 105563317338136)) (node (lf 1261021641035644936) (lf 8389091373) (lf 139654017433774) (lf 125355869110316)) (node (lf 87046201075363972919820304) (lf 125907840311429) (lf 3293455) (lf 138551351017536))) (node (node (lf 10000343173) (lf 102266259726498) (lf 118761685827734) (lf 3539321)) (node (lf 1204243) (lf 11437512784544503578646) (lf 123709823844512) (lf 94568469331996)) (node (lf 87421711769747) (lf 34638576148511) (lf 2039989) (lf 123157382692916)) (node (lf 123708011454609) (lf 110514274869385) (lf 3178801) (lf 16913031292))) (node (node (lf 22541666164741) (lf 1433647) (lf 123709622395033) (lf 12080701492)) (node (lf 83417800140907063963435012) (lf 101717107875993) (lf 8121016421) (lf 138548935098396)) (node (lf 121506840682651) (lf 140200551833775) (lf 16711884985) (lf 123157516910646)) (node (lf 125905424130211) (lf 119860593524930) (lf 3506497) (lf 15033172047))) (node (node (lf 95118293082253) (lf 1450033) (lf 68725987057693) (lf 15301640199)) (node (lf 47832447000599) (lf 1531963) (lf 8120770601) (lf 11275206696)) (node (lf 6375858207) (lf 106115221553312) (lf 3195139) (lf 12483166266)) (node (lf 30239724199971) (lf 647239) (lf 3424597) (lf 136353669906516)))) (node (node (node (node (lf 1597573) (lf 17047519332) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 1531274456545771540) (lf 3359083)) (node (lf 5435957257) (lf 3959857203) (lf 9298154428528259072156) (lf 10201194520)) (node (lf 119307817394327) (lf 8389140533) (lf 13577312605488510795824) (lf 138550008840236)) (node (lf 106113677910169) (lf 1630279) (lf 3375385) (lf 1695939))) (node (node (lf 13221666949) (lf 97318390292645) (lf 119311441764505) (lf 3391869)) (node (lf 10134659219) (lf 855785096552431766) (lf 1876069) (lf 105563585773596)) (node (lf 120407060603027) (lf 106115691405471) (lf 1876181) (lf 136351522422836)) (node (lf 11208532131) (lf 972888033719779464) (lf 3506485) (lf 13893173320))) (node (node (lf 84122371432581) (lf 7449600047) (lf 9150593986187843240088) (lf 12885426183)) (node (lf 117108525670547) (lf 106115288703129) (lf 7584145449) (lf 100066832859176)) (node (lf 88521223348365) (lf 9371810785588483047582) (lf 8389615675) (lf 136351656640566)) (node (lf 95119098552453) (lf 6241755205) (lf 3195205) (lf 917583))) (node (node (lf 112711552966797) (lf 35737416605737) (lf 139103322218715) (lf 16643981319)) (node (lf 118207768879251) (lf 12752216234) (lf 68727060930661) (lf 98967589650476)) (node (lf 10671579287) (lf 1614019) (lf 3416479) (lf 12885450816)) (node (lf 127004935774371) (lf 1958095) (lf 3408215) (lf 125358687682646)))) (node (node (node (node (lf 1597587) (lf 17047535718) (lf 1597587) (lf 1597587)) (lf 828759099802173576) (lf 12618104422856248672326) (lf 3482023)) (node (lf 11879456909) (lf 1482805) (lf 1843297) (lf 123155503644696)) (node (lf 6789122479188201341064) (lf 3557138461) (lf 1007699) (lf 105565196386356)) (node (lf 106113677893785) (lf 127008023060679) (lf 3522841) (lf 14362894422))) (node (node (lf 188423) (lf 130303739125925) (lf 136903762043081) (lf 3539325)) (node (lf 1220629) (lf 855785096552431766) (lf 129757741613220) (lf 10469629980)) (node (lf 981871590655615122) (lf 140200686117047) (lf 8121147495) (lf 105565330604086)) (node (lf 1351717) (lf 745551) (lf 3506487) (lf 13422690376))) (node (node (lf 110511187370117) (lf 16040468655) (lf 14765744282) (lf 1105999)) (node (lf 99516071190661) (lf 136902151184553) (lf 7584129097) (lf 109962437656616)) (node (lf 990879889489084564) (lf 1441187619047604256) (lf 1711436586065690716) (lf 13087752250)) (node (lf 125905424130181) (lf 14027432077) (lf 3162443) (lf 16912449615))) (node (node (lf 647215) (lf 62126769446929) (lf 139103053766813) (lf 2080775)) (node (lf 118209782145171) (lf 4362559541) (lf 130307497500845) (lf 11543273516)) (node (lf 53330676293663) (lf 55531042054213) (lf 3178761) (lf 13893107776)) (node (lf 127005338427555) (lf 62128917192721) (lf 3162463) (lf 138552827412566)))) (node (node (node (node (lf 2483101701) (lf 138555109113976) (lf 2483101701) (lf 2483101701)) (lf 102816082665643) (lf 119311441649815) (lf 3424633)) (node (lf 11879587985) (lf 101167217803412) (lf 1585320401457348640) (lf 136349643374616)) (node (lf 7969822190145161576584) (lf 1564735) (lf 679987) (lf 12080242740)) (node (lf 123708011454621) (lf 1646665) (lf 3277089) (lf 917571))) (node (node (lf 1237127) (lf 1062946280693907620) (lf 123709622493337) (lf 11274616839)) (node (lf 46730922074117) (lf 101717107974297) (lf 15973802150) (lf 125354795368476)) (node (lf 6241394717) (lf 105015911309471) (lf 7986798647) (lf 12214460470)) (node (lf 55528894308389) (lf 1679555) (lf 3350935) (lf 14227767375))) (node (node (lf 110512261177481) (lf 12819226791) (lf 68725718605909) (lf 14362001415)) (node (lf 7822230220957683957892) (lf 9150449853405433594024) (lf 6778593321) (lf 117659019165736)) (node (lf 2214846487) (lf 106115624272048) (lf 17114710206) (lf 117660227125306)) (node (lf 1368103) (lf 15906611405) (lf 3211601) (lf 117661971955796))) (node (node (lf 1302663) (lf 106114751783085) (lf 123709890863261) (lf 94568200896536)) (node (lf 7896026205551422750854) (lf 3959857197) (lf 1957999) (lf 13892943916)) (node (lf 53328528744465) (lf 125907840344261) (lf 3162383) (lf 125357211287616)) (node (lf 8486285992611741450374) (lf 123709085524113) (lf 3318163) (lf 15033303136))))) (node (node (node (node (node (lf 1106053) (lf 15301738596) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 5704933395) (lf 3514795)) (node (lf 1187857) (lf 106114751733905) (lf 139103053652125) (lf 10201096216)) (node (lf 1261025489527685128) (lf 8389091357) (lf 62129856716849) (lf 126455380754476)) (node (lf 88521357631641) (lf 125908377182341) (lf 3326223) (lf 17047224384))) (node (node (lf 11074084997) (lf 1417261) (lf 14430027926) (lf 3187075)) (node (lf 1543675923) (lf 11437512780695877238806) (lf 123709823778976) (lf 98966515908636)) (node (lf 102815008792731) (lf 11732417495893935505438) (lf 2072805) (lf 125356405981236)) (node (lf 1335331) (lf 119310502125705) (lf 3211569) (lf 2080835))) (node (node (lf 22541666230281) (lf 3288719399) (lf 136904298930329) (lf 12214255623)) (node (lf 86321931657363) (lf 136901614297257) (lf 6913040425) (lf 17046929436)) (node (lf 86322065875085) (lf 140200551833759) (lf 16711876792) (lf 125356540198966)) (node (lf 99517413499043) (lf 1679437) (lf 3522881) (lf 15034081376))) (node (node (lf 112710479126669) (lf 35737416622125) (lf 68725718556749) (lf 15301927012)) (node (lf 47832447049751) (lf 94905178124557991190806554) (lf 109412288176133265261609002) (lf 136350717116456)) (node (lf 10805829787) (lf 565315) (lf 3227907) (lf 136351925076026)) (node (lf 56628540203047) (lf 778319) (lf 3490133) (lf 138552693194836)))) (node (node (node (node (lf 1204359) (lf 15435956326) (lf 1204359) (lf 1204359)) (lf 828759099802173604) (lf 1531270608053633044) (lf 3285391)) (node (lf 3288604689) (lf 3959873587) (lf 9298167940976408625308) (lf 13892780056)) (node (lf 101715094462601) (lf 4362444829) (lf 1007735) (lf 17047060524)) (node (lf 123705863954585) (lf 56630687899719) (lf 3408153) (lf 14227767363))) (node (node (lf 13221798021) (lf 97318390292621) (lf 123709622509769) (lf 3416479)) (node (lf 10403094675) (lf 104465954168998) (lf 6778560549) (lf 10469531676)) (node (lf 120409073885339) (lf 140200686117051) (lf 1876149) (lf 138550545711156)) (node (lf 11476967587) (lf 972891882211819656) (lf 3522869) (lf 116561655005256))) (node (node (lf 92918464454789) (lf 11879702699) (lf 9150562459341049888920) (lf 12886007872)) (node (lf 86321931657349) (lf 101716973658265) (lf 8121016393) (lf 102265856147496)) (node (lf 121506840682645) (lf 9371806279240076607646) (lf 8255266875) (lf 138550679928886)) (node (lf 125905692598437) (lf 14027432133) (lf 3211591) (lf 1695856))) (node (node (lf 647185) (lf 62126769446957) (lf 123709890977949) (lf 16644104312)) (node (lf 100615985504407) (lf 12752216218) (lf 68727060930637) (lf 100067101294636)) (node (lf 12819095707) (lf 1630403) (lf 3449251) (lf 13087801408)) (node (lf 100617059377319) (lf 1712209) (lf 3424599) (lf 126458199326806)))) (node (node (node (node (lf 1597603) (lf 16643981424) (lf 1597603) (lf 1597603)) (lf 828759099802157192) (lf 12618104422856248672278) (lf 3252619)) (node (lf 14026940557) (lf 1387137825643986964) (lf 53332690051105) (lf 125354526933016)) (node (lf 7969714099905612644488) (lf 8389042221) (lf 1007667) (lf 12080144436)) (node (lf 123705863938201) (lf 7896134315035445444742) (lf 3195163) (lf 15033983072))) (node (node (lf 319495) (lf 130303739125901) (lf 119311441666201) (lf 3383707)) (node (lf 46730922074131) (lf 104465886920854) (lf 1892455) (lf 13892812828)) (node (lf 981886983952621714) (lf 140200686117039) (lf 8121147479) (lf 12214362166)) (node (lf 29139809902627) (lf 876623) (lf 3522871) (lf 136352864600136))) (node (node (lf 110512261111941) (lf 11745452199) (lf 1810525) (lf 1695879)) (node (lf 99516339626117) (lf 136902151184537) (lf 7584129065) (lf 11274936360)) (node (lf 990879889489084556) (lf 106115691389105) (lf 16980484317) (lf 109963645616186)) (node (lf 99517413499013) (lf 14832738501) (lf 3195211) (lf 16913129596))) (node (node (lf 9961593105864873607174) (lf 91880723694654925561987088) (lf 123709890928845) (lf 2080903)) (node (lf 118209782210711) (lf 4362559533) (lf 139104127393965) (lf 13087637548)) (node (lf 35736342732825) (lf 55531042086981) (lf 3211529) (lf 116561118134336)) (node (lf 127005875298467) (lf 101553901283135817486237712) (lf 3211615) (lf 17047404630)))) (node (node (node (node (lf 4630585349) (lf 17047683192) (lf 4630585349) (lf 4630585349)) (lf 102815948431523) (lf 14497276102) (lf 3449251)) (node (lf 14027071633) (lf 1499191) (lf 1585320401457250336) (lf 138548666662936)) (node (lf 7969822190145161560200) (lf 35738356211759) (lf 2072825) (lf 13893009460)) (node (lf 106113677861009) (lf 44535120437257) (lf 3162407) (lf 1597552))) (node (node (lf 1368199) (lf 1062946280693907596) (lf 136903762026697) (lf 11275395112)) (node (lf 46732801155093) (lf 106115288719529) (lf 15503769766) (lf 126454307012636)) (node (lf 6241361941) (lf 140200551866551) (lf 7986667575) (lf 13893025846)) (node (lf 55528894275589) (lf 1794253) (lf 3375425) (lf 14228774996))) (node (node (lf 110512261243017) (lf 16040452263) (lf 53332555767885) (lf 14362402902)) (node (lf 1237015) (lf 9150449853405433594008) (lf 8121098313) (lf 123156577386536)) (node (lf 4228128799) (lf 106115624272032) (lf 2089150) (lf 123157785346106)) (node (lf 30239321546787) (lf 14832738445) (lf 3342673) (lf 123159530176596))) (node (node (lf 1433735) (lf 106114751783081) (lf 139103322218653) (lf 98966247473176)) (node (lf 1253401) (lf 3959857181) (lf 140203773452463) (lf 116559775957036)) (node (lf 53330676293657) (lf 112713432342661) (lf 3211535) (lf 126456722931776)) (node (lf 8486322024707362447494) (lf 941365585509941392) (lf 3375457) (lf 136354475212896))))) (node (node (node (node (node (lf 1204357) (lf 136354743648356) (lf 1204357) (lf 1204357)) (lf 2751766537) (lf 1744981) (lf 3539297)) (node (lf 2214731785) (lf 864788446912512144) (lf 9298167940976811344076) (lf 13087473688)) (node (lf 1261025489527668744) (lf 4362510381) (lf 7584194641) (lf 11543642156)) (node (lf 106113677910173) (lf 7822338331541218279556) (lf 3358995) (lf 13423370312))) (node (node (lf 13221601413) (lf 3288703013) (lf 123709622509781) (lf 3219847)) (node (lf 3422724115) (lf 11437512784544503480342) (lf 123709555343520) (lf 100066027552796)) (node (lf 120407194837147) (lf 106115691405495) (lf 2072789) (lf 126455917625396)) (node (lf 2617548835) (lf 972891882211819716) (lf 3375413) (lf 2080963))) (node (node (lf 40134926082057) (lf 4228259887) (lf 136903761928345) (lf 12214919222)) (node (lf 99516071190675) (lf 136901614297241) (lf 8121098343) (lf 94569274638376)) (node (lf 121506572230805) (lf 7084410014100092207262) (lf 8389615723) (lf 126456051843126)) (node (lf 125905692565667) (lf 5436448837) (lf 3547567) (lf 15301640271))) (node (node (lf 112711552868493) (lf 35737416622121) (lf 68725718556701) (lf 15436144742)) (node (lf 87421443301523) (lf 105015911211163) (lf 1941613) (lf 138549740404776)) (node (lf 10805829783) (lf 581699) (lf 3252619) (lf 138550948364346)) (node (lf 88859811084653856798556166) (lf 1712335) (lf 3539285) (lf 17047388244)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 1531274456545656852) (lf 3408241)) (node (lf 5436219409) (lf 3691405347) (lf 53332690001951) (lf 116558433779736)) (node (lf 101715094446217) (lf 8389140525) (lf 974931) (lf 100067638165556)) (node (lf 123708011454623) (lf 98531217785703672605851654) (lf 3424537) (lf 14228676692))) (node (node (lf 7231862348606289805445) (lf 130304007577771) (lf 136904298930391) (lf 3441021)) (node (lf 10403111059) (lf 104465954168982) (lf 59930162274341) (lf 13087506460)) (node (lf 120409073901723) (lf 106115691372719) (lf 1745077) (lf 17047126068)) (node (lf 11476983971) (lf 972891882211803272) (lf 3359031) (lf 117661166649416))) (node (node (lf 110510650499205) (lf 11879702695) (lf 9150593986187708924056) (lf 1597575)) (node (lf 99516339658901) (lf 136901614280857) (lf 8121016361) (lf 105564391079976)) (node (lf 121506572181645) (lf 1581121) (lf 2072701) (lf 17047142454)) (node (lf 99517145063557) (lf 14832771277) (lf 3227975) (lf 16643981391))) (node (node (lf 385055) (lf 35737416572945) (lf 139103053766869) (lf 16912449543)) (node (lf 118209782161559) (lf 104466155389082) (lf 68727060930605) (lf 102266124582956)) (node (lf 12819095703) (lf 1613893) (lf 3514795) (lf 109964048269376)) (node (lf 127005338443943) (lf 62128917192781) (lf 3490135) (lf 14362214486)))) (node (node (node (node (lf 873787397950718084) (lf 16912449648) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994520702001000833058) (lf 12618104419007622332438) (lf 3375481)) (node (lf 10805715081) (lf 12416622757) (lf 53332689952801) (lf 126454038577176)) (node (lf 7969822190145161576596) (lf 8389042205) (lf 811091) (lf 13087703092)) (node (lf 106113677893777) (lf 8486430125394151096454) (lf 3178785) (lf 15302418532))) (node (node (lf 581639) (lf 130304007577741) (lf 136903762043033) (lf 10201653272)) (node (lf 46732801122323) (lf 106115288719541) (lf 131407143297191) (lf 117658213859356)) (node (lf 1286173) (lf 140200686117023) (lf 8121147447) (lf 13087719478)) (node (lf 55528894275619) (lf 12175328519692063703106) (lf 3359035) (lf 138551887888456))) (node (node (lf 92919001391241) (lf 12819226795) (lf 53332555817045) (lf 14227767303)) (node (lf 117108525670533) (lf 136901614182553) (lf 8121000009) (lf 13892911144)) (node (lf 990878240020267148) (lf 106115691389089) (lf 16980476124) (lf 13893058618)) (node (lf 125905692565637) (lf 15906480325) (lf 3244363) (lf 2080847))) (node (node (lf 1302673) (lf 91882494582086001678942224) (lf 123709890928797) (lf 85772107743256)) (node (lf 6715326495144419672198) (lf 4362559517) (lf 138554371768524) (lf 109962706092076)) (node (lf 53328528777241) (lf 55531042021381) (lf 3227913) (lf 117660629778496)) (node (lf 127005875364007) (lf 114912724066449) (lf 3244383) (lf 125359358771296)))) (node (node (node (node (lf 4630683653) (lf 17047715964) (lf 4630683653) (lf 4630683653)) (lf 102816082649251) (lf 14497276054) (lf 3473785)) (node (lf 14027202705) (lf 11437260579116744491030) (lf 1585320401323032608) (lf 17046896664)) (node (lf 1269787) (lf 35738356211743) (lf 2040037) (lf 116560312827956)) (node (lf 123705863905425) (lf 12101424440460528091144) (lf 3309863) (lf 16644595832))) (node (node (lf 1630343) (lf 1062944631225090188) (lf 119311307448473) (lf 11543830572)) (node (lf 46732801187861) (lf 106115288719513) (lf 130857387475110) (lf 10469900316)) (node (lf 88521223397525) (lf 140200551866543) (lf 2039929) (lf 116560447045686)) (node (lf 95119098552483) (lf 1794255) (lf 3408193) (lf 14362001487))) (node (node (lf 86321394720901) (lf 16040583343) (lf 68725987057749) (lf 15033171975)) (node (lf 30238247673875) (lf 9150418326558640242840) (lf 8121098281) (lf 125355600674856)) (node (lf 4228112407) (lf 106115624206496) (lf 17114710206) (lf 125356808634426)) (node (lf 30239724216359) (lf 8707854109071898083468) (lf 3375445) (lf 125358553464916))) (node (node (lf 1433759) (lf 106114751766697) (lf 139103053717709) (lf 100065759117336)) (node (lf 13745439023113) (lf 8389091381) (lf 139654017630414) (lf 117659287601196)) (node (lf 53330676293649) (lf 125907571875973) (lf 3244303) (lf 12885819456)) (node (lf 8486322024707295297670) (lf 1008921229322190992) (lf 3408225) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20863a284d10e91 0x208e26884c31019 0x208c40184c71009 0x105428d82a2904b) (w 0x396072848f063e 0xc7e29e80e3082d 0x20a413c19b06bd 0x8f2414c1990312)) (q (w 0x18942d1482b85ce 0x18b42d445a38af6 0x1782417c619105b 0x15c42e248318c5a) (w 0xc2b385648b8b 0x158c313857c8acf 0x16ba419c00300ea 0xb241ad48358c6a))) (q (q (w 0x20e641a8616906f 0x88a41dc62d0c55 0x20f6120823d035a 0x20a2b7c56f0bc9) (w 0x7fa41fc18f0346 0x39c05841ff835e 0x1d42b485849083 0x161603182408ad3)) (q (w 0x15ca421c12505d9 0x1d4024857b0c4a 0x21160cf80828ae7 0x16aa423c1b30429) (w 0xccc2ae48498ade 0x2136316858c9097 0xf0a427c5710b59 0x114a428c47b08da)))) (q (q (q (w 0x2bc07b485382da 0x187430d485582d6 0x16d62b885b490af 0x17fa42cc0e9055d) (w 0x1814301485b8c5a 0x15722e1c5c30c07 0x5bc07c485d8636 0x175242fc2ad0562)) (q (w 0x1d41db857d0c4e 0x16bc31a858a90c3 0x842432c10110c7 0x1fc2433c2cd03a2) (w 0x1b92434c447086a 0x1f92167c2cf059a 0x46a435c5290a5e 0x5a436c4430342))) (q (q (w 0x1e02437c7530c92 0x5a438c2d705a2 0x20c430c478f8f1e 0x21d60e6820e90e7) (w 0x21de383827f0efd 0x9fc0e482c90415 0x216e42d85e090f3 0x103a2cac6270b29)) (q (w 0xe4c25e487b88c2 0x21fe200840c90fb 0xe222b6c56d0c01 0xe261d683ab079a) (w 0x1d7c1d6c32d0ab9 0x18b430443cd9016 0x220613e80828c13 0x20a441c1e90561))))) (q (q (q (q (w 0x221e128888582d2 0xa82444c32b0105 0xdb41d5488b8512 0xccc2ad488d86d6) (w 0x22461448294911f 0x1082449c4470a89 0x157440048958726 0x22660f88210912f)) (q (w 0x1c2a44dc2570105 0x8ea44ec3070616 0xc2c34e489f843a 0x228e424840c9143) (w 0xaba452c1ed0105 0x117c24f48a7864e 0xcd419b80829153 0x1bba456c35d1157))) (q (q (w 0x1502457c30705e6 0x86c17748b18a6a 0x14dc2a048b38106 0x224e16b8892916b) (w 0x22de0f683390555 0xaba45cc33f05d5 0x14a440d48bb867a 0x22fe13c8082917b)) (q (w 0xbb417881691135 0xbaa460c1651137 0xd6a461c21b0652 0xca444448c584fa) (w 0x231e13c82389113 0x2244417c82f0a81 0xfac2af87d89193 0x232e10e82f08abf)))) (q (q (q (w 0x82a466c12505e1 0x49404148cf837e 0x514463808291a3 0x18642a04145824a) (w 0x1dfa2b5c56b118f 0x23563bd88d389a2 0x150246bc4c70efd 0xcf43c248d98a1e)) (q (w 0xcfc1a0808291b7 0x237e19687d891bb 0xd8a470c84f1121 0x5a444b48e384fe) (w 0xc3c3804897831a 0xbd43b348e58ffe 0x23a619c82ea91cf 0xba22eac5d5076d))) (q (q (w 0x4a405848eb843a 0x23be1c9842491db 0x23a2468c21b11a1 0xcec17648e98436) (w 0x23a404188f1824a 0x23d610e82ea91e7 0x178a47bc27f119d 0x23e631785e38c3a)) (q (w 0x23ee0c981950ef1 0xd4a47ec4010829 0xbaa044c089010e 0x23fe281825f04b2) (w 0x1722480c0ef1129 0x174e1bc85d30c4a 0x102c20483b70182 0x154c28985490a8e)))))) (q (q (q (q (q (w 0x20a481c5e10c56 0x1072129c09b04a6 0x3bc20f49058726 0x24260f884bc920f) (w 0x1afa314c8350c51 0x1a9a485c6bd098e 0x1a8425e81f1116a 0x242e48586bf09be)) (q (w 0x1af41c988b10d6d 0x242e48586bf098e 0x242c35884dd0d7d 0x75c0e380169217) (w 0x243e04d8082921b 0x16e62c0860d0b71 0xf0a1b0c2d106c1 0xc9c176491187b6))) (q (q (w 0x17a631a85e89227 0x245629d81e10541 0x211248bc0ef0561 0x18142c8418d831a) (w 0x9540d78222908b 0x77c19082a09233 0x247603582409237 0x103248fc1e90559)) (q (w 0xb0c1574921817a 0x14cc409492381de 0x249e1b7840e924b 0x21fa494c373081d) (w 0x5f4080492b86e6 0x125624a8100925b 0x1782497c0ef0841 0x175c1db484d909a)))) (q (q (q (w 0x24c629b874e8baf 0x12f2499c0f30561 0x127a49ac1db0716 0x170c24f493787e2) (w 0x24e60f882ac8b87 0x1d249dc4f51239 0x15c42c9457d8afa 0x163e30e858e8ae3)) (q (w 0x1d249ec177093d 0x9d613a85a38b46 0x24fe141827b0105 0xa8a4a0c1971111) (w 0x217a4a1c0e30a7a 0x146c205494583d2 0x16a42f08947852a 0x25260dd88908b53))) (q (q (w 0x252e07080df1065 0x102a4a6c5130815 0x31400b494f88be 0x6cc1054951819a) (w 0x254e08382950082 0x1e124aac0bd020d 0xf0a4abc81f0616 0x202a4acc48108e2)) (q (w 0xbe43b4495b8a5a 0x257e294881e92bb 0x25663d387d912b1 0x2212315c56b0c55) (w 0x221615882af04b6 0x1cba4b0c3150e19 0x149440549638612 0x1ba44b3c4d912cb))))) (q (q (q (q (w 0x1814310854092d3 0x137c40c45918b22 0xa24152496b8dd2 0x25be291872e92db) (w 0x256a4b8c3170d89 0x25ce374895b89b2 0x1cba2ecc5d9076d 0xb2414d49758a52)) (q (w 0x25e6424840a92ef 0x1d3a4bdc42f083d 0x17b24bec7f50a7a 0x10222b6c49b0ada) (w 0x18542bb45ed90e6 0x141c2b589028aef 0x1c4c3b8876b07de 0x147c3c085350a5a))) (q (q (w 0x1dec295877508be 0x78c03a450787e2 0x18342b285810006 0x6042cc859b0c2a) (w 0x1ccc04282890542 0xcfc1a0833d0106 0x2fc3c2855d0636 0x123c05e80b70182)) (q (w 0x126424f894f0ea2 0x16bc30085e105fe 0x186431a861d0c5a 0x1dac32586170c36) (w 0x14d432687730ee2 0x84a0c0c45f0802 0x6042a0456580ba 0x1dd438985350a0e)))) (q (q (q (w 0x147c295852d0f02 0x6063bc877f0ef6 0xc6c19e89430e65 0x1d4428a87850aba) (w 0x16bc31882ff0aa6 0x177c2f286350c0a 0x224c34180bd129e 0x134c26a876f0d9e)) (q (w 0x14c422f840109d6 0x153c25584070526 0x1c4c3bc877f0302 0x141e29085230eea) (w 0x60428384d10f01 0x6440ac41818efe 0x16c109450780c6 0x15ae10e81b08a63))) (q (q (w 0x6fc2ccc21d0471 0x240e19e855c8b37 0x25fe01d803f0849 0x12224c0c1f10565) (w 0x12ea244c48d077a 0x121a246c1ef09fa 0x105a4c1c3bb0782 0x144c20449858802)) (q (w 0x262617f86cc930f 0x15c050498b865a 0x263e2f48616931b 0xfec4c8c8ab0ab9) (w 0x26561fd84a69327 0x265e1a183450105 0x22024ccc0ed055d 0x212c3414881850a))))))) (q (q (q (q (q (q (w 0x267626f877e9337 0x194631e84e30ca1 0x129a4cfc5370e8d 0xcbc04149939326) (w 0x10d448249a18662 0x269601480da9347 0x269e0c981a10911 0xabc15680ed1149)) (q (w 0xfac1f484be914b 0x26a6200840a897f 0x12ca46bc8d70ef9 0x1bc446a89ab839a) (w 0xf0c236818091ab 0xdbc35588d507b6 0x10042058409017e 0x1db422a89a30eee))) (q (q (w 0x178446b83150ee6 0x14dc2a086190c5a 0x139c25941818e66 0x1dec46bc55311ab) (w 0x6cc256851306de 0x2f4448840b081e 0x16b42f081810d06 0x18742e3862d0c5e)) (q (w 0x150430d86230c32 0x606399853708aa 0x154a4d6c0eb083d 0x17b42a049af8a26) (w 0x20e42a045ed8802 0x26764ce86ce9363 0x37415241818302 0x20c13d835e9367)))) (q (q (q (w 0xb441b149b59156 0x264e2168992936f 0x1d4e3a988510d51 0x122a4dcc32d06bd) (w 0x26ee05083dd00c6 0x26f633a88890ed1 0x1d024dfc06302a1 0x121a3a0c5350a6e)) (q (w 0xbb24e0c3b9077e 0x234411e49c388a2 0x121c1ee8151138b 0x271e4e084891386) (w 0x271c4e4c3db090d 0x23ac00b49c79386 0x271c0628147019a 0x1c32475c9830912))) (q (q (w 0x139c2a949cb865a 0x6cc28989cd8482 0x2cc0a785a90816 0x186c30e862f08aa) (w 0x273e30c862d0bc2 0x271c0a181871165 0x1d7a459c4891382 0x154c27384af0966)) (q (w 0x103c0d9851306de 0x1cc405e88c90816 0xbfc4e788b30d02 0x1874316862f0bc2) (w 0x11542a0861b0c32 0x271e2a784070912 0xd624e8c4e70481 0x274e0cb805b05be))))) (q (q (q (q (w 0x12244e7c9cf0a81 0x1d1a4eac54f080e 0x14dc29987411346 0x121c228815113aa) (w 0x16403180a1079e 0x101c24489a70506 0xbfc4de49d58a9e 0x101c4e089d79156)) (q (w 0xcb433a49d98a9e 0x276417f864913b7 0x18342c049d993aa 0xc942dc80748b03) (w 0x16e64d3835e864b 0x6042a7840713b2 0x8b44a881508c1b 0x254609282ef043a))) (q (q (w 0x1d8c4eec4df0d99 0x260c244808312a2 0xbfc2a784071382 0x19a426f863c93bf) (w 0x20a4efc9df13c3 0x9ec4ef49e392a2 0x27644ea860d04fe 0x153c2038181134e)) (q (w 0x153c20385b88c1b 0x275626f86c68b73 0x272c4ea82d106b9 0x183438382ff0dde) (w 0x101c18a8181134e 0x20ac41e460d8a9e 0x544228848707b6 0x65c1418063139e)))) (q (q (q (w 0x153c203848900f2 0x19244558768907b 0x276c44449cb85fe 0x101c4e0883d1396) (w 0xf3c24349cb8a9e 0x273c0a880a108a2 0x65c141806313a6 0x101c244853f0526)) (q (w 0x134433249d38a9e 0xe401e866910ea 0xd6416f89c713b3 0x272c4e9853f0526) (w 0x9fc16f835c93bf 0x14fc14989df13cb 0x272c4e349df9396 0x271c4ec89e0938f))) (q (q (w 0x20a4e3c9cb13a6 0x271c13f827b13c2 0x272c4e989df030e 0x153c20389c10912) (w 0xf544e18486938f 0x208427381b30966 0x18c42d58553052a 0x17943988605065a)) (q (w 0x19fc05e840b05fe 0x143428785371262 0x101c22a89c70a22 0x174c1db45e58a9e) (w 0x154c25784e909da 0x103c28984030042 0x18b431785e10816 0x186c30c88c90c3a)))))) (q (q (q (q (q (w 0x19ec29b88b5017a 0x1bcc37c86ed0e0e 0xe6c22a860d0bca 0x2652010c3150302) (w 0x129a1dbc443134e 0x22ac4de44af87ce 0xedc22189a7095e 0x174e17f854f080e)) (q (w 0xee61dc83bf0915 0xefe19687d91111 0x174c32786550785 0x1da2245c47b08da) (w 0xee44eb45d385fe 0x4521dcc54f080e 0xec002803901b6 0xedc24583b9001a))) (q (q (w 0x153c20389a70526 0x195442840db8886 0xbfc35443b78c9e 0x36c2dc448b862e) (w 0xec01c886c81b7 0x183617f87528bcb 0xd542f284af1112 0x110c2a78407134e)) (q (w 0x21b63d389508c63 0x193c42849518106 0x26f42ae8950937b 0x18c42a78407134e) (w 0x36c13d8283026e 0x110c25781370c1a 0x12be2a78407134e 0xd561aa85e50771)))) (q (q (q (w 0x12bc1aa855d12e1 0x13da06dc0db0506 0x1cf44c9435587b6 0x14dc3a089310c8e) (w 0x1bec37a88508773 0x179618b86a2895f 0x26ea06dc0db095e 0x209a257c3fb00b6)) (q (w 0x11b40cd84af1112 0x1f0421683a68c1b 0x102c207840106de 0x150430c862d0bc2) (w 0xf9c1f4868d017a 0x254645585d28c63 0x12bc318860d104e 0x11b422a84070a9e))) (q (q (w 0x137c36b44af8336 0xb7c1b1460d8f9a 0x14fc14984af0c63 0x3621dbc3b70336) (w 0x21440a880130016 0x222409282ef045a 0xa0c13d819b0106 0x12bc4a8835c895f)) (q (w 0xa0c0cd84070526 0x18344de827f0c1a 0xa4c1db827f05be 0x1cf442843b78a7e) (w 0x12cc35d460d8e6e 0xdbc2a984e709d6 0x102c20781b30a26 0x2f431785e10b52))))) (q (q (q (q (w 0x19dc35f861d0c5a 0x150418b861b0c32 0xede22a83b712a3 0xee418b819b0d4d) (w 0x21444a843b98a6e 0xee41db86f50df6 0x11540c0802101b6 0x18942cb4021862a)) (q (w 0x13743bf40db8af6 0x144c1b788d68303 0x6043b743b78366 0x20f444441818042) (w 0xee62a784071382 0xf6c00b821d0479 0xf3c09489bb0096 0x270c031848702a2))) (q (q (w 0x269c4c183b911d6 0x153c2038489139e 0x269c4ed835e8af7 0x6042bd84070a9e) (w 0x24740e580168af7 0x121c094859b07b6 0xd644e1815105be 0xee4459819700c6)) (q (w 0x273c4c1853f0526 0x165e2a784070912 0x253c20084230cb9 0xfc3308637017a) (w 0x15ec22785970076 0x17840c084070a7e 0x842a086190c5a 0x260c1dc89e28af7)))) (q (q (q (w 0xa0c13d84891382 0x19442a78407134e 0x61c1ae43b984fe 0x1944141827b0106) (w 0x9fc1dc89cb05be 0x122429f82930af6 0x6042a784071382 0x36c03a43b98042)) (q (w 0x1d5426e876281b7 0xee601082ff0772 0x8439c84dd0e91 0x22ca1dcc3b90a6e) (w 0x16e20a6c197029a 0xbfc37786f1065a 0x137443b4489862a 0x15ec27186c68af7))) (q (q (w 0xc5437b89610912 0x253c1db840e8913 0x122433d80bd1192 0x18b4381862f0bc2) (w 0x186c30c84d70c3a 0x1c0437b8537116a 0xc5422a83b90dda 0x1e9c42843b78042)) (q (w 0x101c4d389b90fb2 0x222443643b98a9e 0x153c20389a70106 0xee43ec828304f6) (w 0xeb436243b9875a 0xee618b83b90913 0x193c32a88510c71 0x1d4a1dcc3170772)))))))) (q (q (q (q (q (q (q (w 0x6041db83b90eae 0x21420c0c2ff062e 0x1a9a1dcc7ab0f0e 0x165e306857b862e) (w 0x16e642884dd0f39 0xdcc2a988d50f91 0x103c0d9851306de 0x1a3405e85a90816)) (q (w 0x18b431785e10b72 0x150430d86190c3a 0xee61dc853708aa 0xdbc1b988d50d75) (w 0x16a40d985e1081e 0x144c2a98455017a 0x2f431785e10816 0x19dc358861d0c5a))) (q (q (w 0x150418b861b0c32 0x841db83b90a6e 0xedc2cb84550302 0x6061d688188043) (w 0x1bec37a8851076d 0x842f283150042 0x944dd4021862a 0x26401743b78482)) (q (w 0xf541e783b70456 0x5240948487002e 0x8744888143028e 0xbac17688f31386) (w 0x51e4e08983067a 0x1e120a4c21d002d 0x101c010864d028e 0xbfc3a841478a9e)))) (q (q (q (w 0xa520a3c147076f 0x1504288850f12f2 0xee62d4862d0c32 0x101c193814d06bd) (w 0xa0c479414d8a9e 0x153c20389c1029a 0x16a605e83b88b2f 0x174a2cbc6690b2d)) (q (w 0xbfc3b145b98666 0x840a385970bcb 0xaf417f89dc8b2f 0x5342dc835b0c1b) (w 0x5362cb81470042 0xec2dcc3270569 0xccc159464f807a 0xf4327860d0cea))) (q (q (w 0x51c010814d0076 0x2704479414d8b2e 0x193e141854f080e 0x193c0c3860d06b9) (w 0x101c4e080831342 0x1836141827b0a9e 0xf417f85b90c91 0x165c0a6860d0076)) (q (w 0x4720a3c021028e 0x1dcc428414d80ba 0x1da22cbc1470eda 0xd8a2dcc3270666) (w 0xbfc2dc460d857e 0x1f644d045b9904e 0xaaa327c3330cea 0x20c155c03b007a))))) (q (q (q (q (w 0xa0c327835c8ca3 0x1da2358c19b0b72 0x101c14984af0aba 0xa0c32786b1057e) (w 0x193c2af89bd0b72 0x2062257c5b90506 0x157434f455f8aba 0x165c17f84ae8b73)) (q (w 0x1aaa0a3c021028e 0x165e0a384af862e 0x1ac601d803d0569 0xf761ed83dd0479) (w 0xaba37dc3ad12e1 0x1bec24540f581ea 0x1c320a3c1470b2e 0x840a386f11096))) (q (q (w 0x23743c24021862a 0x4b403583c2828f 0x8e22cbc15302b2 0x51a37dc15505ce) (w 0x51a3a9c6fb00c6 0x6cc44847878322 0x18c28386fb0166 0x188c2e385ad028e)) (q (w 0x19343b98021116a 0xedc32687730f0e 0x8b417841478e66 0x1e1e0b4816d02aa) (w 0x26723d5c4f30785 0x1e1e3c380830502 0xedc128864d0ee6 0x21020a3c1470042)))) (q (q (q (w 0x20c00b8125018a 0x8ec034821b043a 0x2cc2cb47c98482 0x90403187c88b2f) (w 0x5c0d985988f93 0x2cc06280cd1122 0x8e22ccc0630a0e 0xbaa41ec15511a2)) (q (w 0x1f2441e8841846a 0x84417859890a3 0x166629b864d0eda 0x171c2d685970529) (w 0x21440d985410c46 0x1dcc3b680210b32 0x165e14485370c9a 0x8f406280cd0291))) (q (q (w 0x5520a4c0630a0e 0x8c41754599938a 0x5263e481490b32 0x31406688f5002d) (w 0x1f2610d82ea8b33 0x165c0c881850106 0x165e1db864d0ee6 0x842ccc59902b1)) (q (w 0xbaa417c64d0eda 0x9e44ce4851845a 0x20bc04d81850106 0x1dcc326859710a2) (w 0x51e3998147076e 0x16b444881b30ea5 0x842a086230b8e 0x2f429b864d0ee6)))))) (q (q (q (q (q (w 0x254c36745978d06 0x255444881db0406 0x16bc2c985ad0542 0x185c31186350b8e) (w 0x22d405e82890a6e 0xc6c341859702e2 0x164c12887868b27 0x164e32687730042)) (q (w 0x5c2cbc12905d9 0x8ec120821d00d2 0x8c1e880a08b5f 0x4b409480d90786) (w 0x1d4e41e815902aa 0x1de422f89af129d 0x8e43a9821b1052 0x6cc2d784e71082))) (q (q (w 0x18bc2d685e11122 0x186430e85c70c5a 0xa4c2a0861b0c46 0x1dcc3b68021080e) (w 0x1a0c05e85370c9a 0x1e1e14080828c37 0x6ec36782810289 0x1db411787ab0ef6)) (q (w 0x516096864d0ee6 0x20c1e1809f07bd 0x22440a2823f0436 0x150431185c70b5a) (w 0x4a406c80290056 0x5640aa8125025a 0x19343b9876d0526 0x6ec36741458a6e)))) (q (q (q (w 0x20c3d582790ef6 0x8bc1778165025a 0x26c32687730eda 0x1344259877a8f57) (w 0x1de422f840f06de 0x1eac11f821b1052 0x178444881b30efe 0x18642e3862d0b5a)) (q (w 0x2f429b85410c46 0x5143b9864d10a2 0x101c2c9861b10a2 0xedc34180bd0042) (w 0x14fc149814705ba 0x16620a2c4af0e66 0x5120a3c1491082 0x840a3814991b6))) (q (q (w 0x12bc32687730eda 0x1dcc0c888f2828f 0x51c0a284af0c9a 0x4a406c4147876e) (w 0x164e0ac81550052 0x20c30dc0630df6 0xa4c1db83390676 0x19343b98021080e)) (q (w 0x1d4a3d5c147028a 0xba23a9c5af1082 0x1ac11883c3025a 0xaba118c7530b26) (w 0x8c41db42e981e6 0xa4c18b86ab0f56 0x1dcc3b68021080e 0xeda118c1470c9a))))) (q (q (q (q (w 0x25c47941498292 0xf0c00b83d7005e 0xbb40968129027e 0x16bc4208239043a) (w 0x1dcc3b685a90366 0x1aac0a482310c9a 0x5140a38683062e 0x1de40cc88f2828f)) (q (w 0x19343b9814708be 0xc5c3558231028a 0x21442cc4147876e 0x51c010876d0292) (w 0x8bc17542318c9a 0xac479809f07be 0x101c149823101b2 0x4b41e1812902b2))) (q (q (w 0x19340a3885102aa 0x5140a487730042 0xae25783b70eda 0x1dcc17f88f30ea1) (w 0xac04d81450c9a 0x26c443402b828e 0xae01584ae828b 0x1b7a0a3c45f0771)) (q (w 0x1b44371890d09a2 0x8c626f87488293 0x1e7426c890d1009 0x18c37d814909be) (w 0x222428380c5136e 0xbfc26f87628293 0x18d42db43b79316 0xd344db83b68773)))) (q (q (q (w 0xd360a4807900ee 0xd3445581490ba5 0x154a0a4c02b0042 0x2821a6c45f0c56) (w 0x137c40243b7821e 0x5241af44af89b2 0x15c47b41498056 0xac30681488b27)) (q (w 0x166646f835e8293 0x5242cc82ff0ead 0x186c44441498056 0x16a6026820a8b33) (w 0xd7a2d7c2230471 0x8420382930b32 0x16ba2ccc1490056 0x2b406c80090396))) (q (q (w 0x18c2dbc15502b2 0xa4c2e988ab066a 0x158c00145d3880e 0x842e9835e8007) (w 0x18c42cc81490056 0x524015853f0526 0x54c05584248ac7 0x87403480170252)) (q (w 0x1f04273823b0482 0x253c2898401069a 0x18b42f083e90f16 0x16660d985410c32) (w 0x22442cc84a50f89 0x188c3ab85c70b5a 0x14dc05e854105fe 0x158c1f3873d0d1a))))))) (q (q (q (q (q (q (w 0xd7a2b1c1490042 0x16662b1802b064e 0x36400480290b5d 0x18c0aa8159015a) (w 0x16641af832f1342 0xac01084070526 0x1f620a4c5630292 0x158c0a483eb111e)) (q (w 0x26e44b841498056 0x1d2015c02b0292 0x38c20a432f8b02 0xe4c25c44158802) (w 0x524015848a8ac7 0x52601d88548057 0xe5a12cc2590441 0xdb41ca439786da))) (q (q (w 0xe661b68398872b 0x13fa281c3eb0a05 0xf40fc44ff87d6 0x14061f5850083f3) (w 0x7f20fdc03d03f5 0x9540ff41fd807a 0x3de01d80f683ff 0x3e207dc03b01f5)) (q (w 0xf9c1ff40f98076 0xf9e1f383fc87ff 0x94a1b5c36b070d 0xdc1c7425387d6) (w 0xe3e01b8390870f 0x1242024c0310091 0xd941bc439187ca 0xfd61f083f486f3)))) (q (q (q (w 0x219a0f3c03503cd 0x10cc44a43fd80ba 0x160616885928923 0xe222b9c0310ae5) (w 0x2044604389911a 0x164e1f588fe8103 0x252a072c53d01c9 0xb0c45245998066)) (q (w 0x15fe2bf80748b5b 0x2a203ac58300e9 0x182c27240a98b0e 0x2a631a80a889cb) (w 0x1842272c63509c9 0x18142f745838c26 0x171e30e85d08b0f 0x16722e8c6250be5))) (q (q (w 0x189c2e5459d8c4a 0xe31380028b97 0x173a2e9c6270ba9 0x17ec03a45cf8c2a) (w 0x15e62dd857880eb 0x5a2c4c5bb0b11 0xdb400b43bb8776 0xf061e0801686db)) (q (w 0x5a2ddc789002d 0x1bd400b45d58f16 0x17be36880168bc3 0x5a2f9c7a7002d) (w 0x1abc00b45fb8f2e 0x182e3cc80168c0b 0x5a306c793002d 0x1db400b46118e2e))))) (q (q (q (q (w 0x185639b80168c27 0x5a30dc79f002d 0x1e8c00b461d8d0e 0x189e3ca80168c4b) (w 0xf0a00bc79d002d 0x2c1e140138026 0x5600a83c28017 0xe3a1c3c367070d)) (q (w 0xf8c1c3436786ce 0xd9e1f18366870f 0xe5a1c7c6550ba9 0xfa41ca439787d2) (w 0xe661f48398872b 0xdb20ffc03d03fd 0x194c2dd436d807e 0xfa631f85e08787))) (q (q (w 0x17ca2ddc63d0bdd 0x19942fd45d58cea 0x17be31c86048bc3 0x18322f9c6670c15) (w 0x19643c745fb8cba 0x182e32186108c0b 0x1852306c64d0c25 0x19b430d46118c8e)) (q (w 0x185631b861c8c27 0x189a30dc6710c49 0x19a400b461d8cc2 0x105629e8414802f) (w 0x183203dc07b0101 0x2c3b9821d0026 0xe3c04140818ee6 0x18121c7c21b043a)))) (q (q (q (w 0x4c41e046058026 0x189614482a28263 0x474089842b01f5 0x20c09282ee81f7) (w 0x9ec141842b9112 0x18ae02680a08c4f 0xbba316c33d05d5 0x244a318c1250676)) (q (w 0x8cc0174635825a 0x13dc1204637846a 0xd821c2c385005a 0x266449f436184fe) (w 0x18e619382bf06b2 0x20c02b82810415 0xac415680ed0672 0x194231fc1bf03d2))) (q (q (w 0x8e2326c28104f2 0x161c20b465180c6 0x148c39645878b66 0x195628e87668ca7) (w 0x1662329c51d0ca5 0x4c309465983ba 0x77c32c4667802a 0x181600a86048cb3)) (q (w 0x19a600a80130bdd 0x1a1e00a801310dd 0x1d9a346c2f70d81 0x2182357c6c305ee) (w 0xbcc3b346d187de 0x1bee329851d0deb 0x1c5e06a80c90c25 0x1bec40d85290e55)))))) (q (q (q (q (q (w 0x1bee37d876505e6 0x54009800b0c19 0x4c005860a8e6f 0x10142054753802a) (w 0x101406f80a88edb 0x1140bd81068153 0x199e0058666880b 0xb7c1b182831159)) (q (w 0x1e2633687d10a52 0x1c2429482fb0e55 0x201a3c4c29d0f12 0x1e2440e478b8a4a) (w 0x1bee37d851d0f02 0x1d92343c00b0d0d 0x102a32ac6fb0caa 0x202237dc415092a))) (q (q (w 0xa540dd87898a3e 0x1e3e05e85b1105a 0x10840ed80dd053d 0x1e4e1c98433097a) (w 0x1e4c3db84db0f11 0x250c48a87f31022 0x1bea3c7c85d0f1e 0x16ac2f488450ade)) (q (w 0x1bee07184010b4e 0x1a743f2828d0f1d 0x173c1c3478f8ece 0x78402380450afe) (w 0x105c08183230642 0x17a44228943054a 0xa342d385ab106a 0x207a023c0e30a7a)))) (q (q (q (w 0x195440d86530f1e 0xc86219854483c3 0x19562ac825f0ab9 0x1e3e05c84610815) (w 0x18423c9c5e90b15 0x1cf400a800b0026 0x1c7638e87528e7b 0x1d4e01980310205)) (q (w 0x1cda334c00b0cd1 0x106c15847378ee6 0xd74198893e8ee7 0x1e5e160879586c6) (w 0x140a302c00b0c09 0x1dc143450384be 0x115c205407f80fe 0x2b406c47998806))) (q (q (w 0x1e7e425881c8f3b 0xbcc3c047a38e96 0x1d94294872b0f46 0x3623d3c1e10a3a) (w 0x55405681270016 0x1eae11b893f02b2 0x207a3e0c31b06b1 0xbcc3c147c59096)) (q (w 0x1d9c39687c5105f 0x1e9c40d85230e9a 0x4c2dd41e183c2 0x1e9e36b800b002a) (w 0x784373851d0dc9 0x36e06d818283c3 0x60e137817906a5 0x1f161b483650819))))) (q (q (q (q (w 0x103209dc13b0815 0x12721e5c40b0796 0x103a41ec3e107ca 0x4121e4c3c9078e) (w 0x1c3a018c0330062 0xccc16f48418a6e 0xd8a428c36306be 0x136440248558126)) (q (w 0x14d447e48678a4a 0x221e21684a290db 0x5a433c4df10cd 0x1f3400a800b0026) (w 0x782446c4f50f9b 0x1ef4302486790ce 0x1ef6425873e8c0b 0x186a447c4df0fc1))) (q (q (w 0x1f5400a800b0026 0x22962cc82a28fab 0xe42191c3230545 0x1c2a2e8c5c90ba2) (w 0x14b4404426b84d6 0x22ce034802e915b 0x196615086590545 0x219c460c4df102d)) (q (w 0x14a4364486783c2 0x1eac42848c985e6 0x155c36386a109ea 0x14a436482fb05fa) (w 0x1b3c36b863d0dd2 0x18f6373853f1192 0x1b5e29b884b0d95 0x219c366863d03c1)))) (q (q (q (w 0xda41b2840883c3 0xf841f284988c7b 0x32406a861c8f57 0x100c20448518d72) (w 0x219e29688048807 0x232617c82ff0e25 0x1c0a468c52d0ef5 0x38419148d58a5a)) (q (w 0xa3448d4323851a 0x236e17c868291af 0x56e0ad81610935 0x16120b0c87d0ea9) (w 0xf1c1fa48df8506 0x5f422f849f0812 0x137c26c886691d7 0x18bc2f1840e90cf))) (q (q (w 0x23fe17f872891ef 0x1d8c0f0886709be 0x5ec45441e189be 0x23dc2a9486787e6) (w 0x35430848a988be 0x9740fc48f78d4e 0x97625e84b903f3 0xa20ac56d0829)) (q (w 0xac225cc28f0522 0x11a4251456d8576 0x24461848782921b 0x1072451c8a30529) (w 0x23d430d4915885e 0x74451491b8b2e 0x6f414a48a38036 0x1d4429188c8837b))))))))) (q (q (q (q (q (q (q (q (w 0xc2c17c87109297 0x254e0e8897692a3 0x4024b0c7570d0d 0xae44a2497182ee) (w 0x156412f8500928b 0x1bec4a449798aba 0x20c42f54983817a 0x100420584131317)) (q (w 0xa9443181029327 0x11cc242868690c7 0x212c3b446878eae 0x269e14283629333) (w 0xcd428049af832e 0x24b24dbc55d0ab2 0x143c32c49bb909a 0xfcc36849bd8a36))) (q (q (w 0x104131820a8da3 0x104e20084129383 0x189242dc85b0811 0xfc424e486590ca) (w 0x271649f835a9387 0x1d424e3c1f50569 0x148c4a849999332 0x72c03485ae9397)) (q (w 0x273e0e6820c8b5f 0x274e01180290421 0x275e20080bd129d 0x14743b389cb1331) (w 0x61c4d089c49333 0x11dc25149c5832e 0x147c26d875e93b3 0x1bbc0c988e293b7)))) (q (q (q (w 0x254418a848b0ea2 0xb5c28e87670526 0x276c36685230e22 0x10dc2a248e38d02) (w 0x111c16a854493b7 0x238e34088e30eaa 0x1d9a4eec5230e21 0x238c3a8851d1396)) (q (w 0x2d405d800291c7 0x2786265876293bf 0x2664398828913b9 0x1d54219890493c7) (w 0x1d6c28f875f09b6 0x26123aac9e10ec2 0x20d42f482a5126a 0x1d7c05e89490b4e))) (q (q (w 0x148c28f87590e22 0x278c4f087610a42 0x238c3aa80e30a7a 0x40a3aac9990e62) (w 0x77441948e38406 0x5744a141dd83be 0x38c2b885b5020a 0x2666169836283bf)) (q (w 0x27724f0c2851321 0xd6c45589af0916 0x272c3a882d313c2 0x1d9c3ab86490ed2) (w 0x1d563aa86cd0a3a 0x1d8a4eec12708a5 0x1d543b289e389a2 0x1d542a0876493cf))))) (q (q (q (q (w 0xc54296871093d3 0x21f40fc856293d7 0x1d7c296895083f3 0x27b63aa876509a2) (w 0x21d24f7c1870105 0x1a040f789550082 0x61c0cb81930106 0x1c44245802b02e2)) (q (w 0x9fc29587590a5a 0x27b43a889eb0dde 0x131c3af86cd0ec2 0x19243b184d109be) (w 0x15c43aa87650eae 0x582324c9e90c46 0x5863aa876509ba 0x1d9429289e30ebd))) (q (q (w 0x39c08947578eaa 0x19243ab876681cf 0x5840f886cc8c93 0x1d8c3aa876509be) (w 0x14dc3b0875b0e62 0x1d9432485330a6a 0x65c4f741618eaa 0x1d5e16188988c93)) (q (w 0x1d6627e83350ab5 0x4f609c813d093d 0xa9244cc94d0aa5 0xfac2ac48e391c6) (w 0x95c12d81b093c7 0x243e0b2890e84b7 0xe52334c6b50cd1 0xdb425e46b5874a)))) (q (q (q (w 0x24424f4c1d30386 0x9443c34911862e 0x4414081d88f0f 0x217c1088213000e) (w 0xfc158841b0d6a 0xac40b780830a8a 0x12ec12f84bf007e 0x148c28f8909055a)) (q (w 0x26410841d983e2 0x269408e420d841a 0xe541098447028a 0x76407480ef00ae) (w 0x97c0b78083041a 0x12ec15882ad007e 0x12fc29085231212 0x119c4d441d983e2))) (q (q (w 0x45c011811a8837 0x119e0fa82b0822f 0x139207cc16b01f1 0x1c7a0b5c6d10a0a) (w 0x1d3225fc5210a46 0xc9c1ad44e59096 0xd6413086488a0b 0x178406486ba8d6b)) (q (w 0x158612c856090bf 0x26960e081cf0ba9 0x8524f6c3d107fd 0x3e24f7c05503a6) (w 0xc0c37540af815e 0xbec38540f985fe 0xac207cc0f90e5a 0xdfc1d449f183e2)))))) (q (q (q (q (q (w 0x18a42a943a980aa 0xaa6146854b0552 0xa0402681cb0429 0x7b41a182ac8c53) (w 0xec01e82b093e7 0x27de4cb855c93eb 0x156a4fcc84b0e89 0x14042ac49fb8a02)) (q (w 0xd6c19a864893fb 0xc2c34149ff86c6 0xe52500c69d0cfa 0x24240f8803f0ee6) (w 0xac40b782ac8ee7 0x281609481569407 0xd6c1ae827d0c91 0x28262428556940f))) (q (q (w 0x282e0f683390559 0x26821cac03f0729 0x21f24d0ca07135e 0x72c2d44a0d83e2) (w 0x283e19382ac8b53 0xdfc1d489ed0965 0xf7c0a1813293db 0x8ac11982ed0142)) (q (w 0x184003802d004a 0x962e08352800f 0x5aa119c2ff103d 0x4c2ea416b8a12) (w 0x521efc7d9002a 0x25c2508c46908ea 0xc1c386497181c6 0x2136426878e9427)))) (q (q (q (w 0x207a50ac1af03f5 0x28661858a1792ca 0xf7e3ec800b07bd 0x54c03481290ba9) (w 0x1d543b24a1b82b2 0xe5e01f83968eab 0x199a1ccc03f0731 0x1dc03d46678fa2)) (q (w 0x1d96446870680f7 0x7623e8c9cb1295 0xa042d441d9858a 0x2a614880a88b53) (w 0x24024a5c30313d5 0x27d444249cb886a 0x18fe161863e910b 0x16ba4a2c0111289))) (q (q (w 0xaf44d045af8012 0x27ae0e989ec9343 0x26f2451c0c11145 0xd40ee49bd86d2) (w 0x1b461f086d083bb 0x26421c2c0270709 0xf840b5499193c6 0x2a605a80a882d7)) (q (w 0x18fa1f0c5350bd9 0x3c4a245ed801e 0xe061c083848c7f 0x114a1c2c0790a01) (w 0x6fc2b54945825a 0x27b621884a293c7 0x159a50ec2bf055d 0xd220dac1b9036a))))) (q (q (q (q (w 0x280c15681b104ae 0x65c02f8158943f 0x288e09682ec9443 0x1cf2512c21b0471) (w 0x2262513c48108e2 0x41244cc8311076 0x902022c17b008a 0x117c2074a2980d2)) (q (w 0x28b609681549457 0x8e2517c12d0e79 0xca417742198432 0x28ce19682ea9463) (w 0x26d60aa80631369 0x10aa465c12d1195 0x6ac0d781f30ca2 0x28de185872e946b))) (q (q (w 0x1eca51cc30b0e51 0x1ec251dc80509b6 0x28ee51d84d509c2 0x5251ec30b0d91) (w 0x189c1a54a3f8902 0x1b8c26086e09483 0x13544064a438dbe 0x132c4024a45898a)) (q (w 0x290e5218a451006 0x52520c2511481 0x13d400a4a4589e6 0x29264658014948f) (w 0x166c525c06b0029 0x232c5254a4d9196 0x293e18586ce9497 0x294e3648a518dce)))) (q (q (q (w 0x2956394830b0efd 0x295e0be88a10cf9 0x55252cc2891285 0x1b7a51fc8cb147e) (w 0xd4a52dca3b09a6 0x13143934a5794ae 0x1ca413886c894bb 0x71c522823e84e3)) (q (w 0x2916265877c838f 0x1df252fc30b0e45 0x137c40d4a618616 0x28dc3c24a63902e) (w 0x13444014a37903e 0x298c52a84cb101e 0x514526894114a6 0x292c0e385210a5e))) (q (q (w 0x132e00788cb043a 0x8744a0c1c71485 0x166a526ca4b1196 0x28fc0b68a4d0f0e) (w 0x292c00785270996 0x166c14088be8997 0x132c47a4787801e 0x1ba45198a4e8997)) (q (w 0x1b2429386e7043a 0x7ac4f148bf8a5e 0x29361858732947f 0x202452ac4d5102d) (w 0x299626c880894c7 0xc2c3c08a331039 0x14bc29084af0e56 0x71c2658a3f117e))))))) (q (q (q (q (q (q (w 0x299e465821d1496 0x299c40484d91035 0x149c2658a3f117e 0x87452581c70a42) (w 0x137c36f44cb9196 0x299e25786e2917f 0x52534c0bd0d35 0x29ae2ab88cb090a)) (q (w 0x1b9c46581c714c5 0x292c10e823f037e 0xf6c0aa4a6b94d6 0x1b9c466878694db) (w 0x71c5358a4714c6 0x2336465821d1496 0x1b9a523c4d51011 0x164c25d4a6394c6))) (q (q (w 0x251a535c62d0b27 0x18cc317884f0bc6 0x18ce05e845f0aa6 0x3c324832911e9) (w 0x121e1ee8486928f 0x29be391802b0ff9 0xd7c1b183b71111 0x8f452483d1076f)) (q (w 0x153c243815901b2 0x8e40e288cb119a 0x4410e8a4b0c4e 0x251c00784cb0012) (w 0x28d45198592890f 0x164e10e800f0c4e 0x29aa4a3c4af1039 0x233251ac21d03ea)))) (q (q (q (w 0x293e2c98a3f149e 0x1dfa535c0210ee9 0x29ce3bd8a7189aa 0x232c10e8a4b038e) (w 0x23341858a4f0b26 0x12bc2918806949f 0x87452581c70e4a 0x29d626a8a4f1196)) (q (w 0xa7e1538511053d 0x96c0fe862d0dd1 0x28f20d8c21d0362 0xa6a0d8c1b1038a) (w 0x148c37241fd819e 0xa9e41a829e84b7 0x1c9251ec5231029 0x13144024a5d94ba))) (q (q (w 0xc2c52e4a77901a 0x292c0e388cd148a 0x2902522c8cb043a 0x1fc175825113fa) (w 0x292c52281c50472 0x1fe100800f043a 0x87452581c714ed 0x1b3a03fc07f1196)) (q (w 0x9462cd81b18362 0x23d4466807f0361 0x8fc0928a6c8363 0x5140d881bf0f0e) (w 0x292c03f88f504a2 0x2924466800f043a 0x56408780d880ff 0x98421586490142))))) (q (q (q (q (w 0x132c00480110d6a 0x292411e83d107ba 0x189c11c81c50356 0x43e10e8a4b001e) (w 0x65c0ac83b701b1 0x71427f810f1112 0x8f411c83dd07a2 0x4403f86271466)) (q (w 0x3c004821d1496 0x250203fca490996 0x1fc31887871196 0x40203fca4b043a) (w 0x12bc40a410f82be 0x28fc53a815f8dc6 0x87452581c700fe 0x134437241ab9196))) (q (q (w 0x57c0d586df0363 0x1fc51f88cb038e 0x148c0d5c21d1496 0x71c53a8728838f) (w 0x1b220e3c07f149e 0x293c0d581c70a46 0x20a0d5c07f147e 0x281a0e3ca031416)) (q (w 0x1f62128c9af1112 0xa92130c3eb0ab2 0x25da1dbc29101be 0x72c51443eb8392) (w 0x132e0bf85688857 0xac227fc47d0aad 0x23e42a9459b81d2 0xdcc27584090c63)))) (q (q (q (w 0x6d60da85d68d6b 0x55a09cc1390275 0x9fc015413b80d2 0x1f6600d85728f0f) (w 0x1512444c3731241 0x206a3b9c2c50ee6 0x10a420e48cb8616 0x161247cc3930853)) (q (w 0x3cc47986130396 0x19a24a0c2610076 0x11be241846f08fe 0x1b0c24084710fa9) (w 0x412241c7e508ff 0xc2435b4977840a 0x290626a88069453 0x2512522c8490529))) (q (q (w 0x296c3694a4988da 0x18c6318894e9497 0x1d5252dc0bd1259 0xc2c3554a5d85fa) (w 0x12ca536c9110d86 0x29d60eb83838706 0x13c1be83f7075d 0x29d62798a7487ef)) (q (w 0x14fc3aa87d1105d 0x1e0c18a86f0905f 0x14f43f94a77913a 0xa40ac4a798e9a) (w 0xf76035823907ba 0x1b2c3a484d50e89 0x564228813494f7 0xc5440f445182a2)))))) (q (q (q (q (q (w 0xeb43aa4a7d8e1a 0x14f43bb4a7f85fe 0x14ec35e4a818e66 0x14ec3be4a838d4e) (w 0xc2c5404a858e66 0x29343a64a8794f2 0xe0e2798382949b 0x143c286845f0d69)) (q (w 0x298653088108d6b 0x2a2614084f70b09 0x20a414c2611051 0x984479408384c2) (w 0x226e130889a91e7 0x63241fc261107d 0x984442418d84c2 0x16b613085ac910b))) (q (q (w 0x2372455c2611155 0x9844cb48dd84c2 0x5161308144932f 0x5231cc2610c71) (w 0x984313401584c2 0x17b613085ec8c4f 0x24fa326c2610c99 0x984009493f84c2)) (q (w 0x2e130800a8027 0x1e5a3cac2610f29 0x984324479784c2 0x278613089e08c93) (w 0x26824e2c2611389 0x9844fb49a184c2 0x281e1308a0693ef 0x2332487c261121d)))) (q (q (q (w 0x98450848cd84c2 0x26d613089b49423 0x22024ffc26113fd 0x984243488184c2) (w 0x164e1308592890f 0x1fa527c261149d 0x9840d5407f84c2 0x71e13081c68357)) (q (w 0x2042128c26104a1 0x17ea130c7f30a72 0x14e43be4a8b802a 0x14943f24a8d8eee) (w 0x204429d874c951f 0xabc05782ec9523 0x12ca54ac33d1527 0x18a44794a9786f6))) (q (q (w 0x29b4417833d1236 0x149440f4a998ce2 0x200423e86c49537 0x292e52586e2953b) (w 0x2a7e3c1884b14f1 0x2a8637484db1015 0x1b143a789c50f2d 0x204c53e83170a76)) (q (w 0x1e5e33a8785103e 0x1d0a4e2c4db1011 0x2a544174aa39096 0x135440c4a95950e) (w 0x2a9e3748aa59016 0x240c4174aa98a3e 0x147414982d9105f 0x29e216cc0fd1552))))) (q (q (q (q (w 0x14fc16c82c114fe 0x20ba16ccaa90a3a 0xfec4fb482f8a3a 0x29e641484a293ef) (w 0x2aa2555ca730d9d 0x3f428e82d9152a 0x14fc53f8a9e85b3 0xb6428e8a9f869e)) (q (w 0xb4c54342d99552 0x2ab616c851d058a 0x2a54557c51d12ad 0x2a56556851d01fa) (w 0x19d44be89a103b1 0x147416c8a95153e 0x147c28e8a6283b3 0xc2c28f8aaa85b3))) (q (q (w 0x2a843dc42d985b2 0x1b9c4e287b692fb 0x2a8629f8a7e94c7 0xb644828a6312fa) (w 0x147428f81d90a86 0x28ec52542d98a8a 0x76416c84330a3e 0x205c26987b685b3)) (q (w 0x2414525c80912fb 0x147428f81d90a86 0x1dfc269876e94c7 0x298c185877b1557) (w 0x147c0ec8543120a 0x14745254a638a8a 0x1ad43bc4a4b8a3e 0x1dd43bd877f0ede)))) (q (q (q (w 0x148428f8a4b0616 0x298c0ec8433085e 0x200435a87b89497 0x207c40587e71032) (w 0x224404b884694c7 0x278442783631322 0x1edc05e88890bce 0x19c440487e50e9a)) (q (w 0x148428f851d0a1e 0xb4c2a284330ee6 0x1dce16c81d91496 0x9fc4f0800f0441) (w 0x1d541968a3306b6 0x211e169853f05fe 0x1474531848d0ee6 0x10cc21785210a3e))) (q (q (w 0xb6452582d30a8a 0x147c52141d983b2 0xe1404142d983b2 0x25ec2ac816f04be) (w 0xec01f842082df 0x1dce54c889c870b 0x147454882c50a89 0x2a5421982d903b2)) (q (w 0x13ac22f863092f7 0x1dec3bc877f017a 0x143c286830b0eea 0x25ec318c5210a3e) (w 0x25ec0b7855c92f7 0x10cc557838503b2 0x15c452d416f952a 0x22243ff80dd0bce)))))))) (q (q (q (q (q (q (q (w 0x1f943db89150842 0x143c40482610f06 0xe5c290851f0a3a 0x2a32130c1d902de) (w 0x18c413043858616 0x18c448a83848c63 0x7640b7839704c2 0x2a443b9878282df)) (q (w 0xb640ec851d103e 0x1f420b7c16f0a86 0xc2c542855d067a 0x5be0ec816f155e) (w 0x14ec3a782c10f2d 0xd3c0ec851d1026 0x1f4128426182de 0xbfc4238a830eaa))) (q (q (w 0x14fc4258a91062e 0xb4c13081d90a3a 0x207a0b7c16f05b2 0x98618581d992ce) (w 0x207216cc52712ad 0x1e14374816f04c2 0x138c26f87b284c3 0x150e17986cc870b)) (q (w 0x18c623884810ccd 0x5bc3b9c8cb0f01 0x23243a847978a4e 0x211e1858a648fa3) (w 0x211a48ac30b0ffd 0x211e29587970a4e 0x211c4b3c4d90ef5 0x1b8a423c7970a56)))) (q (q (q (w 0x1b9a369c6d309ba 0x211c528497b8616 0x11cc33348478a4e 0x290e3608a33890a) (w 0xc2c525c5251035 0x2052541c16f14a3 0x2a563728a8d89aa 0x2a6617988bb0ea9)) (q (w 0x2a0c556ca95100d 0x12bc558c16f0f02 0xc2c4604ab38a4a 0x1b9a559cab31562) (w 0x1b8a55ac30b0a4a 0x2acc55a86df09a2 0x14944b34ab59562 0x4b41c1873692cf))) (q (q (w 0xcf42cb82ed0c1a 0x1d44378877b0356 0xbfc18a81b30376 0x259c3c1814714da) (w 0x1dd43678733017a 0x14dc4238261156a 0x13643fb41bb9562 0x1de448a86dd0a4a)) (q (w 0x1f920ddcab10376 0x10b448243838a56 0x211e29a87ee8e6f 0x1dba48ac5250e89) (w 0x10741c9896789c6 0x1ddc299877d084e 0x14943bd4ab58a6a 0x1df439b876f09b6))))) (q (q (q (q (w 0x1cde29a87770a66 0x108c01d89f70941 0x14cc3be8393085a 0x14d43bb85370e66) (w 0x1dd439b87830042 0x9845598967156a 0x150a01dcab10376 0x1b3c2ae81bb867a)) (q (w 0xec13085370d96 0x14ac520403b9562 0x5bc3f1881502de 0x139c1bf84b284c3) (w 0x23d42cb85530c26 0xc5c3aa86c1065a 0x5bc40e850d05fe 0x18bc38482950366))) (q (q (w 0x179c2f18315109e 0x149440d845f129e 0x2f40b7850f0a22 0x201c26a815e8847) (w 0x108e0b7803b0846 0x108c3da84e11029 0x9860b787fd04c2 0x1cde40c842389be)) (q (w 0x1ae24fbc84b0e8d 0x23e451d4a41862e 0x9842958423108e 0x108c26c88028847) (w 0x108e29582610a66 0x108c01d85370f79 0x1ec2211c73704c2 0x98239bc4e309b2)))) (q (q (q (w 0x149446041d983b2 0x13644fc47bd84c2 0x76401d82610a6e 0x2a5c3dc41d98f7a) (w 0x154c27183df09ce 0x1da4405862f0c6a 0xbfc26c81b30bc6 0x20040a3845f129e)) (q (w 0x2f4287850d1262 0x28bc0fa80168f7b 0x165c29b884710fa 0x3640a9880d065a) (w 0x25541bf837b02e2 0x81c259832d0b2e 0x154c27384df02c2 0x179c2f185710c5e))) (q (q (w 0x117c4a782ff0366 0xa4c287850d028e 0x2f4203853301fa 0x7643de834f0042) (w 0x7d601d82610846 0x1c04092893f14dd 0x19240f083151226 0x158c43e84fd007a)) (q (w 0x7d43fc87e90e86 0x14cc0b780fd0526 0x8420385370a6a 0x108c0ec87bd069e) (w 0x9841c2803b04c2 0x7d4257826083eb 0x2c00a861c83eb 0x21cc48542078026)))))) (q (q (q (q (q (w 0xdee05e8317129e 0x108c0fa81d91482 0x1d2a0ecc50f04c2 0x203c2ae853b0666) (w 0x9860b78a4a83eb 0x108e00580131515 0x13923dec84b0e81 0x98454d85370a4a)) (q (w 0x9840b7894684c3 0x212c3a544e58076 0x200e0b787e98a7a 0x14ec2168905101d) (w 0xccc26d874b0f6a 0x201c40187f10aba 0x129a401c26102de 0x20c39c83fb085a))) (q (q (w 0x1d1432384db107e 0x15741998337066a 0x139440185370f7a 0x9860ec803b04c2) (w 0xd7c3b4828311e5 0x19d42a782ff14fa 0x98401d89310336 0x13960b7881d03b2)) (q (w 0x66c272832703c1 0x1f9c01083170d8a 0xec1a780fd0a56 0x2074498826103b2) (w 0xbfc3aa44e582de 0x982423c32d1007 0x21ce01d84e514fe 0x1574199852b0e7d)))) (q (q (q (w 0x13924a3c5371217 0x20fc0f049f98aba 0xccc19683350c8e 0x3f44a3840713f2) (w 0x14dc01d81d909ca 0x84485494790e6 0x1394130834f128e 0x139643985370076)) (q (w 0x242e2ae8873954a 0x221c4a3c4db0f69 0x1d2c41f853d0fe2 0x20fe0b788070cda) (w 0xcd441f853714f5 0x21cc272890b0666 0x1072272c03b03b2 0x2844005801306da))) (q (q (w 0x11a423ac475084e 0x157419987410e7e 0x139453f85370042 0xd3c0ec826110e6) (w 0x1b5c01d41d98076 0x5bc0ec86e50dd2 0x35c2408a208077 0x1e141858a9a83b3)) (q (w 0x5bc268881c84c3 0x986130880b1032 0x1da417e89a10d89 0x9840f882bd141e) (w 0x19d449289310076 0xad2130c16f103a 0x2be19e82ed015e 0x199a234c2f30eaa))))) (q (q (q (q (w 0x4a272c4f5128a 0x1d6a36bc48108e2 0x1fb40f882f3015e 0x11bc24140af8e82) (w 0x13443d8446f880e 0xcf415a448389ba 0x13d44a2873c8f63 0x21ce293874c907f)) (q (w 0x21cc29389030ecd 0x9843cb853705e6 0x201426b87b290e7 0x14cc05744838906) (w 0x149c3c140af8a6a 0x1dea439c30b10e6 0x23e43b7852b09ae 0x14d4439877d0eee))) (q (q (w 0x1fc23cbc7970a66 0x9843de816f0fd2 0x18c40ac47e98f2e 0x1a411c821b0c92) (w 0x9fc30980d70396 0x1c241968a3f0b2e 0xbfc18a86c10eaa 0x149c40d866d062e)) (q (w 0x1e5c130816f0076 0x23e429584828c63 0x28fc2cb861090e7 0xc5439886ed065a) (w 0x21cc3f4488785fe 0x14e440747e98c62 0x14d43f645398fe2 0x7d229cc5390a66)))) (q (q (q (w 0x9843cb87e902de 0x1e5c29b89f68fdb 0x1fa43f6853304c2 0x1c2413f89b88f2f) (w 0x1fa617f83150eaa 0x206c18b86c10c92 0x123454187810a4a 0x1fb60b7866d0076)) (q (w 0x4b4439c4f50ccd 0x1ec417682811282 0x1d5419e8a3f11e6 0xbcc23486c10e12) (w 0x7c43368309060e 0xc2c40d803b01fa 0x210c041446982de 0x18a410a8211049e))) (q (q (w 0x1ed247cc1cb00aa 0x184c47c890b89a6 0x1b043368597102a 0xbcc3aa8a3f0612) (w 0x23ba47cc3070e12 0x184c5198a050156 0x23740318a3f0c52 0x10410a49418cda)) (q (w 0x15c414a81070366 0x1ed444485e7109e 0x23e446e82811282 0xbcc36087090eaa) (w 0x143c2888309060e 0x201c05e866d0076 0xc2c40d817d0fda 0x1fc414980fd05ba))))))) (q (q (q (q (q (q (w 0x1e04234874b0a7a 0x9843fe87970fc6 0x1e740ac446982de 0x28cc2d78063136a) (w 0xbec36087090c92 0x22ac440875505fa 0xa4c2ae8337065a 0x11a407e87590cda)) (q (w 0x5bc01d82610f2e 0x86c32489b88fdb 0x184c0d980690472 0x28fc2cb827f052a) (w 0x1d54384884f065a 0xbfc18a86c10bce 0x1fb440d8317129e 0x19b401d850f0a22))) (q (q (w 0x1e5c3f180bd0ffa 0x11a6234816f04c2 0x72c33384f50b09 0xbb41408613025a) (w 0xcf446688f30b2e 0xbcc36087090eaa 0x206c3368309060e 0x98401d830b0a23)) (q (w 0x11a4407853b0e96 0x212c3c047ed82de 0x203c29d874b0fda 0x11a6130816f08d2) (w 0x2be29a80af0eed 0x1fb623485250905 0x23e63a882fd0d55 0x2bc0f8887d0fd9)))) (q (q (q (w 0x98407e803b08d2 0x11cc242873c8fdb 0x208629288208e7b 0x1fb623485370fda) (w 0x1f924a0c2f310dd 0x83a4d0c7750616 0x246c14081cb009a 0xbcc44e876711e6)) (q (w 0x18c4e849b58616 0x18bc47985530502 0x6cc2f187510de2 0x117c4a788c9062a) (w 0x14344da8783028e 0x29b401d82930a1e 0x2f42348537149a 0x1832464c7971342))) (q (q (w 0x1400786710616 0xc2c37a49b5801a 0x1bd43e887828deb 0x26d4464833d0deb) (w 0xa4c3f68a4d03e2 0x11a429b82610076 0xa0449d800a8fa3 0x1fb6479812d0396)) (q (w 0x165c35882ed0be6 0x1c143b088cd067a 0xc2418382f30d7a 0x1df43a38a610616) (w 0x14cc130803b0fa2 0x187235ec4690a6e 0x28fc17686b10fda 0x1c043ae833d0b2e))))) (q (q (q (q (w 0xc1c17986b90ffe 0x1d0c3bc83090616 0x98401d86bd0ff2 0x1af623485370a66) (w 0x1c163f982ff0eb5 0x98435e884b1041 0x27323a1c4690a6e 0x1bb4034862f04fe)) (q (w 0xc5444381b30bc6 0xdec0a3845f129e 0x1cfc05e87430e9a 0xec287850d1096) (w 0x1af429b879704c2 0x14dc1308aa308d2 0x1af44fb86bd08d2 0x98423485330a6e))) (q (q (w 0x18ac1fc83de86f7 0x55409681290baa 0x23cc0cc828100c6 0x2a743868769147e) (w 0xc2418382f30d8a 0x11a624986750f0a 0x13e2286c5110f01 0xfe404f80950b6e)) (q (w 0x20a42ab8525094a 0xbcc354451188fa 0x178e47c85b78612 0xd0c19e8511132d) (w 0x157419e85e312fe 0x11a428680af0a4e 0x5bc07e82930a9e 0x1432057c37b0076)))) (q (q (q (w 0x1bd21a1c7810616 0x255c48184698526 0x24c440e40af815e 0x11f427284fe8a1b) (w 0xbcc36087090eaa 0x5bc3c08309060e 0x11f441f84fe89cb 0xbcc35386ed0e62)) (q (w 0x14dc3998309060e 0x18be057837b09ca 0x18bc52685370ee5 0x2072057c16f015e) (w 0x240c3b0462f924a 0xd0c299877d05e6 0x5bc057862f0076 0x1394299899e8687))) (q (q (w 0xd0c542830b1522 0x2762057c37b015e 0x1b021a1c4270336 0x22ac3aa851105fa) (w 0xa4c2ae8759065a 0x1b02213c81d0cda 0x206c3f483170336 0xec07e8631084e)) (q (w 0x2bc1bd816f103a 0x2bc0b7881d03ea 0xd0c2bd874c82df 0xbf435341f58a4e) (w 0xcb445587310a22 0x191c149855d0eb2 0x209a0fac84b03ea 0x1bb4353832d04fe)))))) (q (q (q (q (q (w 0xbfc18a83170e62 0x1ef442581f50e9a 0x5bc29b803b01fa 0x27dc057837b04c2) (w 0x5bc299853704c2 0x141c479403b815e 0x5be4508682815f 0x20720fac0c50c19)) (q (w 0xa41054261955e 0x14408b8119028a 0xd0e16189f0822f 0x9821bdc03b02dd) (w 0x14741bd4427905e 0x74c02f802e89cb 0x27d44cb85ac8a23 0x20c4cb80f48af7))) (q (q (w 0x1c2405787548c5f 0x18c6336830705e6 0x3340628a350c25 0xbcc31887090eaa) (w 0xbcc3aa4631860e 0x1b0451986308d7b 0x18c601d869b0612 0x1e0437ac8cb0a72)) (q (w 0x18c44654743884e 0x1ec2318c4270f02 0x1d5403f88e903f6 0xc1c17986c10e12) (w 0xec34d80ef0612 0x1e0413087430c62 0x233c3094631884e 0x15ea3a1c5a90502)))) (q (q (q (w 0x3bc54c457b8586 0xec34d82c30dea 0x33406286128deb 0x1e5e0c881130ee7) (w 0x109c3c086f50c61 0x1474543442784c2 0x2408683888c63 0x1514290825d0842)) (q (w 0x18c428f8393086e 0x2a42086c42709ca 0x434542830b0a3a 0x13843db410d884e) (w 0x205c185851d0dce 0x976086830b0a3a 0x2c00980150bc1 0x148435a89a08843))) (q (q (w 0x13863c1851f0ef6 0x18341e7846d0015 0x23ec4d684a713da 0x11a452784e10ef2) (w 0x10dc28e8a6d14ee 0x109c3bf84e50c62 0x25e4086825d0ede 0xb5c4ed410d84c2)) (q (w 0x18c428e869d04bb 0x434213803b0616 0x10de0c8808284c3 0x2a02270c0130c29) (w 0x984341887113b6 0x43608684270076 0x74e0e981c30c25 0x98620e83931215))))) (q (q (w 0x2052272c0cd1165 0x206c292880704c2 0x14ec40787810616 0x109c3a5853d0fe2) (w 0x29443c04261821a 0x134c40a4631821a 0x10d43da8631100e 0x1d2c29e87f104c2)) (w 0xec213810d0d36 0x21b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019703812),(3,296760788041313190439944448717391366594693),(5,14631403653),(9,14631403667),(10,14631403683),(11,89070240825456),(16,8154023897059201384501),(18,1891547581784653856),(21,3570132465858263811203232050970677),(24,153933775577095),(29,7986389017),(34,10330613552982870114321),(35,51343196109873635959484802685452058630),(36,9740205152083120300036),(58,14942214005766452543494),(61,12550676639),(63,1035930730243580061),(64,65893984305373307922112576),(65,95668115996806),(68,1441187619047350281),(84,15237393441090730926099),(87,544750141319921844904694808710),(109,1947304459941199242945950717706246),(114,103374594995273491332653087),(115,55616491376532992417751176),(122,968378385838825631),(123,819742003801809042),(124,138550546104379),(125,4320608862524291282464005604655240),(134,105561170305077),(135,10330460425648139870228),(139,4381473423100591276289134458617989),(152,8080516166485946712196),(156,1531270608053346333),(157,8117346601489736564869),(158,1585320400517308437),(162,105015240040582),(163,37783396411918896077242388),(164,100065961246871),(166,65289410679062857581273236),(173,1585320401322631191),(175,136354744041584),(176,1523770),(181,37726371512884956802973384372658518878577282498566),(183,1135012669414613016),(192,12953542768),(193,11806208975237504245777),(198,1013405584475758726),(213,102815948365981),(216,1116985074148745256),(218,17614096554156082120614530692296097798),(221,77076068480919862084280360),(222,11363649242107861958661),(227,56524071293054690715107462),(233,9150616477794412150904),(236,7859236319437289300101),(238,1582191373794258791636246970105860),(239,130869429954477903000576008),(240,544757697216952384430357291049),(243,10847144907794660253730),(250,58034416793731346417614912),(252,8523364146486831284386),(253,1035923583082487970),(254,828761848245624985),(255,126456052408487),(259,123159933714528),(262,828755251310133393),(268,6494042138999314997388),(280,100063678742569),(281,139654888644661),(296,7121285486748617646214),(297,1076457628526428294),(300,131403183644834),(301,99517077585960),(302,136903627448473),(309,9297933700459605139497),(312,810740296265924657),(314,1582186420220897410657437207363590),(335,1396149973036613654),(339,1860020734655774742),(340,2535593386950121762498449059921942),(341,104465954168967),(359,833265447134494760),(364,139652272488501),(372,968378385838825619),(399,12617964804669589348377),(400,136903627710648),(401,11437512782895235981337),(402,193137991266184144307630505990),(407,14794640053176776130566),(417,1040432130579177622),(422,37783433413511580186583125),(426,138554371768541),(432,7121298991500185829529),(435,179227241136199),(437,954875284611965060),(438,109412279795844),(444,11953940561512800755716),(445,1135012669415153717),(448,9298118388183951843461),(449,138553834045524),(450,13422764073),(451,179227241021511),(452,68916741666347340694356100),(455,463041867043928677747883294852),(456,1576312102422495262),(458,14362935495),(459,15436677319),(460,15436792007),(468,8449545644995675234437),(470,17114341563),(475,11437512780695071825939),(476,3383611),(477,923326993851793540),(479,869299743993495686),(480,986377388634980484),(481,89070240825423),(484,1531270607986597908),(485,1531270608053706772),(486,125357278396474),(494,61963942288379895728021637),(495,17047437516),(496,544986138285875268),(499,114912656949392),(500,774708206148550700),(501,869294245496037524),(506,12396716465226405969936),(507,972890232943943813),(510,8449514108801221181593),(511,123159329734800),(513,1531274456948449348),(514,10330613552982870097937),(521,12618104422856248696902),(522,240188780772717486579109855257),(525,12544348967910376710164),(528,125358956970084),(529,119861130395734),(532,118211795820742),(533,8707655931444424056965),(539,6420192104062886551686),(552,56220954281838906400981132),(563,1040432681274597526),(564,138551351525429),(567,121510330073116),(570,1013431426824724693),(575,1135028616427438108),(577,15302459513),(579,8265010642565909995677),(580,106115422715932),(581,102265051390005),(582,140203236122793),(584,1121523315238314134),(586,84628386469267435451236372),(599,15301812265),(604,14499438109751106387972),(607,16710795316),(613,1012664271464551554390421651462),(624,8043699239531991564312),(626,59243748473242993885773957),(639,139104060448925),(640,16040902830),(641,17047609535),(642,869297544769233072),(643,8117346601489669456017),(646,139654621216887),(648,567035781593571926162277466245),(664,7416419876731041923217),(668,136354878636151),(673,837761894030155816),(687,1556592),(688,1148522370128240802),(689,130857387614409),(690,7416419876731041923225),(691,14647012050793696116740),(692,15089787958356128956422),(693,842268249215500451),(694,824258248752439446),(695,3514709),(696,3547417),(697,193140408490553001469529890820),(699,3252489),(700,3350793),(701,1148518521636069520),(702,14462598659850004201478),(703,14610172612439680614406),(704,58337054131054968615149713),(705,3481969),(706,8707655931444088512657),(707,11474406286437630132246),(708,3350805),(711,3449113),(712,18858582134),(713,8523265059597843718301),(714,3219739),(715,104466155282579),(716,1582191373794443236556237485244420),(717,828762947891437715),(718,3186983),(721,11252865191024542220294),(724,6789181034780523896965),(726,7010586999660439797894),(727,56221544649715656646959237),(730,3547447),(731,102265050898485),(732,12751929368),(733,756693807639068712),(737,1445708812874547232),(738,3547457),(739,3449161),(741,3219781),(743,3252551),(744,1463722111738232862),(745,14499618272979467206722),(746,139648849559684),(747,14610298737421724516418),(748,15053020595190753755202),(752,1026909785281298532),(753,105565599793205),(754,102262970908725),(756,3383639),(758,6899906537418279641241),(759,729668911339962396),(761,1035916984536039526),(765,963859390498111574),(769,3514721),(770,119860996178004),(772,3416421),(773,810737003167514676),(774,864780198695960640),(776,819744202422255670),(777,1116981777828708472),(778,729666712316706840),(781,1134996176338190460),(782,1008895386771816544),(786,11437512784544503603222),(787,58337570675921678262050950),(788,828757450534559877),(789,62870636635070970534658181),(790,140200283398314),(791,77076953929147253422948486),(793,309521886043776930732528926745),(794,986394433817075869),(795,71636086715060426458071173),(796,58337570702943275355152518),(798,186923151433795),(799,7896030721796641939608),(804,869290396399935622),(806,57430765657770061112615070),(807,106115691372688),(808,6494033130150792765585),(809,16711122996),(810,2089135),(812,421969742677092898114105378711087295365124),(819,136354073247864),(820,119860458913820),(835,1139532214243139642),(838,1116978477548445755),(855,1135009371148746817),(856,12752183431),(862,102262634979381),(872,2292174757820739162940200003551238),(873,109962438058024),(875,121510330343571),(893,93393098625440303915671572),(898,1135024766324490293),(907,9150400301163470823544),(910,119860459110452),(923,125357748330537),(926,1139532213974704182),(928,117659958976631),(929,5030493195932348730587519055364216),(937,153933305774087),(938,12483231802),(939,8523220013705361301640),(940,140203236270255),(946,1139541012483276844),(950,1531274456545263635),(953,9150314730021503279224),(963,32071134673644622428321234520367431733),(964,138555176222820),(965,139104864895076),(967,12544222866021097381913),(969,2810137),(970,7121271975400248180870),(971,5030493192607359946244923663122552),(972,1531277205727518740),(974,7822230220408129495172),(975,136352395354232),(977,136352394838070),(979,119860459012136),(981,193520556802127),(992,869295894964731967),(994,186922681524244),(996,104466155430061),(998,14631403632),(1002,138553096503420),(1004,193140408490553005318760169481),(1014,5131912674613304931494914186854533),(1025,102262970974261),(1040,139100435718198),(1041,15436030053),(1042,15436906617),(1044,1013405584475791494),(1045,71333670855769177309012108),(1046,3416373),(1048,3416405),(1049,1582191371073917402547305542893572),(1050,3383607),(1051,869299193835290793),(1052,3088695),(1053,3416445),(1054,193520556695584),(1056,819754096349077556),(1057,104466155298973),(1058,3514649),(1059,9408708777331703873589),(1060,2793781),(1061,17114341559),(1062,10367507065323370291225),(1063,3547445),(1064,8264956585624875040796),(1065,120960977461407),(1066,869295893890867341),(1067,3449209),(1068,855785096552325267),(1069,1589821251701588036),(1070,2089023),(1071,68915450169053607925415964),(1072,2150158270771006118235229424582662),(1073,292170473846215003929512673288),(1074,292172589650934328110566522900),(1075,106390084321065884673318929),(1076,977391630326628438),(1077,12147720276),(1078,12618117933655130808342),(1079,837758600931737658),(1080,833258850064728128),(1081,9335169524311380041848),(1082,8449401514412490408072),(1083,797230050293841964),(1084,7121258459103539544200),(1085,12544222866020157857812),(1086,127008023060646),(1087,1531271707766587412),(1088,869292046204256390),(1089,828762948092846230),(1090,828762947555868816),(1092,102762421292397422382063641),(1093,11437512784544503603238),(1094,1139541012483776624),(1095,116556353404969),(1096,1387138925356941332),(1097,136902687924377),(1098,1040450275608436886),(1099,88521357598816),(1100,15385147566806989971476),(1101,842261651340263558),(1102,138550008356917),(1103,8707705472689861066915),(1105,3136315816840481808389),(1106,3456776132010745021350751262423750070174351364),(1107,869297544769233046),(1108,37783433354953238614933524),(1109,1148524020670529670),(1110,138550612820068),(1111,102266124640309),(1112,25233924183),(1113,59243748473242993550229637),(1114,25233924151),(1115,6899911046515867852950),(1116,140200283332778),(1117,1148520721666203798),(1118,136351589564536),(1119,1026913082138304612),(1120,138546787590185),(1121,106115422871725),(1122,869299194036609193),(1123,27918278774),(1126,842268249014116476),(1128,105565263790144),(1129,105561237266496),(1130,99517345857580),(1131,11437512782895236112425),(1132,25233924179),(1133,864774699727937560),(1134,1148522920890466438),(1135,8707732492637753811089),(1136,1950088878778253332),(1137,51513264203524986388969750141889331220),(1138,1135030262943187009),(1139,1135009369000779821),(1140,102816619552941),(1141,3925393994790513550715408113581772389744844816),(1142,842259452048605331),(1143,127008023060630),(1144,102816619421853),(1145,6899906537417474179206),(1146,104466155413667),(1147,55012803243485373355442204),(1150,12618104422856248696854),(1151,98964436025403),(1152,8523368657784315240601),(1153,17114292407),(1154,127008090284233),(1155,118761685704857),(1156,127006882062505),(1157,1117002666804650085),(1158,1013430327178862752),(1159,797232802361991302),(1160,138551350435869),(1161,106115422937242),(1162,139100435546166),(1163,968375087236694169),(1164,12483649703),(1165,76169337240737896247361660),(1166,8707786537483153735837),(1167,855785096552456355),(1168,12544168821175362166809),(1169,968378385771602073),(1170,139653412757623),(1171,1531332181376016404),(1172,12544240884268099248148),(1173,12544240881519320178708),(1174,10330613566177009647636),(1175,972895730301067417),(1176,139650191532151),(1177,968375087236694163),(1178,15502729255),(1179,12987016787981905764384),(1180,1040435979876753577),(1182,12986944727638283100185),(1183,869292046472691846),(1184,6862918458832794951733),(1185,11437373172956055093273),(1186,120960977428637),(1187,1117002666804551721),(1188,11363649243207575085076),(1189,125906564653101),(1190,1531291499445788692),(1191,12544348973407935283220),(1192,102266662002753),(1193,1031430429688012948),(1194,10330559516384881221640),(1195,139654889734197),(1196,139652809531549),(1197,139650124423209),(1198,139650460000321),(1199,17047134332),(1200,119860459159610),(1201,139650056855581),(1202,17047724132),(1203,900825486711062569),(1204,139654956646521),(1205,17047027833),(1206,11437512780696078565398),(1207,17047691316),(1208,84628386433217747979804692),(1209,139650124808313),(1210,17047724084),(1211,84626615338612293112111126),(1212,2089190),(1213,1134999469436608552),(1214,138551887888485),(1216,8523251547150365302934),(1217,250093207596888775321025060889),(1218,12618104419007823659030),(1219,1531291499445788740),(1220,837761898056687656),(1221,2810197),(1222,62870636635070971071570060),(1223,3088727),(1224,140200685731974),(1225,35666780080896418228256788),(1226,1013428676904353937),(1227,1148522920622030982),(1228,1121502421899878560),(1229,1148518520494489624),(1230,105564391546944),(1232,1135023667215499317),(1233,127008023060633),(1234,1144013822497169554),(1235,869295894494970001),(1236,1531274456680013844),(1237,1062975419295572137),(1239,869295894494945425),(1240,20871848054),(1241,11437661434118532382758),(1243,17114644673),(1245,12581116343169574944788),(1246,6287752498754880331020211216056324),(1247,6383294111765882896529),(1248,6789163018732611969033),(1249,12987016787982039982112),(1250,1135032458745028649),(1251,1040435979809480854),(1252,9298226489421435977940),(1253,1040449724912951449),(1255,8449437544859045273766),(1257,828755251310010501),(1258,774711503005556780),(1259,102763306790158905553362969),(1261,136903627571353),(1262,120960977199261),(1263,118780098020886115820675078),(1264,1148524019731210374),(1265,842268249416843427),(1266,5030515483991470279207996773105816),(1267,12483076154),(1268,8523427179288354660498),(1269,69219268219614930226249861),(1271,8449514110450958409861),(1273,1148519072331587753),(1274,12349530247),(1277,140203169136814),(1278,17114644654),(1279,9408708773486836031622),(1280,1135012671294472216),(1281,101167352037535),(1282,8117409651884117090444),(1283,7121298997547499757702),(1284,139104060285085),(1285,842274297670394025),(1286,1040449724912951465),(1287,869297544769233062),(1289,139649519984693),(1290,1035923583283822759),(1291,17046667364),(1292,139644688146485),(1293,628940037776913479627451900052),(1294,869299193969320086),(1295,628931575259332240216985731235),(1297,120409275457693),(1298,6899875013320668119180),(1299,995412627852337206),(1300,963856087936147509),(1301,12544348973407935168532),(1302,8117553783565672751244),(1304,869297544165146778),(1307,139654889734324),(1308,98964436025409),(1310,12147687536),(1311,1040434329870999715),(1312,1008892086827352117),(1313,1139547059998621724),(1314,1535756613347213332),(1315,1135032458745356329),(1316,123709756498077),(1318,1135012671427887157),(1321,1135012671294603304),(1322,138546787426345),(1323,792357794110791564582921420848),(1324,11437373172956055117849),(1325,84628386424216047893815318),(1326,102262634881053),(1327,1008905280966885441),(1329,76776087731485976779358327),(1330,1135032458745421865),(1331,125355600846960),(1332,9150269673679700271125),(1333,66800973817955370804969525),(1334,138551351279669),(1336,105559894786089),(1337,125357210992681),(1338,125907840114821),(1339,138551351410741),(1340,8302025743846253764742),(1342,139654889570357),(1348,623990696098600490140888703121),(1350,136347495735337),(1351,125908309475412),(1353,7896062250293575213208),(1354,136350717116517),(1359,77078319280959727413944373),(1360,1148554807130169397),(1363,17047519400),(1364,17047691432),(1365,109964048506944),(1366,136354744041592),(1367,139654688407605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229a130c2d50d3d 0x9842a2442781de 0x147c53142618076 0x14741308445088e) (w 0x98601d869f0a42 0xec28e869d1542 0x147454f82608c63 0x43431882d513b6)) (q (w 0x6740c5808284c3 0x44c04c83628c63 0x98440e40998166 0x1bd6086884b0d6b) (w 0x1ed23d8c55d0d69 0x1fc440384db120a 0x1ef637a874b0a7a 0x14941a788710dca))) (q (q (w 0x984086803b0d36 0x1f4443489468fa3 0x201c1a788710dca 0x1d2c29e810d0a4a) (w 0x98401d869b0dea 0x1fa629387e28fa3 0x1ef613085250f79 0x1fe6372888106c5)) (q (w 0x1f443d883370f7a 0x1ad433687590c62 0x434130803b0d36 0x213c4a487f88f7b) (w 0x434287840d0bce 0x11423fcc2610cda 0x26436080eb10aa 0x22ac3fc80b3017e)))) (q (q (q (w 0xdcc3d88337065a 0x1fa43de88690f6a 0x1d2c29e87f10fa2 0x18c429288070dea) (w 0x19b408686b50eb2 0x26601d82610d36 0x26440d88470f61 0x266130810d103a)) (q (w 0x264407853b0f45 0x137c04cc10d04c2 0x9861618980821b 0x3bc08683430dd1) (w 0x1a7c29a87f51262 0x43640c80990076 0x8ce3b485250465 0x1da2228c4e30f71))) (q (q (w 0xbcc340453b85e6 0xec292816e8d6b 0x136c482868882df 0x14d4348816f0d2a) (w 0x1fca0b7c03b0132 0x1bd63bb830b0a4a 0x4523acc0990a6a 0x23cc066804b0322)) (q (w 0x29dc338833d1236 0xc2c292846914da 0x5bc3ac80ef021a 0x1e8c2928a4c8f47) (w 0x259a3d1c0990a6e 0x5bc29b87331202 0x1d663ac87a30132 0x14d43d1c4d90fd5))))) (q (q (q (q (w 0x1cda3d8c7590132 0x20a3dec0991202 0xbac176821b024a 0x1fe626c87448fa3) (w 0x5bc04c85370f7a 0x1d6a0b7c7b10eb2 0x1d6629a87411206 0x1a9c39e818d0945)) (q (w 0x156427e89070c8e 0x14dc18482f30eb2 0x141a0c6c10d0132 0x1bd43d1473d890a) (w 0x1a6237ac0990a6a 0x1d6604c803b09be 0x10d404c85250e6d 0x1cde37a816f0eb2))) (q (q (w 0xf3c1ea8007005d 0x1a4066800b0a0e 0x23cc092812d0096 0xcf431682ed1236) (w 0x29dc5368a4d0ce2 0xc2c3ac873708d2 0x1cde08680990a6e 0x10d43b784e30131)) (q (w 0x1bd40b7803b0d06 0xcf435a416f8e6e 0x138235ac55d09c7 0x1fe2270c00b002a) (w 0x26429b884b0a4a 0x5ba37ac10d02de 0x1a3a39bc10d1096 0x192449f802b03b2)))) (q (q (q (w 0x1384092861511e6 0x121c2cb88e90d62 0x19dc33d86351226 0xbfc18b83150d02) (w 0x76634e8333069e 0x5bc29b867f0dea 0x121e01d8099021a 0x1adc37f81930c71)) (q (w 0x1fcc3828317062a 0x18e40778a1c8c73 0x43419982bf0556 0x26429a816f0dea) (w 0x289c39f4639890e 0x33403481590042 0x164c0c985970c22 0x1cc435386ed065a))) (q (q (w 0x14dc17f8317062a 0x2640b7834f021a 0x14dc24386390e9a 0x11d2243c6f50132) (w 0x128c010873f121a 0x19fc3a684310342 0x26429b803b0e82 0x1bd40b78487069e)) (q (w 0x1fb430a416f8e6e 0x28fc2cb86b105da 0xbcc33b867b0d02 0x5bc33c8309060e) (w 0xec08684e30076 0x11d6086803b1336 0x1b6c0f882c30559 0x121e04c853502de)))))) (q (q (q (q (q (w 0x121c19e82f30eb5 0x43404c85350eee 0x1cf43d3448788ea 0x16ec09688f3019a) (w 0x1b342cb82ed0d62 0xc1c17986a10d8e 0x9844e386cf0612 0x11d424380ef02de)) (q (w 0x5bc0dd810c89c7 0xd0c271816f0d9e 0x212c23a848701de 0x135c04c41bb821a) (w 0x19fc4d18739122a 0x26429b87410076 0xc2c3bb41bb8376 0x26429a81bb0fe6))) (q (q (w 0x11d4507870488eb 0x1a4436d82c303e2 0x5bc04c85350076 0x109c4c444758376) (w 0x1b9c18586cf057e 0x6ec0b7803b0cf2 0x6ec1bd42bf88ea 0x3bc16182b086f7)) (q (w 0xafc0f8847506f6 0xacc07781d886f7 0x7c41bd8333057a 0x43404c803b057e) (w 0x29320ecc4750376 0x26429b81d90376 0xc541b086ec8567 0xafc1968730857f)))) (q (q (q (w 0x191c246863105fe 0x1b2c0dd874d0566 0x76401d867f02de 0x6ee04c8537021a) (w 0x7660778431083d 0x1a0c01d86b50219 0x764086884b0076 0x2932086c1bb08ea)) (q (w 0x19fc0dd8431031a 0x43439987410076 0xf9a0c6c0990a6e 0x128c25383cf134e) (w 0x268c0c682d10342 0x1d0433f86cb0862 0xec0b781bb021a 0x1b82086c0990a6e))) (q (q (w 0x43404c853309be 0x264299810d101a 0x1d84179877c82df 0x249407782c31176) (w 0x1a5c29b874702de 0x43429f85390076 0x249442580990a66 0x43429985370e8e)) (q (w 0x70450f403b8132 0x221204cc2b903e2 0x3342fd410d8322 0x33430d416f818a) (w 0x42c086418d818a 0x436557872e8217 0x20720ddc3090d89 0x216c49b410d821a))))) (q (q (q (q (w 0x31c069861283b3 0xafe291881c8567 0x11a4396410d821a 0x2504305437b92a2) (w 0x1c4417a86ea884f 0x25ec3644475915e 0x1cb418786ea890f 0x9ac373448d913a)) (q (w 0xdc4c2865a84d7 0x25a408640378066 0x1752253c72f12ae 0x278c47980e90b52) (w 0x19d43b4870d0562 0xb0c0f882f3060e 0x33430544e3894e 0x138e271872e8a73))) (q (q (w 0x71c07485a90bdd 0x1a8c15889e313ea 0x7c418483070bc6 0x129c271872f0586) (w 0x118405f89a8894f 0x129e253878489c7 0x129a2c9c52f0891 0x207a086c10d12e6)) (q (w 0x17be36285290622 0x184606380d30c19 0x7c415685030975 0x43625382bb021a) (w 0x3409489bf0105 0x11cc24283de894f 0x18e6479853a8a07 0x285233bc18502a1)))) (q (q (q (w 0x95617582ad04aa 0xac408485030a0d 0x23c4041807f03f6 0x284c33a82550672) (w 0x207416386bd0376 0x1cbc4ab896b021a 0xe5c212407f8f0a 0x20720ddc0ef086a)) (q (w 0x43440986e9099e 0x150203fc07f0a46 0x95643681fb931e 0x44a158c185086d) (w 0x20a163c0570322 0xb1c0898339830a 0x188221ac051019a 0x73c30644378c06))) (q (q (w 0xb1c19c44cf8382 0xdfc28889ea8673 0x72c0f6820a8a23 0x14028843504f2) (w 0x1a5e5148720886b 0x1ac617b82f30d49 0x44c19c88b70a75 0x206219cc6750586)) (q (w 0x174288880b0982 0x82c13c83488a23 0x7a416181bf0bda 0x14442ea891f1426) (w 0xce407680e90586 0x20a19cc78500ba 0x6fc10582790502 0x31444185d4837f))))))) (q (q (q (q (q (q (w 0xce4084820b819a 0x101c18484490d8a 0x6ec1cc88130586 0xce63c2810d00fe) (w 0x10fc1a4c4cd0f71 0xce440e88130fce 0xb0c0854339821a 0x1e1419c872f0bde)) (q (w 0x164c02e811300fe 0x1cbc161810d0376 0xa6a085c07f0672 0x42c074843f934a) (w 0x1fc19c872f0586 0x17540f482108217 0x31c06989a50893 0x1cbc2c9805d0216))) (q (q (w 0x1fc0dd82c30672 0x48c058407f821a 0x1ee426488188217 0x434409807f088e) (w 0x4360b8811480ff 0x19da08ac08f0939 0x31408c4123824a 0x45c1b641bb81d2)) (q (w 0x24bc49982611106 0x45e0f882c301de 0x9860f889e90ead 0x31e06380e90231) (w 0xdfc08cc1d709c9 0xdfe22f8a168673 0x432272c0e90ba9 0xfb44c2849f01ba)))) (q (q (q (w 0x2cc1d583af0716 0xdfc1f0840b06de 0x186441886170bd2 0x10042a086210c06) (w 0x4363fa845109b2 0x202c119867511e5 0xc2436284d90e1a 0xc1c02c881d0f0a)) (q (w 0x1fc483810d08a2 0x1e14400881d0dd2 0x4364ad872e80b3 0x16640e86e900b2) (w 0x64450986750c71 0x284a119c2c3023a 0xbcc2ea87690bda 0xb0c0dd8233019a))) (q (q (w 0x1643c283090d8a 0x1741a441bb80fe 0x207402c88130376 0x1741ca84bc8467) (w 0x8cc0f881170376 0x45e02c867500fe 0x71c2b6809909c9 0x1ee4266881303e2)) (q (w 0x266028805700ba 0x1fc16180c7087d 0x6ee08b872f00b2 0x26940dd80d30891) (w 0x16403f82c3018e 0x1cbc04c81170e5e 0x207402c82c3022e 0x147c40540598cea))))) (q (q (q (q (w 0x1f9c557805880ff 0x1f9c02c85230e5e 0x14bc39782d900b3 0x23408a405980b2) (w 0x2660b4834a811b 0x7d2063c0eb11d9 0x5cc26540eb819a 0x31e06280c6822b)) (q (w 0x4ea029c0530671 0xb41d54117819a 0x71444f402d8712 0x1ac23980128277) (w 0x86c04c815102a6 0x314094859705e2 0x5a60b681328133 0x77205bc0b70ed9))) (q (q (w 0xbe4377416d8522 0x5a417841738e16 0x9e4512416985d6 0x6f606081bc8377) (w 0x5fc1a9808f093d 0x6f4424840e811f 0x79a0fac0c106ee 0x11cc08b41e7834e)) (q (w 0x7240fe4117825a 0xa460e4829a8467 0x33c35c42d991ca 0xb343ff831105b2) (w 0xce62e6838685b3 0x12141a4c4f50aad 0x45c1bfc3df0697 0x1da446680990baa)))) (q (q (q (w 0x1e1418382f30e1a 0xdf401740998a9e 0xc2404c86c486fb 0x261202cc78500b2) (w 0x1644ba40998672 0x1644ab810c80b3 0x1b14119870c821b 0x1ba41668311061e)) (q (w 0x207c4ab872f021a 0x255a086c78500b2 0x43440e896f00b2 0x1e34490868480b3) (w 0x12ca086c36906ca 0x172c1bc4339924e 0xda60d3859886cb 0xe1e08389c106a5))) (q (q (w 0x28b21c4c5a304ed 0x10c08343af88e6 0x102e020820e8087 0xfd402485790bb9) (w 0x41c04583c9073a 0x2512045c40f093e 0x79439343c988e6 0x19ac2c8803083cb)) (q (w 0x112625c8658887f 0x1146083801d081d 0x9cc1f985c306a5 0x32406a85ba87e7) (w 0x12ce35086c70356 0x92265c2450711 0x5f4202826f0b1e 0x26143c98102804b)))))) (q (q (q (q (q (w 0x101606a861a84df 0x10a272c1ab0e2d 0x6ac42f40438176 0x1b02288c6bb0e06) (w 0xdaa29dc70909ca 0x10143614027804e 0x10164bb829e86d7 0xba2b6c0dd11d9)) (q (w 0xf04099457987ae 0xbb417580ed035e 0x33c06982af055a 0x34e42c82ab0536) (w 0x1b1c0ea81c50b75 0x7040e783e88267 0x1c0a099c1330392 0x186a0d7c6bb0466))) (q (q (w 0x31429c42ab8382 0x3c6078810a8a73 0x4a085c0c911ed 0x226a2c7c46d08f6) (w 0x164e0a9859180c6 0x168e094858f02a5 0x54c03481290c15 0x5522ddc1ab02b2)) (q (w 0x3241b545c39052 0xb9c0a8436b8d86 0x281403580128b97 0x177602580a08b9b) (w 0x105a1a4c4790691 0x1004071829f126a 0x17b6279871c882f 0x119623284f10aa5)))) (q (q (q (w 0x184a278c52d0e55 0x4ca31cc15900d2 0x6ba069c0d310b2 0x8ca33bc2cd0a5a) (w 0x5cc3548233859a 0x1a161a782f906f6 0x1a86384853b0521 0x5e60bc827306a5)) (q (w 0x1ad60ba80b90201 0x1c9225cc4b90545 0xd3c1bd46bd8a4a 0x14e6067853886f7) (w 0x1892370c03b1115 0xaec42c46258076 0x6fe00781be8deb 0x7820d7c2cd035d))) (q (q (w 0xec43241e18402 0x1c5e0d58a1a8e0b 0x1a120e3c9f5038d 0x1dc00346858622) (w 0x1a161878684800f 0x1a0bfc17f07e5 0x134435e4007877a 0x18e63b9863887e7)) (q (w 0x1af629285290e49 0xe5a079c0f311d9 0x10b444a4397885a 0x1cde0f882b48e4f) (w 0x18720e7c1cf0555 0x562155c0cb01ae 0xc3c376473981ae 0x18c2e586508e7b))))) (q (q (q (q (w 0x170e03585c28b97 0x114a278c30b09e1 0x7a430947418292 0x100e22d84028e8f) (w 0x280222dc3090e59 0x9a3acc34f0a5a 0xc3c473402787b2 0xc4422d417382e6)) (q (w 0x116e2c9815687b3 0x32450285910b45 0x135c37b4591801a 0x168e2dd86ea8b27) (w 0x1f4436045bb8d4a 0x1d86291866d0e12 0x199a3b6c52305c1 0x1614026863707ae))) (q (q (w 0x6ac51182eb0c26 0x1b041408597052e 0x148c3b086a10e12 0xa5c291853a852f) (w 0x95629a8254852f 0x218229dc56105d5 0x120a2b0c7910cb6 0x1144001465b8a5a)) (q (w 0x186405485711062 0xe4ef86170c46 0xdf2054c76d0535 0x207426e87b9009e) (w 0x1a40ea88190a46 0x17541ef808301aa 0x86c5118597024a 0x19d438686c511ea)))) (q (q (q (w 0xc6c17682eb10ba 0x104a027c30f0622 0x1efa0fdc53503f6 0x25721bec3e30826) (w 0x1582027c04f10ba 0x57408744518f7e 0x5761f2837c821f 0x19340e585791239)) (q (w 0xdf6031804d058a 0x193421583d10c55 0x28da033c067058a 0xd3c2a7804f10ba) (w 0x14dc0be843e809f 0x150221fc66b0cbe 0x14dc0be883d086e 0x5aa2b0c7cf0f86))) (q (q (w 0x7420685130a2e 0xe4424e89c30ae6 0x17e43cc81070f8a 0x4024416b865e) (w 0x5ac1c882171386 0x15fc2bb81070f32 0x1d42d0832f0bf2 0x1b0c23d87fe8003)) (q (w 0xfe4140862a82d7 0x19c09f837c842f 0xcbe46c878e80cf 0x1c343b48a2306fd) (w 0xc2418382f30d8a 0x207c18d85290e5e 0x552027c85d009e 0x20a44ca437d8b1e)))))))) (q (q (q (q (q (q (q (w 0x127643e87b686ff 0x164228bc33d0559 0x5b22bbc1290b1e 0x250c072829f008a) (w 0xec387404581c6 0x107a072c541116a 0x1eda0b6c425072e 0x20c419743978e4e)) (q (w 0xcbe2e088570b7e 0x1caa20dc0b90835 0x14743a645798ca6 0x1e2440d45918e96) (w 0x16fe28e878a8b43 0x194c45e45a18b42 0x14a43f945798af2 0x22b439645c18e42))) (q (q (w 0x14b440345f98d7a 0x12d4280465f8a46 0x1a864dd89a88a03 0x1af602681cb005d) (w 0x2ec2de81dd054d 0x1d861348572854f 0x2d624780b5054d 0x2cc2c284e71131)) (q (w 0xa9e2cb88ed11ba 0x2cc0e689290e49 0x117c32188ed054e 0xdc42ec42a79062) (w 0x3fc2a38549073e 0x10ac27388990aa6 0x13241b382a70c16 0x3842bf85690b9e)))) (q (q (q (w 0x1c5438d864101ba 0xfc422f84110356 0x134c39240ff9076 0x4140ed804110ea) (w 0x98c13480ff053e 0x17142b885c714ae 0x181c2ff8601106a 0xdec07e89370bfa)) (q (w 0xf6418586a5091a 0x117c0bf817d090e 0xcfc2e140ff809e 0x4a42c785970026) (w 0xf4423d84a482ff 0x6ec414824109ee 0x295a153c1cb00d2 0x162c2de81050ec2))) (q (q (w 0x1f521b3c17d01fa 0x288c48d82ed00ce 0x19c419e88f311e2 0xb9c1aa815686e3) (w 0x18c14086510482 0x72414b88dd073f 0x1c24272866d0a5a 0x1b0417c8755061e)) (q (w 0x148c14985790622 0xa5e291865f152a 0x107c1a0817f01ed 0x1c8c217855d1492) (w 0x3f438c872901fe 0x190c395848d06f6 0x1c3c10083d90d4a 0x20a07fc2970616))))) (q (q (q (q (w 0x86c092871d07ee 0xbac51182ed0c16 0xfde0d586430b2e 0x1944107890503fd) (w 0x27f20ffc05b0502 0x16c0ff802d0726 0x10cc1fb833f11ba 0x1a94321840701fe)) (q (w 0x147c246837b07b2 0x3fe18582970e56 0xbb430580670e39 0x23cc47885971446) (w 0x190c39580ff067a 0xf6418586a50356 0x19e14b848d06f6 0x1ca207fc4db0e31))) (q (q (w 0xfde28f872509aa 0x1cac03384870616 0x1af2033c2970616 0xf441eb862b027e) (w 0x1a404182810856 0x182c10d871d024a 0x165c1758a2305da 0xdf21ebc1ab0c86)) (q (w 0x20a4153860b0252 0x762153c1ab0c86 0xa9c391817d08be 0x1c9438c83730e52) (w 0x1c84200872b0a3e 0xa04031833f00ce 0xf6435283d711ba 0x12341bd830b0c86)))) (q (q (q (w 0x7942be41d9852e 0x17a414f84b9082e 0x123c05d8367106a 0x5f422f84150d42) (w 0xe6c39482a70e46 0x1c3c29e80e303b2 0x1c5438d8641009e 0x19c390872b0a3e)) (q (w 0x18c042833f0402 0x1a941eb88dd0502 0xdec185864307b2 0xf5c19e8297091a) (w 0xc2c352848d06f6 0x3fa0ecc29707b2 0x11041bf40ff8616 0x2d452b41e58c86))) (q (q (w 0x5f422f84150d42 0x237404281e50e46 0x3fc138855d067e 0x13c07e870f01c6) (w 0x1c5438d864306f6 0x147c39283d90d4a 0x240c243830b0e42 0xc2c395806703b2)) (q (w 0x1682033c29706f6 0x20a05ac06712fa 0x72c10d812503fe 0x19c448d82eb05da) (w 0x2044260881681ff 0x16c0ff802d0726 0x2d421980ff11ba 0x147c2d08671080e)))))) (q (q (q (q (q (w 0x206c1ec86c306e2 0x19c14b837b091a 0xcfc2208a78805b 0x26a42ae87b708aa) (w 0x5f441887ff1112 0x38c4a187050b62 0xa2401687f30802 0xdec02783710b22)) (q (w 0x1684338881b091a 0x2f414b83d90d86 0x1682016c0670af2 0xa5c016848714aa) (w 0x153c2bc402d80ce 0xd2c3334067805a 0x1d5418387090792 0x19c18486c105e6))) (q (q (w 0xe842124067805a 0xbd43aa40b5883e 0xb428e806681ff 0x19c418783e8805b) (w 0x360068005001e 0x3e3f9830f0dfd 0x8040e7830f0265 0x1c2c132859880cf)) (q (w 0x253c3e2840d003a 0x20c41a9892d020e 0x188c30c85c50ae2 0x14fc02788b50ac2) (w 0x1d320e7c8e502fa 0x2440a941d98e7a 0xcfc11041e582ae 0x7fe094859705e2)))) (q (q (q (w 0xa0431583f90e39 0x23741eb429780d2 0x72c0dd8829052e 0x190c0bf860b00d2) (w 0x137c39442978356 0x74284808a854f 0x20c42078899020e 0x9da1a5c45f093e)) (q (w 0x14542d2834d0a12 0xa7c15184b9048a 0x18a430542778a6e 0x2ec13b80dd11da) (w 0x295c24f834b0166 0x20d42e285710c06 0x185c31186190c42 0xb7438780e5010a))) (q (q (w 0xd3c07e833d11ba 0x190c320853f009e 0x12340d582250e2a 0x1cb422f817d005a) (w 0x1c8c24683d70402 0xdc6153848686cf 0xdf638184d10e0d 0x205a1bfc02d061e)) (q (w 0xb41bf880909a2 0xc3c30d437f8a5a 0x2a241c743c987d2 0x19421c7c1ab0776) (w 0xe3e041838f0502 0xe3c01c803d0421 0x3542ae833f0682 0x7242bb852d0532))))) (q (q (q (q (w 0x20a414085ca8073 0x130c2f942998106 0xfc33284bd005a 0xd0414c8005007a) (w 0x14b401c855d067e 0xdfc0e485770356 0xe626c8702800b 0x2994373437f8d8e)) (q (w 0xb41bf830f071f 0x14421bfc0050a5a 0x4dc06a84b309b2 0x17821ebc02d0a5a) (w 0x2a40ea813309b2 0xb41a780fd07ae 0x15dc0d582250a5a 0x16002837f1206))) (q (q (w 0x166426b826907e9 0xc05d82770bb6 0xd2c3798703093e 0x20d430c830f08be) (w 0xd4c31086030ae2 0x5f402786230b8a 0x205a001c8b50c2e 0xc1bfc70b04da)) (q (w 0x5404183c5010a 0x49429d81a5043e 0xbac51182ed023e 0x158421f800d0a5a) (w 0x188c2e283530a7e 0x23940be804f116a 0xe100802d000a 0x3c20f80b5089d)))) (q (q (q (w 0x101c07e845f07c2 0xdbc472802d0a7e 0x146425488a4801f 0x89c11482650962) (w 0x3c3d0870b1012 0x17c026802f06de 0x3dc1e4801901aa 0x14dc29680fd00ce)) (q (w 0x185c41a853f0ac2 0x17141a986190c12 0x13c0ec88b50c46 0x21401688e502fa) (w 0x4a411082f0801f 0x146c150400f801e 0x9a412284d711d6 0x277c13b85990bb6))) (q (q (w 0x1bcc381849f0176 0x14dc187845f0696 0x20c42b88617106a 0xd4c31086030c32) (w 0x13c45a86230b8a 0x3c0d2837f02fa 0xcfc1a088dd010a 0x3429682010006)) (q (w 0xd4c29f8561087e 0x76445a86230b8a 0x14472817d009e 0xd2c3734003805a) (w 0x73c28d82a1040a 0x20c0598085020e 0x6940d6821f0536 0xbac17681250a76))))))) (q (q (q (q (q (q (w 0x185c41a8537001a 0x188430186190ae2 0x22d431185c506a6 0xb4472817d009e) (w 0x10241b988ea801f 0x10c22489bd0bb6 0x1b1c379870309be 0x5f4027830f08be)) (q (w 0x2374042826b0a6e 0xd4c00182e1001e 0x17142b888310c06 0x188c30c8621106a) (w 0x10fc2b088b50c2e 0x239400681d902fa 0x14fc027834f01fa 0xe01680050a5a))) (q (q (w 0x21440be834b06a5 0x171430c804f0166 0x188430186230ae2 0x3e1aa81e4801b) (w 0x198400cc39f0105 0x1972026c341067e 0x1af202fc03f084a 0x272420483c106de)) (q (w 0xd340f280b10a26 0x161432884e705ce 0x38c02f808300c6 0xd2c05d827701ba) (w 0x23c31e849f04c6 0x1340be845f06a6 0x15c44188603001a 0x186431088350b8a)))) (q (q (q (w 0x10fc45a86170c46 0x14fc02784070a6e 0x894016852d026e 0xcfc0e482010356) (w 0x4dc085404d8682 0x161432882e7001e 0x13432380830502 0xcfc0e481ab0a5a)) (q (w 0xdac00c400f8682 0xcfc1a0800f0ce2 0x14b409b81c90aba 0x3e00181ab000a) (w 0x940be80431379 0x2cc42884b3129e 0x25dc1a94019809e 0x15b4253829f02e2))) (q (q (w 0x960d586dd0c3a 0x10c21280450bf5 0x3f407b813306da 0x9da022c17d009e) (w 0x24b408280bb040a 0x4a405880dd053e 0x18f4047849f008a 0x940be845f06a6)) (q (w 0x180c00c80a903aa 0x17a42e285711062 0x188c30c8621106a 0x10fc2b088b50c2e) (w 0x14fc027834f01fa 0x660d58225026e 0xd0400c82310d95 0xe3c016855d067e))))) (q (q (q (q (w 0x142968003001e 0xdc2001c903005a 0xc2468a49052e 0xdc40018367005a) (w 0x362001c02d0006 0x29242d4829902fe 0x1b8444881db0366 0x185c3118835109e)) (q (w 0xd0419f829301fa 0x15742a0867111ba 0x101c07e8a4d05ba 0xa4c016853f009e) (w 0xd3c53b80bd0076 0x85a002c0030616 0x246c414800b00c6 0xcf447488f31446))) (q (q (w 0x19c41a78a77000a 0xe1a002c0030616 0x1b8444881db0366 0x3f452682dd001f) (w 0x2f4149804f069e 0x23a439b89fa8033 0x296c06e8019067a 0x20d42e2884f0ae2)) (q (w 0x15040be86170c46 0xb429f80050ffe 0xc2c1a78a770076 0x60c32c40058006) (w 0x185c31188350b8a 0x238200cc04f0a82 0x150400c86230372 0x9614480bd0076)))) (q (q (q (w 0x1f4c016834f149a 0x14243830b0f42 0xe48180030526 0x2042002c2f902c1) (w 0x11626384dd072e 0x3740b687270cb5 0x250c3f985370546 0xa3445a8617106a)) (q (w 0x13c016874d0ece 0x136001837b000a 0x6a4090854d05c9 0x17d42b385950ba6) (w 0x41c1c880bb0bee 0x224046845d08ae 0x5f40278353011e 0x137424e881080bf))) (q (q (w 0x8941008389098e 0xc8c4a187f303b6 0xa84122866f0fa6 0xa3445a8617106a) (w 0x62033c5370ece 0x17c03386e70086 0xa84151835301be 0x15c430183231286)) (q (w 0x188441a83b90b8a 0x22d40be86170c46 0x14dc146804d0ffe 0x1e8433787670e9a) (w 0xb402780050fa6 0x1360018173026e 0x1b9a002c0030009 0x834317405f9182)))))) (q (q (q (q (q (w 0xa6c1b581e90c7e 0x3f40e482b913e6 0x4dc016805f0ce2 0x141bd804d02e6) (w 0x134435f40038006 0xb429680058d76 0x1012026c3110d4a 0x60c1a982670b32)) (q (w 0x29b4026881680cf 0x1fca046c003069e 0x1ad406e80e3008a 0x2342a086230ae2) (w 0x1b0c016874d0a6e 0xd3c0018a6d009a 0xe743b0808a808b 0x23c24f80e1003a))) (q (q (w 0x180c35a810710f6 0x18841a985711062 0x118419786230c32 0x80402287ff116a) (w 0x5d43e9802d009e 0x1343a686c30172 0x17c001834f14da 0xd3c536804d005a)) (q (w 0x1aa2022c9030006 0x114357831105f2 0x11629480038006 0x13639483070e0d) (w 0x17e37683070e1d 0x132a046c0450099 0x1b8401280e10112 0x1f2c05e870512aa)))) (q (q (q (w 0x89439487490f36 0xd4c30b8835011a 0x15c4018804f0b8a 0xb402280e50c46) (w 0x1bac05e800e804b 0x3e027805f0d8e 0x37c0d3801b1065 0x1b84448810d01c2)) (q (w 0xfcc05e870512aa 0x13c20380fd0ac2 0x1f62018c0310a7e 0x255444884d701c2) (w 0x1c741e180bd0e0a 0x292400984210016 0xc01885250692 0x6ac027802d09be))) (q (q (w 0x9b4134800f1042 0xd4c01284df02f2 0x171442785711062 0x185c3118619106a) (w 0xb74001804f01ca 0x14fc1a780fd008a 0x2234026400f805a 0x17e418387028027)) (q (w 0x1344210402589a2 0x292400980250692 0x14a42a784ff0a4a 0x1fea009c02d0006) (w 0x14943fb802589a2 0x3c0be8013009b 0x2007c003005a 0x180c08080e101c6))))) (q (q (q (q (w 0x186431085711062 0x158445a86170c46 0x9a426f853f087e 0xc1c352400184e6) (w 0xc2435f4013861a 0x3c022872900bf 0x22440de83688113 0x189414480bd0dc2)) (q (w 0x1acc35386a50d76 0x12dc109408d8d5a 0x1a5c0b68559084a 0x1b2406e80e30082) (w 0xc2435a81070e1e 0x98c134808d0172 0x213c2b8835302f2 0x185c31188350b8a))) (q (q (w 0x149404484df01ca 0xb740078003009e 0x14fc1a780fd008a 0xc4353408d805a) (w 0x15c44278617106a 0x9a40bc86191062 0x39431185c506a6 0x43914031809e)) (q (w 0xc405c83090e1e 0x39431185c506a6 0x114009808d0112 0xb8c001802d009e) (w 0x14940024001801e 0xb4007800102ea 0x1f32000c9030006 0x1d8a002c557090a)))) (q (q (q (w 0xbcc394400f8002 0xfca007c045001e 0x13443af401385e6 0xb400785250026) (w 0x600080450006 0x11ec1ef4003857e 0x20a40a88717025a 0x1a406a80a90376)) (q (w 0x19d42bb85d503aa 0xe94459400f8356 0x109422785d50742 0x38c3fa841f11da) (w 0x72405d827701ba 0x101c374800d0696 0x14fc09b87a50ce6 0x185c41a86190356))) (q (q (w 0x5f424f83530ae2 0x1714027845f011e 0x1c3400788010c46 0x180c07e834f061e) (w 0x43a788b50c42 0xa3c00c400d8006 0x5f4006804300ce 0x17142b8800f1002)) (q (w 0x22d430b8623106a 0xd3c07e874f0a1a 0x14fc3d287d7009e 0x4187870d0006) (w 0x35406485d4801b 0x4e15c8290801f 0x202c00984d90dd1 0x6ac006800f0a5a))))))))) (q (q (q (q (q (q (q (q (w 0xc000830f0e1a 0x42f7800112be 0x1da417c895e8007 0x2aba001c0010006) (w 0x4001872f069e 0x662688818801b 0x2074001872f1432 0x1fa4000c001001a)) (q (w 0x3629386fc8007 0xb62408471040d 0xc6000852f0fc5 0x206c018830b0e55) (w 0xa042d740038006 0x425f403180f2 0xc1a789a10087 0x11600185210002))) (q (q (w 0x13e0348381005d 0xe001851d0089 0xab2033c52f0919 0x18c402c4089856e) (w 0xc0c3a84059833e 0x2360b987830de2 0x13e2047c1e9037d 0x2e44b840a9877a)) (q (w 0x192410d8a308163 0x2ee25a8978816b 0x2c206fc5210ee9 0x1dda058c401109a) (w 0x80c0f340f793ae 0xec29a872081fb 0xd6c0ce83be8217 0x167c07e410d86c6)))) (q (q (q (w 0x21c2b98075071a 0x43c12488e30036 0x261414a81030202 0x213c2b88a59054a) (w 0x177c2f388350bd2 0x38c05e82890076 0x47e02e821080eb 0x54c03481290c19)) (q (w 0x6ac07581ab02b2 0x1fba075c46914ee 0x102420087af09a6 0x14843f041219062) (w 0x148409087ad09a6 0x58605a81548243 0x204a0b6c0690e71 0xcc4440417192f2))) (q (q (w 0x24f20b9c36306ba 0x17441bc417588c2 0xe74070801d078e 0x21ec3cc849b02ea) (w 0x20c430181070202 0x188c30c86210ae2 0x118429b80b90a82 0x152422c8552803b)) (q (w 0x86c0a0823c81c3 0x54a083c649016a 0xa0c1df41758dae 0x2d20bcc36306ba) (w 0xb4410a413f827e 0x13a40da417d80ba 0x1e6444c814709da 0x1864418845f016e))))) (q (q (q (q (w 0x6ea0a3c03b0a82 0x54111417f8396 0xfc01e84bc802b 0xfe1e983e6807b) (w 0x27f20c1c9e506bd 0xf603e8675007a 0x209203ec4b50731 0x12d441141a5896a)) (q (w 0x6a625e8170834f 0x5c20d6c4bb02e1 0x13f40b841b583e2 0x6f61c981708373) (w 0x5c20dfc1eb02e1 0x7bc0b841cf896e 0x7660fb817083ab 0x5c20f3c1f302e1))) (q (q (w 0x12440b841eb90fa 0x7c6484817083df 0x5c20f9c75702e1 0x158c0b841f783f2) (w 0x80e25a89b683f3 0x5c2102c9e902e1 0x28fc0b842079396 0x84e47781708423)) (q (w 0x5c210bca0d02e1 0x119c0b8421f8686 0x89e13081708443 0x20a0b8c93902e1) (w 0x904415821b000e 0x4940a1893f07ba 0xf41e783db00d2 0x8a61d6877e8287)))) (q (q (q (w 0x20a118c4730f99 0xf41df4083807a 0x98601e88f2848b 0x94a132c03d1135) (w 0xf42d64253807a 0x9a601e88aa84cf 0x265a135c03d11b9 0xf40a2426d807a)) (q (w 0xae01e802a828b 0x189a139c03d0775 0xf449f4277807a 0x4c601e8130851f) (w 0x1922148c03d0f29 0xf44f04295807a 0xa6601e8990852f 0x243a14fc03d140d))) (q (q (w 0xf44ff42ad807a 0xafe01e88808573 0x18c2128c03d04a1 0xf405742e1807a) (w 0xb9601e845a815f 0x432197c03d0f0d 0xf4158410d807a 0x2d601e80b48563)) (q (w 0x58202cc03d00b1 0xf40834161807a 0x5e601e8178820f 0x5ca09fc03d027d) (w 0x6ac0b4403d807a 0xa3a0b4c011043a 0x4360bc810d0316 0x20a0b9c51d102d)))))) (q (q (q (q (q (w 0xd7412781670136 0xd3c43b82b882cf 0x93e28e87fe8317 0x76c10487c10541) (w 0xa8626f87fc8413 0x93c3fe804d0ffd 0x93e12282ec809b 0xab21a1c4df0ff5)) (q (w 0xc9c489835d04fa 0xd4a13ec2bd0a0a 0x20c431185c50272 0x4940b041398c32) (w 0xd2613b828f045a 0xd2e02683150e01 0x10721aac2d10ac9 0x4940414367837a))) (q (q (w 0xdb629687f686d3 0x1c8c29180250ff9 0xd2c391836d0696 0xd2e185804c804b) (w 0x1f741a5852f0e45 0xb7410a436d8002 0xdc602b857a85bb 0x22ea1bfc54f0d09)) (q (w 0xe1e161838181d2 0xdb4349854f05b1 0xd2c39142d9809a 0x9940a942d985b2) (w 0x9a440041e583ca 0x52c10c434b80c6 0xd2c11c414b852a 0x4dc428814b06b2)))) (q (q (q (w 0x9fc16481c907d6 0x52e01282d90ef2 0xb2410cc2ff0e45 0x95c14a83630697) (w 0x1de4012804d04fe 0x52c10c425785b2 0xa7a0a5c04d04ae 0x1de4026814b0696)) (q (w 0x4a40ba414b85b2 0x1874016816c82eb 0xac3ee82ab02ea 0x940d5877904fe) (w 0x5fc30e402d809a 0xa5405a81290282 0xfaa0bac0250356 0x1ff20bfc02510a2))) (q (q (w 0x5fc391802d1332 0x52c3ae81ab02ea 0xb643bc827f026e 0x134520802d804a) (w 0xd6c19688008297 0x9fc0a587230592 0x9616c8779004a 0x1d720a5c27f106d)) (q (w 0x1ae40268025060a 0x9e40414025805a 0x193c1ad402d8502 0x1fec29182a082eb) (w 0x13410c80250dba 0xa3c194835a82ff 0x5e60bc8187052a 0x289210cc22b04ed))))) (q (q (q (q (w 0x95e0c38295051e 0x200213bc2770471 0x5fe0bf875d075a 0x9601283430db9) (w 0x943fe852314bd 0x96026817f0ef2 0x1f5a026c38b0351 0x38c20c40bb8176)) (q (w 0x264c19087be82ff 0xf8c01d845f017a 0x147c3e3427987ca 0x17ac22f81208543) (w 0x11141b9815d004a 0x224c2a2825d0f52 0xa8429087bb0076 0x1ea426987ca8243))) (q (q (w 0x262c495425d84f2 0x10bc3d487bf02ba 0x2f412e80250882 0x1f1c2a285210f76) (w 0xec090868b0a3e 0x1a2c02287708243 0x153c09082d705a6 0x14743e940458a7e)) (q (w 0x1f4a022c0450243 0xb543b8851d0616 0x1d540bc86f882bb 0xc5c17f83150d66) (w 0x57429f830b0ee2 0x14843dd41218242 0x5e6220802482bb 0x1f4c26d825d0f52)))) (q (q (q (w 0x1514290851d0f76 0x11436a851f0f8e 0xd9a12ec1210d16 0x25243e342798866) (w 0x104c2f8851f109e 0x1eec05e82790f7e 0xf941f1803b0a42 0x1a2c02286d50176)) (q (w 0xa82155c73b0242 0xb0415587a909b6 0x11612e80450daa 0x1143b8800102b9) (w 0x1f2a022c1210d16 0x48602287cf09ba 0x5763e384d10f95 0x1eaa12ec0450f9e))) (q (q (w 0x972150c541086e 0x66c012425d8a4a 0xaae21c80248337 0x9216bc43b0049) (w 0x66401242d988fa 0x6560ca80248333 0x92190c4770049 0x11ec012434388f2)) (q (w 0xd9e1fd80248697 0x921b6c4430049 0x10c40124373885a 0x6860d080248713) (w 0x921c6c46b0049 0x63c012438f88da 0x6260c48024831f 0x920d1c1a30049))))))) (q (q (q (q (q (q (w 0x1284012419f833e 0xe5e25180248727 0xffa012c4a50049 0x124c22543998926) (w 0xe7e249844e873b 0xf202cc07900b1 0xaec069403d857a 0xcbe1a7832e81a7)) (q (w 0x1c6a00ec1770039 0x7ea12ec25d0a52 0x1c6a0fdc3e507c6 0x97c28043a18a46) (w 0xe5c04e8392874b 0xe4e0de8428813b 0x14843e384d10f9d 0xe821dcc7cb0a56))) (q (q (w 0x117c1504045808a 0xee43dd825d0fa6 0x1f3a12ec0450f9e 0xee43dd804503f6) (w 0xa861b9841c83f7 0x1143e784df0f95 0x14dc12e82a08743 0x11440de82170e76)) (q (w 0x1cc038806d03f6 0x1f3c1da83b30762 0x1b61d086d5008a 0x1ea4090852d0e35) (w 0x6f4150406d80da 0x1f3c036815c80e3 0x1bc2022c0bb008a 0x1a72036c67b0002)))) (q (q (q (w 0xbe434040738a52 0x35406486150356 0x403980cf0002 0x1e0205dc0cf00da) (w 0x2ec468852311a6 0x32603182448177 0x33e20081391161 0x175a06aca690fc5)) (q (w 0x1140234121808a 0x4e602285d8808f 0x36a0aec0450ba5 0x11419240db808a) (w 0x77602281dc837b 0x4520fdc04504e9 0x11403a4115808a 0x116022814680eb))) (q (q (w 0x79206dc08701b5 0x1f241564147825a 0x25c0414145828a 0x85e28e89a083cb) (w 0x1f82107c05b041d 0x148c3f1425d89a2 0xa861de84f684eb 0x1f7a192c5010ab1)) (q (w 0x976296827504ba 0xafa136c26d0ab9 0xb241ad835d031e 0xafc0d1836284eb) (w 0x9d21d0c33704d2 0x5e42a243b1865a 0xed612282ea8767 0x89a1dcc1990105))))) (q (q (q (q (w 0x175210fc21f01d2 0x20a113c0cd018a 0x3a406282c701e2 0x148c00c881c81e3) (w 0x1f9a00cc52d1016 0x11c41ddc81f0042 0x12141dd43bd875e 0x1cbc1de83df0902)) (q (w 0x1e140a88161001e 0xf741ef43bb8356 0xb9c094812d0baa 0xa54195828f0776) (w 0x1e1412280630652 0xec4b643298356 0x1454522894c8657 0xef622f80bd0c66))) (q (q (w 0x17521dfc4d500fd 0x6ac12080690b2e 0x4a40a185d48783 0x41c1af41438356) (w 0x50c1ef41078432 0x24a403f4143825a 0x115420f84330f72 0x20d42b78a590fea)) (q (w 0x1a7c44885a70b56 0x1cbc2ea80c50156 0x544059800f0052 0xc9c40e80630e9e) (w 0x41c18d8329048a 0x1f9c0d5834f0366 0x1fe0a180b512b2 0x9141e0827f1551)))) (q (q (q (w 0x8b41dd881d11be 0x237c12283c105de 0x50c05a834f00fe 0x273c104821480ff) (w 0x8bc1df86e905a6 0xef42d881b304ee 0x207415088191132 0xeec34f803b0512)) (q (w 0x3c0a782270e5e 0x11540d5834f0166 0x25643f38503103e 0xe3c2738143016a) (w 0xf6c1ef86350e9e 0x3240a8400f80fe 0xf6c1ef800f1446 0x3e0a180b500fe))) (q (q (w 0x17540eb81cb154d 0x2d40a0812904ae 0x1fe00781ab0e2e 0x86c1e880a10105) (w 0xa41ee80230482 0x55409481250baa 0x93a011c1ab00d6 0xf7c096816100c6)) (q (w 0xd2403f813f0046 0x29f43b486c5001e 0x3e2a782ff062e 0x8e15e81b5141d) (w 0xa608080db0205 0x1d8a03fc0e304a9 0x2d635f87070692 0xe5a064c36d0299)))))) (q (q (q (q (q (w 0xc2c40b40db85ae 0x41e32a80828207 0x129a09fc1bf03d5 0x9ac19f83410322) (w 0x120a1c0c50b2e 0x50c00b81170eca 0x1f8400086991032 0x17c38381ab0a4e)) (q (w 0x1608182f30ec6 0x225c0414017860e 0x193c133405f833e 0x1eca01ec03d033a) (w 0x3c2081c4c7099a 0x3c6161891703da 0x45e4f7809f0751 0x280c2d4808f0bf5))) (q (q (w 0xb0c2cd83710af6 0xbd437f408f8fea 0x7a428b808f0eb6 0x1fd401e87770586) (w 0x1adc11986fe811f 0xbcc17b82f50e42 0x2bc1ed8422829b 0x1a5c120816f1446)) (q (w 0x34c32680610396 0x15ec19e82010dfe 0x3b404783870bf6 0x1ddc0a6875b1176) (w 0x1863fa82c3007a 0x184183830f0b81 0xb1a030c03d0eee 0x82a047c6a50a72)))) (q (q (q (w 0x44c36282c301de 0x220c047803b00b2 0x282c04180571176 0xb0c07789230676) (w 0xb0c07788bb12c6 0x3c421a886e80b3 0x16438884750b6e 0x16616180ef1106)) (q (w 0x22ec294837f0ecd 0x3bc16180590032 0x1c2c1b5801280b3 0x10d4305408f8a52) (w 0x23c358847501e2 0xbcc17b82f905ea 0x3bc441805905c6 0x10d430640598586))) (q (q (w 0xbec2f186f101e2 0x3bc441803d05c6 0x1e12047c0590586 0x1c4c04787511176) (w 0x164077803d0586 0xc6407986aa811f 0xa6c378808d099e 0x14a43c186110026)) (q (w 0x220c01e8059011e 0x4e03082c301de 0x15ea02cc26d1039 0x18600881e90e86) (w 0x20742bd82c30c51 0xdc4030408f8c26 0x1a32030c81d0586 0x15ec3aa80570f2e))))) (q (q (q (q (w 0xb0c04780e9070e 0x18401e8781103a 0x130440340618dca 0x34e17d8754811f) (w 0x7cc03c83251039 0x16602c86e500a2 0xb0c1c087470a2d 0xf43c080ff103a)) (q (w 0x18437280590e12 0xf407f878080b3 0x18603087090dca 0x145c0e9808f0369) (w 0xb0c02c80610702 0x16640a86e5103a 0xcc432782bf0a61 0xc3c04061857a))) (q (q (w 0xe02c869b0f3e 0x151437582d514ed 0x134c37b84470a46 0x166383867b0e12) (w 0x164047c51f0e05 0x166384851d0e12 0x1bf2074c51d0e11 0x1b400640ed8a42)) (q (w 0x3be29186ea801b 0x1c32078c0751111 0x3fe14f89af04d2 0x164384800101d9) (w 0x1c2418b80ee80b3 0x1a8a074c0e90e16 0x16437880e901fe 0x3a426a86c681d3)))) (q (q (q (w 0x275a047c709011e 0x135438140e980ea 0x23c16986c70a3e 0x1c1c38480590de2) (w 0x23e19e808c80b3 0x2ec38583110d45 0xaec378829b0a52 0x23c38640ed80da)) (q (w 0x3b409985290dea 0x14b401c408f80da 0xe63758059011e 0x23e37e852f0dd5) (w 0x145c38640398072 0x1bc4457803881db 0x3fe0da80ec81df 0x3bc07f84c300b1))) (q (q (w 0x83207fc6c70586 0x6d42cd81c7040a 0xb0c076414d8586 0x40a076c6c701de) (w 0xe042bd83e9022e 0x53403e82c300b2 0x104407780ff0e06 0x1b1c07681e90026)) (q (w 0xe453b800d0e1a 0x3426c8058801b 0x1f62928702801b 0x212c01c8a77001a) (w 0xe60da8060801b 0xd6a006c00d0e19 0x6cc19c406182ce 0x14b437588910aa2)))))))) (q (q (q (q (q (q (q (w 0x188c427870309ce 0x14dc2a086191062 0x13ac02c800d0dda 0x275402c40ed8e0e) (w 0x3fe1d6870c81df 0x164a077c0ef0e0d 0x2ec16686770192 0x65402c86f1091a)) (q (w 0x1bc4188806d0d46 0x1bba05dc0ef0a9e 0x2ec2a780f901fe 0xc144d786a28193) (w 0xec413a86ef04d2 0x2ec064870d0592 0x226446340bb81de 0x14dc07680bb08be))) (q (q (w 0x3602c800d0dda 0xdf400680b312a5 0x7fc04640bb80b2 0xa6c09981c10e1a) (w 0x804059854f0d46 0x1bc4188806d059a 0x1b1a006c00d0176 0x235402c800d09b2)) (q (w 0x151c2a48120801b 0xc2c1d686f080db 0x3437582ff0dde 0x1d0420f400d8e1a) (w 0x23e006808e811b 0x44c06e89b10c49 0x134403e40bb8a6e 0x1bf202cc70700b2)))) (q (q (q (w 0x164385800d00ce 0x19e1d686ee801b 0x1f61b681a10239 0x1c2c03382ff011d) (w 0x1c3400686f100b2 0x166001874a801b 0xafa033c1890771 0x23e1ae8363066e)) (q (w 0x1a92064c4d10d75 0x147436140ed85fe 0x148c06486c101da 0xae2076c0c90d82) (w 0x2312077c2d3052e 0xb4404782e1066a 0x1c94269872881f3 0xfdc36440ff8a3e))) (q (q (w 0x45e2a282d30207 0x19f438c88930205 0x45c38984bf0002 0xd0c1c6871c8207) (w 0x40e07f8102822f 0x1c4a090c0010cf9 0x4ce10180438086 0xcb4151828d0e21)) (q (w 0x212c021414d8636 0xcb41548710829f 0x6a40ed855d0636 0x117c29e80e30086) (w 0x1c94329872909d6 0x58628f870f0e3e 0x38c021814d0ab9 0x17c42da870f0a7a))))) (q (q (q (q (w 0x1c3c0b0838b063e 0x1c842008133029e 0x1c6421e84330e3e 0x3fc38c404381fe) (w 0x40c021817901ff 0x40c22380fe8087 0x10e39780430cfa 0x30a07fc2910019)) (q (w 0x7e4d483e1003e 0x1c4a061ca230e39 0xb643344103861e 0xd0c0b541338faa) (w 0x73400641338266 0x1a4400087da829b 0x5860008694829f 0x59e07180bd04dd))) (q (q (w 0x184a036c56700d9 0x161c4a1416b8ad6 0x10a0b7c40101c6 0xe3c099419d8a46) (w 0x38c4ef8098833f 0xa5410d83b48133 0x7340be41c1832e 0x10c2a0872a82fb)) (q (w 0x1cac26e8728838f 0xe4c38c41cd8086 0x71c299810b039a 0x19f20e9c0430e56) (w 0x7340008719040e 0x42c0e9870f0e3e 0x1cac0e385330a6e 0xa8c38741c78086)))) (q (q (q (w 0xdd44c38464839b 0x236a0e9c83b1062 0x1a7c19e86810666 0xec33e80730b72) (w 0xe601c817080e7 0x1a520b8c3670899 0x1a6c34c852509a2 0xe8413a41d78a3a)) (q (w 0x7b629387de83d3 0x1f320f9c25d0e3d 0x2ac08e41ff89e6 0xf3c3ea40ab8236) (w 0x153c00789568237 0x436086800c801f 0x3208ec2390019 0xc5c40b42038436))) (q (q (w 0x3bc40c42078a3a 0x21dc0e0835881df 0x1afa0e0c34f001a 0x1ca2077c20701de) (w 0x28e2077c0ef0a46 0x3bc3bf81730a46 0x5ce294881681df 0x1ca4119800d061e)) (q (w 0x5c3944207802e 0xcbc00642098efe 0x7460e8829a8417 0x1dfc106c0f91031) (w 0x14bc3f04207840e 0x81c34c8001042b 0x1dfc00b87290433 0x85610a87288437)))))) (q (q (q (q (q (w 0x205a113c0170002 0x86c164872905fe 0x86a117c5270ec6 0x8be11781818302) (w 0x1d8c10d82c911fd 0xc405442338302 0x56405680d9026a 0xc62ab852502aa)) (q (w 0x13e2054c4850461 0x1494018806300ca 0x9a419b80a90aae 0x6041648207045e) (w 0x206410d8233102e 0xa1414c88188063 0xc610d803106be 0x86c01883570abd))) (q (q (w 0xa5419a829e8063 0x1ca2032c0310efe 0x19400b800110d6 0x19610386990a9e) (w 0x156440281a70371 0x8643bf82950a5a 0x1792054c0ef102a 0x5c3bf80310382)) (q (w 0x1dfc14a8335062a 0x205c0548729002e 0xc40c5406580ca 0x2a629388170606) (w 0xc405482510ec5 0x1dfc00b82148153 0x1dfa054c4070152 0x2a43f08001011e)))) (q (q (q (w 0xc403282070d32 0x5cc39440319032 0xc435f82fd060a 0x22e1bb808a80cb) (w 0x8a4032c0650ec5 0x4ec006408f9032 0x2b600b808e8153 0x20540d2852d0e52)) (q (w 0xc443bf413581de 0x5ce0f488188277 0xc435f820d0275 0x2b43948529102e) (w 0x1a64000886a815b 0x5c394854f015a 0x22c5154017811e 0x18842b888310c06))) (q (q (w 0x1d2445a86230c32 0x405c877f0046 0x14b429788050fc2 0x5dc09a80650402) (w 0x1a6418b872908c6 0x205c0778815015a 0x19601886bf002e 0x22e05682270d31)) (q (w 0xc5c39482c902e5 0x205c032808b0efe 0x5e01886bf002e 0x28f4018c52d14ce) (w 0x22e141800c80cb 0x32047c1c90019 0x71400640ad8502 0x4d60e5800c8173))))) (q (q (q (q (w 0x3209dc2410019 0x13d400641738476 0x606279800c82ef 0x32035c06b0019) (w 0x8fc006418b847a 0x69e13f800c834b 0x320e0c21d0019 0x9ec006406980d2)) (q (w 0x726116800c838b 0x320e5c22b0019 0x8d400641e9846e 0x18e031800c840f) (w 0x32106c8790019 0x984006421590ea 0x86e283800c8433 0x96210ec5810019))) (q (q (w 0xac0064227844a 0x8a6147800c8057 0x32115c3610019 0x18dc00640818102) (w 0x8be314800c845b 0x32118c5a90019 0x23d40064007800e 0x8d653a800c8467)) (q (w 0x320d5c1ab0019 0x89453b40af815e 0x46608c800c846f 0x123211cc4a70019) (w 0x14c0064225844a 0x8ee31c800c80a7 0x3211ec2e50019 0x6ec006423f90e6)))) (q (q (q (w 0x13e027800c8377 0x32120c8c30019 0x60c006416d82da 0x846108800c8307) (w 0x32128c9ab0019 0xb4006414b8296 0x5a60b4800c805b 0x3212ac5cd0019)) (q (w 0x51400641438286 0x95e2f6800c828b 0x320b5c16b0019 0x7fc006417d82fa) (w 0x51e0a38254801b 0x1d520b0c1610ef5 0x24c0d241ff860a 0x5843ef40a98152))) (q (q (w 0x69600b86e282c3 0x1b9a078c40101e1 0x18ec36d867901d2 0x1a2400087ac84ab) (w 0x1a7400087e484b3 0x67617f819c84bb 0x10a099c38d0265 0x1224354426194da)) (q (w 0x3b628f86bf01da 0x3b4291851d04c1 0x1b0c1d6848a81db 0x17e12f805e84c3) (w 0x4ca12fc30b0d85 0x134436041338a9e 0x1aea133c6bf01da 0x772133c2670a4a))))))) (q (q (q (q (w 0x99c12f41dd82b6 0x1aac133826084bf 0x1a9212fc6c504be 0x1afc064825f0a5a) (w 0x5f2064c0ed0d82 0xbf44f340ed834e 0x66e0cd80c882fb 0x1cbc28e800f103d)) (q (w 0x3c397425f8032 0xc84064400f8032 0x98626881a48033 0x207c4b282678402) (w 0x6ac064400f801e 0x3e007896a84d3 0x3e007825f1039 0x322027c0d7009d))) (q (q (w 0x14843f2425f81a2 0x934041426d8a3a 0x6560ca80c8849b 0x51a086c2d50219) (w 0x4d40dd41478dae 0x9be01d88408377 0x1cb213ac99d0f01 0x4d408e41038206)) (q (w 0x156c0074277805a 0x9fe2ae800e84f7 0x1e0a09bc137033d 0x1caa0cfc71314d6) (w 0x53c3bb42818086 0xa0e12c876e829f 0xa3636780010db1 0xa3e3ed80e30e7d)))) (q (q (q (w 0xa46268852b1011 0x6b214ac25d0f05 0x217400741d983b2 0x6e60dc800e852f) (w 0x8340d389190239 0x4de09b80c8841b 0x322104c0310411 0xc0c3aa429988e6)) (q (w 0x5660ac80c8853f 0x20a151c33d001d 0xbc409782a10152 0x7040b581e702d2) (w 0x14a400480110a5a 0x7f406481ff0172 0x4629480b91036 0x201c04784d50dc9))) (q (w 0xacc40a852d0536 0x130432f40118022 0xb3a008c011102a 0x14b44038011151a) (w 0x2a651180c88023 0x17e205cc30f1011 0x2e605c854f060e 0x97c3ad001d)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,136351723749416),(2,61577013665836),(3,4219248810406530738278445800792108),(5,14631403653),(6,1067479020398837804),(7,254),(8,1116992223658836012),(9,100616656592982),(10,981896881436475563),(11,1384560),(12,121510329843740),(14,299611716231608098855497998361),(15,56497788065518830470478275882845929490),(16,8154023897059201384501),(17,869297544702009446),(18,120960239009888),(19,116561655931021),(20,46524927122264234894378948426043916294),(21,435803255473469442647319289900),(22,97318121750572),(24,12147695728),(27,1540348728224423943),(28,7416460413526674317414),(29,974901),(30,106115154387097),(31,114912388055181),(33,16711581748),(34,20771641885505120832108639064814682118),(35,6267479993880358082788650075193350),(36,9740205152083120300036),(38,11140907079),(39,623986161593718728158153318444),(41,8449514095606007636012),(44,136347495350312),(47,1076465325107781728),(48,869299194036543639),(49,86321394720812),(50,1482864),(51,95668317429856),(52,86321126219820),(53,112710479093804),(54,309522187094500574044067250180),(56,118210989703264),(57,100615515463704),(58,103064136238452171058913286),(61,12550676639),(62,60755643707594021924831328),(63,4464535452037144829977),(64,65893984305373307787018284),(65,11678236816),(68,869299193969549478),(69,106114751537196),(70,8117553799512282546328),(71,99517145063468),(76,3813588059175344966522127390773645502092320774),(78,120960775757920),(84,120409275457564),(85,7969822190145161552008),(86,97318121644076),(87,66497819985333225721593900),(88,3579060210200169652249),(90,66498041319215767084171292),(91,1531274456545533971),(92,125351036985389),(93,3732359554131352128755719853236277),(97,7527127368819115532340),(99,968376734759198867),(100,1277980),(103,36573216159653064612380701),(105,102262634881069),(106,9150539907251877355541),(109,990909026748538976),(111,136902083248192),(112,1711436585126076507),(114,206720401309817),(115,55616491376532992417751176),(116,309514329482587028516182892550),(117,623988277804180849720545509429),(118,8449514115398290841644),(119,16711491696),(120,250090185208498719257721511942),(121,7932942225441276723347),(122,968378385838825631),(123,6896549161611433551316247430733849),(124,140200685936793),(125,4320608862524291282464005604655240),(126,10847144907794593128457),(127,869295895434493996),(129,1135012671293653037),(131,17114054800),(133,117659824758903),(134,1121502422637944876),(135,1261042532360593428),(138,15089873537195483340806),(139,1139532213839986740),(140,69218235003763677660749868),(141,1135028616763678844),(142,792727003912568876),(143,7416419872882549883033),(144,810731501515186228),(145,6899798442230055862412),(151,1581243),(152,986391133604241540),(153,139103052759068),(154,92919806599212),(155,121504357154844),(156,1837526928123854914),(157,1062946280089681964),(158,1585320400517308437),(159,968384432145981542),(161,9408681737044121247788),(162,842270447903137836),(163,7859155234852183367724),(164,100065961246871),(165,869299193835233324),(166,125905424130092),(167,963886881375977558),(172,990879888884989980),(173,1585320401322631191),(174,1769972933713297474),(175,136354744041584),(176,1026937276159164516),(179,292180146544188137805409624072),(180,119859318120492),(182,8117526747124300029996),(183,292180146544188141653834743833),(184,614083851607424051560550899808),(185,1062946280492531756),(186,869295895434625168),(187,139104127393836),(188,136903761928288),(190,102261359812637),(191,103367511432038388318265369),(192,130307497500716),(193,614076597166927524316241395756),(196,88521357631584),(197,1062946280492335148),(198,9297888682611179692156),(199,106113677910112),(202,88520954478620),(204,88521223315552),(205,106113677393948),(206,16711131195),(207,76170481051470903827701824),(208,106113677860960),(209,106113677795424),(210,917544),(211,106114751733804),(212,13288915046),(213,102815277228076),(214,15973269606),(215,68915450200581002192322588),(216,1116985074148745256),(218,100616656707686),(220,16040452198),(221,6899870506420291018796),(222,19345137664821423367127046),(223,92919941062758),(226,106114751782956),(227,206720266149940),(228,97318255829036),(229,97318256025644),(230,767577837123087561444724981782),(231,131404995551334),(232,1031425481885687956),(233,15385147562958699274317),(234,96218610196582),(235,16979787800),(236,130854166061158),(238,479133691380275356906772583492195738320900),(239,130869429954477903000576008),(240,66498742336049359281397801),(242,95668317438089),(244,130304007315500),(245,118210990227558),(246,139103522553940),(247,1121514518205349990),(248,108863933456486),(249,14227767348),(250,3726656680787848871941),(251,7933005275287042408550),(252,130856313757798),(253,158471136067117589551607054342),(255,102262970974237),(257,102816082649132),(258,8449369985366539518054),(259,130303604662316),(260,12885893232),(261,477895938183556624260329283628),(262,477901076893251419556918919212),(263,7416383844085530919057),(264,842266049990410284),(265,118210990096486),(266,8449401512213265580076),(267,1121512868333387829),(268,842273746169495596),(269,8117274541696272703532),(270,58336906543589930118029356),(271,8449433037409784758374),(272,828762947690086502),(274,138550545227821),(275,131403116462125),(276,106114751643692),(277,7121298989300558536748),(278,71636086706040582014279724),(279,828755249900593196),(280,6789163018731337588780),(281,104466155331628),(282,125907839787052),(283,138551350435885),(284,463042168869555217831149330476),(285,5030582324290299192105206501277740),(286,8117409651884519751724),(287,9335169524311379607596),(288,106115422871596),(290,106115691405456),(294,97318255968400),(295,106115422699664),(296,1062975419295539244),(297,131403519107230),(298,5111697109237527760501093981134888),(299,8744788135111842758700),(300,954873082366459969),(301,99517077585960),(302,1135023664531472449),(303,117108257234972),(304,8120999976),(306,102815142985872),(307,11342389349),(308,102815276302364),(309,140200551866512),(310,16711123028),(311,100067638714487),(312,810740296265924657),(313,112710814679172),(314,136352328122432),(315,6272654180269088088108),(316,136903627710566),(317,1949886),(318,106115422937257),(319,190),(320,12080578612),(321,954873085051469896),(326,954868685393428505),(327,7896161326729886113815),(328,1135024212408213617),(330,1135023667216056444),(331,63),(332,139103053766684),(335,102262970974253),(337,12819325111),(339,98964167098409),(341,136903762026592),(342,97318457319579),(344,95668317429913),(351,106114751733918),(364,139103053258848),(366,5030513005693466264223096627200136),(368,106114550341785),(372,968378385838825619),(401,11437512782895235981337),(405,1396146124611698710),(417,139103053652064),(421,121509793472608),(422,37783433413511580186583125),(426,7416460409127688257689),(434,14499591243684718878724),(435,114912455172192),(436,842268798367260816),(437,9297974253752610160668),(438,119310501748832),(441,119311441666144),(444,11953940561512800755716),(445,138550948823105),(449,138553834045524),(450,13422764073),(452,119311441272928),(454,139103053766752),(455,121510732996704),(456,1576312102422495262),(458,14362935495),(459,120960775880800),(460,114912656490593),(462,9150562459341049495649),(463,9150562458240732561505),(466,16040583271),(471,9335038892430503157900),(473,136902688047200),(474,106115422830736),(475,11437512780695071825939),(478,37782916796572979628900377),(485,1531270608053706772),(486,125357278396474),(492,138550545227805),(496,544986138285875268),(510,8449514108801221181593),(513,1531292598890307652),(517,792726454291169289),(525,12544348967910376710169),(528,125358956970084),(531,6862999532423120715841),(564,138551351525429),(567,121510330073116),(575,1135028616427438108),(577,15302459513),(579,1135006073418686504),(586,84628386469267435451236372),(599,15301812265),(624,119860458881048),(625,12544222867120810532893),(632,1117018610058854465),(640,16040444007),(668,729669461565677620),(673,837761894030155816),(696,3547417),(700,8322482228),(705,3481969),(708,3350805),(718,3186983),(721,544750141209182833666945351724),(730,3547447),(733,544750141209182828712700510236),(735,16979525732),(738,3547457),(750,62870636594534725597626501),(752,1026909785281298532),(756,3383639),(764,8322318388),(769,3514721),(770,119860996178004),(773,810737003167514676),(774,864780198695960640),(778,729666712316706840),(781,1134996176338190460),(786,1396149973036736534),(790,140200283398314),(798,186923151433795),(819,136354073247864),(835,1139532214243139642),(872,2292174757820739162940200003551238),(873,109962438058024),(880,1396149973036736550),(893,93393098625440303915671572),(910,119860459110452),(937,153933305774087),(938,12483231802),(940,1135033010379825176),(974,7822230220408129495172),(979,119860459012136),(1002,138553096503420),(1025,102262970974261),(1046,3416373),(1048,3416405),(1050,3383607),(1052,3088695),(1053,3416445),(1057,104466155298973),(1058,3514649),(1061,17114341559),(1063,3547445),(1065,120960977461407),(1073,292170473846215003929512673288),(1075,106390084321065884673318929),(1087,1531271707766587412),(1095,116556353404969),(1096,1387138925356941332),(1097,136902687924377),(1100,15385147566806989971476),(1105,3136315816840481808389),(1108,37783433354953238614933524),(1110,138550612820068),(1112,25233924183),(1114,25233924151),(1116,140200283332778),(1119,1026913082138304612),(1129,105561237266496),(1131,11437512782895236112425),(1150,12618104422856248696854),(1157,1117002666804650085),(1160,138551350435869),(1164,12483649703),(1168,12544168821175362166809),(1185,11437373172956055093273),(1188,11363649243207575085076),(1189,125906564653101),(1191,12544348973407935283220),(1192,102266662002753),(1200,119860459159610),(1217,250093207596888775321025060889),(1218,12618104419007823659030),(1222,62870636635070971071570060),(1235,869295894494970001),(1236,1531274456680013844),(1241,11437661434118532382758),(1250,1135032458745028649),(1257,828755251310010501),(1262,120960977199261),(1267,12483076154),(1284,139104060285085),(1285,842274297670394025),(1297,120409275457693),(1310,12147687536),(1313,1139547059998621724),(1315,1135032458745356329),(1321,1135012671294603304),(1326,102262634881053),(1334,138551351279669),(1336,105559894786089),(1337,125357210992681),(1350,136347495735337),(1351,125908309475412),(1353,7896062250293575213208),(1365,109964048506944),(1366,136354744041592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x282207cc0f9001d 0x1344104416b82ee 0x1f7c0f3c34f0383 0x148c10b804283fb) (w 0x7f61a781fd0fc6 0x22e210bc559001d 0xc2c547429b8406 0x8220f9c1fd03e6)) (q (w 0x72c01741fd8da2 0x18b41ea804b0bba 0x3c38785a304e6 0xc7415882390106) (w 0x1ac09181fd0486 0x126c38e83ed02c6 0xc6c1a88a23093e 0x6ac29c8641069e))) (q (q (w 0x58e0f980010cfa 0x8240e5c4df090d 0x48c04185dd015a 0x3c0a1860b00d2) (w 0xac42a7834f07da 0x254418781ab0a72 0x7cc000830b0cfa 0x7320fec3110192)) (q (w 0x7c19e80a7014a 0x3c1c8855d1352 0x20c430b883508be 0x29600085410c32) (w 0x28c063801f0e41 0x126200fc67d0192 0x1bc12181fd014a 0x180c0b1815d0bea)))) (q (q (q (w 0x18f409c85890c42 0x117c2a086191062 0xc44064830b03e6 0x20a037c951061e) (w 0x3c14d82b10bba 0x127c1a983ed04c6 0x48c0378069022a 0x58c00f860b00d2)) (q (w 0x188c2e281390b12 0x20c431e86210c06 0x190422f85410c32 0x254418781ab0a72) (w 0x7cc000830b0cfa 0x82200fc3110192 0x14c38c806f89ba 0x433e830f069e))) (q (q (w 0x74c39283110192 0x7cc2a0861908be 0x50c00740538616 0x822051c67d0192) (w 0x2962a3834d09d2 0x46414d804b0105 0x824275800f0e4a 0x7c20180e106de)) (q (w 0x1a40298123014a 0x6ac29c80a30c16 0xc3c18580c90cfa 0x20c441d89510622) (w 0x41a785410c32 0xf3c003401f83e6 0x18c02580c3005e 0xcf40d580af0c16))))) (q (q (q (q (w 0x324079862d0432 0x2cc1b78951061e 0x20c44a784090622 0x1cc0e3800f0c32) (w 0x143c01d826f0216 0x7cc000845f003e 0x20c1358842800f 0x14940f38724803f)) (q (w 0x3a017c0070e5a 0xa9c36440538536 0x1784066821a80e7 0x1d7c0b08143003e) (w 0x1d7c0d5829b0a4a 0x149421040a38a4a 0x1344051848508e6 0x3c18480c9069e))) (q (q (w 0xa6c10d801e814b 0x82418380a4803f 0x29601782f3069e 0x2ec173827705b5) (w 0x1a4025874d02a2 0x9ac1a0833d0562 0xa6c0c6861b0636 0x14fc0d581430aba)) (q (w 0x1d9c0078307014f 0xd3c17980a50d3a 0xc2406480070002 0x3a052c1f3005e) (w 0xc24064837b014e 0xd3c18380010d3a 0xbe0f98007005e 0xcc01a832b0c89)))) (q (q (q (w 0xd618382808067 0x3a053c3151035 0x18415740af9096 0x186a030c2b70112) (w 0x972044c0d70196 0x30e184830b08fe 0x206c30d81350395 0x80c0f240c78a42)) (q (w 0x205c063811d009e 0x1a40ab816d02ca 0x6ac04481470c36 0x1a40ab816d028a) (w 0x6ac04481470c36 0xc1c12e82930186 0x3241a784690616 0x464523404f8612))) (q (q (w 0x4b402587d507aa 0x1a409181510106 0xa6c0a182b10c36 0x3240d5818d001e) (w 0xc241a78469009e 0x121c1858817060e 0x14c04140898526 0x22410d823d024a)) (q (w 0x13c18381ab031a 0xd3c23483090192 0x4b408d40898616 0x64405681510142) (w 0x63403180570436 0xda417640c38356 0x31e007826b0536 0x11a402780890186)))))) (q (q (q (q (q (w 0x3241858307069e 0xc1c063404f8612 0x41a044c3090192 0x1a1c0b5896113ba) (w 0xc240648089060e 0x226007804f05e6 0x4242808221068d 0xe5c2ac855d0222)) (q (w 0x34421380a5001e 0x1a1c10d80cd018a 0x1dc03c834f0eaa 0x134400240778322) (w 0xd3c28e823b0146 0x1dc0a181910356 0xc24064804f0112 0x16149830705e6))) (q (q (w 0x1214052851d0ccd 0x18c1d7800505b2 0x13c04480770322 0xc1c17983090192) (w 0x34400f40058526 0x1dc185800508de 0xbcc18480c90112 0x3c0278293060e)) (q (w 0x7cc00081d6800b 0x1602780050a4e 0xe5200fc0670191 0x4e00981f10822) (w 0xfa027c1f30ee9 0x148c008403f812a 0x19e00b815e8023 0x29b201cc2bd0071)))) (q (q (q (w 0xec0b3407781d6 0x22629e816e80f3 0x262014c7530051 0xccc00740958a7a) (w 0x28e196800e8133 0x3a061c345001d 0xcdc00740c7866a 0x3e1a0800e8197)) (q (w 0x322068c1290191 0x50406440e18256 0x3ce09280c881d7 0x322083c1270191) (w 0x12140644109825a 0x45624080c88217 0x322035c06b0191 0x64c06440c5818a))) (q (q (w 0x46e0c880c88233 0x322091c1970191 0x33406440d781ae 0x1a603480c8819b) (w 0x322031c0630191 0x6140644125830e 0x4a61c780c8824f 0x322095c34b0191)) (q (w 0x624064412d8332 0x4e60a980c8826b 0x3220a0c1550191 0x4b413240c982a2) (w 0xfe01f81588287 0xe5c04e81350105 0x85c1d2827e826b 0xb141518a92828b))))) (q (q (q (q (w 0x192c20880e90e66 0x51e34185230e26 0x546041802d041d 0x2820a9c12908a5) (w 0x6ec041812d06ce 0x5a4306805500d2 0x3cc0688109005a 0x4ac0a1814080ab)) (q (w 0xbc40a9808100d6 0x147411b405580aa 0x1c4a040c5230e26 0x50e28e85231222) (w 0x2040a1805508d1 0x20628e85230e26 0x16c1b380630141 0xfbc03688a88143))) (q (q (w 0x92428584ad076e 0x43c0de82470496 0xa240fa82ff0076 0x16342d883bd036e) (w 0x22642ff88670c1e 0x1b605e845f09d6 0x1b431280dd03dd 0x22643bb85b10982)) (q (w 0x192c34180bd01d2 0x13ac040845f0ed6 0x147c3bd851d0f06 0x224c29187130efe) (w 0x20c117860c80db 0x8cc3bb82e901ea 0x8dc0a382a31416 0x1ccc162889308d2)))) (q (q (q (w 0x20428e878300da 0x1dec55585230e26 0x29c4367406d8a3e 0x147c3bd406d80da) (w 0xe62036c0df00da 0x16e1d583a700b6 0x2060a081c905dd 0x155a06fc0630281)) (q (w 0x4641b140e98216 0xa642ab40f585a2 0x43e17e82808217 0x20a0a1c29f1035) (w 0x1dea0a3c0cb018e 0x40f940b98172 0x1d9c011874c82a7 0x6b2011c28b0512))) (q (q (w 0x720aac1d50372 0x134440483830162 0x137c37381b50e9a 0x34417640b1898e) (w 0x38c10987f282af 0x20d40ed832b01ba 0x6d43a688b50c2e 0xdac0e8415d8d3a)) (q (w 0x2c40ae872d0592 0x13743db84d11012 0x131c26f86e7037e 0x14ac14a40b18d3a) (w 0x2c626888090162 0x3340aec0c50c35 0xcac06e81130626 0x20d416882e101da))))))) (q (q (q (q (q (q (w 0x39405286170f06 0x14ac02e852d0e5a 0x6fc0da874d0162 0x202426381db03aa) (w 0x1edc26f86e709a2 0x31407340b189ba 0x138c08f82bf040a 0x20c416882e106aa)) (q (w 0x2940aa86190f06 0xff43f2872d01ca 0x1fcc295805d043e 0x26141c140e583d6) (w 0x1d3407181a90716 0x1e0c30b80390bd2 0x14d439680051162 0x1fcc072869d0a5a))) (q (q (w 0x202426380b103d6 0x1edc26f86e709a2 0x167407e40b189ba 0x224415285c90492) (w 0x228c42785b506f2 0x2244c280790be2 0x13405e840101c6 0x2f403a83cb10fe)) (q (w 0x1d341c185350802 0x143c180390046 0x19bc34e852d0e5a 0x7ac3f984df0dce) (w 0x134440484dd0f6e 0x70c30d4023898e 0x33201cc11f13a6 0xe40df861b0626)))) (q (q (q (w 0x3b40d0807d0156 0xe602e836d05a2 0xe4026c0050f05 0x1b9c26380b10e5a) (w 0x1edc268880909be 0x1344404852d09ba 0x1f626888ac8073 0x100449083cb06c9)) (q (w 0x14ac02487e50aea 0x2244080801b010e 0x20b4144880910c6 0x16cc42285b11062) (w 0x1f9200dc0e30656 0xe434e80bd0522 0x6a024c07d0e5a 0x1c43f9401b8a6e))) (q (q (w 0x1f439680490036 0x8c0ed81b50e9a 0x1edc05880390d3a 0x131c26f84dd0dce) (w 0x14396401b89a2 0x1a406681588047 0x19c48588068073 0x6c40b40498906)) (q (w 0x1f607982ec80d3 0x1f2043c2930bf1 0x6bc45f400f801e 0xd3c291880702c2) (w 0x14bc40280870622 0x51a03ec34f0172 0xc0c3af4089850a 0x68c4d340ab8146))))) (q (q (q (q (w 0x1f4055877a8163 0x2e604581468157 0x48c04140cd86c6 0x48c114817481cb) (w 0x182073c0ff024a 0xbb43af40618132 0x8a41568125060a 0x1dec1ad835d038a)) (q (w 0x48c1b1409980fa 0x51c3af808b060a 0x1f43bd80990146 0x1ec12683b48133) (w 0xd7404d83030ebe 0x1f43bd80ab06b6 0x20e4152407b8132 0x93c07980828133))) (q (q (w 0x45403581588137 0xb2425786de8157 0x201c03e877b00f6 0x1d7a03dc0870a46) (w 0x1f613f80a305fa 0x21e03d87250216 0x3a403d807d0e49 0x26a203ec0870842)) (q (w 0x4bc3aa408780ea 0x12bc2df40e985fa 0xbec1e640fd8dbe 0x40607c80fc81ff) (w 0x9da043c0bd010d 0x364004c0090446 0xbf4070806302b2 0x51c063875f0346)))) (q (q (q (w 0x9fc22988530146 0x149c1c6807b0e4a 0x3e403e81770842 0x3fc39240d981fa) (w 0x36606c80e180f6 0x1fa07cc0a30151 0x2f40718087092a 0x22d4311857100ff)) (q (w 0x114c0a4821281ff 0x3fc3f581450217 0x5dc21085550906 0x1a5406c807d0cc6) (w 0x16fc03d87250202 0x1d7a03ec0e1053a 0x9f415e80e705f6 0x1c940f6807d0e8a))) (q (q (w 0x7203ec0fd00f6 0x149c3a287df01fe 0x1f417e875f04fa 0x16fc07e87250cc6) (w 0x40434a80d900f6 0x91410382ee80fb 0x36608480df0282 0x38603d80050e49)) (q (w 0x1dea03ec07d0ef6 0x1c92070c0e1025e 0x1f4404807b05fe 0xaac00c839680f7) (w 0x38403d875e80fb 0x206079808080f7 0xb541b180b906b9 0xb0407340b98232)))))) (q (q (q (q (q (w 0x39e05182ea81c3 0x1b207ec2d30765 0x143c040ff800a 0x1e0207fc0ff0203) (w 0xa040088523061e 0x3c04140ff81fe 0x4ac38e411380a6 0x34430541158252)) (q (w 0x70403d411f84d2 0x1e0207fc0ff0293 0x14140415f80da 0xe5a0b1c01102c3) (w 0x142bc4165826e 0x1ec26c815f01fe 0x114c084854282cf 0x5dc29487a70d92))) (q (q (w 0x1b3c37381330aae 0x13a0b4c0ff02ce 0x149c027416b8a5e 0x14a418386c882db) (w 0x5a40b386cf0dce 0x148c0b040ff81fe 0x57c0b3c0010d36 0x5a60af816102d6)) (q (w 0x5a20b5c52902c1 0x5a603d84d901fe 0x37c0ac80d7023d 0x3c0418063025a) (w 0x6417c871100a6 0x1a7206bc52f000a 0x101c136411f83ae 0x14bc146416f9036)))) (q (q (q (w 0x19e40bac0050d92 0x3fe0b486cf01fe 0x85c1cb805f04fd 0x1ec469815e80bf) (w 0x6160b08a7282d3 0x1c841388297019d 0x13c07f81850612 0x45c02f40cf94e6)) (q (w 0xe2418883090e5a 0x17e53980ff019e 0x42067c31101fd 0x17c53980ff061a) (w 0x45e268807a80bf 0x47a02fc14900bd 0x13c02f80010622 0x5ba02fca7301fe))) (q (q (w 0x149c1ec41498a4e 0x14bc539805f01fe 0x14021405f80be 0x1b3a0b7c5230087) (w 0x1b22067c05f019e 0x33c37385290612 0x17e02f86cf01fe 0x33e0af807b04ce)) (q (w 0x2632033c4d100cd 0xb4041806306ce 0x14e0ca800f00a6 0x28207fc26702c5) (w 0x964089812d015a 0x47c17c84d70d02 0x47c0b383110002 0x3fe07f804f0002))))) (q (q (q (q (w 0x33a08fc0530e21 0x3fe03d805f01fe 0x33a096c0050cf9 0x148c1124163861e) (w 0x59e06781631036 0x3fc0b3816300d1 0x3fc0b580ce81ff 0x17c00b807b09a2)) (q (w 0x3fe297828080bf 0x35a0b1c52f00bd 0x33c02f830f0622 0x35c0b1872c81af) (w 0x17c29380cf000a 0x33e097880280bf 0x2e440d80d780be 0x1d520b1c28100be))) (q (q (w 0x1a7434d812f033a 0x1a6a0b1c05f02c6 0x58c008c5230022 0x35e06b828082c7) (w 0x38c19188d70051 0x16ac3f98835108a 0x1edc4a482790b4e 0x1f9426289c5017a)) (q (w 0x1d5406b86e71036 0x1ec140803b025e 0xa60b1805f069e 0xa601485231559) (w 0x1d320b1c0cf0501 0x1d2a070c81b01c2 0x38406b852300c2 0x1f2014c05f0052)))) (q (q (q (w 0x36a030c05f0336 0x6600c805f0336 0x6416f80cd0305 0x17c0cd852f00c2) (w 0x6602f8029015e 0x592014c281062a 0x1b9c4e287b702f2 0x29c02f819b0052)) (q (w 0x50a014c0190502 0x17c0148523025e 0xc5c14040198032 0x1a740868a5c8053) (w 0x11a030c01900be 0x1d5413c87f30802 0x131426d812f0f6e 0x17c03d894900c2))) (q (q (w 0x6405f866f0dce 0x11c057874c808f 0x6402f80290fca 0x6414083130502) (w 0x4bc0ff40298a46 0xa440d804780be 0x3a414040298032 0xa6290802880c3)) (q (w 0xa440d80470031 0x56408881348033 0x31c114836300c6 0xa60cd80cb028e) (w 0x62023c17d0e21 0x66c1af407d895e 0x1f408b81a4814f 0xbfc14040198032)))))))) (q (q (q (q (q (q (q (w 0x2c405187550592 0x9fc00c805f028e 0xd6c0c7825280fb 0x99c03d40b186ba) (w 0x3ba03ec01900fa 0x206c07e87b709a6 0x1f400c807b04ce 0xbec3b3401980be)) (q (w 0x29e0d380a680fb 0x147416f82fb0051 0x1d5409985290502 0xb2c08740298146) (w 0x6401480a30eaa 0x147416f402980be 0xa600c80290a52 0x19e29f806700f5))) (q (q (w 0xc0402340298052 0x2bc014827e808f 0x5c4012402980be 0x21c3f140bf813a) (w 0x19ac3f882810e96 0xaf40eb845504ce 0xb4429382c905a6 0xb4c0a38357017e)) (q (w 0x21e13f852705a2 0xd0c4f382fd0e39 0x28c1648133071a 0x1e740ac40bf84fe) (w 0xdcc02440c781be 0x9fc0a380bf013a 0xa4169807b010e 0x92014c01900be)))) (q (q (q (w 0x11c03d40498266 0xd8c04f80490116 0x28c0a381a30052 0x9ea023c05f0032) (w 0x14a402340498162 0xa400c805f0092 0xa6021806c8033 0xa6014800504e9)) (q (w 0xa4389802f0501 0x1b413a40298032 0x148c26a81b0805f 0xa4032807b0052) (w 0x10e291881a8053 0x4600280110501 0x10a023c11b0225 0x14305404389b2))) (q (q (w 0x32406880fb0096 0x9a4007811300c6 0xc3c023825f061e 0xb6c1bd812d0622) (w 0x1c72024c1610a7e 0x11c17680ab0212 0xc441bd825f0546 0x1240968005044a)) (q (w 0xa4297802f0052 0x11c2978022808f 0x3fa011c02f0052 0xa6000804f000a) (w 0x8c017807b09b2 0xbc0ba86ce805f 0x2940b040238046 0xa8c054402f880e))))) (q (q (q (q (w 0x640178a72808f 0x8c0b680230a52 0x1b3c0b786e4805f 0x14a40524049805e) (w 0xbc36780190046 0x8e01185270092 0x1ec268801102d1 0xa2008c023002e)) (q (w 0x5a403d801109a2 0x23f2008c023002e 0x4e2014c15b091e 0x42017c127020e) (w 0x15e2024c15f044a 0x57c0088293061e 0x8c00b81170092 0x57c01a80108047))) (q (q (w 0x4603380230a52 0xb441ae808901e9 0xc6440d40238232 0x16406a8890806b) (w 0x4bc06940498502 0x51a025c0110502 0x17e1ad83630246 0x1960a3812506b9)) (q (w 0xb2402f8285057e 0x19c025406d84b6 0x21e09280e48097 0x42044c5290095) (w 0xd2036c04b00da 0x224025806d0a46 0x28f4025403580ce 0xd2018c04b0062)))) (q (q (q (w 0xc6018807b09aa 0x8e05c80230dc9 0x206c0d382d300bd 0x102c03c40358dce) (w 0x16c0d9838b039e 0x21fc37d836f0092 0x42c3f8839d00ea 0x290c2ab8177047e)) (q (w 0x1a6c3f180590cd6 0x1b94001828101aa 0x8fa024c51d042e 0x1fc45218557011a) (w 0x1243da839f01e2 0x1f8c372869b034e 0x147433580590006 0x1ec01a8023028a))) (q (q (w 0x4414080310032 0x1ec28e8a8c8007 0x1edc13c87f28047 0x1a7426d84c51306) (w 0x206c3f280e10172 0x1ec14080030046 0xe01880110032 0x17c04580650451)) (q (w 0x8e0d380f48033 0x1b84312808503b9 0x98201ac31b028e 0x8c40ae404989b2) (w 0x15c0ed80bb043a 0x1d3418d81470dc2 0x1cb401e82d10456 0x124001403d8232)))))) (q (q (q (q (q (w 0x19c008806100f6 0x832001c0670292 0x28c0a38091012e 0x69c164814b06c6) (w 0x443738049811e 0x10c01880030a52 0xe001852900f6 0x42021c0f909c1)) (q (w 0xbba001c003019e 0x19c001404b81d6 0x1ec26887288007 0x96a001c0030502) (w 0x4401880030092 0x28f4001401180ce 0x136403d801109aa 0xbba001c07b0022))) (q (q (w 0x8a2008c0830406 0x90404d40318102 0x80c025818a8093 0x48c11482450106) (w 0x12ac001404b824a 0x166295800280af 0xc1402dc12f0e21 0x186296800280bf)) (q (w 0xa032c51f0005 0x60400140678a4a 0x1d610a800280db 0xa03cc94b0005) (w 0x1d64001407b846a 0x20e27880028103 0xa00ec0570039 0x95c0014057843e)))) (q (q (q (w 0x360068002810b 0xa044c2510005 0x534001408b81da 0x20604086828007) (w 0x1b4a046c0830f01 0x4bc3b3408f870a 0x27605781008123 0x4204fc0270275)) (q (w 0x3640918125048a 0x18c02440118212 0x12600181a70276 0xc0d3809f0111) (w 0x37404c409f80b2 0x7ac10988b503b6 0x26426e87ac8133 0x26600b828900b2))) (q (q (w 0x125c27381fb0a15 0x4140bf808902f6 0xe2c1d184fb03be 0x1d40d481ad0082) (w 0xa3c15281db0492 0x22c34780171286 0x1f6c32b8201069e 0x1060d3857100b2)) (q (w 0x1eb403ac4dd002d 0x160c18a80590082 0x188c30f88350bd2 0x2643ed88b10c2e) (w 0x16438f828904de 0x2462020c0590fca 0xc0d381730092 0x84c28a89b28093))))) (q (q (q (q (w 0x7402484e7069a 0x22c0f5867d03b6 0x150430b88350822 0x4f407c8710803b) (w 0xd3444c83f10a96 0x27c2738085002e 0x1cb422f801d0e32 0x150431086030c32)) (q (w 0xc5c043820a803b 0x5c0dc801b0093 0x1374344408783f2 0x82c44c8119017a) (w 0x6a045c01b08be 0x139c00b808b062e 0x186400e8087013e 0x1e200ec26f0a82))) (q (q (w 0x5c113801b01ce 0x1c62043c13f03f2 0xc5400d407580ea 0x21c03a808b802e) (w 0x14433e401d803a 0xbac20d8131045a 0x28c10880f905da 0x2141a6854b0e22)) (q (w 0xdbc059808909ce 0x1c8422f83e11352 0x150430c88310e5a 0xf403f869c80a3) (w 0x14402487f309c6 0x188c2b8883502aa 0x17a401b86191062 0xa9201ec5410c2e)))) (q (q (q (w 0x38c04a81bd03c6 0x26a028c8671286 0xb4408c8359050a 0xd3428a80510cfa) (w 0xa4051801709de 0xe6c03c83191352 0x1d4390845f0606 0x5541a7872d0e2a)) (q (w 0x180c30c8831106a 0x185c2f480370c42 0x5a014c26f0a82 0x22c01440178036) (w 0x10400e826f007a 0x1c3c18a80488037 0x55400d873f0e9a 0x223c36c401b80b2))) (q (q (w 0x3200ec0590036 0x2d4015804b0022 0x361a780210ec6 0x4608c80310055) (w 0x28c13481f704aa 0xa61a780210d9a 0x55c30a807b0085 0x258201bc68104d2)) (q (w 0x8a4018806b005e 0xdc08c802b02b2 0x2cc06080bd006a 0xd3c0108029008a) (w 0x20c405b86210c06 0x20d40198315001a 0xc5c22f82ff0c2e 0x18f404785410c32))))))) (q (q (q (q (q (w 0x117c2a086191062 0x6c039826f003a 0x4433f400d80d2 0x11439880bd0146) (w 0xc5418b874905fe 0x1d3438786cb0042 0x3439f86450e6a 0x19c1a780590036)) (q (w 0x25c16e400d80c2 0x44c056802b0236 0xc18b82ff0ea2 0x13c3c18275062a) (w 0x3402c80a50e26 0x58c006c06100ce 0x234030800d1036 0x36033800d1036))) (q (q (w 0x69c05380a1028d 0x7c00b812f00f2 0x47a008c00d02aa 0x1cb4000867d05f2) (w 0x16402787130206 0x2040a980548003 0x5e000823700b2 0x400b823700a5)) (q (w 0x34008800108d2 0x9c0f480888003 0xac01680f30282 0x4a4063401180b2) (w 0x18c08e8009002a 0x27c065814700da 0x1640d380030306 0x340978155003e)))) (q (q (q (w 0x1cb4181805a8013 0x1f40978078802b 0x40048015802a 0x540114009825e) (w 0x1c4a004c12f0012 0x67c00840158242 0x4a408484528023 0xb4031813b010a)) (q (w 0xbe4388800f0226 0x1c4c081872d0006 0x164008804e801f 0x3c0aa801f000a) (w 0x3c026800f08d2 0x4004800f046e 0x44401f4001801a 0xe4062860a8013))) (q (q (w 0x1c4408a82690b76 0x1ca007c19505f2 0x66c1cb40118002 0x4dc0108604802f) (w 0x2200dc1290256 0x6c00b802506da 0xd3c02c801905be 0x1a2004c00d0336)) (q (w 0x440008009062a 0x360cf80768013 0x2410484df14a5 0xc4438940018002) (w 0x26396800100be 0xc2417e80910f05 0x1840048001062e 0x206c0b1800180ce))))) (q (q (q (q (w 0x206a004c0610002 0x400487810106 0x26057800180ce 0x3da008c1b903b1) (w 0x18640da883103d6 0x2942a082750d06 0x5401d82950002 0x5e0048059009e)) (q (w 0xc15a80c302a1 0x17a44c2831501ba 0xe2c0a788b10c2e 0x13c0da81f100e2) (w 0xe02c80110076 0x2a00cc28d0cf1 0x24c063804700f6 0x67c01581e1050e))) (q (q (w 0xa5400c83150022 0x1402c804f002a 0x4400b801f0006 0x13c00a82950002) (w 0xa0a001c0590012 0x164004800300de 0x13c14a8015062e 0x15a001c0590012)) (q (w 0x3a005c01300ba 0x1c4c1128059000e 0x29413a40078e5a 0x1402c800c801f) (w 0x24003800f032a 0x4001800b00b2 0x24441ec87128007 0x19c03080090006)))) (w 0xc04e82808007 0x51403280610002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  intro h28 h30 h44 h52 h58 h63 h64 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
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
  have u94 := (R u30 Z1500 30)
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
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4152 u63 63),(R u1 Z6 1),(R u1 Z6 1)⟩,Z970,(R u57 Z2067 57),Z3760⟩,⟨(R u71 Z331 71),Z1220,Z2373,Z3944⟩,⟨(R (R Z569 u28 28) u44 44),(R u30 Z1508 30),(R (R Z2855 u117 117) u120 120),Z4010⟩,⟨Z779,Z1756,Z3386,Z4076⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1072 u69 69) u117 117),(R (R Z2220 u105 105) u123 123),Z3863⟩,⟨Z386,(R Z1363 u28 28),(R (R Z2482 u111 111) u128 128),Z3960⟩,⟨(R Z621 u5 5),Z1564,(R u122 (R u121 Z2975 121) 122),Z4026⟩,⟨Z803,Z1846,Z3524,Z4099⟩⟩,⟨⟨Z141,(R Z1128 u94 94),Z2266,Z3903⟩,⟨Z460,Z1427,(R u52 Z2648 52),Z3977⟩,⟨Z680,Z1595,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4042⟩,⟨Z892,(R u101 Z1898 101),Z3616,Z4117⟩⟩,⟨⟨Z285,Z1177,Z2342,Z3926⟩,⟨Z499,Z1445,(R u52 Z2666 52),Z3994⟩,⟨(R u7 Z723 7),(R Z1657 u128 128),(R (R (R Z3263 u111 111) u123 123) u125 125),Z4060⟩,⟨Z926,(R u37 (R u7 Z1962 7) 37),Z3708,(R Z4136 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4156,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,(R (R Z2138 u44 44) u58 58),Z3776⟩,⟨(R u7 Z340 7),(R u57 Z1239 57),Z2378,Z3948⟩,⟨Z576,(R u30 Z1512 30),Z2875,Z4014⟩,⟨Z788,Z1763,Z3420,Z4083⟩⟩,⟨⟨(R u65 Z69 65),(R u30 Z1091 30),Z2251,Z3873⟩,⟨Z410,Z1367,(R u57 Z2497 57),Z3964⟩,⟨Z631,Z1581,(R u122 (R u121 Z2979 121) 122),(R Z4030 u120 120)⟩,⟨(R u1 Z823 1),(R Z1867 u116 116),Z3564,Z4103⟩⟩,⟨⟨Z164,(R u7 Z1146 7),Z2270,Z3908⟩,⟨Z472,Z1431,(R u52 Z2653 52),Z3981⟩,⟨Z687,Z1603,(R u57 Z3111 57),(R Z4046 u120 120)⟩,⟨Z901,(R u37 Z1907 37),Z3632,Z4121⟩⟩,⟨⟨Z290,Z1191,Z2356,(R Z3932 u120 120)⟩,⟨Z522,(R (R Z1494 u89 89) u94 94),Z2755,(R Z3998 u63 63)⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1677 1) 37),Z3328,(R Z4064 u63 63)⟩,⟨Z945,(R u101 (R u71 Z1997 71) 101),Z3716,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4160,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1020 u116 116),Z2170,Z3829⟩,⟨(R u71 Z362 71),(R u57 Z1251 57),(R Z2408 u63 63),Z3952⟩,⟨Z588,(R u30 Z1516 30),(R u57 Z2922 57),Z4018⟩,⟨Z795,Z1791,Z3437,Z4087⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1108,Z2256,Z3878⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1391 u89 89) u123 123),(R Z2566 u58 58),Z3968⟩,⟨Z644,Z1585,(R u122 Z2998 122),Z4034⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1873 37),Z3574,Z4108⟩⟩,⟨⟨Z181,(R u71 Z1163 71),(R u101 Z2311 101),Z3916⟩,⟨Z479,Z1437,(R u52 Z2658 52),Z3986⟩,⟨(R Z699 u94 94),(R u30 Z1609 30),(R u30 Z3178 30),Z4050⟩,⟨Z905,(R u101 Z1934 101),Z3654,Z4127⟩⟩,⟨⟨(R u7 Z315 7),Z1200,Z2362,Z3936⟩,⟨Z531,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2770,Z4002⟩,⟨Z758,Z1723,Z3339,Z4068⟩,⟨Z952,Z2028,Z3724,Z4144⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4164 u63 63) u120 120),Z35,Z35⟩,Z1050,(R Z2195 u44 44),Z3859⟩,⟨(R u71 Z366 71),(R u122 Z1330 122),(R (R Z2456 u44 44) u64 64),(R Z3956 u120 120)⟩,⟨Z596,(R u30 Z1520 30),(R u57 Z2927 57),Z4022⟩,⟨Z799,Z1817,Z3471,Z4094⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1123 u94 94),Z2261,Z3898⟩,⟨Z453,Z1422,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3973⟩,⟨(R u30 Z664 30),Z1590,(R u57 Z3013 57),Z4038⟩,⟨Z878,(R u101 Z1889 101),Z3610,(R Z4113 u63 63)⟩⟩,⟨⟨Z185,(R u71 Z1171 71),Z2332,Z3922⟩,⟨Z490,Z1441,(R u52 Z2662 52),Z3990⟩,⟨(R Z704 u94 94),(R Z1653 u94 94),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4056⟩,⟨Z915,(R u101 Z1938 101),Z3670,(R Z4131 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z1209,Z2369,Z3940⟩,⟨Z541,(R u30 Z1504 30),(R (R Z2802 u117 117) u120 120),Z4006⟩,⟨Z775,Z1735,Z3359,Z4072⟩,⟨Z964,Z2052,Z3754,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4153,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z973,(R u57 Z2070 57),Z3762⟩,⟨(R u71 (R Z333 u69 69) 71),Z1222,Z2374,Z3945⟩,⟨(R (R Z570 u28 28) u44 44),(R u30 Z1509 30),(R (R Z2856 u117 117) u120 120),Z4011⟩,⟨Z782,Z1757,Z3388,Z4077⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1075 u69 69) u117 117),(R (R Z2221 u111 111) u123 123),Z3864⟩,⟨Z387,(R Z1364 u28 28),(R (R Z2484 u111 111) u128 128),Z3961⟩,⟨Z626,Z1565,(R u122 (R u121 Z2976 121) 122),Z4027⟩,⟨Z804,Z1848,Z3545,Z4100⟩⟩,⟨⟨Z155,Z1129,Z2267,Z3904⟩,⟨Z461,Z1428,(R u52 Z2649 52),Z3978⟩,⟨Z682,Z1597,(R u122 Z3094 122),Z4043⟩,⟨Z894,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3618,Z4118⟩⟩,⟨⟨Z287,Z1182,Z2345,Z3927⟩,⟨Z503,Z1447,(R u52 Z2667 52),(R Z3995 u120 120)⟩,⟨(R u7 Z725 7),(R (R Z1658 u94 94) u128 128),Z3319,(R Z4061 u120 120)⟩,⟨Z928,(R u37 (R u7 Z1971 7) 37),Z3710,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4157 u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1017,(R (R Z2140 u44 44) u58 58),Z3801⟩,⟨(R u7 Z341 7),(R u57 Z1242 57),Z2380,Z3949⟩,⟨Z579,(R u30 Z1513 30),(R Z2883 u64 64),Z4015⟩,⟨Z790,Z1765,Z3432,Z4084⟩⟩,⟨⟨(R u65 Z70 65),Z1103,Z2253,Z3874⟩,⟨(R u65 Z415 65),(R Z1388 u89 89),Z2541,Z3965⟩,⟨Z632,Z1582,(R u122 (R u121 Z2980 121) 122),Z4031⟩,⟨(R u65 Z840 65),(R Z1868 u116 116),Z3569,Z4104⟩⟩,⟨⟨Z178,(R u7 Z1149 7),Z2272,Z3909⟩,⟨Z473,Z1432,(R u52 Z2654 52),Z3982⟩,⟨Z689,Z1604,(R u57 Z3112 57),Z4047⟩,⟨Z902,(R u37 Z1910 37),Z3633,(R Z4124 u120 120)⟩⟩,⟨⟨Z293,Z1193,Z2358,Z3933⟩,⟨Z523,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2764,Z3999⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1692 65) 101),Z3331,Z4065⟩,⟨Z947,(R u101 (R u71 Z2000 71) 101),Z3718,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4161 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1021 u116 116),(R Z2191 u44 44),Z3830⟩,⟨(R u71 Z363 71),Z1288,Z2435,Z3953⟩,⟨Z593,(R u30 Z1517 30),(R u57 Z2924 57),Z4019⟩,⟨Z796,Z1799,Z3439,Z4088⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1109,Z2257,Z3879⟩,⟨Z440,(R Z1392 u123 123),(R (R Z2590 u113 113) u116 116),Z3969⟩,⟨(R Z647 u69 69),Z1586,(R u57 Z3001 57),Z4035⟩,⟨Z864,(R u37 Z1879 37),Z3578,(R Z4110 u120 120)⟩⟩,⟨⟨Z182,(R u71 Z1165 71),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3919⟩,⟨Z480,Z1438,(R u52 Z2659 52),Z3987⟩,⟨(R Z701 u94 94),(R (R Z1631 u28 28) u64 64),(R (R Z3179 u58 58) u64 64),Z4052⟩,⟨Z906,(R u101 Z1935 101),Z3661,Z4128⟩⟩,⟨⟨(R u7 Z316 7),Z1202,Z2365,(R Z3937 u63 63)⟩,⟨Z535,(R u30 Z1501 30),Z2798,Z4003⟩,⟨Z768,Z1726,Z3351,Z4069⟩,⟨Z956,Z2031,Z3750,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4165,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1051,Z2205,Z3860⟩,⟨(R u71 Z368 71),(R (R Z1335 u89 89) u94 94),(R (R Z2458 u44 44) u64 64),Z3957⟩,⟨Z597,Z1553,(R u57 Z2928 57),Z4023⟩,⟨Z800,Z1818,Z3472,(R Z4095 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1124 u94 94),Z2262,Z3899⟩,⟨Z455,Z1423,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3974⟩,⟨(R u30 Z668 30),Z1591,(R u57 Z3014 57),Z4039⟩,⟨Z879,(R u101 Z1890 101),Z3613,Z4114⟩⟩,⟨⟨Z186,(R u71 Z1172 71),Z2335,Z3923⟩,⟨Z491,Z1442,(R u52 Z2663 52),Z3991⟩,⟨(R u7 Z710 7),(R (R Z1654 u94 94) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4057⟩,⟨Z917,(R u101 Z1939 101),Z3690,Z4132⟩⟩,⟨⟨(R u71 Z327 71),Z1210,Z2370,Z3941⟩,⟨Z545,(R u30 Z1505 30),Z2806,Z4007⟩,⟨Z776,Z1750,Z3382,Z4073⟩,⟨Z966,Z2055,Z3756,(R Z4149 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4154 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,Z976,(R u57 Z2074 57),Z3763⟩,⟨Z334,Z1225,Z2375,Z3946⟩,⟨(R (R Z571 u28 28) u44 44),(R u30 Z1510 30),Z2869,Z4012⟩,⟨Z785,Z1758,Z3390,(R Z4078 u63 63)⟩⟩,⟨⟨(R u65 Z64 65),Z1076,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3866⟩,⟨(R u1 Z389 1),(R Z1365 u28 28),(R (R Z2485 u111 111) u128 128),Z3962⟩,⟨Z628,(R Z1577 u63 63),(R u122 (R u121 Z2977 121) 122),Z4028⟩,⟨Z811,Z1853,Z3546,(R Z4101 u63 63)⟩⟩,⟨⟨Z158,(R u7 Z1135 7),Z2268,Z3905⟩,⟨Z467,Z1429,(R u52 Z2651 52),(R Z3979 u63 63)⟩,⟨Z683,Z1598,(R (R (R Z3103 u116 116) u123 123) u128 128),Z4044⟩,⟨Z895,Z1905,Z3619,Z4119⟩⟩,⟨⟨Z288,Z1184,Z2346,Z3928⟩,⟨Z512,Z1473,Z2722,Z3996⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1666 1) 37),Z3321,Z4062⟩,⟨Z935,(R u37 (R u7 Z1973 7) 37),Z3713,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4158 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1018 u116 116),(R (R Z2141 u44 44) u58 58),Z3823⟩,⟨(R u7 Z342 7),(R u57 Z1248 57),Z2381,Z3950⟩,⟨Z580,(R u30 Z1514 30),(R u57 Z2919 57),(R Z4016 u63 63)⟩,⟨Z791,Z1773,Z3433,Z4085⟩⟩,⟨⟨(R u65 Z71 65),Z1105,Z2254,Z3875⟩,⟨(R u65 Z418 65),(R (R Z1389 u89 89) u123 123),(R u52 Z2557 52),Z3966⟩,⟨Z635,Z1583,(R u122 (R u121 Z2981 121) 122),Z4032⟩,⟨(R u65 Z843 65),(R Z1869 u116 116),Z3570,Z4105⟩⟩,⟨⟨Z179,(R u71 Z1158 71),Z2273,Z3910⟩,⟨Z477,Z1434,(R u52 Z2655 52),Z3983⟩,⟨Z691,Z1605,(R u57 Z3123 57),Z4048⟩,⟨Z903,(R u101 Z1932 101),Z3644,(R Z4125 u120 120)⟩⟩,⟨⟨(R u7 Z306 7),Z1197,Z2359,Z3934⟩,⟨Z525,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2767,Z4000⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1698 65) 101),Z3333,Z4066⟩,⟨Z948,Z2011,Z3719,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4162 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1022 u116 116),(R Z2193 u44 44),Z3854⟩,⟨(R u71 Z364 71),(R (R Z1312 u28 28) u58 58),Z2439,Z3954⟩,⟨Z594,(R u30 Z1518 30),(R u57 Z2925 57),Z4020⟩,⟨Z797,Z1813,Z3443,Z4090⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1112,Z2258,Z3881⟩,⟨Z444,(R (R Z1393 u89 89) u123 123),Z2594,Z3970⟩,⟨(R Z651 u69 69),Z1588,(R u57 Z3002 57),Z4036⟩,⟨Z866,(R u37 Z1880 37),Z3579,Z4111⟩⟩,⟨⟨Z183,(R u71 Z1167 71),Z2329,Z3920⟩,⟨Z483,Z1439,(R u52 Z2660 52),Z3988⟩,⟨(R Z702 u94 94),Z1637,(R u122 Z3201 122),Z4053⟩,⟨Z907,(R u101 Z1936 101),Z3663,Z4129⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1203,Z2366,(R Z3938 u63 63)⟩,⟨Z538,(R u30 Z1502 30),Z2799,Z4004⟩,⟨Z770,Z1729,Z3352,Z4070⟩,⟨Z958,Z2034,Z3752,(R Z4146 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4166 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1054,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3861⟩,⟨(R u71 Z369 71),Z1341,(R (R Z2460 u44 44) u64 64),Z3958⟩,⟨Z598,Z1558,(R u122 (R u121 Z2973 121) 122),Z4024⟩,⟨Z801,Z1831,Z3498,(R Z4096 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1126 u94 94),Z2263,Z3900⟩,⟨Z456,Z1425,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3975⟩,⟨(R u30 Z671 30),Z1592,(R u57 Z3015 57),Z4040⟩,⟨Z884,(R u101 Z1891 101),Z3614,Z4115⟩⟩,⟨⟨Z187,(R u71 Z1174 71),Z2340,Z3924⟩,⟨Z493,Z1443,(R u52 Z2664 52),Z3992⟩,⟨(R u7 Z713 7),(R (R Z1655 u94 94) u128 128),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4058⟩,⟨Z919,(R u101 Z1940 101),Z3696,Z4133⟩⟩,⟨⟨(R u71 Z328 71),Z1213,Z2371,Z3942⟩,⟨Z546,(R u30 Z1506 30),Z2850,Z4008⟩,⟨Z777,Z1751,Z3384,Z4074⟩,⟨Z968,(R Z2060 u120 120),Z3758,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4155,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u52 Z986 52),Z2117,Z3764⟩,⟨(R u7 Z339 7),(R Z1233 u120 120),Z2376,Z3947⟩,⟨(R (R Z572 u28 28) u44 44),(R u30 Z1511 30),(R u52 Z2871 52),(R Z4013 u120 120)⟩,⟨Z787,Z1760,Z3401,Z4080⟩⟩,⟨⟨(R u65 Z68 65),(R u30 Z1087 30),Z2250,Z3868⟩,⟨(R u1 Z395 1),(R Z1366 u28 28),(R (R Z2486 u111 111) u128 128),Z3963⟩,⟨Z629,Z1580,(R u122 (R u121 Z2978 121) 122),Z4029⟩,⟨(R u1 Z814 1),(R Z1865 u116 116),Z3563,(R Z4102 u63 63)⟩⟩,⟨⟨Z161,(R u7 Z1137 7),Z2269,Z3906⟩,⟨Z469,Z1430,(R u52 Z2652 52),Z3980⟩,⟨Z685,Z1600,(R u57 Z3110 57),Z4045⟩,⟨Z897,(R u37 Z1906 37),Z3620,Z4120⟩⟩,⟨⟨Z289,Z1187,Z2348,Z3930⟩,⟨Z520,Z1487,Z2753,Z3997⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1672 1) 37),Z3322,Z4063⟩,⟨Z940,(R u101 (R u71 Z1988 71) 101),Z3715,(R Z4139 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4159,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1019 u116 116),(R (R Z2143 u44 44) u58 58),Z3827⟩,⟨(R u7 Z344 7),(R u57 Z1250 57),Z2389,Z3951⟩,⟨Z586,(R u30 Z1515 30),(R u57 Z2921 57),Z4017⟩,⟨Z794,Z1788,Z3434,Z4086⟩⟩,⟨⟨Z87,Z1106,Z2255,Z3876⟩,⟨(R u65 Z424 65),(R (R Z1390 u89 89) u123 123),Z2560,Z3967⟩,⟨Z641,Z1584,(R u122 (R u121 Z2982 121) 122),(R Z4033 u63 63)⟩,⟨(R u65 Z849 65),(R Z1870 u116 116),Z3572,Z4106⟩⟩,⟨⟨Z180,(R u71 Z1161 71),Z2275,Z3914⟩,⟨Z478,Z1436,(R u52 Z2656 52),Z3984⟩,⟨Z696,Z1606,Z3158,(R Z4049 u63 63)⟩,⟨Z904,(R u101 Z1933 101),Z3645,Z4126⟩⟩,⟨⟨(R u7 Z314 7),Z1199,Z2361,Z3935⟩,⟨Z529,(R (R Z1497 u94 94) u125 125),Z2768,Z4001⟩,⟨(R u71 Z748 71),Z1712,Z3337,Z4067⟩,⟨Z950,Z2025,Z3722,(R Z4143 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4163 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1044 u5 5),(R Z2194 u44 44),Z3858⟩,⟨(R u71 Z365 71),(R u122 Z1329 122),Z2444,Z3955⟩,⟨Z595,(R u30 Z1519 30),(R u57 Z2926 57),Z4021⟩,⟨Z798,Z1814,Z3469,Z4092⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1118,Z2259,Z3896⟩,⟨Z450,Z1421,Z2639,Z3972⟩,⟨Z652,Z1589,(R u57 Z3003 57),Z4037⟩,⟨Z873,(R u37 (R Z1888 u5 5) 37),Z3589,Z4112⟩⟩,⟨⟨Z184,(R u71 Z1169 71),Z2330,Z3921⟩,⟨Z484,Z1440,(R u52 Z2661 52),Z3989⟩,⟨(R Z703 u94 94),Z1638,(R (R (R Z3208 u94 94) u125 125) u128 128),Z4055⟩,⟨Z909,(R u101 Z1937 101),Z3665,(R Z4130 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),Z1205,Z2368,Z3939⟩,⟨Z540,(R u30 Z1503 30),(R (R Z2800 u117 117) u120 120),Z4005⟩,⟨Z771,Z1732,Z3353,Z4071⟩,⟨Z961,Z2050,Z3753,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4167 u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1060,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3862⟩,⟨(R u71 Z370 71),(R Z1362 u28 28),(R (R Z2461 u44 44) u64 64),(R Z3959 u63 63)⟩,⟨Z599,Z1559,(R u122 (R u121 Z2974 121) 122),Z4025⟩,⟨Z802,(R Z1840 u44 44),Z3505,Z4098⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1127 u94 94),Z2264,Z3902⟩,⟨Z459,Z1426,(R (R Z2645 u116 116) u123 123),(R Z3976 u120 120)⟩,⟨Z679,Z1594,Z3052,Z4041⟩,⟨Z891,(R u101 Z1895 101),Z3615,Z4116⟩⟩,⟨⟨Z284,(R u71 Z1175 71),Z2341,Z3925⟩,⟨Z496,Z1444,(R u52 Z2665 52),Z3993⟩,⟨(R u7 Z722 7),(R (R Z1656 u94 94) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),Z4059⟩,⟨Z922,Z1957,Z3707,Z4134⟩⟩,⟨⟨(R u71 Z330 71),Z1219,Z2372,Z3943⟩,⟨Z548,(R u30 Z1507 30),(R (R Z2853 u117 117) u120 120),Z4009⟩,⟨Z778,Z1754,Z3385,(R Z4075 u120 120)⟩,⟨Z969,(R Z2061 u120 120),Z3759,Z4151⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
