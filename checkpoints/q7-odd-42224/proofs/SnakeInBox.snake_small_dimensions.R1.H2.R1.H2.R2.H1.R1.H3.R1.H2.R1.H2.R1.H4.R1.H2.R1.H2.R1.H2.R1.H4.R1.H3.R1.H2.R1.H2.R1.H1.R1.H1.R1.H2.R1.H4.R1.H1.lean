import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12214255668) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 5839069209) (lf 141304224653533)) (node (node (lf 1302663) (lf 136352864600136) (lf 1302663) (lf 1302663)) (lf 11437512784544503480342) (lf 12986944728738600452128) (lf 3375413)) (node (lf 10805780617) (lf 581699) (lf 8121032805) (lf 3441009)) (node (lf 1351717) (lf 14832771277) (lf 1007735) (lf 94568200896536))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (lf 1062944631225090188) (lf 14832853147) (lf 17249009888)) (node (node (lf 11879587985) (lf 123159530176596) (lf 11879587985) (lf 11879587985)) (lf 136901614297241) (lf 15504023779) (lf 3440961)) (node (lf 10805813403) (lf 117111478853765) (lf 136904835899593) (lf 3187075)) (node (lf 125905692598437) (lf 1958095) (lf 2056403) (lf 92369446043676))) (node (node (node (lf 22541129293829) (lf 116560715481146) (lf 22541129293829) (lf 22541129293829)) (lf 3288703017) (lf 139103053766869) (lf 3326223)) (node (node (lf 14295441541) (lf 138553766936676) (lf 14295441541) (lf 14295441541)) (lf 483373) (lf 125909316706469) (lf 3178833)) (node (lf 14966579351) (lf 8486466157489704943750) (lf 1941613) (lf 10469212167)) (node (lf 88859811120685952352403462) (lf 14430150867) (lf 16712130775) (lf 138548935098396))) (node (node (node (lf 15944059559941) (lf 15033983072) (lf 15944059559941) (lf 15944059559941)) (lf 3959873587) (lf 6510338079) (lf 3244321)) (node (lf 118209782161559) (lf 516143) (lf 9076870068535266394310) (lf 3424613)) (node (lf 123705863938201) (lf 745539) (lf 1957999) (lf 14227767303)) (node (lf 10920940892388331929636) (lf 118211661586583) (lf 1024123) (lf 138549740404776)))) (node (node (node (node (lf 1204357) (lf 13422362676) (lf 1204357) (lf 1204357)) (lf 1053937981860438178) (lf 6510256153) (lf 139105000063196)) (node (node (lf 1695919) (lf 14362001487) (lf 1695919) (lf 1695919)) (lf 101717107859607) (lf 141302345490593) (lf 3522869)) (node (lf 10404369013426501156891) (lf 1728707) (lf 66527500738601) (lf 3539313)) (node (lf 29140078370853) (lf 13758931085) (lf 1007715) (lf 10201096216))) (node (node (node (lf 1351813) (lf 116560447045686) (lf 1351813) (lf 1351813)) (lf 11879702699) (lf 14698569883) (lf 3252619)) (node (node (lf 10109185075051814371347) (lf 138552693194836) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1531963) (lf 15504007331) (lf 3547567)) (node (lf 990879889489084556) (lf 125908377182341) (lf 1049465172316979368) (lf 3416479)) (node (lf 1026915284316102818) (lf 5436416017) (lf 1728691) (lf 102265050841116))) (node (node (node (lf 79791760533807327459983364) (lf 126456320278586) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 401449) (lf 123709890928797) (lf 3211543)) (node (lf 116558702723204) (lf 434221) (lf 1062975421309026468) (lf 3342673)) (node (lf 2214846489) (lf 128107132035271) (lf 7315693645) (lf 11543830572)) (node (lf 100617059377319) (lf 14430134419) (lf 16577650871) (lf 102265856147496))) (node (node (node (lf 112711552966797) (lf 15436636262) (lf 112711552966797) (lf 112711552966797)) (lf 12550856883) (lf 105784551419033653416149022) (lf 3211559)) (node (lf 7895918115861830975622) (lf 4228341791) (lf 9076870068535266164902) (lf 3424615)) (node (lf 1008894837821505680) (lf 1794253) (lf 909359) (lf 15033171975)) (node (lf 92919941079177) (lf 1108007568553951382) (lf 1007707) (lf 11543273516)))) (node (node (node (node (lf 1335431) (lf 14362001460) (lf 1335431) (lf 1335431)) (lf 95119232770189) (lf 8120967241) (lf 1720442135784570942)) (node (node (lf 3288473609) (lf 15301640271) (lf 3288473609) (lf 3288473609)) (lf 7010591510958326464662) (lf 1013431976714698912) (lf 3473719)) (node (lf 102815008776339) (lf 55531042086981) (lf 7047028777) (lf 3539315)) (node (lf 55528088969221) (lf 1695823) (lf 811059) (lf 13892780056))) (node (node (node (lf 188423) (lf 126456051843126) (lf 188423) (lf 188423)) (lf 11745452199) (lf 68725987057749) (lf 3482023)) (node (node (lf 1728659) (lf 136353804124246) (lf 1728659) (lf 1728659)) (lf 138001528610971) (lf 59930162520133) (lf 3227975)) (node (lf 6375596055) (lf 8412670170696942895236) (lf 16040960235) (lf 3359103)) (node (lf 30239321546787) (lf 123709085556881) (lf 8121147495) (lf 10469629980))) (node (node (node (lf 110511187370117) (lf 1695811) (lf 110511187370117) (lf 110511187370117)) (lf 97318390276241) (lf 139103053717709) (lf 3408153)) (node (lf 47832447000599) (lf 1024045) (lf 108203214782563847118798886) (lf 3178845)) (node (lf 2214797329) (lf 8560226109437932765320) (lf 139104127639781) (lf 12214919222)) (node (lf 127005875298467) (lf 6241820741) (lf 141303956299961) (lf 11274936360))) (node (node (node (lf 385055) (lf 16913031292) (lf 385055) (lf 385055)) (lf 12550824083) (lf 1008928926708908190) (lf 3375401)) (node (lf 2214797335) (lf 105015911309471) (lf 66527500755045) (lf 3391851)) (node (lf 2886000675) (lf 1794243) (lf 131407344681134) (lf 15435874311)) (node (lf 6789194545579406164104) (lf 6510272597) (lf 16980598971) (lf 13892943916)))) (node (node (node (node (lf 873787397950718084) (lf 16643981364) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739076749) (lf 1794139) (lf 141304224751841)) (node (node (lf 11879456909) (lf 16644694136) (lf 11879456909) (lf 11879456909)) (lf 9076653869361651826838) (lf 6913040483) (lf 3326269)) (node (lf 981886983952621714) (lf 117111747322053) (lf 128108608659625) (lf 3424633)) (node (lf 95119098552483) (lf 909391) (lf 2023651) (lf 125354526933016))) (node (node (node (lf 1237127) (lf 13087752250) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 51132995575837) (lf 3211535)) (node (node (lf 14295441555) (lf 136354475212896) (lf 14295441555) (lf 14295441555)) (lf 1126004372998013082) (lf 13134568226422340206660) (lf 3195211)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 16846282987) (lf 3473791)) (node (lf 56628540153895) (lf 1728595) (lf 974903) (lf 123155772080156))) (node (node (node (lf 110512261177481) (lf 14228676692) (lf 110512261177481) (lf 110512261177481)) (lf 3691421747) (lf 9298167940976811344076) (lf 3195163)) (node (lf 100615582834835) (lf 1564735) (lf 131407277777095) (lf 3490145)) (node (lf 87046200935750735069642768) (lf 647245) (lf 139104127590573) (lf 13422878792)) (node (lf 8486322024707295297670) (lf 1761367) (lf 140754200477880) (lf 123156577386536))) (node (node (node (lf 1187975) (lf 117661166649416) (lf 1187975) (lf 1187975)) (lf 1499191) (lf 6510338081) (lf 3506473)) (node (lf 10268893321) (lf 516129) (lf 7047274569) (lf 3309933)) (node (lf 11476983971) (lf 1679437) (lf 1657385143260479536) (lf 16912449543)) (node (lf 8560118009301034123400) (lf 6510272585) (lf 8389501021) (lf 125355869110316))))) (node (node (node (node (node (lf 548883) (lf 12482723892) (lf 548883) (lf 548883)) (lf 129205167038635) (lf 8120885273) (lf 1153060609606910172)) (node (node (lf 1433735) (lf 138551887888456) (lf 1433735) (lf 1433735)) (lf 101717107957927) (lf 123710025212113) (lf 3391797)) (node (lf 12416458905) (lf 811075) (lf 7047258185) (lf 3457393)) (node (lf 29139809902627) (lf 15906513101) (lf 974947) (lf 10200973336))) (node (node (node (lf 1122437) (lf 109963377180726) (lf 1122437) (lf 1122437)) (lf 1062946280693858444) (lf 14967070931) (lf 3187075)) (node (node (lf 14027071633) (lf 125358553464916) (lf 14027071633) (lf 14027071633)) (lf 136901614182553) (lf 15772459235) (lf 3473729)) (node (lf 10537361549) (lf 125907571875973) (lf 136904835899561) (lf 3219847)) (node (lf 125905424130181) (lf 1712209) (lf 2056371) (lf 94568469331996))) (node (node (node (lf 22541666164741) (lf 117660227125306) (lf 22541666164741) (lf 22541666164741)) (lf 3288703017) (lf 121510733455517) (lf 3457297)) (node (node (lf 14295474309) (lf 136354877866086) (lf 14295474309) (lf 14295474309)) (lf 483357) (lf 1062977070778040516) (lf 3211601)) (node (lf 14966841503) (lf 1646665) (lf 7315742821) (lf 10470088732)) (node (lf 96218610196643) (lf 14698586323) (lf 16712130743) (lf 94569274638376))) (node (node (node (lf 42333143965709) (lf 15301640259) (lf 42333143965709) (lf 42333143965709)) (lf 3691405347) (lf 6376087639) (lf 3277089)) (node (lf 118209782145171) (lf 516127) (lf 9076870068535266394278) (lf 3457381)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 7449960551) (lf 14228185172)) (node (lf 10920940892388331929608) (lf 122609976533143) (lf 8389615723) (lf 11543150636)))) (node (node (node (node (lf 1335429) (lf 647220) (lf 1335429) (lf 1335429)) (lf 1053944579064422562) (lf 8120868937) (lf 140754468831452)) (node (node (lf 927837191354318982) (lf 14362992726) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015642742935) (lf 141302345474257) (lf 3359031)) (node (lf 102815008792731) (lf 1859779) (lf 57731139051561) (lf 3359091)) (node (lf 55528357437477) (lf 15906611405) (lf 1007699) (lf 13087473688))) (node (node (node (lf 1613957) (lf 117659958689846) (lf 1613957) (lf 1613957)) (lf 11879702695) (lf 9224371956933029675162) (lf 3326211)) (node (node (lf 1237139) (lf 123159664394326) (lf 1237139) (lf 1237139)) (lf 105015911276715) (lf 15772442787) (lf 3178821)) (node (lf 2214846487) (lf 8412670172896167502018) (lf 1117020815994978472) (lf 3441021)) (node (lf 1026915284316102788) (lf 6510223377) (lf 1126035161941164210) (lf 10469531676))) (node (node (node (lf 92918464454789) (lf 136351925076026) (lf 92918464454789) (lf 92918464454789)) (lf 3288670225) (lf 139103322218701) (lf 3227927)) (node (lf 1237015) (lf 434205) (lf 1062977070777794724) (lf 3375445)) (node (lf 6509830175) (lf 128106595147913) (lf 7315693613) (lf 425991)) (node (lf 127005338443943) (lf 14698569875) (lf 2039929) (lf 11274838056))) (node (node (node (lf 918828891648401540) (lf 16643981379) (lf 918828891648401540) (lf 918828891648401540)) (lf 12282388643) (lf 123710025195735) (lf 3227943)) (node (lf 7896026205551422750854) (lf 4228309039) (lf 9076870067985174806694) (lf 3457383)) (node (lf 1008894837821472912) (lf 1925325) (lf 7449960551) (lf 15033491552)) (node (lf 101716705222823) (lf 1108003719927611542) (lf 1007675) (lf 13087637548)))) (node (node (node (node (lf 1335443) (lf 15033172020) (lf 1335443) (lf 1335443)) (lf 130303739125925) (lf 6510157849) (lf 1720442135784439870)) (node (node (lf 5435957257) (lf 15302516836) (lf 5435957257) (lf 5435957257)) (lf 9076653869361651925158) (lf 9445746397716005126304) (lf 3522871)) (node (lf 120409073901723) (lf 55531042021381) (lf 66527500509225) (lf 3252619)) (node (lf 55528894341157) (lf 663631) (lf 679987) (lf 116558433779736))) (node (node (node (lf 319495) (lf 136351656640566) (lf 319495) (lf 319495)) (lf 12819226795) (lf 53332555702301) (lf 3547567)) (node (node (lf 10403111059) (lf 138552827412566) (lf 10403111059) (lf 10403111059)) (lf 855786745484361882) (lf 59930162520101) (lf 3293511)) (node (lf 86441664369572614550798358) (lf 8412670172895966150788) (lf 15906726115) (lf 3383707)) (node (lf 56627600613411) (lf 123709085524113) (lf 8121147447) (lf 13892812828))) (node (node (node (lf 110512261111941) (lf 1597519) (lf 110512261111941) (lf 110512261111941)) (lf 97318457409680) (lf 121510330736797) (lf 3473689)) (node (lf 47832446984211) (lf 1024029) (lf 108203214755541699262988326) (lf 3211615)) (node (lf 53328528744465) (lf 1044945627757707400) (lf 130307900350637) (lf 12482723847)) (node (lf 127005875364007) (lf 1531274456545771588) (lf 141303956185273) (lf 13892911144))) (node (node (node (lf 647199) (lf 13422420040) (lf 647199) (lf 647199)) (lf 837769598262853778) (lf 1004422578034032798) (lf 3408169)) (node (lf 2214797321) (lf 105015844126878) (lf 57731273498697) (lf 3457387)) (node (lf 11208532131) (lf 1925315) (lf 131407076245678) (lf 15436144742)) (node (lf 8560118009301034123428) (lf 5839167561) (lf 16846250171) (lf 116559775957036)))) (node (node (node (node (lf 1089541) (lf 16912449588) (lf 1089541) (lf 1089541)) (lf 792728653582860428) (lf 6376104027) (lf 17249042680)) (node (node (lf 10805715081) (lf 16912449615) (lf 10805715081) (lf 10805715081)) (lf 9076653868811560468630) (lf 7181475939) (lf 3350935)) (node (lf 1286173) (lf 125907840344261) (lf 136904835915977) (lf 3449251)) (node (lf 125905424130211) (lf 1712335) (lf 2023635) (lf 126454038577176))) (node (node (node (lf 1368199) (lf 109963645616186) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 105181121531399715726917660) (lf 3244303)) (node (node (lf 14295474323) (lf 138553498501216) (lf 14295474323) (lf 14295474323)) (lf 1126002723126591642) (lf 13134568226422340206628) (lf 3244363)) (node (lf 12819095707) (lf 127008023060679) (lf 16040943787) (lf 3539327)) (node (lf 56628540203047) (lf 5839167571) (lf 7986798647) (lf 125354795368476))) (node (node (node (lf 110512261243017) (lf 14362001475) (lf 110512261243017) (lf 110512261243017)) (lf 3959857203) (lf 1826911) (lf 3359007)) (node (lf 118207768879251) (lf 4228341815) (lf 128108608413863) (lf 3514795)) (node (lf 123705863954589) (lf 745549) (lf 130307497500845) (lf 1695751)) (node (lf 1384489) (lf 5839151175) (lf 136905708339384) (lf 125355600674856))) (node (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (lf 11437260579116744491030) (lf 53332689952801) (lf 3522857)) (node (lf 12416393367) (lf 401441) (lf 7047274537) (lf 3285391)) (node (lf 15235080355) (lf 5436448837) (lf 1657385143260282928) (lf 16912539772)) (node (lf 8560118009301034107016) (lf 8120967255) (lf 1711436586065690716) (lf 126455380754476))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 548916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 6510256201) (lf 140754468946156)) (node (node (lf 1433759) (lf 14227767375) (lf 1433759) (lf 1433759)) (lf 105015777091751) (lf 141302345490653) (lf 3424565)) (node (lf 12416393353) (lf 1614019) (lf 7047258153) (lf 3482023)) (node (lf 55528088969251) (lf 14832738501) (lf 974931) (lf 100065759117336))) (node (node (node (lf 13221568645) (lf 12214460470) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 16846151899) (lf 3195139)) (node (node (lf 14027202705) (lf 126458065109076) (lf 14027202705) (lf 14027202705)) (lf 101717040758936) (lf 15369789603) (lf 3506497)) (node (lf 14832345243) (lf 125908377247941) (lf 128108474212521) (lf 3375485)) (node (lf 125905692565637) (lf 6510223437) (lf 1859795) (lf 10469408796))) (node (node (node (lf 22541666230281) (lf 123157785346106) (lf 22541666230281) (lf 22541666230281)) (lf 401453) (lf 139103053766813) (lf 3490065)) (node (node (lf 85772108710020) (lf 138553901154406) (lf 85772108710020) (lf 85772108710020)) (lf 1024059) (lf 1062977070778040484) (lf 3244369)) (node (lf 1318945) (lf 44535120437257) (lf 8389501035) (lf 11274616839)) (node (lf 100616656707747) (lf 14295916691) (lf 16577781975) (lf 11274715176))) (node (node (node (lf 95118293082253) (lf 15302418532) (lf 95118293082253) (lf 95118293082253)) (lf 3691405331) (lf 6376087583) (lf 3326241)) (node (lf 118209782210711) (lf 4228341815) (lf 8781695141208057757862) (lf 3539301)) (node (lf 123705863905425) (lf 1695949) (lf 909419) (lf 14362001415)) (node (lf 10920940892388331913224) (lf 1108007568553951430) (lf 8389615707) (lf 100067101294636)))) (node (node (node (node (lf 1597573) (lf 1695796) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 5704851481) (lf 8255299679)) (node (node (lf 1187857) (lf 15033172047) (lf 1187857) (lf 1187857)) (lf 135802505322647) (lf 141302345375905) (lf 3408183)) (node (lf 102814874558611) (lf 1613893) (lf 8121032777) (lf 3391859)) (node (lf 29139809902597) (lf 14832738445) (lf 1007667) (lf 109961363914776))) (node (node (node (lf 13221798021) (lf 123157516910646) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 1810525) (lf 3350935)) (node (node (lf 1269907) (lf 125358687682646) (lf 1269907) (lf 1269907)) (lf 105015911211163) (lf 8634112179769926238370) (lf 3227973)) (node (lf 4228128799) (lf 7822338331541218279556) (lf 1925227) (lf 3473789)) (node (lf 1368103) (lf 101553310987325458780586000) (lf 2023543) (lf 13087506460))) (node (node (node (lf 110510650499205) (lf 138550948364346) (lf 110510650499205) (lf 110510650499205)) (lf 401425) (lf 123709890863261) (lf 3277079)) (node (lf 30238247673875) (lf 1024053) (lf 1892455) (lf 3391829)) (node (lf 2214830097) (lf 1044949476249747652) (lf 8389501005) (lf 1105972)) (node (lf 127005875314855) (lf 8043744303020015894674) (lf 206716307161192) (lf 13087604776))) (node (node (node (lf 385041) (lf 16644595832) (lf 385041) (lf 385041)) (lf 12282388627) (lf 123710025162911) (lf 3309863)) (node (lf 1253401) (lf 4228309023) (lf 1908841) (lf 3539303)) (node (lf 1335331) (lf 1794255) (lf 7449927727) (lf 15301640199)) (node (lf 101716168335497) (lf 1108007568553853078) (lf 16980599019) (lf 109962706092076)))) (node (node (node (node (lf 1597587) (lf 15301640244) (lf 1597587) (lf 1597587)) (lf 130303739125901) (lf 8120967193) (lf 1720442135247568958)) (node (node (lf 5436088337) (lf 15436734566) (lf 5436088337) (lf 5436088337)) (lf 9076653869361651925142) (lf 1153045214430625952) (lf 3195197)) (node (lf 120409073868947) (lf 97926090784102505085681668) (lf 136904835916005) (lf 3375481)) (node (lf 55528894275589) (lf 647239) (lf 13651140118577370775602) (lf 117657945423896))) (node (node (node (lf 581639) (lf 138550679928886) (lf 581639) (lf 581639)) (lf 16040452267) (lf 68725987057693) (lf 3227913)) (node (node (lf 14161240211) (lf 125359358771296) (lf 14161240211) (lf 14161240211)) (lf 1126004372998078634) (lf 55531981545509) (lf 3342663)) (node (lf 12819112095) (lf 1630279) (lf 15906726059) (lf 3408255)) (node (lf 30239724216359) (lf 1008921229322191048) (lf 974951) (lf 116558702215196))) (node (node (node (lf 92919001391241) (lf 1695939) (lf 92919001391241) (lf 92919001391241)) (lf 97318457376912) (lf 139103053717661) (lf 3490073)) (node (lf 47832447049751) (lf 8388976669) (lf 108203214782563847118569510) (lf 3318163)) (node (lf 6509830169) (lf 1044949476249747592) (lf 139104127639725) (lf 12483354682)) (node (lf 6715398561535624495238) (lf 14295916741) (lf 140754200477928) (lf 116559507521576))) (node (node (node (lf 647215) (lf 13893173320) (lf 647215) (lf 647215)) (lf 3557187621) (lf 1843297) (lf 3424553)) (node (lf 1261025489527685128) (lf 105015575691422) (lf 57731273498665) (lf 3178861)) (node (lf 11476967587) (lf 1925339) (lf 7449976881) (lf 16643981319)) (node (lf 8560081976655523119240) (lf 8120885333) (lf 16846119099) (lf 117659287601196)))) (node (node (node (node (lf 2483101701) (lf 102266795671606) (lf 2483101701) (lf 2483101701)) (lf 1062946280693907620) (lf 14967087323) (lf 141304157634784)) (node (node (lf 11879456905) (lf 16913129596) (lf 11879456905) (lf 11879456905)) (lf 101717107875993) (lf 6778806307) (lf 3375425)) (node (lf 6241361947) (lf 112713432342661) (lf 136904835915945) (lf 3473785)) (node (lf 125905692565667) (lf 1695943) (lf 2023603) (lf 136349643374616))) (node (node (node (lf 1630343) (lf 12482895930) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 139103322218715) (lf 3260687)) (node (node (lf 10537345157) (lf 126459138850916) (lf 10537345157) (lf 10537345157)) (lf 9224227823600260169882) (lf 13134550210374361710628) (lf 3293515)) (node (lf 14966579355) (lf 7896134315035445444742) (lf 15772442795) (lf 10200743943)) (node (lf 88858040197222780681601030) (lf 6107603027) (lf 7986667575) (lf 126454307012636))) (node (node (node (lf 6198790635083801870468) (lf 14362894422) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3557187619) (lf 6510338139) (lf 3178785)) (node (lf 100615985504407) (lf 516155) (lf 131407143526567) (lf 3375461)) (node (lf 123705863954585) (lf 745551) (lf 139104127393965) (lf 1105999)) (node (lf 26940786663461) (lf 6376054855) (lf 140754200363192) (lf 126455112319016))) (node (node (node (lf 1433745) (lf 125357748158536) (lf 1433745) (lf 1433745)) (lf 11437512784544503578662) (lf 53332555735073) (lf 3195179)) (node (lf 101715631349911) (lf 175926021586976) (lf 66527500755017) (lf 3375473)) (node (lf 15235113123) (lf 7315529805) (lf 1657385142991847472) (lf 85772107743256)) (node (lf 10994520702001000833058) (lf 6510272537) (lf 141304224768237) (lf 136350985551916))))) (node (node (node (node (node (lf 1106053) (lf 1597492) (lf 1106053) (lf 1106053)) (lf 129205167022243) (lf 8120967253) (lf 140754468946140)) (node (node (lf 1695903) (lf 14228774996) (lf 1695903) (lf 1695903)) (lf 105015777091735) (lf 141302345490641) (lf 3473717)) (node (lf 828750302635278472) (lf 1630403) (lf 66527500738633) (lf 3506545)) (node (lf 55528894275619) (lf 15906480325) (lf 974899) (lf 102264782405656))) (node (node (node (lf 1155205) (lf 13893025846) (lf 1155205) (lf 1155205)) (lf 7449468967) (lf 14967070875) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 136353669906516) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136351858360472) (lf 15772475619) (lf 3522881)) (node (lf 14832345229) (lf 125907840311429) (lf 136904835670185) (lf 3391869)) (node (lf 774711505958748292) (lf 6510223433) (lf 1859763) (lf 100066027552796))) (node (node (node (lf 40134926082057) (lf 125356808634426) (lf 40134926082057) (lf 40134926082057)) (lf 3288670225) (lf 139103322218709) (lf 3522835)) (node (node (lf 116558434287748) (lf 138555109113976) (lf 116558434287748) (lf 116558434287748)) (lf 3959857181) (lf 1044961022799544484) (lf 3260753)) (node (lf 2214846493) (lf 128106595147973) (lf 8389501029) (lf 11275395112)) (node (lf 127004935774371) (lf 14698602707) (lf 16577781943) (lf 100066832859176))) (node (node (node (lf 95118293049477) (lf 15435874371) (lf 95118293049477) (lf 95118293049477)) (lf 3959840787) (lf 6376054815) (lf 3195173)) (node (lf 6715326495144419672198) (lf 4228341807) (lf 9076843046387410583718) (lf 3359079)) (node (lf 725166411895472272) (lf 1679555) (lf 909415) (lf 14362402902)) (node (lf 101716168335525) (lf 999917328870719638) (lf 1007723) (lf 102266124582956)))) (node (node (node (node (lf 1204359) (lf 14227767348) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 8120868889) (lf 1720442135784570974)) (node (node (lf 2214731785) (lf 15034081376) (lf 2214731785) (lf 2214731785)) (lf 135801968320663) (lf 1153045214564942032) (lf 3424567)) (node (lf 120409073885339) (lf 55531042054213) (lf 8121032745) (lf 3424627)) (node (lf 55528894308389) (lf 8707854109071898083468) (lf 811091) (lf 10201194520))) (node (node (node (lf 73735) (lf 125356540198966) (lf 73735) (lf 73735)) (lf 16040468655) (lf 68725718605909) (lf 3449251)) (node (node (lf 1466515) (lf 126458199326806) (lf 1466515) (lf 1466515)) (lf 138001528610987) (lf 1876069) (lf 3211591)) (node (lf 6375612447) (lf 8412634141899923931268) (lf 109412288176133265261609002) (lf 3539325)) (node (lf 25841275035683) (lf 123709085556937) (lf 991351) (lf 109961632350236))) (node (node (node (lf 92919001325701) (lf 13423370312) (lf 92919001325701) (lf 92919001325701)) (lf 97318524526761) (lf 139103322218653) (lf 3326231)) (node (lf 30238650343447) (lf 368669) (lf 108203214782563847118798918) (lf 3424597)) (node (lf 6509830173) (lf 936859236700815496) (lf 110016824868412175078228012) (lf 12214255623)) (node (lf 100617059360931) (lf 1744981) (lf 141303956300009) (lf 109962437656616))) (node (node (node (lf 647185) (lf 16912449603) (lf 647185) (lf 647185)) (lf 12550824099) (lf 122610245099679) (lf 3326247)) (node (lf 18143619768329) (lf 105015911309487) (lf 7047274597) (lf 3359083)) (node (lf 2617548835) (lf 1925327) (lf 131407411994799) (lf 15301927012)) (node (lf 128104447402121) (lf 9076798001593970114710) (lf 16980599003) (lf 11543371820)))) (node (node (node (node (lf 1597603) (lf 15435874356) (lf 1597603) (lf 1597603)) (lf 130304007577765) (lf 8120770585) (lf 1720439936224313406)) (node (node (lf 82209907429036952849055752) (lf 16643981391) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 9076626847213796245654) (lf 1859683) (lf 3277117)) (node (lf 981871590655615122) (lf 97926681079912863791333380) (lf 128108608659657) (lf 3408249)) (node (lf 88255274414894044026257412) (lf 778319) (lf 2056439) (lf 123155503644696))) (node (node (node (lf 1122439) (lf 12482797626) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 68725718556749) (lf 3162383)) (node (node (lf 10537345171) (lf 126458870415456) (lf 10537345171) (lf 10537345171)) (lf 1126004372998078618) (lf 59930162274341) (lf 3162443)) (node (lf 14966595743) (lf 56630687899719) (lf 16040943843) (lf 3441023)) (node (lf 56628003282983) (lf 1008921229322190992) (lf 974935) (lf 117658213859356))) (node (node (node (lf 110511187435657) (lf 14227767363) (lf 110511187435657) (lf 110511187435657)) (lf 1466419) (lf 139103053652125) (lf 3522841)) (node (lf 84023517438318590189256710) (lf 11658900732827557789724) (lf 128108608643271) (lf 3342687)) (node (lf 6509830161) (lf 1044949476249731208) (lf 139104127590605) (lf 1597575)) (node (lf 8486285992611741450374) (lf 120960574963908) (lf 1153058410315186360) (lf 117659019165736))) (node (node (node (lf 9961593105864873607174) (lf 116561655005256) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 169328347856932) (lf 6510338129) (lf 3457321)) (node (lf 10805780631) (lf 516145) (lf 8121032807) (lf 3195245)) (node (lf 15235063971) (lf 1053962173398220994) (lf 1657385143260479568) (lf 16644104312)) (node (lf 8560118005452542083208) (lf 5839167513) (lf 2072701) (lf 123156845821996)))) (node (node (node (node (lf 4630585349) (lf 12214362166) (lf 4630585349) (lf 4630585349)) (lf 1062946280693907596) (lf 14832853203) (lf 17249042656)) (node (node (lf 14026940553) (lf 117661971955796) (lf 14026940553) (lf 14026940553)) (lf 136901614297257) (lf 7181492323) (lf 3408193)) (node (lf 6241394717) (lf 125908377215173) (lf 128108608430249) (lf 3539321)) (node (lf 95119098552453) (lf 1827023) (lf 2056419) (lf 138548666662936))) (node (node (node (lf 1122313) (lf 13893058618) (lf 1122313) (lf 1122313)) (lf 401455) (lf 123709890977949) (lf 3293455)) (node (node (lf 14295474329) (lf 136354743648356) (lf 14295474329) (lf 14295474329)) (lf 483381) (lf 13134568226422339960868) (lf 3342667)) (node (lf 12819095703) (lf 8486430125394151096454) (lf 9224444023324234498218) (lf 10201653272)) (node (lf 88859811084653856798556166) (lf 5704933395) (lf 16712130791) (lf 136349911810076))) (node (node (node (lf 1155085) (lf 15033172035) (lf 1155085) (lf 1155085)) (lf 3557187603) (lf 6510338135) (lf 3211553)) (node (lf 118208171548823) (lf 516151) (lf 127008828350631) (lf 3391845)) (node (lf 88521223381137) (lf 876623) (lf 1067481769849749676) (lf 1695879)) (node (lf 22542605918217) (lf 52232641372183) (lf 2056315) (lf 136350717116456))) (node (node (node (lf 1695889) (lf 126457259802696) (lf 1695889) (lf 1695889)) (lf 11437512784544503578646) (lf 6510223393) (lf 3309867)) (node (lf 101715094462601) (lf 565315) (lf 66527500754985) (lf 3408241)) (node (lf 8338730055520019054755) (lf 14027432133) (lf 1657384043480219696) (lf 92369177608216)) (node (lf 102816082665643) (lf 8120885321) (lf 141304224768221) (lf 138550008840236))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fe2522c25913ad290e20383f511552906422845f10850cce1828332947f09dc33b81e0947b019c0cf82209477036c1f44a3989ee143443f4a37883a0f9251ac1cd13b61e62482c561120928ce0c981890fb528c628785cc9393014c4e44a2f81960fa2516c755011528ae065845b07d128a60d184c4944f0664100821a944b08040bf4a238bc2184a356c7130d5928862be87198e321c6c38046358e2618d250fc52700b60d5a50ec3eb07da0f1c23841018136008c080805c9437239433846bf8d7e0d8a50cc61f0bb1285e0c7850503c9285624c84f513a627e425d4a138a8218224aac297052a08dc4aa4a118b4a13aa507c527141b016c1a94629819e03343144969831e25824a9c30f13ed19de4a986768dc706b40f145bd81a216f413f46578bf625a437146338c66195a31cc63900ed282e19b8a098932133a09ec13d0231281e28d85d4940b01a411046318c6219da501c0770d821c8431b4a018aba27924ffc1cd052519d638d867491c3079417e88e10ce927f607182968d771aec1b149fb80fa0bca4fcc6df0ce527de24c84b893eb03841f549f3861e140c25f49f1807e07924f1c0b313c527be070829493db0b6414949eb8a4217524f4c0e1053a0a524f3c32509912796034822293c704e408c46558db619524f0c2030441277e49d81a303ee13142638387004a0cb2479c15d11e52776070829693b712842e2833b0a2e139a4ecc5bf0a3626ea4ebc5bb037209f24eac5c70b9222941fa88ae93a713d40dc81e08357145427141a98352002c0d549d1815a10862108116939f148c4e4c1a303ed04de09b80a10115253e250831f0a2e131a241c6b7090614343d7493b83460ca426344838d6e253c3dc89c91276120c3db49cd88d60f1c1f244838b8a0cec27687b30f5a1d0c280850f0f761e8425084e7038e072c24187b5081e1df402d835506a60ecc191808b003211b41e483e489070f0447b831f07ae120c1a6493b939213b43d6874308060fd43be87b50a02143c3dd87a109420c7c49d81a3098d272e1e183d6939313dc3de47318e621ccc34045398a7216aa4e3c4a30985253e35b850d0f5e13dc3de8407082a0fec3da877d0f6e0f0427687ad0e860cec2e2897101b6014400c84a909ce071c0b987a1129e14243dd405180a20c841a946b78b5e1732311c6230d6e0d8a4e2c0e106760faa4e1c56708be18524e0c24d075615fa4dfc3410a3e0cf24dec5310ae208ec11a82b493770cec4b885a509cd26e62dc82df0ace13ec46949b78122023c17e4617827a109c23846158c2e160430a49b58b0e163430949b39032063c45f49b18b2e176a367c71b0d9d26be2dc82e504fd26b64cf808b1357042c17882b6933f07fc4cf49a9859a1f824d3c31f098526962b3857693470cec1f749a1929a15fa35cc6b906c5267e17782b4933b16841f4499b8c42181a4ccc201057518b631686be932f117c3094995849e022a4c9c2a30a4e17724c8c80905961eba4c7c3af092924ee292893a931b0b2415f87e6925f07e40b981fa8dcf24bc373498b859a1e7a4c4c5c30bb5261e1648985859a1ffa4c1c81913030b34463497f833607da4bec2c90ff925be01e896e91af16cc46b497b8942130a46bc5cd11ae2582247c5590989059e2478495026e059a4bcc387070a180a4bbc1cd03ed25d64a8835306aa0c6c1db49738dc61734318871c92e30cec2e283ea9277253c0cd893a92df176c4b6c5bf0b820d024b2c965129525ae2cb82b692d31c143964967838a09ac14b496586aa0d4c18c83b692c717c415b496184b209da4afc01912bb0c14183835291bf09dc46f84bc92b7167414c4959838a09ac1484957845a255609a808a92a718c4343495187360e741aa494f863e23b4263494d8dfe1b7e39486de92970d541a9837f066523b6252893a8d4f140417e86a711da17324a4c33b09cd19663918658928f17c44a2c5590c0919f6391867c928713c42e6485990b200624a0c6190bb924fe27b85cc927b1d8c443808a927702e400c46e18e361b8241cc8390eaa006249cc5c30bb124de2df85150ba924d63458670926712ac2d549318b821762497c7330df924b603b83630c7224ae39186b892530a4c14b813f01d1249e22a86068db31b6c36c492587820faa491c7270dfd24863188703120d247e48b86fc91f30bf447c8730923b244c26846e98e361ba2349c6330d25246e29184c492331b7448bc7330e61245612482fc92271ba438d8736922317c42d5490f8e361c62486c4a10a32138a485c8e50e29242609c80b301cd241e2b38578920b116c307490387820fa2480c4550c1123fe39b868f8e361a3a47ec3c30b5523ee0aa82fc91f31ccc34e46898c661a2247bc3c107c923d60c081fa91e70594045470b8e161652478c6b50c8301dc316864091df019404548ed8c661c7a393c7290e4d23ae15085d891d30f2c2d548e78dba239639986e691c71a74345c7330d15238638d86a08c53001403b86250e4618e2313c0050c52189a46fc68711bb1c1437148db8c661a9a366c7290d991a1600283630c4e1c4c35d462f8c5e1a1246cc7270e521c5a46bc7170d071ca434148d582c6056c045437386e60062469c1b909a2164413e48d191a20fec208887891a322ac1ff887a919f227c1fd88a0919b13dc41848cb863e0f5a464c501105d) (q (ReplayFast.packedGroup 6 0x16842738ae185120faa56fc51509422b2419d89db09c200ec14481d303a225c42b883c906e614c419184c295bb10244164adb932e20aa56cc4e109ce08e42b84ad783c207940d6803f09ce0d4c24b830d09792b5619d84a113b6138411c857103aa14c40b984c495a71e1c15f878295a30c3c25e4acf8dbe1bfc4834acd8afe25344f94acb8aca1ae24cbc5b7132d2b2628d85da958f16d42b38610951f00345474ac5874615fa561c51b09c52a2e0068a8a95831174230892c9423011c28881e487df28441f74aa1801a2a8255fc0150de12af600b8015001a1c0a55dc017002a1c0a55cc5b9036a15a413e8ab791fe184255ac2bf10992a4641f8a909567152c4f94ab1881a220a548caa515212abe2048812955b0fdc2344aab881a21ea554c3a512592a9e22d833507cd2a96303860b0bda17bc2ae800c954716fc5034aa1802a005c3754a9f85821f8a54ec33b09c22a6e2d283e495331f8c1608802952f24d40f04a9585861efa549c33b069d2a46303860b0bda17bc2ae8a8f802e005441c4a8d802e00543794749802e1d22314c1b50c512a2e00b80150e1918a60d886289513146c3de4a878a8212ea53fca7f0f460b043d44a858b7e17044574a838a2a1284540c4c7098a0e1c1964a7f85860b3c3f34a7d819606b44ec4a7b8b7209f253cc139016603aa528c065043528b6128824f145926fe1348201033207140bf8599052e0a4c06e82ef0116015412881f092eb09a414882950b2e171c15a820103ad25be1008a65002d25b61388a51002925ae44784150f212186430888e92cb21d4208888e92bb0ecc05348718e1e100c37d486d8032105438748698d061a32432c5f5085521861fd888a90bb17d408a846b085521661f383e90b8a0cfa42ac4a30b55214e138826f06e1213e12e825f0c4d1d762fa875d056d208608582f10565201e2ce896a8fd709bc15d47cd8f42063c3dd47ad84b209fa3c5c25904f91d8e13882ba89cb13942cc84e88ebb04541b84757910e0804101800d0e930054391474383fe080436a808a8e6725d44ae4729873a25ba00cc76b00311c463bd87108e1f1cfc387470d8eee1c32382c7510e091c0e3a687028e471d8c42c46fb8ece1bea37bc7730ded1bce3a186f28de31dbc37846ef8e8e1bba375c7490dd51b6e3ac86da8e430e744df43778ebe0dda34dc75d0d350c1e01e83068e3708ec4b24713873a25b21a0c39d06810cf61ce833c867f0e7419f46d58ebe1b5219cc39506020ce21bbc75706ed005e00b8376801b00341bb4015802a0dda00cc86100311c4643880188e1f1e2c00c470d90da0062382c82100311c0e40380188df7217400c46f790d20062379c7ad00311bc643280188ddf1f3400c46eb8fd6006236dc84f00311b5642a80188d37214c00c437186e20062183c30700310c26184801886cf0d9c00c4305860a0062185c30b0031001634d80048d331a6c34c466f8d3619ba327c69b0c9d0d8e36a836280ef1b5403b46b38daa1aca363c6fb0d8d19ae389866a8c971c4c32546b18e261ac235cc7230d71189639186248d531c8c37b46958e461a5231bc7210c6d02a635480a88cf71aa433d46478e36191a322c7290c8918fe394863e8c771b6c31d46438e0a190a04bc705012d1af638287028cb71c14375452f8e6614ba099c7330265165638885948c8f1c3c2ca46458e1a1652297c6ef0a5d190e379852e8c7f1bc429743638d7a0d8a099c65b026502a632380a8812f190c04b463b8c8a025a03bc63f00ed18de31b80768c5718ec03b40058c5600124b2c5310ae125764ae8964948712845394629806218a24efc00d13bd26b613489ac937b0e844de48ed861623b24a5c95d129526ee2e289ba92df0c1c4b749438b62250a4f0c55513c126fe18389be933f09a44cf49af84c226ba0e0c033038106f601981bc837f00cc0df431785fe0c5a234c39708d10c5617f8314809300bc0244339806a0ce21d6c3930759035e01880d685730e6c15c4137873e04da4b6c30712d90cb6182832c80bb00dc02e43b787360eda1dac39b076903a601c80e881d700e407540e78072039a0ebc03b03ad075601d81d483b300ec0ec48cf9486233a238c39f08e10f3618483cc86570c14195432f860a0cba198c305066115c61d085708ae70e842b944ad861612b2239c39f08e50d061838340867b0c1c19e433f860e0cfa080c0370201274609289d08c2f0e7c30b49098072242253ac39f073629d253bc56709321342506c5c506761382495c33b14190e061c080768da70d8c49586d28c4b1894002404b809607c253ac491111d29ce2e385aa8c5b0d8c316866e92af02844ab4a71854e0a4a537c4bb14db164413b4a6b84a2022a385c7330e1529a62a0822094cf080415a4a658be60ad2531c3b30921298648b871494bf116c1f24a5d87ea103c3ca4a5b8b92039414a438d87160e3410f4a59801e001c0644a5781c20f9a516ca2d011609a401c803b052128b641f8a2c94ab143c35b4a5384d229462f98203056923662f086b711b217ea527c77f031e1e62526c46708c624b2332c3630c5a199232ec0770c6e1c8432e43ed81be11b41f3c3e70b360fb2333c7230ccd292e2e2833b07d91aae31186aa8c7b06b40dc89db0ff50e0637d863c85730e041db42b38572168c1594a49880e103c3cb4a47831e) (ReplayFast.packedGroup 6 0x236c24c824905fa11fc5e04299908a0b6416f881d0e6621242b3884505b20b7c40e8733109216d417082e309da1d543a98837107a0a6437e8b03066a0cfc5e885210a4e1ba442387c90e6e12641248bc1163611dc55485e90c1d2c0e2da83d909da1d4c41b883d178e116c2c0883b0a42149c42387c9093209242be8b1b07562aa447885e90dd21cdc3074581882610143c38b8510810a6642282d905be207439988490b6a0b8417184ed0ea620dc41e88e5122e2f445e3845b0c1e16242f385e909a22aa40d685810532092407087c90f0e149c5814bd1909213b43aa8335067e133c2908499108d2f1e1f38b9901c22f1c42047338a3620ec20984050f0e21040708b8509b60a622c0c5890b0221145e084d1066a06b414982990b5209b413580e115e20f9441c8787083a1024209884110760c841eb43db89da21143a98837107a210c52085b707e20ff41fc88410f0e20ec290851b0a4e211c42487c90932159c1248733103a247416c82e305c20f6c39c8b770bce17a4554857d0dfa239426881ad052609b413580c110712aa61d58aa887b7159c24c85b70cb61af426884cf0afa2c6c0d683db07560e94149892d04ae17a4323860e923b159c4e1873b0e72236c35e88f585fa11fc2be47338ace16dc16f81b9123a270a028c845107e1d542e185bf0b821c4c2e7881d1092210c16f89c30e761cd439c86930dbe196c4dc87c907fa1e1c1f883f9108220ec507805b00a20c3418f83550e66211c05284ef093223d425e4b01831e2c025e7c02d06592a465488802979b1eb44014bb18a821812548c2cb131a1ea45d8855515212f065e0857c91c70bf447187ac9797152c2bc4bc98bde11043034bc788121e1a548c83f152215745dd4bc595221f9a5e1c409108123ae2e188ea97831b9c2674bb1907e182c302844508ae2ec25dfc847177b06040c48aeb0ab21f9a5ddc445151d2ee62df85d494ff29fc30c8a91176f1f9c5d9c2c9100529fe5d9883f0896113c21e8a8f0aaa29fa5dac67b14212ece30c883f0c0a182c2f785ed08962a3a5d8c5ed151d2ebe194802909952eb630c8b749757275c47182fc972313ec124856717212e2e2b38b8a97530b7c2de4ba7888e18643034ba5849228425d1c4a109cd2e862f685aa96f30b145bc4b9f820e057c0644b9d8d7a1a8a5cdc2bf10352e662e088f68d5f18943578338972b08c45ca4195832a09da533c26f14cd2e5e138810d056d2e560bc82089727096416f827e972316d40dc82df17212e3e5c782fc97230bf42688b8f8cb61a8a4f6c1ad13d91ac619c86b10d7523c626884cf036e23c25c6c2cb10351a162a485430d0923c64788338971706e44eb84d50cb61a425c4c3d700560cba5c3c58d0c212e162e480e112492e0e103817e970309ac13683048bcb098c13286248bc717ec2f185e50d7d2dfe2f085670b6a2df63078b7b923e15da5bcc2cd10052dde2db845f0c1d08e62df84e709c208e40ea4b758b8217525b9c91f0af92dc62e08ae496df038c1e4897083bb159c2da857903ba134247fc8090a36205a446c26105ca275c47f8ae68ed322343b44b6d90f60cec4554b6b908e276c41d426784ce0efc3224b698e821eac4964b678d761ac4496846706712d962e384a903a2138a42fc45b09211da63b4885f12592d8e2b28610967310dc2a685fa862f2ce418b4b618d820eb224ec393073215da0c2c49d03092d7e250851709892d7644888630eda24b2597cb2f0f912d6e1e385aa934717144d145638ac6133a5acc27d0c5209fa5abc1510c552d56252830a96a712942644b51808606440f2416f83ca05bc0f14b4f808a2d360e081e296632c7c5988b4b8a921ae25a4c1c103c1089e2bc857f044e280e50183ac8da315e42b0853e88771b4421d4b47913a005c00680150e212d1622d8612968717bc3a4c8870e912d0622d83a309210bb62f685ef15790bae17682eb0c7106160c284ba967f189c5834acb8afe2b2c1d58638803b078400e81e2967b0e4c1cc857c96770c2418585aa9673010c01081e4966f171428b8ad4966b1564304424b88ea18820a9c15304950ba62f5813105d104b6096812f0c252cce1cc83970c1d092e022824b075618ea565c57f0af20e9456542e78bd60b9c2b4861096632c7c25f83110d712cae3e98b2a965f0afc3e246478c8e1cda596c2dd0c252cae0068017002a1bba594c2dd15cd2c9e55a881a964b19ac0e04b219642212a591c5670b6a183a590c2bf10312c7e2a1849b09752c762be847b0c292c6e2b285430af10ba6174861296330c6c28b84c2962f12ec0f08497035a138a042c08500f6095258ac91f0af12c4e2f685510c112c4658788408e9300343a44b0f857e203a355c6ab06292c362758894951b00345464a478312291a585c047142d2bc657883ea96131a7448b8614909f1ac4427833904ee133c32d8686960f0b84171862a960b20fc2ac86090b3e17b42f784c3151e0c6c581c41310752c0624c84f509752a7e54f880295ff155c2a88abc95fb15242bf4afb8bd60b744cb4abd901a2af257cc18b09752aee05580e8953f2a7c40686070bde17b43058aa50aba2aea57bc827002e003400a870495eb17045034af3929a15e2578c0e515df11c41f24aed846e075a575c4a10a2a1312574c5150bb52b9e2f58ac695cb14842ed4ae38b3e))) (q (ReplayFast.packedGroup 6 0x14c429d85ab15d6130c15e80b5005a0c225fac5bf12b714742ed429192b60a425f9c3c117e3111c5c44bef913215442ab8a8a89d3171428f833b09d12d161dc858b168a10aa5f6c5f10bea2d1a5f5c233046e05fa139c01704e52fa61e580ad08552f9e00a800d018909ce00a800d06ee09cc59d4be5831e097c13b4be38b1e12e25f0c3d714db0c3453684bc92ef0a744bb4bdf8a0217325eec29d01ba041a5b5c18f097d0d46021884b0a1e2dac0e687c883d307a41a84bdb93b6210a5b5c043109614342808b6a81230244049857e8b6316c427f85cc97ab13bc5de4ac98b7e2b225e9c30d007e0d4a5e7c73b0e721a4c32d89b8978f0f042e08050962b2c543084bc383c624d41404bbf808a03d25decac70ace2c525ddc6bd0af12ade2dc84e709c206b42b08ab70f152ede39386729717170453b4b778a46176a582c547097d2ba62df8ae89453159c5144b03861e20ea504c50514112b8617082e312592b5e2b4856512592b5648b8a22952f008c01481f6952313bc25d4a7f8a3a13a253bc5270bb529061e088ca94532b1c48984d494170fa414b823702860bca504c18f03c1213627785b50ace282234ac4ef14ed18be2db85671415010e0218b7910990f6e0ce81a510710eae13585c703a20a6a0ddc6090b3e1312021c04303761e1c53f8845080a2c0a0ddca7f0086104c422405187d62f741f2404380a229fc42283db0f920a8c3c3804307fa210a021c05107b61f2414f8a9114fe21141518787008620ec2e881bb108e13bc424833b075506ee548805107b61f2453f884505461e1c41d85d30c5e21240dd82450fce15640d084cb063e2f0a0ddca910ace014414f881d05be16e453f884505461e1c0aa88030ba2174c3a98837107a238c17e80cb019e1a74351868b122e1af43c58ac70c2a06ec2f385e908b62aa41f4857b0b4a0f242a084c51452066c41c462f87b61f244018bd305921f9a1edc04310762a4402885d10ba6076c27d85051092211c1ed862f15be2b52317c24900a229fc422884314822a5c3178ad70e76236c34a81550f0e0a84401881d177a258234ac05114fe211434a82fc95af29fc42280511086290454b862f0c2a2ddc16f858d103a2efc13b8802952f1cdc30a869585be20741508bce87b72a4402184fb1092141442384a1107601442e885d314fe21142b084e10676210c5db855909860c7c1f888408087010c40143ab97be2f0a021cbc710762a4402885d10ba62f6c12483db05be207454b870105961ea4021884906762b7c57183ab0ac2138427285a515c10eae2be8579074615041aa834d0c12009422a83850665010e41d8bc717b609240288a7f108a0f6c16f881d05421e1c54b898d17661cdc38082e105c60f643a98837107a159c2da857d0af20eac1d286950c6e18ac37686f50d1219ec56b8b0503ca010c4274b058a820b2c3d4898d152201442e98a7f108a17dc41f8181031e211c2a78b05099614b41c28bba952f2a4441d8bc717b60f6c16f881d0dc219d454b88490b6a159c374862f14fe211402882a10f0e0b8c12483d90ba61d4c41e898d05961ea456b88f1008a285c2048847108211545824ad7952201442e984970b2212644238559098a060413b46958b6a159c1d583a511e2162424f8ac10c1d0f6e548883b178e2f6c12483d900a217442e98a7f108a1d4c41e83db05421e1c47d869d0d3e1a8435189170dbe19d435e8a971092159c2da8ac70c2a15f42c484610d292a5e548824900a217442e9833b177e2b7c56b884687b709240ed883b0ea620f440e85b904b22f840a5815717162f54380873707b6212456a8847031e2c742b084e5035a2a5c13e43db8b720f642b383db158e16244784b8b8b720cd419d8b8b10912f8612c85b904922eac17e88490d420cec5ea4bdb80a229fc42287c905461e1c5e18a9100a20a7c40e82df0b720a8c2e883c117be0cd419d88490ace2f6c39c865b099e0b2c24c87a9108e11544654bdb867621242b385b917b61bb4349861514561eb25efc3c107d62e645eec1410156039a5edc335067621242b38bd9958e16242674bc7978e210a5dfc05110060a7c3e4818f177d2f1e53f884507e20ff45e34bd788aa284a5eac2df049219d434786e10dd21e2c4dc81ad1092139c2508847031e2b5a5e7c3fd0f0d296e1f383eb143a16a40a18a5a86d712841b5855115d62f3c2614bd38ab22f4a5b9c2e10ad208fc5b986148e67179c3994bd383422baa5e8c2e1047e0bf25e6c18503f92e461e083d6971f159c56386150bce2b02399c5e912591a5612483ab08f62e3c47845818d2a0b5a1edc5670b721bb437486930e6e2b1c30a858d08b609fc14cc0cb07cd014653f8a9100a221142ed83db0532160440e85b917a221242b38733172220ec2028bcd10812e462b385b909da148429388470f92126412481b91722134423f88e50dfa15f25e6c5b9124a2e64065845b0c2a1cec3498bcc97a329fc2ed88450a3620ec2098405178f1e1c581cb0310812f0625385aa960702fc3aac80305961ea22c0ca7f152201442ed83db053221143aa851b1076104c20285810f0e210426d80e1052e09b413588f581820c1a3aac4ed1092159c2da8733178e160422d883b0c2a149c39d87390f92236c35e824911e91cce42484ed0eaa0cd419f8bd10a42149c37688470f92) (q (ReplayFast.packedGroup 6 0x2ed664388c48b7709242dd881517aa206a2ddc249059a220c45988c1066e063c31785bb0dda2ed43cf4ca5994a329c16682490fc1329e12487c4994b328c166881510021f1450a881699471f8441a88c1142a2312650c61f11d5327e64b8c85193d279e0ce855b13cd327e6398c9f11060fe44594c9f859a30ea64ec2490fb1326e3c1880914221f1264cc5e1132d325e1e081229923324417e4c95840200440058c6902521fac22980169897154c6254c9384b216f2648c155183932362d589bd1919323e19e84ea991b13ac1e0833c84330804008800b18d209bc0348065002e12ac3f585f3027626b417a8beb0476086429f4c8b840200440058c6904de06645138a5100d2005c25587eb17d604ec0454c898c3e1752640cc811165321e1668816990b00440058c690be211543048c798aba155400b4c778b36048a625c55b002d048e1008011001631a413788ef18de005c4b784ab0fd617cc16c813b0b56170c63b8c7f024631e410f81810aaa289c091821f0a82049418685bf0b8631f46418c4b0bc231d425f86dd122e0b34612cac7102d2b6e25f86dd0dca245c3448adb12d230944094adb95b620b2641c9a90f893206166881098ff08b417a4c7d98fa141427d88bc98fb1f6c27787dc9897206c4608835118a12fc12c8c4b13ad31e61378beb05e9049609283d698ef0c7c63e48ef840200440058c6904de31dc63c819d094a2fac63e8325002e154c3f58221027623ba63ec4a5033a0f5c26484530aa6005a63ccc77040200440058c6918f20f5c22981250fd6005a63cc20104de0044005832f070e0e141c48a05043e05dc4ab822d02520ac409d85ab0b860bd263bc2010022002c6348a6712de17c422980bf07ae0c341c38325140a06040cc8c770fc21e7c441881b118231e45d286730d061b7c5f04c7798ee31ee16687c498ef31dc63cc5050a2221f263bc6e718ee19cc5d282cd101131de36f8b0518eb0b3440a4c73917631c6166881298df0c6422983d698db18141c5860685cb0b9453d4c6b8ab217bc3044c69821e17d4429899898cf17c458986090aae2bda632c50f0dc2243c25d85831461318e087812898c3019c11147eb8be61faa62fc1ff043531762fa8c5b821e0ada532c53514c9316609d811894770f2451d4c5785be20ba56acad50d390af613485c9078224945cc8ae30072185c2fa88fd083a0af40be8b6898ab2b7c4514c53827e0a4c0bf823305e531460c681830c4d197632e8158989f27e44f94c4d936a275a512c26f095206645124c4b8d261b925c9c5b9172516ee24c82a305421f8441a818f09ea16ec12c81b909a61bb4349867b13ae0bdc4e94c27821e2192510c50114421732113c033044d2d161808b44937f00444df49c58b92271208ac00f02292e0e2558b8296cf0e741d084e4844f2cf411349058b8a24125a2c39716cd2b7e2e38ade83bb13ec0ee45858b0a2d1256bc39915ad2aa61c98aa891a716ec4694a4d872e2932560c39715812da62d28c2695e31ec45b44ae38b922bc24dfc29d137d277e2e48ae292df09bc4b7495583ee25524e4c9c913bd262614f898897f314645fc462f89de18ba624c5b30b9904562fa811480970944025495389e6254a600cc0112a1311e14f8bf480a714940294c45853e256a4fac5c913e929fe2df8a7e970709bc5c14b1989422c625cdc2c5173521761e4885c93fb17244fe4c438b8227aa550c7f115412a3e41f8a8e951722645454c038076300a5f6c5f317d91c8601e87208e2700f43894341807a0d0219fc03d067d212e021884a92bb01944ae4563877a0efc00285628d6b05e40eb45638d6a1afc19c8562988313ec12481e08b2b16f43498594987f166454049cf809e273c0fd822b03b130f610182ba81d701ec02a80eb020d30ee40483f9102130e643e83f9115930de35082fc986b229c1e088b08ebb155430542098286108c2384115822a09c4009800906ea1d7410482ba986709b43864c3181861c325bdcb7b0c29012e0cf804a985f172405949c98a4a27224e3c31f0a4a271a616c0c301761c0a5d1c519174525362a58c23129a2692494c1f712510cf601e833c985709a40e482ef052530a62f88608984f0f5c01580ab061530964cb88109847064c2a58a909843170c60f83c10a46147419f8b9915e20da420e8b88983f17042ed413f852e04fc1494c1d8f3e1b9e16687828c1f17843074253879a16aa0fbc03900760a5a0f9c1f303ee094a09cc6e70af102ce0598138941b16d42b3854709de2f542bc82d90dfa0a4c47281ad1815248e2a384310af2248c2fd49058676283448283e4834716d4170856d0c21014e02981a303f5306e1c183b697ab17842a38bd498330e1c1994c17848a1fd260ac2450fe5304e12287fa982309143fc4c0f8dbe2a42104c233041130362a38a9085d716e4175863908c2184a548c499152124be49781d88d2b16d434a4c0b893213bc2684c099812302c45083fd113d302e20483f7115530263c9879707e21e52600c36507360e74600834c827304e40744c0784d6074414b4c058046041a601c4db067d3006012833297ff09ac1834bfd96da1e5c5fdc40d114107de0f9809d03ed29ae1168a6a8a7314e42b849fd84da27f25fcc4a10346066c18384e6951b1ecc5464bf784d216fc250851509ce2b6427081d10be6) (ReplayFast.packedGroup 6 0x21bc40d858111ae07022c0c6690cda2cc403b85e90259048e10c82010022002c634820d04de0aa40b6811b0be20ad415d822d0276095463f80a504f214fc0e080170cd2048c2c049e78d6e1c7435e8b3d0e2e1b7c58f8715122e16bc2bc8a210c222c742a485890bd212f417f830f1253188c5b048ef8022002c63482010432312c11e8125042e06640bb818104de1f143f087db0be214042d785cd03bb0ad438a871f0e2e0b6411689170d121b7c12a80a50246005c29f85610c22163413b41258022002c63482010432312c13782210a8231e446085010b5e04943f089950b76042c46282b30576159c16c85df162904962d7850110de226c3bc85cd0e2a1c7c38e868b0cf61af42bf85790ad2159c46284a902fe06b40e881e3003a20d404982df04fa0a0435385e5025618e2091c45714da0e3a077c011001631a41008219189609bc0918c8503ba12a42dd89e7024a0b64077817f030224a410f854111de206c46088c70a1216bc35b87150e3e1c5c38e891711b619ec36f86bd16f62dac2c48a6b8c26092417e8a0903ca15fc04a812d068a0dec23d822691df00440058c690402086462581dd0b76279c13789290246049425480ef02fe060410f854111de143c64282cd102a124e16c85af0c36319446c82490d4e1c0439b842d0afe051451183a308f6116c2498812925309bc0ee80ef024a16ec10c81230022255c1168c95056224a2534cc750a8e2362494c13b0952004c05f82a705ea171c49483c10b5503be09282d903ba16ec10c89e7190a048c008800b18d2080462581ad02e6074410d823d01de206c46088c7106a16cc50489350f1503be16688151032200428485b30b9a1a9c38a871f0d1619ec14081e301de02fc3c14125843200440058c690402299c4b782b30b4229a40b98125044129a61008011001631a4533859703ba16ec10c89e709523214091826f189605fc0c08a69103623044638509017e235c1538293106929a6137820103ba12a40bf818114ce16841598011001631a44b785bb0432279c0918c4b059a29a410f8125870e0492534c819102a14242d0823d0d6e02fc38f867b18de326a10cc011001631a4034821912dd16ee0e38a2483bb00440058c690b7625bc03482010566042c4ca81dd13cf321464149958022289c128899483bb16ec533859f0022002c634896f13ce01a4642812314d602fc5348c870b76299c2cf8011001631a44b789e7024632140348a6b017e29a463a85bb14ce167c008800b18d225bc4f38123190a01a453580bf14d212642d887150e2e1c7447286df0d7a30342a381dc96f7087c10d8541030212ea534ca670b2e080413788c1118a206c0c784f103b60a9c2d888d70e2e20d436f8293160205cc5344a6b824632144c148ef859a20622ddc5bb190a048c30d45bb843200445bf88ef192a04ec2dd8a6b144d16ee10c8b7f0022002c6348201189616ec0c0821b047a320c16c8b7b102a206c5ea881696f7063c63b45bb84322dfc008800b18d2080462581230b7600440058c69040208646258b7b1917205463bc2cd11812dee0918011001631a41008219189623bc64a82b116f6150410f813b045a022c052822102ee31f42a387e1118a16c424c87170dbe12f418685730a7e005c229838e96f722fc2a388c68b772dfc16c8c7d190616ec2d78c71118223144b9c973152116ee46185bb118d23be008800b18d2080410c8c4b0246255c645821f043615040c08c7d028a0b646418b7b11aa0bbc4778ca296f7320c63e8135028a0b645bd815f01160bbc6518c718b76321a5bfc5f1124d2dee5bd88bb0f3e10544634b7b990631f4477c5bb118622f42d782490d4d16ee2f082491779048e1378201002231dc64b85bb024616942d082b50576086409d8c8d02e632a410f8919024223ba48cc51b0e36138a477c011001631a41378c85192e16ec09185a104020ad415d813b0432312c63b85a511de32340c08ca9043e2dec63882d908e632445bf87d90fae1f6c3f087dd193224646064b7f8b7600440058c6904de321464b81230b42080415a82bb027608646258c770b4a23bc64681811952087c5bd8c7108e6324401f854116fe3202648c449092131c604f8cac96ff31f416c8b7f18e222ec40d88c1118a270c48c8b0098e309240f286750d4232446384b7f994232925bdc5bb024609bc10085a1056a08641ea8011192e0aec09d8ca9043e15046468173030231dc2d288ef001631a462582d9190a327c1d18383002e14c4655835309d613b4656895d19022dfc6578b7b117532be124857f059a1bf440989171931328e1248ca296f7231422f856716f52dfe3ec87d70fc21f7422f8b7e995b15044d68ca499570d242718340995308b4045809d014a0f5464fc357069e146c1a04c8d98ee16ec09185a504de08042d082b5043223bc15d813b192e004410d8beb02fe022c04e80a5191a176c28d834107aa0d3a646c285017e0a92477c20104de29dc0cc8a2703d605fa2ddc20104de004447785a50b420ad415d8219027616ec0cc8a2704a22fac04545bb8022002c634820104de327c47785a1056a086462585a50892325c6428c77191a16ea625c19d18960882646c26f04020ad415d813b002211cc6468957045a1244052808a991b0804137821f043605cc64645bb8a52176c64182d90b76)))) (q (q (ReplayFast.packedGroup 6 0x6040bb81990022002c63482011896048c3688c19109e146c27184e70a620cec00b83830bb60a940828c9e909f03bc081818102ee066409186d10a820b34398c5050e962014405880f194e200440485e10b720b7c4f98b150dba1b9437085690aca245c46d867b0e56288c17e81e50bf62ce4097841b011e24b2368c541040209bc4108473059a14144078ca7101227cc37286e10cf61c045d285790f0615841b18c8e88e7004c28d84e309ce14c419d85710476176c1d582a101d1048e0778011001631a41008219189606640bb81810206087c11e81230a8e1414166880f0bc211cc16c822d04aa0294092851b09c6139c2b0833b162a195e2db8810824b203c2a3800b101204944f980170dc217cc38086d088e708f42668199030209bc52982930b020a845b2851b11fe313c64d42538402086410f8011001631a463f896e824b203c2a3833110120e3c4f9842d0cad048e10080110432087c0cc8085047a1334077800b18d205dc0c0810318fe299c4b785e10be61604271854706f213b4166874b100a203c40088ff05be16e44f98b150dba1b94370891711b619ec3958a2305fa07942fd812f0836023c56b41218a0a2b3c580410384de08040818219024a086c0bb81730302289c0918011001631a40b68c79118e312c07788a90a82004c06389bd0242170c1b1825282431f8440d88c1106a328c4b485bf09c61a1c28d88dd13e6220a081c011001631a40b68c7904020864092821b1036312c4608a270fc205cc0c08123118e03bc4548541002616842cb85df17da0e341c181030216048406384730922187c3f088c10a0a17542ec82a101f620d465183e905be146c56d830f110511ce137845b08e60d8c41a82df0b7225a43988612824308640778011001631a40b68c790246231c10081250b2e2fb41c681210207002c0098129018e05840818a18824b002c0088c6904020864625816d18f215041378217024a1f844ca810b05660aec4ab8bed0a730e2c0944125847a2304092881a866716442c1827c824b1414100826f031e0ccc29c81e1024a06b4370817f0e0212a448388c48a73063c33886730d161b7c58084bb118a125c2c1817f035a07443c588348667063c100826f05b2299c2cf817f05be06b441a8a0903a219cc60788c482db048c0778011001631a41008219189609bc0098221043e06040b98199047a0ccc4548779113621bc46088c710361f842828539118a218c2b3816d106a170c41088ef05b2299c149829b0b42177c150879f01d210341ec884f0ce2239448b884d16460cd452f484f8b6a12640f28b51008a213c58348ef8022002c6348201043208840bb89d30302087c11e8c4b118206643f0856709321414477869d0dba1bf425e857d061a24d24e9c01717da14fa49ac3a305fa0e3c226847f117523be10c82010442060410f823d0022002c6348c4b1182206c0cc87e104de05b441a85b50ace21bc3bc817711ca245c6058ac70c2a06dc2ef85e708b60ad44d6853f12ae0234052801706f22b0445d844d092105b616f816c90c708bc2b945398432080411083330246231c008800b18d203bc10f817702e609bc00985bf0a72146c27184e7045e0cec1e685ab10bf17cc2b8453982460ccc46385bf0432080411081990fc2004410f881b001631a462588c101de22a40bb817304de220c206879f0a72029412a822f045a13ac533833d0b42177c1b188350b720b7c4b486810d16245c5c986f99456184a29cc333043208041108011001631a462580ef1152220c206879f0662048c463821f02e609bc29c838f002e25bc3f5813b18fe0d8c1f988b28a730ccc008800b18d203bc45488830a7225bc22684051175160611785708a730ccc10c820104420664008800b18d203bc4548883081a1e7c10f8123118e05dc0b9826f002608b412a807b18fe16fc1b183cd067a14e427543338be2182410080110432087c2f88221033209bc15a822d04aa029404e82bb02760b6411e817702e603bc0058c691896004c22784570666005c29f85610c0a0bd431085730b8616ac1e683d906c62a4c2c087991146102445a45818b021f3c3ea84050fb116062c086f90f2610143c646f98a0a23ec34e86a3122e1af430a84770af916064508bfd0f2e139c206851b10f50d8e2e182a113b907763508701163a0bf20b6c9d3126a2912092c1e1097606b424b817e824700440058c6904020864625816d0246289c10f821b0a8231e40c087791136206c46087e10a0216bc35b82490e2a1c7c38b871d122e236c33d86df0d7a07940f08b7b15222dac2bf85790b1229ac049856905be2c9458341238b9600440058c6904020864625820d04de08f4092818102ee066410b88ef0a1e048c40a88c11122218c2f885af0d6e0ad438a871f0e3a0b644ab822d122e1a2435e8255014a077400b84570c16188413b885f13690776296853f0ac218442bc857d0bd20df41b186f90a9d048e477850f01de00440058c690402086411e8125042e06640bb818104de048c40788a90b5e1adc2f881dc824708f4092819902e6172c137812305b20b7c53385970be220d4149829b054e03841fa88b2824723bc287823d024a060435b871f0cf60794017871d0d7a2cf40f087170dbe1a2446d8715122e16bc10b819902ee05b435389b713ce15842b485670246) (q (ReplayFast.packedGroup 6 0x3bc2f88c6d08ae186430485410aae0e1c1c1845907ae14ae1d5800b0026287c063445988b229dc29583c107570eac29cc7f9059220521d5c19309de159c1d58245182a1fb44a986e10e021fdc1d389a4875713bc2bc86ff0dbe14e41d587f312a61fb229cc80f12a620220c9c7fb102e304c45288b710fe064c4f98503074e2682295c473092611f62b3847d10261fdc24ac245075511f62b38c3b08fa0eac24a87f488fb091424a8c1688b30a7c15185d308b20f041a0834d08e6124c23e8245182e1fdc24ac3f90fd9124e3fd82c9102d11f627785670af21bf4345847d1876204a23ec56707561f943c087f505be324a239cc39116911660058013018d107e07785f104de002c0098017021e111415d860902f208140be855f071623f415180c68247227407781228757152c61184ef15e50e2e0cd852303e50d260cd891a8563308c370870104f713bc129c54b048a241a10cc4a90b7616fc0e3851d16ce138c5fa829f020a048e09187fe820b16fc254826f0be216ac2f8826f137a041210bc13f1856022a091c2c910350416254826f0b42182420f8457002e081c3f5853f0ade0ad408582f481df02742dd82b101de1f1207ec40d0f9d03be077809d056203a4091810510020b7c07e40ef813a0ac42dd8011001631a41008219189603bc40a87c50a122062077c09d056203a42dd8011001631a410082191896040c40088150f8a20642a382df194e312407e871d04421af45628216813b040c100827b00220864410838b001631a4625899507560044100800b18d20864625810304f620844ca825318fa0e2c63d80ef047a0d2416c8a670b3e09bc0098181044208ac60c838300fa02740638473030208842a08281136611642d84473854225d407089b1193e14a222cc9210e390eae63e823d059a205440b8547071b2b3c548438b8402086413d834905b2299c2cb80ef04de086c0b982930536002c00980fb018d0d2610c820104f620844ca81030022002c6348c4b0692151c63a434998fa17dc6388c8284f7094c08180110402086413d83490716255c1c68199132a08840858538871b040c13d8c7a8717289c63d434984f6040c2fb820104320acc0858995190509ee0818011001631a41008219189609ec140824918ea063c40082df17a909ee008800b18d2080410c8c4b02060924166834884a700440058c690402086400b896f095617cc13d821f0a7e08b412985728693205440b88010a8e2852129c27b040200440058c69002e1fac08580e904a509ee008800b18d2005c10c82010fd6042c4ca810304f631ea140c8bd031e205a13dc219040200440058c69002e1fac0858995189609ec63e81030a8225bc16c8c7084f700440058c6912de0b6407e422f8a0a06441898b04824b0a042c3827a81fb040c09185470a0a0ac407485bb095217dc10c82010022002c634826f024a08ac0c080fd1032124c4b783831002085e158812301fa206408185050022002c63482010432312c534842d042d08ae10d817f0456095210bc1030246092415885f701de03f440788190c3616e43538407028a12544094125801600446348201043203bc08181230a8e092415880e90b7612a4137807d00f60bd4533896f0b2e177c42f837907160e0c092821b030205cc07e84e309d620043988819069616e43538145014d049604684a9042e02840bf81ad1002151c1248505024a1a34348868b0d1e1c9c35e869d0e6e17ec2bf857905fa11f458d85b90ad2184c096845b083612443b4417782b2198c2b48380824b203c2dc85470a0a09f414088050062092458a83990ad2049456b86390c8210bc2f285e3176e0072092c12b02622b5417e4123856200440058c69040208646258814820b16fc10c8201044205cc09140fd82e616fc0bb40e982060b340748201002203bc0058c690432312c13784a903a205fc0c085c70b76040c2fb8815101e1f142a381770a0a186c40c849311b2101c4b78293085a204c1538161131d03a6100801104de12a40e8817f0b8e16ec0058c690432312c07482b1102a05dc3e240e984020044074826f095207440bf8217047a03bc0058c690432312c0c085bb020614ac5b2822f04aa029416688150f8a14142f0812481d309bc10081d10b8e16ec08180ef0022002c63482191896087c0748105067a03f42958b65137a217c11d83ab05260384153410581d2080410c8011001631a425481d10b7603bc62585c70206139c29580fd859a0d22074c20104de12a40e885bb0432087c2e3882108e603a419d84eb137a217c2d0823b138a29c2074c10504de080441080ef0022002c00980e905de022c0af80c681d3171c0e8801307560a4c07e80e8820b080410c821f0b8e074425481030bee03bc008800b18d204141c68459002e17cc29889ad16ca13ac368834b12b91b46008800b18d2080410c8c4b0b7603bc0818105071a005c10f853116ca14ac15883498402087c13784a903a205fc0c085c70b76205436887c485630b3408141058022002c634820104de12a40e885bb0432087c2e3882101de312c0098129018e24d417782b1011626f45b284eb020a0a5c07080f906920cf2082c2a1020a14ac1a4c349014d24d62e381d1075603ec14948ef8faa228c28488a690c716fc561484f8e6a184222cc38d08b105de10c80ef0206) (ReplayFast.packedGroup 6 0x27a20c9c2c90fe225441b282bf107e2fb42e582cb0f66169c16587b3110e1c5c36f86cd0e3e1a24428875b072214040c984b50b26163c1de83bf04ee065425c81870d0912d61e9840f080e10b453a879102c2223a0c9c8870bae1404445871511ca1a2c4288391061e0c441898875032609d425a81870ac61c2c36a88950bce17a4358884c8dab13841d084e9035a07343c588268ac721d444588e50d161384428875b07220e7c1d083b90ac6225427489a3035a07340658125104d064e443830f10ea12bc38f86890e2a245c27082770b1a2b1c44a851f0325175e1fa88868b4f224c4a8889d166a251422786208a570b2c3d9420789c20e741cd8525040d07a6270851916ce0e741cd831f03d2253a270c07f0fa50fbe2808c4887ab01fc3e981cd16cd0dbe03f87d3039a14745b3436d85ba20fa0bac91b1115040618884b880ff2034166807e81131e441ce839f07aa100c48481f2810f0a4c617829080ff22741f788990112209c08083d505b20dbc1b6836505ba2a3c3c885f104d20ad41b6836f06ca1da447e85f10ebe021c03f8b97017a1d0a080c89d0112209c1f7889902020f543c8410187de22642d7817507de226412481db073a0e6c1cf891b11160ffc1fa8875110e111c24881450d4e224c18f8101069d05d61f784e11131022640683ef1132143c2d985cd0e2a1a2c12c827906da0224043836f06ca0b7c11d82bf05ea05d429582c905962a3c3c887f1151a299c5cb80bd0da90fbe0ed839d0112021c1cf83a10b9620342eb88271242223c4a8889d05ea201c44a85bf07de146c43a82bf109617c42d382b510c213ac2d283e507f2222a2ebc80d0bae24d4483891b0f220e741cf896f9732102444349079116241c3c883fd101a24d42eb4921901a24842eb4935911e248630c82cd1139241e15085c312a222742ed85d70c32223c49a88930492241c40685cb057e212c2f8892107e204845eb88869243175c30c888f112a146c490495d830a07024a8c2cd101924d6290892187f221d248dc39d073e295a483c36506da0dbc47eca8d0596203246cc3c50611077639b81dc8baf175c40640e781ce0f922d3c39d01120e842d3826f03aa13aa430c17903a9039e1ce8087073e039a0bac1750b7a222a2ebc2490b960db41b783650bae13ec2b388d9059a227416487f1057e0b2c4258a8d17da0e0c430888f0dba1b8448b81dc91b3175c2b384fb0492172c1b282dd10960b3444e8bed11b22ec42bc48d98b960b7442585d7059a22741b28bed0dfe1b7c1d588618c0a15042ac8b01112520865ce857c8baf0b342e58365113a175c16c82dd10962fb4410882704d2021c15b89d10c0d175e44e88950b960db41b783650bae223c15f82cb10962a3442fcbed0705175e44e8821104e170c12485cb06da0dbc1b283a1057e0b24165884b0fe22a345f68b7f0c0a221c2a08559112614140c785d70cea1b8458b89f30a3621d22ebc5c304921a8438088fb0afe1e441d382a110ea146c2eb48218492172c0ed836d06de0d9413c8807112a0fbc27685150a36224c43a818f059a0afc165889d10962a342f88b7f07061814443888f0a820e9c566480785be09242e5836d06de0d9427d888d0ace0b3452282cb109622745f6868f151a0e0c39b81dd111d039e1f383c901cd1fae19b88748ed31fc4164880c8e6317244f74713889e182a368c5f1057e20fa30dc08f0296012431a862a89c313844b543cd873a0e7c1e645e3953613aa2e8c1570c81173e0dc81248adf067c6304539833e009c111452b8b2e167c1ce83a1035a06e458642e584c20b920bac39d073e0e844eb827d04fe22540d680cb02e90f561ce839f0806103c1ea44e1873a0e7c52b886088b31b7c4a9441f8be20ad21f7c39d01120e842df84e116ce12a40ea43d59116221c1e6c5c911ed0e2e02d8950869313c44b9423b84b20b7c53d421989422ada103c31f069907ce1f3888a8327221c2058c0110e905d62e283ee80b3048c2f8821900b2170c0ba808701120f34406417580b2170c2cd859904de05d40c9819b06922fac2ab855105ea005c0a18445184d05d607785f104de201c15a810f02ea05e41038205002e31b42e885cf03e5064e07780590e2617042e1859b0b3217c41c1826f00160b6411d86090c0e15042e7819307ae0e1c2af82070fd6042c1c541938a820f54239847d03250f5660c834d1296027c60d423b84760b6407780590b82170c2cc85f1070609bc22b8445002e081c3f5853f021615041c5c2f517d6060429c84930ace2a4427786dd0dc2245c38086150af2091460b845f0fed01662f8838304de0164304845508ae0e2c20f84ab040e14fc11d82b4871709bc0438089101a223c44383cd038a0e2a1a4c4a506910e2e1f8888b06c610243c840598be20e0c02c85f10706223c4068089010e0e2c1e6c2f514ce0eae16487f087170d941b783ab073a02241cf826f053e07141c5820102fe16941f2888b076b0fe453b88748717071414f838b0abd0eae0cd81990abd0e0e30c844f0c0d08ee11d857280b309bc2f88383083e081c15a87eb021612ac2d5837501de002c00985410aa201641e68c1907560bd403e8c1b0a550eae14f8b8b075501661c1841f0aa209bc2f884ab0b56249c1e083410a82116460d83b500b2149c1ea835288b303bc1ea84588707))) (q (q (ReplayFast.packedGroup 6 0x240b3861916ea2bd449b84ed045a21dc4518249008e063c50b89f9097908b65f981a9870e182a0b3c5ad11420f04015801904d612a42d585f1057e2112004c28101da16b400488a1059602ec3dc40098792038c1f58b6f001e216413680090c3211b45ba893709b6135c198832f053616ac1bf85f1017627ec0b3413f879a0a040ed85b70b7216d42d780ed0b5a22e446188b1054e20cc2c788a7186a0f5c2d3813f001e09b407189fd10b2249414a81d309be11b448882f2827f00ac153870d04d612a40e885ab052604fc2f685ef0be20bcc5458c53046608b41c383250712087c0d445a780562dbc19d83190e1a2734545826b09522e822c7c07f0b7216bc41980ed03b60a9c2db88b10b6a230c14088b90b5a0b2c15f82c90f7e212c3fe85f104d2040c20681f7110226b45b7833b07661c34026802b069d158e19183048a5717c459a444385961eda1e6c5b70b7216d42d783cd0886231c45988c5106a092416587c10892113421f88a9168e129c29588c115d224dc2428ab113b60a24525452b8b0e16b40c78505081a28fc44181ad0a362522221c44b087a113c2da85af0886138616587be888716b430c85d508860b2c54487ae8887011c2298249088617b41658a8c88a70b2c3de44438b5a17542768583126e110c0f2867305961b7c3028a870f75110e0ed82cb0f990f3614088bb079a0b2c3dc845517f50f5616587b8879b076c1408c9d0b7220b42d788b90b6e22ac2da88b70b5a21ec5b6851b15be22d40c78505079a28dc57143cd8b0e16b42d284e7035a28fa140c07f0b6e16e42da85af0b5a11d42098409059a0e8414088a5113e20a443b851b06762dbc2ed89df05960afc16487b510961fcc0818723000e26b415ec04d00560d4a140c2cd0812104c23a85b70b7216d414082cb079a0af41e088b308aa1eda1e6c37508820d9215ec39f079a115445988c5057a220a1e6c39f0f7a1edc3d782bd86762b8a140c5ad0b5e16d42dc85b708ea104c20482cd074203b415e83d7050200ac411887f11060afc42582690be216ac250832f076b0e1c30442bd8b5e16dc16685a107860f141e0807f11660b2c15f82c90c121edc42587f50aba1554081800d0df50a062db85b50b5e160c2c388cb07ae0c3415f884b05020af445683ab831e0eaa15ec97106762b245e3828705790a062c18587050222f41d5c2770d0e237428284bc8743230c4588833186a229c4408971067605d401c88f715c6109420e85ab07ae00ac5c0439f906a20a422a87a6873722941cd889e873b188407b439b90ee3154414438b8fe62cd4451436f915a15643fa436591521f042298443168d081e22a844108a22a320f4c269052d05d625485a5067625c447b8ae3007210745b440f7859a0b2c15f88c70f7e02265bf884a80ff01fc04488990b6a16e444a836f104d02262d7807f8112226407b888700fe103c3c8407f8112226407b888700fe102c43a407f8112226407b888700fe13841c5852511260fbc41383f502e903de044889900fe03dc43a81e90d6d03de4a8889d040e111c044889907360e7c20b83ff09221e4444580f70b4d081e044889912d6022444c807f073a0d944458b85104e0e8410383ef11250e86044896511310d96044889907f6223a044c089111e254444e8365101a0b2c15f87b310be20fa1b6c51d0b7e0a8c2ed408981120fe443a836d07fa1e421b6c4e10a4e0e2a044c951113a13841ce839f11162e642e0888701120a8c5c585d910ea1864202888e81cf1864498408992a2227444580890c32039c44741f390420bf2073c791073a0e7c4b7888a81131704270839d073e24c414f80e680ff13841ce83a10e2a1a2c03f8899011222541b78a7f035a209c11d880c811301fc44c87150d1613841ce839f01120a7c1518827101a1e4412c8b9305be16f406581f2811301fc44c84e1073a0e7c1b6888f0112222c5cc8b8b110e101443a408986da223c04488270e2a245c16f89c286db254444e807f11321864498888b0112209c2b38715122e0b7c3088589128201fc44c85670e2a239427084ed0a4e1fac267408992a2227403f88990b86022448d888b06da0e4630c85d886db13841da888e811301fc44c85c312a222743c880890c32223c2ed84e10a4e104c43a408980fe24e444c407f901a254444e808900fe115429543498c42181203fc58f06da254444e807f0c1107a627b8501112a07a4449407f8a820eac2c780890e3a1af438a88e500fe1d6c1c882071126140416f82e1104e0f5444a83490ace061c6058579037a09343358b0686db254444e85f106d90eae16587b30756254444e858f0112172c2b182df05ba209c1e6883e8b1f022438a868b05961ecc2c7882704b209fc06585a71116034405f87908b4f0e741cf83e68b1f254444e871f11b60b243f8808905961ecc22a8365057e20fc5f68b3511261404304854116fe172c38e86bd0e2e1b7c38a891711ca1d6c1cd839f0c420f341a18c91028a1a9c5e8824d07aa22545638567109a12642f385e90c2a15dc25c837b16890f56270851f07a90f361e6888b0742254444e845506ca2fb459a88930e2a2394270839d10ea18bc44a81cd0b8e13ac2d28bf08ac71b440c9c621124d02264a884e106ca0afc41f8bed0bae222c0c982d905be209c13484b501120ada25ac5c904d2) (ReplayFast.packedGroup 6 0x17c413482b70206294c5cb810f0e1e00342ae896b88ae30a2390c4eb0e42138a4b2c51f06762a6c2734957817630c24aac2cd156925461658949857e1ea249cc2cd0ef524d616688a8924f0afc41c4921857e210248dc44508ae2bda484c0cb154d241e2228457151523f62ae8a8a91e711444474365879e081c1b248d58ae213aa44ec3c118dd22661368bfe912b0c945c84893801a005400b86fa911f0054006801700310c96194832511170ddc00a80170609221e25285aa90fb0c841824875905e218659a87e490bf19b40e0485981560312428c26b186520fe01c803d07d507b60f68354904f10344544821807200ec148480d9142113c3da48078c0e15543f8c4450e911fae25081a1098d1f4e00a8377001a2cea3d9c3c316551e465198a470f850cbe22a860901fa0f5c2ae832e820b1124520407f80fe041210bc07f042d03be03f80ee813b01fc04e40e980fe03a20b6c07f02d9040e03f81028ed301fc5f3427380fe09ca3afc07f14b5003603f800c802b01fc00a475b80fe28b23a1c07f137d005e03f80168e2701fc4ab470b80fe255236ac07f14391b4603f88f28d6301fc4d6408b80fe022a342c07f11a919de25084c48c07172c0b345d7859a2ac445445a7834a0c9c265458f859614de16687c0876b181c6368605070610f454685550f450eae03f8a5312da003459d41f988aa081c10187a2801316bc00481f913010e761ce884a83f316bc0b385af001216dc45881f9073b17c416482cb0ffa1efc22786090aaa1574545838988d60a0a0fcc0090b5e22e420485af001216e441988a70b6e30d445881f90b5a16d42fb83891186059c22383d7068616b413485f10b5612841da8bf283f316bc00488a70b5e00241ce40fd80560f5a044c44108a22a2a004c0090b6e16e42da80fd106220ac3e3851d01122eb423640898b72022407e8add105103f600485b50b5a03f43ee829f03f20e4426b41f98b6a03f445b80890812229209fc09f014a07e207ec5ad0b6a16e42db8009075614dc09f8089188e03f43ea45378012311c3ec808908121f52116ca13097102be2ab8608811316e40578089045a112426fc2cb0f4d08b604485b900121f1c2da88310a3a16b42ea80af079e187c2fb82cb073d022605785b50b7216dc00483ab078216b40448343045a1f7419f829f173224c420e848515c508b60578009188e08b422483cd85961e82116cc470b5a16d400485b90b6e0eac04480090a6d02be2da85b90b6e00241d583c101da16b41eb83cd045a20c43e3851d0baa02bc30c846d859a20d2057c5b90b6a20c41a1802b078216bc2d6861f057e212c2f880af0b5612841978387185102be057826f0e0908b62da85b90b6e00241d5846d045a1f7414f89310c32135e16688c4845b11b42d680ed0b6a16e400485b707560f341a184d7095e08b426f851d135108b61e083d70c3208b226fc5ad09bd135e23680090b5a135c26fc5d5131218644d4446d8b5a03b42da85b9001216dc1d583cd068611b43ee833f053e249401c8c2088db16d42dc85b700120eac1e083d7005616b407683cd068611b4257832f070e137c28e853788261f6226fc0090b5a17544c4861f057e30a43e4446d801211b426bc51d0a2a1f6a236c5b50b7216dc00483ab07820f5c01585ad183e17544c4861f0fb6128414482bf007a1f245c08910879b0f04044883110460cec028408989ae0f342368c1f0baa262404487ce89af1f7443f829f14ed11b61e68c1f131205d43e743cd8a3a146c3e743ab8fae22bc623882a874310942d54389918e0f3c61a88331162230c44083a1088e169c1eb43318782160c2c383d7061a237a0bac17506760a26492828909cd0cae235843f05070f1c61342818b06152c2828af880130b34004413f8a362dd428d85db01132dbc09f851b011104fe03f833b139a146c27289d909ce14dc01c84a90616003418e83af0699022603f833b13be2dbc01d81d10506074c1448b3b149611b4243808b009a0d52004c2810b6e16e42da85af0b06161c1e680090ef6231c45d88b3118a20d412482cb0f82022413b832b0d0e220c31888dd06760afc42580e70a3623042828a1717a612f2073c33b15d2276c1428bf68113231c0c0818f031223043ff8aeb0aa6156c5a3846b078e309c0b34009879a0a042da85ad027e002445b8619011222f44f5887f065606243fd85590c1502262da85b700120a0445b88af0c322dd427685af0b06161c0c782770d0e237425d85410662180a004c28103b616dc2dc80ed0b0e00240448b9101ce22844168c9d071222d45fe818f0a0a103413b887b0d0e146c1a9863113e10e2656f84a10a2a131c43d81810655039e03f800901122e4430c8b7515ea24dc27680e710fa0b2c3dd832b148e1d7455283830c1617bc63c855d157d0cae2c382770cee2e92073c6190b06161c0c780e7059609dc3d7868711ba12ec2a0871281cf16bc20682cb057e1ed41c185f11095022614085b70b5e16b445586190baa0b2c28d87b710f2103444f82bf0111002618682810b6e160c2d680091156186449b85d5115a13b428d818f097a21e44fc8ba480130a040ed85b901da002441682a501cd002618682810b06161c004832b15562b7c1d588b486570f3c2d7861915ea24dc1958979066317c40b3c2bf1095002618682810b06)) (q (ReplayFast.packedGroup 6 0x2f405b86f6959f16245634169826a05a41794acd85860afc3d24ac58df60fe436d4ac388fa22b2560c0bd124d2afe05e80b700312ade1fc8880956b0afc4084aab85962a9229bc5370f492a9e4c080bd059a1c0a552c2d310352a6e2b386148c1b162430684d09533114c40b4a978bd62cb24f5c48314c227aa427c49f0ad619144274a8984d207a45768294950f0b344414a7f84d20ad414986b584621ad22c3c8c3057e212c2f886210492161c45f8bb10241296e101853e811f023c32e4a2794b6289a53dc7bd066e1eba53ac443102129c61608bb294db29a44074a6b85de0a4411882b480af00dc02b4a6985921fca52fc55916a5296e14d817905691d561618754948f25443d24a37932a1f8c519c2cf0f4928b616587a2944f0a6c15a823103ad289614e81cd0b8e0b3c16187e31006289413481e903ee085c06c804b0e05288614e81cd0b8e0b2c16489510f4609a40f48a2503ee085c06c804b0de5287e05e8702943b0a740e685c703d203645fc8501102928660a3814d0c551ace359866c942b163c4fdc81b13f30b4c3d249f392a227c640189ef85861e924f5c7b715f61ea24f4c0670e45279e05f897893a7171c60349c581de26fe4c3881b05a21f8a4d6c98d1531249e493870293532de459349a38be218124d0c2cb0f69265616582c90f45263e16688ba89130a842e382bf008609a40fb82c90fee17c413485c701de02dc2444981816e02f4388497f816e02f437d4979816e02f4391496d8c422dfa1a4c5550691256e2f68bc0851312a414444db81c6136c4fe46578012195a47ac8f517091b5600680170da90eae1bb83aa801316bc004439d853a07341ce8ba311320a5a428c29d039a0a420e8c8510e1a074414948df834a13222dbc5b71165123e0d0848e90c30c6c26346d5802a1c3a332c32307920c22316c15f011517760068015002e1bc22ecc0ff1295175605e80b70e19160e31681c0891302f459d43318cca0562144c1d109cd0a1e0e2897e82d301f40b44237846e0fc42028878846f227c1fc887680af015c0454009850e00242dc883280130ca400482890b5a08dc151895a846f0ca411b85b9059a20d415f8043059617c41c187a6865316d42dc8830846f16e43e382370b7220b424484ed0a2a146c4178823031e0b341984237846e16e43e385ad00120a2424485db0baa16e441687510c3e17dc194882f031e1414272882306630b2c2028829073e0cc2272c33b13b2139427380db01fe129c254895f06aa0d4c2b8831d0a1701f41db43298b7212242d685d50c3e12844ed82bf008617c42ec85ab04e209bc382832906d60b2c3d382c91236218211bc5b90f8e160c0d6823709da145428d882f1046063c166824903c220d433986df057e142c25d82cb00860e7c15cc541185108de24485ad0baa06b42dc87c70c3e092415c8823046e20bc0c78a090ce61b7c15f82810a160b2c02187e510521e9c2f8896e846f16e40d682b9091216b42ea861f09420afc02185f10bb216ac138826f03aa1c14118823706520dac16587a712360acc0878c668bb30f041e3836b15ee0b2c2ab87a7123630a215cc7c70492002414484890b5a175430f858306762cdc417818f0a0a282433986df057e12f425d8043061a15046148353069a015c15c44898b7216dc41542898b721e12143c0090b5a0a1c144879d0b6a16dc14e88c31162073407081e902cd0e7614e81cd152d0d8e0278c050e2600a40f842898b5a1774144839d188e038414f8b8b1312176419f89f507ce16a4244836303de041a2eec29f0b5a0e7414485d381c21d7c2ed85298a3a149c19f428980120a7c144851d0b5a176a1cec5ad188a174a143c2870a5226042db839d1161142e2c1850a873b0afc1ce4529850e26041438529117200243ce85b7116203842da88c30eee16b407b82cb05920afc45387bf0ffa212c2f886b100f61b5419d84051101161e16482bf0ffa251c4254529850e1882285c50b15a10a1e14385290b0e17744b647d392f2307a2eec6030b1e261c16685b702c203bc45980e1180a02dc38845878a5200243e94529850e16b41c882870c3214a2143c2870b0e237c4b685ad0c0616d42db826909ae17744b9c2cd1165177607083630bba136e26d875e92db00244c548df8012161c3e9c2a11315161e2d682870bb20a1c294c0090b5a0a8416582c9057e1df43c0878701de17c4134860718da181422285550fa50a1e30f8287001216b44b685870512174c07085db0ebe14a41a5803d020e002414485b505960b2415f87bd0ff6010c0af85f10d61161e4b682870b5a25cc4c785b70b0e03842ed875f09b607a43014587913e1f5c4568505031e160c2c385ad0bb6146c43c830f11bd263e2d685db0b6e25d44bccb850182136c44c836292eb0b2c05f87b692e725b414380090f2e16dc16582c9057e1e543be87810f0e2b242f889730f1925b6143800915d216b414485d301c22dc419f875e8ba716d42db88ae851316d43cd4287801216b415085d30f2e16d42db879b0f2a0b2c16682c9057e25b43be879f0f021e1c14382850be20bbc4dd878d051225ce4b784050f2525be1e0832e8513174c250828909c60dac2b84289878212841448329113216ac2f685ef0bfa0c944bd432981fa0ca4300897a92db0b2c16682c9057e1df43cf87810f0e) (ReplayFast.packedGroup 6 0x2852029c1370392014a0f4c1cd0b8e14645fc89768393015c0e48a250f4907265108056826f015c029829d0b8e03ec09b81c882d302fc4674137839a171c14e80e10ebe27f4428896706c60c1a074c0b70911014e02b829d00a61724074813703d21ddc40c88c3116227c41fc888100b605a406c80dd051e159c060870d15b612543fe416980b60a7405c80c1020e1c344ac81690e860ac43fe41e987f603a40f48052826f014c2e4834100ae04dc45f88b113e20fe4440817b80b60a3209bc0e900a617241a0805702f60a1c02d8137051b0c7c2928352850f172446841e98b9229d20bdc2f300a503a602985c900ae02fc14381e905e6206446188b1114e12641dd817b0eee016c2cb859d053a03a414686210c0e18145328906850f014c2e4834100ae0a7414a805b016e0a1c05f82f2850f1ddc45f852506a60a1c2b14453917a14941a9828706461bda179c5c9119d0a5602980bf03d3172411b40e98b2e16744d5810714d618b2029c0e900a62c1440c405380ae014c14a80e909c2114c4a18715053a29d41658a4704d225d2074c057053a03844b380b101d22064203880e81d3015c14e829501c203a402d810703d206b4029875f066a138454c849909e2173448584d283d307a40b48290852b015c05b8489039302fc4678aa482f7212c2f5825b0c8e2bea074c057053a0cfc3af80e91239014e02b829d01f60bcc5058053068204dc02d829d0a4a0a1c1aa83530646257c5c080d9020e028c385405380a604de3dd82cb102902c605c88f480a70a7402d80e1020e03ec09b81690e2602c402980b902f504de14e805b01c2041c14a82910b5227d40e483e9026e014a058c525053a016c070810704d217c425a870b0e26028c02981fb06ae032426080b10b55282e02b829d067e1d7c48eca7511a22ada179c057053a03ec07480b705e622fc24483fb1159122614e80e10ebe259c05e830685e70a7402d80b70a4a0a1c05e895e81f700e401d8081010620840f482f281d3015c14e833f0ebe02fc11b405780ae3284074405780ae204c07480fb10260b2c24487b889ab286c26a40fb85961ee415f82c901f62112091c3c31711015e07488eb0c3e048c02b84438f8a02fc1e6405781d2048c22185c30542176c02b84cd123a20441fc88fe93db129c52d491d81d2048c2218057123a03a24e1c1ad1411247622182a10b86176c28d84da80af247402b8043133302fc56649758ace239448b8c0b13da270a02bc2a10b86205c61d80bf0f4a17c413485db0a4220542b38ca710221d3427682cf14fe1f8c16c82ef05e2270c02b87390cb61af460585790afa06b42a083a3052e182464f80d908420c844cc8304923b180c2e182a10bb613b44ba80bf0542170c2f882cb14fe1ef416c82491239136e4ba82cb017e0fe43d744438542030405c817b1415048e0748ca101d20a8409185c30bb6146c11b851b0b860a8407084db15ea110c6018c05052207a405e8168839f196c4264123839e048a47cc3f9113d048e586812311f229d41f889a0961b010c15f88f88247048c47cc80f06970fc440841238b860a8405e80b70592048c3fa83f10fe5073e2e182a10bb603840e78af500860cfc1a585eb05ba041c0a282bf194e23e46124af58b860a843afc0e10ebd048e13485f101de07dc59d40e981d2204c07bc2cb0f720afc42282c90fee03bc55f40e98246206407b88c3154e1efc05e80b70e1a0b243fe80e902cd2a9e16588188887171c070875f13a60c1a091c443024626a24e2c2cd0f49048e5558537017a02dc09189c50e05048e05b82cd02462a9a221cb0d15ea2c1405f83fb08852c3607b85c901c22bd405f80c1017224941e089f5060e27cc48884a915312bd657a85f7080e203c16587b512f2040c5364b0182361d5257ac40716212a5604686b08413082415b461d880e1ed207bc0f70c3a21144f5c2bf1025187607b8813099a0b2c3dc82c901f72afc04e87f681ef03ec30e80f7109602fc54a40f78c3a03ec07b80bf0182282c3aa89ea9417172407083c113ea282c14a461d81f602fc30e84e11031187607d80bf0c3a28524b6c5f50b55187607d80bf018202e407b8b0102f717c413485c901c20f040f481f7167605ec488458787f6320207dc61d0b0e03ec2038841058a22a22c3c61d0b0e101c4b6880e8c3b03dc26681cf0c3a2a9645889f187e2229a30ec4cd01ee233c0e7c2690b9203843af81f7151207a414a833f0026002c0e782f10116015c5cf40fb90960b1446340f795ea03ec453881913e2187407b49f181f6161e40c84cd0b0e1f7a07dcaf501f625b440780bf13e125b649080bf12a103ee57a896d101e03ec05f80c101721e943818aa5160a17c413485c9078216ac1f4817d16192c161fd881092db2c141e68af5160a1f544b68c82960b2bd426680fb160a163c2668b05162e17c426685b1160a1c5448b8a750596117c51b87b5018202e43798a6705b22a6a58bc5f104d2172416482cb0f461ed406080b907821bcc1f48201161b185c15d4b05817e25e404e8a6896030fec53a4af7840e1ed257ac4071032059c2038819099a138405e80b70e1a02744be4af3966a211a576c5f1144f09a45134adf8b9216a413483e91006116c54b49f58b5222644fa4add9226185256dc19903e2093c128808a95ab148c31788b495a3))))) (q (q (q (ReplayFast.packedGroup 6 0x117c4088ca708b60b7c26081c883731a3c39b86910cb606e427d860d158d07262e085f105be13840d588170942145459b85ab06d60f1c55e8aff12d506ae16f84cd13ae26e42c686e90e6e309203fc031048e014c03f860281ff17044d782e5019606b41f383e9067e16940d5407f8592117c03f87f501de25fa03fc1dd0be20b7c164845b00a6013c2e080b700fe07241a5833b09ce2b2428d83e501fe16944a5800b04710d2e16484050fda02dc07785d8839302dc0ee82c90ff603bc05e86f680ff092422d834b166e072403f84c18d161a7423c82fc80ff145425085c10be21e2c27081ad09c601fc4de8307098600b4575434b8ff603bc23e86f683bb092416f8a450ace13ec34781dc8063014c123803100860b7c2f586130e761a4c17281ad135e032c13089d7057e0d2c18ec81713b211b2018c24700a6013c018834b0be213fc1b781d5880a205c3a6880911fe0cec27384c1159203fc4a5835506a6002c18e850b03a913fe1b78817166e11b6202880886df0b7c2b38bcf0c2900c616f8053009e03b4164803106de0fc420288890eca216c3fa88ad01de02dc0c7846d0df50dbe027805300620b242f885f7095e0fc41b787f5017a05b461486fb08ae111423bc271021a30f400a403185be0b2405b8477080a15b416f824900620b7c20284ff0ba609242f880ef016e03b42f185b10ba2063c282801b05321b9439d86130c2a11cc2c485e90d3e12f417e82ff0622052c0ab8ad68bc703bc20280b70bb302f436d456d8be21e443fc87ed0ada1fec27380cb0f5a1a34347873708e500c6018802f00661db42828bc28ba703bc05b80bd0d35174618386f71592146c2ec84e68b6303bc2cec0b70b0f02f4378456b8d2206b43188a0888ef0b7c164840508ee03bc23e86db166e1bdc27fc587148911f62f88b35088a115c03381a513c2003223bc7ed166e18f43fd85870f15091e029804f10521e9c23e804f0692116c22f882b0b8228ec400840508f211dc411824709fe015a123c6030ea2092416482fd0fca1a8435182470cea1af44178a090a0a06b42be84c10ace20c223ec04f0692200423e80570ac702dc27fc2c90fca03bc269c0bd0e0913062e08ac90a36139223ec405104a207c3a780ed05920afc3f28043048e03bc05b882f0e0a063c236c01b0492141414c86e50e762c7c309861508e616242f485690d3e12f417e831108d90a66282824911b60a6417e847f16e511ce34189b504ed0a6612488db0cf60bf430d8a16848f15642f880ef016e1824382891b034a086603389e0834707fc0454097866a0a62029c0530ac5018e5c3827c80a7014c45383f100a6018c45f821909820b7c453877510d603b445884051102025c34e868b0346116c23082f309a6230a0d1c9170d1603a430989b51186177c2f5827f1096032c273409785be11f2031c053114e0fc410c804f09820b7c02988a7029e11f434e89170d161a8c3ba886b112e03b4458840511022cdc46180e913ae173c22e846108ee163413286110346035c2b586490c9a193c35f85e50702018c12380418082025a029c21909820b7c027814f01da101c467805311de1734239871e80a70f6427f80528433086430e87be88db11b435f44d3893213d40dc83d913ae173c13280cb01ae0f9c32483350bca134c4738169832205a22c3c68f0e6e2a6a27fc411166e21da179c9170d160bca029c0531149138612b85a9145e09fa179c33b14960a5606584fe84330bcc467829519060a544c182950982086420384e0843303b41ec805305be101c208880f1152229443b85e10b8a0cec28b8218852b0a542b1c7d5080e1f7a14ac4c1009e158c14a456d948a1a3434189688ac70f640768407082221dc02988a5166e138647784e10b99014e02985b08a4b25f440c429590320b243fe82bf052a212a27fc5c5024a09fc0d6858d136a184422d85610bc5139e52589710413185c2d4820889c31c7c344880f12d2228a260c04f1066101c4144495888223ca244c49f09a111f60a7891488e7236c48a446d829617421fcc031006604921b1c2c510950d262368800866724d440741c98b7e14540e4432d817a02dc37742f390320b3415f82c9118e212c3fe82958be2266c1a48906851f178459c8ad6851b04d417a4287834a0cb20f7c0950cb90726250823909ce002c0b98a8282d30c4c25e41378ff20c3c3f640f986260122074c68b122e3132029c4ff05be014a02bc2df05ba2072029c71f0cf61c5448b88e50d1606e44eb85cf11a60ccc2698265136a00c41cc856d0602118406b86490c9a17941c082470039013e02b8053188e013c09b88ab053a170c5bb88b5116e03a42ed8a7710f62b5423e86e90e6e2ca44228743018202e400c40e9853a170c45080e914ee21ea074c13707e622aa027c057053a014c2e18169009e016c19f8af50bb607bc07c896701d20a5a0b4c057053a014c2e180fb16ee05a453b80b108e6072406c80dd051a0fe443f847d01820a1c36d428d853a170c5bb8a77115e2b0c060828c82d30a742e18b77026e0d040b48236851b1bec143c1c515b5072614e89670172030456241698a4e283c015894a826f0a742e185d281d309b4562405380a6204c07483d481630a742e480e112ce02c2074c0531172015c0b485c901d1014e029898300a6161c02b85c901d2) (q (ReplayFast.packedGroup 6 0x53e0a780310f3a229c20488b8829f053c45080311491053e018814e843f115c22287490eae155410f428d8bee040c2f88457088a11dc36a870f0aaa080c51e414f882a29243c9413f8a42132c262832316a903de0ff828c809f002c02740df8ace239448b8bd8806300c4409803101ed013e29182a3139d00c606f8031009e206c052c2d30799013e06f836b0063037c018804f029e0d2c151836d027e08d40528c3a8697037c0a780bf0f4a1d5416785f10fc6266c220845101d62af20a7c0df0062013c0a782a306da04fc11a80a509b508de2aa8892814b0a8c02d8527141e0d5418c80a4846b04fc1e085c117162e644928b77028211c41b484411711053e06f82cb059202fc3d189510be2266c10380eb8aaa08d206fc0eb101e03ac06f893481d703ac06f8405046e00c40a78808846f101401882cd1106053e30f899281d7037c203898281bf053c40782cb00620d2c1518bf5029e013c3da80df01d504fe294872881bf053c3da803106960a8c5fa88a5101e17045c585db16ee21dc27688a3074e25343f980df124102961db807d014a24bc09f414f869600c4151804f07e210145fa814f059620445c58808829f10141f882a3029e1ebc5c587b6829f0a8c20280eb1716053c40440eb854608dc1a080ea829f0a8c5c582c90fda037c30140eb80b6149c507835506fe03ac1db40df8b820a8c2ed85290412037c01c814f0bee040c05e830906e22bba104c5f107d608241f3434b8696203c165834b101e1ed4490834b101e29a42fb810312f10d2e1a5840710310d2e2038aa712fa0d2c3df436f8bee040c05b87028697059c2fb81b9820617520d8c399072e18520afc6bd0af903ae0af80b701d5053e15185c10792036c2ed852907d503a61278c5e806300c4639803101d2204a069c2df01a503a601885f705921fdc15f82cb108a1ee40818abe81a706e41b74061895611ea018c03100c20e144fd406180620e142c74041878a030c18440318082110c018404181d200c4027834b102220043a588051016117c16f80bf08621e9434e86a30d4a053c34589170db226d44cb861504fa09fc2f385e90ad209240d880d301aa2aa4240843315ae1aec313806100810d2e074834b0062135c30180bf0592265416587b708be0dbc3de85bf03f2136427280fd01721bca272c1f909b2081c4ad827109c907e62f885a907860f1411c81f9040618242ae8a8c84730ad411c82ba89c32a8458987f889af00c402784d683bb0e1c2af40e9806202fc1a585c10782013c0ee88010f4a0b7c0a784310d3a1a94345891701d21b6440b829510120e9c27080fd01721c0c26c80430bd61be44d744e1878210b4220845109022af422d84e112b503a634580e91456173a218c7a5029e10c20eec04f00620d2c26b80bf03ba0b2c4a880bf0b820f043de84d90172139606086f289b312a423d44d7817e137a23dc26f12210a564b8833b05290d2e1a587c50696206402780310696200416f83cd08f628c2260c817166e202223dc14f0e3e236c218cca705f90f3605f87a4870b02fc018434b80620d2c1b5c0bf0b1d0d2e01880bf079a0b2c0278031017e137c1a587bf0f9a1eec28488d6869700c405f82c905961e8c2ac89f3046b18844d14031806208d416587c486672b5c3998610846b00c43e28031046a1e8218ec6150c2617a456b4287972629f411d4235806208d2123c3bb077e035a11ac2c90f862cbc029c0ef065900c60298031046a09cc123845f08b6053c165828705be205c4088ca705fa1a74179846c850f0b7c0dc4247848e09ce165880e848f0dbc16582df029e092417e869d0d16245c4da83f104fe09f406581ad063a204211ac235006108e609d8116846b013c0eac2cb10010696124856716120bf2018c053048e00c43da8239034a1f041668234834b06943d241b9837207542c689d6834b116c22f87b70b8228ec16f82c90f4607743de8249034a1eec20287af1592146c52582f3007219c44e184e4834b156457581a5033a1bca11cc031048e014c02787a50f6a08e41f887b684730b7c3da82c90f460afc02182cd0f8217c41b787bd0b7e092403f87bb080a1ebc564851b09ce032c01c87ad0ad6139203fc5150942156459a8b37098a130c1c28286806300c403f833281ff0b34407407f8062091c02980ff00fe08d6230845d072e0b7c124861f1036178421881d503561d2c40288150a0a151c49185fb0ad21cb435e8aca83ab159c27d8ac70372244c469407f88be0b3445982cd03ba187c2e088c5140e01fa07fc031048e014c16f836f0c3e03fc40d88170bc210c451187350e4e24dc2fd81c98a8e20520d5c937102d03fe07f82cd07e222ca07fc36f0b82135c50382cd00ff1014441403180a600c403f8b0f008501fe018880f05921fcc07789788063014c123804f006201fc0d5845f1022010c13082df0bd62ae4124846108ba0e5c07f81c90d221a2c34786bd0d3a1cdc17e861102ae11ec2b2874b100a2054496850515f9072644689af0196116c40b8a4b08d903fe22f8043111a2a14124845b05be07242608043058203fa0e4cb37102d03fe02189af01960fa41e385a107ce03fc19f84d906d609cc2c0857115fe1f8c0348235043d06ae03f803108be014c12382df009e17c440881c9035606e40ea41ab8be220440d581d48393) (ReplayFast.packedGroup 6 0x1140238a0283bf19cc37f8a1103ca15f40228a0283670b642f0824909f610a42b3803505a215e437e87090dfe2394319867b0e4e2ce42fd842f0366077c0f1845f835a0a6c06580f483bf01140ef848915c106ce17182e10ace13ec1248c4103ca06cc0228ae10c72127c31f867d03f9116627d88150a8e12642bc86ff07a31b7c39384b907a217ea214cb33123e2cf201ac035005e00cc26a81e287c314842624349887e1134157c4770be600520b6cc8302da075e5da80d3069105b66418bb508b2170c14183cf1736010c214881b02da2b94558416d84922e6c02180ed0b8603ec46088270562048444187ff0a82163c2e1816d151209a405587110056008c01380290442088c10181ff010a12b40eb808b15760a4c1d982af069e0f842d544298b8610a457282cd08bb10344044429849210a222cc4590f3e2e6c021881b08ba2604077898688bb206c16587c088b32e6c02189bf059a0b4c3c184438f4a03bc1f144339816286c504443181de2602214c269141a31d2203c5c5153910165f183d287e30f9c2a584590dfd0f9e1228bca87c702dc50f43cd88520aea1e5c5c316ed0ede27a83b686030c0418184ce878b0a0c2e18390876f062c2a5838c8757171c4ff43a78766022a141c3cf000a0a0c409439b82a218e207bc0f705750da62d083cb08ed0a0e01883cf000a0a0a199c5e716c50bae0878b2a85170f2407183e881cb09a44d580e513390a0e2048782815f115c057421f83622d64104858d05d508660d88332841317945ac41fb8c0e17c45e2414f8bd6179c2f482d70d321afa068c4450505026e2f88042809b17c43034005809a001449a407f8d3a1a7c48b8472809b00144c78031000a10244c54005800a2684002814f009a01fc16c82df05ba20a40b5804280ff00144908031181200c40a78005114201342f8809b00fe20a40ab87930b82034411e81fb10ee082410c86090aaa1d2408783c710ca116c0288335067622942b38add1099086607785f1088a087c23b89e8841317c410688a3071615640d084450eae08720fdc00500621e4c0f8c413114103462e088a102aa0bf4471869d01961a2c4728917082621dc2938287114a08242b383350c2a213422d88a307d21694247407f905209643c981550faa0a9412488fb1756238c35088a501a219d444f807f1592228c58588768137053c02685f102ae001445085c304d205ac4cf89ab127a019410c87d5053e094410f86090aaa1d2408781d90576026c10981fb03e214a4293828b10ee082447c4219809a00142f882691356267c49e8065011a09e40ab88a100621e4c20983fd043217c41068181031e27843f8838a8433092445080310f2623ec34f86830d3a245c0aa88570ec2053c13b858d136a2b1c308845d08c20e6c56b854906d1073e2c485e9097a12ec2a486aa809b29a4002c005029e013416c82df05ba20b402182cb05921ee40b587f6809b00c40028797029e0b2c16482bf0f721fdc02185f102ae013434f868d0ce61cd4604840d0b8221ec10c882d1726032c07883ab05fa0f1c0e78c9c843317c40ab80ef0ed61ac41468065074d073e2f880ef0ed6223c23b83b7033e0dca026c14f000a0b243fb82cb0f720afc02185f102ae00c43cb86830d9a302420685c110f601344168961030208641db8445166a0f1445a820909ce0eac19a88b7039e1ce21e2c18104320edc2228c2707c601421dbc5f101de1dac447847713c2019c1b943ab89ce0fa445b845b15350866077876b078e0f241848219111d028e2aa820304390136206887b07ee0b243fb82cb0f720afc02185f102ae03bc3b586b100ca0134051873b11b619ec14683a78fb2327417e814501e6076450b888f08ee22d423e8372851b149c4c4404d80ca17c4077804d013600640ec847681471dac2f886b100ca09a443d85c102ae03bc146842d0c122cd42aa888f03b20f1c05185ab095a2db428d8354851b1dac2f886b100ca09a443d85c102ae03bc1468277030227844478445021e07641e38b350b0a028c2d583d3095a0c34549428d90f616342c98ac707a622dc1868b6d0a360d4a0ecc44518c505ae2f8815701de170c1348a53056e043c1d540058812001203ec5f102ae043c36a4005829e17dc01882cb05920afc3be87810086040c2f88157000a0b6416f8b970f0a1c3c1348a5318b60032002c14f00620b2c3be82c90f020afc02185f102ae0e142fb8103000a0604527828d0c1208542aa86d5181210142e083c70f1a309c293846f131205ac028807d04a2026c19d81d903e90a66399892d15ae126c31f415788ae052e2ae8608800b00c4165877d05921e040a782bf00860e143cc85f10bee040c39e87890f1e00140a2814b02ae0bec10a8457088a0a3423b877f0e1e141400d840508f211fc14c87090e760e9c2bf42158be217dc08186090aba155436a810f0252019c10a87630e1d001601882cb0efa0b243c0814f057e010c1c287990be21cf43c4878f181210142e0878d000a1dfc14685270c1226242a0855d0aaa1e1436a8961078e1a1c02888dd06762a443cd4005849214141b482fd0a92150c34e869f122e1a0c36f847304ee11742c8825d04be1afc0b48004874f152418e43858be217dc0818b3508fa115c22284770e1d0da6124850505fa1a7c34186df14dd0d2e2e381cd1219))) (q (ReplayFast.packedGroup 6 0x11c01282c90ffe00fc28a84a115d20a942c789a904d2175c07a897b098e084c2ad855317da2d1c1e685aa81eb040c18d832317da1c441b485aa807f0b243ff82490ef6226c437877905060f3c46088270a0a220c15f80430b1e057c50b8b51007e011407a8139106a09644b4886916b1057e0c78505049219c43398675122e1a0c36f8be504ee16342c8825d0c2205a43138569186e05245ab413987660ebc5f686b0804b011c073802d004a00d2084c16f1699009616e804305be20d413482d90ef60a0c1e788271106146c4c3858f0206294c0cb83af01ea0fdc4598b6f06760d9c012834c81eb146c1aa833b01e30fdc45940e7805a1e7c02380e5930e163c21889a8808f206c016cc8301e20b3407280ed006a1334016804701ce0a9457440e784921784402874b102a151c28280f5162a0bf42b4814902a2039c147842f0bf503d6282869d0d3e1a2c36f810901ea0fe43a740f58492141435186bd0afe1a7c36f81850d4219d42f08b150ad2039c2fd842f167215941418475081a1afc35c86bb0cde1b0c07a8b4f0759039e28282490e5e1cac46d867b0dc20bf40c2814902a203cc0f1803300ee19b40e080e702130bfc18184b881eb141434e869f0d161b7c11781850c4e0334132827e81cf1c94397868b11b619ec17e8b51029205441048638808f00d4072802d058a010c2f082d3049203b42df8283008e14542508ae90e9a26fc3d280f509c61584308873b0cf604242a08aeb0302039c64d41098bc21d3458a85111012039e073816c81eb03bc3a6826903a60a143428c5d14a62af422680690ab6169c09480ad0e05011e0e48279058a010c2f082d3049213341418475100a1d2c4df87a5102a141458a85610aca15a40238b390bf610bc20688050c461b043a5874d0492202407a892d075a05242bf8b9d05f903d60468151008a1ac417e859f0d42218c33a86e2808f1414124872f0e56236c37082fd030a05240a8807710be04e2016c0e5006a0b7c40082dd00860b64169828304d2011c2a08547102a1454575897b005a1d344df87a517ee03bc5298c5d060e2af41a4810d00d20424159404785ba010c13482d905a6011c40a89bf0f4a294c62e8abd0ab62c6422e404785ba010c13482f905a20b8c17082df05b2178416982490b7e133414184750a0a20143a6874b137e1e940af8b390bf610bc023808d0d62167c2d08045100a141412485e10b7e13340c181ad0536032c07a86510ca61b7c35e81851636160a0c1c045099a078c206867111fe202448b890502db0fdc408415f8a0a1cbc39581390c661b840d6818505360704065866d177e01da09cc5050e5e1cac396867b0d9e1b8435e8b5103c606142bf804508c218e421b83110c4a0efc1e9410983fe1a1409440f1859a202a072c6e7059a0b4416282d3008602a622187e2808f0b8417186390cfa0b741248ae115ae2c6c24d86fd0dfe14bc36f8bcc806b0a0c23a816d006a1f843bc886f11361dec462824901a613ec2b3883505422e6c40d879f008626fc165858f01ca011c1bc8bed0d62023409c858901e206dc054814905fa07cc351837d177503c626886ed11b619ec17e80f303c502a612484fb0272162c2c6835b0ace18e4320862b0cb21b5c084815f04ee31442b383f708d2069430a873b01e202a20afc681122e2ab430a41398ace2b1c5de873906fa057a023c2c90ace13ec124828308ea011c2ef85890bce17a435886230d72023436086f5027206dc31c814908de07ca09cc4fb086613442a78138808f0b242b384fb04920a0c23a8ac7177a1cec39c88db0cf61af417e857d029205440d9818f031a060c13a81d70d8618e41d681b7008e078a0ebc6a90c4a153c1df884e81cb00d40b687e1118a034c41a881b0ef221bc44d82a10f3e2e6c02182690b1e26fc3bd83cf05b20b841718a530bae065c1bc80e50bbe2a54399419797da316c5a340e586861de444d80d3106a170c1248b9b008609a417c82e305c20b642c7856709f61dec141847501ca023402286b10b3e2fb40cb81df03ca1a0c338867904ee239432a859108be13420cbc181031e2304290886081cb0b8c170856709f609241418475160e190435686d70d920eb42be86fd0e121bfc47289170cf61b345918aad08360ef423183d311e2126418b403599062ed40b681d7054209242f0828308ea13ec2b38b9b05a200d421489bf059a1e0c40280e5158e2f545de873b0e6a1ce42a2854d0bf2236c33d86cd0d7a0bf42be814902a206cc079816f03c606dc31c892d0cce0ef40cb802107a506ce27d8249188207940db846081cb010c16682d30f4a027440287830bc2092427d84290ace00d413485c305060b6417c8a5308b206cc2a085450a9a0e3c0c083a90afa1bf438389171646039404680450c76017c0d1c223044207fc12a40e588b60b6452982e10e9a20142e18ae1064e293420c8811157a039450283b103450ea63a68473011a0ea435888090b3e0f82239c2e305c211d432086c908df10341d6438f900a1e0c2b384fb04920e3c2be86fd0e12245c33d8b23193607940228ae1064e10641d78abc871f0b8c170874d09f6092423a83a308c20794338891716460c9c04683a90d6220242cf85f50a42130c18d8abc864f116c17088050b862b84526841910222af4145844d00d20e3c193870288c3) (q (ReplayFast.packedGroup 6 0x53e3cd834b0f3104fe3c084b50fe900b6016813e8293054412682fc827f1e0c4d482d305a202a2078c7830f4a1f8c3a183e2819f0fd41e7826913aa033c14e84b50526073445740cf88161e6c52e8a350f1903360218159035e189c33040c98ace134430a857d036e04bc0f7409d841e0792047c08f0a92152c0a7408f8b122be42bf84b906f6053a027c40b1075010e017808e806b009440c402d804a103c40c4025806a00b41418025013618640d54025806a009401685230506010c027809d118a261c2c7895503421fac57583870aa62d1c21f838901e10276166804f806a00940168523102e206c2df84a116f226fc2dd81a10fd62bac1c38553157a00ac2fa874d0e06214c4744043806a00b4012804f0f3e010c462404f804a00d4166809c80870a8c5744035806a0a0c04d804f008600b40128523050600d454382cd130e163c4aa81a106561dec09f855b0aa62d1a021c043006a0fdc4b94043806a0094066804f050600940168035099a148c60f8341079e0b343cf8883057e264c02d8a0f00860d54191848d020e02ac38880590191013e2068035004a013c066c2a31315013e0668279005a00942918343006a13341e782cd0f3e0b2402787fe819b0d0c2668025005a148c1e780cd005a0f2c01240cd906a1e1416887e5009f2ddc0d0804f187d00d6012802d0a460a0c01a8bad10220fdc29180cd128100d6012802d0a460a0c01a80cf1036202416987a505a21f8c5bc81a106561d3409f855b0aa62af209fc4cb027e0c6c15740cf85060094016803502da13341a080cf0a46033440082df10361e0c40485e113262b9402d8a0f184a26c42cd835506360c8c39d848709161234349810705a2032c53c80ab0fc626bc092842b0e06068402181ad17062af2067c28d101100d62668025005a148c14183cf06860cfc01a80ed019e17044e6898910360b443f181a1029216940284149898a2a042ad85530019033e1f98810806b00940168523019a307c01280cd068600b429183cf006a204419b8b77103620042cc85e109f20b7c51482d1035a1f8c4e481a1150100d601280cd079600b601a8283005a026c40a4035850600b404d8283005a00d406786190305033e012840d013900d601680350506186401280cf0b822eb42938529139a20242b381b30fc600fc02182c30f4a113c3ae80f51579033e14180cf10220eec24c84cd0c3220042b384ef029217ac073804282930b7c30c8c250b2a1ce413086bd00860f9c01f40cf804a0a7c1e24035850600b430c8025019a24c401a40cd85461e0a01ac283004a00b4066881110120a0c01a861909e60cdc40082df034a037c2ef86dd0c0a15044a940cd8c32264c3c1402d805a26a204ec78306da205a016cc8b004a0a0c04e802d1036052406688c50b7e14746238835081a220c5518ac9019e05c41fb861511661cec349828682e3116c1fb88b306762a744b284dd03ce07ac56c85310a7608744c340cf8ac20fdc459833b153a13a424381ec819b05244378779004a159c067883504b205c40cb83f70c2a1cec39c840d0d121a4c32d8277032a09fc4268187019a1aba0cbc5e90bce162c12c849909de159c44d886f050611d422d83f711662ac41a180970d021b2c36e86fd04ee065c1658549096e188c21d83d2832f12e42bc85770622093449440978d16037c04b827e82e3096424c8ac70e761cd439c86930c8a196c13f85bd0772213406588b3066a065a0a4c02505be20d4067c28d156100b604e82a9004a076c14185e10a8e070414f81c9059a0b444df88050e96202c40b880105be074c39d87350e72236c34987270d7a2ce42fd842f0292093411f802d02e2033c13f81250b22098c0df86690cfa1ae40fe864282e301dc14c867f03fa098c0b8827c83af1ae433481be805b159456b86b9019e19a4016827e8293178459c829f10020b7c28e880b0e9620142a3847505fa05240a8828f0af215ec28183a310120eb436186c10d7218dc296822507ee15c440884e9067607b20e9c2cd10020b7c01281c9102e14742df82d30f4a202c3a588050a8e17843088a230ac215942b4845b03ae2ce42fd842d085e1ae40ef81d3049a2934408840d153a20220e9c2df102e009414182fd0d3a1a7c35186df0d7a07cc28181d283e714742df874d0afe0e8c24886850396093c0ff84e3092e16942538b7b184e01a455e41df82920e6a0ebc45b0e4a200416f8817081a20040e9c80905e605b20e4c5470bc200942b384ef09320b3440082df158e1cd439c86df0cb61af44a984b9109a15dc404830d066a0e8c293834c838300940e485470bc213342778499059a070461283d10e69070616682df05ee20042e1826914190276012809d0546307204ec02503821e7c40d8bf5118a0ac43ff858f013a26020e0c025038207261668bf5102d070626682cd05a626fc3c187a5013a0f8a0d9c4f907e1069656389130c5d065e2e083ea831b0aec0568238830723fc5dc881681eb112c2ae860a81cf011c519803e804b0a0c01280e701370afc04d861905960b241da40e7804a0a0c30c80e70fc600fc4018acd089e0e0c305855d05d900fe3f182a90be2268c0fd8c6d0aaa00fa073c20d059e26b43d28047889e013201fc43d157900d630c88eb0f0500b60928263037d00961e780350b7e00b43f080e701da) (ReplayFast.packedGroup 6 0x16fc48c41d380222b6a0e5c269135507262228c6a838300243d641bb80121e2a0dbc5c9051506ae22384948307171c14441798efa00943ce85cd0e3e236c3c182c90f020a0c0b4c44f05fa051410a41038ace15f45a08614811f01f4016801d0bee00941418177032a173438a871f0e2e1c7448b88db0d1219ec36f86bd005e023c1648169016a03343d08103065902d62f885f7016a113c0818b350b39032656780c8816b17c44cf8269035e1eec225843d0ab22a3410184a3057608e429f80b514e615ca066c18f019a0bfc18184bc82d30a0c012802d003a01f40bb81950b9a1c7c46d8715122e1c5c36f871d0d7a19ec017808f05921a2413485f10f461f0c3f4844f049203340d987f906ea045462e810f017a0bbc15d86090dd615c45ca8541094a060c2bc40cd84920bf40d8828308ea063c5048a17136e09dc2c6859104be04b40b480cc811f17dc04787e30f4a040c1f1408f88ea1e9422787c50f4a091417e820d036209a42f8808f102a0694304810f0a8226f41f182bb0af212940bc81838ace124c2e38b65148613ac28b83c70679023e40282450bee023c1f3812d0ad2060a0cac5f70f7e20640dc897c82ef09a42f88025050611d43ce873d0f1e1df43bf844f0492173438a871f0e2e1c7448b88db0d1219ec36f86bd05fa06541648781070a1e645278a1704ee26dc2c68611025a05da0cac77d0f1e1e2439e85f70c1215042bc857f0ace15a40f7879b025a171c04783f50f321e540578b1309422d6c36a407d804a01f416581950f06206427b8a25102d065640c850f0f89061640a881702e7128424740cf853a09a414183cf07ea033c4ea82f105de07dc04586d100aa041c070881081271e74287877e80fb0074012809300fa0b2c40c8a250b9a205c38a856701be245c30a833508b6295c0244117902a2cd40d0844b087a028c55e407d84d200b42f8802505060b2c40c85cd0e3a1af408b899f194e1d3436883f5102201f4225843d157a080c52982bb05e2274203ec6090a8215742aa857f00fa2af208bc2cf02270b2c3f1409385961e0a03ec3a308d6124200ec02d05b20b7416f801d00fa20743d385f1172e1e1440082c90fca299c269407d803a045c03e809305ba1e1c3d48113053a0b64398813f87ea210a049c07d003a045c16c802d050617c4134809309da13dc28080a7053a12d41d5834114721ef402d8b9708a5029e13485f10efa1e6c0a78799089e2e5c0e685c7137a2fe40dd409385b20b7401982690be20a0c2e6871511ca0b240db8093053a12d441083ab015a2e5c4d5813f0eb6029a09fc2d907ea04fa056c269053a0eac41084b5036e17c43d187bd0f6e06bc42680ad14f5024e13485f10efa1e045cb8c5d14ce294c38786d5000e067c2ae80930d61029e0b085f10e862cd4358805500ca029c05e897f07661bdc378862f0db503c62278608812709444f2403384d217c41418783053a12d41d587a5102e00cc227856709ee1c740788c5d0d7a0f9c0d2881480fb007408b82dd005a0a0c03e878702221ea438f87170e3a113c0b0867b0dbe1af440182c90fce024c089c26b04da02f441c409385ba200c3e4850f04920b6403d8b35108e285c04982dd100609245048753107a0b8416f8b070cd6061203dc59f0b2e17b42f78a8f00d204a44f180b7017a0a6c08c892700f605cc0bc822a80fb007408b82d9005a0a0c2f88269032e173438f87170e3a19ec36f86bd005e01f416481130f421f0c62e819482270a0c16c8269032e173438f867b0e2e1b7c38e86bd005e01f416481b70be206ac0468113035e31745cb81b314ce2cd435880070de1044e17b85f1142e024e049811283570a0c16c82c9036e173438e86bd05ee2cf4583866b035506de227844b087a1e8c5298a8c83570b2413485f105b206ac0d78c5d0366294c59a81570bb906ce27080af0ff106be3dd8b350f4506ae2e682f70e2e1b7c38f867b0be20b8416f8a09030b284c090895c80fb0bdc59e82d90be209a415a82e30bee01f43a687a50f8a113c62e89ab034a20540c2808d011608141f1418585ee0b8c17082df05ba2c1c1c0866b0d2e061416b41a595fe18220c2c3b70a9606140c58b4880fb17c415b84750efa1dfc2278c5d0c121504532857f00fa1b543c083790aae1e640c581e103ca2acc0498226832f17c428785010f421f6c22782b7015e2c4c175419594a6055c5954183901617c40f78113942615fa00ec01d022505c63a882830b9a0fd4276850d1192233441581711045044e16f81d4803b0b2c00e41118b9a0fd427b884306a22122019c5cd07ea13dc457402f805e00cc3a282490a1e078a00ec11705ba007440182d90f0612d4024c3f51021007616e8803022e0b6401682830be209a43a68ca7003a023416787e314a6267c53382b7011604440898703001a112c0a5401d85b21e0c405874b0be20b8416f8b070c6a19ac1fa82690f8a143c2e6871f0cf6204407085c9144e0a6c26681ad021200742058048822f060c01640ad80b609a42f8899f056e1b445ee80ad022e022c210842714c5060e012879d05ba212c40c85f105b203943df82c90ffa299c2ea40e5804a2a9a016c025005a231c207802d0f3e039440d417180b6276c19d835503960fb41d3416d8c2a037c2c685e904fe0f7c234402d859a00b20a8c5190ced)))) (q (q (ReplayFast.packedGroup 6 0xbc17e814d000500be141802d059e08f412480b501521adc38a868b00f60bec11f811b012610e408e88010f8a201401789b50c2a04cc13e85610ace03540d688170816029c53a40b58be21f1408b87e2812700b412480a907ea1adc38b86df0d9a1c54345823f012620043e2880514ea00bc4da861504fa15842b381ad0816205c053c4e9101100be0d88465026209fc092858d04c61844563856503ad000e01a82cf00660a0c23a801d005a0bf408f8147000602a435b83f5005e1c5c38e85690d9a1af405340a980961f12017c6b707ea1c5c38e86cd0d7a029c2b3802f0f8a1f8c40b80c9102900be35b871d0d7a1c5c36f86cd0e2a1a2c1fa81b1012620041fc88050c72190418e86d70d9202a2001c147003a06c4019828308ea076c28786b707ea1c7c38b871d0cf61b3435e802f014e159c2b48a190c6a192c33588110006205420584c0814f06c430a86110af215f42c585e70bd20df41e9846905fe1b4a001c1b10c821b2436b86390a1e1adc38e86bd0e2e1b7c36687150d160fd404980a7015226d418e827f0006035a054c6df0d9a024c2348361077a17a420583d3075a0c4c2bf85e509621912053c50f0d6e1c5c36f86cd012606c438f867b103e1ccc10c8ac7077a102c08480f907a5024e18885490809012e02587e280f700b4122823f049a0a0c65388010fc6012c40281b108ea1adc38a87170d161b7c1fc86410dae012440b80c9102a01ec3098615063a16242ba810080f7116c23a86b70e2a06c434583f90c821b5c024881700f6118c40881eb00fb102c404407b8362190436b83f508d10126345856702da2b1a019c01d012600cc024869d0d42245c487807b057e0444425407b804a206408883f50bd62ca4205861308b6029a024c033012601ec0ed8279005a0a0c00e804912a2263415f844f1096044438a8917015a01f411f80b50151032628c8172816b212c56381870bbe2bca056c84b09da13dc280884902e6211a03ec01d05fa00cc02482bf1096044438e86bd0e2a245c472828312a2024c03d807d08ea023c054c849027e07342e3829d01c227f44b38ac0809300cc049807b053a01f41418475003a00b4012881910061e944d685eb089e012c2e687150e2e245c36f82e70c26184461285610aca171c0e68049049a15d405480e115be0a5a054c90d102a20143a588110e42293424b81008093012417e404b89da13dc2808184809317ac3a585cd0e2a1c7448b86bd05ce1844612812d0ac2078c2bf85410c1207342e3829d0b3e168c4ee87208067024c03d807d005a0094141819500661a8448786b709ee140402582c9019d00ce1418025005a0074049807d00f606542f8829d03b600cc164804b009208fc05680a90e86267c05a8ad10b8e073407d80b7017a0c2c183837311a902d651087bc815309a414e87fb0b8e073414b80e1015102b62e68715122e09e42b380df0c2a0cd40c3845b14ae02d4054c3f5182d0126141802d012601f403d8025003a065401982c90096012417e404b89ee140428680b50ff21fb43d187fb00b602dc0f440498be209a414e8475079e173438a871d11ca245c35e808f009202a4077899f15a2171c0e680fb052e077c02580b701c20c2c1b985710e4102a6134829d0ff6171c0e6829701c20fd43fa408f8362159c563857d0af20c0430a85e70bd20df404a812f066101262f88269053a1e8c0568a590f7a16ec4cf82f10116171c0e6804b052e03643794033804a00b400e809300fa01ec0ca803305e20bbc054824505fa1d340458055009213b427b8817143a25da024c09300f600b41418025003a01f40ca8145015209a414e85cd0e2a1c7448b86bd011e205c2e381cd052e0384024408f8f4a113c122810280f70074047817700f61a743508917121e04441fa86b70bd62ca420584ed0a1e184c30887dd0f9e1f5c22d8561080d01ee0bb808f00fa024c141801d005a03244a8898d057e2cbc0b0844f0ea6044428787150e3e1c5c48b86890cf61b7c06688471626072459a8a8f0b4601ec0348129016e3162064c177011e007465382fd165e200c4d682c10a1e00b4141807d0f4a113c04788030bd62014653817704f217dc23a801d0b9a1c5438f87170e3a239448b867b0d7a06c401780c905ce1844096856503c6010c2bf81e502de042433486a902f220542a78b1303920de455e4179832212cc133862482ef023c0a7c0251641023e03e8093005a009414182690be2023c0ca850f09ee140428681970f421d1c3ee87db0f9e0bc41778161089e171c250808b162602bc2d583b31656108c24840a79022205c40480e1149501f603e8b0081272b4c012879d005a0a0c03e877d089e05dc27684f70a02024c053814f0f320bbc589857082ef00b403e877d0506113c2f880250f3a09e400e81770d6e076c0bc87150e3e1e0c11e823f048a245c3448781133e2cd43cc81870f3607340de858d04ee297420581810f1a028c2b884e8837b18442b0840b0f1a13a452e41878d6e1c7c3448715122e23942b38ac701be1a5430a858d04ee061c1ee840b037a1acc19c41758b8e05d20f0c5c703c1077e13481de81a716d406941ef8a3e24aa0f6c2a10fa506760ce8a5e812f16d404b41eb8b720bca0f3c4ef0719078e1c981ee81bf16d406f41d18b8e07420f0c5190739077e0fb821683ab) (q (ReplayFast.packedGroup 6 0x2dbc4ef8703057a1ac200ec02d0b6a002440b85af1032000c564880880071034000c0010b5a00242da85b90b5e000c00e88191002205c1508391159211b4409401d800216bc0048819000600042dc85b50012206c40088170cae0a8407089d307c627e2001c00100121e0a000c01d00860124000869d0d421a2c48b890f029e0fd42e6802f07de102c27b8063047606b415f8849108e2f6c41d4001809200b40128a711642013c000804b057e02b43f34001805a009400e828308ea000c0248a47009e00cc590844f0d6e1c5438e89170d7a06c44d6806b00a62cd4000806d00e208fc1738bd10ad2056441b88470c2215e432f8b1b01510006141801d009200cc012802d08ea000c0218b210d6e1c5403582590d16070403d8a47009e26b42278053166a08ec0d6891703620fe438b86df057e2124423807d049a000409880d50c26185442185890ac215d42748b03097101f6141801d009200cc012802d08ea000c59086b70e2a01ac345804f00a6245c1fc8a47089e033417e407b922e159c57380df0c2a0f7c22d80971085014e38a868b047606b40e080cb122e177c56386130c22116c2b082bf00a62122035c01d009200b40218025050611d40018a47164200cc02786b70e2a245c0d8868b07f2113c40185eb05ca26bc17386130c2230940d680cb05d2116c2b08001049a0bf403d85410c12014e2cf85a10b2e0fa439040338066012404e404f80862cbc024c043000600740168025050617c4049804f009201ac34e86a10d16245c487848307ea17341f78161089e102c27684f700c60b24029406b80920a0c012802d0006010c04985f100fa0584227808f09da13dc280850d0132014e02980f10be21fec3fc87ed036602bc02d81d9022a02f403586ea8133113c0b085f1041a0b243e28817102a20240d280af00b607641f180bd00d7066c0e3806b013207d2047c02d00fa0a0c2278049009e009400e80030086024c2f884750d6e1c5438b868b122e1b7c1fc81b1011e029c126823f016a070411d81ad00a6033c05b80ef166a02f437880010262035430986150df616242b085670aea12e437b830f09d21b6a067c1ad0d6e1c5434581c10e2e1b7c48b80cf0262035430986150fea16242b085670aea1fec2e284e9121a04dc25c8c10819f1adc38a868b0382245c0d883f90001014e02987c2814f0074141847500060094049804f00fa1adc38a89170e3a1af434582fd014e033c036856902b215e42be866306fa1b1c20583ac819f007414184750006009401680930d6e1c5448b804f0d160fe422785f1019b284c03d408f8d6e1c5434583f90e3a1af448b824505fa284c03d85690af101f6012802d0006010c04987a100ee1e8c03e84f70a021ef406487ba80fb013c1418025005a007400180430126120c38a868b0f4201dc3d2823b03821e8c2f8847500fa08f4126823f011e06bc3dd844b087a06840518a8c811f06b424187170dbe1c5448b87a10e821ec4000813101aa184c30a87b70b1215842b385750f7a12e4274830f0f5d000648b800080fb013c1418025005a007400180430126120c38a868b0f4201dc3d1871d0d7a245c47287ab0f6211d417e80a7011e1ef406487bb1636033423a84830e3a1af438a88e5122e023c3de868b014e1d042f8807b03c615042be85610c12112c21e89ed151901de16487a48093013c1418025005a000c049877d089e0124350890f0b9a0fbc2058a5d09da13dc3cc878d0f362c4c19d84a10b8a2b62024c0030efa010c3bf804f05060094016801d012611d403e8781070a1e641f785010e2a1c5c34589170dbe1e0c0e0823b035a033c126823f009204c406a86130c2a1e542c485610ace15d43cd84b909d20c3c3c64049922e14043c7873d000301dc32083810cda1b5c3268049037e00041fa80d6819f0a0c016801d00061df403e81690f010336036856902b218442bc865f015317a45a5407d85921e0a03dc6b70e2a1c7434586bd014e078c2bf404f8066000c3d387850ac62002021c003050611d400e824900f602a406980cf0a1e1adc38a871f0e2e1c743458917006a236c344867b0dbe1af41fc81b105fa029c0f180430afe07940b78541030201f415f80cd1092211c5af804e80fb06042a08803100a205c13085eb135e039440a8b5f00f9039625981790c8a192412340cf80f6053a054c07b0066027640e82bf100101ee12481db00060a0c23a801d005a00942f8807b01a6024c28786b70e2a1c7c38b871d0d16245c01a88db0d1219ec36f86bd07f206c417e80a703c6010c04e857d0afe07942b08541015202d406680cf01ca113c078c0b701de2cd42c340e58be2033c3de81af0f9a112c21e84a114b62a32067c0f10f4502d63d287e3017a0dba054c7830efa1e041c28a4e814f04ac096858d04fd02760f18043013a15fa049c79d0f7e149407785d480f700b42f880030066007401282830f4e20cc3a7802f089e143c38a871f0e2e245c46d86890cf61b7c40082c9019a21d2001cb01003a000c34e86a10d16245c48780e507ea1734205850f09ee140401782cb00c71e0c3a68815102220243e2881713b60a540f781c70cc900be2e6850f006600ba01ac9170d1615a40da806280070b2c001402f8f0a05c43e34003805a0b3c01a80030e6e243c2e6850f0151000e01a8033003a) (ReplayFast.packedGroup 6 0x2bc614871b050a2d9443185a500f5034e0168093012e008c07682d905ba212c05780cf07fa29d2063c093008e008c04b85c3005a03b41a0809d018e03443a387c50fb61f7415887c305961e84597845501de17c4614807b02ae15543d940d198fa0f3c0668047068600b412488fb0d3a1a7c35086a3122e1b7c33a86bd07fa06c442d88af102222b4563818f16a22c6c0e740cd993a22dc40988b50242150415f82cb10961ee4065c4551851031e01680ed05b20b7442585f104d20adc0598a26813f1f641fe87d6813b148404f409b916e034c4164097819a024e0118047004a021e2238ba70b4217b42f7804981fa0f5c18c888a804b026c02440238046206c0048025115225544c3858f01de017606180bb0e21008e01180cd059a02745bc4023808e01042e0802d01da025c1e0883f0046017416682d3137e329c40b88150f4a024c5ea405d8b820f0441f851b067625c402e8bc70306038c43e40238a422dc4621831f148204141528485091606dc1ab8023018901060438041018e00b2043c02d00820b340438810813f0c7c02e40418112027c40d804112a9027e04482cd00fd01761a9834d013e008c02e408980920b3404440c791760ff4459408f8a3605d2044c8a90b6e0092025c0030f69011e023881902ce023c0258047018e00b407685f10196034404487fc81a3011c1648818819717c41e084470c120f5c07e838717e62fbc235885d01a20312044c99b01d60222063c047110200b420088b080c709040c588e0809701ac023c08f005a03b402580c7008e17041e0803f046a0a7c5e3833f0a52018c25080c9127626b426c80ca807f1864498829f007d029e26f8800814b0afc61240718a6a0aea025c063008e023c01680ed018e012c05380a500e1031e031808f018e02d2066c003000902d60018b10800b203c004800480c700b4023808f00c602d4038c84b00e2104c4f540b58b82033405a89910826033e1ea8812819b033400181f080c7011c04780631096186406783c117e6111c0d483d6819f000c30c847505860b043da880d0fe60e0c3ae80f516850336001887680c7186404d80e68097111c5d385a10bda17bc0254047811e00b40238063109501c615f8808800b0014407406380e203342238619057e018a066c657004a2c3a023c5f1008e2e9c03840478cae009440780050c32011a065c91104e20c1a053c2a515d20cfc5e340a5878217042f882691222128419f80a7088e0292063c0c700120122063c025101e001430c894714d102d61e0883f0be211544b7807b0c122e4423d84ab03b9011e0028047134102be2e1816b04d217c422a89630c120ad40598a65172a0a6a051c0ef12ad023e01680a3011e028c5cd884b000622a4020881a815b170464440a98b860f0441f892517322b8c071841d084a2e4407e83051702221a053c5c3078220fc134833f124a2e6457180ab083a17d45c880fd0b561294182407180e221ec03883fd10f1028e16680a2814b0f044e68855112901fe03f8b7881470d8c04b809d85a626fc3d2809981de30b204bc2cd0091023e047888280830b2c3e0877b0082261a049c2dd0082212a00cc0bb01860062047c4131175021e1fe881280ff0b4c3a689bf0f4a0106077804100fb112403dc3d701fa02ec182407188261004455406d809200240128934805b00b440c816700da00b440c879d0bee0b2416587fd03721efa036c02d130501ae00188a680a702fc50a404b864a0f5a016c02d0096014c004803101360daa029c0530062029440d8619088e018e0738a9e80a716d42dc8657102e07b4400404b805a0124004802500620b3404d88a88093000c40740438ace213437686e90d261cdc0e08a2b0c2900fe1e085c1175a14a4028402d8f060afc3c38009004a1e4c16482cb0f021df4077801d8176030c3874003805a000c00e8166800700042078001155e206401285b50cae000c0008bad081a23fa00ec001081e0072017c5c7039a0a6a00ec001003a002400185f1005e00fa00ec02f0006000407683cf0506009440c87bf003a25f422787770be203bc021804b0e1a019c0248251049e022c342804f821604a2025c77704e204345cb82bb0466080c34282f50252050c0348be9151501263bb819f00ce028c10d822303fe157434281d91515010e22787770be21ac4021816300ca0944094810d055a031c0148a50803b000c141802f004a1efc227800110321ddc00e85f10bee1f7c12482c90ffa2cd44d9840d1102012417e869f00fe1a0c22d896110661ac409c8163092101260128003050600bc3df844f0be2000440c801d0fbe0b243fe8b35117e09243ba886b112e057c0798a16803b00bc00185f100020074004803f90321e941c18aae803b0b7c16c802f000617c400080ed0506009440c87bf1066072c1348b97056a0adc00e803f12fa010e1348c5d0be22e5c3bb86b101de294c128870d11fa14e201fc8bf05be20cc44b886b0eee1dd440c82d90fbe0a9c12489b30a0a021c0d686b5046228fc0e8808b04ba097c00d808d167d00be000840f00062a9c0128009005e0b3c4098619007d00ce29e817d095900be2048000805b103c000401d8be2113c62e80af16262a2a001c9a9005a002440d82d30f4a0b443f180ef003a195c2da88170e9a16e440085af1032000c47f88090676))) (q (q (ReplayFast.packedGroup 6 0x81403140478782020c2d54007800e011a03dc00700f5042e0038b808213001c4294105800e0c2a081c00706e104060038372818b001c1b340ad800e1c4a051c00711d9022e003808a8137001c03e870f06ce0dc41b9809b0062028c056407d8016000c39180ed00fa21b2051c4750356028a03ec007061201f4062409b8b5e002a019c4cd0065011e04d804681f70544023402f805e011a064c0c9008d03e626c804681eb133457640f383d2011a078c9d3008d03ae4ad804681cf060c02340e583c2011a071c5bb008d036e482804681af13a402340d39632011a068c94f008d033e4b88046819b0cec02340c78952011a052c1cd008d020e2e280468103146402340798a3e011a01ec5c7008d00ee28b80468073129c02340378942011a008c4cd0681001e003800a801f14042be4007814a031c0088007001e00dc3ac841701021cfa01bc079006e1dbc06b8038806f111c01e8037063e232c1a783c3075e2c4c1bb4039807601e438b86df0022001c007803910e20044003800f010302fc06686f28073111c01e8039078224945c889710b2e0c340238499045901e606785b30022001c007803110d900ee03c80830102033c2d985cd01a224f401e803b01a6035c3ac84fd0a0e0ffc3b9876f0ece17145d140d789da00f401b8353063e14043b740d189da00ec01c83f508161d9c3ac89bb09ee011a067c083010201e401e803901a2033c00189251279033e008800f000e033c00540d5817e1bca069ca550e8d03463a885c30b921ddc008800f000e033e06686f3018e02fc43840cd85961d32063c011000e003c056c0030e4501b60368786808f02b43de8003114a205c16482bf0ff6011c42440af80120a0a056c2cb102d011e06180bb008d02a6213813c814f0f2406d83ea814b24e43a640a386ee005c0068015060a0c241eb409f8d5a1b1204ec5f30b55007600e8782813712844a788cb1276066c46c401d85920b2c15f87810efa1e1c077801d007d00162e58004812f00245ef40938a0a1b8448782810b99023e2a581e6811b07140e940898be217bc08c408784c20b6c2de407f82ae201c302406d90062074421806d0b7901c6167807680db096412d881c80d72ccc2f0889a80c7070c0bf405f8be601c202cc5f31879011e07786f680871c5448b8b32807f000c3c980250f6a00fc3f9880f1242010607789e6807f000c01ac2c9101d00b640b833b1021009600182728047002c2d7803105061e4a005c0050016206416587bf05921ff40518166803300144c1400b80d60016023802d01da002c2938019000a2dd401180251482114422084550c02271c3b44025808e006401680ed001600141468023007e2f1c19d83350b8217dc1e0883f004a00d415f82cb1096010402187ba808317dc2e083c1107e01043de804388aa016403d404185be010a01ac02d008e03b400580190b8200141468023007e2f1c19a833b004a17dc1e0883f057e212c16587a700b20f3c3d3839f00f50096405874b100a205c40a880110260b7c0aa856709de213406f86e90d3a1bf439b814917a22e3c1d285490aed008e00c80470016008c29380ac8047002c00c80050b820f0441f8035059a0b2c3e0805f00f900160058019008e149c0368003175a001200cc0470046010404385f7001600b400c83fd14ea009440840198bee204c1ea82bf003100d603f881a804b0b2422a87f5006a009402fc05902cd00d622a85a10786055c11b8608804b030c03d800f0df5006642580590031008e01680ed01120094604400b808e00b40768093012e02740058bc7066a0cec01187d90f8e0b7c01a82a516e100d60aa87dd0f961d143e887db18fa213406f86e90d3a1bf439b814917a22e3c1d285491349008e023809d005a03b4049809700162f1c19d83350046026c1528b71183e0d1c5c88455006a2b34425403582aa00d416f80a6806b31f4194824911f61a7435086a30d4a1a2c48b80df0cea1af44338771106222f45a88035043e023402281531382018c470805f0a821fec0c081a28017025c04e83c1008e008c2e08093011e027c3e2800b0a42310c52080a908a2110430085ff175e0294595400b808e00b4076800b02cd023e0478ac8813f025c04e83c10b82011c0498023005a03b404f85211886290405484510882115430085ff175e1da4052c89910a9027e0168093008e008c04e809707821704076809f019a002c42585eb049223ec34e89170149002e1e0883f04d224440058455113a30a403d853301de157a005c5f1015e12b4009800b018902be13483750a7a063204fc2d905ba212c2f88269122200cc15a409d808e00b407680af054a2b240238023012e00b407680af0126027c1e78341013a03442fb82df00ae315c4008831031e0b2c1cf8c29049215040f340af819e2cbc0168023008e025c06387c50e8e03b416482cb0f861e8422a85c30a36176c05780ef18520a1406a807a819f025c02380c71546146c01180cf095e0c7c4bd86010bfa155c2ac88cb0786069416484e0819f00b406780d307fa22b2069c0cf005a0ff428280cf008e008c04b80d3005a092447d86a10cea1a7c36f8683018e03b455a881114ea212c0c78a0908aa02bc61481ad17c203562d281d4819f025c2e18047018e146c2ed8093004600b4076876b1026033c22a82bf1096) (ReplayFast.packedGroup 6 0x18e01b80291669016608b805880c302a4094405f89ee245c34585670b6601bc2c680df04fe242430a405b8106016a020c9bf00061fcc02f87e3059612bc03587e70be21e8c22a81b300820f0c46587ec80bf1fcc03087e500161fe41f787150d1601d402f855f00821fb43f1825905961e8c44e80bf0fea2ea43c0405f80be1f0c03087e500161fe41f7871f0d1225a43f1405f80d61f9c3f182cb0f46017c2d4826f00c9017e03087e500161fe41f7871f00d61f9c03d80750fc60b2c3d182590a66180438b86df0d121c54345850114ca017c16c813b00c624441e087f50b7a02fc3c0406380d61f9c030859b05ea2f84032818100c501d6005807b00d61f9c2e58075185101ee03587e716fe044c3d1406b855226b2020c00b082e01043c0405b8782016a030c08d00061fcc3c0806b0016105420187f50782172403d806101ce309c00883e880f7002c20a80d3146d0186047800b011a1e0420187f50b92000c3f983c100d61f8c16687ff00c201ec516408f811a000c3f9800b0f02100c3fa83c1082e1fb420a87e300922612046c091146d01ae4c687e280cb115403d405b819a033c02d88f6807300e404e405b8282047a02ac4411395004607e8858800303b401f8011053a030405c8703000203740468041817e28da000c011018202e438181c504d601940008815053a0154083870b052203c407d80410b3202340bf87e3030209140474011804a016c40483ff00150006005802501da0004407801107fe2022032c025000a0fec40c405580aa04740834025804a0192025c13b00d5009614e85c901c2259c058802501260b34058804b053a17240708967016e02f404d898081270f8c3d2406580ca1edc048c0ed011702fc01f406585962042015c02b0215004602d80b102f600440324085810a100c3be40858f4a163c04287a109061c5c36f83fb0b96022c3da812101720b243d18a4700f230a404087bb0a8203f41eb850101aa0c344fb80e2811703b4000408589061c7c344808512d21eea042c0ed010a00043da408589061c7c34483fb0b1e00dc01186090ab21e8c0c48960804f009c0944079928e14ac03ac24b004501ce35e88dd097e027c2bf406581ca0364079405980f2022a00fc5010d6e024c38f87170e0219ec36f854b0316090c0f284bf0afe024400f8345013d010609a80728063043c62e8a6d00372c4407780751052203c49a85f100821e4c00d8059057607fc042803100ce049c03280690e46022c3ab814317d102162f888290f26006c07b403183b20214094401b8be203bc16c885704e20aac0ab87230036019c23e88a307de1c5438f868b11b607040dd814900621f540cf89e104361d2405681d8810b115c3a4407596220bc413482ef00b2022c40785cb126a01942f8807f02ae0064125807903b101ce119808a80df0444563406b884e047a021c45b0077020c1e08124800f001c4964031800e18a2009c5ed0be225441118221010a08a41058013006100de01b85f1016900de2f785ed0b3e0c9401b85f100760afc4d6895101760f6a01dc5ed0bde0c942f8880305821f8c0ce8c2d13dd00de26485570033005400b800d0135003e21183a0800f028400c85af000e2244007889b0a8e140408d4007801e226c00383970732202c035804310e600dc01d831f098615042f0860f0e6a1c9c2fd8415086a1e3c05f87b0800f202c007889b06be0d741ac807500e601bc002806b0086225c439812d0156143c28087d116ba001c06880d303422bc416a87ee81570e641c980ab025504b603588730086003c44d835f06ba0d6403a807300de15042a38b5d007600dc4d3412b800a225c00485cc824b03341f240198032003e4058003001d020610681f8800f020400341218046203208fc47508e102be24880ae823b0594057411782b602ba07dc15d015d039e23580ae81a71124057407982c602ba014c44f015d008e22380ae801f221403588730086003c4488037007601e4014400f800a225c01187d107320e4c00485090b9a1c7435e8249001d01e62a889a68053008c3e8806b10e6001444b8043006e034c06889a700f206042ac85ef078600a40d3850f022a235c41240d38aae034a03cc017002a003434d402380f20014011889681571c642bb4079808601ac4398079000a225c07d878f081e100c4428889088e020c06683c1124a03f408b80ab01ce1a6a07dc0ed007e02fc16587b0811316842f685ef009101ae00288970a1a0224057806b0fa2010c00485cd0e3a1af424e8b3d0a8209143f7840b110a03ec44885471136111c61482bf107903ee0d080fa80d700240028897082e1e3c289804308220ffc20580af1112221404183c10b9a1c5448b806b017e111c3d880b901fa1a6c07c82c71079046e1cb8399072617845be40438086002a044c475011102860018884808702842c48009008624fa050c00909ee02844728715127d02861ca8399099d0226011800a8063022404580a10251008e0118415015d008e16680090062172c3cf8023057e1e1c2f882cb03261df208cc251049e022a08bc083019a0142057c813059a02ba04fc37b062a027c1d640db80f2036a057c0af1025029e06680a6809306ac0244115818e00f413585aa815f02bc00288bb0c420afc4228b7f07a90446530893e815f02bc450406384de)) (q (ReplayFast.packedGroup 6 0x241678009001e2e3420882cb1012003400a8005002e00040088006801f003c006400180c6000200bc065000100560488000802702dc0004011815a0002002c31f0003009c00880010bee0012008c001001f0b4c0264005803a0014037400781721c0a000c001000a206a000c001000d0036008801c800f009c0038009800a013403a40078016009c2e582cf000e092c0118b010be200d400481230031001e0188b008003003400280070016009c04480230b5e205428085cd0e2a1c5c34586df000230a401a80090a8200641e18055002a0c3408484b9097e125c2c88499030200a4023880110220b7c13e85bd035a007405c8703013205fa000c00b0b5e14042e6871d0d7a1c5c36f8715122e0d0c1e78245003e152c13d80170afe1f142b083a300021a9c0a28095015e116c3098589097212ec010809e80030b6416f880104d20004052802f056e035c059400794e2009c01f800b0112008c2d785010b9a1c5438f868b122e236c0078005100a1d2c401881105ba004c59482e70666116c2318467007200740a48087000e20041bc803500320f0c5f48015022a1c0a007c03700262ca4021400d801600ac005803d007e001458280270be20f641e0800d008209a401285c901c2240c488803301ea012c15d400d8182016c01d800d01060424016800e8083002c002880105be250c02f8714807f001440a403d804e00e64cc8037800a200a01ac5ed013a0122018c5f10012268c5e4809d003100ae20a801c805300f40354011800a004200bc50107cd004e014800a801b020c053400988a2033a002c2c90596001400b8035004e00242f880cb006e02c401c40098016172c00b82cb000a00d4013845505920afc0fd824b005600c44238501012e1c7c38b86890dbe00242f785fd001a01a42d0845517c20f5c05d818106fe024c00980cd022e018405740098592002c00b80350b96009c165800500560afc42380970e2e1b7c38f86890e2a245c3458501006211540fd824b001202c400683c30176030c03e8be1015601040c784970b121264597811501b6015c0364037815202ec0618102806b03b4165808b000900c62f6809d1202009a00bc2cb000a255416682c90152017400b40298b5e2a5a013c003003703fc01a880f004e2c3c42088a9008a00dc3ea8029101e01cc00d80690192031c0668059009d006e58788411152203c00d8031015200dc3ea80a30032027401f4031961e2104018800a8037002c02288a90b5e2c3c42085f100520e2c28085cd0e3e236c407801b015209a413880b10c1220a4028809d05be019c3a482fd028a0762022c8a9161e21042f8800b0b960114407824b059201fa022c2730009009e1658004803722a45878841006e1f54005804500e608f403880c90e92043c00d80310566042403d8059004d01ce2f8808d011e026c13882cb000a043415d807b0142016409440718be20274304404591520b2c090403f8be2107c15d813b0596033400280bd021a026a01bc80f0016172c03880370b5e173438f82cb000a228c0c7867b0e3a00fc4548b0f108217c412482c9082e285c5a8807f008a092c09082b900e501c600588a90b96203c1658005059200aa035c26912d9018e191806a80a30314080810300321c42026c0bf000900e604e800c805700ac1258062800b01443dd804d000a1efc038803909e21c7435e825280e3001424187be809b1e9416687a5000a1efc24187c1129201342f880030f6a1c5c36f80050f7e01443dd8039093213c4125804080a31e9403b80d2807301c402887bb0f4a00143df84830e3e1a2401c82bf0f52021438b86df00061ed44e287c10102140413b82570b2203ac25d83650571014606987a4807300e400287bf0f4a0afc3d482cd0f8201e428087ba80731e942c787a5007216a406880030f6a001415f87a904e21bcc026824b024203f2026c00313460144026403981aa1e8404280050f7e1e9424187170dbe000c3da80b50f76163c4a880810072244410384971852150425c830d07ad021601e8084816b1e9405a858e81ab1e940ed87cd01a70afc3d4853700f3000c3da800500f103463d282c90f4a0afc3d480030f6a163c2f8808101a2045404240d180061ed404080f8810b1e9c00287bf010602143db4017800622a2006c01700190056190802307ad003600a800d00fb01f43874051813a2bda020c0510081018e0318040819f052c020401b8036010203cc0790081004e0098040819b046402040c994020102063c0e9008101fe03f8040817b15bc02040b78a56010205ac0c9008102c60ab80408103020402040ad833a0102055c32f008102a6077804081471d5c02040a18422010204ec5550081019e033804081330804020406980d20102049c223008102462ac8040811f067c020408d83320102015c02b008101ee0ff804080eb00443c140658182028a028c0230092052c2a08555003212e418680548093008c30440378a1e002a016c0c7020900ae01b8944802303b40028819082a100c20784171022203c404806f0046290440a80750d6e1c54472802b00220cd4426802c8057001440c85c90106200416f805e8023008c5c8808907820f94492805101ce0044015804912660192037c06f135101d60028501103101be55587a5137e001440c840f0132203a035c8df0081) (ReplayFast.packedGroup 0 0x1801b000a003402682cf0002008c0098b00800b014c00640018016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h32 h44 h56 h58 h63 h74 h90 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4017 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1054,(R u44 Z2232 44),Z3198⟩,⟨⟨(R u71 Z327 71),Z4111,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1366 u28 28),(R Z2459 u64 64),Z3563⟩,⟨(R u74 Z583 74),(R u37 (R u1 Z1672 1) 37),(R u56 Z2658 56),Z3828⟩,⟨Z864,(R u101 Z1933 101),(R u57 Z2919 57),Z3941⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4037,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1127 u94 94),(R u101 Z2311 101),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R u71 Z368 71),Z4133,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1430,(R u121 Z2516 121),Z3616⟩,⟨(R u74 Z679 74),Z1753,Z2687,Z3866⟩,⟨Z903,(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121),Z3960⟩⟩,⟨⟨⟨Z153,Z4056,Z153,Z153⟩,(R u32 Z1193 32),Z2361,Z3390⟩,⟨⟨(R u74 Z481 74),Z4156,(R u74 Z481 74),(R u74 Z481 74)⟩,(R u32 (R u30 Z1502 30) 32),Z2577,Z3689⟩,⟨(R u71 Z749 71),Z1817,Z2753,Z3897⟩,⟨Z943,(R u121 Z2093 121),(R u121 Z3028 121),Z3978⟩⟩,⟨⟨⟨Z258,Z4090,Z258,Z258⟩,(R u57 Z1248 57),(R u63 Z2392 63),Z3471⟩,⟨Z529,(R u63 (R u32 Z1562 32) 63),Z2641,Z3778⟩,⟨Z797,(R u37 Z1882 37),Z2806,Z3921⟩,⟨(R Z992 u28 28),Z2211,(R u63 (R u57 Z3106 57) 63),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4022 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1072 u69 69),(R u44 Z2236 44),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u71 Z332 71),Z4116,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1375,Z2471,Z3570⟩,⟨(R Z623 u5 5),(R u101 (R u65 Z1703 65) 101),Z2662,Z3832⟩,⟨Z875,(R u101 Z1938 101),(R u57 Z2923 57),Z3946⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4041,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u71 Z1158 71),(R u101 Z2320 101),Z3322⟩,⟨⟨(R Z410 u10 10),Z4138,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1447,(R u121 Z2529 121),Z3620⟩,⟨(R Z702 u94 94),Z1758,(R Z2696 u120 120),Z3875⟩,⟨(R Z912 u90 90),(R u56 Z2030 56),(R u121 Z2944 121),Z3964⟩⟩,⟨⟨⟨Z163,Z4060,Z163,Z163⟩,(R u56 (R u32 Z1200 32) 56),Z2368,Z3424⟩,⟨(R (R u74 Z491 74) u90 90),(R u32 (R u30 Z1511 30) 32),(R Z2592 u122 122),Z3696⟩,⟨(R u32 Z764 32),Z1850,(R u56 Z2765 56),Z3902⟩,⟨Z948,(R u121 Z2106 121),(R u121 Z3041 121),Z3983⟩⟩,⟨⟨⟨Z293,Z4094,Z293,Z293⟩,(R u121 Z1274 121),Z2404,Z3500⟩,⟨Z541,(R u63 Z1569 63),Z2645,Z3787⟩,⟨(R Z808 u96 96),(R u101 Z1891 101),(R u63 (R u56 Z2815 56) 63),Z3925⟩,⟨Z999,(R Z2219 u108 108),(R u63 (R u57 Z3117 57) 63),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4026 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1108,(R u44 Z2240 44),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4120,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1388,(R Z2483 u108 108),Z3577⟩,⟨Z637,Z1729,(R u56 Z2666 56),Z3841⟩,⟨Z880,Z1958,(R u57 Z2927 57),Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4045,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1167 71),Z2341,Z3335⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4144,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1489,Z2547,Z3645⟩,⟨(R u7 Z723 7),Z1762,(R u101 Z2729 101),Z3880⟩,⟨Z919,Z2052,(R u57 Z3001 57),Z3969⟩⟩,⟨⟨⟨Z182,Z4082,Z182,Z182⟩,Z1220,Z2372,Z3433⟩,⟨Z503,(R u32 (R u30 Z1515 30) 32),Z2616,Z3742⟩,⟨(R u32 Z775 32),Z1867,Z2784,Z3906⟩,⟨Z958,(R u44 Z2128 44),Z3085,Z3988⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4100,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u121 Z1280 121),(R Z2432 u127 127),Z3508⟩,⟨(R u44 Z553 44),Z1591,Z2649,Z3803⟩,⟨(R u1 Z823 1),(R u101 Z1898 101),(R (R Z2856 u120 120) u127 127),Z3929⟩,⟨Z1017,(R u44 Z2224 44),(R u121 Z3138 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4031 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1121,Z2276,Z3302⟩,⟨⟨(R u71 Z363 71),Z4127,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1392,(R u57 Z2490 57),Z3604⟩,⟨(R Z651 u69 69),Z1749,Z2677,Z3860⟩,⟨Z891,(R u37 (R u7 Z1974 7) 37),(R u121 Z2936 121),Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1174 71),Z2347,Z3384⟩,⟨⟨(R u74 Z470 74),Z4150,(R u74 Z470 74),(R u74 Z470 74)⟩,(R Z1497 u94 94),(R Z2562 u58 58),Z3663⟩,⟨(R u71 Z742 71),Z1787,(R u101 Z2740 101),Z3884⟩,⟨Z926,Z2064,(R u63 (R u57 Z3012 57) 63),Z3973⟩⟩,⟨⟨⟨Z186,Z4086,Z186,Z186⟩,(R u57 Z1239 57),Z2376,Z3443⟩,⟨Z522,Z1553,Z2626,Z3762⟩,⟨Z780,(R u37 Z1873 37),Z2797,Z3916⟩,⟨Z969,Z2170,(R (R Z3101 u108 108) u122 122),Z3992⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4106,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1341,(R u44 Z2442 44),Z3514⟩,⟨(R u74 Z574 74),(R u32 (R u30 Z1609 30) 32),(R u56 Z2653 56),Z3816⟩,⟨(R u65 Z849 65),Z1905,(R (R u56 Z2881 56) u64 64),Z3935⟩,⟨Z1021,(R u44 Z2228 44),(R u30 Z3178 30),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4018 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1058,(R u44 Z2233 44),(R Z3205 u122 122)⟩,⟨⟨(R u71 Z328 71),Z4112,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1369,Z2463,Z3564⟩,⟨(R u74 Z584 74),(R u37 (R u1 Z1678 1) 37),(R u56 Z2659 56),Z3829⟩,⟨Z866,(R u101 Z1934 101),(R u57 Z2920 57),(R Z3942 u90 90)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4038,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1128 u94 94),(R u101 Z2313 101),Z3318⟩,⟨⟨(R u71 Z369 71),Z4134,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1440,(R u121 Z2519 121),Z3617⟩,⟨(R u74 Z683 74),Z1754,Z2688,Z3868⟩,⟨Z906,Z2011,(R u121 Z2941 121),Z3961⟩⟩,⟨⟨⟨Z155,Z4057,Z155,Z155⟩,(R u56 Z1195 56),Z2362,Z3395⟩,⟨⟨(R u74 Z484 74),Z4159,(R u74 Z484 74),(R u74 Z484 74)⟩,(R u32 (R u30 Z1503 30) 32),(R Z2588 u122 122),Z3690⟩,⟨(R u71 Z751 71),Z1818,(R u56 Z2754 56),Z3898⟩,⟨Z944,(R u121 Z2096 121),(R u121 Z3029 121),Z3980⟩⟩,⟨⟨⟨Z262,Z4091,Z262,Z262⟩,(R u57 Z1250 57),(R u63 Z2394 63),Z3472⟩,⟨Z535,(R u63 (R u32 Z1563 32) 63),Z2642,Z3780⟩,⟨Z799,(R u37 (R Z1888 u5 5) 37),(R u56 Z2807 56),Z3922⟩,⟨(R Z995 u28 28),Z2214,(R u57 Z3110 57),(R Z3999 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4023 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1075 u69 69),(R u44 Z2237 44),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4117,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1384,Z2475,Z3572⟩,⟨Z628,(R u101 (R u65 Z1704 65) 101),Z2663,Z3833⟩,⟨Z877,(R u101 Z1939 101),(R u57 Z2924 57),Z3947⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4042,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u71 Z1161 71),Z2325,Z3327⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4140,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1484,(R u121 Z2532 121),Z3632⟩,⟨(R u7 Z710 7),Z1759,(R Z2699 u120 120),Z3876⟩,⟨(R Z916 u90 90),(R u56 Z2031 56),(R (R u121 Z2945 121) u122 122),Z3966⟩⟩,⟨⟨⟨Z179,Z4062,Z179,Z179⟩,(R u56 Z1201 56),Z2369,Z3425⟩,⟨Z493,(R u32 (R u30 Z1512 30) 32),(R Z2593 u122 122),Z3707⟩,⟨(R u32 Z768 32),Z1854,(R u56 Z2766 56),(R Z3903 u90 90)⟩,⟨Z950,(R u121 Z2109 121),Z3052,Z3985⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4097,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1276 121),Z2409,Z3501⟩,⟨Z545,(R u63 Z1571 63),Z2646,Z3789⟩,⟨(R Z809 u96 96),(R u101 Z1892 101),(R u63 Z2817 63),Z3926⟩,⟨Z1001,(R Z2220 u108 108),(R u63 (R u57 Z3118 57) 63),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4027 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1109,(R u44 Z2241 44),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4121,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1389,Z2485,Z3579⟩,⟨Z641,Z1732,Z2667,Z3854⟩,⟨Z882,(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57),Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4047,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1169 71),Z2344,Z3339⟩,⟨⟨(R u65 Z424 65),Z4145,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1494 u94 94),Z2548,Z3649⟩,⟨Z728,Z1763,(R u101 Z2732 101),Z3881⟩,⟨Z921,Z2055,(R u57 Z3003 57),Z3970⟩⟩,⟨⟨⟨Z183,Z4083,Z183,Z183⟩,(R (R Z1232 u96 96) u120 120),Z2373,Z3436⟩,⟨Z509,(R u32 (R u30 Z1516 30) 32),Z2618,Z3752⟩,⟨Z776,(R Z1868 u108 108),Z2786,Z3907⟩,⟨Z961,(R (R Z2142 u10 10) u58 58),Z3096,Z3989⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4103,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1282 u90 90),(R Z2434 u127 127),Z3509⟩,⟨(R u44 Z564 44),(R (R Z1603 u96 96) u127 127),Z2650,Z3806⟩,⟨(R u65 Z840 65),(R u101 Z1899 101),(R (R Z2857 u120 120) u127 127),Z3930⟩,⟨Z1018,(R u44 Z2225 44),(R u121 Z3149 121),Z4008⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4032 u90 90),Z35,Z35⟩,(R Z1123 u94 94),(R u37 Z2278 37),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨(R u71 Z365 71),Z4128,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1393,(R u57 Z2493 57),Z3613⟩,⟨Z652,Z1750,Z2681,Z3861⟩,⟨Z894,(R u101 (R u71 Z1988 71) 101),(R u121 Z2937 121),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4053,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1175 71),Z2353,Z3385⟩,⟨⟨(R u74 Z473 74),Z4151,(R u74 Z473 74),(R u74 Z473 74)⟩,(R Z1498 u94 94),(R Z2563 u58 58),Z3665⟩,⟨(R u71 Z745 71),Z1799,(R u101 Z2742 101),Z3886⟩,⟨Z935,(R u57 Z2067 57),(R u57 Z3014 57),Z3974⟩⟩,⟨⟨⟨Z187,Z4087,Z187,Z187⟩,(R u57 Z1242 57),Z2382,Z3460⟩,⟨Z523,(R u32 Z1554 32),Z2630,Z3763⟩,⟨Z788,(R u37 Z1875 37),Z2798,Z3918⟩,⟨Z970,(R u44 Z2172 44),(R (R Z3102 u108 108) u122 122),Z3993⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4107,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1362 u28 28),Z2444,Z3515⟩,⟨(R u74 Z575 74),(R u32 (R u30 Z1620 30) 32),(R u56 Z2654 56),Z3823⟩,⟨(R u65 Z853 65),(R u37 Z1906 37),(R (R u56 Z2883 56) u64 64),Z3936⟩,⟨Z1022,(R u44 Z2229 44),(R (R Z3179 u58 58) u64 64),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4020 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1060,(R u44 Z2234 44),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u71 Z330 71),Z4114,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1372,Z2464,Z3566⟩,⟨(R u74 Z586 74),(R u101 (R u65 Z1692 65) 101),(R u56 Z2660 56),Z3830⟩,⟨Z868,(R u101 Z1936 101),(R u57 Z2921 57),Z3943⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4039,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R u101 Z2316 101),Z3319⟩,⟨⟨(R u71 Z370 71),Z4135,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1441 u90 90) u96 96),(R u121 Z2523 121),Z3618⟩,⟨(R u74 Z685 74),Z1755,Z2689,Z3873⟩,⟨Z909,(R u56 Z2025 56),(R u121 Z2942 121),(R Z3962 u90 90)⟩⟩,⟨⟨⟨Z158,Z4058,Z158,Z158⟩,(R u56 (R u32 Z1197 32) 56),Z2365,Z3397⟩,⟨⟨(R (R u74 Z487 74) u90 90),Z4160,(R (R u74 Z487 74) u90 90),(R (R u74 Z487 74) u90 90)⟩,(R u32 (R u30 Z1504 30) 32),(R Z2589 u122 122),Z3691⟩,⟨Z758,Z1831,(R u56 Z2755 56),Z3899⟩,⟨Z945,(R u121 Z2100 121),(R u121 Z3039 121),(R Z3981 u90 90)⟩⟩,⟨⟨⟨Z287,Z4092,Z287,Z287⟩,(R u57 Z1251 57),(R u63 Z2398 63),Z3475⟩,⟨Z538,(R u63 Z1566 63),Z2643,Z3783⟩,⟨Z802,(R u101 Z1889 101),(R u63 (R u56 Z2808 56) 63),Z3923⟩,⟨(R Z996 u28 28),(R Z2217 u108 108),(R u57 Z3111 57),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4024 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u44 Z2238 44),(R u63 Z3225 63)⟩,⟨⟨Z334,Z4118,Z334,Z334⟩,Z1386,Z2481,Z3574⟩,⟨Z631,Z1712,(R u56 Z2664 56),Z3835⟩,⟨Z878,(R u101 Z1940 101),(R u57 Z2925 57),Z3948⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1163 71),Z2329,Z3328⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4141,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1487,Z2537,Z3635⟩,⟨(R u7 Z713 7),Z1760,Z2700,Z3877⟩,⟨Z917,Z2033,Z2999,Z3967⟩⟩,⟨⟨⟨Z180,Z4063,Z180,Z180⟩,(R u56 (R u32 Z1202 32) 56),Z2370,Z3427⟩,⟨Z496,(R u32 (R u30 Z1513 30) 32),Z2594,Z3708⟩,⟨(R u32 Z772 32),(R Z1865 u108 108),(R u56 Z2767 56),(R Z3904 u90 90)⟩,⟨Z952,Z2112,(R (R (R Z3074 u28 28) u58 58) u64 64),Z3986⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4098,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 Z1277 121),Z2415,Z3505⟩,⟨Z546,(R u63 Z1572 63),Z2647,Z3792⟩,⟨Z811,(R u101 Z1895 101),(R u63 Z2824 63),Z3927⟩,⟨Z1004,(R Z2221 u108 108),(R u121 Z3136 121),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4028 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1112,(R u44 Z2242 44),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4123,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1390,(R Z2487 u108 108),Z3599⟩,⟨Z644,Z1734,Z2675,Z3858⟩,⟨Z884,(R u37 (R u7 Z1971 7) 37),(R (R u57 Z2929 57) u58 58),Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4048,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1171 71),Z2345,Z3353⟩,⟨⟨(R u65 Z431 65),Z4147,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1495 u94 94),Z2551,Z3651⟩,⟨(R u71 Z739 71),Z1765,(R u101 Z2736 101),Z3882⟩,⟨Z922,(R Z2058 u120 120),(R u63 (R u57 Z3010 57) 63),Z3971⟩⟩,⟨⟨⟨Z184,Z4084,Z184,Z184⟩,(R (R Z1233 u96 96) u120 120),Z2374,Z3437⟩,⟨Z512,(R u30 Z1520 30),Z2619,Z3756⟩,⟨(R u32 Z777 32),(R Z1869 u108 108),Z2788,Z3908⟩,⟨Z964,(R u74 Z2152 74),(R (R Z3099 u108 108) u122 122),Z3990⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4104,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u30 Z1293 30),Z2435,Z3510⟩,⟨(R (R Z567 u10 10) u28 28),(R (R Z1604 u96 96) u127 127),Z2651,Z3810⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),(R u56 Z2863 56),Z3933⟩,⟨Z1019,(R u44 Z2226 44),(R u121 Z3150 121),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1124 u94 94),(R u101 Z2304 101),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u71 Z366 71),Z4129,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1428,(R u57 Z2497 57),Z3614⟩,⟨(R u30 Z662 30),Z1751,Z2682,Z3862⟩,⟨Z897,(R u101 (R u71 Z1997 71) 101),(R u121 Z2938 121),Z3957⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4054,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1182,Z2358,Z3386⟩,⟨⟨(R u74 Z477 74),Z4153,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1499,(R Z2565 u58 58),Z3668⟩,⟨(R u71 Z746 71),Z1813,(R u101 Z2745 101),Z3895⟩,⟨Z938,(R u57 Z2070 57),(R u57 Z3015 57),Z3975⟩⟩,⟨⟨⟨Z188,Z4088,Z188,Z188⟩,(R u57 Z1244 57),(R u63 Z2385 63),Z3469⟩,⟨Z525,(R u63 (R u32 Z1557 32) 63),Z2633,Z3775⟩,⟨Z791,(R u37 Z1879 37),Z2799,Z3919⟩,⟨Z971,(R u44 Z2175 44),(R (R Z3104 u108 108) u122 122),Z3994⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4108,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1363 u28 28),Z2450,Z3519⟩,⟨Z578,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2655,Z3826⟩,⟨(R u65 Z856 65),(R u37 Z1908 37),(R (R u56 Z2884 56) u64 64),Z3939⟩,⟨(R Z1044 u5 5),(R u44 Z2230 44),Z3186,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4021 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1067,(R u44 Z2235 44),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u71 Z331 71),Z4115,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1373,Z2469,Z3568⟩,⟨(R Z597 u108 108),(R u101 (R u65 Z1698 65) 101),Z2661,Z3831⟩,⟨Z873,(R u101 Z1937 101),(R u57 Z2922 57),Z3944⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4040,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u7 Z1148 7),(R u101 Z2317 101),Z3321⟩,⟨⟨Z386,Z4137,Z386,Z386⟩,(R (R Z1446 u90 90) u96 96),(R u121 Z2525 121),Z3619⟩,⟨(R u74 Z696 74),Z1757,Z2693,Z3874⟩,⟨(R Z911 u90 90),(R u56 Z2028 56),(R u121 Z2943 121),Z3963⟩⟩,⟨⟨⟨Z161,Z4059,Z161,Z161⟩,(R u32 Z1199 32),Z2367,Z3410⟩,⟨⟨(R (R u74 Z490 74) u90 90),Z4165,(R (R u74 Z490 74) u90 90),(R (R u74 Z490 74) u90 90)⟩,(R u30 Z1506 30),(R Z2591 u122 122),Z3692⟩,⟨(R u32 Z761 32),Z1847,(R u56 Z2764 56),Z3900⟩,⟨Z947,(R u121 Z2102 121),(R u121 Z3040 121),Z3982⟩⟩,⟨⟨⟨Z290,Z4093,Z290,Z290⟩,(R u57 Z1254 57),(R u63 Z2401 63),Z3489⟩,⟨Z540,(R u63 Z1568 63),Z2644,Z3784⟩,⟨(R Z805 u96 96),(R u101 Z1890 101),(R u63 (R u56 Z2811 56) 63),Z3924⟩,⟨Z998,(R Z2218 u108 108),(R u63 (R u57 Z3116 57) 63),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4025 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u30 Z1094 30),(R u44 Z2239 44),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4119,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1387,(R Z2482 u108 108),Z3575⟩,⟨Z635,Z1726,(R u56 Z2665 56),Z3837⟩,⟨Z879,Z1957,(R u57 Z2926 57),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4044,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1165 71),Z2335,Z3333⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4142,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1488,Z2541,Z3644⟩,⟨(R u7 Z714 7),Z1761,Z2722,Z3879⟩,⟨Z918,Z2048,(R u63 (R u57 Z3000 57) 63),Z3968⟩⟩,⟨⟨⟨Z181,Z4080,Z181,Z181⟩,Z1209,Z2371,Z3430⟩,⟨Z499,(R u32 (R u30 Z1514 30) 32),Z2615,Z3710⟩,⟨(R u32 Z774 32),(R Z1866 u108 108),Z2778,Z3905⟩,⟨Z954,Z2117,Z3083,Z3987⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4099,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 Z1279 121),Z2421,Z3506⟩,⟨Z551,Z1590,(R u56 Z2648 56),Z3801⟩,⟨(R u1 Z814 1),(R u101 Z1896 101),Z2845,Z3928⟩,⟨Z1006,Z2222,(R u121 Z3137 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4029 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1115,(R u44 Z2243 44),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z360,Z4126,Z360,Z360⟩,Z1391,Z2488,Z3602⟩,⟨(R Z647 u69 69),Z1735,Z2676,Z3859⟩,⟨Z889,(R u37 (R u7 Z1973 7) 37),(R u121 Z2935 121),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4051,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1172 71),Z2346,Z3382⟩,⟨⟨(R u74 Z467 74),Z4148,(R u74 Z467 74),(R u74 Z467 74)⟩,(R Z1496 u94 94),Z2560,Z3661⟩,⟨(R u71 Z740 71),Z1773,(R u101 Z2738 101),Z3883⟩,⟨Z924,(R Z2061 u120 120),(R u63 (R u57 Z3011 57) 63),Z3972⟩⟩,⟨⟨⟨Z185,Z4085,Z185,Z185⟩,Z1235,Z2375,Z3439⟩,⟨Z515,(R u30 Z1525 30),Z2623,Z3757⟩,⟨(R u32 Z778 32),(R Z1870 u108 108),Z2796,Z3914⟩,⟨Z966,(R (R Z2164 u108 108) u122 122),(R Z3100 u122 122),Z3991⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4105,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u44 Z2440 44),Z3512⟩,⟨(R u74 Z573 74),(R u32 (R u30 Z1608 30) 32),(R u56 Z2652 56),Z3811⟩,⟨(R u65 Z847 65),(R u101 (R Z1904 u69 69) 101),(R (R u56 Z2880 56) u64 64),Z3934⟩,⟨Z1020,(R u44 Z2227 44),Z3158,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4036,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1126 u94 94),(R u101 Z2307 101),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R u71 Z367 71),Z4132,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1429,(R u57 Z2499 57),Z3615⟩,⟨(R u30 Z668 30),Z1752,Z2683,Z3864⟩,⟨Z902,(R u101 (R u71 Z1999 71) 101),(R u121 Z2939 121),Z3958⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,(R u56 (R u32 Z1191 32) 56),Z2359,Z3388⟩,⟨⟨(R u74 Z479 74),Z4155,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u32 (R u30 Z1501 30) 32),(R Z2567 u58 58),Z3670⟩,⟨(R u71 Z748 71),Z1814,Z2748,Z3896⟩,⟨Z940,(R u57 Z2074 57),(R u121 Z3027 121),Z3977⟩⟩,⟨⟨⟨Z247,Z4089,Z247,Z247⟩,(R u57 Z1245 57),(R u63 Z2388 63),Z3470⟩,⟨Z526,(R u63 (R u32 Z1560 32) 63),Z2636,Z3776⟩,⟨Z795,(R u37 Z1880 37),(R Z2802 u120 120),Z3920⟩,⟨Z973,Z2188,Z3105,Z3996⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4109,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1364 u28 28),(R u44 Z2453 44),Z3524⟩,⟨Z580,(R u37 (R u1 Z1666 1) 37),Z2656,Z3827⟩,⟨Z859,(R u101 Z1932 101),(R (R u56 Z2885 56) u64 64),Z3940⟩,⟨Z1051,(R u44 Z2231 44),Z3187,Z4015⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
