import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3178857) (lf 141839281831940) (lf 141839281831940)) (lf 29140078338053) (lf 112713432342661) (lf 16040943787)) (node (lf 3288473613) (lf 8560081976655523119240) (lf 14027399313) (lf 2056439)) (node (lf 7822230220957885309060) (lf 11215908654132681342992) (lf 16846119067) (lf 3482023)) (node (lf 8117288054694580748428) (lf 31339772813337) (lf 15772475619) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 14362935495) (lf 130307900350637)) (node (lf 1812111379) (lf 102816082649251) (lf 1744981) (lf 2023543)) (node (lf 100615985488019) (lf 3691421747) (lf 123709890977949) (lf 3490067)) (node (lf 14966595743) (lf 1126002723126591642) (lf 1062977070778040484) (lf 3342663))) (node (node (node (lf 110511187370117) (lf 125356405981236) (lf 110511187370117) (lf 110511187370117)) (lf 10847144907794660253730) (lf 13490512009) (lf 1648378493627318318)) (node (lf 46732801122323) (lf 90673421238057828838834188) (lf 12618104422856248672278) (lf 16980599019)) (node (lf 10268876937) (lf 12550824099) (lf 9298167940976408625308) (lf 3375389)) (node (lf 123708011454623) (lf 1564735) (lf 9076870068535266394310) (lf 3391829))) (node (node (node (lf 86321394720901) (lf 1884262) (lf 86321394720901) (lf 86321394720901)) (lf 57728185999399) (lf 14832771277) (lf 974965)) (node (lf 117110136283283) (lf 4228243495) (lf 123159665344712) (lf 778303)) (node (lf 120409073901723) (lf 93694038668630720082395158) (lf 6510338081) (lf 3522857)) (node (lf 11476983971) (lf 106115624206496) (lf 15638257833) (lf 3514795)))) (node (node (node (node (lf 10872832132) (lf 3211631) (lf 10872832132) (lf 10872832132)) (lf 95119098552483) (lf 117111747289221) (lf 68726792478821)) (node (lf 5436088337) (lf 1400875) (lf 5839167571) (lf 2056419)) (node (lf 47830433718291) (lf 11879702697) (lf 68725718605909) (lf 3547567)) (node (lf 990879889489035404) (lf 31339638497305) (lf 57731139264581) (lf 3359035))) (node (node (node (lf 40133315338245) (lf 3539325) (lf 40133315338245) (lf 40133315338245)) (lf 6641602578041397330052) (lf 40136939708425) (lf 15906676909)) (node (lf 10134659219) (lf 1053944579064430763) (lf 12544308438262509879316) (lf 7986798679)) (node (lf 819742003801809042) (lf 3959873587) (lf 123709890928845) (lf 3326231)) (node (lf 12819095703) (lf 33539064504349) (lf 1892455) (lf 3539273))) (node (node (node (lf 110512261243017) (lf 1490998) (lf 110512261243017) (lf 110512261243017)) (lf 127004935774371) (lf 1925325) (lf 16040960233)) (node (lf 29138736029701) (lf 130304007577771) (lf 14430036119) (lf 16846119099)) (node (lf 32437673631771) (lf 93091568025198314593337380) (lf 6510338079) (lf 3178785)) (node (lf 123705863938193) (lf 4228309039) (lf 9076870068535266164902) (lf 3539285))) (node (node (lf 112711552966797) (lf 57728186064937) (lf 13758931085) (lf 958515)) (node (lf 99516071190661) (lf 12819243183) (lf 1794139) (lf 794689)) (node (lf 981886983952621714) (lf 93696104730989123407757334) (lf 123709890896033) (lf 3440941)) (node (lf 24741763391523) (lf 106115624206496) (lf 128108474212521) (lf 3375461)))) (node (node (node (node (lf 9463472261) (lf 3424627) (lf 9463472261) (lf 9463472261)) (lf 125905692565667) (lf 1026932878649892996) (lf 68726792429613)) (node (lf 10805715081) (lf 58826892337187) (lf 5839151123) (lf 1728691)) (node (lf 47832446984211) (lf 106114751766673) (lf 53332555767837) (lf 3162383)) (node (lf 6375596059) (lf 94905178115550791936065562) (lf 107598678076773038304280612) (lf 3506491))) (node (node (node (lf 22541666230281) (lf 3441023) (lf 22541666230281) (lf 22541666230281)) (lf 30239321546787) (lf 99135754491495030974873608) (lf 139104127590605)) (node (lf 10403111059) (lf 59926672416811) (lf 14832804051) (lf 16577781943)) (node (lf 10330428900450345598996) (lf 3959840787) (lf 123709890863261) (lf 3490073)) (node (lf 18144022470681) (lf 68723570860061) (lf 108203214782563847118798886) (lf 3260747))) (node (node (node (lf 900812294652502148) (lf 1572928) (lf 900812294652502148) (lf 900812294652502148)) (lf 127005875298467) (lf 5436448837) (lf 15906709681)) (node (lf 46731190509573) (lf 1062946280693907620) (lf 14430150809) (lf 68726792364093)) (node (lf 87421711769747) (lf 93091568025198314593222676) (lf 123710025195735) (lf 3211559)) (node (lf 123708011454609) (lf 106115691405471) (lf 57731273498665) (lf 3473751))) (node (node (lf 148437157003280) (lf 89464347826474012186542088) (lf 1712209) (lf 974899)) (node (lf 117108525670533) (lf 16040452267) (lf 14967087323) (lf 3252619)) (node (lf 51129505521685) (lf 855784546461073558) (lf 7181475939) (lf 3375413)) (node (lf 55528357404707) (lf 55530505183301) (lf 7315742763) (lf 3506533)))) (node (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (lf 125905692598437) (lf 179226167279687) (lf 15906726117)) (node (lf 14027071633) (lf 10994736881380318601250) (lf 14295916691) (lf 8389566517)) (node (lf 87421443301523) (lf 12953460905) (lf 68725718491165) (lf 3293455)) (node (lf 86441664369572614550798358) (lf 855786745484361882) (lf 107598678076773038304034852) (lf 3195205))) (node (node (node (lf 9740205143287027277828) (lf 125355600674856) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 56628540153895) (lf 114912455614661) (lf 9298226494919463764140)) (node (lf 29138736029715) (lf 59926403915789) (lf 990909030104334484) (lf 1024123)) (node (lf 88520954929301) (lf 12148170899) (lf 139103053717661) (lf 3244315)) (node (lf 53328528744465) (lf 33538661785629) (lf 131407143526599) (lf 3178833))) (node (node (node (lf 24740957888517) (lf 1753174) (lf 24740957888517) (lf 24740957888517)) (lf 1035927981531652258) (lf 6241755149) (lf 1071986469257216176)) (node (lf 99516071190675) (lf 4228259887) (lf 15101239497) (lf 16980590812)) (node (lf 120407060603027) (lf 99517749035156) (lf 123160269340830) (lf 3408169)) (node (lf 87650737709102135901454371) (lf 105015911309471) (lf 15638257893) (lf 3277149))) (node (node (lf 11678236816) (lf 92919941079177) (lf 14027432137) (lf 811091)) (node (lf 7822122132367603810436) (lf 8781505959783715651750) (lf 14967070931) (lf 3350935)) (node (lf 88521223397517) (lf 1107989974220062870) (lf 13060772241828668530722) (lf 3506485)) (node (lf 55528357437477) (lf 55531042086981) (lf 15906726115) (lf 3424615))))) (node (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (lf 55528894341157) (lf 125908377215173) (lf 16846250155)) (node (lf 2214731785) (lf 1044928033423917192) (lf 15101206673) (lf 2023651)) (node (lf 1237015) (lf 106114751783085) (lf 9224371956933029675162) (lf 3490053)) (node (lf 990879889489084564) (lf 35737953558553) (lf 15504007331) (lf 3473719))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 15436677319) (lf 139104127639725)) (node (lf 1812127763) (lf 129205167055019) (lf 46734814781461) (lf 974951)) (node (lf 118208171532435) (lf 3959857203) (lf 139103053766869) (lf 3522835)) (node (lf 10671579287) (lf 9224227823600260169882) (lf 1044961022799544484) (lf 3408201))) (node (node (node (lf 110512261111941) (lf 1474612) (lf 110512261111941) (lf 110512261111941)) (lf 10847144912193109418018) (lf 8560226109437932765320) (lf 16040943847)) (node (lf 15944596496389) (lf 90673421238059478307602444) (lf 12618104419007622332438) (lf 16980599003)) (node (lf 720660063086346376) (lf 12550824083) (lf 1826911) (lf 3490077)) (node (lf 106113677893785) (lf 34638576148527) (lf 9076870068535266394278) (lf 3424597))) (node (node (node (lf 95118293082253) (lf 2064508) (lf 95118293082253) (lf 95118293082253)) (lf 57727112241161) (lf 15906513101) (lf 1007733)) (node (lf 86321931657349) (lf 7449600047) (lf 123159665344664) (lf 14093861976347205419070)) (node (lf 120409073868947) (lf 93696104730989123407855654) (lf 15101321425) (lf 3309867)) (node (lf 12013854883) (lf 12953567408) (lf 128108608430249) (lf 3228003)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 99517145063587) (lf 125907840311429) (lf 59930565189677)) (node (lf 9731940489) (lf 32438747504683) (lf 6107603027) (lf 2056403)) (node (lf 30238650343447) (lf 12953460911) (lf 68725718605853) (lf 3178761)) (node (lf 2214846487) (lf 35737953443865) (lf 59930162520101) (lf 3391803))) (node (node (node (lf 22541666164741) (lf 3359103) (lf 22541666164741) (lf 22541666164741)) (lf 8412490009117514285188) (lf 57729259970569) (lf 16980484301)) (node (lf 10403094675) (lf 1053944579064422562) (lf 12544308434414017740820) (lf 7986798647)) (node (lf 963857191877664914) (lf 3691405347) (lf 139103322218709) (lf 3375385)) (node (lf 14966579351) (lf 68723570860085) (lf 57731273482311) (lf 3162443))) (node (node (node (lf 756688309946753156) (lf 117660227125306) (lf 756688309946753156) (lf 756688309946753156)) (lf 100617059377319) (lf 1925339) (lf 16040960209)) (node (lf 46730922074117) (lf 130303739125925) (lf 9076798001593970114710) (lf 1135045110511911098)) (node (lf 32437539397651) (lf 93091568025198314593337364) (lf 6376087639) (lf 3359011)) (node (lf 123708011454621) (lf 4228309023) (lf 9076870067985174806694) (lf 3359063))) (node (node (lf 918820095555379332) (lf 89462576903014139050622984) (lf 15906611405) (lf 1007735)) (node (lf 117108257235077) (lf 16040468655) (lf 6241869851) (lf 3187075)) (node (lf 1286173) (lf 93696104730988573316399126) (lf 15101206689) (lf 3457325)) (node (lf 29139809902627) (lf 12953452704) (lf 15638012073) (lf 3391845)))) (node (node (node (node (lf 10000343173) (lf 3506547) (lf 10000343173) (lf 10000343173)) (lf 125906229436579) (lf 1026937276964839556) (lf 59930162339885)) (node (lf 11879456905) (lf 58827831877675) (lf 12470404365078758055954) (lf 1126035161941164210)) (node (lf 47832447049751) (lf 12953460909) (lf 68725987057693) (lf 3211535)) (node (lf 4228112407) (lf 94905178124557991190806554) (lf 107598382910851810972958756) (lf 3522875))) (node (node (node (lf 40133852274697) (lf 102264782405656) (lf 40133852274697) (lf 40133852274697)) (lf 56627600613411) (lf 12101532526851584983048) (lf 139104127590573)) (node (lf 7748434236364146507923) (lf 59926403964965) (lf 121510330785941) (lf 16577650871)) (node (lf 10330428896601853558792) (lf 12282405043) (lf 139103322218653) (lf 3522841)) (node (lf 18143888220177) (lf 35738221977645) (lf 108203214755541699262988326) (lf 3293515))) (node (node (node (lf 1155085) (lf 138551351017536) (lf 1155085) (lf 1155085)) (lf 127005875364007) (lf 7315529805) (lf 15906513073)) (node (lf 46732801187861) (lf 1062946280693907596) (lf 15101255881) (lf 114852565098911132447113276)) (node (lf 102815008792731) (lf 12148162724) (lf 123710025195679) (lf 3227943)) (node (lf 8264866511433774596240) (lf 106115691372719) (lf 57731273269289) (lf 3490135))) (node (node (lf 1302673) (lf 89464347826477860678582280) (lf 53331750395977) (lf 1007715)) (node (lf 117110136348821) (lf 12819226791) (lf 14832853203) (lf 3285391)) (node (lf 51129505521677) (lf 1107989974220161190) (lf 6778806307) (lf 3391797)) (node (lf 55528894275619) (lf 55531042054213) (lf 7449960491) (lf 3539301)))) (node (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 179227241021511) (lf 16980484331)) (node (lf 14027202705) (lf 102816082665643) (lf 14698602707) (lf 7852564565)) (node (lf 100615582834835) (lf 11879653521) (lf 105180088500219139439820828) (lf 3326223)) (node (lf 10805829787) (lf 1126004372998078634) (lf 130307766132901) (lf 3162439))) (node (node (node (lf 9740205152083120300036) (lf 1376296) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 56628540137507) (lf 13490512069) (lf 1957999)) (node (lf 46730922074131) (lf 90671650296583557193433100) (lf 1761367) (lf 8389615675)) (node (lf 88520954929289) (lf 12550856883) (lf 139103053652125) (lf 3277083)) (node (lf 87046201075363972919820304) (lf 68723570810925) (lf 131407143526567) (lf 3342673))) (node (node (node (lf 42333143932933) (lf 1835104) (lf 42333143932933) (lf 42333143932933)) (lf 1384489) (lf 7315496973) (lf 130857723101360)) (node (lf 117108257235091) (lf 7449485359) (lf 15101239449) (lf 139105000063196)) (node (lf 120409073885339) (lf 12148048020) (lf 122610177982622) (lf 3424553)) (node (lf 11208532131) (lf 864796144030826654) (lf 128108608659657) (lf 3244383))) (node (node (lf 1187857) (lf 128104447402149) (lf 15101206733) (lf 811059)) (node (lf 7822230220957885309074) (lf 1450033) (lf 16846151899) (lf 3391749)) (node (lf 121506572230805) (lf 9076653868811560468630) (lf 15504023779) (lf 3522869)) (node (lf 29139809902597) (lf 55531042021381) (lf 16846266603) (lf 3457383))))) (node (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (lf 55528357404677) (lf 125907571875973) (lf 9224444023324234498218)) (node (lf 3288473609) (lf 1044931881915957384) (lf 1008921229187940496) (lf 2023635)) (node (lf 17044108140563) (lf 11879702701) (lf 1810525) (lf 3514795)) (node (lf 990879889489084556) (lf 31339772715033) (lf 15772442787) (lf 3506487))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (lf 125905692565637) (lf 15436792007) (lf 16980484325)) (node (lf 5570224147) (lf 129205167022243) (lf 12544308438262509879364) (lf 974935)) (node (lf 118209782145171) (lf 3557187619) (lf 121510733455517) (lf 3211543)) (node (lf 12819095707) (lf 35738222026805) (lf 1062975421309026468) (lf 3457353))) (node (node (node (lf 92919001391241) (lf 102266795671606) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196643) (lf 181426532859980) (lf 16040911023)) (node (lf 29139004497941) (lf 97318390292645) (lf 12618104422856248573974) (lf 16980598971)) (node (lf 1269787) (lf 1482805) (lf 6510338139) (lf 3522845)) (node (lf 123705863938201) (lf 34638576148511) (lf 8781695141208057757862) (lf 3473749))) (node (node (lf 112710479126669) (lf 57728185999397) (lf 14832738501) (lf 958563)) (node (lf 99516339658901) (lf 11879702699) (lf 117661972889752) (lf 1024097)) (node (lf 837756402579759250) (lf 93696104730989123407855638) (lf 15101305041) (lf 3326251)) (node (lf 8338730055520019054755) (lf 12953567392) (lf 15638241481) (lf 3260771)))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (lf 125905424130211) (lf 125908377182341) (lf 68726792478765)) (node (lf 10805715085) (lf 58827026571307) (lf 5704933395) (lf 2056371)) (node (lf 47830836387863) (lf 106114751766697) (lf 53332555767885) (lf 3227913)) (node (lf 4228128799) (lf 94905178124558541550665770) (lf 59930162274341) (lf 3440955))) (node (node (node (lf 40133852209157) (lf 3383707) (lf 40133852209157) (lf 40133852209157)) (lf 8412526040113556504708) (lf 12101532530700077023300) (lf 16980484269)) (node (lf 12013707411) (lf 1417261) (lf 102762974726246480931749908) (lf 7986667575)) (node (lf 1253401) (lf 3691405331) (lf 123709890928797) (lf 3408153)) (node (lf 14966841503) (lf 33539064438813) (lf 56631493189671) (lf 3195211))) (node (node (node (lf 900803498022609028) (lf 1523770) (lf 900803498022609028) (lf 900803498022609028)) (lf 127005338443943) (lf 15705260236) (lf 16040960177)) (node (lf 46732801155093) (lf 130303739076749) (lf 15101255893) (lf 2072701)) (node (lf 50031738724379) (lf 93091568007182266614972436) (lf 6376054815) (lf 3391779)) (node (lf 106113677861009) (lf 106115691405495) (lf 1908841) (lf 3408215))) (node (node (lf 918828891648401540) (lf 89464347826477860678582308) (lf 14832738445) (lf 974947)) (node (lf 117110136316053) (lf 11745452199) (lf 6376087579) (lf 3195139)) (node (lf 18143888236565) (lf 105015642841255) (lf 1013431976714698912) (lf 3522861)) (node (lf 55528088969251) (lf 1613893) (lf 1049465172316979368) (lf 3424613)))) (node (node (node (node (lf 11074084997) (lf 3539315) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 1630279) (lf 68726792233005)) (node (lf 14026940553) (lf 32438747488291) (lf 14430150867) (lf 8389566565)) (node (lf 10256777031044749778962) (lf 11879686289) (lf 68725718556749) (lf 3244303)) (node (lf 6375596055) (lf 105015911276699) (lf 107598678058756990325784612) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 1245208) (lf 40134926016521) (lf 40134926016521)) (lf 30239724216359) (lf 12101532530700077023240) (lf 130307497500845)) (node (lf 1220629) (lf 59926403964941) (lf 14832803989) (lf 135805122822326)) (node (lf 10330428900450345598984) (lf 12550840499) (lf 139103053717709) (lf 3162395)) (node (lf 53328528777241) (lf 35738221977629) (lf 108203214782563847118569510) (lf 3342667))) (node (node (node (lf 24740152582149) (lf 1638472) (lf 24740152582149) (lf 24740152582149)) (lf 819750800968704162) (lf 6241755205) (lf 130857723298000)) (node (lf 46732801122309) (lf 1062946280693858444) (lf 15101255833) (lf 139105000063196)) (node (lf 120407194837147) (lf 12148162708) (lf 123710025162911) (lf 3326247)) (node (lf 1335331) (lf 106115691372703) (lf 57731139051561) (lf 3539287))) (node (node (lf 1433745) (lf 89464347826477860678565896) (lf 53331750363153) (lf 1007699)) (node (lf 117110136283269) (lf 16040452263) (lf 16846135515) (lf 3293443)) (node (lf 85837127663781805736280084) (lf 1107989974220161174) (lf 7181492323) (lf 3424565)) (node (lf 29140078370853) (lf 46734143692805) (lf 7181459499) (lf 3359079)))) (node (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 125906229469349) (lf 179227241136199) (lf 15906726061)) (node (lf 7674638256168252833928) (lf 102815948431523) (lf 14430134419) (lf 7852564533)) (node (lf 100615985504407) (lf 12953460881) (lf 123709890978005) (lf 3358995)) (node (lf 10805829783) (lf 1126004372998078618) (lf 130307497435301) (lf 3211591))) (node (node (node (lf 110510650499205) (lf 1409068) (lf 110510650499205) (lf 110510650499205)) (lf 56628540203047) (lf 14027399367) (lf 7449960551)) (node (lf 29139004465171) (lf 90673421238059478307651620) (lf 52232641470487) (lf 1007675)) (node (lf 10805780631) (lf 12282388643) (lf 9298167940976811344028) (lf 3293467)) (node (lf 106113677910173) (lf 68723570810909) (lf 135805726941351) (lf 3227987))) (node (node (node (lf 42334217805837) (lf 138553498501216) (lf 42334217805837) (lf 42334217805837)) (lf 57727112241189) (lf 100344827939109294114897932) (lf 130857454665904)) (node (lf 99516339626131) (lf 3154468903) (lf 14295834777) (lf 16980476124)) (node (lf 102815008776339) (lf 1499191) (lf 1843297) (lf 3457321)) (node (lf 11476967587) (lf 860289795624386718) (lf 128108608659625) (lf 3277151))) (node (node (lf 1140957193) (lf 792726454291169416) (lf 14027432081) (lf 679987)) (node (lf 7822230218758660702340) (lf 26941189365801) (lf 14967070875) (lf 3449251)) (node (lf 121506572230797) (lf 35737953558581) (lf 15772459235) (lf 3359031)) (node (lf 55528894308389) (lf 11953940561512800755716) (lf 15906726059) (lf 3506535))))) (node (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 125908377247941) (lf 1941613)) (node (lf 3288604689) (lf 1044931881915941000) (lf 1728595) (lf 2023603)) (node (lf 30238247673875) (lf 106114751783081) (lf 53332555817045) (lf 3522821)) (node (lf 990878240020267148) (lf 35737953542169) (lf 1876069) (lf 3522871))) (node (node (node (lf 22541129293829) (lf 3473789) (lf 22541129293829) (lf 22541129293829)) (lf 125906229436549) (lf 1646665) (lf 15906676941)) (node (lf 82814444134824463330082835) (lf 1053937981860438178) (lf 12544200348022960848916) (lf 974903)) (node (lf 118209782210711) (lf 3557187603) (lf 139103053766813) (lf 3277079)) (node (lf 14966579355) (lf 33539064504365) (lf 1062977070777794724) (lf 3490121))) (node (node (node (lf 110512261177481) (lf 125356540198966) (lf 110512261177481) (lf 110512261177481)) (lf 100616656707747) (lf 1794253) (lf 131407344877742)) (node (lf 46731190542357) (lf 97318390292621) (lf 14967038151) (lf 16846250171)) (node (lf 17044376608787) (lf 93089501971846011145191444) (lf 6510338135) (lf 3359007)) (node (lf 106113677893777) (lf 4228341815) (lf 9076843046387410583718) (lf 3490133))) (node (node (lf 95118293049477) (lf 57727112224777) (lf 15906480325) (lf 958547)) (node (lf 117108525703317) (lf 11879702695) (lf 123159665246360) (lf 1024065)) (node (lf 981871590655615122) (lf 93696104703966975552176150) (lf 15101304993) (lf 3375405)) (node (lf 1351717) (lf 106115624206496) (lf 15638241449) (lf 3342691)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3359091) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517413499043) (lf 954875284611965060) (lf 68726792429645)) (node (lf 14026940557) (lf 32438613270563) (lf 6107619411) (lf 1859763)) (node (lf 47832447000599) (lf 11879686313) (lf 68725987057749) (lf 3178765)) (node (lf 2080595991) (lf 94905178124558541550665754) (lf 107598678076773038304280644) (lf 3473723))) (node (node (node (lf 40134925950981) (lf 3408255) (lf 40134925950981) (lf 40134925950981)) (lf 1368103) (lf 12101424440460528091144) (lf 15906480301)) (node (lf 14161191059) (lf 26941055131685) (lf 12544308438262509764628) (lf 16577781975)) (node (lf 84626873552489231146975240) (lf 3959840803) (lf 139103322218701) (lf 3424537)) (node (lf 1318945) (lf 68723570860077) (lf 108203214782563847118798918) (lf 3244363))) (node (node (node (lf 900812294115631236) (lf 138550948364346) (lf 900812294115631236) (lf 900812294115631236)) (lf 127005875314855) (lf 1679437) (lf 16040730801)) (node (lf 29139004465157) (lf 792728653582860428) (lf 14430150857) (lf 8389501021)) (node (lf 10404368998033204142098) (lf 93091568025196665124454420) (lf 12913153249393756520478) (lf 3457315)) (node (lf 123708011454617) (lf 106115691405487) (lf 57731273498697) (lf 3424599))) (node (node (lf 918828892453707908) (lf 89464347790445215167578120) (lf 15906480269) (lf 974931)) (node (lf 99516339626117) (lf 12819226795) (lf 104576584825608357357961242) (lf 3227907)) (node (lf 15944730714125) (lf 105015642742935) (lf 6913040483) (lf 3309873)) (node (lf 29140078338083) (lf 46734412161093) (lf 1925227) (lf 3457381)))) (node (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 56630687899719) (lf 13429720636300764741676)) (node (lf 11879587985) (lf 10994736874783114616866) (lf 14698586323) (lf 8389566549)) (node (lf 10256777044239291965458) (lf 106114751733905) (lf 68725718556701) (lf 3260687)) (node (lf 6375858207) (lf 138001260044443) (lf 107598678076771388835266596) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 1277980) (lf 40134926082057) (lf 40134926082057)) (lf 56628003282983) (lf 12101532530700077006856) (lf 139104127393965)) (node (lf 15944596496403) (lf 59927477723173) (lf 14295802005) (lf 2056315)) (node (lf 10330428900450345582600) (lf 12148170915) (lf 121510330736797) (lf 3195163)) (node (lf 53328528777233) (lf 68723839311925) (lf 128108608413863) (lf 3440973))) (node (node (node (lf 24740957921293) (lf 1736788) (lf 24740957921293) (lf 24740957921293)) (lf 1035923583082487970) (lf 7315497029) (lf 130857723297968)) (node (lf 86321931657363) (lf 3288719399) (lf 14430052505) (lf 16980590828)) (node (lf 102814874558611) (lf 99517749035156) (lf 123160269373598) (lf 3375401)) (node (lf 2886000675) (lf 105015911309487) (lf 1621353597059760200) (lf 3359067))) (node (node (lf 1433759) (lf 97318121824421) (lf 1513262256791060496) (lf 1007667)) (node (lf 6641530511650192507012) (lf 16040583343) (lf 14832853147) (lf 3326211)) (node (lf 85837127663781805736230924) (lf 1107986125593821334) (lf 6913024035) (lf 3473717)) (node (lf 24741763391493) (lf 55530236715013) (lf 16040960235) (lf 3408231)))) (node (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (lf 125905424130181) (lf 127008023060679) (lf 139104127639781)) (node (lf 1204243) (lf 129205167038635) (lf 14698569875) (lf 7852433461)) (node (lf 118209782161559) (lf 1466419) (lf 139103322218715) (lf 3391763)) (node (lf 12819112095) (lf 1126004372998013082) (lf 1062977070778040516) (lf 3260743))) (node (node (node (lf 92919001325701) (lf 116560312827956) (lf 92919001325701) (lf 92919001325701)) (lf 10846928735012546469922) (lf 114912455614601) (lf 7449927727)) (node (lf 46731190509587) (lf 90673421238059478307651596) (lf 12618104422856248672326) (lf 8255135803)) (node (lf 88520954912905) (lf 12282388627) (lf 9298154428528259072156) (lf 3326235)) (node (lf 106113677910169) (lf 68723570745373) (lf 131407143297191) (lf 3375445))) (node (node (node (lf 9887797112474236461060) (lf 1867876) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 57727649128487) (lf 14027432133) (lf 129757943038128)) (node (lf 117108525670547) (lf 7449468971) (lf 15101141145) (lf 974911)) (node (lf 120407194820755) (lf 34638307581975) (lf 53332690051105) (lf 3506473)) (node (lf 15235063971) (lf 1581121) (lf 15638257865) (lf 3318163))) (node (node (lf 2214731789) (lf 1044931881915957412) (lf 15101206729) (lf 111830139851395718072385586)) (node (lf 7822230220957683957892) (lf 26941055115281) (lf 14698569883) (lf 3457285)) (node (lf 720662262378037388) (lf 31339772813353) (lf 15369789603) (lf 3408183)) (node (lf 55528088969221) (lf 125907840344261) (lf 16846282987) (lf 3539303))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ac32d49e58c52169a4f1c1e30d25152e2a6854b1165128e25184a493c301c4388881b0e9122ae35788aa93bf18a410c85a68e2f01d403983dc873f202c38b4399873e1a341cc49dd8642255a4edc4f509ee0e723aec1af07cd14fe0b5853e84db1d7413644a38cf2128c2ca49d9891212a24ebc0170b452756244892893a7092c1b949d18386073c29e40ff803e03fa4d4c3d507a601e237ec9a90dfa0d224e7c3211131273618b88e290d7112443549cb8912130a2a0c5e50b3d14f62a084470a79250e0218942939319c433789b6938f15ec2be8646938b180415349c38636011c14249c186460eac1a749bf821e04ca4dec049050926ee08381328e1b205c38649b9861a0f8a09fc091002604fc02649b78696203c25447b58f6a111244ec33506b11dce34c80cd0a1e04dc44e8772936b15bc2e8895312fe16424d9c137113e0d2a4d8c323074a0d2a4b5c69f12d526be1908366935b148c28148eb86ee0dd417988ea93570dc413c835693531a5433b867b0da61ccc2c845758aea15dc43649a78d2e143c25449a58cea12a24d1c32112912686085810710f1267e0fe888786420d323e0c3ab110d157e1f9855e8ee71dcc3e0834d11cf19f4254475d91ce1d72494c6970da624a42544247848e04aa4cec10f0d5a0d924cdc4170b65209e188830300f11fbe25b85a28e67209c3f7472f90321cba384c7090e651c4e389807093330c8c0fe8389068e265e44f8136932b117c32f499381da0d524c8c3c107d105a60d381688e031c043ae498f849e0dca43ec68d0d02001c054887d06ee0bcc1ba498d88c6118436e475b90321d6a4c5c22306b1262623485a4930f17642d04985818e25ca4c1c12506ed1ebe3d78444930322743e0497f8fd61d622afc56f0b1d068e2af8130816302c40d1497d81a625ee288897691ab23542ca497987e6232a4bbc3f3094d25d608f837492e706d44b74971843216824b7c037026d25b60e1818892d7033425549698632197a09dc13b04f9259e2f5865e92cb091c1b947d9880e16923d8c7d90de7111437987b092c708d41e183628347068c0b447318fc21cc23bac4050b451bf63ba87770dfa1c0441287ef12c31b4c339859092bf0e9c1918898926f15ec2ee893692bb24fc10f82830b42168c2338017081d256e08f837692b315ec357841f0bb6171a4abc6ab04720d8a4aac5dd04fd254e2e8823904d9254611c85d304e1253e48b86d708ca24624a6c69f019a0d423e5c82d0f95252e19d83cd0739252634c83bb0691251e055894589ee059a4a1c21f0505250604b8078880715ec20185db0b4524fe10f840d0b4524f630d86549277190c2c085c09273047403c4937841a1682415c82b105a1dc249ac30900f11eae18e830b00f11bae37587ab088924ce40e86ec922f1b7436c861b0c56245a498c489098124be35e838c925b21dc1a4492b908607f442f4929904a1f0e40c87c2924f1a9c1e3836487b30f5c03c815307b20e721ebc29b07ad249617982849247100c2cf4921883e132a3a1c57f0b410f5e1eb839a8e0b1c143a1491f853a0e82479c3cf11e524760cd839d0742241e0cf8906923722a41aa429985760b0c2f8829892331b0448bc6c30899245614281db050d244e1e683749223203c255490f8dd2216a486c3090509242e407834e9213210c34f8856920f0bbc03c49058af6167a481c20f06b12406107835291ff119c23286d48f3f1c9c405879e91fb1a0c2d048fb86ea1a041ce4827901a209a47cc3eb033e0f8a47bc247067a0dda47ac8770b2923ce1e8807891e31fbc40687c491d3092c47483d311df1a1c1bc48ed848e0cf41b842e985d223ae0cf807891d30f4c1b848e78e021dda3a2c7090e892396413876b901a1daa471c30700f11fae41187ea91c3082c1a9484f877e0eb442748df866e0d4a46ec62d0dad236e1de85170da5236620f85c691af1c9439bc81d0e6d232607088c891ab19e425548d3867203641aa48d1861a085413e48cf866a0e82466c33506a5137e26f885a9197122425548c9893202ca3f6c8190fd9231e37e87c3094d231618c86569187135c42c48c18632197245fc6dd08ca167a45ec5a508ca1b7245dc33906a922e634785a2916f21fc3ab48b5834e059a3bec77d105a1caa459c071088a1c4c40e87ac82570dcc1bb81a9025522c619c80e106a91fe640c87f88f0f1c243c348af905a20aa456c0f506b522ae2bd85dd0b8522a619c83370011229e418878190321e023e7c83110321f3a452c1a50a05228e11c85b08ef71c243bd48a18266227e3b9889d90461cb2407c7c70ef11c2e407867e807701c401d871110361c2a44dc0f306b11c6e3d086f980e21be438d489983ea0d2244bc3bb112b080c1a4489383c20962448c6070da5223e31482230b4122360fe834891170c8c369834b111321a441247c78e0a1f1a443c3230695221616a82d303ba0aaa410c8231041220e24f869291031aac2b781f9047216442d887e90feb20b43fa487f905a1df243ec00904ae02a41bb487b8006001c1154879800201c4376881d0e251bc600086ef8de21bba43bc77710eb20343f7487386420d2a438c8230f8121be05a835890db000422286ef102e1eba435c44b0a7d21a637e877490cf208c3b948658bc2093c14244af87e61292253c4a70cce12ba1bec37d1085) (ReplayFast.packedGroup 6 0x6d40984ab78c4a1b5c55ac94f0d12167a3fec7a50ff92ace2bd85c69563203c1a54aaf8cde122424685b30dda1e7420c4aad8d360fcc2ea897711e21662554c2ed15512aae34e820706992a264ce8a890f4d2aa60f082a6926b0c6c49a4aa7842a2332552c01f01f1244e19d891294771a6c1c481fd147619ec33c8911069928ee34d81fd14752a8e11c89570b6a2a863a68782953f1a1c34785c10b96178c0f18254927326a41b9837504a624e253bc60b14ed2a76247849110d92a6e19e833f00112a66195832d0dd927f60fc8953136a1d5c33489fc952f22640fa87770e02254254ac31307cd2a4e18983ea952318445144a8f85ea09524c0c98102652a362c7867909492a2e1c780a3071a0e3c2f8814f0e7e1ed2544c7a50f092a1e1998356950b1d2c3e24a83829206c40ba4a8193520f9253fc7c30fda16642c781e70cf20d6c53ec0b509550f161e283c30e0529ee24f83390d2513be0a684ee918f231c4124a79891a12aa53bc571145129d60c5813294e715c42c749638652258a530c32902162982538c7af0ae61bc2537c5df11ab1ac42c182510b85201e11183528edf1fac43883fb03fe23521c9c3c707250c063b783008c2f185c22288068e6f1cdc0a747b18916129228dc7b10a3529b60c7838e94ab15cc52a4a6b8af6176c2d04a69806604da490c6af124129261f58a4907c9299e1b189ad06c929962bf85a494c700ac0ff827494c30f141b24a5f8c4a1b5252ec2ff04e9296e01881b3026d296617d83e694af0c8c5014a5583da1642529c33306a9115625484550955294637687508a8b18cc36d44ef8916141c2a284ee8e4b12242468725022d27864f081ba949f069c2ad4a4d84420d6a525c6bd062928c61f98a31069d29261ea87aa948f001407e4a458d462182521c5710b211506245850709510ffe1ff854094830ffc2ed859e947f062400d822a947b1a9442c4a3b8b2a1fcc3f8877b0f8e0d3433e896a9473052c1c846eb85860af402f82930dd61c3a51bc3eb07ca0f544134a3582060dea519c94d113e25ba518c7790f8e25aa517c74d0eed28ae2b785d10b212616063851114562612516c7f30b2928ae396887112ed187e318861f089928a60fc8590944f0ccc13a827303ce08bc1ab8377016a040c0994a258f961caa511c0c70a2212a2510c007000a03e250fc4050b3d2876199835294370fcc2ca4a198a0e14343da4a178d5608e42e88a168347043c24487710ef21f2c39887c70345285e2b785b283471e9c0d184a8942b17541f988d49427202c1a64a118c0e1b722a4c5450a9222ca507c031037204da506c28f0aee0762505c02b04e1282624681070e31281e17f80570585281607780dd0011280e34f80cd0695280619c80dd06a927be2ea89ee8be717cc000c00113ff1d8c14b49fd90fe255a4fdc6d90dba1b043618637089927e61e386a706520e1449389ad06c51bd6068805907ea00bc0fb86f4935b08d44d649f7821e20724f8c037103927261458878935b08c44d0482d87ea129a411c7850f4a130a40ec1330e5621fc493481b846207a4138471b8e36107240cc5a30b42119c2074817851e24ba40ac1f904e9204e353836290230a743d6844c901b0c843e9834b1017219c3bf48058d92140a3fdc343068200223f2c15b0d92252a192c325064e1bc23dec6c90f7a0e723f1c30306221f86479807902a60e623efc34107411f5e34884b88fa70c841b245c986420d8a2e2c5c50d0617223dec16300111ede16987b38c3a11323d3c6ad13e11e5636189ac8def1e5437b47658f2a1d923aac7950ea91cfe3ca873e8e531e5439444458fbe1112038c7df00e100063ef80008e7b1f7c39e472190161c822bcc8170af1124e40b84928f37205c4024753902e1d4a376c81d0dd91e6640e87988e0f206c383473590361cd23cbc81b0f35029e3cb80a6801f1e5c00747618f2e1d823b6c7970ed91c8e40c87228e3b208c38e471190461c4237ac8230de91e2e411878a8e2b1f8438a46fb8fc21bea3d2c7e10fa51d3e3f087a68e3f203438f46ff901a1bfa3a6c80d0ff51d2e40687a489df20b427741d9905a07620ccc82d03311c6641687188cff204c33f4747902a19fa391c8110cfd15e63f185788e431f942bc44ef8fae13ba249c7bd092511763db845c888b1ecc22241d98e96076238fc74f03b11c763a681d883331d1c0cc40a78e46029a38cc71d014d1c5639080a68e231c7c05340718e3201c2383c71100e11c0e38a8070801f1c1c00746ff8dfe003a37dc703001d1bd637d800e80031bd400046f78dee000246ac69b11a90f6619d83d8938b19844e448818ba2220247dc33b11f5225e34a889693831a644e049c38bd6270a4d6c49713591f0634c87c087af0cec1eb4903866e240a493c329124d240619b890091270bb4449494785e227120bdc17b128d27d62b785b093e71abc20f85c093e3122408784c0873f0e7c0384933822a1c9600089330e49212e087884a8ddb1bb400049ef87e610ca404c23904e11e4e3cb87928f130e3c3b882e9905a1e2204bc09705d11c2e0928374862b20b43854305862a0c1403c47e7800215e437b87950fcd1eb6363839a8ddf053c00086ef0e71190622286410f5a207440449ed8d66049c1ba48e791ce0d2a4f5c46b08da0b4a4f4c33b0d8e0a7c1cd49e788c2)) (q (ReplayFast.packedGroup 6 0x12a48fc78b0efd21760fe892d14551f66166800500f2054c5744713832604c21b4c7c70ebd0d861b4867106c10b3616687d90e25214e372885a8fc709441b943db86fe2122166c005053a0b343f183da8f6f227c0984713859a0a74002891f16a20b4c3f183050f6e054c36287130732214c04b81850a621ba442e4b038d8a1b5a408c0cd10691f663738850859b001448f8069059a20423dbc341053a0e6c1d081a5059a001448f83050f6d18d610886350fb11f7e3108b7a87b7247c3db42cd853a001448f834100d2018c22688f30b0a1f7c36381a507b20f6c58182f7059a18123dbc2d30c5e1eda5bdc63508992de636b846b0db12dde0c18187011a01b2409c3c710252dd619a8354864b033c192491f82b61b243fd891e96e70334254476f81961dba5b8c6ed0ea2090a5b7c3cf07312db620687d696d7056c0c24b6983062da40d283e496d31eac1f54b6784260d620dcc1b9006204d25b2c6c705470f3c151839a96c718441f98a8c96c30c641f54b57877618441018b568fbf1b1c3ef4b5f8c222d7635c86d296b718642d04b598a4e14ec5ac8acb08992d662358b0696af1aec34c89c111121b4a5aac6c902b60e723d6c5fd0f592c1e2938b068e4f186c36b439f873e1c9c08b4b5383f607ac37848158baa2052517c5d10ade1aac11c86bf145e16ca5a8c62f0f652d3e14f861d0c8618125a6c51101a612244db4b3d82b62012595c04502852bfe3438ad2952f0dfc54b4ac187022b02515c69d145504061bf81008d7f1a7435f4a09817628222c6c6970b19199e3548666955f19e45574a67870a299a546c697151929fe34d8a7e952f0c8454b45e38d62178a562c69b15fd2b0634f8ac095471aac5514a138702284a519c69b158925c62ec897092bb0e245194811868220424a1c94312b92b8e34c8b2a95230e0457141018d3a04024cfc69515211afe1bf899e89df1afc2774a0d865e2832504c32d141121f6001887c95330e1454c41638d92058a2afc5cf0abd261e2bd8986948315ec52043ff8c4e0ffa48ec073123923be35988ee824b1acc0924b05967a20ea578c5df15e12bd63128af48e271b1c582402b806200ac3894a1386421a7c0668a1306cd2d2e4ce87478f0e1d1a5a4c6230dad2d1e0878ab8968b1ccc3694a9984722a625a1c035005e21e25a0c69d07ee081c2ca4a998ba62a62333c41702621cac39687cb10ce130c333834a8f7b215c24a885886a315bc2e78590868f0f3c1d081dd054d0bbe1a3866906a1058e0b18343000e000c22587bd05de0e8259fc24f0d622aca591c3cd06760dca46ccb2704fe082400445e3849e178c59188d8928717a44a14b238d1e1a0c12785e316452ace2ee8ab2967b0e2442149ed935227b403c4983930601341414a85950a1292423c53b0db921064218381109120e641c884106fe211a59dc0c712f52ce62c182490b85091e0038246824b127409284ca9337173c2b7899a9173004c00b88b906ad11d623a8436966f0fc41fb886c966b0fcc34d859496670ddc0d48372966306b4265467f8f4a19fa597c4890a2e031c4944b2d8f4a1fc2546c6d3104a1f0c3f68a8c96570eec101834e80c301840bf455f8d36157a348c49916521a441ab4b298416086c0044b2784fe00541424247867a091a4b2c33d12c92c96127837696470dcc14280471351087e10f828688cf119c32f48e1866e2382590c46708250bbe17782a6963f0f341f14b1b867e26a458d8078963b17dc3234b1b82420dd258cc049050d2c5e0238286962b1acc2a388589627032401681369623160432185ca961f0cf412883768b6f16dc2114b0d8a2e276256dc5d515b5260e13f8093050523be19f8982841b087c106800888831104210437191de0dc23c4c3230d761e244a44b0b8c6211324a0c19b12812c263158b078c361132582c6c908992c0e17782f303c92626237898896030eb41c749b78d3e26da57fc4ab0cf2163a538c57114e10de618b8307135201e408e837895fb141436e49398d6224e257dc7530e050b6e16d82d70b612be605e834a95ef07cc3784af58bb22412579c1fd0b310aae16a82cf0c3a0aaa575c1c715d52bc6321858113e52bbe18c827e95db190c2c085c2823304640a14aeb837a01e2574c18302fe11b403649718af618a44b84ae788d2103a572c1c307d519ce33986d295c7043c19080cd1142280a570c235046221e2550c3130c52167c2d0865f044a117c2074a998d56043c20b8a99098619f433c8367154216ca54cc6ab0faa1f443c3874d06ce19ec2d9471395321c4a56fc3670cfa130a0f6c60903da21b256ec0bb01961bb256dc3f314752b664888350950b2a1421b4ac5870a2b1256bc33d0d6209441bd47fd8ffa13122c6c747062a1dec3df881f069e12b42c686d295031194209470f9502167a02fc7070e1e017a264c4c90b8d2b5624484be95a703941aa4ad18cf2165a519c0cd14650bae32f865505d6191a567c0c512e52b3632f865505d6271a515c1fd14552a06011840e911b105c2d741018642223207dc0fb00060402471cacd150226a40de88e307c52b360e3831707d52b2e36086d68efb0d9c3be81329593122425484bf158f21c43e64ac5819a068c4cf4ac38c561b72560c0cd10192afe2c788f191e2129251dc0cd14752af618a877095770cdc10983529573) (q (ReplayFast.packedGroup 6 0x19b223ec70b031620d435286a710921f8c250885909ae189457a85d9130e008c54d840f127211f43f2c31d0cbd024e05a814301260faa3f1c7e510b119b60e681bf027a01e41298370895f2a6c3f18008844b103411285a48023217c0c588350d4e21243528859023e1c2c1a286a106ea0dc454d824f107624ac33687f10f8e12bc4be801112d7070c41b40118a0a144441b80e3031200440a14955839a06fc03c4943823e244a487cb511079235e31386190899228636f8836913f038c06b800890ef195404dc09b0cad1f9626888568e3f09442e344af8cde1984257470b8fca1c7a336c66d0cc21c2a3f2c18b106a1a9426a88588e3f243c428470b8baa286a375ca9b0e16002236fc5270a76113236dc8590d522182335c24f164e2a6a21dc43b097118d643b85968c67168c311c4070899180e2bf86928bc70ffc22645458db22de4291844c899b094409544638c5611e432a43b7832604d21dac1db04a90ece119871e874b180c0f2439793b611321c3c20d12a9062e35388490d4621840c5883b049e1a9442c812d0cde19c4350839710c61514269885511de0e9442f83b3099a03345c587c90ef6280c5718387107a214418685e111b10ece1db83ab10a22c8c42643978d4e21243518861031620ec12786a510b204b433786710d42198426680cd0a8a134c42a88ef074a217c5c587c90ef60ecc4288b23109a0ed41a78203072d0ed61d38396876719bc266818b10761a8c43086a510b21a9c424854509a62154096824f11de0e9442f8b8b0f921dec06686710cc20e1c50189b1076621321d2c5dd07490ece36283b3076a20f441b85330db6188c31b844d0aa2118a2a2c4cd019a1a9c42486a310c2062c41d824f0d4a2164096866f0ce2198442d88ef0bc2151442686e910a20c642f188d904fe21541d2883d03ce217c1d38a308a8b18cc42d44cd8d4a216442b84cd0d421a8c35386a510ae1514213884910c2062c41d8859025a0d1442d86e910a2093c47785e106320e9413f88d9164e08b419e8583059118ce35388490d4621840c5883b049e1a8459186e910a114e6291853508990e962bd820d1286260a04ac09501360a120c5c6a503162164266885b0dca0e92295c4fb0d250e961d2834512561a940c584a1071219c433088630a8a245c29c852b018a216c44f89728a8b2e3442c44c98b021b1c5a743a58d4a062c42c85070dca0e9442686a510b2062c25083890ce2198443184c90a5614e442d80c507520d2c3bc873112e62e32264c6a310c213240c54507899a216a264caf514be101c48c43a58d4621842bd86a5031612843de86a7109221641d288510d420f3419d86930d8a1b1c3648863089a101c264846b0bb2167a264c4070af60e2433884cf0972133442a80b510b600dc264883701e2037c004863515ae20f408181f511422522264c6710cc20ef40da89b288c7126c59e42c989920dda0c5c3890cde19c43308857019a062c43182c9107a07d41a687790f8e2dcc282891685930b2442b818b10c61a8c430834508c6079c495857b0c66169453582d5003a2624207446390ae062c43180cd071219bc3388661069a1de43e38b730a0a27ea1cbc39710790b2642b818b10c603341c486710cc20b2442d8397107a07d41a6818b10c61a9442c86a310c219bc3bc87c708c6151442f446395b6134c42a439793f614bc28f844d0d822d22164c857074a2144164884d072e0f66189883c872f0bec0c58863019a1a8c43083890cde19840fa83a712be27143bc87770a0a143428885070e621f1c3b58a0f12d60fb41cb8af510bd0e5e1fd8a110dd50b2642b818b10c603343538849074a21441c4866f0ce219841e6833b059227a43d6883d03ea0d343bc87c715fa2dca164c6a710920e9442883cd10ae062c431833b0d8a0e6c06686a310c20e2435283450cde19c43508661072e20dc51187c90ef61c241a6897303fa24ac42a8b8f15520b141648a6a872f0f3419d86c50736252c0a9882715522c8a0c5c3a510a2062c1d583bd0776213441b883d06261a9c4248853079a27a43f2844d00d20b340e58531031206140558009003e004c16782d5072e118c04e83d88317033435388490d4a21643518861074a21441c4866f0cd619c43508a030ee21de43bb82e90e621f1c38089a710b61b7c2698855006e2b6c4b7813310be27144b581af0316040c284851707da20dc5c888d7071e21341e6833b152a0f9c1bd8aa905ce0c743f048d78146053c46b81169723176430c864315da169c32b822f03ce0bec13543a58dce218c35288590d462184374885b17220e243378671099a134c42b885515b6217c1d28a030ef21f1c2a2c96b07da2bd21d2c3a50766213441e86c50a892e4637483890cde19c4282886310b614ac2998857106e03341da89b68e771cec0a74b8f90c2216442a895910bd2e362678854913f227c1a6453990ae20dc29c886297170fcc4b547a18dee1e825c4c0b901921bda5c3c10f15812e1620b84be868f0d1c1ce4b8383860f82192c32505dd2bee57d824292f31a6c4bc41d98ae607625c0c133113e1afa0f0c1e104a925d60fa82ee8e1b1acc4ba403980721c34381489d844622725bfc23906c1204e1948812954b28745528a5296fb07f41bf827093bb0dfc4ee4b7b8bce087457749cf86fe273a515c1410026) (ReplayFast.packedGroup 6 0x2ada065c0cb105919a6244810f168e1cac396887f10e20d9c3348a2284e7174c1394577882e174c11c832100220d243b8877710fe1fd4380895706ce16cc4a883cb079204442bb8b42945f1afc3bb88750e0217540fe869d0ade28bc4a884290b2923d634e88f5069d2fc6055839c976b1b1c5da4bef8a8e1312136c1f506420dfc11c826d12912fb61918203074e0d225a3c0c7168d0a96152839a9597186c5654beb888e112c31c4be98baa267a4f5c5e713d52f9e399859297cb08742f38286832b06543e9437386660dca1dbc1fd04e906360c683b69773189c32f4667821e199a3dbc7b710e51c9e3118bb88a8b1c9c2a24be38c22080c1a84bcf979e21ca57bc20715ed13ee27d855a97c313e42ad4b0d818e1a5c58649678902259a5efc17708b61b4a59ec46f089914362868b3c908b0c84191884497bb150c5444bdb808e110a55ec6bb15792f662cb83fb0ddd23fe19189b68c6323fc318890497af2de436b85f708992f5624584a883d307a41198a0c8e2706343894bd392f22b1c5954bd1819a280c5e7c10f0f6d2f363b887cb0f4d1f7e3ef883c916b13f445a4a8b81de2a2a5d4c0ef17510e0e1c18848902f150c3d3432f865e205a5e5c6250dad091612281e497871b1c5e141ed8f6229c42ca81ed0b1d0076234801c8e1f1c3c2d04abd86462af43e047b18a121ec25e4c36306ca08f411d89a08dd319ec2cb46e78dd21b9c42d4bc7866a22c4107835296a31d0c5368b5100112f16040817681270ccc0494bc38bfa0e825e0c1f5132d2efe0628997932e0bba44dc33511352ef607a80e100112eee30a860d0f691ee610d80f506ad024e45880928e0f1c1c3dc84769773189c2cf4bb78d921a4a5dac6c90c452ece062880c96b715f45ad40eb81b603aa5d8c57b0bb2261c2cf866d175f008c0044035805e00d25d6c101101627723a3c56f0e8e255a36acb090da92eae0748ba9844e0d5a475c0b30d0a23aa5c6c60f0b1d2c960c780a3073d1ac63588b24970f0d6423ec47d10312d2e0b18a6c955720ec555883484ef09ec13b420581860812478c5cf11e1269e35589a6867b1ac419e49438d66250a2c6c0110b1927d63568b4a84ef093c13b420587ee0812478c69b11e10b2635982c892231a6c5c6407d8d362442006c07d00191d4635487508fc706a43f144af8d6212ba42ec69d10b91e261d78788901b004440640c1864e03020ffc69b03fd269e2e889f493131a7c4d344cd8d4a26220c5c6b103150cf619e84cc970b1ab45c34a138022284a560c01115812cae3548b8495b3073459547d380221f4a2e4c0110b9119b6358866c85db11a456c41e185da07825d3c67909592e9635888609747049c03c495b8d66256a58bc62d16051d2634d8873101e25e239ac14f0e6a1d22501c3211405289e0ad81808a97152c260475b8e5a04ca397c72f0eb6289a139c03704e516c633c85b084ef092c13b8a2d8cba197c30d8646840b0164102802d001e28b24b2c5eb126a2c5c03c46eb8d66259437546e78dce218c48b852f0a3e2e862268b091595083e110820f00112e7e38f8354973b174c41d4b8589122e125cdc517106d2ca6594883a973315bc2e88a28931f1ac44c7474384261d0a00ec01d081d2896502883693cf20f44f3883689471a6c25149eb8c52197a4f3c2cd1409269614482bc85e327ac23689e705e2221202fc9cb144a04ca006c00d00bd198e33189a4894717542514ac385e2191a29dc53b15850b8617085b0972f1b1436c4b95845e00941404b93891a0c520c3c465030d214e52f885315e92cf61fc84a68f1f1dac3c74af9864e2cf2558c68b0d921b1c57c40c18d3e03045588598806b00d45704b91867203641ab4b8d8fda1f0c56884a4955729e4421491181aa0fec4888aaa96e703541fd8aab101e129a59ec0c116792aae06a8aaa94f3238438f866586b60d5419c8b288b331a7c0608a788b27164c332859895e71a745794b4f87362d3c1d045238a46188a5a9c69910c52d4620285a6969f06940b34a4d81d22932441c34311052cf624689b693eb08e44fa4a7d8472204a0ffc1ff14f92c8e5368358938b107c35785db0af62a3c4e24b0f81a621ca57cc62309712b6600e84108f431e8420d4ad78ba621524d8c15b13612a3e2e385c103b62a3a545c22106b129f61fd85949423284442b4a6d844e084c0044a6b8f4610ca522c20305dd266e2e7885481d703ac00447fd8f8e29f23a8c99b082e1ff2192c325064e2be2376c56f0ba2267a11fc6ed0ea208fa518c6e510c5286e250890891e315bc1f988f10b29284634d885e91cf1a7c433887111cd271631285e50b4126c62938182934f144406989d8864b2d4c19249898a8e2b52192c3250691214e23288528aaf155c26549738d622c3a251c3f30fd621c4251897690a72bd4312840f0046261a3f1c073033e050c00a804e8e3f0364385c0e9001119c634f81fd07e62b62337ca6d1515024e470835501260d4a336c5830e3d198600a80230885133600384cc88fb00842d1437980ca0622008c0111489062e127837880230044431818b106a1a9442c84d510a5024e00f80088023062c41a870b0cde19c435086610d4e1a944248859023e250c426866d146e11f441e885f074e080c26a84d109ae216c42b885507e600444d4809312220d3a336c1cd1352)))) (q (q (ReplayFast.packedGroup 6 0x2ad430fc6c30c3d169648c86890d86187c45e459b90260d9c42588328a6b1b0c36086890c4614d430f85a48a6b246429a859b0d821b0c3118b0a81ef05ac07b459b8b361b72621c5e510a92c2e36186c10d122c2c2cf4aa5954a2922295c4f90a5513fe27f85010d2531060e08078987f08745c84c3d8bb615ec4914c3b8a5e1b7261cc47f0cbd30be03c87ab0c8a19720f6c69503d915de1bf857698570eb46134bc98d562f225a1c34516851d1e355874697671a545d94bcf87022f3a3dbc3810f6d2fbe1de8c2a9013174c40449618d2a2582334c6ad0cd11c9e2238726957b004455e4acf87122b3a5f6c6a517dd2f461c08bd0937b17ac4de4b07833e30ba501c699160d277e34e8bec90b70e04501455d8bce277a270c55d09c1138e2ae84e283a715740e944e78aba139a242c55d090915662ae85588a7b157429e456d8ada216a0e8c1d110b507060e0885a8aa3154442d45218a42216a28fc51f10b5147628e885a8acf159c42d41cf839e216a26ac4d510b5134e269885a8ac7158c42d45698ad2216a2b2c56510b515ae2b5885a8907120c42d447f88fe216a2aac55510b5154e2a9885a88f711ec42d45298a52216a298c53110b514be297885a8a5b14b442d41c5838a216a0e4c1c910b514ce299885a89b7136c42d41cb8396216a26cc4d910b51f8603b80730fc124f6321893c986f0c640e64c358d5e107c2e34895877222524dec319137930ce18f83230d261b244264c318dce2142604cc090c2d29163b8887f102504ee4aa824b027623a2432ca4510c930be0ce819b11f52c662f58b18985b03b41ab4aef904221c41df85170cc5082e10582490bc22bba56cc33704160d5a4a8c32912a10b9e17383b493570ccc4748ad912aa26a44d5814297c71a645f1498f849e0c644e189a9131d30ae0698517136d30a62bf800891b71a6446d4bab870a29f25a7c70b10992a965a78973837e1eaa09cca1d14a6007c5d5887b04562a9409c89729757176455b494b86662eaa4a0c6c5163e0f344a583e5060e2502613c32f1391294609b813303662682120c813124e09040838a50984b0c8c1d48348984710842e34129825206a40ce83e696fb23cc1ce4b4f94920f8c1e98954948b263c02289a892a726a41f445998772291216cc3a9069d03562cc80d514e100e611c837f064200441b389dd0326254c5be82d9010a00e2150cc07039a06fc413424586820a8412242cd800e0a741668b4e98432e941bd4495892a1abc3494c1f85ce09524e4c3ad139125d61dc8974983b09242e24ab9818a2ae22abc6b3023e13542ab4bdb8bd612045ed4c1b818a30661de8872981f150c3714bf38a2e1a5c06983bd0cee0d3c3bc88690f8e2094331c6630da519de33b867d125116a62d48c0e963b16a458e4ac38b522b0a430cbf310c1263e4c788608c6318c443048ab9156218249dc93b10c128b62d48a2c97632ec44304b3996722182358c6b110c12cfe59f886090a7214c4304a8f951e21824e2c9c510c125ce4b988608317062c430433d867a218236dc5a90db519ae3358860895f12bc430466d8cda21821c3c38710c10b26164886089931324430492192422182559cab310c12c46588886085d716a4175497192e221824f9c9f310c12416482886095e32bc44304aed95da21824c3c98710c12bd657a8860953f2a7c430493992722182520ca4110c129be537886091ab2354430487d8b5221f249bc93710c1100e201886092b32564430425384a62182126c24d10c116fe2df886084930924430425184a2218220fc41f10c1191632288608c87190c43045b98b7221822c1c58310c1093e12788608d5f1abc43045e18bc221822eec5dd10c117b62d485ec8bb7176c43045df8bbe2182449c5a91125095e2d4825684b316a412c45cb8b9621822e2c5c510c1170e2e188608b8f171c43045c18b8221822dec5bd10c116ee2dd88608b031604430457b8af62182212c5a90849191e2d48646884716a4211486590ca21822ecc5d910c11ad62d486b497030e145c04c178c32195260ac3190bce197a5eac50917a9304e1d48b0e82e305c409a4809806e202246ec68111b9304634c884282d302ac0b44c0f85ee191a473c3bd0a2e239a448c51711213036041843498170f3419d839a827b255409e88e898132bdc3d74c0787d60f9418888f2960f0c8c1d583489383203c4e0453b8a76246458386d88e1730140e38aeb11e61c2a602c3e507d6300e18e88f2960f2c1c36b4b1d890201d42f5865d163a259a10fc03f043d300648c86d697ff0c8c1c848c986722322504c87f12c61c0c378814b14112ff608581b102612fee28b8b6288fb0d6c1a9868f08f92fe63bf899c97870cd45ba88cd07a205ec5e1834697ef06cc0bb42e591a60b92456c31907c51c2e18583e2843722c44708009043622b2172ca6d15761c2a162c2c505ca0a9a5fac3eb07ca0f544e6470b8e160d6a569c68d15a52efe0da8bbe92c31fac410896097e7177c321865682d313f40b44a4b80220c8c525498f8bc219ac4c74b458d2a2d143764545922e14e62a286c10a7107361f583e3039a23ca4e4c6bd071e24bc0a4814b13912ece5f48b458c222d125a3c92f109928be1bf8a2e916b22d41cc4b439082043c5d945b5846e16d24a8c6bb0629225634e8894898f131c210482d8bca) (q (ReplayFast.packedGroup 6 0x8266188333107608b4024827d11be0d5c1048a05002603e44778b0b015223a403c804709c9091e3728506847f16141d28692845b20ec10bc319186108265de8a8683bf1de43bb87c710ea2b120c5c83b049e01242f0818b061e1b9c428898f11b223bc2738bca831720ec2f08ba5049e062c19986b1166624d413f8b29033702a4529418b9076178412780490dce21444c783190cd609fc593818b11de00240ef82c883172e941238421167e08b20b2c98901a6242a024c83b009230c209ec4210b9504ee1b8837504ae2e9208ec073033623aa08dc7550f6903fe5ed802312c9036e0a681491165035e241809c8093035c09d80db10aa012444f81db1379012606b80db10aa012408d811d139a2e0c06cc9a906de270a06bc0db10aa137409d80d7106e096c59480db10aa012407f80d9023723a44aa814281b3036c42a84d710b2215c244825b0276035c594884303161b6c08184df0a8e262456384c081af036c42a84d710b2012409d81e701b2137408d88431212215c474895509be050c05a80d7015620dc4c487c90ef6047c42683cd11f5047e19182d881b704ec0f3818b084e108c06d84d1023e1acc4a188e904f223dc42689550286135405a801f10ae1c7c44f8a9b00121bac50d8843106e2434057812507820f5400883230752144403d85570a860d3c35e84e90ee21de417488af0f8e0e3c37184a7029218f431f83ef1165036e09d81e703160d7412d80db0206046c42c86db1652105c421820d10be15bc2e780eb0d3a215c26d813d00120754104883d0a8e2fb43a887cd0fa21fac3a5874d0b222d0421685af0c1618fc54e88e3186e08fc41b884d064e02f40a58710827b04ec10b883d0016062c0f380db02061b6c42c811b041a217c075885709b6096c5948843082e04f408e89cd17da1f543c988e3186e0fa441b884d078226a4191807b185503ae20b89cb165a039e2b785cf1669036e5e588e912aa09e40a1842709c212d407580e701b623dc476868107aa0f34372855902ca218c3ca86d484f304ec13c804513520dc2432c8c310a904ee5fa8c2f0275062e0c5886488a7136c42b442d88ae114c2164c5589320022629c87f13b931462b6847f09c92da60728b68989f111c23d856d189b06b42ad4c4b88fe3126386856c988f0bfc4f04c4582c20e6247ec57b0b8a17041da88fc988711fc32a4c39892204442604c2f860e255260bc183003206125f8c249001102b60568bf097a315ec2d04bcf839e0fa25e5c31915220f8a2d2c1310b4a04ca4bfc38503f21bb44bf880893db11ec20748ab8bba074438681c108fe01e4322824d0b8a22ac21049ad846229444d680b7026a06c457040c38186296a0aec34316fa057403c494581a20fec5d381fe87370e6c1d083d11289274e3fd8b7c935f027403c49ab802226ba4a5c22f15d9104600180e109721364208490d8d6626a44e989ec89db08745ad4309849a2432141c21d000a00fc10f894b05060c2412c40d981b2046c4d54027804e09d21c9c3c70d7a0ca400086f1072624bc39c84ed0752053a58fc5050ad92c1e5248b1f160e1eaa58ec8f307352c2e1ea812106e104662d0865705ea271a027c04f02312b3e18d8b1c923b01ec5e442c5866a0f8c1f289cd123a066c3638399119a23841624a91935207445fa4a5f85d230aa520c14b029a21b2483c3eb011b0b54168808d120d0c16182865a92db07040e8807892b714d452f49538a6a2f2a49cc239006e2024139881b03ee0bf417f89a09267072c1f348bf890615ac4a948b784720ca41c28809116e0d8a445c6bb111522f60e585210ad9214e2f58c389097011c14048478d320ef45e74845980e0f8c0e888f2902314d4429470d83a20704617463396b618ca37ac333174a1a4a30fc643182d0f0e0e8831d07cd068e008869f06460d2c3b8887f14c2068c4ce8bd115220f0c2d2c08313c114d661883799232212c29a861f0b4a079c362868918761c341bc8847109a215c41a8837075206d44ae83ff10a916de408885686f31c341bc884b0a6a1bd448485a503ce1b0436285b707b621344248a7d0efe219c443895f184a02d441e883700d21b7c4b645b78e1a187c61d83790d46212c12d85a50a6a1a0434685b70206047c42b88590912151c26087cd10e2262455a470d8dea210a2dbc37706ea0f4c12b43798dea210c30f8919148230ec422884b0a6a1bd448485a503ce1b0c362868b0d1a1a24426885710aa0c8c1bc8847106e0ea4288834f0ef21cc43e38acf1312129c41a885907da256c38685b70b3d0de6360868d016a03340698835106e24e40e186df06f1211648c86f51086187c520884b0a6a1bd448485a503ce1b1435b83db108a30ec42688571092215455a83c7075230940698511169a1dc43bc880d15f221fc17487310f8e204c1c78acf094e08c40a483f512651c3638683d50aad095e0ed825690fb15542b640078006001c114484b923220ec2f3861f0d1222fa419c1d113511bd645e884b106616941118213043a187c0f38a6d107620f4469883510fa21241c286f51012176237ac8d3106a0e14362884d078e0ca435389190d6e1a2c346875710fe0ba41b281030dea02cc0a28b01156b211c41b46f58ebe1cc43ab82e90eb202d45128a5b0dea30aa43eca5310fa176245ecc431065212e29a88569067) (ReplayFast.packedGroup 6 0x1fec1c9847f09060dd44798495074610840b085c50c8a01e21c9c70d0cbe15b42a987aa85332dac41b40ed855a213435c84e90b0e1a9c2e686071776183430a87650f5e1e6c2bc85d7084e030c4218c11064225241dd87710eee0c543b582990d92111c2bd86e710a224145e8870f00461fec24a88590e162a7402c883681872d2c5e8400f8e961b6c35c81a709d208e42bd826304be097413085cd04620ca41e380c3103e20a443f82e90ef61db44938a030206210c447883d075e0e3c0a280a30ad60b0c3038bbb120a2f4437b83ed14da003c19c849f016a02ca061c3c706521b9c428874b0db61ae40d384e9047215ec2c386a704c6097c12e82610b9a08c411a822f018621fc17488af124e03b441e888f0c520c4c4218c110cae0eac501863b125e0e3c3bb86e30146063c22c86d30be2185c14b839308ae116c3b186ff0e7a033c0a74459915e1ae43738851107a18a418986570c761b8c32f847f0af6223c608884309d2161c22c85f5149612f442c8507154111660c780a30d720a5c37987630a321cf40a740ed90fe249c17483c706521ae427485870dce214435383af01da24bc1c7884318220a4c0c78a030eee1dac37986150586116436946f3915e1ebc32086f30af21b8c3ee8a4b097a153a061c74b0db61ae40d382390af61b9c428825d04c21734117872b0ece1dc45018843111e20f41d780ed124e1dfc3c0878b1062030a2b5c3c70dce214407d87550323072c41b40c38db61ae419483c7047215ec2e6888f107a0ebc1c78145125e0a4c3a581a709d2111c37388510d4e097c12e8261046208d406182c30eaa15ac38640c38d7215ec2c385cd0c0e2eec30a8bd10e7e1ebc3208a6d0f361b8c04f85d70322053c37b84270df21c3c061879589b620d23aac3c700a603ec41b8521030903b6223857b01da216435789590aa2170c322850712da215c38786970c0e192c58f86d281db040c2bd84bb021e20d40e780ed09b6050c42b84df08821a5c38785c70c0e2bfc5cd86d281db03b4072871f10ae20dc3a1869711211d4640f882905d21db407d82c28dab15ec46b89230da9069e0d3874b8dca1b6a375c74311a624145d78bd08db71734234cab710c5069e12e8261047208bc36d857b0dce21442e688d70dd611341ff847b0cbe0c4c41e87ab0e1a204443188570af624145e883ed08ca11a42b685550356069c263885909ca171c24486870d0a1d2c421874314da1c7c059474b8d2e0c845f78949106e1de43fe81808dd715ec224861f08fe1c3a36dc5cd047208bc26c88d70dab24143118aed0c861abc21085c48423084441e46b187722d32335ca6d06b516be447883c8b1b160c004458586460ea45a64219843220f22acc91504b1155e0448c0c89cf0ca41e3892e89c320f4189890707c5135e4f2883c89a328dc41e44938d7a0f1c53e88a70dc511862ea83f310e21fac3b78460849700dc2ea83f3150a10dc3d188710fd61dbc125446184961292216c2fb04e905964848843106e215c426885907520592211c69f02c90e96062859885c71234245886c85c30b8c170418b831621221bbc3ad0d7a2c041978a4086eb11fc4f6409b8136121209ec58304a22e94537813c86e30d145828834865b0d14193c84110690b260248848854b080c2c9427d8a8221b213dc6c706820a9201dc03b07922f2213bc3cf0739093e2bd85d90b45092e33c848d171a07b2116c32d172508261f283e303821eaa102c4830ad9068612885830bbe30d20cec2391355046617d8990814b0294087849281f7016402b80958652309a049c83b116223845948bbd06b5012641d8c31179603ec41d8049012a024c271409581f60ccc41d8095049630c4116818b121a1b944318a1d04f606741f540fb907601240c5822d1862025407d8118833b0264516411d8a0e216208cc8570a8a046207dc0fb0233218c3728bca81f7286c2508843049620d447180fb041220f408c8205015104660668941109a082441e824f11c620dc250824b040a28b41f4809900f206740d0827710be189408c820d067e047213bc51107520c8c2b78203023e05943b8877910b2292c3e386b3090e25dc265843d10a9093e19185cd0bd6179c42a885f0ade0fcc16c420592822134471883707520f044d4807b159e2154102885f0bce256c3128a2d10ee11844e3870e841326e43168a371352023404c8276815309f462083e8812b20ec0c5822d186202a4421824f10ae01242db83e304120f344268323135202544e1885f11c621542b785cf07e620dc16c83a9107a23d451b862d03ce0232104c843079a213419189a910c60eac19388550412217c2b785cf07e623d40f382c904fd0c9e4e189a885930b242878bca85b30e9c10188f485930eac35d88550b9a217c2b78b5707e6163454688f509161234304860f1811093e127827884fb07441f442798a8a218a04ac5e70c4a025432f4205818a0c8c2b7869d0406173c1a7820514be1dc2127c83b186208b41f186e51521082637285e70906197432f85f70b5102a641d80a90126215a06cc6e509b102a641d8c3104122ca447788591616087442f818b009220d406c8a01106e031c52980a911d201e45e58b1517a6270c42a40eb8c222cba06cc83b1862082459488ef10b2087442f81e703161a8c199837306ee040c07580d910a9))) (q (ReplayFast.packedGroup 6 0x6a449081648373210c3738851062604b40dc820f10c627ec31683e310c2197c0cf86df08fe02640e9420f8dce214418982ab037206bc107825f10b10aae1e083e284bf0c844ce877f10ce280c37288451099083e26788570ee6134a0dcc6e71526214203ec00f10be1b9c428805f107a0c4c2ea885504c609842e68239045e0d7412d807d109a06e44698835041e2164357841f093a133c2e288570c76191412f83e707ba048c598425f8d7a0f1c37388510d4e06bc5758837018e207409b81030e56132c4578c0e841f000c42686bd078e0ca4373885106261a9c1ae812d133a1e04418820f0b8a18ec37185430a8e11fc38683e70ada136438b8a810096110a107c6e710a20c4c35384150992215c2a280e10932218c21e843b0dca197c294851d0f6506e611c85cd04c2098c007885f0baa215402f807d109a0f1c194883d0dce214418986a7046208d4117820f04be1a3c3438337115230d42e385c30016293442c84150c8a20d4155810f133a1324033878510ae20dc39884d9037226b212fc20f109a0f1c373885104be240400444c98912043c411899c88b706b41ee425f909a0ca41898005149a20d412f8859083e17141ac864500320aaa12fc99d0f0a1cc40058a8b06b220dc05a8a5080fb20f43738851054220d403e86e5162e218a03ec4c9062611fc32f862d0c5e218c22680c3106e01f4075c4d910ad01f642f869509a6145c063845b10b1017e007885f0baa215413182610b9a08e4117825b00fa097c02f883705f203ac41a853d8dca137a28fc68f0b062e7a075c85f01d62164280c6e509a503ae1df86b901d6036442b405f90860be437388510a3e1b340b582ad00be140461a841f0d1e160c2e28a250c8a0d645758a3e8a3f070c5b4450190b21b3415686e710a220d408785010a3e213449386e50f0a072c26c8c510f4a205c42b451f866a2df41d0831d0902071c32f818517d617f459e45018dce21440a28b4f00cb1ae419483c7075e249c48f838e80bf1b9c42886a70d121a343408ad3186a171c2e18aed106a216420a8645021e2bac02f818306b20624280887b00361b2c226800900ca1f6202fc0b501e6017c42b42f9922e218a12fc07d1086003c42f85d510aa097c12e826105f220dc28f8b5910c5147e28f83c70a7a213228fc85f0a0a14f442683af0a3e239422b453d8dce1c2c428451f90be184435c86e710a20ca41d784570586207c029887f05d2249c1c781450dca072c269817f10b2039408788348737190c22642f98a0a003c42f825f04ba0be442683c7075a0e6c43186110ea2115a1cdc2f9109a1af41e3800f10be175442a86a70b9a08e4117854510ae0e6c36b86890d02246461a85c70b8630ec42c84150c76151c26684bd8f9e1b8a1cdc00f10be151450882f9109a0eb435e83c7065214142ea88550d4e097c12e8261047208d43038b0909d2147c27984f107360a4c25e8a070586017407d86410a921e2c41786e2897b215c35e83290d4e1d9c3b4887f124e040c490885909120c542c48910873724bc3c782bc85f301f442182ad0dce214419a82f9077e218c3628b0316122f0c4ed42f980fa210c19a86e710a205ac28282ad001e217c12f825d05f21f543e6876d1042115c43186c51606181c58482bd02c60a241cd44578d2a2d7a17cc07d10860cd428282ad001e217c2ea885504c6097c12e82610b9a08e411a822f05f2215c4c98545106a218c34a86b90c221b4c41487090eda281c161805913590be642183350dce21440b584a105f2216422b847f0e1a301222dc10f1302276222bc4a10dce21442a3853d099a1e9c20a88351606171432681cc85f330d420f84d30d12160c2e2853d128e2f5c0b1839a80fb0ab4007885f0baa215413085cd047208bc19082f910c601f442c8c35083e2bc4344868f0b06171431d8947099e215c26989170a0a1b7c41b88950772034c3b8877905d222bc3828457109a0e8427b8bd688af1a9c1e386bd01f61b8c2b0817680fb08e42e68261001e217c2ea885505f2218c03e83758a8a215a03ec6e710a2003c42f82390b9a09842ea885505f2218c1908263046212241ba807d09be1ac441b81c30a8e115c3ea877b13be1afc42680b50d8a26c422ccb090dad115e35384cd18721e821d1c51f0a5e11321bac4a1106a16dc0878b8085f3217c34e83210dce214435c8611112e0eec372877110d211fc3e588250e1a1b4c28284d90ada215c26984df034f150c42c87a71069030e36481cb0a42056c0c28c1700c6274a007c6db034e08e4373885104be09741308231046a08bc12d874b001e213406180ed907a0c4c42240c3909a1b2435c86e710a2173415680ed0186058442b869705f2141429084f7106e0efc36988290ef61db44d182bd10860a2446742f990ae0be41ba88cd10850dd61908949074621a40e5882511b620da17cc0c3055a0dd45a5884304520e8c0ee870d12da192c32983cf05f10e8e190894907761ddc434876b104a0b0c46d805305310dd60018a6d003e006c4218321129221a441288db106e072c51341618af6136428e849702c210342d1801f0971058628e86c9088e1fec24a84210e16171403786450c9a192c4b6856d09b6154c02889ae81870ab4364857b0186210c608832112920eec3bb88690ed6209415e86d3051214144828bd10046) (q (ReplayFast.packedGroup 6 0x21541f9852910c6030441a80d50a0a148441b80d3095a30c415081f2895b034c34a8611040616643748777095a21d456840d5818220d43e580d5109a30c40e786710e1620da338c52910c60ef406988f70a86154442c848916561d24338818a91ef15b424188f3103a196206acc31064614a443183ab018220d434a80d513be0d2c1ec80d311cb2b9441b40d5818220d41a2858701aa24ac41d87398632239206ac869104a1ddc43a87790f8e14a443183ab09d21a5433983f309aa216424480d512f10306174887f07e613a4008852910c618d437380cd15b6214402488490642203c41b81cb01861964290884d07820eac35d87c114c20e3c2e4838d01821ddc0a2814f03ae061439c86f100a62bdc01686fe91eb077c3bc87770f8e21d4255859691db191432b48eb8cbe196c2f68644907f031c062883e914b154c4524677871219da474c28f052621b237dcb39183a0ace357842080530fcc35e82b30c260ddc06d80d100521bea472c1cf07d5238e3b882e909cd214e18c885291bf276446ec4d310b112a6254848911b3135442c48d189be215233bc04910810d0e2b8860b0b21036e1c68b010516036a183c0cd091219dc4db406186860d040308008838700d452e8ae081c70c1c1f040618dce070c071885107ca0184479440b8d1e00544eb43958d1e167c205870e80c30e5403048cf8c8a1a1c347824d0bc2170a0e1c1c3186103ce0798836918f23cc1cc44418882050a37cc6bb0f1a20941c6838f0da60a2c0a681490df122c605a80e512f620da457c41f061619344f985c50b06095209cc89702722922255c6790b1212aa40ec2031039229e5ed80788b33034c2cc4763888a1d8a44fc30d07d522762b4865c8a5b14b441b48978f6a224244ac84d03fa3092413c96d0cb10bfe4138208853b299414e8341176a2c7417f82d08c070cdc301418d878202a2057c57b0a6a287452986f5015e29b205dc037070a02ec0c6489186221b5c37386c110a20bc448c476f83f218441df896083db1fac438876f017607b2447c3cd0cb122365e6885a910b15b43d5855509c921ee2b6855109c921de04e89a890c3190c46240f581ea089434786ca908f0ce407086ca908b11ec5dc483d8f5624ca418c3c7175920be19088488e4b282439247178e2e0f9a407c0cd0a2e0ef4253880f10b51be637c8bba905708dc4f040d581aa292a31ac61107e61a5c06682030dd22e2c33e86790c6a2b8a374c2030c221f243e2877b10ea1ba457141a3819a0e040d141f383e62132413c8f303a23012411c3bf17f51d3617983e88e8f2b1c3d3471d83f21af42e8856f0d3608e41c28a7d078e0ca43bf87830e8e1dbc3a68aaf051e1c72339c60f07f2145433985968ba7174c60181cc903b18445f94809972e1e8458145d387ca25cc0e645598ba62232142c5590509201e062884681ff01cc4b38bdb01fe2c823fec5e716b51fee24680bf09511cf61c2898484431f5c25c873d04420d623eec6950b2908861108c548f630fcc01b86970eb21d7c43887eb08c21dbc39887b114aa29cc28a80bb10d91f661c289f68f371b043cd47d18eca2e42178c2f11079030e061883c855b0ab45a54161855a0582182c30510791f3e422883c844b089441e47b5962e20f2046c08d10790a86150883c8f67293441e42cd859a20f2003c2ad000d04e615681388f430ab45e1479b969220f23c7c8dd10791dce603883c8ecf0ab45f54765855a21ea3aac2ad15d11d461568b768e9727ac41e473d920620f22aec55d10791bce5e3883c8dc725c441e46db913a20f2365c98b10790d1e156834682c70ab40b146b1937220f2341caa1107919fe1568aa88cb32a5441e4641954e20f231cc807107918de413883c8c5f27ec41e462d855a251a314c9e910790f5e1eb883c8c43234441e406380c620f2163c2c710790c0e181883c80df0ab4037429f853e20f230ec6211079186e156863885970b2c41e406780ce20f214ec29d10790c36186883c84570ab41154229855a08a2036c2ad00d90a9e15682a685530ab41544617910a20f2169c2d3107901a6034883c85a30b4441e42d585aa20f22fac61d10790c46316883c8443088441e430f861e20f210ac21510790bfe188883c83ef21c43f584a90cf228a2018c03114b9063611c8037101224e4139881b03ee2dfc17f82fd0de2063438140bb817626ea2c5c3c1123a23ca103c8c70da507ce34f86bb0a2e129c3e487c30ef620940f9811e814f0cc40a580b70922029c3ea84c283e707cc2c588da83e71f0c41287bf03e6081c34f80110d760c8c46d83150c12183c171429b8fe61f240698a14832f0a6c41e4195832e0652167c2cf1079176e0e78579952620f22b5c47f0bca197a180c8310dc501c6038830086270cdc5b342f18c6e0c4c17889fa8ac319fc25f454993520f8a297c47f0bbe1c32294c9170746186c2978c0085b30c8c16c4223844620f2291c2270bb61dd2267c729177510ee480883c84c318a441e425f8d021a1c341849510b109761e88c4483732b743ce416595ea256c291881080fb0c7432c405f90561b8a007c26304ba09842e682390dce2144007885f0baa215402f883d00fa210c19081b9106a0594107c53d10c5059618989fb0c5a137c2a288610cae197c36f864508f212044aa844d00f20f9c27984f107a2) (ReplayFast.packedGroup 6 0x3740ab88d7120a1c3c5738186801b215c55b88630d2e0eec4e781510ee21ddc434884d10fe1c043b58825135617240c983c10792003428782fe801b07d41dd88370d721b4c3728615126620f417d87e104d60a2400682ba84cb15ec292870e81470ca41e386b90d4e003c3c387930eda204c1b580fb16020e141328269029a028c0a482c3099e045212bc6b91602053419780d1017e272437b8bbb140d0896409880b1825078e46688d314d90546409880b12bd04f609e81e309bd04f621381510b0e175c40087970836200c09e88490d4e003c06b88570dce20d41c2822510b2043c4e589530faa1f3443187090f0e21c4372836706c22c3419583cb07922b742d2422584b627142808862827b099c2e6815104ae2e9437388510af6109c2c380d70bae200c3cc813d0b8219b45d8864b001219843ba413d8af60ffc42c813d044a13cc27c82790c4a218c372852f08fe15b213cc90508720e4c4ad8a30827b235c2268bd1120a190c09e8bae844b2e942bd8431109a09e429484df10c608943468372844b215c41a8489174a15ec213858704b61a4c37a8a9b044a210c582800b04c216dc1d588ff03ea14541fe82ea84f32e942bd83790d2608943128a3084cf17340a88ba50dce21442bd833f04f2099c2bd83ff11ae113448284390c3d0de61bc8a3086e715ec1ff847f0c3e113429584f518910bae42b86970b6e27044654279867e05445d286e710a217342bd83ff12761134133c49f0a561a4c1bc84f510c61b946254257974a15ec20f89f30cda095c0048a9b093a0494349852b0bfe178a12bc57b13e6107c20289050b46192c33040cd8642003c1c480cd021e284c133877c82a31b9c42880d70b9a09e44a98863080e1b940a8415d82c621320a8c95310c6215c1b9815102ba0efc13083d90ad5054623f883702a2189c13088d709a6148445e855309fa2f8427d8c170ea2180c512415196a215ac1b6800301ba1eac1ec81510ea9057642b837308fe254c431825b02d6145c1d28b510ad62b342d0859f06da0bac32a83390f560c2c1ec83ff04ae0fb443585ff09be15b40ae8835035606b442680c7094e0dec3df884910fe2eaa1d2c5170d721a5c30386d3104a1f0c26983a510b10dce23f895310c61ae434b81af039e07044b681cb106a1eac41b80c70ad6197428b860704c2186456185a905ea0efc1b986d31092207c414838510fe1d1453e8175109a05141cc44078dce21440f182a309a61ad21d2c4df161a20d2151ca49106608220aec2ad089a0a8c0ae436d89021f9213cc5cd08d214f442180d71212215c37388510d46173412d883506e216dc280842510b212243728279109a0c8c1d58a57157a2fbc4db87710b5620dc28287cb097e072c2a18c5084f3096c23f82790f560c741ec81c103ea0eec4a687790f8e2c344ec88cb106e14141f681530886305c025427988fe15ac32e860704c2186432381f50b5201dc5f98247907a20da112c68f143e2a6a0f1c9531461057e4218b05074904061bf810081af035c26c86e504f1040652281008243187411240d78a4e101c37385cd04b6214456b80d702be1b94482840d17a215ec059865706da0f6421082290d5e076c2e140b3920a10345e8857b0c8a190c31184970a3a0e4c241864f00f2141c25b842103c62e9454d8bb1024213fc05941e3951e1a0445280a882bf149c2e68ad701ae24142068bd10af61b9c428825b042629b462a824703c6147428383930ac61084241836d0c8a01e40af850311921a040908a8e86db195c2e285c1174a0b9a0f1c9050af6188c36a864303c6170412fc5070841091e29386e5080d078e3408ba503c218120e8c3af1099035e29388d7092e098456b86e710a2101c2e681e30d0e1a045d2825f1092003c06b81e70b3a07441098bbd06d90746424884307b6074206bc84904c2160406b884303ea07464d1877110fe26ac08781618dca1e5206bc57b0b46103442488d710aa096c37284db00a220d401b80d7109a21bc3ec40d78af6168c20682610c4e226c0b0806f03c2097458e87ab03a2035a0f1c52715ae1b9c42884070b9a078c123842086db12e4372851c83c7235c2bd825b0b82171c326864b03c62a3c2e5836d07c5172e24b85ca83c715ec2e0864b0c8a171c46b84970b4610340f18a9b0b95078e24b825b04aa078c2e5c6930a5613d43728c488b0321241ed8385108630b441a452790aa175442f44078b9a2b5c431852915ea18940b284070c86026c30f407d890201f2292c627108a11ec48287ab0e1a119443e44ad8a4e20da218c33b176d0a5e292883683e729dc43641c58776273a0e1c38d071e0a5c0a68762831f0ef41d58b4f106d030e0fe83c1186214a443185810c861ae40c788f3109a280c06a87710512030c43f86050b921a044a5418f89060c7432d40d58756238c50140c38bbe21542e686430b0207f419085ef00220a2430286810d8e21341d58a030ee21de43bb887f05d21d3c38085c90fa6258c1c7822f0462063c05185cb006a105413a82fb0cb611c421883f703860002060c0d310ad018625080c10ee2030c05a85b701a620dc0e2852101aa15b42418c3103e62134364806102b62df20f9c9df0bb5035629084fd0305030e3df877110aa0fcc29488630f8225e4426885909aa20d431a86e710a2129c0618b9a8183))))) (q (q (q (ReplayFast.packedGroup 6 0x165433d834d05420dc227cc5290c562ad44be87c90ef6034c101811f0b3213b642685d305be20d2267c063030913262ef8c42858f06141638398897f07f44968af2896f105c219423d847a2782255c5050ede14b224fc87f0f962b7a24ec03714ea25ba0e9c3c90b4907260e484750ad905ae0b581d281f305ac07c406f82d601ba035c16b00d5059e0b5816682ff05fc41b4185830a20da0c0c181106d060e0c188368393072441b44998a6620da249c531106d11d62908836837b06f441b406380c620da033c067106d03c60788836838f071c41b40df81be20da06ec0dd106d0396072883680d301a441b44698a6e20da0adc15b106d05f60be883682ab055441b415382a620da0bcc179106d05660ac883682af055c41b40db875a036a1d7c3af0df10c6e1c287b0807307f401c4095875a025207fc31b01fd092e34d824a88c31a5423041f78d3607da07dc3ad01f5119e34d8abe83471b9c0d1445f8d36251221cc6970cc510c6353859a884b0d745a142258d3e089220dc6970ce510463518492814f0424053429b83fa0a6a203c3ab11150ff635588b6874b1a5c57743818702306a132c51104c90e5e34f8c1287071a6460c429d8d521562108c21105390dee34e889486f31aac45142838bce0a0a1b9c49908210da606988e686cf1a7c587433f8d92220a114c3890451072e10a81ca833b0dfc0ce42f188920bc2166c34105990cc62bd85228657176430f43098bce13b204bc5e10611023604b808c85d71a5c5ea42e7861e1d2a090c57d02410b7e1a28676859f0e0c42842cb85be17ca0bac51917bd01660ba817700b2290215dc47b08cd0ab61438357002e22a214acb2906b509e610183bb134609a6444845684cf181c30886d710c5099606381b502ed098e2248726810b021423a4229818a25d20eec8431092210443941d9865203ec5fb8c2a83970c3416741b98e0622cc3788293066228e2027c7ab063a013a04dc09b0ca906265aa883681df1a341ac40d788761c7c3d9891a817f062441b40ab87b620ea011cabb173d00363738851004620d407780ab04b6003442f85d101ae2844293853d108620dc42b85cd10c604e429488490ba6147c353884d0d7a0ca446180bf082a064c0c386d70d1a1a04547835283270c2c0a883e2830f25541f5864d0b8a2a7c173835282a3191417985c4817f151c2448511099a2b242b087cd017e0344438815081df02ac41b8023106a003442f80d710ae1b9c4288527084e034c55288490d7e1de43e384df13122192066c3a7020102ae0118835001a149c0c984de80471b9c42880ab030e008c37282fe8157096c2e686e701ae0034293885f0ba2033401180ef10920e1400780ab10a102b6421833510c62e5c58189db161102ae41b884910860cd4096885705fe19a442c86af083e06e405688f3079e120412a8c350d120d4c1aa8661001208ac05583a105960db2056c2ff015a01d403b830b03a60f820dcc58314422a3c1ad40ad866a095461a868906a60d5400f80ad001103be42881b90545008e066825b001a217c2e880d70dce21440778023109206e637281399086218c0c381388047035c42b800d10be03bc0df884d001e0e1419483c710261dfc3c2878b10e21cc40dc8a0f004506fe288850f030e20da011c84d094e0fec3728863030e008c44841b9818e20dc0c9c6e5030f14ec43141518cf215cc2b885890dee286425240ef909a1af4006885f0ba2035c50888570dce214429384270a5e134c51e885909122924424800f06520f1c1c284c913ea03bc20d8573037103be244812d0b3627d43bf887109550336096825b001a217c2e880d71422215c37388510a4e00441b885b703fa03bc297852909a6218c42c8489019a21240a8884d157a16241754151879a19641dd8611103a0bbc41b8777126620f43b582fb134a1f82077c25b01ae04b42db86e510c605443da83710a7620dc4ba87790f8e035c42b898901dd054612d800d10be035c42b812d0b6e07f41b880111422213435e8323069a1dc43bc87c709560c5424480ef90b2035c42b800d10be07f409685b704b60dc400885d114221b9c428852709762bc4372886301de0d7409e884d0d7a0c8c1a687710ef21cc438287c7141e12ac18a8151106e144455c81b507522dcc09b817515061c941318b25052a07620a8c6df122d04f6362833b079a2e5c5bc839681df096c006885f0dce214406b85b706e2174429385cd1092003c35f877110fe204c2e4884d07822c0c45783e2804730ac41b400d8dce21442e6800d156e218c42486e50545003609e86e710a22b5c06b85cd06ba003c00683db070a210c41a88d301dd003655b8863001a064c1df88570a2e1ae434b857b0046181c46b86d3103e20a443f877b1026273c4268843066a0ab45c34023801a061c3d582fb156e218c0c988570a2e05ac34b857b10aa096c4c389050e1e079c1f6802308ca117c0e588350dd606fc4218229000e054437281dd109a09942b68c4f1169072e01b80c704d60da425341878af624144ca870e801b0d7441b8187001a064e2bd8682830f0f6c4218a0101df29b423e400d906e2adc43186b90af600344218187109a0f1c1948813075e1dfc3c5838f028a1b940e5819301de037453688188327060c298852111ae1c3a0c3c57b066a2e1c5d48a6d055a) (q (ReplayFast.packedGroup 6 0x73c10483eb01fe1eaa0bdc46b0a5205ec26d853e82f714a443185d3109a1aec06b80771076181c282851d09be1d9c42b88550d2e1b4c40f8829104a1db43e182e90a52218c34b84e9065213543fd88590d5a12244ec8951094a03441f683ef0aea093c1e381e704ad059e41a8165907604fe1c5838510a20a8c424413d89621bd2098c2ff08d614a4250853f024e1eac1f589d101dd04a62f58b7b0c36199409f8620824f082417f88570a52067c1f585790ca21d9c0778125957608240cf83eb0632137c469847d0012007c3f1412384120a8c17f807310ae11ac30385050a5206441f585790f56069409180b510c6216403b86b913a9048e1ad817f003601b207fc4df01ca1f8c1ad40ef8c0e03a6431884d07620262039c07500e60f741e140c188d62c741d0807309ee05ec1ac84e50a5a059c22686190eca17d204cc86310b220d435c8b2e812f217c42a883b049620d203bc1d110c5016619b80ef09660d5a025c84d074e210a020c30b11d900f62258077054e0972012c0250d861b5c188803d004a1b0c02c86d909e602641f583e3033e010402587a1012e19142dc86f507b9025e02c803d0132177c21e865c80830fac1f1819f0bbe030432e843f012e0102060c6450b7e270c03c404b8a5201642a280250d8600f436c84ad0132107c225804b154a20d409e81228097016401e841f105a1514294804b039a030204cc0250d861b6427984f7095a0c4402c803d083e112c2a2882d0bbe14a418c831d06161eac326809901d203fc5d280c081ff03a407f85c30d1e2df4599804a81ff03bc33f82551816048c41a40e981361a3c3438333066e09542e1409b86a60d543b2801f01f102663d5830b0632009436186d909e612b42828059007a107c20a882d0a8a28442948aa50ba625541f281a9088202d4025885701d2234c004858d066e1a4c35088590a8e2b22025c09910760f6c421403d804a1b0c2a28059105a177c294803d0f1e1abc5d286d70db212b40c984e30ba625541f583190c9a061c2e28099045e026c41c40418902194c0b2403d804a1b0c2a280590db213cc278803d009603bc07f80411242049c1b787ab07c5048e582809881ff01642ef819304a903be2c189e2809700f42a28059105a093402580ff00f1012e18c80ef115900f601286c30db213c427986d7088e151402c882d0bbe14a42e286450c9a00f44c789bd09c6248409480030246104c453403d804a1b0c02c85450bbe1b5c2e2864b0b8e160c32286d909e213cc25685050a52012c552883509c606d409289210012040c5d18661007a28742218b05107e0fb4098872d10e2129c42b404b804a1b0c02c85df0dae171436c84f70b8e1a3c188844b0b06191415383a10c9a012c0b2c8f900f103be0cf83ea8133215c42c884d0b0a210a025c07307ba0f8a012c0590bbe03bc012800301322b2c22684790c56118c1b686dd01b61914232844300962a9412a86d70d121a042e3409980b2177c565844d08f218ac32a8b790d6e1b1404c40ef88b2160c02c882d0bbe1a0435b86c50d82113423c862b05e20db44a780db0caa026433684430b8e2a3c515822f01de033642f809b9076213442480cd1085026631d854500b214a420a841f013500962a280590bbe14a4004802501322b2c22684790c56195431d8b790d121a0435b86c50b8e105404dc09b10ae216442688490d4a151c26683c709790306421885f10ae20ec41a88591466212204dc545008301042944099813211e45d040998bbe14a449e844d0c56036c32f8c1f00832a94271402580b220b42a285df0a522bc420f844d08f218ac55a84010caa110c33080db0cbe1914012804107b2026461a8255143a012441a8b05107e210c49581b50772265a04cc68917ad01662a28058812b14a429a81650c4a176431886430135016602c8855012a0264060429b8896056c0b18b7d0742071c1538a47030502662238811142214a442f883b03160c6414d80db090a02641f5429b86420c64294885707e60c4409c829b11ca16da14dc3110406181c47a81df8642221c1a783a709d904e610180d312f60ee448540c1812a016436188431076012444b86d90dae0c6422783eb027e0f8c0cf80970f420f7204ac85500b21b0c40886cd04b6149c06088570536077c06880c71086217c09c8835112e0fcc42485d304ce07e453f884d0f1a1da41d683c7140e025214dc6cd095a0be20efc52910ae144442f889703f2099c55640c183be0a84060885710be2b6c14d834d106903060ef80c1054312b436e41df8c0e0c440ef80b51422217c42b85b707e6034c4b58af3095a1fcc55281830ef60f6c0ad895f1099077e303885f10ae0fcc56d81df054220d20fbc8970db21b5c282860703ed113e18c8a5316ea0fac1aa83e3119e067c1ee4059959601621a6c77b05431afc0dbcaa510910166150844d10ae0d144088a110a521b34227862b131a2de457e8ab516061a3435b885510be213406d81391076212402c873d1069016642f852906aa22c43df87c90f8a0ba43a2887500b1036e2f0896880b302d444b83ad10be0d14294812d154a1c7c555884903aa149c53b8329078e01640db80da8543215442188571022284442f844d07e614a43158ab512fa034c3e487c50ef621d427c82f1122e0f644c6846d0cbe0b542e685e103ce) (ReplayFast.packedGroup 6 0x5a603184cf02d202fa12ec2491779081e34a80c70a2e0fcc103424d83220f9a125c037070a1d643af876f0e6205c60878171137d091e42f88550a4e0fcc25f420981ae20d20edc3610cf6003c4cf41d990be1a6c293885507e62e9c3ee41d1816a060a0e6c153058d06de269855a83531b14404412789a220cc093418b8ada018432d418782a6091a091c0f30a5a088426c812282f711a403480be827b2df40a98078826313440de81c70c6e1522094c46f00d5049e1f183e5060625b204dc3330135049602288f282470bb405f40f984061bf2030c52910c6018446b885f0d2a243c09486070a0a30c402c8855007e210c1dd820304f2092c37e85d5031501860948c3100b203e401f885f00c2210a07cc0590a52218c09486070a0a098446b851d08ea215c07c803f108503e634b83bf01a6032c434882516b9032e43989750591016629488630252181c28280591086032c13084d90776137c42b8835060e2372065c52910c6016460888430252181c28280cb0a3a1d9c26f85b707b2101c077c7cf1099032e42f852910c60164421812908d6181c282890f089a0eec2fb821709a6216426f8835060e215c296826902bd03060c88a5880c31474030885680b3136442b84d30262048a01fc03f0e72049a01fc03f0a0a14a402c88570a3a14b404988630d72235c42f8855121e15bc1df8bb280b300fc35181670252181c282852900b2098406080cb10c6235c41a885510761a5c35c8475006e0efc063817b12521b4c04c8b2f0efe1fdc39687590cf2123441280bb0266127452d8849073e1acc16d872e81970c642f3821d17ca22e40c940c180b2186401f85cd15ae00fc0b3846b1076012418c889d0499016601f80591336217a02cc03f0252181c282852910c620d442f88550d7215bc2af83f308ce1fa43f88a8d0cfa21fc3e380cb094e0a8c063884908ea243c4bf80771076162c162403f88d614a402c80c1007e1944077844b0a7e095a077c46b089a016442b80c1007e1764294846b0c36176c28281290bc2173427884f308ea03bc357886301f2105441a883b10be215426580c708c200dc081875a81f3218c41a883b10be215423083f3006e29aa077c0c1007e1764294846b0c36176c02c885705fe03ba070c8351076213442a80c713e1030602c816708d614a423f85df0cba0f6406084d30ece14fc09140c18bbe059c02c885708d614a430c857b13e60bfc26f844d01de11d201fc03f00b2215c0b385050a520bfc2b2865d07b2030443186b91076217c42a80770a4e2d8a060c1670aca197401f80590af603041278819004200145438357183e1a1c2e140c182ce159432e87ab00b2089c092846b0a52030423a88d6818315ec29f80f909ea29ec35784e4807f01640b3846b0a520c6410b82570cba14fc2b4844b0af2073430d803f050e093c00b819280b3059c0608059063206da02cc18700b20ce407085f50c321d941ab40c1830e17ec02c83390bf2125409e85fd0bea18642ef85e10fa2030202cc13d030e17f42fa85fb0c32016434386af03b206a42ef84db018303040e841d984161ee400441a980b21abc0b381a90b8a136421041d190762124294852d109e218c42681290a0a0744007881310be1dfc410845683a30ca41e38129106a217c42c84ab17f106a609e81670352307c0db41a98d0e076c25a835680b3016426c825e80b304f40c385f90bea17ec30c893b1622173432885e1035209541da8058835308bc1798bcf0a0e14b409485050a5221242588693063e0cd4218877f10c620ec3b7885e827b061c2fc85fb027902a643b80a8830f11ac28e844c82f721c4410843881f303e4189800882cf30c40c3884908d617dc226851d10ae11d427a852902ce186c3268649025214140d4883502f6073401f41a985fe2134303852910c60efc35d8b2f018e1a5c36988250f8620a43a2881f05d221fc19485f70c36161c0d483c7102620ec4ab81d9045e032c5c74187854630c20b3c16703a230c20b3c2f7041230c201fc28716322e4401f84db04b904a6094816708d617dc0c3844d09ea06a20e8c96d0af106a62fb844d0c92193429481cd04fe0bd4143864b0c8e30c4386820b0b7a16ec2bc861b049e29ec00b8008830f061c0b383270e7206a2094c18702520c9c294846b03a2181c2828863089a210c608851d08ea215c06986b911b620943e184a8835321241be8850825314a4235816703a2073409481a9163230c42ed861b0bce136c10f8c3f04b906a6294846b02ce07440e6812903520c3c328861b050630fc61485a309b6137c207425d985220620e6c21d0c360852094c1d10352061c0b3846b0a52073418c824d12da15a432e85e70252186c17986b0849b085c18c852907d215e430d85e7043a2dec0c982f3000a09620e8c1a9030e059c2358529089617ec2fc81d1049a0c9c0e6831904ae14fc28384b509622b6400483390d6a1a4a12bc19107d509360b387391861092e431885510be210c22b873317c5085e2f5847f1181074661881d10ca2159c1f541d1800a06a40c3816718620c6432e8b270ad21d3412c41cd859e20d20d4c167035217840dbc5650cb906a610b81668327197414384830099061e0b3825b0091049e0e7846b0a5203fc1f587ab09b61354093853e82cf30c441d8167036e0dfc421817b01ff))) (q (ReplayFast.packedGroup 6 0xfcc30882a301360594424883b03f2149c01b85930636205440d87f30fe200c417e87090e9e27bc05884bb09c902c620e871b0f3a2b7424e40ad8c22173c2af88230fd21fcc151809b10fe1c243b08849017620ea052c02901d600a403a812d00ae217c30886cd014a0efc2698098814b00a423f8c3100ea015c42f82a303222124353809b1076059405285df09a6216408780ad1892150c3d387d50f9a1c243c387eb124e213405881db06c902c60c883df07820f241e5818703a21692056c02900c2124c23a839b0991029642f81f9005211fc61880570c221a543668881136a18ec17d865b07ce062c3b381ad036d026e18c8256810b156c1024075805230c441a8453005200e403a80ff00ae20ec006885f03f21b342e980770c22145c22b88250fda164c1f988d080eb00a439c405d85fe0c6423f852f042e214c4c783e902ce191422d856c80af00a4025c52910c500a637280288057289445d8294805300a441a86e710a200e442f88630a8a00941ba8a11009606d402b825b0ba20214015809b109100ae42f80250ba20d1402580c70d460e1411c871d109a02b436283c104ce07dc4fe877f0e5a0bf41b1813717fa00aa02bc8630dce2144025883b00920c641f583e30352067c1ee807502d5012e48b816f0d822282014ca31009604b4373885100720d1442f8545155600941ba8a1103f2174c552856f0d4617440df884d10920eb419483c700ae039c25187e90fe21fdc3d182e906f2017427380fb0c7a00a202bc12d068a2aac11c83c706520eb435e86a310be15bc02b87e910fe0ba43fa822d062a0dac1c78a170912052420c879f0229015e35e885f025a0d1455585d10d4615bc0fc8b9903fe0d0c309826706ee1a343c683550ff21c8c38f81d5155d012e01c86e710a229e4058403980721ae442f86111086012c1dc82030d3a029412d80c10dca015c41a837102be1dc43bb886910fe1c043b58875104a281c36988db0a16146442b84d910aa149c01b8a5514ee0a941388815166e1ebc17e87531166090c0d883cb032a042c0a3819880af1b9c4288843009600e437286b910be2a94424832100ae114a060c6b910be0ee43768b450fe6144c28b877b10ae08a43ca40a580721ae442f86110d9a012c42182030d3a0b24024832100ae215c060883503e20c9c3b887790eee1b9413c87cb0e621dac43a850b0a32136442a81050cf202942c841058772217c34e80110a0e2164212810f01f31b8426040a5818a0c841dc82030d3a004418a859708562ff44cb8133036605cc052870305820a343d740c190be210c02580390d720b24190805710ae02e637284da80af184406988db11122b8a01cc03906ea218a01dc83110bd00e6431884300960ee442f82030d3a1b9c4288529004a14442b7803b0ba2015c42684ed0b321de43bb87050f8e21d44c48b9908be29dc42c8613007220d41328a2304fa0ad433e83b2807304b44a180391091015e42f85d10ade034c101869d023e0b643b8877707f20fec0f48a4b09de21d424681f28077217c294884300961b9c42880250272144406983b904061a7416480490642077c21187710ef221fc398870510ca20d44208bfd04ca2dcc5df80570075012e0d388430096217c0dc825b0dce214442b86e50322136442a852709b620d41b8803702320d7406080b90cf60c8c5f4884d0fe60f343b0824d05f6205205cc69d0776184407c8037040612fc44c83f707e21dc43bb870110ea00c4138881517d229dc52a82fd0cf2146c57d8b7109d6041405c871881830eec30886ed10ba1fcc1918761109a20541e680c0823320d401b825b10860dc41dd861104061a740088849105e071425f87710eee0fdc43f87010062205408c8a66834f1b9c42888430372012c0d388490dca064452441a789420eec42f86110d3a1b9c428837f038a0c843728279048e1dc40c8850509be134c3e581a718a1033640b88588097218c1ba80cd10921b9c42888630372096c421885f004a2a942e8883506e228ec1fc83fb058a217c2b788430d3a2134025895f064621743b8860b03d20b8c52540cd90c606e41ae86e710a2096c0128239058a03320a9c3e7073a054c3d541b98dce21440dc819116c220ea15fc8dd10a906e6518884305921b9c428883b0632012442f82030d3a14a401288e50a8a15bc41a832710ae16dc0dc87710ef21ddc3e388750a1a150415f82c58d8a05ba15fc2e910fe210c190885f04061a74008884d00961af41e38927071e19bc116832f14c22f62110c0f308d2102411042b9852e13f40c1417982f20e62078c0f100110ade5ca89aa8073034c2e886bf145e1dc43bc877710fe1f1c380887508be00e20a1c30d11c902c64b580e506aa2dd41ad83370456005400d8143017e05fc27b80b0854f0f043ae42a186520f145e4427d8a22031c3fd827c83e3210c164886300920c9c4d141b990860b2419385b7110d05be36b8917095a2c2209cc2030d3a144409c867d11e102162b78b3b07e61f243e2874510ea039c2c782b9056e099202ec3f30a2215bc2af84670fd21fcc3f887ed0cea122c24682e90eda1f1c4bd80d100ba23a41c8838d054205bc0a482e103e20afc04281b880bb0174239845c85430b040b78390850f249414241a3909a2164421884910ae012c0d1428397ba2162134c30d0499) (q (ReplayFast.packedGroup 6 0x2134005804701ae210c05388630756025c4958a0310d220943bb887508361dc443f892705d20f1c04083230d7a1a6c28484df01d6091a053c00b018202060058047109a1b9c42881cf0102134442440818016011c06b88430102012a04bc00b008e1b9c42881cf01bd020642f869b01a60e5c28b8771080e0ba4304860f010102360e68636808f011c42486e710a2002c09340478dce2144023819100161dcc0464067817e060c034806702ae056c22680a70011023641a86e710a2011c0c8884d078e0ca40468061012e11fc2b684d30505025e005808d121e018407380b7007e1b9c4288047032221ec2388096811b213407386e710a2002c42f83d901da11fc046865f0ffe177c3c38a7c81db1b9c42880470322002c1ec83e701ce096c1ae80b7012e11c432d865f01da17b42498475073503b601f887b0ada03b46264097906a215401b885f07e6149c12d8097086e14543d487a30e1207b2076c6e710a2002c1ec856d11d615541ee40eb8da219ba073c6e710a2011c0c8800b01bf227c41d40c1893218ba056c00b107602b43208842815b20d441d86b910be1a6c3738851070221a441288db0c0e214c42a83f3101d011e00586e710a203b442f884d008e02dc056884306f620d43bc8adb0f8e2c3415f40ad909a02dc1d886bd10be002c10480ad165e081c15f40ad8016082406386e710a2213405b83b10a2e011c42f86070c12183c15188490d4e030439587410eae037c3c6878112c6249c40980ad001e08c45318a5b1341037e005820907621b9c42882a3109203043df8b0d10b2145c06387e907b2139c14482d103ce134c0ec40c186520f1c35386bd001621fc1748963102608c40e140b780160296431879b074618ba023c85f0d36012c28b80471086034c3e084070ee2182430782e901020b22023c3b10a2e1af442f869b0dce2144005820910760854164830d010a1b4c103881f10aa21fc174881309ce08bc144862103960b4402180470251021637388510016181c042408186460ea435e800b078e089427382dd0101023623f865b0cbe18ec4d385de810b085418686b1011a0faa01fcc3109b600fa040c1d7038501c64798658807f136404286b9007e002c03888430412029442a8081109202dc42683b1023a02ee1e38329070a00dc08787d9133a1dfc3c2878b0e620e3c0b68134816f002c03886f310850206529843b177901c60058081026201c2054c9a9090605a42b64071807e20d442a8037071202040c8800b0a5a217c0fe80110a4e021435c83df109220bc17f884d0756280c1e380d502021dc43bb82dd10fe0ba43808a61071e0edc0388145010e060c05a89988103217c01f81fd0a4e021435c869507be002c1de883510aa0e24062803705de1dc43bc877705d21cc4382870110ea0edc138822f05ae02041ae80a9109a02b428c850b016e15bc1a8823316821824520844513fe2ffa05bc50b0a32217c0fe86950d9e164452a85710236090a056ca8300e206cc5e240a9879a0cec32c8827035e0f5c09786811469020601f885f0a4e02141de883510aa00dc1c480c503fa0bbc3bb8701076e09c416b82fb10d2209443a87790e0a1dc4174887f00221ae434a83df001621241908231015221341e38a6100e206cc040817502ee070c3678a428153002c3e7408580160212053c6c70599029600581910245026e27e8a4e810b02144314093839e227a042c5390c5d01d606f80f080af01a4226403f907630c426d804b0592024c421883500160c3c42f86950a0e216412b8039877a201c153842480570a34148887880531c4c0e9401590762384015400b80ae1ae442f86110d2a02141df800b0a0a1b4c39980c0801700a461880a700ae01d40528855010a00e404d8857007e20ec29380ad10b202ec4248333174a04b419e8bbd150e1d94095825312da08bc115801b002a2ebc01b885f03f212e4243800b0fe61d8413782fb117e02a2005c05700ea029442a8085007200a4618809b10ae029c01f883b0a4e02b442c80bb109204b419e8bbd150e08ac0058b07109a217c30886b9077e07e407386a50d2a2fa453b8a550cf62904060850b14e202dc08487150e221e443e680f906ed030642f80a510aa00e40148c310136215c053803f1076015c5f4867b0a4e1a5453b8075010a02b442c80bb10920ccc5d2812d067a2ef454387650256094c117822b00162c1c42686110d720efc0fc80e7006e1b4c3b7881f0eb20ba4137837705f6063205dc85f0c221ae41df81f901ce1a9401b83850496043c0608815006202ec33c857105fa152a073c6950a320fc45f386d281830e1401b83bf17d22ecc3f9870902e102ee3ea87cd0e1205c44b040ad8052026c2838856807f0c642f0820b015a00fc058c56501b502b65de869109720aec1568373175d029e02b8085077e026c42b80a510aa00a461880750d72217c2b786a30b9e02b441d897f006e1bb45a288490fd21fc42858b070fea1d3c42681e90a0e216420b84b7053a029c31e8b36815b00e404d821b10ad021601c809b10ae02940148c3100ea015c15181910a5a03cc42480930a0e02fc0c1838510b20bb40a2810f0fae12e4032868b092e21340a988f307a2021204dc0a510aa01d402b86b910be184404d83bf040d026e42f802900ae1ae403a8c31014a215409684a1015a) (ReplayFast.packedGroup 6 0xfd4016842e801b210c4318039013e02441dd85e1063206dc424800710ae05a43648739106a216c3bc87c7003a1a1c357812f10b20184586800c803b00e400e8061016100764318843013e00e40bd85e11092001c42b8169067e065401480f5106a0fb400e880f0531027e18c80390bc221240038857010a11fc0cf84df0776018441a8c4909a6150c446885880bb061c24c86d8802f02ac0b485e101ea001c02e83190242005c09c400b816e002a048c5e10117001c0b4810080af0fd402b408588fe0f6405b865e81070f3c0714039807228c2040c9e70231011e036807902aa0612014c3190bc205b45f88114801b0a6c0ad8276801703e400e82d4800f001c005800c800f1374003400d800e02e44314007807200a45d2835d008e218c164883501021b9400381f5001a0e240b4815f09b206a442a8497006e30cc4a487770e0209c4117825f0b8d001e1ae82c904b630c41a2818b02d2057c0598007028d02060428c30800f037c46a8007175d00a60148039804a30c2014cc3110c602e401488628057125c0ad82b9100900a60428047065a2d4c1a286b9077602040f38849106a268c3bc877710d21cc43b5882501b200a442a86e50072181c07581a900c21b4c28384e9092e146442c84b9084a05c4403801f01ee0f241e58083005a05cc04f88b300560b0201cc85502be079c4d187770e0202445a983190a0e00e442c402983ce21244d187770e021de4398877110fe0c841ef80d90dca14b404580eb0352141c24b88590972043c4ce80b50051022e42a815f03ce022c048c83b0166003401b842d0cad022e0af816901be039c0c8852d03a6059c46280db032a01d43218483023e01b40ac81808103021402386b9065a2d4c424883501021b941c08869104a1de4398877110fe03140b088550776051c30386d3011620ec01b89bf0239022e0af8319023a043c15b81708103011c5a98085065a21240b08855106a020441d800d038a07d401b87770e0209d417d86e504ad02060b4815f01ea039c0bb82970102051c41a81610632029437d82490c8a192c140804d0122022c14c82a903ca1b943438c49098e0592052c16902be03d40738177052e074c19086b90022002403a815902c621341e386e50322141c0c0885900da023c4ce81c90cba1e042a1863b06010216431815d0dca0212023cc31008e218a04acba502d223bc6114047808e0294421400b812a002a011c0230015074e131800a83a3102c00541cd83c6002a059c0b30015072e1ca800a838f084400541bf982a002a0dec7fd001506e6591800a815f02bc005406b80d61f9a0dbc845001506d610c800a8353235c00541a78446002a0d0c2e50015067e2b5800a833318e400541978662002a0cac20d00150636127800a831730f400541878a6a002a0bec953001505ee455800a82f323f400541778c66002a0bac32b001505be184800a82db087c005416b905a002a0b4c57b0015059e49b800a82cb2acc00541618806002a0afc5d900150576371800a828f261c005413f9562002a09ccbe5001504d6173800a82631574005412f8e1e002a096cb51001504ae5ad800a82532e1c005412794da002a091c7430015048640c800a823f188c005411b80d62e3a08cc6db001504561c3800a820b2dec00541018d06002a07fc3ff001503ee035872081f3135c00540f58b46002a079c227001503c62f2800a81db101400540eb8b3a002a073c40d0015037e2cf800a8187169c00540c18afe002a05fc5af001502de130800a815b179c00540ab843a002a053c5e90015029600585d90af6098c1998ba5014e12ec37284d9014a1084543893b0b8229b422686450a3a14ac58d84831891029e00585d9066618e45d2857b09421ef4053821304a223540f2823f119a191415440a7977a294a023c863008e058204bc00b11a619aa023c04710c5020600585d916b5011e61880811086011c3728097014b002c5de82130af617643f740978016136442a86b91092096c1898097077e0294005851d092e141c25c8859081a02ec0ae8008814b002c2ec86d511ae010412a409780160c4c42386cb001203d45b6851d0fbd011e005804701e621241c286e50a5a0644283818310b205140878065109a0cd40ab8b22808f002c0798313108e1b2c004812116da08840234085801613642ec826107b202cc32b4081801604b42bd88431076177449f821d1152100c1ab825d130501ae2c3800a80af00bc219405387b2019c02985f5053e0b4c031817d118d014e033817b008f0a5c226403b837a071c31b88f300f2065c0bc82d2801700ec005889710c500ee372803a807f068419e403b807600fc42b403b80160294023803b10be1a6c373885100161ae402b82c9107601241868327010a199410a80b5010202b428b884d07621b4c40f882905d21d14273828903960b44029846f003205dc03581af0e2d020602b80470076012400a832680af011c41a813f0075011e01d86e710a2002c0e780d71086134444f80aa8077002c02386e710a200ec0e787728077002c3738851010200ec09888488077002c37388510102011c06b884d012e24ac42183230d7a073c42f869b078e029c43183ab1406035401d87710eee21a4144887f05d221d4412892708360f641f380b70da6181c33780c305a613a402b40b790be)))) (q (q (ReplayFast.packedGroup 6 0x1651888630042210c41a800703ea0e241dd80111822064426c847f10ae16dc4a687710ef21ddc43f87c70e02008c002884d06461aec004850511bd002600087cb0ada134c2a182eb10b22b54498848902120c5422a85750b5616b4505400581e2001419d8009002e003c22640238002210c41a8849033a043c46e4007809220ec0c884d908fe214c02c81a90ada154400381a2801b0f34006402181e2021200fc06d02fd003e34480fe80130f3419d827b0d8e2d943d68c0b027a18b403e400782c60654000815b02c6112c0538007007a00244e680430502096433f8b6e800f056c364844b014e03041228341027a0c5c425867f07410006000800f015e30c40038001001e0ccc0114007801e000419981990032007c518804904b62e940af800701e6049c028809504a625b458d8483063a02740db806e800f003c000800702d22a1c090802101e9007e6188a3109be003c0cb801f000200642ef8a31000e215c5d2816908fe03fc0ba84d3007e1134074800914f613d43038392803f003c0008ba5079a244c0cd84ae8033287452980dd024d003e6188025186228c44318843003200040078aa507be0eec000804903ea215412d800710ae0d7441a85b706e200dc4ae894d0ee21de43bb82e90e621f1c380876b093a04cc175810302be1ae4017801d005209ac1e083cd003e213430a83230cdd00be1dd894d0ef21f1c28b8bf3161a2be45dd8729022d00a60008049000e0074135822f1842007c54d86070395007e15e82c305ba01fc4f0401d85fa311a00cc0191861006e39a81ba8033003c044400d83220014314890f089a124c0348185011a0034033400f841e003a00bc3cd02a5003e43186e510860004024825b06e2001c2db8c310bbe242442b816900322a6c00b80ed0a0a145c07a81910036007c00781808033218c4218019077620d400388570002012412d837103ea25343bc87c70dca0074013cb0d11b900763728c310bbe00045d2816908fe03fc0ba844d08ea14ac62440198dca30c42ef8084802f2a6c19d80ed109a037c3038406801f11fc2ef8c4909a6026a006c2d5003e055c07e400586760f340c44001807214a46188001001a001400780170072073c003816902be06a40a3812f024603cc09381b70e3e013a00bc447000e215c4318001000a005c28b800f1092073442683c701ae01dc01c86b90d2e1a9c0b4815f025e181c36984d5103e209442c82e90f86122419784e70ff627644a8829301a201aa00bc0e5012d003e04880059862005c00e8447000e215c41a801710aa003c426800d107621241c2800110c61ae434b803902d2057c05f812f00ee181c0028517018e03a405d83a501c21b4c357855109361dfc39687a3020620a4265896f0146105402b40058072005c0008169088e001c0af812f00c202fc618800f001a064443d80730ca6192c1f380050b8a0acc2e14005888e0bcc12a8005008d005e00b85df1092003c42683c70652003441d8835070a218c618800710ae00e4269847f10b22a244ce85430efe31244388b0d08e9003e618800f0032007601c800702d2057c0d4812f01be010423d81b708ca25b44424019801e005e01c81690069003e000800f066a001c0b4815f017e04a40b18126801f177c6188001001a20d40078863000e215c01c8169017e134c1df81630132181c096400f8d92112c2238335000e215c4318697109200e40c884750102056c0c2818316fa0e841a38019016a023c0f0818d081e0fb4213856d0236150c3a388ca801b00046188039002d00064318843001a00a400e884d1076022c42483c707560dfc19086b9000e215c34b8c310072057c02f851701a60d9c11284070ee21ddc43482350462003c174870109ce0e3c2f8814b029a009c04281c3000221541f7805b005e07ec37f402783ea0ebc30a82b1004e23a202fc1a902be00e400381690122017c249812e80bf30c401c815f0352010441d86b9000e215c34b88490d4e135421081790c76190c226847b036e31241ec854300be0712048c03909bd022e42483c707560dfc19086b90d4e001c42b88350b6e295c5608b850ee21de4085810710fe0ba4398874f0f8e258c409838f045e003c08d896f05d6015c20e871b0f3a296c39b405780ae155c4fc403588fe05d407f844c8053210c00e8849109a0eac223883b06fe001c42b8697007205a40af803509be022c28b80d30052101a045c0391862137c424884d078e13a41bf800710ae1a5c35384d510b2122404481c503ea1dc406a878910fe25441478293124e03ec08981110e7502260af808a806b21241e3883b06fe001c42b8039106a16dc52b8b8515821dc43bc88590206042c083887f0e621d3c35784d30aa2126c265881310aa105401a800f12de015c21a808913f100a6303812e803b30c401c82fe801b30c401c801d001a1ce4193401d8bc200e418c81b7089a06a4430400d9086218c01c8c31013e178418c81b7000e05a40068061025d00364248c31001a21341e3884310c600e404f809107760c642f0800710ae007434286810d5e21642108b85106a2f3c0a888a507b90076618800d109a210c4318039013e02441dd817b04b61ce442483c710aa001c42b8039106a21ec42d8b85158211c43b8877910b2040c43f82e90e9e154424d84cb09ce0cbc20a828b0482) (q (ReplayFast.packedGroup 5 0x185a004c001000a2154024803707122b5c1ef850710b2105c00483bb03ea002c4cb82ef0ef21ddc398874f0e0204cc2ab8271021a20aa005c00103ea105c2968191006e0e2405a800b109a257c3b887790eee07a43a78701171212dc21a80310f76114423b400b867604fc00b40098a5a0644011800f0151001e00f804b0002007c421800510aa212441a800710762a6442c800b006e304419083270012063c0e08a97069618dc3b882ab18a5002e28385b68013000441a800510aa001c41d803718222124421818f152e15e2003c0011822210c4248321064e20d4008800510aa007c00381af03220e0406283bd0ee21de4005887f0fea1cc442c850710ae203c5f7813716261edc0108679085610a45e4835f0b65001e0008c110d72210c4248321064e20d40028855000e0e0406283bd0ee21de4434887f0e621f1c412800910b2006c42b880f11b60bac5fe802107da0fd41f78131179218341e488b28037007c283400980021f2c0628011082e043c21289bf093e130c5fe8021079200b411d849110f1001e12d831918221ae4421884906420c9c41a8011000a215400f83df000e0eec01288570b6e216c3b887790eee21fc17487c70ed60bac013884d078e249c0048a61071e0cbc083814f00361bbc39f8055010e08045dd82c2804f000442d87790e621dc443f832107be09341e088f30b162b042e4807b1626042c11e40258002001c1dd8011000a21542838859082e043c012884d078e0194493880d01421dfc3c280c90f161e9419784c3098a123c2a686ee804b14b418c824d078223cc4068483016a06fc01581a880470f641264021836629a2003c135090602b40a182691352001a004c00110860b241908049064e20d400487b713661dc40838033005a21fc1508bc90de20d7c0f78a0c801700041908666800f001c005401f82fa28c200ac00112d6020c1f081250509002e00283190015003e05b803b038e01d4029400b836a02b4005400780020c6400280b7026206d416a80e705a2018c449804d050100160b58863041e0004007801510ae20d45188005004211fc078801f077e134c42c8099161a181c3df819f025a19543e5830b0f560ce44b686470892112c095853f18a2001c0d581ad0276212200fc00102de041410b801985ea191a00acc11001e28c400288351086215c41f8021077a0b7c06587790f8e009a007ca3109b1002641a804903b9001651884df14620014431883500420bfc03b80010032212401082ff109a0ca4078801509b2215c0c886b900e62eac1e3877f0f0a1e2c3d2838f028a001c2498061025a000c06e801e800f11fc2b684d30199) (ReplayFast.packedGroup 4 0x1842b281be801f06940ac807903520bdc462400d818609fc03081a905e606040aa83dc8017000402e8b5310c621240028ad704da071417d877110fe27741e0824c8013000402e8b5310c6212419081cf012602dc1ec80231076063c1e083db13ba1dfc433878b0692079c16a82d100c60a240388b46800f007c0258001182220d40028855000e012401b884307122b5c1ae801f001203141de800d10ae0da4396849d0266002c0fa80cb005e1de43e382ea8017000401b8389018a0da43968137035e0084099849d0fee0ef428b8af906ba0044447800b109a0e7c47f863f046e16c2006c84300120ef441a80c51822001442a8049006e0e2400681af1782007c0e087ab035e210c41a80c5000a21540248037071226cc19180ee801b00044218009077a20d4062801f1822001442a8049006e0e2456b801b10b2105c00581f50196265c3bc8777036206cc3a78701096e10d41388451046e1c1a005c001082e0ef406280370712004405b83d9111e213419187c113661dc43bc81b103661fd43a784b7086a11c4228865b0e0e18ec2da40098002304441a800510aa012401b884307122b5c00f83df0012215c2db800b077607d44cb894d0ef21ddc3988701093a007413a400b803e02dc1ec8023001a0f4c1ea89a90906018c18282d30c02))) (q (ReplayFast.packedGroup 3 0x2e00083850472213403b8bab078e1dfc3c183fd0f161c0427382af04e500260d08007800e2a94000801f1086001c0048849000a2154294886316a60ef40058739107607d42bb88d880170004004852910c60ef45a988490642073c0028855012602dc1ec883b173a0f6c005884d0cb201c41e083cf07a2120c4ee83050efe191c433829f0692079c168400b80020ef435c832114fa0f1c3bf88670f160e0c1928c2509ce0e3c06780bd0fb607ac1658149029a104455184170a9d002600084db000a0024005883b015a0c645e7816d036e0a1c207804500da05040008319179e0a1c0228015039e00340ca800f0302) (q (ReplayFast.packedGroup 1 0x2154424883500060bfc0054003800e02dc0d384e0800300243728007000a20ec05580ad037a041418c81390002064c001801303a206e2000c0190001) (ReplayFast.packedGroup 0 0x1862007c151800102fa218a000c0070342000437286cd000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h60 h63 h64 h92 h94 h108 h120 h122 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3793,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z881,Z1751,(R u101 Z2742 101)⟩,⟨(R u7 Z337 7),Z1019,(R u120 Z2056 120),(R u121 Z2935 121)⟩,⟨Z492,(R Z1206 u56 56),(R u101 Z2322 101),Z3335⟩,⟨Z700,Z1397,(R u121 Z2525 121),Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,Z907,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2786⟩,⟨(R u1 Z392 1),Z1060,Z2117,Z2999⟩,⟨Z531,(R u57 Z1239 57),Z2359,Z3408⟩,⟨(R u71 Z740 71),(R Z1498 u94 94),(R Z2589 u122 122),Z3651⟩⟩,⟨⟨⟨Z182,Z4028,Z182,Z182⟩,(R Z940 u3 3),(R u108 Z1853 108),(R (R Z2829 u39 39) u56 56)⟩,⟨Z450,Z1101,(R Z2193 u44 44),(R u121 Z3136 121)⟩,⟨(R u108 Z587 108),(R u121 Z1279 121),Z2381,Z3451⟩,⟨Z794,Z1553,Z2641,Z3708⟩⟩,⟨⟨⟨Z284,(R (R Z4159 u60 60) u124 124),Z284,Z284⟩,Z979,(R u101 Z1933 101),(R u57 Z2914 57)⟩,⟨Z476,(R u7 Z1146 7),(R (R u108 Z2270 108) u124 124),(R u64 (R u63 Z3221 63) 64)⟩,⟨Z641,Z1362,(R u64 Z2445 64),Z3515⟩,⟨(R u65 Z849 65),(R (R Z1653 u92 92) u94 94),(R u120 Z2680 120),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3820,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z891,Z1756,Z2758⟩,⟨(R u7 Z343 7),Z1023,(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨Z497,(R u120 Z1215 120),Z2335,Z3339⟩,⟨(R Z704 u94 94),Z1408,Z2544,Z3589⟩⟩,⟨⟨⟨Z154,Z3879,Z154,Z154⟩,Z911,Z1822,(R u120 Z2792 120)⟩,⟨(R u65 Z415 65),(R Z1073 u69 69),(R Z2140 u44 44),(R u57 Z3013 57)⟩,⟨(R Z540 u67 67),(R u57 Z1248 57),Z2366,Z3430⟩,⟨(R u71 Z748 71),Z1506,Z2594,Z3660⟩⟩,⟨⟨⟨Z187,(R (R Z4047 u60 60) u124 124),Z187,Z187⟩,Z947,(R u101 Z1892 101),(R u120 Z2886 120)⟩,⟨Z454,Z1106,(R u108 Z2205 108),(R u121 Z3150 121)⟩,⟨Z602,Z1310,(R u63 Z2392 63),Z3469⟩,⟨Z799,(R u63 Z1571 63),Z2645,Z3715⟩⟩,⟨⟨Z293,Z988,(R u101 Z1938 101),(R u57 Z2918 57)⟩,⟨Z480,(R u71 Z1163 71),Z2276,(R u64 (R u63 Z3274 63) 64)⟩,⟨(R Z651 u69 69),Z1366,Z2476,Z3530⟩,⟨Z865,(R (R Z1657 u92 92) u128 128),Z2689,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3837,(R u65 Z62 65),(R u65 Z62 65)⟩,Z897,(R Z1761 u97 97),Z2771⟩,⟨(R u71 Z365 71),Z1030,(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨Z509,Z1222,Z2342,Z3382⟩,⟨(R u7 Z720 7),Z1472,Z2563,Z3595⟩⟩,⟨⟨⟨Z158,Z3883,Z158,Z158⟩,Z919,Z1841,Z2796⟩,⟨(R u65 Z424 65),Z1080,(R u108 Z2144 108),(R u121 Z3040 121)⟩,⟨(R Z569 u44 44),(R u57 Z1254 57),Z2370,Z3437⟩,⟨Z759,Z1510,Z2616,Z3666⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z4076 u60 60) u124 124),(R Z191 u67 67),(R Z191 u67 67)⟩,Z958,(R u37 Z1906 37),(R u120 Z2898 120)⟩,⟨Z458,(R Z1124 u94 94),(R u108 Z2253 108),Z3178⟩,⟨Z626,Z1314,Z2409,Z3500⟩,⟨Z804,Z1582,Z2651,Z3721⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z994,Z2011,(R u57 Z2922 57)⟩,⟨Z484,(R u71 Z1171 71),(R u101 Z2304 101),Z3322⟩,⟨Z665,(R Z1388 u92 92),(R u57 Z2493 57),Z3563⟩,⟨Z871,Z1724,(R u37 Z2710 37),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,Z903,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u120 Z2780 120)⟩,⟨(R u71 Z369 71),(R Z1049 u5 5),(R u121 Z2100 121),(R u57 Z2953 57)⟩,⟨Z520,(R u120 Z1226 120),Z2349,Z3388⟩,⟨Z728,(R Z1494 u94 94),Z2567,Z3633⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3993,(R Z163 u3 3),(R Z163 u3 3)⟩,Z926,Z1845,Z2804⟩,⟨Z443,Z1095,(R Z2168 u122 122),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z573,(R u121 Z1271 121),Z2374,Z3445⟩,⟨Z776,Z1517,Z2632,Z3689⟩⟩,⟨⟨⟨Z264,(R (R Z4144 u60 60) u124 124),Z264,Z264⟩,(R Z969 u67 67),(R u37 Z1914 37),(R u120 Z2908 120)⟩,⟨Z469,(R u7 Z1137 7),(R u108 Z2260 108),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z632,(R (R Z1339 u94 94) u122 122),(R (R Z2433 u103 103) u127 127),Z3509⟩,⟨Z833,Z1591,(R u120 Z2674 120),Z3746⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z999,(R u120 Z2049 120),(R u57 Z2926 57)⟩,⟨Z488,Z1177,(R u101 Z2313 101),Z3328⟩,⟨Z680,(R Z1392 u92 92),(R Z2511 u33 33),Z3569⟩,⟨Z877,Z1729,(R u101 Z2732 101),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,Z882,Z1752,(R u101 Z2746 101)⟩,⟨(R u7 Z339 7),(R Z1020 u92 92),(R u120 Z2057 120),(R u121 Z2936 121)⟩,⟨Z493,Z1210,Z2325,Z3336⟩,⟨(R Z701 u94 94),Z1400,(R u121 Z2529 121),Z3577⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2788⟩,⟨(R u1 Z398 1),Z1064,Z2126,(R u63 (R u57 Z3010 57) 63)⟩,⟨Z532,(R u57 Z1242 57),Z2361,Z3410⟩,⟨(R u71 Z742 71),Z1499,(R Z2591 u122 122),Z3653⟩⟩,⟨⟨⟨Z183,(R (R Z4031 u60 60) u124 124),Z183,Z183⟩,(R Z943 u3 3),Z1867,(R u120 Z2833 120)⟩,⟨Z451,Z1102,(R Z2194 u44 44),(R u121 Z3137 121)⟩,⟨(R Z593 u92 92),(R u121 Z1280 121),Z2382,Z3456⟩,⟨Z796,Z1564,Z2642,Z3710⟩⟩,⟨⟨⟨Z287,(R (R Z4165 u60 60) u124 124),Z287,Z287⟩,Z980,(R u101 Z1934 101),(R u57 Z2915 57)⟩,⟨Z477,(R u7 Z1149 7),(R (R u108 Z2272 108) u124 124),(R u63 Z3237 63)⟩,⟨Z644,Z1363,(R u108 Z2466 108),Z3524⟩,⟨(R u65 Z851 65),(R (R (R Z1654 u92 92) u94 94) u128 128),Z2683,Z3769⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,Z892,Z1757,Z2760⟩,⟨(R u71 Z361 71),Z1025,(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨Z499,(R u120 Z1217 120),Z2339,Z3351⟩,⟨(R u7 Z710 7),Z1411,Z2548,Z3591⟩⟩,⟨⟨⟨Z155,Z3880,Z155,Z155⟩,Z913,Z1834,(R u120 Z2793 120)⟩,⟨(R u65 Z418 65),(R Z1075 u69 69),(R Z2141 u44 44),(R u57 Z3014 57)⟩,⟨(R Z541 u67 67),(R u57 Z1250 57),Z2367,Z3432⟩,⟨(R u71 Z749 71),Z1507,Z2597,Z3661⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4057,(R Z188 u67 67),(R Z188 u67 67)⟩,Z948,(R u101 Z1901 101),(R u120 Z2888 120)⟩,⟨Z455,Z1109,Z2222,(R Z3155 u127 127)⟩,⟨Z605,Z1311,(R u63 Z2394 63),Z3477⟩,⟨Z800,(R u63 Z1572 63),Z2646,Z3716⟩⟩,⟨⟨(R Z295 u69 69),Z991,(R u101 Z1939 101),(R u57 Z2919 57)⟩,⟨Z481,(R u71 Z1165 71),(R u37 Z2285 37),Z3318⟩,⟨Z652,Z1367,(R u108 Z2479 108),Z3531⟩,⟨Z866,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u120 Z2692 120),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3840,(R u65 Z63 65),(R u65 Z63 65)⟩,Z899,(R Z1763 u97 97),Z2772⟩,⟨(R u71 Z366 71),Z1032,(R Z2086 u33 33),(R (R u121 Z2945 121) u122 122)⟩,⟨Z512,(R u120 Z1223 120),Z2345,Z3384⟩,⟨(R u7 Z722 7),Z1473,Z2564,Z3596⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,Z921,(R Z1842 u44 44),Z2797⟩,⟨Z436,Z1083,Z2150,(R u121 Z3041 121)⟩,⟨(R Z570 u44 44),(R u121 Z1265 121),Z2371,Z3439⟩,⟨Z769,Z1511,Z2618,Z3668⟩⟩,⟨⟨⟨Z247,Z4077,Z247,Z247⟩,Z961,(R u37 Z1908 37),(R u120 Z2901 120)⟩,⟨Z459,(R Z1126 u94 94),(R u108 Z2254 108),Z3183⟩,⟨Z628,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2412,Z3501⟩,⟨Z806,Z1584,Z2657,Z3722⟩⟩,⟨⟨(R u71 Z320 71),Z995,Z2022,(R u57 Z2923 57)⟩,⟨Z485,(R u71 Z1172 71),(R u101 Z2307 101),Z3324⟩,⟨Z667,(R Z1389 u92 92),(R u57 Z2497 57),Z3564⟩,⟨Z873,Z1726,(R u37 Z2716 37),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,Z904,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2781 120)⟩,⟨(R u71 Z370 71),Z1051,(R u121 Z2102 121),(R u57 Z2954 57)⟩,⟨Z522,(R u120 Z1227 120),Z2351,Z3390⟩,⟨(R u71 Z733 71),(R Z1495 u94 94),Z2580,Z3642⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z3996 u60 60) u124 124),(R Z164 u3 3),(R Z164 u3 3)⟩,Z932,(R u108 Z1846 108),Z2806⟩,⟨Z444,Z1097,Z2170,(R u57 Z3112 57)⟩,⟨Z577,(R u121 Z1274 121),Z2375,Z3446⟩,⟨Z782,Z1518,Z2633,Z3696⟩⟩,⟨⟨⟨Z265,(R (R Z4150 u60 60) u124 124),Z265,Z265⟩,Z970,(R u37 Z1915 37),(R (R u120 Z2909 120) u128 128)⟩,⟨Z470,(R u7 Z1139 7),(R u108 Z2262 108),(R (R Z3209 u94 94) u122 122)⟩,⟨Z635,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2434 u103 103) u127 127),Z3510⟩,⟨(R u65 Z840 65),(R Z1604 u127 127),Z2676,Z3753⟩⟩,⟨⟨Z334,Z1000,(R u120 Z2051 120),(R u57 Z2927 57)⟩,⟨Z489,Z1182,(R u101 Z2316 101),Z3330⟩,⟨Z685,Z1393,(R u121 Z2516 121),Z3570⟩,⟨Z878,Z1732,(R u101 Z2734 101),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,Z883,Z1754,Z2748⟩,⟨(R u7 Z340 7),(R Z1021 u92 92),(R Z2059 u103 103),(R u121 Z2937 121)⟩,⟨Z494,(R u120 Z1212 120),Z2329,Z3337⟩,⟨(R Z702 u94 94),Z1402,(R u121 Z2532 121),Z3578⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,Z909,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z2790 120)⟩,⟨(R u1 Z402 1),Z1067,(R Z2138 u44 44),(R u63 (R u57 Z3011 57) 63)⟩,⟨Z535,(R u57 Z1244 57),Z2362,Z3424⟩,⟨(R u71 Z745 71),Z1501,(R Z2592 u122 122),Z3656⟩⟩,⟨⟨⟨Z184,Z4034,Z184,Z184⟩,Z944,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2839 120)⟩,⟨Z452,Z1103,(R Z2195 u44 44),(R u121 Z3138 121)⟩,⟨Z599,Z1288,(R u63 Z2385 63),Z3458⟩,⟨Z797,Z1565,Z2643,Z3712⟩⟩,⟨⟨Z288,Z985,(R u101 Z1936 101),(R u57 Z2916 57)⟩,⟨Z478,(R u71 Z1158 71),(R (R u108 Z2273 108) u124 124),(R u64 (R u63 Z3267 63) 64)⟩,⟨(R Z646 u69 69),Z1364,(R u108 Z2472 108),Z3525⟩,⟨Z859,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u120 Z2685 120),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,Z894,Z1758,Z2762⟩,⟨(R u71 Z362 71),Z1027,(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨Z500,Z1219,Z2340,Z3353⟩,⟨(R u7 Z713 7),Z1469,Z2560,Z3593⟩⟩,⟨⟨⟨Z156,Z3881,Z156,Z156⟩,Z915,(R Z1839 u44 44),(R u120 Z2794 120)⟩,⟨(R u65 Z421 65),Z1076,Z2142,(R u57 Z3015 57)⟩,⟨Z546,(R u57 Z1251 57),Z2368,Z3433⟩,⟨(R u71 Z751 71),Z1508,Z2610,Z3663⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4062 u60 60) u124 124),(R Z189 u67 67),(R Z189 u67 67)⟩,Z950,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2889 120)⟩,⟨Z456,Z1121,(R u108 Z2250 108),Z3158⟩,⟨Z609,Z1312,(R u63 Z2401 63),Z3479⟩,⟨Z801,Z1580,Z2647,Z3718⟩⟩,⟨⟨(R Z296 u69 69),Z992,(R u101 Z1940 101),(R u57 Z2920 57)⟩,⟨Z482,(R u71 Z1167 71),(R u37 Z2291 37),Z3319⟩,⟨Z653,Z1378,(R Z2485 u128 128),Z3534⟩,⟨Z868,Z1712,(R Z2697 u124 124),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3841,(R u65 Z64 65),(R u65 Z64 65)⟩,Z901,Z1765,Z2773⟩,⟨(R u71 Z367 71),Z1034,(R u121 Z2093 121),(R u57 Z2951 57)⟩,⟨(R Z515 u3 3),(R u120 Z1224 120),Z2346,Z3385⟩,⟨(R u7 Z723 7),Z1485,Z2565,Z3613⟩⟩,⟨⟨⟨Z160,(R (R Z3957 u60 60) u124 124),Z160,Z160⟩,Z922,(R Z1843 u44 44),Z2798⟩,⟨Z440,Z1086,(R u108 Z2156 108),(R (R Z3050 u124 124) u127 127)⟩,⟨(R Z571 u44 44),(R u121 Z1268 121),Z2372,Z3441⟩,⟨Z771,Z1512,Z2619,Z3670⟩⟩,⟨⟨⟨Z259,(R (R Z4111 u60 60) u124 124),Z259,Z259⟩,(R Z964 u67 67),(R u37 Z1910 37),(R (R u120 Z2906 120) u128 128)⟩,⟨Z460,(R Z1128 u94 94),(R u108 Z2256 108),(R (R Z3205 u122 122) u128 128)⟩,⟨Z629,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2415,Z3506⟩,⟨Z811,Z1585,Z2663,Z3724⟩⟩,⟨⟨(R u71 Z321 71),Z996,Z2029,(R u57 Z2924 57)⟩,⟨Z486,(R u71 Z1174 71),(R u101 Z2310 101),Z3325⟩,⟨Z675,(R Z1390 u92 92),(R u57 Z2499 57),Z3566⟩,⟨Z875,Z1727,(R u37 Z2719 37),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,Z905,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u120 Z2783 120)⟩,⟨Z386,Z1054,(R u121 Z2106 121),(R u57 Z2955 57)⟩,⟨Z525,(R u120 Z1228 120),Z2356,Z3401⟩,⟨(R u71 Z736 71),(R Z1496 u94 94),Z2586,Z3644⟩⟩,⟨⟨⟨Z180,(R (R Z4014 u60 60) u124 124),Z180,Z180⟩,Z935,(R u108 Z1849 108),(R u63 Z2817 63)⟩,⟨Z446,Z1098,Z2183,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u108 Z579 108),(R u121 Z1276 121),Z2378,Z3447⟩,⟨Z787,Z1519,Z2638,Z3701⟩⟩,⟨⟨⟨Z267,Z4151,Z267,Z267⟩,Z974,Z1931,(R (R u120 Z2910 120) u128 128)⟩,⟨Z472,(R u7 Z1141 7),(R u108 Z2264 108),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z637,Z1341,Z2435,Z3512⟩,⟨(R u65 Z843 65),(R Z1605 u127 127),Z2677,Z3754⟩⟩,⟨⟨(R u7 Z335 7),(R Z1017 u92 92),(R u120 Z2053 120),(R u57 Z2928 57)⟩,⟨Z490,Z1183,(R u101 Z2317 101),Z3333⟩,⟨Z687,Z1395,(R u121 Z2519 121),Z3572⟩,⟨Z879,(R Z1735 u33 33),(R u101 Z2736 101),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,Z1755,Z2753⟩,⟨(R u7 Z342 7),(R Z1022 u92 92),Z2064,(R u121 Z2938 121)⟩,⟨Z496,Z1213,Z2330,Z3338⟩,⟨(R Z703 u94 94),Z1406,Z2541,Z3579⟩⟩,⟨⟨⟨Z153,Z3877,Z153,Z153⟩,Z910,Z1818,(R u120 Z2791 120)⟩,⟨Z410,(R Z1072 u69 69),(R Z2139 u44 44),(R u63 (R u57 Z3012 57) 63)⟩,⟨Z538,(R u57 Z1245 57),Z2365,Z3427⟩,⟨(R u71 Z746 71),Z1505,(R Z2593 u122 122),Z3658⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,Z945,(R u101 Z1891 101),(R (R Z2858 u103 103) u127 127)⟩,⟨Z453,Z1105,(R u108 Z2201 108),(R u121 Z3149 121)⟩,⟨Z600,Z1309,(R u63 Z2388 63),Z3460⟩,⟨Z798,(R u63 Z1566 63),Z2644,Z3713⟩⟩,⟨⟨Z290,Z986,(R u101 Z1937 101),(R u57 Z2917 57)⟩,⟨Z479,(R u71 Z1161 71),(R (R u108 Z2274 108) u124 124),(R u64 (R u63 Z3268 63) 64)⟩,⟨(R Z647 u69 69),Z1365,(R u108 Z2474 108),Z3527⟩,⟨Z864,(R (R Z1656 u94 94) u128 128),(R u120 Z2686 120),Z3774⟩⟩⟩,⟨⟨⟨⟨Z61,Z3833,Z61,Z61⟩,Z895,(R Z1760 u97 97),Z2770⟩,⟨(R u71 Z364 71),Z1028,(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨Z503,(R u120 Z1221 120),Z2341,Z3372⟩,⟨(R u7 Z716 7),Z1470,Z2562,Z3594⟩⟩,⟨⟨⟨Z157,Z3882,Z157,Z157⟩,Z917,(R Z1840 u44 44),(R u120 Z2795 120)⟩,⟨(R u65 Z422 65),Z1077,(R Z2143 u44 44),(R u121 Z3039 121)⟩,⟨Z567,(R u57 Z1253 57),Z2369,Z3434⟩,⟨Z758,Z1509,Z2615,Z3665⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4063,(R Z190 u67 67),(R Z190 u67 67)⟩,Z952,Z1905,(R u120 Z2895 120)⟩,⟨Z457,(R Z1123 u94 94),(R u108 Z2251 108),(R u64 Z3172 64)⟩,⟨(R Z621 u5 5),Z1313,(R Z2404 u39 39),Z3483⟩,⟨Z803,Z1581,Z2650,Z3719⟩⟩,⟨⟨(R Z298 u69 69),Z993,(R u101 Z1941 101),(R u57 Z2921 57)⟩,⟨Z483,(R u71 Z1169 71),Z2299,Z3321⟩,⟨Z657,Z1384,(R u57 Z2490 57),Z3550⟩,⟨Z869,Z1723,Z2700,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,Z1773,(R Z2776 u56 56)⟩,⟨(R u71 Z368 71),(R Z1046 u5 5),(R u121 Z2096 121),(R u57 Z2952 57)⟩,⟨(R Z519 u3 3),Z1225,Z2348,Z3386⟩,⟨(R u7 Z725 7),Z1493,Z2566,Z3620⟩⟩,⟨⟨⟨Z161,(R (R Z3977 u60 60) u124 124),Z161,Z161⟩,Z924,(R Z1844 u44 44),Z2799⟩,⟨Z441,Z1094,(R u108 Z2158 108),Z3105⟩,⟨(R Z572 u44 44),(R u121 Z1270 121),Z2373,Z3443⟩,⟨Z773,Z1513,Z2630,Z3674⟩⟩,⟨⟨⟨Z261,(R (R Z4137 u60 60) u124 124),Z261,Z261⟩,(R Z966 u67 67),(R u37 Z1911 37),(R (R u120 Z2907 120) u128 128)⟩,⟨Z467,(R u7 Z1135 7),(R u108 Z2258 108),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z631,(R (R Z1338 u92 92) u122 122),(R (R Z2432 u103 103) u127 127),Z3508⟩,⟨(R u1 Z823 1),Z1590,(R (R Z2668 u56 56) u60 60),Z3733⟩⟩,⟨⟨(R u71 Z330 71),Z997,(R (R Z2035 u39 39) u56 56),(R u57 Z2925 57)⟩,⟨Z487,(R u71 Z1175 71),(R u101 Z2311 101),Z3327⟩,⟨Z678,(R Z1391 u92 92),(R u57 Z2503 57),Z3568⟩,⟨Z876,Z1728,(R u101 Z2729 101),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,Z906,Z1799,Z2784⟩,⟨Z387,Z1058,(R u121 Z2109 121),(R u57 Z2956 57)⟩,⟨Z529,Z1235,Z2358,Z3403⟩,⟨(R u71 Z739 71),(R Z1497 u94 94),(R Z2588 u122 122),Z3647⟩⟩,⟨⟨⟨Z181,Z4025,Z181,Z181⟩,(R Z938 u3 3),Z1851,(R u63 Z2824 63)⟩,⟨Z447,Z1100,(R Z2191 u44 44),(R u57 Z3124 57)⟩,⟨Z583,(R u121 Z1277 121),Z2380,Z3449⟩,⟨Z790,Z1520,Z2639,Z3707⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4155 u60 60) u124 124),(R Z269 u5 5),(R Z269 u5 5)⟩,Z977,(R u101 Z1932 101),(R (R u120 Z2911 120) u128 128)⟩,⟨Z473,(R u7 Z1145 7),(R u108 Z2267 108),(R u64 (R u63 Z3218 63) 64)⟩,⟨Z638,Z1358,Z2439,Z3514⟩,⟨(R u65 Z847 65),Z1606,(R u120 Z2679 120),Z3756⟩⟩,⟨⟨(R u7 Z336 7),(R Z1018 u92 92),(R u120 Z2054 120),(R u57 Z2929 57)⟩,⟨Z491,Z1194,(R u101 Z2320 101),Z3334⟩,⟨(R Z699 u94 94),Z1396,(R u121 Z2523 121),Z3574⟩,⟨Z880,Z1750,(R u101 Z2740 101),Z3792⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
