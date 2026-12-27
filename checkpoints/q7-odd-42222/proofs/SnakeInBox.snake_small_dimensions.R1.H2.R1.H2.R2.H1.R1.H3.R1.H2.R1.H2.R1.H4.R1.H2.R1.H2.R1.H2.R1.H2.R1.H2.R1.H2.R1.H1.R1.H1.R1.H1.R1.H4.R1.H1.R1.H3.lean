import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065759117336) (lf 57349) (lf 57349)) (lf 87046201075363972919820304) (lf 9371810785588751483038) (lf 55531914428452)) (node (node (lf 86321394720901) (lf 123156845821996) (lf 86321394720901) (lf 86321394720901)) (lf 127004935774371) (lf 43985364631560) (lf 139654017630414)) (node (node (lf 5704425477) (lf 15302418532) (lf 5704425477) (lf 5704425477)) (lf 12819243183) (lf 101553901283135817486237712) (lf 3260675)) (node (node (lf 10404224882845128286226) (lf 136354877866086) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107875993) (lf 14832853147) (lf 3227987))) (node (node (node (lf 873787397950718084) (lf 17046896664) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454609) (lf 106115221553312) (lf 130857387475110)) (node (node (lf 9961593105864873607174) (lf 123157516910646) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26391030824968) (lf 8560262142083443753096) (lf 1007715)) (node (node (lf 47832447000599) (lf 13422690376) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446957) (lf 46734814781461) (lf 3178773)) (node (lf 6241394717) (lf 8254873627) (lf 139103322218715) (lf 3244399))) (node (node (node (lf 73735) (lf 10469900316) (lf 73735) (lf 73735)) (lf 3020234789) (lf 97926090784102505085681668) (lf 8255283307)) (node (node (lf 2951695242168969035784) (lf 125356808634426) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 102816082665643) (lf 7315529805) (lf 7986798679)) (node (node (lf 118209782145171) (lf 16644694136) (lf 118209782145171) (lf 118209782145171)) (lf 797232803100295312) (lf 14497276054) (lf 3309863)) (node (lf 990879889489035404) (lf 532525) (lf 9298167940976811344028) (lf 12214255623))) (node (node (node (lf 79791760533807327459983364) (lf 125355600674856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1026913085091496068) (lf 1630279) (lf 68726792429613)) (node (node (lf 3025491222364862709779) (lf 12885819456) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 792728653582860428) (lf 663631) (lf 8389615709)) (node (node (lf 101715631349911) (lf 14362214486) (lf 101715631349911) (lf 101715631349911)) (lf 34638307581975) (lf 136903762026697) (lf 3162439)) (node (lf 855771900802187414) (lf 106115691405487) (lf 123709823844512) (lf 14362402902)))) (node (node (node (node (lf 286739) (lf 13087473688) (lf 286739) (lf 286739)) (lf 106113677910169) (lf 4362592305) (lf 61029808136231)) (node (node (lf 112711552868493) (lf 136350985551916) (lf 112711552868493) (lf 112711552868493)) (lf 127005875298467) (lf 128107132035271) (lf 62129856716849)) (node (node (lf 117108525670547) (lf 16644595832) (lf 117108525670547) (lf 117108525670547)) (lf 16040452267) (lf 123709085524113) (lf 3350935)) (node (node (lf 87421711769747) (lf 16912449648) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184553) (lf 68725987057755) (lf 3211615))) (node (node (node (lf 4630585349) (lf 102265050841116) (lf 4630585349) (lf 4630585349)) (lf 6644080675) (lf 680003) (lf 136904835915945)) (node (node (lf 1302663) (lf 136351656640566) (lf 1302663) (lf 1302663)) (lf 6789194545579406164104) (lf 876623) (lf 679987)) (node (node (lf 47832447049751) (lf 14227767375) (lf 47832447049751) (lf 47832447049751)) (lf 62125695639569) (lf 46734747664404) (lf 3326231)) (node (lf 121506840682651) (lf 12752216234) (lf 139103053766813) (lf 3252619))) (node (node (node (lf 1122439) (lf 94569274638376) (lf 1122439) (lf 1122439)) (lf 6778331173) (lf 125907840344261) (lf 4501501009324950700074)) (node (node (lf 14026940557) (lf 138550948364346) (lf 14026940557) (lf 14026940557)) (lf 102266259726498) (lf 14027432133) (lf 16712016089)) (node (node (lf 7896026205551422750854) (lf 2080975) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 417827) (lf 123709622509781) (lf 3178801)) (node (lf 4228128799) (lf 1024045) (lf 53332690001951) (lf 12885426183))) (node (node (node (lf 92918464454789) (lf 138549740404776) (lf 92918464454789) (lf 92918464454789)) (lf 30239321546787) (lf 98531217821735768159698950) (lf 139104127590573)) (node (node (lf 84672462880915) (lf 13423370312) (lf 84672462880915) (lf 84672462880915)) (lf 1062946280693858444) (lf 1712335) (lf 16980476124)) (node (node (lf 88520954912905) (lf 125359358771296) (lf 88520954912905) (lf 88520954912905)) (lf 531454995955236886) (lf 123709622395033) (lf 3293511)) (node (lf 35736342749209) (lf 106115691372703) (lf 6913040483) (lf 15301927012)))) (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 35738289045536) (lf 531485236082032678)) (node (node (lf 918828891648401540) (lf 105565330604086) (lf 918828891648401540) (lf 918828891648401540)) (lf 8486322024707295297670) (lf 128107132035269) (lf 508967238280806448)) (node (node (lf 117108525670533) (lf 2080963) (lf 117108525670533) (lf 117108525670533)) (lf 8781505959783715651750) (lf 6107603027) (lf 3326217)) (node (node (lf 120407060603027) (lf 17047715964) (lf 120407060603027) (lf 120407060603027)) (lf 1116998273120780456) (lf 53332555767885) (lf 3342687))) (node (node (node (lf 10000343173) (lf 109961632350236) (lf 10000343173) (lf 10000343173)) (lf 11476967587) (lf 1613893) (lf 128108474212521)) (node (node (lf 1140957193) (lf 12482797626) (lf 1140957193) (lf 1140957193)) (lf 8560118009301034123400) (lf 1679555) (lf 2040021)) (node (node (lf 87421443301523) (lf 15033172047) (lf 87421443301523) (lf 87421443301523)) (lf 91882494649641645491191824) (lf 52232641470535) (lf 3326235)) (node (lf 121506840682645) (lf 532539) (lf 139103322218701) (lf 10200743943))) (node (node (node (lf 1122313) (lf 11274838056) (lf 1122313) (lf 1122313)) (lf 88255274378863047984037892) (lf 125907571875973) (lf 62129722712109)) (node (node (lf 11879587985) (lf 109964048269376) (lf 11879587985) (lf 11879587985)) (lf 97318390292645) (lf 14832738501) (lf 8389615723)) (node (node (lf 18143619768329) (lf 126458065109076) (lf 18143619768329) (lf 18143619768329)) (lf 3691405331) (lf 136904298930391) (lf 3309885)) (node (lf 6375596055) (lf 35738356244535) (lf 53332690051105) (lf 1597575))) (node (node (node (lf 110512261111941) (lf 105564659515436) (lf 110512261111941) (lf 110512261111941)) (lf 56628540153895) (lf 8486466157489704943750) (lf 130307430383788)) (node (node (lf 46731190509587) (lf 1695939) (lf 46731190509587) (lf 46731190509587)) (lf 7449485359) (lf 53331750395977) (lf 17114710206)) (node (node (lf 119309428072601) (lf 138553498501216) (lf 119309428072601) (lf 119309428072601)) (lf 104465954168998) (lf 9150593986187843240088) (lf 3244363)) (node (lf 35736342732825) (lf 105015911309487) (lf 6913024035) (lf 16644104312)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 123708011454621) (lf 106115624272048) (lf 130857454854342)) (node (node (lf 253959) (lf 12214460470) (lf 253959) (lf 253959)) (lf 26940786647049) (lf 7969930299079227113608) (lf 1007735)) (node (node (lf 17044108140563) (lf 117661166649416) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446959) (lf 102157552558725185994768402) (lf 3244303)) (node (lf 981871590655615122) (lf 1531963) (lf 68725987057693) (lf 3244397))) (node (node (node (lf 13221666949) (lf 117658213859356) (lf 13221666949) (lf 13221666949)) (lf 24741763391523) (lf 46734143692805) (lf 1117020816129196200)) (node (node (lf 5435957257) (lf 13893058618) (lf 5435957257) (lf 5435957257)) (lf 10994520702001000833058) (lf 119860593524930) (lf 138555109966036)) (node (node (lf 118208171548823) (lf 15436734566) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 531472590289027094) (lf 3277089)) (node (lf 8117288054694580748428) (lf 483357) (lf 121510330736797) (lf 11274616839))) (node (node (node (lf 40133852274697) (lf 13892911144) (lf 40133852274697) (lf 40133852274697)) (lf 95119098552453) (lf 7822338331541218279556) (lf 62129722662989)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 130303739125925) (lf 14832738445) (lf 8255135803)) (node (node (lf 17593863929864) (lf 17047388244) (lf 17593863929864) (lf 17593863929864)) (lf 417813) (lf 136903762043033) (lf 3178821)) (node (lf 12819112095) (lf 34638576148511) (lf 53332622934048) (lf 1695879))) (node (node (node (lf 110512261243017) (lf 11543371820) (lf 110512261243017) (lf 110512261243017)) (lf 88858040197222780681601030) (lf 44535120453641) (lf 62129856897071)) (node (node (lf 1677893637) (lf 14362894422) (lf 1677893637) (lf 1677893637)) (lf 7449468967) (lf 53331750363153) (lf 3187075)) (node (node (lf 7969822186296669536392) (lf 136354743648356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465886920854) (lf 1794139) (lf 3178833)) (node (lf 53328528744465) (lf 140200551866527) (lf 55531981545509) (lf 2080903))))) (node (node (node (node (node (lf 155653) (lf 102264782405656) (lf 155653) (lf 155653)) (lf 88521357631641) (lf 9371810785588483047582) (lf 59380406452260)) (node (node (lf 95117487743109) (lf 125355869110316) (lf 95117487743109) (lf 95117487743109)) (lf 100617059377319) (lf 43985364615176) (lf 131407076245678)) (node (node (lf 83418980732527781374738436) (lf 15436636262) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040468655) (lf 123709085556937) (lf 3285391)) (node (node (lf 10404368998033204142098) (lf 138553901154406) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297257) (lf 14765744282) (lf 3244381))) (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (lf 8265006124671624741008) (lf 1597507) (lf 128108608659657)) (node (node (lf 1187975) (lf 125356540198966) (lf 1187975) (lf 1187975)) (lf 101716168335497) (lf 647245) (lf 1007699)) (node (node (lf 30238650327059) (lf 136352864600136) (lf 30238650327059) (lf 30238650327059)) (lf 62125695672337) (lf 51132995510293) (lf 3211543)) (node (lf 3394345040695296950284) (lf 4501284809600976371738) (lf 123709890977949) (lf 3285391))) (node (node (node (lf 188423) (lf 136349911810076) (lf 188423) (lf 188423)) (lf 24741763391493) (lf 97926681079912863791333380) (lf 7449960547)) (node (node (lf 9731940489) (lf 126456320278586) (lf 9731940489) (lf 9731940489)) (lf 102815948431523) (lf 6241755205) (lf 7986798647)) (node (node (lf 118209782210711) (lf 16912449615) (lf 118209782210711) (lf 118209782210711)) (lf 864788446912512144) (lf 118761685827734) (lf 3326247)) (node (lf 1302559) (lf 532509) (lf 9298154428528259072156) (lf 12214919222))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1026915284114751620) (lf 56630687899719) (lf 110016382146554406048989228)) (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (lf 1062946280693907620) (lf 647239) (lf 8389501021)) (node (node (lf 119307817394327) (lf 136353804124246) (lf 119307817394327) (lf 119307817394327)) (lf 279253416822489110) (lf 119311307448473) (lf 3211591)) (node (lf 1318945) (lf 106115691405471) (lf 123709823778976) (lf 15033171975)))) (node (node (node (node (lf 548899) (lf 109961363914776) (lf 548899) (lf 548899)) (lf 123705863954585) (lf 4362592289) (lf 531485236082262086)) (node (node (lf 95118293049477) (lf 138550008840236) (lf 95118293049477) (lf 95118293049477)) (lf 127005875364007) (lf 128107668906183) (lf 62129722499121)) (node (node (lf 86321931657349) (lf 16912449603) (lf 86321931657349) (lf 86321931657349)) (lf 12819226791) (lf 941365585509941392) (lf 3178761)) (node (node (lf 102815008792731) (lf 2080880) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184537) (lf 68725718605909) (lf 3244383))) (node (node (node (lf 2483200005) (lf 105563585773596) (lf 2483200005) (lf 2483200005)) (lf 6644097059) (lf 811075) (lf 128108608430249)) (node (node (lf 1433735) (lf 138550679928886) (lf 1433735) (lf 1433735)) (lf 8560118009301034123428) (lf 876635) (lf 549504032302579762)) (node (node (lf 84022336846697872777953286) (lf 14228774996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 62126769446929) (lf 50583239688212) (lf 3195163)) (node (lf 86322065875085) (lf 12752216218) (lf 123709890928845) (lf 3187075))) (node (node (node (lf 1237127) (lf 100066832859176) (lf 1237127) (lf 1237127)) (lf 55528088969221) (lf 112713432342661) (lf 1941613)) (node (node (lf 10805715081) (lf 17047175226) (lf 10805715081) (lf 10805715081)) (lf 1417261) (lf 14832771277) (lf 16712016057)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 417811) (lf 119311441764553) (lf 3211569)) (node (lf 6375612447) (lf 1024029) (lf 12913148743045081579550) (lf 12886007872))) (node (node (node (lf 110510650499205) (lf 17047027752) (lf 110510650499205) (lf 110510650499205)) (lf 56627600613411) (lf 127008023060679) (lf 130307497500845)) (node (node (lf 1220629) (lf 647235) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 1695943) (lf 2089198)) (node (node (lf 101715631349909) (lf 126458870415456) (lf 101715631349909) (lf 101715631349909)) (lf 531458844581478422) (lf 136904298930329) (lf 3342663)) (node (lf 53328528793625) (lf 140200686117047) (lf 7181475939) (lf 15436144742)))) (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 106115691389105) (lf 131407277777095)) (node (node (lf 253969) (lf 12214362166) (lf 253969) (lf 253969)) (lf 1384489) (lf 128107668906181) (lf 508967238280806448)) (node (node (lf 954846693886673028) (lf 13422420040) (lf 954846693886673028) (lf 954846693886673028)) (lf 1450033) (lf 5704933395) (lf 3326221)) (node (lf 120409073885339) (lf 1116998273120780440) (lf 68725987057749) (lf 3228003))) (node (node (node (lf 11074084997) (lf 10469629980) (lf 11074084997) (lf 11074084997)) (lf 11476983971) (lf 46734412161093) (lf 136904835670185)) (node (node (lf 5435957261) (lf 13087752250) (lf 5435957261) (lf 5435957261)) (lf 8560118009301034107016) (lf 1794253) (lf 2072805)) (node (node (lf 100615582834835) (lf 15034081376) (lf 100615582834835) (lf 100615582834835)) (lf 97318524526761) (lf 52232641372183) (lf 3178785)) (node (lf 121506840682637) (lf 4362559533) (lf 123709890863261) (lf 10201653272))) (node (node (node (lf 22541666164741) (lf 13087604776) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552483) (lf 117111747289221) (lf 68726792478821)) (node (node (lf 14027071633) (lf 12885549120) (lf 14027071633) (lf 14027071633)) (lf 97318390292621) (lf 15906480325) (lf 8389615707)) (node (node (lf 17593863946260) (lf 14227996756) (lf 17593863946260) (lf 17593863946260)) (lf 3959840803) (lf 123709622509721) (lf 3211583)) (node (lf 6375858207) (lf 35738356211759) (lf 53332689952801) (lf 13422878792))) (node (node (node (lf 92919001391241) (lf 11543273516) (lf 92919001391241) (lf 92919001391241)) (lf 30239724199971) (lf 1646665) (lf 1957999)) (node (node (lf 5704425491) (lf 14227767363) (lf 5704425491) (lf 5704425491)) (lf 3154468903) (lf 62127843418185) (lf 17114710206)) (node (node (lf 6789122479188201341064) (lf 17047486560) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465954168982) (lf 9150562459341049888920) (lf 3260747)) (node (lf 53328528777241) (lf 105015911309471) (lf 106993846205060452603936802) (lf 16912449543)))) (node (node (node (node (lf 1335443) (lf 10201464856) (lf 1335443) (lf 1335443)) (lf 106113677861009) (lf 106115624272032) (lf 130857454854310)) (node (node (lf 385055) (lf 13893025846) (lf 385055) (lf 385055)) (lf 26391030841380) (lf 8560226109437932765320) (lf 974947)) (node (node (lf 30238247673875) (lf 123158724870216) (lf 30238247673875) (lf 30238247673875)) (lf 35737416605737) (lf 1744981) (lf 3260687)) (node (lf 981886983952621714) (lf 4228341803) (lf 68725718556749) (lf 3342701))) (node (node (node (lf 13221798021) (lf 123155772080156) (lf 13221798021) (lf 13221798021)) (lf 2751766563) (lf 55530236715013) (lf 1117020815994978472)) (node (node (lf 3288604689) (lf 116560715481146) (lf 3288604689) (lf 3288604689)) (lf 10994736874783114616866) (lf 1679437) (lf 8121147495)) (node (node (lf 118209782161559) (lf 917583) (lf 118209782161559) (lf 118209782161559)) (lf 97318390276241) (lf 531476438915268630) (lf 3326241)) (node (lf 990879889489084564) (lf 1024059) (lf 139103053717661) (lf 11275395112))) (node (node (node (lf 40134926016521) (lf 116559507521576) (lf 40134926016521) (lf 40134926016521)) (lf 125905692598437) (lf 8412634141899923931268) (lf 62129722662957)) (node (node (lf 1543675923) (lf 123158187999296) (lf 1543675923) (lf 1543675923)) (lf 130303739125901) (lf 15906480269) (lf 13946297033705294348346)) (node (node (lf 84122774184073) (lf 123159664394326) (lf 84122774184073) (lf 84122774184073)) (lf 303125) (lf 123709622493385) (lf 3195205)) (node (lf 10671579287) (lf 11732417495893935505438) (lf 53332622835744) (lf 14227767303))) (node (node (node (lf 7379382255801213173892) (lf 13892943916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 88859811084653856798556166) (lf 44535120437257) (lf 13503521126143666798638)) (node (node (lf 46730922074117) (lf 15033172035) (lf 46730922074117) (lf 46730922074117)) (lf 7449600047) (lf 62127843385361) (lf 3195139)) (node (node (lf 7969822190145161576584) (lf 138553766936676) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719529) (lf 6376104027) (lf 3211601)) (node (lf 53330676293657) (lf 140200551833775) (lf 59930162274341) (lf 85772107743256))))) (node (node (node (node (node (lf 286725) (lf 105563317338136) (lf 286725) (lf 286725)) (lf 106113677910173) (lf 9371806279240076607646) (lf 1062977070777794724)) (node (node (lf 95118293082253) (lf 126455380754476) (lf 95118293082253) (lf 95118293082253)) (lf 127005338443943) (lf 114912455614661) (lf 139654017433774)) (node (node (lf 86321931657363) (lf 917571) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 114912724066449) (lf 3293443)) (node (node (lf 10404369013426501156891) (lf 17047535718) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614297241) (lf 1810525) (lf 3277149))) (node (node (node (lf 1409359877) (lf 94568469331996) (lf 1409359877) (lf 1409359877)) (lf 1335331) (lf 565315) (lf 128108608659625)) (node (node (lf 1302673) (lf 126456051843126) (lf 1302673) (lf 1302673)) (lf 101716168319113) (lf 876621) (lf 811091)) (node (node (lf 47830836371475) (lf 138551887888456) (lf 47830836371475) (lf 47830836371475)) (lf 35737416572945) (lf 50583239802948) (lf 3227927)) (node (lf 88521223397525) (lf 105015911211163) (lf 139103053766869) (lf 3309935))) (node (node (node (lf 319495) (lf 138548935098396) (lf 319495) (lf 319495)) (lf 55528357437477) (lf 97926681115943859833552900) (lf 8255299691)) (node (node (lf 10805715085) (lf 12483166266) (lf 10805715085) (lf 10805715085)) (lf 95669055742114) (lf 7315497029) (lf 7986667575)) (node (node (lf 6715326495144419672198) (lf 16913129596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 450611) (lf 118761685827734) (lf 3195179)) (node (lf 2214846491) (lf 1024065) (lf 9298167940976408625308) (lf 12482723847))) (node (node (node (lf 79791760605869319544422404) (lf 11275206696) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1368103) (lf 98530627489893313900199942) (lf 110016824868412175078228012)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 1062946280693907596) (lf 778319) (lf 68727664902236)) (node (node (lf 101715094462601) (lf 138552827412566) (lf 101715094462601) (lf 101715094462601)) (lf 531458844581576742) (lf 136903762026649) (lf 3227975)) (node (lf 18144022470681) (lf 140200686117051) (lf 123709555343520) (lf 15033491552)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201194520) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454623) (lf 35738356162593) (lf 531485236082262054)) (node (node (lf 112710479093893) (lf 17047060524) (lf 112710479093893) (lf 112710479093893)) (lf 6715398561535624495238) (lf 119310502125705) (lf 62129789829200)) (node (node (lf 117108525703317) (lf 16913031292) (lf 117108525703317) (lf 117108525703317)) (lf 16040452263) (lf 1008921229322190992) (lf 3211529)) (node (node (lf 120407194837147) (lf 138555109113976) (lf 120407194837147) (lf 120407194837147)) (lf 136901614182553) (lf 51133398294557) (lf 3277151))) (node (node (node (lf 4630683653) (lf 10469531676) (lf 4630683653) (lf 4630683653)) (lf 3615787041520735256611) (lf 1614019) (lf 136904835899593)) (node (node (lf 927837191354318982) (lf 17047142454) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 2072825)) (node (node (lf 84023517438318590189256710) (lf 14362001487) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 91880723694654925561987088) (lf 990910679573102740) (lf 3244315)) (node (lf 121506572230805) (lf 104466155389082) (lf 139103322218709) (lf 3219847))) (node (node (node (lf 1368199) (lf 102265856147496) (lf 1368199) (lf 1368199)) (lf 6778363941) (lf 125908377215173) (lf 62129722712165)) (node (node (lf 11879456905) (lf 12885450816) (lf 11879456905) (lf 11879456905)) (lf 7315267629) (lf 15906513101) (lf 16711884985)) (node (node (lf 18143619768341) (lf 123159530176596) (lf 18143619768341) (lf 18143619768341)) (lf 3959873587) (lf 119311441764505) (lf 3309873)) (node (lf 2080595991) (lf 11658900736126495326236) (lf 1843297) (lf 1597447))) (node (node (node (lf 92919001325701) (lf 100067101294636) (lf 92919001325701) (lf 92919001325701)) (lf 30239724216359) (lf 7896134315035445444742) (lf 139104127393965)) (node (node (lf 1677893651) (lf 1695811) (lf 1677893651) (lf 1677893651)) (lf 3288719399) (lf 1958095) (lf 17114710206)) (node (node (lf 101715094446217) (lf 15033303136) (lf 101715094446217) (lf 101715094446217)) (lf 105015642742935) (lf 136903761928345) (lf 3162443)) (node (lf 53330676293663) (lf 140200686117039) (lf 6778806307) (lf 917511)))) (node (node (node (node (lf 1597573) (lf 123155503644696) (lf 1597573) (lf 1597573)) (lf 106113677893777) (lf 106115691389089) (lf 131407277777063)) (node (node (lf 385041) (lf 13087719478) (lf 385041) (lf 385041)) (lf 26940786663461) (lf 128107668971721) (lf 62129789599792)) (node (node (lf 954848892909928580) (lf 13893173320) (lf 954848892909928580) (lf 954848892909928580)) (lf 26941189365801) (lf 6107619411) (lf 3162383)) (node (lf 102815008776339) (lf 1116994424628641944) (lf 53332555767837) (lf 3178861))) (node (node (node (lf 13221601413) (lf 13892812828) (lf 13221601413) (lf 13221601413)) (lf 93469629776035) (lf 55530505183301) (lf 1117020816129425608)) (node (node (lf 2214731785) (lf 109963645616186) (lf 2214731785) (lf 2214731785)) (lf 1400875) (lf 1794255) (lf 2072789)) (node (node (lf 118207768879251) (lf 15301640271) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783085) (lf 531476438915366982) (lf 3211553)) (node (lf 121506572181645) (lf 4362559517) (lf 139103322218653) (lf 10469212167))) (node (node (node (lf 40134925950981) (lf 109962437656616) (lf 40134925950981) (lf 40134925950981)) (lf 125905424130211) (lf 125907840311429) (lf 59930565189677)) (node (node (lf 14027202705) (lf 13893107776) (lf 14027202705) (lf 14027202705)) (lf 130304007577771) (lf 13758931085) (lf 8389615675)) (node (node (lf 13745371906056) (lf 136353669906516) (lf 13745371906056) (lf 13745371906056)) (lf 3959840787) (lf 136903762043081) (lf 3277119)) (node (lf 10805829787) (lf 35738356211743) (lf 53332555735073) (lf 647175))) (node (node (node (lf 110511187435657) (lf 13087637548) (lf 110511187435657) (lf 110511187435657)) (lf 56628540137507) (lf 44535120453701) (lf 62129856929895)) (node (node (lf 1946361877) (lf 14228676692) (lf 1946361877) (lf 1946361877)) (lf 4228243499) (lf 62128917192781) (lf 17114710206)) (node (node (lf 7969714099905612644488) (lf 126459138850916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167352037526) (lf 9150593986187843141784) (lf 3293515)) (node (lf 53328528777233) (lf 140200551866551) (lf 1876069) (lf 16912539772)))) (node (node (node (node (lf 1597587) (lf 136349643374616) (lf 1597587) (lf 1597587)) (lf 123705863905425) (lf 106115624206496) (lf 127558852591782)) (node (node (lf 647199) (lf 116560447045686) (lf 647199) (lf 647199)) (lf 22542538801160) (lf 8560262138234951729288) (lf 974931)) (node (node (lf 47830433718291) (lf 125357748158536) (lf 47830433718291) (lf 47830433718291)) (lf 26941055115281) (lf 51132995625029) (lf 3293455)) (node (lf 1286173) (lf 8254906427) (lf 105181121531399715726917660) (lf 3162479))) (node (node (node (lf 7231862348606289805445) (lf 125354795368476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528088969251) (lf 55531042086981) (lf 7449976939)) (node (node (lf 5436088337) (lf 117660227125306) (lf 5436088337) (lf 5436088337)) (lf 10994736881380318609451) (lf 5436448837) (lf 8121147479)) (node (node (lf 100615985488019) (lf 1695856) (lf 100615985488019) (lf 100615985488019)) (lf 106114751766673) (lf 119311441649815) (lf 3178789)) (node (lf 990879889489084556) (lf 8389091373) (lf 139103053652125) (lf 11543085063))) (node (node (node (lf 40134926082057) (lf 117659019165736) (lf 40134926082057) (lf 40134926082057)) (lf 125905424130181) (lf 8412670170696942895236) (lf 68727060930637)) (node (node (lf 1812127763) (lf 125357211287616) (lf 1812127763) (lf 1812127763)) (lf 130304007577765) (lf 8707854109071898083468) (lf 2072701)) (node (node (lf 101715094462613) (lf 125358687682646) (lf 101715094462613) (lf 101715094462613)) (lf 3355738132) (lf 136904298930389) (lf 3227973)) (node (lf 12819095707) (lf 11732412989545260630046) (lf 53332488618016) (lf 14228185172))) (node (node (node (lf 7379454313395251101828) (lf 116559775957036) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 88859811120685952352403462) (lf 43985364631620) (lf 13503516619794991923246)) (node (node (lf 5704458261) (lf 15033983072) (lf 5704458261) (lf 5704458261)) (lf 11879702699) (lf 62128917192721) (lf 3227907)) (node (node (lf 7969822190145161560200) (lf 17047519332) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719513) (lf 8255168603) (lf 3244369)) (node (lf 53330676293649) (lf 140200551833759) (lf 59380406698052) (lf 92369177608216))))) (node (node (node (node (node (lf 286727) (lf 10201096216) (lf 286727) (lf 286727)) (lf 123705863954589) (lf 1581121) (lf 1892455)) (node (node (lf 112710479126669) (lf 11543642156) (lf 112710479126669) (lf 112710479126669)) (lf 127005875314855) (lf 110514274869385) (lf 62129856946225)) (node (node (lf 117108257235091) (lf 1597552) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 123709085556881) (lf 3326211)) (node (node (lf 10404369013426501148690) (lf 16643981424) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288604825) (lf 53332555817045) (lf 3162463))) (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (lf 2617548835) (lf 581699) (lf 136904835915977)) (node (node (lf 1433745) (lf 12214730806) (lf 1433745) (lf 1433745)) (lf 128105521225897) (lf 745551) (lf 811059)) (node (node (lf 47832446984211) (lf 17047289928) (lf 47832446984211) (lf 47832446984211)) (lf 62126769446953) (lf 50583239802900) (lf 3277079)) (node (lf 88521223397517) (lf 104466155389082) (lf 121510733455517) (lf 3342703))) (node (node (node (lf 581639) (lf 17046929436) (lf 581639) (lf 581639)) (lf 2751766533) (lf 117111747322053) (lf 7449960491)) (node (node (lf 11879456909) (lf 136351925076026) (lf 11879456909) (lf 11879456909)) (lf 102266259734699) (lf 7315628109) (lf 2039929)) (node (node (lf 7895918115861830975622) (lf 2080847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 483379) (lf 14430027926) (lf 3309867)) (node (lf 2214846487) (lf 368669) (lf 53332690034775) (lf 12483354682))) (node (node (node (lf 84122371432581) (lf 136350717116456) (lf 84122371432581) (lf 84122371432581)) (lf 25841275035683) (lf 98531217785703672605851654) (lf 139104127590605)) (node (node (lf 10403111059) (lf 17047224384) (lf 10403111059) (lf 10403111059)) (lf 1062944631225090188) (lf 909391) (lf 16980484317)) (node (node (lf 119307280507017) (lf 17047404630) (lf 119307280507017) (lf 119307280507017)) (lf 531458844581576726) (lf 136904298930377) (lf 3260743)) (node (lf 53328528793629) (lf 106115691372719) (lf 1013430876934635680) (lf 15301640199)))) (node (node (node (node (lf 1106053) (lf 13892780056) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 4362477601) (lf 531481387455791142)) (node (node (lf 112711552966797) (lf 102266795671606) (lf 112711552966797) (lf 112711552966797)) (lf 8486285992611741450374) (lf 128106595147913) (lf 62129789829168)) (node (node (lf 117108257235077) (lf 2080835) (lf 117108257235077) (lf 117108257235077)) (lf 16040583343) (lf 5839167571) (lf 3227913)) (node (node (lf 102814874558611) (lf 17047683192) (lf 102814874558611) (lf 102814874558611)) (lf 864792845495894168) (lf 68725718605853) (lf 3318163))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (lf 11208532131) (lf 1630403) (lf 136904835899561)) (node (node (lf 1187857) (lf 105565599039546) (lf 1187857) (lf 1187857)) (lf 8560118005452542083208) (lf 1695949) (lf 2040037)) (node (node (lf 84023517546408279781031942) (lf 14362992726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 91882494582086001678942224) (lf 1761367) (lf 3277083)) (node (lf 121506572230797) (lf 12550750362) (lf 123709890928797) (lf 3277179))) (node (node (node (lf 1630343) (lf 105564391079976) (lf 1630343) (lf 1630343)) (lf 6778298373) (lf 117111478853765) (lf 68727060930667)) (node (node (lf 14026940553) (lf 13087801408) (lf 14026940553) (lf 14026940553)) (lf 7315234853) (lf 14027432077) (lf 136904768684216)) (node (node (lf 13745439023113) (lf 125358553464916) (lf 13745439023113) (lf 13745439023113)) (lf 3691405347) (lf 123709622509769) (lf 3244349)) (node (lf 4228112407) (lf 1564735) (lf 53332690051153) (lf 1105987))) (node (node (node (lf 110511187370117) (lf 102266124582956) (lf 110511187370117) (lf 110511187370117)) (lf 56628003282983) (lf 8486430125394151096454) (lf 138554371768524)) (node (node (lf 46730922074131) (lf 1597519) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 1712209) (lf 2089150)) (node (node (lf 119309428007061) (lf 136354475212896) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552431766) (lf 9150593986187843240136) (lf 3195211)) (node (lf 18143888220177) (lf 140200686117023) (lf 7181492323) (lf 1106032)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 123705863938193) (lf 869299194036617376) (lf 131407143297191)) (node (node (lf 647185) (lf 109963377180726) (lf 647185) (lf 647185)) (lf 22542605918217) (lf 8560262142083443769540) (lf 62129655382064)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 62125695688745) (lf 5839151123) (lf 3211535)) (node (lf 120409073868947) (lf 1116998273120665752) (lf 68725987057741) (lf 3195245))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (lf 1351717) (lf 55531042054213) (lf 1117020816129425576)) (node (node (lf 3288473609) (lf 12482895930) (lf 3288473609) (lf 3288473609)) (lf 58827831894059) (lf 1794243) (lf 1876181)) (node (node (lf 100615985504407) (lf 15302516836) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783081) (lf 531476438915366934) (lf 3244321)) (node (lf 720662262378037388) (lf 483373) (lf 139103053717709) (lf 10470088732))) (node (node (node (lf 22541666230281) (lf 11274936360) (lf 22541666230281) (lf 22541666230281)) (lf 125905692565667) (lf 125908377182341) (lf 68727060930661)) (node (node (lf 7674638256168252833928) (lf 116561118134336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 95119232770189) (lf 15906611405) (lf 8255266875)) (node (node (lf 17593863946248) (lf 138552693194836) (lf 17593863946248) (lf 17593863946248)) (lf 417829) (lf 119311441666201) (lf 3350935)) (node (lf 10805829783) (lf 34638576148527) (lf 53332622934096) (lf 1105999))) (node (node (node (lf 110512261177481) (lf 109962706092076) (lf 110512261177481) (lf 110512261177481)) (lf 56628540203047) (lf 40136939708425) (lf 62129856929839)) (node (node (lf 46731190542357) (lf 14362001475) (lf 46731190542357) (lf 46731190542357)) (lf 4228243495) (lf 62128917192777) (lf 3162371)) (node (node (lf 7969822190145161576596) (lf 15301738596) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552431766) (lf 9150593986187708924056) (lf 3342667)) (node (lf 35736342700049) (lf 140200551866543) (lf 59930162520133) (lf 2080775)))) (node (node (node (node (lf 1597603) (lf 138548666662936) (lf 1597603) (lf 1597603)) (lf 123708011454617) (lf 869299194036617376) (lf 1071984270166769830)) (node (node (lf 647215) (lf 117659958689846) (lf 647215) (lf 647215)) (lf 26391030841352) (lf 8560262142083443769480) (lf 974899)) (node (node (lf 30238650343447) (lf 126457259802696) (lf 30238650343447) (lf 30238650343447)) (lf 62125695672361) (lf 51132995624981) (lf 3326223)) (node (lf 51129505521691) (lf 8254873643) (lf 123709890978005) (lf 3211631))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 6778298403) (lf 55531042021381) (lf 7315742819)) (node (node (lf 5436219409) (lf 123157785346106) (lf 5436219409) (lf 5436219409)) (lf 96218878664867) (lf 6241787981) (lf 8121147447)) (node (node (lf 118208171532435) (lf 16643981391) (lf 118208171532435) (lf 118208171532435)) (lf 106114751733905) (lf 14497276102) (lf 3211559)) (node (lf 990878240020267148) (lf 8389091357) (lf 9298167940976811344076) (lf 11543830572))) (node (node (node (lf 79790579942186610048679940) (lf 123156577386536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 125905692565637) (lf 8412670172895966150788) (lf 68726792429645)) (node (node (lf 5570224147) (lf 126456722931776) (lf 5570224147) (lf 5570224147)) (lf 130304007577741) (lf 1695823) (lf 8389615725)) (node (node (lf 119307280507029) (lf 126458199326806) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 123709622493337) (lf 3342661)) (node (lf 12819095703) (lf 106115691405495) (lf 123709823844560) (lf 14362001415))) (node (node (node (lf 9887797121271134789636) (lf 117659287601196) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 100616656707747) (lf 40136872591368) (lf 140203773452463)) (node (node (lf 5704491029) (lf 15301640259) (lf 5704491029) (lf 5704491029)) (lf 11879702695) (lf 101553310987325458780586000) (lf 3252619)) (node (node (lf 1269787) (lf 15435956326) (lf 1269787) (lf 1269787)) (lf 136902151184567) (lf 4501428942933745877018) (lf 3342673)) (node (lf 87045020344130017658339344) (lf 7084410014100092207262) (lf 59380406698020) (lf 94568200896536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264e29b86a906cd 0x265609485c907aa 0x265e13b86790c19 0x266636281210a71) (w 0x10724cdc4370a49 0x81c056499d8432 0xe94172499f842e 0x1c543d587489343)) (q (w 0x1bf43d487708e93 0xffa4d1c00d095a 0xd9a4d2c0a5014e 0x1bfc37e49a7822e) (w 0x1c5a4d4c00d0dff 0x3405086fb0f5a 0xb9411882c89357 0x14406b423185d2))) (q (q (w 0x26be2188528935b 0x26c610682210159 0x3a2148c2330521 0x21405649b38262) (w 0x1c2438f49b587f2 0x26de3b5871f8142 0xda24dcc08505d1 0x26ee361860d0d4e)) (q (w 0x1c2a4dec18b0755 0x28403187150f56 0x270610e80ac937f 0x12e24e1c3eb0ddd) (w 0x18324e2c5b30b46 0x7742c149c784e2 0x76c07381449393 0x272e312861a828b)))) (q (q (q (w 0x51a4e6c3cf0ddd 0x273e1b8837503be 0x274638b87ad0edd 0x19d44e9c0a1095a) (w 0x155c4b149d58cf2 0x87c0bd49d78ada 0x1f1c01049d98ad2 0x24ac05649db9166)) (q (w 0xe1c47149dd8fba 0x23d401049df871a 0xe1c19c82a891eb 0x1d163d6874493c3) (w 0x278e12d86310559 0x2796443833911c1 0x14aa395c7ad0e55 0x11ac30e49e78b2a))) (q (q (w 0x27ae2c286e893d3 0x14a24f6c3f90755 0x87c0ba49ef8a1e 0x1274264845e93e3) (w 0xf9437744c9893e 0x27d64be88c113e7 0xdd24fbc3370159 0x76405649f984fe)) (q (w 0xdda4fec30113f7 0xf8c05649ff87ce 0x28061a2836487c7 0x280e216842f0939) (w 0xfac3764a058042 0x87c2b5817a940f 0x282e2f486009413 0x239a506c34506b9))))) (q (q (q (q (w 0x282c46e4a0f87f2 0x284e2b686ce9423 0x1d9a50ac46b0a85 0x1bbc4b947678f46) (w 0x286614382ae942f 0xeaa50dc3070159 0xf144454a1d879e 0x18cc3674a1f8782)) (q (w 0xa0c0564a218ada 0x28961ef83729447 0x2b2513c5930bb9 0x106c514c3ed07de) (w 0xf041d8886e9457 0x2b416083ac945b 0x28c61e78372945f 0xdba510c38d1441))) (q (q (w 0xea2519c28307e2 0x28de1608a3587ee 0x2b251cc3f506e5 0x76450d4a3b8666) (w 0xea250dc3ab075e 0x106251ec2c107c2 0xf841f14a3f866e 0x12b4384877687c7)) (q (w 0x290619982e08e13 0x2522521c3f306e5 0xeba378c4ed0de2 0x62c1d74a458586) (w 0x292612982a8948f 0x2b2525c18b0159 0x6ae0c581ab1482 0x2b2520c3f511cd)))) (q (q (q (w 0x2522526c3f707f2 0xedc4364a4f87ca 0xce42104a51911e 0x82c0ec8a1694a7) (w 0x29561f883a8942f 0xe9a52bc76f0959 0x11ac2a34a598586 0x292e1608a4a94b7)) (q (w 0xeaa52ac2c114a9 0x2b452ec18b07e6 0x192c1724a5f94aa 0x298e16183a894c3) (w 0x2922532c21f0841 0x84c46d4a678672 0x9244bc4a698422 0x29b6287853694d7))) (q (q (w 0x29be05b80b50821 0x1a1418783090751 0x11c4315846c94e3 0x29d627e869694e7) (w 0x1eb437d4a778656 0x9dc13a89aa94f3 0x29ee1b38365024e 0x285253ec5e90bfd)) (q (w 0x1db42564a7f8276 0x1eac3ac46f98df2 0x4043b6c4430eda 0x1b442938525095a) (w 0x2a0637286a30da6 0x2a0e06883030159 0x1502542c46b0a7d 0xa1c30e4a878276)))))) (q (q (q (q (q (w 0x97c12b80209513 0x1bdc3d587209517 0x2b2081c00d0206 0x1e8c3aa472181a2) (w 0x2841ee8a8d8e36 0x2a3e1c3841e87bb 0x2a4607285810331 0xeaa549c4d70971)) (q (w 0x9c414e4a9587be 0x2a66138829a952f 0x2a6e021804506d1 0x2a76361827106c9) (w 0x2a7e23586230c39 0x1202550c13b06e9 0x82c4e04aa389ee 0x270635085fe8417))) (q (q (w 0xd92552c05d02a9 0xba2553c26d07ae 0x1c0c3b94aa9811e 0x9fc1b84703895a) (w 0x1ba426d81c08ee7 0x3f42944aab8422 0x2abe1c08372955b 0x1aec4c24ab18276)) (q (w 0x2ad610881c09567 0x14aa55bc05d02b1 0x7cc55b4ab98862 0x2af621b852a9577) (w 0x14a255fc43713dd 0x2af2560c6010d4a 0x54a561c0ff0b2a 0x10dc3014ac583f6)))) (q (q (q (w 0x2b262e88152958f 0x17f2565c13b0a85 0x1dc42564acd8bd2 0x2b4635f88ac959f) (w 0x1872569c14106e9 0x177256ac26508c2 0x13dc2414ad789ee 0x2b6e287852695b3)) (q (w 0xb1a56ec28706e1 0x19b455442c785fa 0x1de43d5871495bf 0x23c1734ae18142) (w 0x1c5e38b80a095c7 0x282572c1f30bb9 0x2b9e19687498e92 0x2ba619e83350159))) (q (q (w 0xf8a575c4630c1d 0x1b141b34aed842a 0x45c2a34aef8242 0xd74354852695e3) (w 0x2b3621b8acc95e7 0x26aa57ac2491419 0x149a57bc11f0236 0x164c2934af98d46)) (q (w 0x17bc2f889a295f7 0x9d433a89a295fb 0x10e457e860f0c16 0x2c0603c849c95ff) (w 0x2c0e08581050041 0xd7402882370551 0x3f40ac4b0582b2 0x2c2635a8990960f))))) (q (q (q (q (w 0xf144734b0b878a 0x12e2587c991161b 0x24444a485b90b4e 0xdcc18589fa9623) (w 0xf24446430b86ea 0x2c4e27c848093f7 0x25f258ac6b512b1 0xee44234b178d66)) (q (w 0x2c6e1a283689633 0x211a58ec2490541 0x1ddc2564b1f8796 0x27464e880a08eef) (w 0x1ea590c5510a81 0x1ee065803102d2 0x10620b4c3c3108d 0x1b144564b238672))) (q (q (w 0x1b0c4564b2592ce 0x1bac4734b27930a 0x2702595c6731653 0x2bec596c6e506b6) (w 0x1ea43874b2f8b26 0x2cc608d81548e1f 0x1a5c27b84bd1501 0x188c30c4b338b26)) (q (w 0x1d6c3d68734966b 0x13dc27e844303fe 0x29b42eb85d9038e 0x13dc3ae8442966f) (w 0x19cc3b886950f52 0x2cdc2e38b29095a 0x149459984c50c9e 0x2b6c07e810101fe)))) (q (q (q (w 0x238c35e88d3119a 0x235c2c9850f0d5e 0x2a0434588dd0d6e 0x234c46684f709ea) (w 0x237435b88d70b26 0x3413980a09653 0x1ea43d186fd0e36 0xd940ff87370e72)) (q (w 0x2b444880af068a 0xf3c1fb83f907ea 0x40407f88e70dde 0x22bc2e480fd01e6) (w 0xeec2eb85dd15f6 0x235446988cd0f92 0x164c28786bd0f96 0x1ce603c82b08e6f))) (q (q (w 0x238c46b8b290e6d 0x238446e86af0d6e 0x2cac346473791b6 0x143c32b8b2e9653) (w 0x2cde09081549657 0x238439b86571651 0x1ac459588d69653 0x2cee1e783649673)) (q (w 0x238446d8b2b0e6d 0x2cf63d4875c9657 0x12b412787710882 0x1b4c36885ff0bfa) (w 0x1a9429a4b3f8d42 0x1af453e85ff08ce 0x14d42f484669683 0x3422085170bfa))))))) (q (q (q (q (q (q (w 0x1d745a0823f049e 0x2d0635e87650dfa 0x2d0e3d586f70019 0x110435587590a2e) (w 0x17f411f824f06ae 0x1dc425685eb0bfe 0x16242e78b410f52 0x1af45958b3f0dca)) (q (w 0x13dc27a8b3911c6 0x238439b86571652 0x236c46988cd0f92 0x21410781c08e6f) (w 0x14542e385349653 0x2ce603b82b09657 0xb8259fc2c30469 0x2d161298b418586))) (q (q (w 0x1bba5a3c4371581 0x1f1c0564b4987ea 0x12c02785469697 0x2d3e1438376969b) (w 0x17062e284b30b81 0x1716142867f0c35 0x16fa5a8c4f70d2d 0x14e25a9c4b1096e)) (q (w 0x1a8c2924b558a1e 0x2d661dd884c96af 0x1bba5adc07301ad 0x2d7e2848b5d9452) (w 0x2b25b0c5090bc9 0xdca5b1c3fb07fa 0xcfc4fb4b65826e 0x2d9e4e1880493ef)))) (q (q (q (w 0x2da642989c51045 0x21825b5c6bf1149 0x17925b6c24d0482 0xf9c0564b6f96be) (w 0x45c1bb4b7187d2 0x2dd62ab8a8496e7 0x4525bbc1df0159 0x87c2e04b79806e)) (q (w 0x4dc5114b7b8422 0x187a511c37306e2 0x18125bec4ed09d6 0xd6c2934b7f84b6) (w 0x1b9435086a30bfe 0x2cea5c0c64b0b0a 0x19cc15686f304ca 0x2014346831300f2))) (q (q (w 0x149407e84bd1666 0x168c46d85271502 0xf2c351882b11ce 0x96c47084b90dca) (w 0x135c5c088dd0c62 0x233c23985850c96 0x21c446a88d3119a 0x2cee1a286bf0792)) (q (w 0x845c0c1350a81 0xebc46c82c30aae 0x10c422885250a1e 0x1f2c467825b0c0a) (w 0x1a9429086009707 0x2e1e2fb86aa970b 0x2e1459785250dbe 0x16045c14b2f86b6))))) (q (q (q (q (w 0x96c30284d10b7e 0x1b925c1c51b0b0a 0x149c2fd8b898d46 0xd145978a0d0a56) (w 0x3f42954b2f8d7e 0x18145c18431100a 0x236c59788dd04b6 0x2cec1e488710dba)) (q (w 0x2cee2c283bb115e 0x233c1e589c51055 0x224459d8b8391aa 0x2cbc5c188da9677) (w 0x161459d863111ba 0x1d5c3af4b3b9122 0x3426287070886 0x1a8c28986e51717))) (q (q (w 0x8ec123852b0a4e 0x2e0c46d8b2f141a 0x23343e484730b0a 0xa741948060971b) (w 0x3433182690536 0x1ea438686f70f32 0x1d643ae87ad0f56 0x1aac221863f0eb6)) (q (w 0x5e2290c521098a 0xda414e811700a2 0x9c454f88de8cc7 0x23642ab866304ca) (w 0x1b7c29085250a1e 0x11cc1e4858506b6 0xd1435f88cd0f92 0x2014079810101d6)))) (q (q (q (w 0x198e46e8b8d01fa 0x21451b89ed0159 0x12f42ee81e3036e 0x16fc29288e70b02) (w 0x2a0437284bb0d46 0x236c1dd88af0cc6 0x11cc2c2851b0dba 0x1f2c46a88d3119a)) (q (w 0x20ac07583c910e2 0x233c4e28b8d01fe 0x2e3407f882b11aa 0x2cbc4e288da8cc7) (w 0x2e3407f882b0cc6 0x198e46a88cf0b0a 0x269a3aec50f0a49 0x3ac1d580e9079e))) (q (q (w 0x1afc1dd8a0d115e 0xe4433149ed868a 0x1b1c4488b3b109e 0x28de07e8ada8cc7) (w 0x28a405683350839 0x2e361c384209677 0x20a25b7c54f16dd 0x1072459c8b3138a)) (q (w 0xf3c20e4b8f87ca 0x117e216845e9723 0x35c26c80850b85 0x1fe41f188ca9727) (w 0x2e5e04281b6972b 0x2e6635e86bf113d 0x2e6e25784b50b7d 0xb925cec5810755)))))) (q (q (q (q (q (w 0x13640db8b9f9496 0x2e6c2e08b9d0b7e 0x223c59788c09743 0xd1454e4ba3917e) (w 0x2e8426b85be974b 0x29640104ba1973a 0x2e8408281ad0216 0x223252ccb530b82)) (q (w 0x9244414ba787ca 0xba432586e49753 0x2bcc29382370d46 0x2eae2c280eb036a) (w 0x2e840d48205145d 0x2302517c5c11736 0x1b9432585fb0c0a 0x14ac11b86a30862))) (q (q (w 0x223c07e8a0d0a4e 0xeec5d58a2f1006 0x1b7428d85c10b0a 0x2ebe32582e8975b) (w 0x85403b8395082d 0x146c5d585c09763 0x16fc2c081b70dba 0x2145d9c0d70996)) (q (w 0x17045bd833d00ea 0x2e525dac6dd0a36 0x2e6c5dbca290776 0x1fe25dcc6dd0a36) (w 0xeec3e38bbb87ca 0x1a525dccbb51772 0x14325dec4fd0652 0x2a7c4614bbf8996)))) (q (q (q (w 0x2f0e1dd888e9783 0x28238dc7a30e35 0xca4546c3db151a 0x2dec20e4bc5862e) (w 0x1b7428d8bb9178f 0x2c0c0db4bc98cc6 0x62c1d682c305a6 0xd6c36f85209607)) (q (w 0x2b6c599802901e6 0x148659783450eba 0x2b6c290835b0541 0x5d40d681e08a43) (w 0x148445e85570272 0x22fc45887c5116e 0x2c0c5e188c5109a 0x2d4c2e08473015a))) (q (q (w 0x52c36e851b1736 0x1b7e2c283bb0626 0x5d424c80eb1571 0x1eec29087e10aae) (w 0x13c3f287ef0f86 0x12c01f87d70f9e 0x52c23985850dbe 0x1b7428d8b9b177e)) (q (w 0xeec45f46df8626 0x1f940568b031573 0x9c45e088bc977f 0xa7c29088c104ca) (w 0x22c43e288b7163a 0xeec5e188c5109a 0x14402480ad1606 0x11cc2c28bbf0dbe))))) (q (q (q (q (w 0x146c5cd8b530b82 0x1b7e189814b0dba 0x2f0c5dfcb030159 0xcd436f86bf0f86) (w 0x2ee45da8bc90672 0x2e6c5a985c10792 0x1b7428d866316f6 0x2ed60d683aa8dbf)) (q (w 0x9941388a9f1109 0x1b7428d8bc69773 0xeec4378ba71783 0x2ed40ba4bc78792) (w 0x155c5dc8369022e 0x1484597887f1106 0x11cc03a833f1092 0x21cc3de8b7b0296))) (q (q (w 0x1b7428d85c110f2 0xd141dd886f174e 0xc4c2c288810d7e 0x2f261c3841a976b) (w 0xa7c08b805102e9 0x155c5dc81ad06d2 0x2cbc43f83ad1106 0x21241a0852105fa)) (q (w 0x2f1c1898bb51792 0xd141dd886f174e 0x21b444088870d7e 0x1b7c3de887310f2) (w 0x11cc2c2814b16f6 0x146c2e083c90cc6 0x268411845218dba 0x6dc2c085bf09ae)))) (q (q (q (w 0x85419e80851756 0x1b7428d85c1014e 0x2ed651488ca8dbf 0xf8a5dcc3bb0f8e) (w 0x2e6c36f8bb91776 0x2eca5e3c6dd0a36 0x85419e80851762 0x1b7428d85c10d8e)) (q (w 0x278c59787e89763 0x12402687e50f86 0x2e843188ba29767 0x2eac1ca8bb3175a) (w 0x146c2e086c7082e 0x2ec42c283bb0dba 0x1be43ac4ba1978e 0x2cbc5c58b329747))) (q (q (w 0x144c3e183451536 0x149c295802f0476 0x1ecc3dd80fd15e6 0x1f5c3e787e50fde) (w 0xce41ca841a9667 0x2f1c3638ba11717 0x8dc5d78a809743 0x3f45138af309ea)) (q (w 0x22fc45888b7165e 0x28bc40188c5111e 0x16141dd86dd0a36 0xa645794bad978e) (w 0x1eec07e8b071666 0x16145d687b31766 0x78c5e38bb108e6 0x17045d081b10366)))))))) (q (q (q (q (q (q (q (w 0x2b25d6c6dd0a36 0xc4c19c83351666 0x2ec45d08205175a 0x17042398585178e) (w 0x2cce36e851b1736 0x20045d0c0fd0a4d 0x1614599869d0d7e 0x19743b684ac9667)) (q (w 0xbc37285fb0c9e 0x149c29586a30a22 0x221c3ff80fd141a 0x2ccc439887910da) (w 0x198c23985850a42 0x2dec5b045218792 0x13a42f2476d8ad2 0x2ccc5148b949667))) (q (q (w 0x146c3b6856916f6 0x170a5b0c3bb0dba 0xf8a257c4af096a 0x12e225ac3e51292) (w 0x2d842e1c7d10fb2 0x232a5b0c5b30b46 0x12bc5db4b958776 0x5d25d6c6dd0a36)) (q (w 0x12c0078049022a 0x1db45b08bad002e 0x15a436e851b16f6 0x1f443ec89c48edb) (w 0xf2c1dd882896c3 0x1f1c5b788bc975f 0x1db63b68bc09763 0x2766025804913b1)))) (q (q (q (w 0xf8c5d9c3bb1165 0x2dec20989d91666 0x2ede2b486dd0a36 0x2b45e4c9111605) (w 0x2f363e889c49797 0x2dec5e686ef1795 0x6745db86dd0a36 0x2ede3b68335067a)) (q (w 0x9941388a9f1271 0x13ac2a2811706d2 0x13bc33986949797 0x6745db8bb2979f) (w 0x146c5bd85691666 0x27645d64b338dba 0x1bbc58f49d98826 0x1db419e8b3313b2))) (q (q (w 0x1f0c44d8b6e8edb 0x276635f8b9915a2 0x2cce43d88751389 0x2ccc5b7c3cb1049) (w 0x1dc5c9476d8eda 0xf8c4ce4b338a12 0x2eb62d182191666 0x153c49b8631092d)) (q (w 0x10c4372892f0cae 0x149c29586a30a1e 0x13ac49e880f01fa 0x28a45ca4bb389d2) (w 0x2f463188604976f 0x2ecc5d68bb71339 0x161428d86dd1666 0x24da599c2190b46))))) (q (q (q (q (w 0x283449782491796 0x203c42c80fd146e 0xe542104bad868a 0x8643638b331767) (w 0x540894b3396c2 0xb4c4e281b7003a 0x2b41f1818b075a 0x2d8619e83350432)) (q (w 0x3f42a78adb125d 0x106a5d6c80f175a 0x86428d8b61176e 0x161419c8bad067a) (w 0xce41ca8bad179a 0x2cce2c286c71666 0x2eb644a889b1389 0x2f4441e4b339666))) (q (q (w 0x10c4372864b0cae 0x149c29582370d46 0x1fec42080fd15e6 0x19743844bb78796) (w 0x3437287070c9e 0x8ec35185130a22 0x3f45798527048e 0x1ed441688331046)) (q (w 0xf2c5db87fb1082 0x2cce2c28b330e13 0x27641e58219104d 0x271438449d98d7e) (w 0x2764599887510f6 0x161433185210eda 0x26840db45218792 0x26cc0564663810a)))) (q (q (q (w 0x22c16082c30042 0xba41718085035e 0x1c262e08b9b16a6 0x239c0db83f71369) (w 0x135c2df8581173a 0x1b742e087cb1736 0x2a2c0c789ec8edb 0x2eac3b68709046e)) (q (w 0xeec45787cb16a6 0x1c2636e851b0b82 0xcec0568a0f1605 0x1cca3b6c7cb0666) (w 0x7fc399c7150f56 0x9b405789b58142 0xf3c18083650686 0x276642788d30f92))) (q (q (w 0x1db44ec86f311cd 0x1c2418986950ce6 0x175c0f181cb11ba 0x238427b8ad7165e) (w 0x6745cd8b530296 0xd1436e851b0b82 0x161435f83bb115e 0x4fc074470991b6)) (q (w 0xb041618021015a 0xb8c04281af0116 0x2e6c5a98bab05d2 0x4fe36e851b0b82) (w 0x7e4256899713a1 0x2b5c32788df03d6 0x23343e489e50c4a 0x2bda3b6c6bf11a6)))))) (q (q (q (q (q (w 0x2c1c14f81f904da 0x213c02e8aa50476 0x181409f83130eda 0x10e437288d90c96) (w 0x143c28884310866 0x237411b86a30d4a 0x2af45068afb0a56 0x22bc384880501fa)) (q (w 0x224446888db0776 0x1f2446688d30f96 0x4fe29083c90b0a 0x146c5cd86df07c5) (w 0xb0c17244398dba 0x2e4c03384d70042 0x16fc0db84cb031e 0x10e452c8b9d010a))) (q (q (w 0x17045d58b7b16a6 0x1072384c6dd0a36 0x146c36e8b7b1776 0x82384c13f0e12) (w 0x2d1426b8aa904b2 0x6dc1ca85bf031e 0x8540428417173a 0x2d4c3638439145e)) (q (w 0x1b7428d85c11756 0x27462a287e08edb 0x1ecc07e8afb0a1e 0x1db4025804f0fca) (w 0x146c36387090aee 0x2efa384c521027e 0x17045cd8b530872 0x146c5bd833d066a)))) (q (q (q (w 0x1bd43fc44398dba 0x18843f58a9d079e 0xd1427b86950ce6 0x1f4c3e187ef0f76) (w 0x10e4026804f0fca 0x106a21cc3390626 0xcf419a80ad040a 0x276656d89d08edb)) (q (w 0x12c02787b301fa 0x15dc5e383950eda 0x1b1c38483390872 0x146c5cd85c10b0a) (w 0x10e6290813f0dba 0x146c5cd86df1769 0x10e43e3813f0dba 0x11d429a46df8776))) (q (q (w 0x1ccc05047098bae 0x2dec36f841c8e67 0x1db636e851b027e 0x2140d98bb90839) (w 0x1a8c372864b05d2 0x3f45798527046e 0x4fc5cd876d1006 0xeec36e851b0b82)) (q (w 0x232a09fc4390b0a 0x19cc36f83bb0de6 0x231445f84f70d2a 0x14841dd8439116a) (w 0x28ba09fc13f0626 0x2f020d8c2150362 0xeec437887107ca 0x19cc37a44398792))))) (q (q (q (q (w 0x13dc36fc6950b83 0xf9421c8313110e 0xeec437887713f6 0x10e61e488711102) (w 0x1efc312846f0a7d 0x150c2308aa28edb 0x1745528117110e 0x192c302876d1092)) (q (w 0x143c21886e510fe 0x2bec29582370d46 0x15dc3ff80fd141a 0x21dc59788830872) (w 0x2e6c09f886d1102 0x1b1c28d86dd16a6 0x4fe29083c90b0a 0x4fa21ccb850a49))) (q (q (w 0x24444e2476d9706 0x198e33183e293db 0x2dec5c7894913d9 0x2f224f6c6dd0a36) (w 0x146c5bd80ad07c6 0x252419e83350dba 0x268a4f6c9f313da 0x91c11d85130a22)) (q (w 0x211a4fdcaf30a4e 0xf2c4f68a0f93e6 0x1f644e287b693db 0x1f461e589ed0fa2) (w 0x1f443ecc8b91165 0xeec1e5876d027e 0x245447489c48fa3 0x24561e588269167)))) (q (q (q (w 0x6bc1d549ed975a 0x1b9432582e90cc6 0x283429382370d46 0x16144e2880901fa) (w 0x198e5e68bab0432 0x146c3318bcd16c1 0x24f457f89388cc7 0x55442c84770c4a)) (q (w 0x23b426f86bf154a 0x2bc421b89370866 0x24bc49b864b0c0a 0x144421884370dca) (w 0x8dc351850f0a26 0x3f457985270a56 0x2a6c33184eb101e 0x22cc1a286bf0b0a))) (q (q (w 0x6741dd87d889bf 0x71c1ed44df89be 0x9d4583815506ca 0x265c57f800d08ee) (w 0x1eb441f86fd0ea6 0x1dc43b786250f52 0x193c4fd84ad16d2 0x146c25783450d7e)) (q (w 0x20cc41687b50dba 0x144428986a5005e 0x192c30284330a4e 0x14ac2188437107a) (w 0x161407e8af3046e 0x149c35186e51082 0xf2c3fd883101fa 0x4fc3b684df0776))))))) (q (q (q (q (q (q (w 0x27b42c287d10a42 0x27cc4c54477827e 0x137e1f286f2895f 0x21ec43a89c5027d) (w 0x11dc5b783c908ee 0xcc5c9413f8792 0x33401e447785d2 0x1344265847705a2)) (q (w 0x6bc0c785bf0042 0xb0c54981a9035a 0xea41d58a5f173a 0x11de5cd8b5307ea) (w 0x239a290c2c30041 0x146c09f87cb08ee 0xeec45744778dba 0x107223bc4770cc7))) (q (q (w 0x1b7428d83df0362 0x1bf612489768363 0x2e6c0d8833d14bd 0x2bca3a9c6dd0a36) (w 0x1fbc3a9476d81fa 0x1dbe1f58b948ea7 0x1d4c3b8c3bb1189 0x200a3a9c13f08ee)) (q (w 0x193c4fd47d18776 0x2bec35186e50cba 0x1f1445b884d0fb3 0x1f4407e83bb1162) (w 0xdec1be8ab90fa3 0x6c43b784191167 0x1d4c23b813f0b0a 0x1dbe1ef83788363)))) (q (q (q (w 0xdda476c04d0096 0x23b445987f907d6 0x16140d8804b009a 0x6c63a98477027e) (w 0x23b63fe8249102d 0x297a49bc6570dc9 0xcf436e851b1736 0x814459841a9273)) (q (w 0x16140568b711272 0xcd436e851b1736 0x1dbc3e348b3867a 0x22cc025804d0776) (w 0x4fc23b87530362 0x233c46a89c48363 0xfac46544778362 0xdf4210475387be))) (q (q (w 0x26741dd87528edf 0x22ce45c8b4a8ea7 0xfac3fc894916e1 0x12c026836e9273) (w 0x106a4e2c0ad06df 0x8643a9833d1272 0x2d8437788ca93db 0x24e44f6837d0a36)) (q (w 0x1bc45e68753067a 0x1bc63a9833d1272 0x1bc23a9c6ef1315 0x4fc0d884770776) (w 0x11de1e5882a8363 0x290445746f18362 0x12c026837893db 0x135c26c82e493f7))))) (q (q (q (q (w 0x28be4f98b1e89b3 0x2eba52cc14306e5 0x6c60d886f1145e 0x21c4378c9c31119) (w 0x4fe1e4813f0362 0x12e20d8ca4d11cd 0x6ec0e08193011e 0x6f41d282e0945f)) (q (w 0x2a4c04281b09527 0x2bfe10781b095e3 0x3ac581c2371419 0x2cce0428b291526) (w 0x1f2c46a813f0362 0x198c3e588d515fe 0x1bfc39641b19122 0xeba0c1c183001a))) (q (q (w 0x7640ee81bd05a6 0x2bfe33584b88dff 0x2d2e12482e711ba 0x64c1d28a0d046e) (w 0x2ca40de884f01d6 0x2b404280d10676 0x1f2c46a88cf0dfe 0x224409f86630602)) (q (w 0x4144d941b18362 0xb0c05680210316 0xba4171808b0582 0x28be0758a2e9367) (w 0x26ce17480851365 0x283401082371681 0x2ca407581050216 0x292c1704b41810a)))) (q (q (q (w 0xb6c1d44a4b837a 0x2d864d98a4b16a7 0x1f2c467813f1681 0x8dc517835c9683) (w 0x233c09f8b4116c2 0x28be1a287cb11aa 0xb94082810b0a41 0x6f2290c0851652)) (q (w 0xb5c1d44b41973e 0x14864d985211682 0x4140858a630041 0x2d0616083a89367) (w 0x28bc1078203015a 0xda2517c7cb11aa 0x198a5b0c11704ca 0x26cc0e04a2f945e))) (q (q (w 0x1f2c467813f1367 0x2dee16983a896d3 0x2a04545864b05cd 0x2cbc56b84f511ba) (w 0x23841d6818f144e 0x80c2c980ad05fa 0x2da40f18a6901a2 0x28bc5bd88d3119a)) (q (w 0x198c46788d50f96 0x2bc20d8c8910362 0x235409f8a0d046e 0xbf640280fd0f96) (w 0x99414b8b05109d 0x1afc1b28b07141a 0xbf40f180fd068a 0x2d2a17ec3cf100a)))))) (q (q (q (q (q (w 0x63c0898a0d006e 0x6f44278193074a 0x214068833b0382 0xbf418086ff015a) (w 0x2354467813f0a36 0xbf640280fd0f96 0x8437fc18f0755 0xb8c17482c30116)) (q (w 0xc426680d6944f 0x64c0c781130972 0x28be52581c1037a 0x164c525cb8915f5) (w 0xb044cf88db1503 0x192c5a982e1145e 0x146c5068237144e 0x1f2c46a88cf027e))) (q (q (w 0x2b2578c80501fa 0xcec0d54b058676 0x2bfc46e8249109e 0x1f2c46a88cf05aa) (w 0x35426e41ab8326 0xb9c16080ad0972 0xdc01c8a0d0356 0x62c0c9818f0226)) (q (w 0x235446781c1037a 0x92442741ab8f96 0x2b457f833311ba 0xb541d681d50326) (w 0x3443e588d5119e 0x23445e888dc95ff 0x1a8c27b8431126e 0x164c57d85dd0a56)))) (q (q (q (w 0xb044cf834311b6 0x8dc4708aff05ce 0x1f2c5bd80fd141a 0x6ac06881e311aa) (w 0x146c17e8af116f6 0x198c40280fd027e 0x224436381b10726 0x2d4c4d941ab88ee)) (q (w 0x1a9c1ae41b18a42 0x6aa290c5ff05fb 0x4fc0d889379482 0x11dc3e588d5119e) (w 0x23541078a5e8363 0x6c40d584770f96 0x1eac39e41b18cc6 0x94600682510dee))) (q (q (w 0x6f401b818f0225 0x21454986f78382 0xfc41f980ad0e7b 0x235409f851b0cc6) (w 0x29060d881ab0f96 0x28be5138b53145d 0xb5c25c8193074d 0x198c51786f7011e)) (q (w 0x146c1e5882b1482 0x1f2c46a88cf027e 0x24dc33142d78362 0xf40658a5e874f) (w 0x69425c802109a6 0xb0c1d58193031e 0x8dc5138b5305c2 0x1f2c46a88cf0eda))))) (q (q (q (q (w 0xf2c41583a705ae 0x6c60d581b1100a 0x164c46d821714bd 0x6ac3e588d50362) (w 0x198c1e5882b05ae 0xe9c5bd89b28363 0x1f2c0d8813f119e 0x137416a83a885af)) (q (w 0x44c01c8a5f01aa 0x63c0e0851b05ae 0x2dec0de81930972 0x235409f87cb0362) (w 0x198c46781ab074e 0x297c45742d588ee 0x6ac3e588d50776 0x6ae0d882d501a2))) (q (q (w 0x11da0d8c0d113f9 0x164c57941ab8356 0x2a2c2ff88a285ab 0x2ccc1ae88950d4e) (w 0x192c0428a93046e 0x6f407581051342 0xb5e1f180851652 0x17821d3c64b1501)) (q (w 0xe9c55c842102de 0x21459480eb0462 0x2e52118c2d7014e 0x4fc1188a2905ae) (w 0x164c37242318356 0xe9e339860c85af 0x107223bc16d01ad 0x299a118c1ab0462)))) (q (q (q (w 0x1dbc11846f780e6 0x293c20e42318356 0x1dbc1dd88b88edf 0xf8a118c1ab0462) (w 0x1a4154473d8e7a 0x24de16482e08edf 0x4fc28d873d0839 0x24da39ec2310356)) (q (w 0x394089801304b2 0x2144d9c1bd0382 0x146c5ca8a2907da 0x1bee37d800c93fb) (w 0x6ac09f89fd0839 0x1b1c5d9873d0462 0x151a39ec2310356 0x840c781bb01c6))) (q (q (w 0xb8c17482c30116 0x143c16b892f0c96 0x13ac4788afb0d46 0x178c49948f1846e) (w 0xeec45c8a0d11e2 0x13a444d880f01fa 0x1cf6118813f0e7a 0x1cf40d583df0839)) (q (w 0x4c01b893691e3 0x6f40e080e50226 0x10741f38b71010a 0x6ac09f851b11e2) (w 0x2522118c73d0462 0x1cf411884ed140e 0x2e3c58f42318356 0x1c8a0d5c1ab0462))))))))) (q (q (q (q (q (q (q (q (w 0x28239ec00d14f2 0x11ac580471b8e36 0x143c090853691e3 0x24ce2358618925f) (w 0x2eba4fec5e90c19 0x178a0d5c2310356 0x1f42118c6f3179e 0x28a411847d18b26)) (q (w 0x5160258144940f 0x1ea0d6c1ad1521 0xc24162407b8092 0x11be217846e944f) (w 0x11c2236c42f08d9 0x13b43424471885e 0x1a0627686808d0b 0x116a22ec42d08b9))) (q (q (w 0x134146445b885a 0x1a0e2768682851b 0xa42147c04d051d 0x12c0a44291860a) (w 0x51e02581468293 0x142a286c4e90a19 0x12403e44e989d2 0x1166216845880fb)) (q (w 0x1bd2285c4ed1505 0x10c0964a2f87ea 0x4be021812e825b 0x119227fc4e109fd) (w 0x11c2334465808e 0x11a6023846888cf 0x19202fc04100bd 0x10403040658082)))) (q (q (q (w 0x18e020806280c3 0x1112220c4250881 0x13942e54445884a 0x19f6273867c8b97) (w 0x1402221c4250885 0x139c33d450189c2 0x17ce21585f28cf7 0x9ea28cc4290a31)) (q (w 0x10c095427b808a 0x9e602282788257 0x282213ec04504f9 0x10bc5394a098716) (w 0x293e3128b7e9483 0x2aaa4cbc6c3132d 0xff43774a738b7a 0x1bde1c386f694f3))) (q (q (w 0x13224dfc041137d 0x13b453844c99406 0x29c62158afc9407 0x2652540c0fd168d) (w 0x10c57b49958d8a 0x288e1c08a229507 0x29ea545c3271789 0x1c1c0064a7b8d82)) (q (w 0x1c06380800c8e0f 0x282006c7050019 0x1c5405047058e32 0x28638e80a08e2b) (w 0x1462256c7750959 0x1e4c2f945198f02 0x1b6e3d786da8be7 0x1e1a38cc7ab0ec1))))) (q (q (q (q (w 0x1eac3ce471d8f56 0x1c563d587148ec3 0x1e5a3adc7ad0eb5 0x1eb437d47758f5a) (w 0x1e063d68a568df7 0x1c923b2c7a90ec9 0x1ea428c47258f52 0x17ce3d485f28a33)) (q (w 0x1da2380c7a30e01 0x1e3c00647698f1e 0x2863c780a0801b 0x1c42256c78f0959) (w 0x1d5c38947118eae 0x1ca63ab87288e27 0x1cea398c7570e61 0x1d5c3a1473b8eae))) (q (q (w 0x1c1e3ab87068e87 0x82216c42d0041 0x108c01044b18962 0x10be21780208847) (w 0x8225bc4b70041 0x23bc01047578f9a 0x1e3e47480208f0f 0x823c9c8750041)) (q (w 0x2444010479790a6 0x1e8e48080208f3b 0x823d4c82f0041 0x23e401047ab9206) (w 0x1ebe46780208f5b 0x823e6c8950041 0x2024010482f9212 0x214e48680209013)))) (q (q (q (w 0x8243ac8fd0041 0x7425c4021920e 0x5600a84b8803b 0x119200fc01f0971) (w 0x109c2334465884e 0x11a6213846888cf 0x119a232c4e308c9 0x138c234446789c6)) (q (w 0x11be275846e88d3 0x11c2236c4eb08d9 0x134148447189d6 0x108e3e784228523) (w 0x1d5a217c04f085d 0x1f5c3c344b9807e 0x13ae2758a408eaf 0x1e4a3c3c7d30f1d))) (q (q (w 0x1eec3cb478f8f7e 0x1e5e3fc879c8f27 0x1ea23cec7e90f45 0x1fac3d547a38f6e) (w 0x1eae3f087ac8f53 0x1eba3d6c7dd11e9 0x1f0c3e647af8f96 0x1f363f8882e8f6f)) (q (w 0x214a404c7b31011 0x1f9443a482f8fea 0x863f780208fcb 0x2ec2429c6c5125d) (w 0x743d748759172 0x235400a88d50586 0x233e00e87ac912b 0x23a649582c3002a)))))) (q (q (q (q (q (w 0xd9a477c197096d 0x92441e48f5868a 0x15340a448f99046 0xeb247ec17d02e6) (w 0x24061f180ad0316 0x240e430865710c9 0x1aaa483c5ed0d55 0xcf448049098bd6)) (q (w 0x1a406b490d866a 0x24be1fa83a89223 0x290655982890f2d 0x295e1a4834b1351) (w 0x160a548c1931529 0x19bc1744a93832e 0x2a3a555c4570076 0x2d945744a8f8672))) (q (q (w 0x2ae61ef837d082e 0x2b4039833b0551 0xdd41b8813707e2 0x2712578c25304fe) (w 0x26aa4e2c33b0666 0x5da211c4230eae 0xda408b81750546 0x21417042a384ca)) (q (w 0x76c073814895ef 0x2bfe190869695fb 0x26de27189b708d1 0x2c0613482390539) (w 0x2a0a597c6ad1191 0x48446c4b3384d2 0x7c00e87cc9697 0x2d964e68aee96a7)))) (q (q (q (w 0x233a599c26d1665 0x17455148cf803e 0x7c00e87a296d3 0x7c00e89da96f7) (w 0x2e0e235849896ff 0x231c1dac3b51085 0x7400f878e9713 0x343a382ba9727)) (q (w 0x2e5623085448577 0x26225cdc4f513a5 0x196c5634b9d864e 0x2eae1d888c8973f) (w 0xec44634bad8d5a 0x543d74bad975a 0xd725d8c01f003a 0x144c2934bb58492))) (q (q (w 0x2e4e00a8b92976f 0x3825dcc5510bc1 0xa825dfc5130236 0x7e40ac4bc180ba) (w 0x545a94bc580ae 0x108419e8a2a96a7 0x2f1e3f88941072a 0xd7c5e383b71111)) (q (w 0x2f263598978978f 0x1ab44718bc7131d 0x545bf4bad975a 0x2eb459788c696ff) (w 0x2eb6357897a965f 0x2f1e07e835d0492 0x2f2e382876508cd 0x23244c6834d178d))))) (q (q (q (q (w 0x2cbe5978957103e 0x2f1e2aa86270d9d 0x1bba5e6c4ef0bc5 0x1dda5e7c6eb061e) (w 0x18025e8c5870b22 0xc0c3414bd3886e 0x2f561f586ed083e 0x2f5e07981011345)) (q (w 0x2f6607b85950a4d 0x7c00a801d0f6d 0x19cc375489b9136 0x9142ff4bdb8d1e) (w 0x2f7e32c869697bb 0x5525f0c05d1639 0x23125f1c0430082 0x9045d44be58762))) (q (q (w 0x2dee00a8b7a9753 0xde246ac8d51761 0x2f9e1328bb1822e 0x2fa631385e91185) (w 0x108420d83e915d1 0x17025f6c37f17d7 0x544674bef879e 0x14442c38526919f)) (q (w 0x19342f585fe97e3 0x2fd6072811297e7 0x22a45fbc9c3131d 0x2fe41d888e297f3) (w 0x2fee59786ad118e 0x3940c680150225 0xb7c57481c1037a 0x2ffe4e1899097fb)))) (q (q (q (w 0x2ffc600c3b111c9 0x2cbc5fd88ab1192 0x7c00e8792965f 0x19645674bfb802a) (w 0x2fee42c8bfa97ff 0x219a601c4310079 0x2cbe59788690d5a 0x2fcc301843d0f01)) (q (w 0x17b45c286aa980b 0x1aaa603c353047a 0x1e02604c4290856 0x1ccc1004c0b8bde) (w 0x14a426184428403 0x1d6437d85130a4e 0x4ba399c7150e2e 0x15ec293412f8e7a))) (q (q (w 0x7dc208473d8a22 0x302c3554c0d864a 0x144c08e843308d2 0x2a9427b84830902) (w 0x1ccc37d876500ba 0x30245f187170e0a 0x10942944c0b97e2 0x1e142ce4c0f8852)) (q (w 0x130c29447858e06 0x16442eb4c118a4e 0x17e414d4c1389ea 0xc5c33c82f90be6) (w 0x13dc2fb84428be7 0x1d642f986950d1e 0x17ce18b86f9159e 0x17cc321863f0d1d))))))) (q (q (q (q (q (q (w 0xc1aa86ab0be7 0xa6a001c3170012 0xa821aac2670452 0x17ca60ac053005e) (w 0x110a1aac31706aa 0x1a5434784f70c9a 0x2d0c56787590cee 0xd5435583531352)) (q (w 0x14a46088003182a 0xc5c5f18bf1181e 0xa7c17c86948007 0xd5618b805d09ee) (w 0x164434b84c50a55 0x13942ed45f389ea 0x343a84c1789c2 0x306e19384109833))) (q (q (w 0x14aa60ec66912ed 0x1a5260fc4bf097a 0x55a610c4e109ce 0x183a611c0430082) (w 0x161c2ec4c258be2 0x30a602e829c984f 0x26a438b8677159d 0x9c14f4c2b8df6)) (q (w 0x30443c24c2d8536 0x1cf639e85270f0b 0x30be02b81f702b1 0x148211ec23d0bfd) (w 0x19a44608c318492 0xc9c4384c338c96 0xd1c5da4c35863e 0x25f261cc8dd186f)))) (q (q (q (w 0x2f6e5ed8c3b986e 0x108420e83eb0729 0x2f6c61fc313187b 0x1acc61d83b11872) (w 0x2f6e36386e90c96 0x10825e6cbcd0d2d 0x28a420e4c39818e 0x3f45ed4c3b810a)) (q (w 0x1acc61b897697b7 0x310635e8a6c986f 0x30da621c54f0bc1 0x825edc0fd17b6) (w 0x24f400f8015003a 0x148261bc66d127b 0x230407e8c331752 0x2f6c374864b0d66))) (q (q (w 0x2ff461d4bdb965e 0x19b43fd8c3b8382 0x1ffc07580ff100a 0x1ecc1db835d0762) (w 0x9241a386e9101e 0x200c41086b3102e 0x24ac467480f97b6 0x3ac61d8836919f)) (q (w 0x1f74495835d0772 0xedc43e866d068e 0x253c12483b111ae 0x1f7637489590d66) (w 0x22ea495c9c31139 0x20ba3eec80f0fba 0x251400f8015003a 0xbe457084fe901f))))) (q (q (q (q (w 0x14a2570c68f0d2e 0x1ddc383851301de 0x2f6e32c864d0bf6 0x1e0261dc79f0cf9) (w 0x30165f98c050cb2 0x2da2622c3d906cd 0x26e40564c47936e 0x192c2c1818d15d2)) (q (w 0x1fd44a286770d1e 0x1c742e54c4985d6 0x110c2ec871d8eb2 0x279c2ca81f3182a) (w 0x312400188450a1e 0x17cc1aa89430dae 0x311e62387328007 0x19cc32582b70c91))) (q (q (w 0x1d6459a86050df2 0x2494221862308d6 0x260c2188c4706aa 0x1af435d8aad12ca) (w 0x1fcc34c869b0d3a 0x91c11b89431216 0xd74124897b0476 0x17cc5e28bf1068e)) (q (w 0x1b5c3bb42b781fa 0x137259ac71f1816 0x192c2778449011e 0xc3478695101e) (w 0x24945f8897b0cee 0x110c556400386aa 0x1be438387590a26 0x2cd41aa80030eee)))) (q (q (q (w 0x2cd60f981528007 0x302e1508227053d 0xa82623c08b0079 0x1c12624c0530496) (w 0x1f745d54c4b83ee 0xadc1188970989b 0x8c635f88ab07d6 0x2ba415bc3b71115)) (q (w 0x107418982310386 0x251435f88ab07d6 0xc42242318fea 0x8dc123823b0492) (w 0xedc1ae888b0772 0x17cc5f88bc5068e 0x23944a1890b0fe6 0x305423f89248007))) (q (q (w 0x2ccc54f89b700a6 0x25944c1826504da 0x2bbc54e836706ca 0xf3c1f588ab069a) (w 0x281c057833d083a 0x25144a1890b0fe6 0x222c124897b0fea 0x25c41a383b706ba)) (q (w 0x26244c882310006 0x30fc4ab881f11ca 0xe4c888e50d8e 0xedc4458ae91879) (w 0x251436380030386 0x3f447289910fea 0xd9a001c81f12ae 0xa6a118c3651666)))))) (q (q (q (q (q (w 0xa11cc23904d2 0x2cbc3ee88c9189a 0x17ce33a860a8007 0x208c3368bfd1879) (w 0xedc1dc86e91092 0x213c42c87bb10d6 0x1f7643486c70762 0x212a42cc3b11099)) (q (w 0x2cba4a2c6bf1386 0x1f76001884d0fba 0x274a4d7c0eb135d 0x8f2597cbe3181e) (w 0x139c346423d8bda 0x2a6c3e04b3389c2 0x305660a844297fb 0x7360e781cd0745))) (q (q (w 0x30f621484250a49 0x175a61fc14f0539 0x1a5a626c4e109ca 0x19743724c4f817a) (w 0x105c52c8ae898a3 0x7ac08f815694b3 0x3156189868e98a7 0x56262bc5110a49)) (q (w 0x1d341984c598176 0x31761a68a9c98b7 0x1bec3a683311815 0x2b02198c7170142) (w 0x186a3a6c43f0496 0xd8414f4c0b8512 0x2b3c2f689a898bf 0x318e352860e98c3)))) (q (q (q (w 0x31961a6811f1889 0x17f2553c34d154d 0x19f434a4c678bd6 0xbe4178829a98d3) (w 0x31b628986aa98d7 0x1762637c353120d 0x1f72638c1c703a2 0x17ac5ee4c738776)) (q (w 0x31de289852898eb 0x232a63cc33d1371 0x23143e888bf140e 0x21bc0d58313067a) (w 0x22bc45c87c70792 0x1f7463988bb078a 0xf641eb87048fa3 0x31ce32b82d6940f))) (q (q (w 0x1a3c27e84f513a9 0x190c35549d58d2e 0x31ee0758afa8c87 0x31f62fe86a50a49) (w 0x1864146c30d0519 0x9c414f430d8c3a 0x10dc35085fc98ff 0x1bea640c65718e6)) (q (w 0x2a62641c34f06a2 0x268a642c245063e 0x31d2643c5150a2e 0x167c2f046558caa) (w 0x32261e188e498eb 0xbf4645c2490c01 0x2f6c2fe4c8d8492 0x32462188498991f))))) (q (q (q (q (w 0x1bba649c5510a7d 0x8cc1624c9587de 0x1bfc531882e992f 0x326e127835c9933) (w 0x119264bc305192d 0x4b264ec6fb0ec6 0xd9438081cf0e4e 0x30266048a9b06d2)) (q (w 0xd9a64fc8b916fd 0x3f46464ca1939a 0x16c42d08b7e991b 0x2fa445a4ca39172) (w 0x1a0a5f4cac70bfe 0x329637786eb061e 0x2dfa653c0fd15e9 0x2dfe45c85a90b7a))) (q (q (w 0x1082654c9c31195 0x32b610a8cab867e 0x1a52657c65b0d1d 0x1c1c3af4cb189ee) (w 0x161c2c88bd69967 0x32d61248a7c97af 0x2e6a55dc0f51575 0x1a943054b9b89fa)) (q (w 0x14418982a8996f 0x2ffe3268bfe9973 0xa8265dc50f0a69 0x174c34a4cbd8482) (w 0x330621b88c0997f 0x323a661c4f70bb5 0x8fc55686a50a22 0x1062540c4371502)))) (q (q (q (w 0xa241bc4c8f95d2 0x123c10d817a998b 0x331e65488ae891f 0x1202664c6a10dc9) (w 0x36c0954ccb88c6 0x96404589368257 0xc401b82ae999b 0x334607e8afa999f)) (q (w 0xae43244cd38a1e 0x335e124829a99ab 0xf146634cd9864e 0x323266dc6ad1192) (w 0x33242fe4cdd886e 0x8145b88c8e99bf 0x195c65a4c8f842a 0x33862d785e0996b))) (q (q (w 0x338e2e485c713a5 0x2302672c1e302e5 0x1ac445d4ce78d5e 0x195c1248ac699d3) (w 0x230435888bb118a 0x33ae35688c90d5e 0x22bc437821114a5 0x294e1e283c9175e)) (q (w 0x2322676c6290d9d 0x21341c686ad14a6 0x1b3a529c80319d6 0x288445a4ceb8ab2) (w 0x2fa2677c80314a6 0x230446282490cae 0x1ac435786cf1176 0x15b435688c90716)))))))) (q (q (q (q (q (q (q (w 0x21344018a53116a 0x92454c4a5399de 0x1ab41e288c897d3 0xda2529ca53115e) (w 0x317c0ab4cef9906 0x3bc07d86fa98bf 0x118c5aa4cf182aa 0x33d6641871699e7)) (q (w 0x339a5cac1171729 0x223c52980fd15ea 0x552529cce919b6 0x9a44d54297852e) (w 0x7e40ab4cdb84da 0x55c0e48aee99cf 0xcfc5ae4ce98242 0x28a46568bae99ef))) (q (q (w 0x22bc1c48cf70832 0x22e43e388cb078a 0x294c42686ad1192 0x9c4353860c94a7) (w 0x6342c14cf9953a 0x33f6631853499f7 0x33fe05c80b50bb5 0x2e32680c0290889)) (q (w 0x67c0a94b8d8422 0x144c08d8bbf0a4e 0x2e434b419f81ee 0x34160318d03816e) (w 0x6842c6815917b6 0x61c0d14d0781ee 0x54c031811f0162 0x30ac34640b182b2)))) (q (q (q (w 0x7cc0f781e509fe 0x144421e85fb0162 0x1cbc68385270a56 0x2d0c380870b0ef2) (w 0xd1464d8a81033e 0x231407b8a0d047e 0x22ec3e288b1116e 0xd145b240b18d6a)) (q (w 0x26c41f686ee833f 0x178a0f2c8b90f8e 0x22e43e381e516be 0x1adc26a845883cb) (w 0xa3449941ef806a 0x814056428d953e 0x4c609881728e03 0x180a380c2150e01))) (q (q (w 0x8fc4d4472f8492 0x5f40eb81788f8f 0xe0409b817a9173 0x28661c08a1896bf) (w 0x1bb243ac8751195 0x1782615c67f07da 0x15a41e188af043e 0x3fc56d88749a0f)) (q (w 0xf2c46485ad1176 0x22bc10f8d070b0a 0x1d6422045ad8786 0x3fc57948759686) (w 0x342635a88ba9a0f 0x9241e588c91a0e 0x3ac17e86009a0f 0x165468442fd8862))))) (q (q (q (q (w 0x22fc1e588c91a0e 0x3fc5a345ad8b5a 0x16b445a8d090492 0x341e1e588c88b5b) (w 0x1ba22d6c84d0b5a 0x22ec3b685851866 0x3d41e386b510de 0x213412483cb1192)) (q (w 0x27aa2d6c5ad1006 0x17fc29389eb8c96 0x1ad435386a91176 0x7944654c3386ba) (w 0x22dc4628a81116a 0x1ad445d87c51162 0x93c65183c3115e 0x29920f2c0f51866))) (q (q (w 0x21ba532c3870672 0x22bc2d68a65078e 0x7944014a818786 0x31820f2cd071502) (w 0x57c1ba4a818bd6 0xaa41328c089867 0x149c03c86a30a26 0x10fc11b823f116a)) (q (w 0x279c56d8a0d086e 0x79445f80ff0b2a 0x52c1e3886f0672 0x16b41e188af070e) (w 0xd1452988c70d7e 0xf2c464888f1a12 0x7961e188af1952 0x331a604c2650551)))) (q (q (q (w 0x2c44474c618786 0xa4c0f2880318c2 0x2c61e588c90b5a 0x14a20f2c6a70bfd) (w 0x16b62fd8bdb0a22 0x2f6e29486a50bf9 0x9241a580ed06b9 0x328e57c86e498c3)) (q (w 0x2b6a14bc29706d1 0x13b43754ca981fe 0x341e0728582998f 0x2dea390c1d50e41) (w 0x12342364835906a 0x249c5618958891b 0x10bc30e4b7b92fa 0x3222684c25d04aa))) (q (q (w 0xc045824c898796 0x6c19d8262960b 0x273c15782b10022 0x13c1ba853d091a) (w 0xdd40ef80ad0d9e 0x186c1878b7d009e 0xa1c3578a8906e2 0x33415742638c52)) (q (w 0x2de40be448d8556 0x11b4158856d0362 0x98c099813b00e6 0xc3c0ef80ad091a) (w 0x186c1ba8371009e 0xa1c5be86b11512 0x6c13042638c52 0x1cdc472453d8022)))))) (q (q (q (q (q (w 0x33744b4473791b2 0x5dc018817a939f 0x2de614483749513 0x2df608685630a59) (w 0x122e30d848b0c41 0x19220edc1db028d 0x22aa324cb9b0d12 0xf7c20c4d0b9386)) (q (w 0x343e4e188469a1b 0x344620b83110e01 0x1402689c701082d 0x133428645018ef2) (w 0x1c412e82b28ef3 0x345e32b868e9a2b 0xce419f82c51201 0xdc4141827f1a26))) (q (q (w 0x39c0ed4d1387be 0xade1dd82b683b7 0x126a68cc28706e9 0x1b3a68dc07108a2) (w 0x318c29c4d1d8aaa 0x347e12c82b298c7 0xdc2690c33b00d2 0xdd2691c28307f6)) (q (w 0x1bba692c04b009a 0x270c4514d2796c6 0x34ae34186ec9a53 0x1c02696c6830dd5) (w 0x34be210841907da 0x34c640f83c51009 0x34ce1ba81df06e1 0x34d621a843b1345)))) (q (q (q (w 0x6fa69bc5e915d5 0x7f42ee4d39831e 0xa0430d4d3b89f2 0x106c19b87009a7b) (w 0x196c53e4d3f8832 0x1ba26a1c24d1a83 0x76c1b94d458b7a 0xa0c1f883709a8f)) (q (w 0x11b6027846c9a93 0x16b26a5cbd91089 0x189430e45ad847e 0x34fc6568b709a9b) (w 0x27a631589e89a9f 0x9643b74d51850e 0x354e1ef83708edf 0x18126aac2871a99))) (q (q (w 0x18c42288d1b0ef2 0x32de65b85388ef3 0x35c26e81a90331 0xcc16882d90756) (w 0xb6604180110076 0x19226abc3bb1321 0x743cb46498d16 0x7a6acc949003e)) (q (w 0x5ea6adc59f0b56 0x357605280730292 0x40a6afc4f708f9 0x17a45e94d61804a) (w 0x35961e0888c9ac7 0x33d602b805319e9 0x17ca6b3c3270535 0x17ce3b5877708ca))))) (q (q (q (q (w 0x17ca6b4c233051d 0x17ce28885130e0e 0xf146b5cb171321 0x252400a8d589adb) (w 0x22c0c787969ab3 0x231a6b7c1c10376 0x13c23748c794a6 0x11c6027847088df)) (q (w 0x2d4a275c04f09d5 0x21ec5c949419282 0x2d4e60e888690f7 0x221a520ca4115a1) (w 0x11c4db4b93986e 0x30761e28662936f 0x3452131c38304c5 0x18c468d4d158c62))) (q (q (w 0x1dbe19d876e9a37 0xa325dfc351177d 0x1894684428d8c46 0x35c62ab8a7e9a13) (w 0x2bc2185cd250615 0xa4c0014af18702 0x321e2148c868007 0x21d2666c0131999)) (q (w 0xdec6a74875884a 0x344e1bd8d129a9f 0x32da3bcc25d0ef1 0x12e42114cb78d82) (w 0x12e63618cf88847 0x264a66dc04519b5 0x139467149938d8a 0x2e6e2708b9a99c7)))) (q (q (q (w 0x33d267cc4251a69 0xd45554cf58082 0x2d766638b5c9557 0x275239ec4e50e79) (w 0x308457049d59842 0x1926270864895c3 0x187a399cc0f0e65 0x2efa663c04d009e)) (q (w 0x645784bbf81de 0x2aae2298aaa95e3 0x339a39ecc0f0e79 0x29c3414ce780ae) (w 0x2b860228ae09a6b 0x6fa6b9c1930b05 0x94c59f4d758326 0x16bc2ad85e6967f))) (q (q (w 0x35e62a985e09aef 0x2f726bdc37d06e5 0x8ec4d44bdd8bd2 0x3345bb4d7d848e) (w 0x124210841b0602 0x85404081c096ef 0x36060c983aa9aff 0x226a6c1c2c105c1)) (q (w 0x1b3a6c2c5b90b4e 0xba26c3c38b0ad6 0x64c0de4d898116 0x363621b8bda9b17) (w 0xea26c7c3e10759 0x3bc5db4d9187ca 0x365607d874c9b27 0x3f464d85ad06b9))))))) (q (q (q (q (q (q (w 0x6f40428b3a8b5b 0x29160c98a449b2f 0x213a589c05b1625 0x366640288d11782) (w 0x7a6cdc6570c05 0x24342014d9d8b72 0x19ac00f4d9f8602 0x368e336801e9b43)) (q (w 0x7a6d2ca45003d 0x29145a28da7811e 0x369e5228da69b53 0x21a46d5c3c5109d) (w 0x36be1e288d09b5b 0x2bba6d8c3c511c1 0x36740e04db3868a 0x29146ce81bc9b6b))) (q (q (w 0x36de0758db49b3b 0x21a44558a991305 0x21a26ddc3c51b73 0x2e766dd83c5173a) (w 0x368612b8da105cd 0x128424c862708e1 0x26241938db89b77 0x32d446e4db991ca)) (q (w 0x237a6dfc8df1b7b 0x306c4c44dc1878a 0x2e746de4dc391ca 0x306c46f4dbd9b86) (w 0x36b46e18db11b7a 0x78c1e78b0f07ea 0x36a4170823715da 0xb0c6d38da10362)))) (q (q (q (w 0x25f2576c019148a 0x36a637286a10bfe 0x36a44bd8a7d1305 0xe540868b290b0a) (w 0xf7c6c883e30842 0x36e44344dbd8d6a 0x2e746df88e09b73 0x29f44314b9d9b72)) (q (w 0x2c3c1fa8b9d10c2 0x2e745748dbc973b 0x195c4c64b9d8d6a 0x13726dcc979130e) (w 0x10c400f8dbd8b72 0x195c4c185e90c02 0x77418080ad01aa 0x2bb46ce864b05ca))) (q (q (w 0x6452282c31b4e 0x37161e288dc9b87 0x24346e18dc792f6 0x369c6d0864b05ca) (w 0x370e00c8a450586 0x24346e18db11311 0x1ac45ce864b05ca 0x6452282c31b42)) (q (w 0x1ad45768d9d03ba 0x1bf44324b9d9b4e 0x36b41248dc68dfb 0x2e7411b82e1121a) (w 0x6452282c31b42 0x2d125cecda70d6a 0x36740ee8b9d160a 0x369c00c86b515da))))) (q (q (q (q (w 0x192c11b85fe95db 0x28ea582c2e505c2 0x28ee00c8b450676 0x36aa576caed14c5) (w 0x21a4161886b1b22 0xa0459f4b9d8d6a 0x371e1e288909b87 0x25ea6e4ccd71b89)) (q (w 0xc4c4868dc919ae 0x3684132822f05c2 0x1ad400c8a450586 0x2bb46e18da7173a) (w 0x22ac6db8a0c9b93 0x29146e48235046e 0x645318da70362 0x26426dbc6b50586))) (q (q (w 0xb0c35a8db7125e 0x111c1e28d989b6f 0x4340d6801f09ba 0x36d40ee8235046e) (w 0x77405680d51b6e 0xb740d883011b3a 0x645228313121a 0x8d45318dc31b4e)) (q (w 0x6b61618aed1b92 0x366607585850381 0xf144718d91131d 0x36a46cc8a0c9b3b) (w 0xf7c1f188ad042a 0x8c40814d999b22 0x23d439780db005a 0x224435f8345141a)))) (q (q (q (w 0xf143e488d3119a 0x24bc52680af1b8a 0x8940ce8d99161a 0x192c6ce83cf0a36) (w 0x8d411b81ad05ca 0x36843588a631b92 0x2e7400c82c3148a 0x6b65768dc31b4e)) (q (w 0x35826cccd911321 0x23d415080db029a 0xc9c35f8a0d0822 0x364449788e51156) (w 0x26244c8890b0fe6 0x8d411b81ad131a 0x2e7453183cf1b92 0x1ac435a8aed1b86))) (q (q (w 0xb0c112819d0a36 0x2bb66d18990835b 0x369c4868b9d85ca 0x358600c8a450586) (w 0x16f426e82fd0381 0x369c57682e685fb 0x336a576ca450586 0x367608080f3038e)) (q (w 0x2b026d4ca0d11ea 0x70426e80eb0862 0x1dec27f4db58b7a 0x36d400f4db78df6) (w 0x6c4180834301aa 0x8dc6b089910752 0x369c57682dd04a6 0x256400c8a450586)))))) (q (q (q (q (q (w 0x369c6d0897d035a 0x369c5ce8a450586 0x26b2576ca450586 0x8dc34b82a109de) (w 0x26b617282e10c96 0x92414d82650469 0x358616182dd173b 0xb9c11b8da90535)) (q (w 0x10440f189ad1ac2 0x21a445583270d7e 0x255c4a1890b11ca 0x7a4d6c0af0586) (w 0x45c47a42fd85fa 0x35417e4d6182e6 0xb9c17282370362 0x6b452289ad1b46))) (q (q (w 0x28ec1e7892f1b22 0xea45268da707f2 0xbf600c8aed0586 0x28042088d9d1419) (w 0x1afc173823711ea 0x253c4518da3064e 0x218449a88ff11ba 0x28ec05782fd12f6)) (q (w 0xea41e783f9149a 0x36845768d91125e 0x6452282c31b4e 0x358440d42fd835a) (w 0x1afc50680eb01fa 0x26b636388a70722 0x3344d6892f1315 0x6c418089530686)))) (q (q (q (w 0x8dc0d683a9079e 0xb9448682e704a6 0xbf416180191b4e 0x26b46d18988935b) (w 0x207217eca4505fa 0x2d0c38549ad81fa 0x30f407986fa95db 0x36761c28aa09ac3)) (q (w 0x7a5c1c5551705 0x36a63748a450b7a 0x36d64028cdd11a1 0x11b46e4c6850c41) (w 0x32c26e5c92f1b3a 0x16cc4b886eb0ce6 0x2946e58d9f003e 0xc4c11783010686))) (q (q (w 0xb9448682fd131a 0x249466e881f1312 0x36844bd81ad12ae 0x94c4348019148a) (w 0x36a46d382c305ce 0x372e18186849b3f 0x7a6cfcd9f14c5 0x6b422e8d9f09ba)) (q (w 0xb0c0098a451b42 0xc04531445d9b4e 0x243422e80d50686 0xb9c129801905ca) (w 0x207a22ecda70586 0x22ac4348d9f994e 0x5d44d78dba9b9b 0x24bc57e8dcd0ada))))) (q (q (w 0x35428783af1b96 0xd0c4b280d1019a 0x186c30e830308d6 0x2434117845d0c4e) (w 0x25ec0d6895705ca 0x263400c8a451b42 0xb9c1298da905fa 0x22aa181cda70586)) (q (w 0x2644497845d9532 0x21a41818dcb9306 0x8dc12983131b52 0xb0c6d382e705ca) (w 0x607 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66498742336049359281422377),(6,14942159955973048942596),(10,119860593524869),(14,119860593524883),(15,119860593524899),(16,89070240825456),(47,9740061028098951421956),(48,9740205143287027277828),(49,9740205152083120300036),(50,9740205152083657170948),(61,109961968525449),(62,900812294115631236),(80,14942214005766452543494),(88,102261359853597),(129,1703885825068828578298268649308164),(149,10256632915856673923093),(150,10256777031044749778962),(151,1744450650320982405170890815881220),(152,55616491376532992417751176),(159,995364245246484544),(162,100065961246871),(163,963857191877664914),(164,963870386419851410),(180,17046929473),(193,1825580282690812405835944039596036),(207,140193571463193),(213,435807185773713844141019537472),(214,7859240819739455676573),(216,927846538478362758),(230,4501271293853754974231),(237,117658147291287),(242,59380406312996),(247,125907504767117),(256,1947304459941199242945950717706246),(261,8301962670360853946502),(280,19607695129203419520865495694713159684),(284,247724370804678691),(286,59380406231075),(296,2028404381750012634529708617285636),(305,1121523313090568348),(316,10846928735012546469922),(317,10847144907794660253730),(318,10847144912193109418018),(326,69823915659915026832359586),(327,1035923583082487970),(328,126456052408487),(331,292170473846228521325665894420),(337,4381418948600595886251992049705010),(347,16912842811),(349,2150098839976533167854894152990724),(355,102266461061291),(362,563003285439807508),(363,563017030879158357),(364,296760788041313190439944448717391366594693),(382,62266579571649326139539577),(385,71334224258089738657046652),(389,7600887321315891134608),(390,8560329690579020873890),(408,10231381280224242745922140287371230975885530152964),(426,4169401049957542469657),(439,104465954168967),(467,1076425189040603174),(474,1116978477548445755),(494,193137688850243785514731831302),(497,7600927858112328761478),(529,3286111874179291240596150509764612),(534,887298196832829572),(535,109412279795844),(540,3726656680788855390229),(544,11953868503918762827780),(545,11953940561512800755716),(546,11953940565911115702276),(556,954875284611965060),(557,1026932878649892996),(558,76169041809067450147610660),(559,1026937276964839556),(562,179226167279687),(563,179227241021511),(564,179227241136199),(566,14362935495),(567,15436677319),(568,15436792007),(571,515038975655849944966147219596),(581,1071983719471456422),(582,8560118005452542083217),(583,4726336288503675602130811822981265),(598,14942340130748496445506),(599,12953542768),(600,923326993851793540),(602,869299743993495686),(603,986377388634980484),(604,495452588020785193),(612,574473094970082794893887996036),(620,995408229403304106),(623,140203706032315),(628,114912656949392),(629,128107467563177),(639,12396644407632368042000),(640,14315177848892199338000),(645,1076457628526428294),(646,123159329734800),(652,14647120165776485146642),(656,59380406190100),(670,125355601207443),(726,2292182186669716213884942863769606),(736,17114316911),(737,14631403655),(738,1148545463831879849),(741,1576312102422495262),(761,88308405924919262911138901070064552338829990959300612),(801,4501537039771236974642),(804,1360499281025226840769628169463433708523732998),(810,58830650449961),(817,105565599539264),(829,1648379043718709294),(830,1648378493627318318),(832,17047609574),(833,16040902830),(834,17047609518),(877,14757953772948514619450),(879,1148522366168072240),(888,106115154411564),(891,58337054131054968615149713),(892,14352044320389790793794),(893,14499438098204019703812),(894,125355600773157),(895,104466155282579),(896,7600927848764735201414),(897,14794766178158820032578),(898,14610172612439680614406),(899,15089733908562725355524),(900,292183169190877664491053064261),(903,3252489),(904,3350793),(905,3350797),(906,14351918195407746891782),(907,14462598659850004201478),(908,3187015),(909,14794640053176776130566),(910,1463722111738232862),(911,15089787958356128956422),(912,7600855791170697257094),(914,3252503),(916,3350807),(917,3219739),(919,59380406452265),(920,3350811),(921,136127071398036826470888273034426607255556),(923,1135030265762545728),(924,70125113957525223174881433),(925,3350817),(926,307041169819196846699693965332),(929,3350823),(930,3219755),(932,11252865191024542220294),(934,454910294360227845),(937,1556592),(939,89070240825423),(941,3219781),(942,50583374045252),(944,3187055),(946,3252551),(947,3285319),(948,3318087),(950,50583239426073),(951,6789181034780523896965),(952,12483272816),(953,855785096552456355),(954,3219821),(955,15053020595190753755202),(956,69219268219614930226249861),(960,14499618272979467206722),(962,168797668211071234014984479319514989953044),(963,900808995714924616),(967,774708206148550700),(969,756693807639068712),(971,139648849559684),(974,1026909785281298532),(977,729668911339962396),(980,1035916984536039526),(981,963859390498111574),(982,954852191243370580),(983,864780198695960640),(987,819744202422255670),(995,119989614136312752498589700),(998,1116981777828708472),(1000,66498742336053757865033849),(1004,20771479586612699204392610745918062598),(1006,66498742336053757865033852),(1010,1008895386771816544),(1028,729666712316706840),(1031,138553096503420),(1047,1134996176338190460),(1050,119860458913820),(1065,423386199433338905),(1068,102265856204840),(1082,207996898847158477818741964804),(1085,119860459044908),(1098,65893984305373307922112576),(1101,119860459126838),(1113,837765198806908986),(1116,7969822189595405746312),(1123,12483231802),(1127,119860996178004),(1130,119860459208768),(1140,65894279507321682803384404),(1142,1026913084218056728),(1143,8080516166485946712196),(1144,574474001664461016664517189785),(1146,64875347238934),(1148,1026913084486492188),(1150,4320608862524291282464005604655240),(1152,510089633756239082487679156358),(1153,1026913082406707240),(1155,4501537034272000852003),(1156,4501537037571811065906),(1158,510089633756252594936701231238),(1160,62870636635070970534658181),(1162,100066028134454),(1173,1148534466164719670),(1175,140200283398314),(1177,1071984270166909129),(1179,56221544649715656311455884),(1180,106115691372688),(1182,14631403632),(1184,136354073247864),(1186,9408708764687051710504),(1225,423386197889835030),(1226,436896996973273119),(1227,508963389318815791),(1228,391858252256043033),(1229,454914145604223049),(1230,1013416031782568093),(1231,8301962670360853979270),(1232,71333670855769177309012108),(1233,2150158270771006118228631549427716),(1234,864796144299327633),(1235,680108419080183858),(1236,14647012050793696116740),(1237,1582191371073917402547305542893572),(1238,1116976278525354005),(1239,108311895253074),(1240,8301962680807086891142),(1241,299483711205278141886097246020187783889036),(1242,1582186419313723367543556622385158),(1243,3763523139640452431888),(1244,8707655931444088512657),(1245,495452587550883862),(1246,104466155298973),(1247,193140408490553001469529890820),(1248,67627213692964),(1249,17114341559),(1250,510088726951234443319551795358),(1251,4353927053985890885673),(1252,120960977461407),(1253,1071983720276500646),(1254,2089023),(1255,68917036291771183208407065),(1256,972886381230612566),(1257,2150158270771006118235229424582662),(1258,2292179711394543328832672076382214),(1259,977391630326628438),(1260,65289299845457331731734548),(1261,837758600931737658),(1262,954858789118541908),(1263,833258850064728128),(1264,58337054131054968682258568),(1265,69218419556783805007446152),(1266,797230050293841964),(1267,436895897662758932),(1268,1040449724912836774),(1269,16979435613),(1270,864796144097034298),(1271,47834460618772),(1272,68010047216041584393093256),(1273,17114341563),(1274,125357278396474),(1275,7600927850414539522182),(1276,828762948092846230),(1277,12752183431),(1278,531485236082286630),(1279,7121271975400382447766),(1280,64875347238950),(1281,17047609531),(1282,574469467638996418572978274436),(1283,119686534117683002794442758),(1284,9187491964736656031880),(1285,56631627382820),(1286,3691282452),(1287,106115422715932),(1288,8412580045369423429668),(1289,1121523864054464665),(1290,1040450275608436886),(1291,88521357598816),(1292,70126220757662197494259848),(1293,7600900820019675529350),(1294,12550619199),(1295,16912842817),(1296,136902687924377),(1297,62266690297153062937165958),(1298,869297544769233046),(1299,131403183644834),(1300,9408767325230800699526),(1301,77076621928286872113643654),(1302,12483657793),(1303,140203705983159),(1304,101167351906367),(1305,6899911046515867852950),(1306,140200283332778),(1307,50583374045209),(1308,1148520721666203798),(1309,62266579571652625077354636),(1310,106115422871725),(1311,869299194036609193),(1312,9371698170855431282807),(1313,842274297670262934),(1314,986391134342504605),(1315,102815747006621),(1316,55617081735402543207702664),(1317,4612172460519632576532),(1318,9408767324131020636294),(1319,8707903660212067082409),(1320,102266796605494),(1321,16711630906),(1322,102816619552941),(1323,1787965339372404740),(1324,4361228154418976105738733136117894),(1325,127008023060630),(1326,102816619421853),(1327,62266579616690819971547270),(1328,792728653582663789),(1329,104466155413667),(1330,1013416030641660057),(1331,58337459977440638203617416),(1332,725165861937872960),(1333,1117018059966849061),(1334,531476438915391510),(1335,35738288791561),(1336,255045572327589054522597621764),(1337,9334975845334053494932),(1338,508966138030718993),(1339,508966138030858257),(1340,17114259615),(1341,140210792108072183817423701499176711929860),(1342,59380540940324),(1343,8523368657784315240601),(1344,2048768509300306193827614299308036),(1345,1582191373794443236556237485244420),(1346,127008090284233),(1347,118761685704857),(1348,7969822190145161576581),(1349,279798025256529416402686427142),(1350,193137991266184144307630505990),(1351,7121298991500185829529),(1352,986394433817075869),(1353,120960977428627),(1354,106115422937242),(1355,463901000940683272),(1356,463901001410486308),(1357,64874877435911),(1358,463904850171019305),(1359,1040457422434017446),(1360,968375087236694169),(1361,508960089106333704),(1362,328785314464317460),(1363,531457195314110505),(1364,8707786537483153735837),(1365,9298118388183951843461),(1366,46734747664409),(1367,855784545856987286),(1368,968378385771602073),(1369,139653412757623),(1370,8117436673482216865932),(1371,328785314934104084),(1372,510089633756279616533794332806),(1373,436889298781052953),(1374,454914145604149268),(1375,454911396825079828),(1376,454910296172298260),(1377,454916894383218717),(1378,436884899660742676),(1379,486444290798067748),(1380,3579096243393221804052),(1381,972895730301067417),(1382,486445391383535689),(1383,14610298737421724516418),(1384,139650191532151),(1385,968375087236694163),(1386,127558851551271),(1387,508960090381426720),(1388,508960089106317320),(1389,50583374045204),(1390,1040435979876753577),(1391,9334975835989278490781),(1392,2292179709278148300181285718179856),(1393,8707786535833684967581),(1394,436899746758762521),(1395,1582186420220897410657437207363590),(1396,7600927850414807957638),(1397,4353895526038982172710),(1398,9777071615334374490116),(1399,391847256133091353),(1400,62266579616690820777009305),(1401,50583239426068),(1402,55529028526100),(1403,6494033130150792765585),(1404,67626139820052),(1405,563003285440184340),(1406,117659959255191),(1407,508966136890007597),(1408,247722721268752392),(1409,11073413140),(1410,6494033130149181694050),(1411,46731391868936),(1412,17047396476),(1413,17047396417),(1414,17047224445),(1415,17047716032),(1416,139652809531549),(1417,436889300727308305),(1418,17047724116),(1419,17047724132),(1420,17046929467),(1421,64874877337622),(1422,55528558764040),(1423,17046929533),(1424,136904298913942),(1425,869299194036592809),(1426,139652339515511),(1427,139653413257335),(1428,8117346601489669456017),(1429,531478088451285062),(1430,563009333827960853),(1431,17614096571487847502423012084151386128),(1432,247711724743057416),(1433,7584186447),(1434,436865108451442708),(1435,391843405828882440),(1436,70125113957525223174881425),(1437,631411686836476516760007344262),(1438,3252549),(1439,842268249416843427),(1440,104466155430061),(1441,14351864145614343290884),(1442,6899875012220888047756),(1443,454910296507842580),(1444,17114292407),(1445,7896071189864206508055),(1446,1761415),(1447,8523251547150365302934),(1448,508966138030923824),(1449,1139541005369638956),(1450,531472590490353686),(1451,67626139820100),(1452,102265856696360),(1453,62870636635070971071570060),(1454,140200685731974),(1455,65288746528717261757423752),(1456,752184158818066482),(1457,9408767324130752200838),(1458,1148465737426681881),(1459,1148518520494489624),(1460,4169401049959085973529),(1461,1035927977974489190),(1462,125355600224293),(1463,94568469995564),(1464,7600927858112060326022),(1465,855785096552431639),(1466,127008023060633),(1467,7600927854262226182281),(1468,1040432681274597526),(1469,9371972926721147805725),(1470,8117526769666905841817),(1471,1139532214243139642),(1472,118761685459091),(1473,75264155635161002522738824),(1474,454910297178931221),(1475,36876591420795475506798642),(1476,1116994972639232065),(1477,614076597166927522667846434968),(1478,869291496448434329),(1479,1148524020402356384),(1480,106114684551231),(1481,1139541012483276844),(1482,118761684787223),(1483,6383294111765882896529),(1484,117659958976631),(1485,2292174757820739162940200003551238),(1486,6272631665017112363049),(1487,4169419070954866581540),(1488,50583239802905),(1489,11990861078954968186946),(1490,56629010030633),(1491,869299743993724972),(1492,125355868626981),(1493,138550948364353),(1494,138555176222820),(1495,12483526781),(1496,104465886920727),(1497,74960522079071361198981272),(1498,55528692981780),(1499,50583239294995),(1500,1121520017039089824),(1501,106115691405447),(1502,508967237542289425),(1503,382836206641291283),(1504,328789163828871193),(1505,102266796220470),(1506,436871705521192977),(1507,1121523315238314168),(1508,139104864895076),(1509,252563344724350988826827685894),(1510,8302025713055834144816),(1511,2089135),(1512,123314344747336099095494722),(1513,454917444139032612),(1514,9408875411621388148896),(1515,2150175606465360032561455102599174),(1516,436895898602283033),(1517,486444290798026772),(1518,486445391383207977),(1519,508962288599408688),(1520,454903697760395289),(1521,1677885447),(1522,12483166273),(1523,104465885880343),(1524,463926290647744553),(1525,62266800982128802745548934),(1526,75263233198864379468316806),(1527,17113669695),(1528,53332421550100),(1529,62129588445220),(1530,954848343355465860),(1531,136352395354232),(1532,136352394838070),(1533,119860459012136),(1534,100063477383175),(1535,119687825596956837415600194),(1536,138551351017531),(1537,6051198665896525602885),(1538,973055026759360682935169073188),(1539,302093036623936559932040830997),(1540,6789194545579271716903),(1541,1071984270166646947),(1542,292768063391211537),(1543,5704802324),(1544,46734747738132),(1545,508960090515742797),(1546,802215371406646180177395392537),(1547,6510207008),(1548,11695532999000167858180),(1549,508942496181854240),(1550,12886425725),(1551,46734680629268),(1552,7583948848),(1553,2147688455),(1554,531481385576480803),(1555,436900847009046560),(1556,328785315336847385),(1557,140203236270255),(1558,26391030841349),(1559,292756517445337105),(1560,59380406231060),(1561,8006715690937836839061),(1562,864785694038827049),(1563,1139541012483776624),(1564,869295893890867341),(1565,1765472083938951214),(1566,6174711875),(1567,1512804170622910521365),(1568,544987237797502998),(1569,1013430876867469472),(1570,4353697344013394501654),(1571,59243748473242993550229637),(1572,454889953395154949),(1573,980472087565787576298069237766),(1574,6510313551),(1575,508966134742261777),(1576,563017031214661709),(1577,436879402505281544),(1578,97314363261036),(1579,50583642480708),(1580,220690126978818056),(1581,122105640140007374858846224),(1582,463904850439495721),(1583,19042611016973841802141704),(1584,55528088870931),(1585,4353895519990527082518),(1586,531457195313979417),(1587,59380809375812),(1588,110620881936336868807671854),(1589,61026049794084),(1590,4501537032622934736915),(1591,4501537034272000925731),(1592,53332488216599),(1593,4612235519711112863829),(1594,1013430327178862752),(1595,46733807747091),(1596,8707732492637753811089),(1597,671105070465196114),(1598,486444291267928132),(1599,463901001410486280),(1600,4612194980717128228937),(1601,14499438109751106387972),(1602,4169428086949006385193),(1603,262469585527588075253608267780),(1604,16913006621),(1605,55531914428457),(1606,454910296172339225),(1607,510089633645599152091604164742),(1608,7969930299079226622021),(1609,136904298913990),(1610,17114341535),(1611,11544125607),(1612,76169337240737896247361660),(1613,55528692809733),(1614,212947450041573385342862540804),(1615,119860459159610),(1616,1148482779856912406),(1617,563009333223923732),(1618,2089190),(1619,454910295299923993),(1620,50583374045213),(1621,869295894494970001),(1622,869295894494945425),(1623,508967237810782253),(1624,508967237542551600),(1625,11990680904179520684036),(1626,563012082741321769),(1627,495452589698629654),(1628,6789163018732611969033),(1629,531476438915391558),(1630,26391299301384),(1631,4169459609950059102241),(1632,8412553013876390142010),(1633,508960090515644448),(1634,1040435979809480854),(1635,130857454854279),(1636,68726725304412),(1637,463918595744276488),(1638,56221544649715656646959237),(1639,8560118005452541960325),(1640,563003285440184345),(1641,563003285574426649),(1642,49516217569339215357416406451875053602),(1643,55528558764070),(1644,508962287592480806),(1645,1582191373794258791636246970105860),(1646,454910296507883545),(1647,563009333827960900),(1648,1013428677709660317),(1649,2150175607069896720337866078683142),(1650,6789090952341407989793),(1651,436871705521209361),(1652,3209981194294838632456),(1653,1121523864993988761),(1654,1121523315305283753),(1655,973056536625205464232729034756),(1656,973046562987099060803037364230),(1657,4353895519991534002198),(1658,1582191373794627758048966672064521),(1659,9408767325229861380230),(1660,2150185509078721673959301611405318),(1661,120960977199261),(1662,4353895523839958892582),(1663,53332622319625),(1664,11953940565911115702281),(1665,62129654865929),(1666,79793273545154528748314628),(1667,120960977117331),(1668,8523427179288354660498),(1669,1148556456397602870),(1670,869297544769233072),(1671,106115154280476),(1672,39548711528881885392778620303127584902),(1673,62266800995639601359200390),(1674,8449514110450958409861),(1675,563012083211083824),(1676,1040432681274646678),(1677,8449545644995675234437),(1678,1121523864994128056),(1679,70124486732196270763475077),(1680,8560118007651766509701),(1681,1148519072331587753),(1682,12349530247),(1683,1148531166959239302),(1684,1148543262257872950),(1685,140203169136814),(1686,17114644654),(1687,77076621928286873187491974),(1688,138551351246872),(1689,101167352037535),(1690,16040902801),(1691,4353895527688249614374),(1692,8117409651884117090444),(1693,436899746289295377),(1694,1071984270166532259),(1695,62266801009150949997125766),(1696,508963389520060452),(1697,62129320009773),(1698,139104060285085),(1699,7896062248644240433304),(1700,842274297670394025),(1701,76168082578372321199407129),(1702,1040457421292904614),(1703,7600927853713074397318),(1704,1040449724912951465),(1705,869297544769233062),(1706,1040457421293019305),(1707,17047715899),(1708,17047437516),(1709,1013431426489106595),(1710,4381530368342878032642343640907921),(1711,508960089106333764),(1712,118780356360871540405878788),(1713,463926292661215268),(1714,17047060545),(1715,508942494772543524),(1716,1035923583283822759),(1717,17046667364),(1718,17046470721),(1719,628940037776913479627451900052),(1720,1040449724912951449),(1721,120960977428637),(1722,8117553783565471350924),(1723,8301994214252627624093),(1724,1013430876867133593),(1725,869299193969320086),(1726,14647012054643261980678),(1727,8117436673481881297029),(1728,120409275457693),(1729,6899875013320668119180),(1730,995412627852337206),(1731,1121523865665151129),(1732,8707655931444088512645),(1733,8117553783565672751244),(1734,486444290798067732),(1735,869297544165146778),(1736,140200686084266),(1737,50583239335955),(1738,454910294360268805),(1739,42373605005846630055969309873677746310),(1740,1135013221520195708),(1741,563012082606833700),(1742,1121514516997521561),(1743,76167935004421930546028585),(1744,69219046881190300020400268),(1745,9335119974269313196195),(1746,7600977395508267212957),(1747,7600900826617349382285),(1749,105564391579688),(1750,138551351377960),(1751,109964048703560),(1752,12885926000),(1753,47832917008409),(1754,60453375215058437605425193),(1755,15952379012785535331404239574199746564),(1756,1135043460841013357),(1757,75263602228335191608819848),(1758,71334482607099957166186636),(1759,69521647207898644616839209),(1760,126456723120230),(1761,1040434329870999715),(1762,125357211492452),(1763,105565331103798),(1764,1144041312234094758),(1765,623991299934307463403671986212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd925cec2c31739 0x25ea6d4c6a70d36 0x6f25cec313173a 0x291c51d4dcd89ae) (w 0x368c16e8b9d10d2 0xb0c6d38da10606 0x2bd44554a47948a 0x21a44bd8991125e)) (q (w 0x368c6d081c101d6 0x291c5a28a450606 0x207a5cec2c31b4e 0x24942368cdd1b3a) (w 0x373e30d86210c4e 0x2e746e8c4d9003d 0x2e761618a45148e 0x186c3138ac71249))) (q (q (w 0x83c6cf4dd392f6 0x22ac6e98a03149a 0x26344bd89570c96 0x21a46d081ad05fa) (w 0xb841178237168a 0xc0c6d18da7148e 0x2e741d48019148a 0x280c6e74b9d8586)) (q (w 0x6b44ab8b9d125e 0xbf44c68da112f6 0xb841178b4510d2 0x368c1618da7148e) (w 0xc9c6e58a450606 0x2d14434898911ca 0x369c52382e1046e 0x29141818da30586)))) (q (q (q (w 0x291e1bf8d5285fb 0xc0c6d18d9905f9 0x345a17eca450586 0x16cc39b43038ce6) (w 0x10c446884dd1706 0x33406a8d9b158e 0xc041e2834311ae 0x195c12986dd0752)) (q (w 0x646d382e5121a 0xb0c0d682fd046e 0x243417e8da51b62 0xb0c6d382e50032) (w 0x189c501861a973b 0xf146da88d69a2f 0x11b41f88dc89b33 0x36641c28d9d06e2))) (q (q (w 0xb0c4978a471a2e 0x1cdc19382a0948f 0x1b2c0bd85e100a2 0x2bf4236861d0d92) (w 0x2af2364c2370dba 0xf1446b88db0b26 0x3ac3648bb91b5e 0x37446cc820f0382)) (q (w 0x2c341d483af149a 0xb0c5ce82dd148e 0x6b417e8019148a 0xc9c34746c99b4e) (w 0x179a365c6dd0e6e 0xc3c365899f0ace 0x7c26c867305fa 0x298c1618019148a))))) (q (q (q (q (w 0x1874235801f099a 0x192c36486270c36 0xb765228b9d05ba 0x6438083e114c5) (w 0x1b2e26c85be8d93 0xf8a39bc1ab12dd 0x11de20e842108ee 0x44c1728da5099a)) (q (w 0xbf436e86cb0382 0xb0c6d3890d148a 0x640d680130036 0x37440e046cb8d92) (w 0x291448686c901d6 0x2c361618da70032 0x8dc6c88a0d1159 0x369c00c890d05c2))) (q (q (w 0x702586cb0d0586 0x2ae400f811309b2 0x6c48686c9161a 0xb0c00c8013148a) (w 0x1ae2364c1ad1b4e 0x1b740d68da11a2e 0xa246d3892f05fa 0x371235cca450586)) (q (w 0x24bc144886b148e 0x302a523cdc30586 0x1ae4523863b1406 0x6b45228da71b42) (w 0x24bc3648dc305fa 0x36ac17e46b98586 0x235a501c6c91b86 0x1b2416e4a47827e)))) (q (q (q (w 0x31ac61d42dd845e 0x3cc34786fb17e6 0x89432b8a0d0202 0x1f240d688d70c0e) (w 0xbf435c8891119a 0x1b2446e8a0311c2 0x29141618da71b42 0xea41078a4c961b)) (q (w 0x283447380fd100a 0xb8416e88e30356 0x22444708b0d0626 0x368417e88dd11ae) (w 0x6452282c31b4e 0x280c36486b9035a 0x371216ec2fd078a 0x368450182dd0492))) (q (q (w 0xbf452282c31b4e 0x17414f42dd8d92 0x2c360758ca29407 0xd8e1b5869f06c5) (w 0x368417e83c51b7d 0xdae52282c31b4e 0xdae1b58db105f9 0x36aa522cb451b55)) (q (w 0x37325a2c2fd06d6 0x94c51d82e70316 0x298c52281b1168a 0x641618da706d6) (w 0x44a1b5cda505fa 0x1c0406b81c102da 0x6c68883111202 0x133426c81ad0026)))))) (q (q (q (q (q (w 0xb841178da505ca 0xb0c6d38019121a 0x70423b8112845f 0x1a0411783e3042a) (w 0x364417284d9099a 0x369c00d836b121a 0x6b400c80130586 0x73c0a9422f9b4a)) (q (w 0xdae16e822e8623 0x2b223bc4f70d19 0x34fa340cd331a92 0x25221f1ccad07c6) (w 0x354a276c4ed0dd6 0x46c1b4490184ca 0x36c1b4494986a2 0x2916124829c9477))) (q (q (w 0x36225a2c2ed0539 0x9c41b14b9d84b2 0x18438787049773 0x30ee2da86e89817) (w 0x8b2688c13306e9 0x1c2c0304d178bda 0xa845a184f709fa 0x6fa6c4c2390d2e)) (q (w 0x118c29a4d998116 0x368619c81aa9b3b 0x1daa6d2c211151d 0x9c4df4da78e0e) (w 0x36be05c86949b57 0x26326d8c4371559 0x26326dac3c50d6a 0x152c29f4dbf878a)))) (q (q (q (w 0x26e26e5c46b1b93 0x50452f87cd04b2 0x20d26e6c4ed0096 0x16de2dd85a50b6e) (w 0x21142dc85a7101d 0x176a6e8c9571b9f 0x253a25fc5d9097e 0x16946e84dd38d66)) (q (w 0x375666e89528b4b 0x3f45dac69f1769 0x37661e188389baf 0x37564bb8dd51241) (w 0x1a7c6edc0fd06b9 0x377e2d18d729bbb 0xcc26f0cdd712f5 0xcc6673815703d6))) (q (q (w 0x378e314862710a9 0x216c42a8db110c1 0x3f45624de58d3a 0x379e218852c958b) (w 0x322442283c51055 0x97c22a86049bd3 0x30026f6c66b1bd7 0x300636388c7183a)) (q (w 0x307647283c910e1 0x1b144b24def943e 0xdc0e04df19156 0x37ce04782e109b2) (w 0x212c4518dd71139 0x92432b85fe9beb 0x7042c0819a9bef 0xf244c84df9836e))))) (q (q (q (q (w 0x27cc4634dfb911a 0x1b1446c4dfd8776 0x1b0c41f4dff9122 0x1b0c46f4e01904e) (w 0xf146ff4e039122 0x371c4554e059be2 0x381e2c9899a9b8f 0x37044c14e098d3a)) (q (w 0x382e2d4887a9b83 0x2b24cfc4ed133d 0x13b452f40ad89da 0x28ae2768a2a94bf) (w 0x26c250dc4ed1435 0x13b410549b189da 0xc2e276830a8417 0x28a2511c4ed1445))) (q (q (w 0x13b45264a2989da 0x2cee2768b3a949b 0x6c25b1c4ed16c5 0x13b45b841b189da) (w 0x2ae62768ab896e3 0x243200fc4ed003d 0x13b4578490d89da 0x271627689c495e3)) (q (w 0x72574c4ed15d1 0x13b400a401d89da 0x2fae2768bea802b 0x2fb252cc4ed14b1) (w 0x13b43804bed89da 0x33de2768cf68e03 0x353a647c4ed191d 0x13b46934d4f89da)))) (q (q (q (w 0x344e2768d129a4f 0x1c8269fc4ed1a7d 0x13b40d6472189da 0xbf627682fc835b) (w 0x365a6adc4ed1ab5 0x13b46974d9789da 0x368e2768da29a5f 0x2dda4fbc4ed13ed)) (q (w 0x13b43654b7789da 0x1b2627686c88d97 0xb7235cc4ed0d71 0x13b411742dd89da) (w 0xdae276836a845f 0xf8a340c4ed0d01 0x15ec2e543e389da 0x2ea442444ed8bba))) (q (q (w 0x1b0444f4b6d96da 0x229c361897e9c1b 0x2294362895e9c1f 0x38363618e0c9c23) (w 0x384e4ae86c112e9 0x385643186c110b9 0x246270bc01f0f55 0x14b248cc91f0d82)) (q (w 0x1b0446f4e198b0a 0x38347084e1b91b2 0x25d436188a29c1b 0x3876361884a9c23) (w 0x384a70fc6b312ad 0x254248cc91919ba 0x22aa709c89d0d86 0x252a710c9830d86))))))) (q (q (q (q (q (q (w 0x2282711c9510d82 0x247a712c96b0d86 0x76c1d5491f8d86 0x259a713c3f506e6) (w 0x3862714c9850d82 0x55a70cc0eb0862 0x1acc4c84e2b839e 0x38be2d488ce9c5b)) (q (w 0x38c64b985b5108d 0x246671189191c29 0x385647289c31be1 0x21ac4be8cdd12b1) (w 0x253c12485fe9c47 0x253c4ab86570d36 0x3f457d8de09c67 0x375634e8dd51c66))) (q (q (w 0x211c4568c8f17d9 0x26146fd83cb0d86 0x2fb63fc88e71322 0x323e48e8dd7122d) (w 0x378646b8dd711b9 0x38ce4bd8cdd12ad 0x300271ac9c31141 0x2562713ce051c4e)) (q (w 0x21ac71bc97d1bae 0x300271cc6b10d5e 0x1ab41c78c019692 0x37c271dc14b1c72) (w 0x1b1c71d837f1bfa 0x30026f8ce390d5a 0x14246934c018d5a 0x37866f0884e9a4f)))) (q (q (q (w 0x1ab46f88e271c71 0x37f470a4df18296 0x1ab470ac4070d8e 0x38126f8ce391be2) (w 0x37c435683830712 0x38ee3568b0e9c73 0x38e4356814b1c4e 0x2c946a782629c4f)) (q (w 0x37c47138e150ff2 0x375c4ab42638d5a 0x1abc356886912f6 0x1abc6f04b258d62) (w 0x2c9659283c50d62 0x24926f0ce23124d 0x37f2711c8691c66 0x388c6f08e398d8e))) (q (q (w 0x98c3668b25150a 0x38f635686af0d62 0x1ac43578bc71bc1 0x388a5e3ce3d04c6) (w 0x1b1c36786271bfa 0x38f435886af0d5a 0x25325e3cb25178e 0x37946478dd5139e)) (q (w 0x155435686af0d62 0x273e1318bc70aa2 0x25ec4ab8db11249 0x1b345428bc78d3a) (w 0x1ab435786b104c6 0x23746d888d0991f 0x1a7464783c511ae 0x1ac413186cd150a))))) (q (q (q (q (w 0x33b44e74c8f8d5e 0x1ab45e34c8f991e 0x236a5e3c6b10d5e 0x235c46e88d11c12) (w 0x1ac43578bc7078a 0x323c13185550aa2 0x25cc7048926991f 0x33b64c8897d12b2)) (q (w 0xe243678555178d 0x273c3148263191e 0x33dc00c82c49bab 0xf946c884190672) (w 0xe2436383bb118e 0x33b42e28dd5058b 0x154435886af0d5a 0xe2431486cf0aaa))) (q (q (w 0x98e13189cf191e 0x77c1878d350159 0x150a0efcb210dd6 0x2c8602589cf809e) (w 0x98c35886af1231 0x38841c186ce9233 0x2c9431982630d5a 0x236a592ce270aaa)) (q (w 0x1a741e288d719a2 0x2c965928c8f8d62 0x98c59281df0ddd 0x389c2aa8e3b1642) (w 0x386a592cbc703bf 0x323c5924bc7878a 0x323c6498bc6991f 0x98c0ef846f164a)))) (q (q (q (w 0x22b41bf8bec83bf 0x98c35689850d86 0x3882592c1df080e 0x2c9413186ad1386) (w 0x270c7094bc783be 0x98c358869d19a2 0x2f1e5e381df164a 0x25344b48dd710bd)) (q (w 0x2f1e35886af178e 0x1bbc5148d350dd5 0x2c941318df11642 0x155470a4b2183be) (w 0x77c59286ad1642 0x2fb670e88629643 0x11bc48c8c93178d 0xf8a48cc2631642))) (q (q (w 0xb1470088c70156 0x270c71083cb0776 0x2c9413186ad0d8e 0x77e0ef89190712) (w 0x98e4c88bb5162d 0x2c3a162c0fd078a 0xb144ac49198d6a 0xb16473886b1232)) (q (w 0x2502590c3b11169 0x238a592c5a70b72 0x1ad40ef8bc79b7e 0x34d6227852c991f) (w 0x1bfc075882f1ba2 0x2ed42a581ad07ea 0x371c4bd89651192 0x37a41e283b1143e)))))) (q (q (q (q (q (w 0x1afc35e851b1912 0x55a6c8c2c5035b 0xfd41b98dd5822e 0x371c49288c900ba) (w 0x364435f83c50762 0x52c0ef839703f6 0xf144b84d91858a 0x323c35a8d911baf)) (q (w 0x195c4704d918d6e 0x237412485ff1bc3 0x1a6c35b8d9111ca 0xf144344d918d6a) (w 0x1ad46c88dac9bcb 0x16f42d489409b23 0x2632700c8431be3 0x38761e28e1b8d66))) (q (q (w 0x28e44634e2383be 0x29ac1ae4e278762 0x255407e8e231c7b 0x77c34f886711c6) (w 0x16f47174e3f9b22 0x24ba720c8371c5f 0x22ec2de85a911d2 0x390e44e883710fa)) (q (w 0x254c66cc26519b1 0x227445d83f506e2 0x45c0a94e45929e 0x39261fa83731c8f) (w 0x3f45da88a31182 0x52c0ef83971c8a 0xb1471f86bf1b22 0x392e0fd86b30762)))) (q (q (q (w 0x255c46480fd1c91 0xe5c1e283b11b8e 0x3644162814b03be 0x392c0fd8e3f0d7e) (w 0x3f472488589c97 0x7ec725885b1096 0xb140a581df072e 0x38fe71f86bf1b22)) (q (w 0x3f43598bb511b9 0x392e57d88e49c93 0x235c42780fd1c92 0x38fe6c8869d1c7e) (w 0x1acc724cbb512d1 0x375c4a680fd10be 0x36466c88e3f11b6 0x29ac6da8ddd12a9))) (q (q (w 0x77c47188670d66 0x375e0ef88e31b7e 0x2a126eec6b712ad 0x1acc6ee4e3f8a9e) (w 0x6b60d689569bbb 0x35da726c6b51295 0x78c4a8883f09de 0x19cc60d8e3f0d2a)) (q (w 0x393437786eb079e 0x36441628ddd035a 0xf0c19386bd0d76 0x2f8449241ad9bae) (w 0x1ad4722495192f6 0x6b46ee89510762 0xb140a581df072e 0xf146eb83270d7e))))) (q (q (q (q (w 0x254635e8960835b 0x26245f0c6b512a5 0x19920d6c3c5035a 0x13fc2ce86970956) (w 0x2cf43bd87830f32 0x228a2cecc150eb6 0xdd46e3875b8d66 0x2a9414f811704ca)) (q (w 0x2ab4608859d00ba 0xf141e08c2f1742 0x1a7419383c3176a 0x2f922cec0fd0d7e) (w 0x1afc45386ef07ea 0x375c0d6859d058a 0x77c1cb8d910b9a 0x379c23f41ad8296))) (q (q (w 0x3ac07a882b0b5e 0x45c468805d154a 0x14fc2a0846108d6 0x236435d88df0a92) (w 0x1acc46e447f8d7a 0x38fc4688cdd0b3b 0x1af446c86bb11be 0x177a3c1c47f11ae)) (q (w 0x153c2a2804b1a4e 0x224435d88df08d6 0x4fc35e88d90d7e 0x11fc46b878311ca) (w 0xeec51c88ae8f33 0x1afc4488aa5022e 0x1e0c472879911a2 0x6b423f88d701fa)))) (q (q (q (w 0xb140a581df072e 0x21620d6cdd71b22 0x213c377847f87ea 0x6b416286bf1096) (w 0x36e42ff41ad9bae 0x1a6c35b897914d6 0x77c4aa86b503be 0x1e0e57d898c858b)) (q (w 0x3f40ef869d0d66 0x3f40ef869f1c7a 0xb160ef896f058a 0x25f23ccc69b1bed) (w 0x1ad44c887990d6e 0x7ac4db4c119316 0x256260acbc5156e 0x270c4524c119822))) (q (q (w 0x2da456a829c985f 0x372c492863b00ba 0x259435d898303be 0x26244bd82490d7a) (w 0xb1435b86b512e2 0xd5460a8b6895ab 0x7400f842c86ab 0x349e1e5883a982b)) (q (w 0x1e6435e8dcb12b9 0x8ec14e4d77858a 0x18743b182650df6 0x118423480f901da) (w 0x247402e8b6906aa 0x1f9c47f8d770c76 0x1af435d81df0f32 0x35de1628ad50d6e)))))))) (q (q (q (q (q (q (q (w 0x9941768bb10661 0x3e407682a1053a 0x24841e48bb500ba 0x1bf43f6893b120a) (w 0x6b420383eb12ee 0x35dc4a88dcb114e 0x2b5435b8c110d7e 0x1e644bf4331858a)) (q (w 0xb1435d833112ea 0x25b2198c6b715aa 0x2b5419889690f32 0x1afc49543318d6e) (w 0x30441628331035a 0xcc407e82628663 0x19ac548880e84c7 0x10c4302888b0006))) (q (q (w 0x2ab411b82410b0a 0xa2c380835d1742 0x22ac4b287f5153e 0x1a7434f86230d66) (w 0x1afc35e81ad0296 0xb1419880fd0a36 0x1aec35989828007 0x24941aa89889257)) (q (w 0x1aec49580030d66 0xb1419880fd0d7a 0xc35989708007 0x1afc5da8d288007) (w 0x6b4162833101fa 0xe001835584c6 0x3f434e8afb12e5 0x254634e8afa9257)))) (q (q (q (w 0x25d6198800301fa 0x1cde0c58ae90e6d 0x1f441e48a951102 0x2a7c33f804d0e02) (w 0x256c45086231266 0x77c0a5897512d6 0x146c35f86bd0d76 0xc4958407027e)) (q (w 0x256e0d682c50662 0x2a540f189fb0e6d 0xf2445f8881156e 0x228448d83eb0776) (w 0x1afc20381df12a2 0xc4ad892b01fa 0xe0d682c50662 0xcc407e89751c91))) (q (q (w 0x1acc6a540038006 0x1cde00183310d3a 0x7400a801f0fc9 0x6b439b8e349257) (w 0xd5413182c50d7e 0x98c6688d2684c7 0xe34e83310006 0x1bbc36183eb1151)) (q (w 0x77c70d42639302 0x5400e8e16858b 0xd564e18b988663 0x1cde35f86b31a15) (w 0x38b24a8c3b91089 0x2562162c2c50e6e 0x25f412486b51bb6 0x6b4162869f1322))))) (q (q (q (q (w 0x1b144e188a88e6f 0x26024bac1df12b7 0x248c361854f150a 0x25541f58cdd1152) (w 0x25d44b186b50dde 0xb140ef898d12f2 0x14242a785e492eb 0x33744d880ad112e)) (q (w 0xfb4451889d0f86 0x1ad437783eb07de 0x1afc68586bf06aa 0x6b4162873712ea) (w 0xcf452f42c58006 0xeec6fd841d1196 0x2b4410c87f90dba 0x263c00182c5035a))) (q (q (w 0xf7c3e8473783be 0xf2c42382190e6e 0x52c35b8959027e 0xb1400181ad080e) (w 0x1cde0ef898f15a2 0xf944bac3bb118d 0x1cdc6fe82c49307 0x1adc44e4ad5835a)) (q (w 0x1afc57dc6ef07d6 0x304637787369763 0xfb43e189b10fa1 0x146c60883eb07ca) (w 0xc39b814b1762 0x2ec656a86bf035a 0x101c5d8813f15f5 0x1afc0d68737058a)))) (q (q (q (w 0x13bc240473795aa 0x11ac493805d0bbe 0x2acc2a4853f08c2 0x77c4c786bd12ce) (w 0x2bee39b8e3695ab 0x16bc42380f51769 0xc4be8afb15aa 0x2bee3778ad58e6e)) (q (w 0x15244918cdd12a9 0x1b144b185e11886 0x25e43f888a91362 0x15246fa4bb183be) (w 0x2e643e189b10bc2 0xfac1f68bb10d7e 0xc56a873715f6 0x10bc29f4737835a))) (q (q (w 0x15246ad8015003a 0x22742cf89b18b56 0x4fc37783eb1732 0x2b5439b8dfd0d7e) (w 0x6b42038003058a 0x21ac4a281ac8007 0xe0ef800310ce 0x6b608885b91afd)) (q (w 0xb1647383c51c59 0xab239bcad71315 0x144493833b0c56 0x2c1c6d88a5f046e) (w 0xec442388cb06ba 0x1a7c1e0888d0786 0x2b4414387f90d3a 0xc0ef898f1566)))))) (q (q (q (q (q (w 0x25f448c895901fa 0x239c4b981fb058a 0xee46a78846928b 0xdec6a988cb15ab) (w 0x2b440018945050e 0x77c4c787f91566 0xeac0ed8378928b 0xec44638afb87ea)) (q (w 0x19b46b989409763 0x342e2d3801c9823 0xa0c0564d278b72 0xec457d88bc9a53) (w 0x2bee5cc895f050e 0x16de28d85b71ba1 0x226a6a5c3f506f1 0x22aa6adc66d1ae6))) (q (q (w 0x2d244644d778d6a 0x1afc1d88d770d6a 0x25c26bfc945191e 0x1aec57d4d918d6a) (w 0x1ad44724afb8d7a 0x36e61e28d7f9afe 0x1a344578673145d 0x238432b84f70776)) (q (w 0x237446d86bf1122 0x23646e588d10d6e 0x1af46bf8db911be 0x323e4a28c8f0d76) (w 0xd540ef895b12c5 0x7024adcc8f128a 0xb841608701164a 0x1f3408882590116)))) (q (q (q (w 0xf946e186ff0672 0xf2442188c71112 0x26343f883cb0776 0x77c592c0030d6a) (w 0x323a6bfcc8f128a 0x1afc6bb89451386 0xd6c2ff4db99afe 0x23040f1865702a6)) (q (w 0x1a6c1dd8417118a 0x12c0a186b713ee 0xdec1bb8d53022e 0x50e001828707d6) (w 0xf946e186ff0f6d 0xeec1e4888f10da 0x361438081c09b97 0x96404582e10582))) (q (q (w 0x223c43681110672 0x1f0c1dd83c91b96 0xf2c0a188271b97 0x323c4a280031b72) (w 0x50e6bf86bf12b6 0x256e4b186c11301 0x256c35d86bd12bd 0x50c0ef826292b7)) (q (w 0x354a4afc945191e 0x344e1bd8d13009a 0x251464786bf185d 0x50e0a1895f0d76) (w 0x231c4448339171d 0x1c044afc3bb0792 0x1acc4c683cb1086 0x18942e28e2311c6))))) (q (q (q (q (w 0x323e0ef87f10006 0x64c6bfc66d1281 0x352c1d5833b1b9a 0x231c1fa8dc314be) (w 0xec45d888431112 0xa1c3f883c30782 0xf144c680030296 0x26f40564bb183be)) (q (w 0x348415982af05fe 0x36e612c862b00e2 0x36e46e6cdb11245 0x25543f886ff0f9a) (w 0x231c6e183c31086 0x375e1e088890762 0x377669c80e314b5 0x18ac69087cd1be2))) (q (q (w 0x1fc452680851b86 0x22244638dd71b9a 0xf0c1e083b11086 0x323c4bc80030d3a) (w 0x52c1c983c5131a 0x2ec445486c512c6 0x25140a1895511c6 0x2fd40e04bb183be)) (q (w 0x37c466680851b2e 0xedc42188890e02 0x28a44fb88c70772 0x1fc437783ef07ca) (w 0x50c5d8814b1856 0x1e0c0ef8003128a 0x255407e896f0d3a 0x26e23c1c1df0286)))) (q (q (q (w 0x9644a0896f8cda 0xeac19d87cd0326 0xfd417e8a5f0dfe 0xec44218889118e) (w 0x26343f883c30782 0x251400183c51763 0x1e0c4c086c31152 0x270c4714c8f83be)) (q (w 0x260436188a9191e 0x1e0e4a281df0f06 0x964474833b12dd 0x27ec3d6819314be) (w 0x24bc6e186ff0756 0xec441b887d1176 0x25be46b83c30782 0x2bee35e8afb11b1))) (q (q (w 0x352c5568cc11169 0xec43598153022e 0xa1c4a2869d03f6 0x1672647c0fd0006) (w 0x1a7464788d11b62 0x22bc1dc882a991f 0x25bc4f48c8e9983 0x1e0c57d8143050e)) (q (w 0x25be4a2814b0006 0x27a62d485bd1135 0x36e44518db1112d 0x370c37f87b70d66) (w 0xec4413886d111e 0x1f0c44e83c30782 0x1a744b783931122 0x50c00181df0296))))))) (q (q (q (q (q (q (w 0x22ea4b7c7830d7e 0x373646b8db98762 0x2bec6478d510005 0x3734001814b0f06) (w 0x50c4a2896f07ea 0x375e1d889da991f 0x34844f48ddd0f6d 0x29340428dc30c56)) (q (w 0x8dc5604ddd8f86 0x228c03d84370566 0x27a43598d39037a 0xcec69087b7031e) (w 0x228a03dc897010a 0x225c03d86251b62 0x223c6e18a4d1bba 0xec407e882710da))) (q (q (w 0x1f0c44e83c30782 0x25bc64783931122 0x77c0a5869d15f6 0x1afc0a189450006) (w 0xf144ab407b8f06 0x352a647c8d712df 0xf141d888c91c8e 0x1a7472580fd03f6)) (q (w 0x1e0c35f8dc7128a 0x37760a18c8f01fa 0x23925d5c3c51755 0x37726f3cbab0cc6) (w 0xc03d8dc7050e 0x5203dc7830d7e 0x64c12c833b15be 0xeac3d48ddd94be)))) (q (q (q (w 0xbf41fa86ff13f6 0xec441f88851186 0x37041e283c30782 0xc03d88df114a) (w 0x1e0c35f86bb128a 0x11de339847680f7 0xeac4fd8ddd0fc9 0x22fc1fa86ff1b86)) (q (w 0xec441d89711102 0x236c1e183c50782 0xc03d896b1142 0x1e0c35f86bb128a) (w 0x1ea61dd88ba80f7 0xeec45e496b92ae 0x5fc1d14dc192ca 0x2c142c282b51b2e))) (q (q (w 0x228c38080851742 0x29441dc86b3104e 0xf9451489f7111e 0x30ac37783cf07de) (w 0x1a7434d86990d3e 0x1ec4e1889d0f86 0x1e0c35f8003128a 0x3344455417f8286)) (q (w 0x1a744e1889d02fe 0x1ec35f8143128a 0x1afc4a28e350f06 0x1ec617807b0f06) (w 0x25143c186bb0d7e 0x24442838d5880f7 0x6f40c9818f0f2e 0x297c10b833b010a))))) (q (q (q (q (w 0x38c444688cb1b86 0xf0c1e083b1108e 0x50e2e687f911ce 0x19c20bfcbb111c5) (w 0x141c06a80c91366 0x267c37486b30bc6 0xec441442b58b6a 0x1e0e66086998786)) (q (w 0xfec1fa82b516c5 0x1bbc1fa8783169a 0x50c0bf8afb0d6a 0xc0ef814b0dba) (w 0xf140bf414380f6 0x2d246f3417f91c6 0x30ea0a1c143161e 0x222446385b51822))) (q (q (w 0xf0c1e083b11086 0x30ea4a2c1df11c6 0x223c4d9c5b51ab6 0xf041d8882710da) (w 0x251435f88910786 0x2f1a528c14300f6 0x50c5288dc70d7e 0x2acc4c7414383be)) (q (w 0xec45a488c294a3 0xc0bf86bb11be 0x5fe0ef814314a2 0x38844a286bb16d5) (w 0x50c0bf8e03078a 0x13ac30d414380f6 0x864670417f8c42 0x2c944c744eb8a92)))) (q (q (q (w 0x210a4a2c14303be 0x231c15a8a518772 0x1bbc61583e51452 0x210a57dc98f0fe2) (w 0x26344af83cb0432 0xc0a5894515f6 0x50c03d81df131e 0x50c0ef898f04c6)) (q (w 0x232c3fc8ad483bf 0xa1c1bd8d5304c7 0x50c0018ad11566 0x2454455494583be) (w 0x209a275c6b509d6 0x28a444782b50772 0x1f0c3778c2b07ca 0x267215ac9c309d6))) (q (q (w 0x21b441383e50672 0xeec1e483cb111e 0xd544e182b51156 0x77c35f80030296) (w 0x30bc0a1807b128a 0x77c35d86bf128a 0x2ca452f40038286 0x232c1078a5e80f7)) (q (w 0x4143d74143911a 0xad634d8bd283bf 0x11ba1aace3b131d 0xaa2275c6290c66) (w 0x2a240bc81b1006e 0xe0468c494580da 0x266e34e899a92bf 0x32c24cec0031a61)))))) (q (q (q (q (q (w 0x83c0be4ad5864e 0x2c9603a80ac95f7 0x5f257dc07515f5 0x2ec60858b6b80ce) (w 0x24825e9cc0106a9 0x30064a98977056a 0xf2608c6ad1339 0x288a040c25d0102)) (q (w 0x1a52617cd2516c6 0x1ec4634bef97de 0x1fc41e083b11112 0x41435c87cc9983) (w 0x330444488c70216 0x231a35cc3c10762 0x37c435c4cc18762 0xc40e83c31086))) (q (q (w 0x33466df895b0d73 0x36fa670cbd311c6 0x1ae65e988e30d72 0x8bc52a828f1a95) (w 0xec44218889118e 0x207409d83c30782 0xd5467086b90006 0x1f3235ccbd311c6)) (q (w 0x29263b7833b1492 0x30ba670c67f02fd 0x4ec7134c2f8702 0xc40e838119a2) (w 0x356e237854499a3 0x365e08581050f99 0x1ae26fac20f02e6 0xd545e988e319a2)))) (q (q (q (w 0x2f4e3568e048d73 0x150c00981650991 0x156436786b1061a 0x2f4c357846b0c4e) (w 0x3882668c6b91822 0x37de70183c50d5a 0xad2668c6b919a2 0x1ac46474dfd8492)) (q (w 0x2494357897b1bfa 0x33441e286ad10d2 0x19f400687a49c07 0x7400f879c9c0b) (w 0x38246474e17802a 0x239435788dd0d62 0x132c2d180149c37 0x2e042f28d790f5e))) (q (q (w 0xb7470d88db14d2 0x1ab46f48def1bce 0x1ae46088bd30ab2 0xb766688e0311a2) (w 0x329248fc91f112d 0x180216ec35505ba 0x1a7434d852906b6 0x2e061c68cea86ab)) (q (w 0xf145e986ad103e 0xb7431486b90006 0x304610780ac97a7 0x37fa668c01d1011) (w 0x2f4c40289df19d6 0xb7435c80030c52 0x2004361881885bb 0x1ae416e8df697a7))))) (q (q (q (q (w 0x97412a87cc85bb 0x248c21b85fc99d7 0x1a6c325853f08d6 0x37de0858c469af3) (w 0x25e46bc8df10dd1 0x263442189550d66 0x238c1e283c31b6a 0x1b144b186c31302)) (q (w 0x35e616e86b91152 0x36d616e8e1d11c5 0x25e41aac43706a9 0x155c4aa89231b6a) (w 0x1b144b18d790a9a 0x1ae416e881d1152 0xe2c41042dd8006 0x35e609d8a248d73))) (q (q (w 0x228c44b8e091139 0x25f43cc886a9b6b 0x1b3c314898b1322 0x1ab400186b90d5e) (w 0x15b43578cec9be3 0x1ac43568df10ad6 0x38e4676c0031042 0x37c600186ad103e)) (q (w 0x37fe3568e1519d9 0xeec20d83e514a5 0x21a421b8c8a94a7 0x1a6c4ab897b124a) (w 0x18a435686b10d5e 0x37fc2ac86cf0c4e 0x294a645cdf10716 0x1abc1e5883d0422)))) (q (q (q (w 0x322c6f8838b19da 0x24843cc8de29c07 0x84441b4de38c4e 0x33b435883cb14a6) (w 0x294e6458df10716 0x1a6c676c6570bf9 0x322c6f18a53086e 0xe2c6ff85590d9e)) (q (w 0x3002529ce031be2 0x1ac43578a530dfa 0x156436786270c52 0x294e6f8838b1bfe) (w 0x2b2c5b8848f08dd 0x4ec3678d251af6 0x20847148b270ab2 0x2f4c4e1848f8d72))) (q (q (w 0x383a35cc00314a6 0x1e665108bed0f32 0x38843cc8e09123d 0x270c7088e131c4a) (w 0x123c35886ad0d5e 0xb7435c800314a6 0xe2c10f8bd48f33 0x1794244846e923f)) (q (w 0x87c48f8e0d1926 0x1ae43cc856b1b0e 0xb740018a53091e 0x86c10480ac8913) (w 0x3360668420891f 0x263a35cc0eb02e6 0xb744e187998912 0x294e3778798923f))))))))) (q (q (q (q (q (q (q (q (w 0x255415a8a851245 0x1b144b189790d6a 0x219c535891f1152 0x2074359840713be) (w 0x2c9e24482dd0006 0x153449182b512a9 0x219c5358b2713ae 0x1acc4bc840713be)) (q (w 0x22a4362896305ba 0x1224001881d123e 0x2dc635a8954964f 0x207416e80cd02f5) (w 0x5f2066c0030912 0x29ac1ae80eb16ee 0x294c51480cd0d3e 0x30ac24786b3164e))) (q (q (w 0x1fc4001881d0f32 0x1082066c2dd0912 0xfbc066886713ee 0x30ac2478b2714a6) (w 0xc40e87990fe2 0x14a2066c2dd0912 0x30e46fc469f8d3a 0x3fc35c8843026a)) (q (w 0xf94514869f01d6 0x248c21b8a5307de 0x2c9c5b880cd13ae 0x247c45486c512c6) (w 0x30ac24786b312f2 0x20743f882dd0f32 0x37e2066c0030912 0x260c529469f810a)))) (q (q (q (w 0xb744c780cd131a 0x1b0c5fc40cd8912 0xb7424480cd1302 0x5d40288b1c819b) (w 0x2b4409d8bb501d6 0xc41086bd12ce 0xe045a742dd819a 0x1ae64af886a8913)) (q (w 0x1ae44be832705b9 0x259c568813b058a 0x239c00188210d7a 0x27ac2fe42dd819a) (w 0x1acc4be84371336 0x155c4ac8927161e 0x208434d82dd0a9a 0x33435e89670006))) (q (q (w 0x41458c42dd9316 0x289446583751482 0x259c568813b06fa 0x33400188210d7a) (w 0x4ec1be8a8902ee 0x208435e896705ba 0x1ae60668ad10006 0x1e6646586b31aad)) (q (w 0x4ec16e837d144a 0x208435e896715a2 0x25f248fc0cd0006 0x15344ac891f1bfa) (w 0x259c35c8557124e 0x33400188210d7a 0x1ae468c886a8d73 0x2b4409d82dd06fa))))) (q (q (q (q (w 0xc41086bd12ce 0xec40a142dd819a 0x2b441e188470782 0xb743fc80031042) (w 0x27fa0a1c0cd11ce 0x50c1be848f0516 0x1af44b3813b05ba 0x2b4400188210ff2)) (q (w 0xec44654143819a 0x1ae61d8880285bb 0x247e00186b31a61 0xfd41b88cd91035) (w 0x20140a183b11006 0x200414986c7072e 0x205c00180cd0d7e 0x247e001891f1303))) (q (q (w 0x266e1e286b312c9 0x11f24ebcdd3191d 0x1adc4eb49ff89de 0x2a1c44849d78bea) (w 0x2362529c8d91483 0x33435e899b9336 0x2a260f18ad694d7 0x19c568c20f02e9)) (q (w 0x3264593ca5f0216 0x37a46f787f507ea 0xf143598b4f9bce 0x247c535813b0286) (w 0x29ac3598dc694d7 0x1ea535c0cd0d7e 0x4fc1fa89fb18f6 0x23946f38de91bde)))) (q (q (q (w 0x1afc448869d0d66 0x236c0668143123e 0x1ea4ebc9d714d6 0x4342dd83f513f6) (w 0xec441c887f117a 0x50c35e83c30782 0x25922ddc0cd1732 0x1af42dd8a6b878a)) (q (w 0x16f400a45bb819a 0x1eac03d819316ef 0xbf44fd83ab0dfe 0x22f44b2887f07ea) (w 0x20e41d883c50782 0x252c5da80eb01fe 0x1af45cc895d0b76 0x275c48f80cd0286))) (q (q (w 0x2f4e35a89168b77 0x21f45da80eb00f5 0x1ad44a78e431b9a 0x352a5eac0cd0d7e) (w 0x20f434c8cd704ca 0x18ec3398cc717aa 0xa4c363832715aa 0xec46b88bd30276)) (q (w 0x50c48f83c30782 0x1346a54ad5819a 0x4ec35a8bd51b9a 0xf041d88ad51082) (w 0x2b5648f83c30286 0x22725e9c6b51299 0x1afc5e98ad51aee 0x1b742dd89d7019a)))))) (q (q (q (q (q (w 0x4346e8807a95ab 0x37a46f38def0fea 0xf141e18c8f1b8e 0x247c06686bf15aa) (w 0x2f4e0858ad095ab 0x27ec37f8b270f39 0x220c46083f505fa 0x359c4904b278dba)) (q (w 0xad445a8d4b04ca 0x50c53f8b270492 0x29fe1d883c10276 0x352c1328d671081) (w 0xf0c149869911f2 0x4ec0a18a7f164f 0xb040c580ac94ff 0x2bec52683a90756))) (q (q (w 0xf04447889710da 0x3fc41383b1056a 0xe441248bb501d6 0x1b1c53f88a30f86) (w 0x33414981430d7e 0x2b542dd89d7123e 0x4ec1e28b4e93af 0x16ec48f814314ff)) (q (w 0x1afc4eb8dc713ae 0x1afc52045bb819a 0x247c06686bd11b2 0x2d2445e45bb8b76) (w 0x17824ebc6bd1732 0x1f0c41389e90416 0x275c375867f150e 0x33435f83c30762)))) (q (q (q (w 0x247c2dd820b8286 0x33435e8a6a8b77 0x275c53f8dc693af 0x3340a186bf0b76) (w 0x1af448f8a53123e 0x2ca22ddc0cd0d7e 0x297c00a891f8b7a 0x27ec3d5819301d6)) (q (w 0xbf41d58bb50dfe 0x21fc45e895d07ea 0xf041d8899b1072 0x204c46c8b990786) (w 0x1b7400180cd0d7a 0x1af446c8a6b0286 0x37ac4c0499b819a 0x28bc00a86150cda))) (q (q (w 0x5041b888090326 0x28e41fa8a630756 0x34c43fd87ff1006 0x1b1c00183971002) (w 0x1afc0a1899b0526 0xec41e083c3019a 0x22d415a88c08c2b 0xa6c1328d4b1b9a)) (q (w 0x15341d88143064e 0x266c09d85bb0aae 0x1acc2a68c010c2a 0x266c2dd86150aae) (w 0x27ec0b7807a856b 0xfd451c85851303 0xd6c4a788c10a4e 0x2c9c15a82491752))))) (q (q (q (q (w 0xec40a1869d0276 0x16ec30a86b30a9a 0x37f444b42b59336 0x1afc15a88a3113a) (w 0x155c06686b30a9a 0xad64cd85bb0c2a 0x132c26882d90079 0x22c08580151652)) (q (w 0x297c0c5819300ce 0xfd449783ab1932 0x37bc6f48dc70fea 0xf1430a82b51bce) (w 0xad60a180cd0d7e 0x20ac2d485bd11a9 0x1acc6fe88dc8c2b 0x155c468854d11ae))) (q (q (w 0x266c2dd8003100a 0x260451c49d7856a 0x20ac457887107ea 0x4fc1e583bb0792) (w 0x4ec46b89d711ca 0xad440288910a9a 0x3340a186bf0006 0x1ae215ac99b0b76)) (q (w 0x1ae637785bb87ea 0x260600a801f19a1 0x266e2de80870381 0x17fc32589e90dd1) (w 0x22745da80ff104e 0x1acc45182490d6a 0x33435f869b1386 0xad234dc143056a)))) (q (q (q (w 0x20424ebc1431386 0x1c0457481ab035a 0x26040c5880914be 0x1b2c37f8a5513f6) (w 0x1fec3ff8a91152a 0xeec1e583c91006 0x6b640f83eb080e 0xad435f88010d36)) (q (w 0x1b2e00180cd0286 0x20e443f82111571 0x25946e083cb0792 0x27a409d8d7a93d3) (w 0x50c1f5837d06de 0x33435e82b50d36 0x361444e49e98d96 0x42c04581c1027e))) (q (q (w 0x1b2410886ff0f6e 0x223c413886d07ca 0x1afc1dd83cb0792 0x33415a84070286) (w 0x1afc36589e91156 0x26c2364c69b019a 0x178409f889d18ea 0x20044558553043e)) (q (w 0x33435f80031732 0x1a6c15a86c9080e 0x377440442b593ae 0x370c37f89fb0756) (w 0xec43fd87ff1006 0xad43fe83c30782 0xc0a185bb0006 0x16ee0a1800316ce))))))) (q (q (q (q (q (q (w 0x2174143838106e1 0x1a6e06686bd056a 0x1a6c1fa83b11179 0x50c06686bd11b2) (w 0x247c5fd469b8b76 0x1e4c0c98a5f0216 0x213437f83ab13f6 0xf041d888231092)) (q (w 0x1224662884f0786 0x16ec34d813b056a 0xad423f81428d93 0x257c36482b5109e) (w 0x270c2dd869b0276 0xd5444e447f8286 0x1d6c06686bf0d6a 0xc4008b75112e))) (q (q (w 0x11fc06686bf1732 0x25941e288d886ab 0x11fe06686bd06aa 0xa1c23f8d531b81) (w 0xc409885d0702 0xd5415a80cd0d7a 0xdf46bc8b5888ff 0x1ff443483c5109e)) (q (w 0x11fc1aa82b50006 0x1a6e1aa899c8b77 0x1a6c09d838106e9 0x1a6e2dd828708fe) (w 0xdec1bb813b0359 0x16ec143869b07d6 0xd540a180cd0006 0xd546e341ad88fe)))) (q (q (q (w 0x16ee06686bf035a 0x1a6e1e48a8f10d9 0xeec34d83e5111d 0x1f0c31285c5091e) (w 0x212c1aa88ab0b76 0x6b40018801056a 0x171606686bf0286 0x22ac6da8dcb1229)) (q (w 0x17142dd88a106aa 0x200415a884b16ea 0x6b40a18b990006 0x15020d6c0cd0d7e) (w 0x16ee09d83558aa6 0x201400186b90285 0x16ec0a189c30006 0x371a0a1c1ad08fe))) (q (q (w 0x20040d685530416 0x50c4488b990006 0x13a2105c0cd0d7e 0x17842f284cb1956) (w 0x2dd41058387043e 0x2e64400884b0aa6 0xc15a81ad0286 0xa3a0a1c0cd0d7e)) (q (w 0x22141178a5f014e 0x27ec132829b0482 0xec446183f51a96 0x4ec55983c3107e) (w 0x1afc45280031032 0x218c19386c712b6 0x25fc0a180cd0d76 0x33435d814311be))))) (q (q (q (q (w 0x230c1d888de835b 0x2acc09d83811472 0x206435f88a5035a 0x50c363895b0006) (w 0x2acc4e180cd0d76 0x50c35d86bf114a 0x5042a04003819a 0x5c4107830a819b)) (q (w 0xa2c1f883788283 0x6b618982e08287 0x82e082810b0f59 0xad6082810b0f55) (w 0x11fe082810b105d 0x10e621b84391579 0x2d1c2f585ed17ad 0x7022ddc6010872))) (q (q (w 0xa6a046c5bd011a 0x9242dd45c584ca 0xb144be45bb886e 0x21ac49382c58b76) (w 0x1a6e3fb890f128e 0x2c52105c10d0415 0x22c3d6469b8d36 0x1a6e34d8b0e8d93)) (q (w 0xa6c13286850915 0x25f44c58249064e 0x232c4468a550d66 0x1a6c1d883c110d6) (w 0x1a6e2718bca8917 0x1e02245c48b161d 0x1b2e2ec84bf0b0e 0x25ca3b4c7690e81)))) (q (q (q (w 0x1e5a245c8e70916 0x2cfc52f81330ede 0x1fe4465888d06ea 0xe0414383b10782) (w 0x1dbc3d148198916 0x2cfc69286810266 0xf043c1882506ea 0x20fe1c082870786)) (q (w 0x20fa431c0b11181 0x32a2245c48b1032 0x122c47348198b2a 0xea4182828e8917) (w 0x7740db483f86f2 0x16a40dd48859bf2 0x230e1e18824914b 0x8ce1bc82330751))) (q (q (w 0x5c0c78b970159 0x247e0248b24922b 0x25fe02180470a75 0x3562119c233107d) (w 0x26c62d4899d8b7a 0x256449385bb162d 0x243c3fb854d0aae 0x302a4ebc86b128e)) (q (w 0x335c505802904de 0x25f40f68249163a 0x262c35983271836 0x251c3fb814b015e) (w 0x297c16e426f88e6 0x22343fc826f13d3 0x26740e0426f8782 0x83c042819302de)))))) (q (q (q (q (q (w 0x1fe452f83ab06e6 0x15bc13783cf05ba 0xf0444686c70d6a 0x275c435848b130a) (w 0x2dda137c97302d2 0x8bc6b787970b52 0x122c1e0888d05ba 0x9bc0b1815f0266)) (q (w 0x9be2e4853a82c7 0x6da0b1c16302d1 0x58c473499d8406 0x33fc1504163961e) (w 0x29061828d6893af 0x2ca2529c3a906e2 0xa3c1ba815f1362 0xfc452e80ad045e))) (q (q (w 0x5a46b287f914a6 0x122c4c783851982 0x24aa0b1cb0f02c6 0x58c473428f8b52) (w 0x155c237854682c7 0x34a41bb43858276 0x80c608437786de 0x1cc107817294a7)) (q (w 0x2abc1f980ac94d7 0xe040868a6b1466 0x2abe10180ac94ff 0x1b40858a6b02e6) (w 0x2b5608287e49567 0x2bee37d873f04f1 0x2b52592ca6b155d 0x2043bc4ad58216)))) (q (q (q (w 0xa0c154408188a2 0x2acc19982590ef3 0x5ca593c00f00da 0x14920a0c3810282) (w 0x28cc16e4b3f8886 0x1fe41c08173164a 0x223412c8c46969f 0x2dd6249898b1a86)) (q (w 0x9640568283055d 0x262c6a1888d1a42 0xe04040897d16ea 0x20609b80790ff2) (w 0x2bc415483330801 0x359413f838104a6 0xe0404087970ee6 0x1e45a781370266))) (q (q (w 0x350c446408191ce 0xcec05644019316 0x94c1548b4f8666 0x4144fc879696eb) (w 0x2e5e0af8b778216 0xf0c2b788470102 0x11c44c283810a36 0x239c2458163070a)) (q (w 0x1fe453f82dc8103 0x359253fc16912b2 0x2e8c6804b9984b2 0x19d42fa8ccb098a) (w 0x18d427b89d51abe 0xaa415783131316 0x118c4a3890f0fee 0x22325d1c985124e))))) (q (q (q (q (w 0x2e643cb83c116ea 0x1a9430782651746 0x14ec29c8cb70b92 0x45c099813702ce) (w 0x118c59587f90702 0x26144ac8563124e 0xe144b3808114fe 0x239c4b9848b02c6)) (q (w 0x59e0c480e88103 0x1e5c1ba8283015a 0x1fe4535814100da 0x2d520a0c38113f2) (w 0x25640a08a7f822e 0x15b449384630aca 0x256440c8847172e 0x259c04083810aca))) (q (q (w 0x58c4b98985070a 0x4ec6ad40818916 0x58e3b584648283 0xfc4056891f15a1) (w 0x8cc4e7838587e6 0x78c0ba41418282 0x159605f85da8917 0xc2a4e7c4c510e9)) (q (w 0x4ec0bc81770196 0xc6e18d8cbc8617 0x26724ebc31d13ad 0x73c29b499d8316) (w 0x30e061809095a3 0x2e5e099810502f1 0x2b2c4fc810b085d 0x2e661c0813b0616)))) (q (q (q (w 0x5e25d1c10f0f99 0x4145cc41798092 0x10ba5ccc3810616 0x2b4c24489f9128a) (w 0xa1c1c0813b1596 0x18946848a188913 0x43c3d74945850e 0xec411788ca9433)) (q (w 0x2b4e12f8df69597 0x2b2c4234bb588a2 0x50416e4bcb8786 0x4ec5e587970216) (w 0xf0c42383c1111a 0x243c1624141819a 0x35aa162c7f7128e 0x13bc6484bd58b26))) (q (q (w 0x78c5ea85dd0a4a 0x1e5c099810502ea 0x2ed644685f5176a 0x282c21886370939) (w 0x2f2c5da897d0492 0xf0444683c3108e 0x249c287847111ce 0x21ac4c28967058a)) (q (w 0x8be11787988c6f 0xeec4658385107d 0x1fe411786b31322 0xe141bc483f911a) (w 0xec414e88cb04ca 0x59441f897d0492 0x249c31b805102da 0x1fe40408141058a)))))))) (q (q (q (q (q (q (w 0x25cc1e083c3108e 0x1e5a0a0c8e710d6 0xc2c066810b1596 0x8bc0998796819b) (w 0x2f5456d80eb107e 0x59644689730bea 0x34cc1b883f1123d 0xec414e88cb04ca)) (q (w 0x1bc0b2897d0492 0x18dc1628051124e 0x2040a080cd12ce 0xf0444683c3108e) (w 0x1be473886b12e6 0x8d431082bf0d09 0x1cda066c28904ae 0x1e5c099817503c6))) (q (q (w 0x3ac2188ad3019a 0x22345ea8adb0eba 0x11b42dd83c112fa 0x251c48787f7124e) (w 0x5064b383c3108e 0x2d542ee81170915 0x1274250846109de 0x1d74293843101d6)) (q (w 0x143c4be8bd50c46 0x50c5e98aae82cb 0x262a0a1c10b02ea 0x171c2338763180a) (w 0x243c08b8c410a72 0x11cc2878607128e 0x63c1c283aa845f 0x8bc0a18797020a)))) (q (q (q (w 0x9241d888cb06d6 0x211c3fc888d02ca 0x259c0a083c10786 0x50e3fc8a5e8283) (w 0x83c03389150f2d 0x232c0a180a7014a 0x33429380eb0762 0xf0c423888d17aa)) (q (w 0x239c2dd897d0a1e 0xc6c48789470fee 0x259c473892708da 0x50c3cc40cd80a2) (w 0xe120a1c88d12fa 0x8bc1ba837902da 0xec414e88cb04ca 0x1fe404081430492))) (q (q (w 0x239c4b983c3108e 0xf0403a8051131e 0x2a1c4b38141019a 0x263c435808100de) (w 0x27a2037c8e712e6 0x5f41078d650ff2 0x2bc46b240cd8702 0x42c1d887971196)) (q (w 0x211c1c08b97019a 0x20403788e70786 0x2c94175871a819b 0x3ac09581770e4e) (w 0x45c2e784f90a4e 0x14d45aa84810b92 0x14403c892708c6 0x2e644b3850f019a))))) (q (q (q (q (w 0x2041af814b130a 0xe043fc89470fee 0x25cc1e1884700de 0x13dc4c5414191ce) (w 0x35344be84370906 0x14403c892708da 0x5041438489019a 0x1bc4b987f90102)) (q (w 0x206357897c80df 0x24644ac8e3b00dd 0x220c21b887680df 0x50605d8564819b) (w 0x50e00e80150f0d 0x180a0b2c1931149 0x10f43ae816d898e 0xa260ec8402845f))) (q (q (w 0x77a15fcda708cd 0xd422d41df8216 0x10c0228362858b 0x149c2898d7c8617) (w 0x366218dc0ff15e6 0x42c3c943858216 0x116e17c83648807 0x2a02244cc2d00c1)) (q (w 0x2e1429286ab087a 0x92457a80f30202 0x9c44fe448b868a 0x177405981a2898f) (w 0x1c1428981f5030e 0x3fc18d85270e5a 0x2e544dd40b38b2a 0x720c3c2710c22)))) (q (q (q (w 0x6dc0dd808f0b52 0x1bfc1d782c10512 0x6620d1c105031e 0x3cc5db419983ba) (w 0x143c289812c8513 0x18de12f87ae8acb 0x6661d48199075d 0x286239bc46319f9)) (q (w 0xccc6c14799820e 0x22961268b9e907f 0x31da48cc2590559 0x40464d49e981e6) (w 0x104405f85dc9433 0x16a41c24a8783fa 0x13dc57f4aaf8326 0xa041564acb8cb6))) (q (q (w 0x19b43744aff84a6 0x35645cac5bd164b 0x68c3cb8aaf172f 0xec444688cb05fa) (w 0x211c36e88e70782 0x1be473806f0786 0x2c3a0d1c79f18d1 0x130c0b6406f80de)) (q (w 0x23cc556880682db 0x2a0a17ec429084a 0x32e42084429844e 0x1c3403144c382b2) (w 0xd2c6d88b998df6 0x2bb25dac6a90692 0x17725dbc0630232 0x14aa5e5c59109ea)))))) (q (q (q (q (q (w 0x1d241974bd3887a 0x1d262d48d8a865f 0x55a5eac58515e5 0x10fc52b4bd799fe) (w 0x30063a783cc97db 0x23523bfc7110efd 0x16a46b94c118cda 0x311e19584109873)) (q (w 0x2be2634c2ed065d 0xd422c47858f0a 0x31d6017852a806b 0xf263bc1f70e2d) (w 0x10ac3054c7b89a6 0x4f40b34c8b884e 0x168c2d9801c827b 0x6ec0428a1a82cf))) (q (q (w 0x324e16083429923 0x6f265bcd81101d 0x10ac2fe4cb9933e 0x7a46254cc1884a) (w 0x33161d281b69897 0x331e69c808f0039 0x226a665c18f0379 0x16c45924cd18cda)) (q (w 0x21dc6d18142964b 0x336616586708287 0x1b9263bc1e918ed 0x1f3267ec59b0cbe) (w 0x55a680c1c10116 0x1a8c3c24be797ce 0x311e0fb8c468f0b 0xd9a68cc3330159)))) (q (q (q (w 0x130427f4d299906 0xa7a69cc68f0d2a 0x10402287b9064e 0x356e03982a89aaf) (w 0x1692162c4d50589 0xc50045a58a36 0x23d600188f49403 0x1a6a69bc6c11a6d)) (q (w 0xc58d469b808e 0x23c62ab88f09abf 0x2aca5bac01916e9 0xa4c3e84ab3801e) (w 0x35961b58d6e8fa3 0x2a02340cd250d01 0x1b046794a818856 0xdbe1b78a589a4b))) (q (q (w 0x1b2a39bc6c10e6d 0xc2c53d46cb982e 0xb6605282d894b3 0x2ed218dcc3d0635) (w 0x1a742f940418082 0x132c26686e88be7 0x23c631588f08d3b 0x3582263c6c3098d)) (q (w 0x1b0c0c34a7b8202 0xb6625982d8830f 0x122a2f9c50f0be5 0x365c680448b8006) (w 0x10ac30088fe976b 0xa1c1bc4d01884a 0x197e32f85fc9ac3 0x20226b3c7430f4d))))) (q (q (q (w 0x26026b4c1090222 0x13ac29f4d6b9b02 0x2dae0878b6a9adf 0x2bb602f823f15d9) (w 0x34d201dc03b0859 0x41c5d14d35821e 0x2e8e08881c0820f 0xa726bbc5ef0c15)) (q (w 0x331457b4d7984d6 0x23c65c4cc5810a 0x35ee0a285829973 0x54a6c2c34d15dd) (w 0x176a06ec0ed01ba 0x1f32280c4bf0a02 0x9d45414d8784fe 0x362e1b2836704ee))) (q (q (w 0x366600b800f1011 0x2b1c6d1c35b17b5 0x315a6dac4371b4f 0x320c3554c578b16) (w 0x372e1b5886c9b83 0x2e7201ac4d50069 0x6fa5a7c00f169e 0x1446ea4c919922)) (q (w 0x377604582e69bab 0x180263bc2f918ed 0xaf468b4de39502 0x23dc3ef89d2857b) (w 0xea418486f48fbf 0x1bd7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,119),(6,14942159955973048942596),(10,14631403653),(14,14631403667),(15,14631403683),(16,89070240825456),(26,116561655931021),(29,887299847174111366),(32,2048733839724654999160035051905028),(47,9740061028098951421956),(48,9740205143287027277828),(49,9740205152083120300036),(50,9740205152083657170948),(55,1144037463540572278),(61,544750141319921844904694808710),(62,900812294115631236),(64,17047691364),(70,9334975827192111595653),(80,14942214005766452543494),(86,95668115996806),(88,102261359853597),(89,132044513904474659033296074013411394166790),(97,918828891447042180),(102,8412616112100734443564),(110,17593998188563),(129,1703885825068828578298268649308164),(131,9150544416351278243960),(149,10256632915856673923093),(150,10256777031044749778962),(151,1744450650320982405170890815881220),(152,55616491376532992417751176),(158,824246153520513171),(159,995364245246484544),(160,53332622581777),(161,76473302829213116002795564),(162,100065961246871),(163,963857191877664914),(164,963870386419851410),(177,224306144018503),(178,9335038892430503157908),(179,123709890470035),(180,17046929473),(182,55531578957860),(188,7969822186296669536391),(191,1071983719269867686),(193,1825580282690812405835944039596036),(195,7969961774242463146025),(204,981887534513750162),(207,140193571463193),(209,118478899763831958443261998),(213,435807185773713844141019537472),(214,779216205030457393),(216,105015240040582),(230,4501271293853754974231),(237,117658147291287),(239,7084279393766033498176),(242,59380406312996),(247,125907504767117),(256,1947304459941199242945950717706246),(261,729669461565677652),(279,454911396825112612),(280,19607695129203419520865495694713159684),(281,8486358060652213633174),(284,247724370804678691),(286,59380406231075),(296,2028404381750012634529708617285636),(305,1144020420707934377),(311,4353868498392762802198),(316,10846928735012546469922),(317,10847144907794660253730),(318,10847144912193109418018),(324,6174711827),(326,69823915659915026832359586),(327,9335061429123290472544),(328,126456052408487),(331,292170473846228521325665894420),(337,4381418948600595886251992049705010),(346,7895936133009253769302),(347,16912842811),(349,2150098839976533167854894152990724),(350,49515893028487522547644576202355933219),(351,252561531298705554139634515972),(354,125357748953229),(355,102266461061291),(362,563003285439807508),(363,563017030879158357),(364,4219248810406530747288944932692101),(366,17047175233),(382,14228324419),(385,1076429038002413616),(389,4161200135),(390,8560329690579020873890),(392,283744370790965268),(397,14647129172423097950214),(407,2271823009066154195719340926566406),(408,119861130395734),(426,123709487784086),(433,34088551759894),(437,102815948365981),(439,64986884103283866579869856),(443,57430765657765662059315344),(450,8117346601489736605829),(467,1076425189040603174),(474,1116978477548445755),(494,193137688850243785514731831302),(497,7121285486748617646214),(512,139649520296037),(513,50780861876043571369492520),(529,3286111874179291240596150509764612),(532,12961311734124079178390182511727738884),(534,887298196832829572),(535,109412279795844),(540,454914145604149284),(544,11953868503918762827780),(545,11953940561512800755716),(546,11953940565911115702276),(556,954875284611965060),(557,4353931535042644164655),(558,76169041809067450147610660),(559,1026937276964839556),(562,179226167279687),(563,179227241021511),(564,179227241136199),(566,14362935495),(567,15436677319),(568,15436792007),(571,1076422440597069897),(575,9297888682611179692156),(580,653654103178505948025053118473),(581,20272775686898107076244985668658601990),(582,8560118005452542083217),(583,869290396399902854),(598,14942340130748496445506),(599,12953542768),(600,923326993851793540),(602,869299743993495686),(603,986377388634980484),(604,495452588020785193),(607,53332622811168),(609,3732381840981658155370560411082772),(611,495452590638030889),(612,574473094970082794893887996036),(620,995408229403304106),(623,140203706032315),(628,114912656949392),(629,136904835653801),(630,105784588312519601408966686),(639,12396644407632368042000),(640,117269937010192386619605008),(645,1076457628526428294),(646,123159329734800),(652,14647120165776485146642),(656,59380406190100),(670,125355601207443),(690,10256772556582583205911),(718,139101106634816),(722,995415928467324956),(726,2292182186669716213884942863769606),(731,121510330073116),(733,250093207523070283725272326150),(736,17114316911),(737,14631403655),(738,91812442480676),(741,1576312102422495262),(761,1260132316336918792846868206885571883733925892),(778,1139532214645030940),(795,69218087501875280836968512),(801,4501537039771236974642),(804,1360499281025226840769628169463433708523732998),(810,58830650449961),(815,563005485335814212),(817,105565599539264),(829,1648379043718709294),(830,1648378493627318318),(832,6899911046515465175184),(833,16040902830),(834,17047609518),(844,12483526721),(845,3763460089245669244944),(846,16980254925),(847,460565986559529553624057397393),(860,1148518520494497816),(868,64079451742694310860136532),(869,118780872923781789446062112),(877,14757953772948514619450),(879,1148522366168072240),(888,106115154411564),(891,58337054131054968615149713),(892,14352044320389790793794),(893,14499438098204019703812),(894,125355600773157),(895,104466155282579),(896,869290396399935622),(897,14794766178158820032578),(898,14610172612439680614406),(899,15089733908562725355524),(900,292183169190877664491053064261),(903,3252489),(904,3350793),(905,3350797),(906,14351918195407746891782),(907,14462598659850004201478),(908,3187015),(909,14794640053176776130566),(910,1463722111738232862),(911,15089787958356128956422),(912,797232802361991302),(914,3252503),(916,3350807),(917,3219739),(919,59380406452265),(920,3350811),(921,136127071398036826470888273034426607255556),(923,463922444504735782),(924,70125113957525223174881433),(925,3350817),(926,307041169819196846699693965332),(929,3350823),(930,3219755),(932,9335038892430503157900),(934,454910294360227845),(937,1556592),(939,89070240825423),(941,139100435546166),(942,50583374045252),(944,3187055),(946,3252551),(947,3285319),(948,2679079),(950,50583239426073),(951,6789181034780523896965),(952,12483272816),(953,855785096552456355),(954,3219821),(955,15053020595190753755202),(956,55617340003333672759754888),(959,2760969),(960,14499618272979467206722),(961,12886425756),(962,20605528933519751054439306446489485332),(963,900808995714924616),(967,774708206148550700),(969,756693807639068712),(971,139648849559684),(972,7859177755599434850368),(974,1026909785281298532),(977,729668911339962396),(980,116560715817044),(981,963859390498111574),(982,954852191243370580),(983,864780198695960640),(987,819744202422255670),(995,119989614136312752498589700),(998,1116981777828708472),(1000,66498742336049359281397801),(1004,20771479586612699204392610745918062598),(1006,66498742336053757865033852),(1007,4340698125673790103975380327317520),(1010,1008895386771816544),(1028,729666712316706840),(1031,138553096503420),(1036,53332153114653),(1047,1134996176338190460),(1050,119860458913820),(1055,6899870508621260685452),(1065,423386199433338905),(1068,102265856204840),(1073,125356808290333),(1082,207996898847158477818741964804),(1085,119860459044908),(1090,57733070796056225020788876),(1098,65893984305373307922112576),(1101,119860459126838),(1106,508962288934920237),(1113,837765198806908986),(1116,7969822189595405746312),(1121,94568469504044),(1123,12483231802),(1127,119860996178004),(1130,119860459208768),(1140,65894279507321682803384404),(1142,1026913084218056728),(1143,8080516166485946712196),(1144,8523364146487770816665),(1146,4161200150),(1148,1026913084486492188),(1150,4320608862524291282464005604655240),(1152,869297544769232935),(1153,1026913082406707240),(1155,4501537034272000852003),(1156,4501537037571811065906),(1158,58337570675921678262050950),(1160,62870636635070970534658181),(1162,463042169349179571497212215443),(1164,70124191570778093303955589),(1167,905319193217540233),(1173,123159933714528),(1175,140200283398314),(1177,1071984270166909129),(1179,56221544649715656311455884),(1180,106115691372688),(1182,14631403632),(1184,136354073247864),(1186,69823915515782244624121992),(1188,531454995149824019),(1192,138548935098427),(1197,136354878636151),(1199,1040432130579177622),(1205,138552693702740),(1207,138552692867137),(1210,12483272824),(1215,64877494984711),(1216,119860458881048),(1217,1148524020670374008),(1225,423386197889835030),(1226,436896996973273119),(1227,508963389318815791),(1228,391858252256043033),(1229,9334975827192111595665),(1230,6899798442230055862412),(1231,1013405584475791494),(1232,71333670855769177309012108),(1233,2150158270771006118228631549427716),(1234,864796144299327633),(1235,680108419080183858),(1236,14647012050793696116740),(1237,1582191371073917402547305542893572),(1238,1116976278525354005),(1239,108311895253074),(1240,139654957080733),(1241,76472859967731662085922870),(1242,1582186419313723367543556622385158),(1243,3763523139640452431888),(1244,8707655931444088512657),(1245,495452587550883862),(1246,104466155298973),(1247,193140408490553001469529890820),(1248,67627213692964),(1249,17114341559),(1250,57430765657770061112615070),(1251,4353927053985890885673),(1252,120960977461407),(1253,1071983720276500646),(1254,2089023),(1255,269896318663066720822047588356),(1256,972886381230612566),(1257,2150158270771006118235229424582662),(1258,2292179711394543328832672076382214),(1259,3579091713406389223441),(1260,65289299845457331731734548),(1261,837758600931737658),(1262,954858789118541908),(1263,833258850064728128),(1264,58337054131054968682258568),(1265,69218419556783805007446152),(1266,797230050293841964),(1267,436895897662758932),(1268,5704810515),(1269,16979435613),(1270,864796144097034298),(1271,47834460618772),(1272,68010047216041584393093256),(1273,17114341563),(1274,125357278396474),(1275,869292046204256390),(1276,828762948092846230),(1277,12752183431),(1278,531485236082286630),(1279,114903864623172),(1280,4161200166),(1281,328789163828887577),(1282,574469467638996418572978274436),(1283,119686534117683002794442758),(1284,9187491964736656031880),(1285,56631627382820),(1286,3691282452),(1287,106115422715932),(1288,8412580045369423429668),(1289,1121523864054464665),(1290,1040450275608436886),(1291,88521357598816),(1292,55531041865733),(1293,842261651340263558),(1294,12550619199),(1295,16912842817),(1296,136902687924377),(1297,7010586999660439797894),(1298,869297544769233046),(1299,131403183644834),(1300,1148524020670529670),(1301,9408708773485762183302),(1302,12483657793),(1303,140203705983159),(1304,101167351906367),(1305,6899911046515867852950),(1306,140200283332778),(1307,50583374045209),(1308,1148520721666203798),(1309,4353679326865300561939),(1310,106115422871725),(1311,869299194036609193),(1312,126455314186407),(1313,842274297670262934),(1314,55528088977416),(1315,8154415749262130225216),(1316,5030493195932348730587519055364216),(1317,4612172460519632576532),(1318,1148522920890466438),(1319,8707903660212067082409),(1320,136349911810107),(1321,783714856385847430),(1322,102816619552941),(1323,1787965339372404740),(1324,17115575208504905251150354186911219716),(1325,127008023060630),(1326,102816619421853),(1327,6899906537417474179206),(1328,792728653582663789),(1329,104466155413667),(1330,1013416030641660057),(1331,58337459977440638203617416),(1332,725165861937872960),(1333,55616823408919120069165201),(1334,531476438915391510),(1335,35738288791561),(1336,255045572327589054522597621764),(1337,9334975845334053494932),(1338,508966138030718993),(1339,508966138030858257),(1340,17114259615),(1341,14499555219832951709702),(1342,59380540940324),(1343,680108420758151238),(1344,250093812170447533423001124868),(1345,1582191373794443236556237485244420),(1346,127008090284233),(1347,436899745752399889),(1348,725141668923932745),(1349,279798025256529416402686427142),(1350,193137991266184144307630505990),(1351,7121298991500185829529),(1352,986394433817075869),(1353,120960977428627),(1354,106115422937242),(1355,463901000940683272),(1356,463901001410486308),(1357,64874877435911),(1358,463904850171019305),(1359,1040457422434017446),(1360,968375087236694169),(1361,508960089106333704),(1362,328785314464317460),(1363,531457195314110505),(1364,8707786537483153735837),(1365,9298118388183951843461),(1366,46734747664409),(1367,76472638606797828695203973),(1368,968378385771602073),(1369,55617007930405251917725829),(1370,8117436673482216865932),(1371,328785314934104084),(1372,58337570702943275355152518),(1373,436889298781052953),(1374,454914145604149268),(1375,454911396825079828),(1376,454910296172298260),(1377,454916894383218717),(1378,436895897461399574),(1379,486444290798067748),(1380,3579096243393221804052),(1381,4169419077551936512045),(1382,486445391383535689),(1383,14610298737421724516418),(1384,4353854987594686259231),(1385,69218235075823471862808709),(1386,8264871014483444801632),(1387,508960090381426720),(1388,508960089106317320),(1389,50583374045204),(1390,1040435979876753577),(1391,9334975835989278490781),(1392,2292179709278148300181285718179856),(1393,8707786535833684967581),(1394,436899746758762521),(1395,1582186420220897410657437207363590),(1396,869292046472691846),(1397,4353895526038982172710),(1398,16782842184864790497845191094468395012),(1399,391847256133091353),(1400,6899906537418279641241),(1401,50583239426068),(1402,55529028526100),(1403,6494033130150792765585),(1404,67626139820052),(1405,1338772745269375909803418336673796),(1406,117659959255191),(1407,70126220726139199461548168),(1408,247722721268752392),(1409,11073413140),(1410,6494033130149181694050),(1411,46731391868936),(1412,17047396476),(1413,17047396417),(1414,671105071203450965),(1415,17047716032),(1416,139652809531549),(1417,436889300727308305),(1418,17047724116),(1419,17047724132),(1420,17046929467),(1421,64874877337622),(1422,55528558764040),(1423,17046929533),(1424,109963645616193),(1425,869299194036592809),(1426,139103322087597),(1427,455617249196601954610082660485),(1428,8117346601489669456017),(1429,531478088451285062),(1430,563009333827960853),(1431,17614096571487847502423012084151386128),(1432,247711724743057416),(1433,7584186447),(1434,436865108451442708),(1435,391843405828882440),(1436,70125113957525223174881425),(1437,77076142222855768844140678),(1438,3252549),(1439,802215371997000544479961743364),(1440,104466155430061),(1441,14351864145614343290884),(1442,220702223016165384),(1443,454910296507842580),(1444,17114292407),(1445,7896071189864206508055),(1446,1761415),(1447,8707642418445780492421),(1448,508966138030923824),(1449,1139541005369638956),(1450,531472590490353686),(1451,67626139820100),(1452,102265856696360),(1453,62870636635070971071570060),(1454,140200685731974),(1455,65288746528717261757423752),(1456,752184158818066482),(1457,1148522920622030982),(1458,1148465737426681881),(1459,1148518520494489624),(1460,4169401049959085973529),(1461,65289853400915678338359429),(1462,125355869667365),(1463,94568469995564),(1464,139104864895060),(1465,855785096552431639),(1466,55616971036922052972101768),(1467,628929157296944978227444760725),(1468,1040432681274597526),(1469,9371972926721147805725),(1470,8117526769666905841817),(1471,1139532214243139642),(1472,1121523864993865881),(1473,75264155635161002522738824),(1474,454910297178931221),(1475,36876591420795475506798642),(1476,1116994972639232065),(1477,614076597166927522667846434968),(1478,869291496448434329),(1479,1148524020402356384),(1480,106114684551231),(1481,1139541012483276844),(1482,139101979648157),(1483,1144053408204169373),(1484,1460496911638618596537382763282436),(1485,2292174757820739162940200003551238),(1486,8707655931444424056965),(1487,4169419070954866581540),(1488,50583239802905),(1489,8117526747124300087429),(1490,56629010030633),(1491,869299743993724972),(1492,125355868626981),(1493,16912957505),(1494,138555176222820),(1495,12483526781),(1496,65288783381671362860032133),(1497,74960522079071361198981272),(1498,5030582327614918996534729945268344),(1499,98012288615576076472239108973829457756164),(1500,463904850170945558),(1501,106115691405447),(1502,508967237542289425),(1503,382836206641291283),(1504,328789163828871193),(1505,102266796220470),(1506,436871705521192977),(1507,138555109671032),(1508,139104864895076),(1509,508960089911697440),(1510,8302025713055834144816),(1511,2089135),(1512,123314344747336099095494722),(1513,454914145604182036),(1514,121501739417620),(1515,3579091706258489786385),(1516,436895898602283033),(1517,486444290798026772),(1518,486445391383207977),(1519,508962288599408688),(1520,16979460180),(1521,1677885447),(1522,12483166273),(1523,7010586928184062844936),(1524,463926290647744553),(1525,7121271975400248180870),(1526,119989614221898740826267654),(1527,1148480032755671088),(1528,53332421550100),(1529,62129588445220),(1530,954848343355465860),(1531,136352395354232),(1532,136352394838070),(1533,119860459012136),(1534,100063477383175),(1535,119687825596956837415600194),(1536,14610379787920023584796),(1537,6051198665896525602885),(1538,973055026759360682935169073188),(1539,302093036623936559932040830997),(1540,6789194545579271716903),(1541,1582206226354241226135316910358532),(1542,292768063391211537),(1543,5704802324),(1544,9335119974268373672000),(1545,508960090515742797),(1546,981896882174345348),(1547,6510207008),(1548,11695532999000167858180),(1549,508942496181854240),(1550,138551351410752),(1551,46734680629268),(1552,7583948848),(1553,2147688455),(1554,531481385576480803),(1555,436900847009046560),(1556,328785315336847385),(1557,140203236270255),(1558,26391030841349),(1559,1148518521636069520),(1560,59380406231060),(1561,8006715690937836839061),(1562,864785694038827049),(1563,1139541012483776624),(1564,139102919286941),(1565,139104060448925),(1566,6174711875),(1567,1512804170622910521365),(1568,544987237797502998),(1569,1013430876867469472),(1570,4353697344013394501654),(1571,508942496181723153),(1572,454889953395154949),(1573,119686534126683053747281926),(1574,6510313551),(1575,508966134742261777),(1576,563017031214661709),(1577,436879402505281544),(1578,97314363261036),(1579,68725584339012),(1580,220690126978818056),(1581,122105640140007374858846224),(1582,463904850439495721),(1583,19042611016973841802141704),(1584,55528088870931),(1585,4353895519990527082518),(1586,531457195313979417),(1587,59380809375812),(1588,2271823009066080390728097823064070),(1589,61026049794084),(1590,4501537032622934736915),(1591,4501537034272000925731),(1592,53332488216599),(1593,4612235519711112863829),(1594,414377897445457925),(1595,970578541369217272397672161286),(1596,8707732492637753811089),(1597,71636418715908711663075461),(1598,486444291267928132),(1599,463901001410486280),(1600,4612194980717128228937),(1601,14499438109751106387972),(1602,4169428086949006385193),(1603,262469585527588075253608267780),(1604,16913006621),(1605,64878568857667),(1606,454910296172339225),(1607,138552693751892),(1608,66497819940297229514997894),(1609,58035339221018021035573392),(1610,17114341535),(1611,11544125607),(1612,76169337240737896247361660),(1613,55528692809733),(1614,212947450041573385342862540804),(1615,119860459159610),(1616,1148482779856912406),(1617,563009333223923732),(1618,2089190),(1619,454910295299923993),(1620,50583374045213),(1621,869295894494970001),(1622,869295894494945425),(1623,508967237810782253),(1624,508967237542551600),(1625,11990680904179520684036),(1626,563012082741321769),(1627,9298077851939752878204),(1628,557139516162448719983586525318),(1629,531476438915391558),(1630,26391299301384),(1631,4169459609950059102241),(1632,7248584771),(1633,508960090515644448),(1634,3874403277071281158368234816307345),(1635,66498963701488990584733843),(1636,68726725304412),(1637,8117409653533988511884),(1638,56221544649715656646959237),(1639,8560118005452541960325),(1640,9335119974267702583350),(1641,563003285574426649),(1642,49516217569339215357416406451875053602),(1643,55528558764070),(1644,130307430383661),(1645,1582191373794258791636246970105860),(1646,454910296507883545),(1647,563009333827960900),(1648,9408879926765283516582),(1649,2150175607069896720337866078683142),(1650,6789090952341407989793),(1651,436871705521209361),(1652,3209981194294838632456),(1653,9150616477794412150904),(1654,563012082607079492),(1655,973056536625205464232729034756),(1656,973046562987099060803037364230),(1657,4353895519991534002198),(1658,1582191373794627758048966672064521),(1659,1148524019731210374),(1660,2150185509078721673959301611405318),(1661,120960977199261),(1662,563017030409297997),(1663,53332622319625),(1664,15301369892),(1665,62129654865929),(1666,79793273545154528748314628),(1667,120960977117331),(1668,8523427179288354660498),(1669,995412629328732307),(1670,869297544769233072),(1671,106115154280476),(1672,828762947891437715),(1673,869297544702009501),(1674,8449514110450958409861),(1675,3726467505962992566307),(1676,6530926617748053295238),(1677,8449545644995675234437),(1678,1121523864994128056),(1679,70124486732196270763475077),(1680,8560118007651766509701),(1681,1148519072331587753),(1682,463918596079820822),(1683,121510330343571),(1684,973056536625236998775969464324),(1685,140203169136814),(1686,17114644654),(1687,9408708773486836031622),(1688,138551351246872),(1689,101167352037535),(1690,8117540287063193231493),(1691,463926292795432998),(1692,101553938307238249435103248),(1693,436899746289295377),(1694,1071984270166532259),(1695,7121298997547499757702),(1696,508963389520060452),(1697,62129320009773),(1698,139104060285085),(1699,7896062248644240433304),(1700,842274297670394025),(1701,1148520721598955670),(1702,1040457421292904614),(1703,869295344739131526),(1704,1040449724912951465),(1705,869297544769233062),(1706,1040457421293019305),(1707,92366560567303),(1708,17047437516),(1709,55617081717386495296479377),(1710,4381530368342878032642343640907921),(1711,3691298838),(1712,1040435979809530006),(1713,463926292661215268),(1714,76774906955189633609343124),(1715,3006759),(1716,7859042644861767557144),(1717,7527127368817571987480),(1718,17046470721),(1719,1121524414817165481),(1720,1040449724912951449),(1721,120960977428637),(1722,8117553783565471350924),(1723,531485236350738502),(1724,463893304023736328),(1725,990912326759809175),(1726,14647012054643261980678),(1727,9335169524311380041848),(1728,120409275457693),(1729,6899875013320668119180),(1730,391847256401567769),(1731,74960153085638142573183096),(1732,10323059685930748125403900486127811574508193628164),(1733,19608202219155280939571775580621897732),(1734,486444290798067732),(1735,869297544165146778),(1736,123159597514848),(1737,50583239335955),(1738,454910294360268805),(1739,9150314730021503279224),(1740,89070643503128),(1741,563012082606833700),(1742,4353895523839958990921),(1743,76167935004421930546028585),(1744,3914933431841384573769681948287040),(1745,486444290798026789),(1746,7121298991500185804953),(1747,486444290798067780),(1748,54429986775078),(1749,193140408490553005318760169481),(1750,138551351377960),(1751,508967234253758473),(1752,454910297112125465),(1753,47832917008409),(1754,59380406591561),(1755,15952379012785535331404239574199746564),(1756,116560715481153),(1757,75263602228335191608819848),(1758,71334482607099957166186636),(1759,138555109081153),(1760,7971289067271619719199809886797828),(1761,1040434329870999715),(1762,125357211492452),(1763,138551351492662),(1764,118211795820742),(1765,6899902028320287932460),(1766,116561118969940),(1767,1135028616427438108),(1768,1135028610454421532),(1769,139102448812116),(1770,83022322073625),(1771,837758600931737665),(1772,117658213859393),(1773,46732599918617),(1774,8707642418995938959493),(1775,123709756498077),(1776,864759855247564864),(1777,2048746222752747775117194059366404),(1778,138549739921448),(1779,16913006778),(1780,16913006748),(1781,140200484757679),(1782,1044961021390069893),(1783,16913006764),(1785,61963942288379895728021637),(1786,5030493192607359946244923663122552),(1788,56220954281838906400981132),(1789,17047716012),(1792,1139547059998621724),(1794,2251609940123707495251472887627780),(1795,4612140935321771196489),(1797,9335047908976412041260),(1803,125358956970084),(1804,972894623742074901),(1807,125908309475412),(1813,283744370790965256),(1814,17047527548),(1815,1139532215987970132),(1816,1144053408404865052),(1817,76170739305850545184776217),(1821,17047691456),(1823,127008694264009),(1824,1139532215987372060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b26f8c6bd1975 0x37f62718df79976 0xc423efc92d0fbd 0x13946fe43118392) (w 0x96463d8aa89bfb 0x2140348383138a 0x2e74266891098f7 0xe0e0448383138a)) (q (w 0x101c36e89cd161d 0x24c40fd8c169bff 0x1a8c3528648982f 0x330c4df80290a52) (w 0x56460785cb0bb6 0x192638d878d17e2 0xae4661800500c5 0x5645f886490b96))) (q (q (w 0x1c6c3c687050e1e 0x25c215cc0a10e8e 0xa6a324c8450b66 0x144429346a3848a) (w 0xc2618486828e8f 0x2442701c4fd0bb9 0x31ea704c5070676 0x34aa1c1c383034a)) (q (w 0x19b46ac4b839706 0x232c6c08b9698f7 0xf041d88847111a 0x37fc4c883cf0786) (w 0xfd41b84b97939a 0x37fe0ec83fe86e3 0x178c4d284cd09d1 0x223a4d2c6ef1886)))) (q (q (q (w 0xffa621c345068e 0x26940ec86eb061e 0x16445e941d98dde 0x1b5c36c8784934b) (w 0x2f4e3ad88aa8f0b 0x383645486ad1155 0x2f225d6cbad1319 0x2eb65d68bc98d5a)) (q (w 0xf2341c6070d05 0x1b92707c06904b2 0xfdc65c4e119382 0x63c0b386ff003a) (w 0xeac1c1880e82cf 0x297c52e8d811932 0x2e0a1c1c7f507ea 0x203c03585050896))) (q (q (w 0x295452f8d811932 0x2a141484b8387ea 0x1dc19d8af7055a 0x3f42d68bda8523) (w 0x249421b8989150b 0x1fcc5d6890b1286 0x21141c18e0d068a 0x2eac50f898d0786)) (q (w 0xa440564af7878a 0xeac12c82c10316 0x32e63fa8c990752 0x32e45268b030521) (w 0x1fd457b86330aaa 0x21141c18e0d01fa 0x2eac50f898d0786 0x2bbc4b24291878a))))) (q (q (q (q (w 0xe0c70683450522 0x263450f8bab172e 0xa461e283c3108a 0xe0e5d68af51c19) (w 0x1fd450f8bab1706 0x249407e83c3108a 0x1abc1488de51c66 0x2bde1e2851b131a)) (q (w 0xa446f280fd0705 0x1b346dd4383878a 0x51c22585051472 0x326437f8cb700d6) (w 0xe0c1fa8a5f14ba 0x3794719892515ee 0x1fd442286af0522 0x287c1e183c5131a))) (q (q (w 0xa4628d814b1756 0x222461c8b951281 0x210c1d888c70782 0x231a1c1c2910786) (w 0x1ab41c1444b8766 0xfdc6f542918522 0x6fc06281ba8707 0xd94641877a818b)) (q (w 0x1b36570843f09fe 0x2b44cf833b1989 0x23c6b985c28ef7 0x1dec0b3811295c3) (w 0x99411b8ddf0ede 0xfdc0a58a01141a 0x1bbc3fa8a4d07f2 0x146c0a58dc70726)))) (q (q (q (w 0x3f414886c7172e 0x1dee1e284071bde 0x267c00a80851c11 0x295452f8d811932) (w 0x101c6f7877b07ea 0x130a3bdc3c50fea 0x28045068265046e 0x52c6e383930987)) (q (w 0x267e07e8b97080e 0xfd452a8d611a55 0x7ec5628117133e 0xa44363877b12e2) (w 0x1dee1e284071bde 0x267e5cb8c0d0461 0x267c57bc2471419 0x267e1a280fd0006))) (q (q (w 0x242c4a184071b8e 0x2d243bd8de5078a 0x2f6c60f86cc8ef7 0x1b3634b86bf1b1a) (w 0x378a3bdc77b1755 0x2c0e2c885870a46 0x37a21d3c3a7145d 0x221a3bdc77b080e)) (q (w 0xf044364b838782 0x47c5378c68972b 0x23d45838a01133e 0xb2c45389051276) (w 0x308c5cb84111706 0x212407e84c2933f 0x26aa537cb97172a 0x47c08d8227004e)))))) (q (q (q (q (q (w 0x2c1c5008a0d05fa 0x52c60b80fd11ea 0x26ae6118b970a36 0x28346da811f1b55) (w 0x1d5c07e88f5160e 0x377c00e8e17002a 0x30ec3598b250c96 0x2e5c60d877b1356)) (q (w 0x9c031475786d6 0xae43858c05157e 0x2fc461187150e2e 0xa411f8b988573) (w 0x176c3458bdb0a42 0xae408c81d11986 0x2f4c4d988a10233 0x226407e8b0702a6))) (q (q (w 0xc6453787571126 0x267c60d8c470642 0x1b745cb84111846 0x52c1c983990ef6) (w 0x1d5e14886c7080e 0x220a4cfcc371705 0x34a463b4a6f8782 0x1b3407d814d06c6)) (q (w 0x29bc6108cc10d1e 0x2e5c5ca86bf0616 0x103c0fd81f703d2 0xc2c60786cc86c7) (w 0x2c944d980fd1c2e 0x192c6ef899f06c6 0x7ec2078c3b0d66 0x2e5c3bd81e903ee)))) (q (q (q (w 0x1b321b1c7570522 0x25a44b686cd8b5a 0x1f8c07e83450d66 0xd8c45088fb1262) (w 0x7a40fb81fb081e 0x1dec1488b970eae 0x1d5e1e088c286c7 0xd8c461c3c31081)) (q (w 0x283450c8428933f 0x23d41a280fd1402 0x20b44198827107a 0x104462383190786) (w 0x1dec5cb86b3133e 0x1b34420442986c6 0x1acc41e80fd068a 0x20b43da8833104e))) (q (q (w 0x7a40fb81fb081e 0x2e5c1b1842903e2 0x7c65a4877b0522 0xa4637485bd1279) (w 0xd8e1d881f11189 0x2bba214c3b1117d 0xec444788bd1886 0x764374499f972e)) (q (w 0x26ac44741d98b6a 0x2e5c2088319188e 0xd8c4cf81d90762 0x26ae0f8877b080e) (w 0x7ec4cf81d90851 0x7c43bd84071356 0xa3e2de828e83b3 0x21410b81131109))))) (q (q (q (q (w 0xc4c0c888b3199a 0x10442c183fb07fa 0x2c941d88c9f0dde 0x2164516851b0b6a) (w 0x8fc5db499f9836 0x1acc08c88c09357 0x10446238b070632 0x22dc45f80fd02a6)) (q (w 0x28b416587c51162 0xde208ccb971836 0x4624d9c28307f6 0x52c1b1899f0762) (w 0x7c40ec877b172e 0x103c0f18bcc8233 0x16d45f286e90c96 0x1dec08c81fb0852))) (q (q (w 0x101c0f8878303e2 0x7ec60d898a8233 0x7c65ea86e883b3 0xd8e08c84071c75) (w 0x130a214c24f0f8d 0x46445680fd172e 0xd8c203814b0726 0x35b4366898a8987)) (q (w 0x7a40fb81fb081e 0x2e5c45683450986 0x3f448789470fee 0x7a608c8363131e) (w 0x63c3cb8c7b1739 0x38c410b81bd0e92 0x211c042836b12e6 0xa455641f78676)))) (q (q (q (w 0xd744be86a90082 0x3f4487823704b6 0x10fc4d5404190d6 0x363418c85210572) (w 0x19a44be898b17b6 0x2c1c02089b90c96 0x251c3fb8b970822 0xcec05780fd121e)) (q (w 0x7a452f81f7158a 0x232c43588470ff2 0xf0c1e0888d0762 0x7ec08c8407161e) (w 0x21ac0f48a5f03ee 0x211c2038b0f0ff2 0x232c1e0888d0786 0x34e2020c1190762))) (q (q (w 0x295c3be8c4b18d6 0x365460d832706ba 0x35b44c5824919ba 0x3f448789470fee) (w 0x2e5c08c8041181a 0x4645cb804103b2 0x16e42d3887a8083 0x7660208b708233)) (q (w 0xaaa0f4c6b510f9 0x36fa0fbc48d1a32 0xcec66641d983b2 0x195c4a742ab814e) (w 0x1ac4020896e8573 0x2aac01e436383b2 0x169c6ba44c38116 0x76435683628d9b))))))) (q (q (q (q (q (q (w 0x1dee0628a1a83b3 0x2baa3e3c1c91c55 0x123c037496f8d7a 0x74447a499f843a) (w 0x26e620589b49357 0x6e20a3c1d7028d 0xf4462e41db83b6 0x2aae1428ce094df)) (q (w 0x23744388245109d 0x5e60258178955b 0x3cc0808b030871 0x2dd2562c4371582) (w 0x4243d74aeb84fe 0xc7c3514b718222 0x14d4094869a8d47 0x49c15f4b758a6e))) (q (q (w 0x2e0e2878c410a6a 0x11043ac87610cf9 0x12ce2598670972b 0x22425cbc6871531) (w 0x2eb61e783f5174a 0x2ede38082c11b1d 0x1a525e6c6751aed 0x1ffa5e9c49b09de)) (q (w 0x181c6524bd586d6 0x1df659e877c97cb 0x194e36886530dc9 0x33d2606c6b111ad) (w 0x2ee4263836905f6 0x334c46c4bb984e2 0x15c6788762982f 0x9b40e9869b08ce)))) (q (q (q (w 0xda4577826904e2 0x484287853910a6 0x17fc4e7860090a7 0x1d8c23385390d4a) (w 0xda413482710df6 0x92457a80ed01f2 0xa6a4e7c1210d7e 0x19ac46a4c1f8482)) (q (w 0x30de194829e9847 0x2542608cc1110e1 0xf143fa4951975e 0x305261dc7cb1873) (w 0x4b260ac44f088e 0x311e1b48365039e 0x197a625c1931921 0x145c28a8c8719f2))) (q (q (w 0x106410d84b48cbf 0x1542404c5d8842 0x274c38b84f10df6 0x4d42a144f19626) (w 0xc5c194871a826b 0x3ac57a87928a87 0x1eba634c1050216 0xdac00e88951bba)) (q (w 0x1e431582ae98ef 0x4fc2d788d698f7 0x22c0c787ae990f 0x32e61b581c10376) (w 0x14401981ad1639 0xe440db818b11fa 0x22543d7892f0116 0x1bc2dc85a71a16))))) (q (q (q (q (w 0x32e409f8c8711ae 0x77c00186c70526 0x192c39741ad86d6 0x294c1c1806e91fb) (w 0x21c43e581ad0426 0x23940018de70792 0x1db43718520835b 0x2d2c13e4cc581fa)) (q (w 0x55c17688db0a92 0x2f042c4852d053a 0x2a04218873f00ba 0x29f430186fb10ea) (w 0x5b46f0823d0bfe 0x31843e488d3119a 0x9240118cc511ae 0x37842ff86a10dca))) (q (q (w 0x1dea5a5c1e30492 0x2d2c3d7877b831e 0xf24438836b0f96 0x38440d88a609697) (w 0x16e42d38895075a 0x2d2c2c281b30352 0x331446b8b710f96 0xf24438836b0492)) (q (w 0x16146f08e108367 0x235c5b881b31972 0xdac0d68805198a 0x23941e48de710e2) (w 0x77c65c41ad8492 0x6ce6f38def06d6 0x321c2e6880514d2 0x1adc46b41df91ca)))) (q (q (q (w 0x2d2e0d688dd14c3 0x308c0b386370c09 0x239c1b587cb1bbe 0x1bba0b3c3bb115e) (w 0x188c46f88e7175a 0x22bc1e4887102ce 0x23940d688dd0776 0x1ebc549801c82cf)) (q (w 0xdac0b3844908a2 0x22bc64383c910e2 0x23940d688dd0776 0x1ebc26a8cca82cf) (w 0x32e41b5803908b2 0x23c683801c8073 0xd0a224c18f037a 0xba426e82c10a0e))) (q (q (w 0x64c6118c7705ce 0x1ebc045825f037a 0xdac65c80390892 0x234455b81e31bde) (w 0x3f41dd88af02ce 0x321c0ef8b4b0a36 0x6b446e88e50526 0x59e35b88dc8073)) (q (w 0x201437f8b291499 0x2bcc3b687af01d6 0xdac3e5823704be 0x31dc22a84dc83bf) (w 0x22c0df81931846 0x1774277877b0f5e 0xdac3e58cb903c6 0x2b3c32788e085cf)))))) (q (q (q (q (q (w 0x328c2958d7d098a 0xb9c07582d517e2 0x4fc2c9828903be 0x59c46b88e71bce) (w 0x23743e488d3119a 0x239401c88db035a 0x4e40ba4039983a 0xbec09384f082cf)) (q (w 0x17c42f78da906d2 0x2cac30885c90d4e 0x9c4231873712de 0x47415f41ad8d7a) (w 0x22420efc5370a6a 0x33b215fc8e71692 0x6f216ac6571992 0x22c5d142e7976e))) (q (q (w 0x2b404289368893 0x29ac617445595d2 0x30ba22cc3810266 0x13561c0827f1ab6) (w 0x27da278cca51309 0x141e210841b07d2 0x176231bc59515c9 0x1c74221473783ce)) (q (w 0x11ec08f8029097a 0x279c5f885d90c6e 0x165407b815902a6 0x1d8c1368cee8c6f) (w 0x35a34dc4670d36 0x162437240338066 0x1c443d346d38da6 0xb040d382e48e3b)))) (q (q (q (w 0x31723bdc701176e 0xcf425a48df870e 0x2eda49bc4210836 0x165439b496f834a) (w 0x26162148bf28e6f 0x2a4e03c83870565 0x274a3ecc5930fb1 0x328a4c2c705130a)) (q (w 0x195c59685930cae 0xca434b4ae58b26 0xf7c1d44b2d89fa 0x123a5a5c397072a) (w 0x19f255ccab914aa 0xcfc25a4b719ace 0x2e8e1c38c5d0836 0xb22034c0691231))) (q (q (w 0x352c3fc4919803e 0x28c026804b1166 0x2eb63e180ab0152 0x375a60ec3bb0fe9) (w 0x3c3d78bad0732 0x170a5d6c019002e 0xfac4fd4c238b52 0x6400780170f2e)) (q (w 0x1e8a3e1c7c3175a 0x1ad43fa49fb8772 0x30ea63bc3cb175b 0x5d41088c878d6a) (w 0x32e6024804b021a 0x5c65c8c770f45 0x170a63bc019001e 0x1fba65cc5b90b4e))))) (q (q (q (q (w 0x12c4ec4ccb9836 0x287420849d9809e 0x1fa463482a90626 0x8dc3d78dd70d66) (w 0x28340d282111876 0x124075811502d6 0x5c0078c77009a 0x5ae0f187c30032)) (q (w 0x36344f4842917fd 0x1f3c3eb803f086e 0x117c2868498834b 0x1f4c26482a715be) (w 0x1acc3f487ef034a 0x28341e082370f1e 0x1eb4051804f0092 0x6400b800f18ee))) (q (q (w 0xd6c6f142a78f86 0x3cc3eb803f0fd2 0x5c00787ad0202 0xf043df445f8032) (w 0x148c359845e8993 0x8443d78391054e 0x164c2c387a30fea 0x1b1c1af85950b22)) (q (w 0x3c63b87ad0fca 0x5e43e18019002e 0x2b5c3f7416b82d6 0x1d7421884990fa6) (w 0x177427785450fc2 0x12402581e302d6 0x31dc3d687e5009e 0x5ae00c8017001e)))) (q (q (q (w 0x3ac00c89d90f59 0x124025816b02ea 0x117e0078c77002e 0x31a42a2c6b30fd1) (w 0x1eba4ecc7c30032 0x1fd44ec8387054e 0x4545f8845f0b26 0x5ac0ba817b01d6)) (q (w 0x1240258c770f5a 0x6400780170fca 0x47c0f5815282d7 0x117e2de8c22854f) (w 0x36643cb819f0f85 0x64007801702d6 0x67e07c8c9a82d7 0x13c025816b13a1))) (q (q (w 0x1c1c02987c682d7 0xfc67382690e0a 0xbdc3e187cf0fae 0x17fa4e8c7650ed6) (w 0x353411387e917fe 0x1fbc4e887bb04f6 0x119c3b587650e86 0x1343e787d70fd6)) (q (w 0x3c00b87e5009e 0x274617b84730032 0x2e625ebc1f917ad 0xfc18887c7004a) (w 0x9c5064b998f9e 0x552013c7c3004a 0x2e64211802701f2 0x2744138827517ae)))))))) (q (q (q (q (q (q (q (w 0x5c3f284730a76 0x145c3528019001e 0x4841b482f70a2a 0x1f0c35f86a915de) (w 0x274635a8c1c8847 0x1c6c3aa81fb07b6 0x2e663eb82f7007e 0x55c0128cdb00c5)) (q (w 0x1c543858b9902a6 0x1f0c3e787d7007e 0x1a543f74bd785ee 0x2e437a8673183b) (w 0x2f5c0fc8157016e 0xda41e784230b92 0x484354851715de 0x5c3f2879708e6))) (q (q (w 0x1f0c35f8019001e 0x1f0c2e089ba8847 0x6400780170f2e 0x2f4c3f74bd7879e) (w 0x9c31889bf016e 0xbdc30482710f76 0x1243eb844d17ae 0x14dc2e48473009e)) (q (w 0x5c3f284231332 0x14bc2ba8571001e 0x1afc09086c702d6 0x2f4e00c8d990f86) (w 0x26fc05b80b91839 0x11cc3eb82f70c12 0x1fa45dc80271636 0x26643e787d717a6)))) (q (q (q (w 0x15c421185370b92 0x1b1c0b5852f0aea 0x1f0c35f8d990242 0x6400780170fca) (w 0x134315861c804f 0x14c34d4609809e 0x1fac30487bb19ce 0x11cc3e7803f004e)) (q (w 0x108c29b85c91332 0x5ac29785750ae2 0x1afc6cc81210d8e 0x3c00b87e50f86) (w 0x1da413d40278032 0x9c6d9460988ce 0x9e00c87c31b32 0x1f0a34dcdb30f85))) (q (q (w 0x2e641b44769868a 0x48435f869b0ed2 0x55c0fc85c90f86 0x4842118537004e) (w 0x5ac29785750ae2 0x1afc3f28d990d8e 0x6400780170f86 0x9c5a687e0804f)) (q (w 0x108e02e8a96804f 0x170a2bac3c30f45 0x2b840e0469b811e 0x170a3f5ccb90ed3) (w 0x8443f54a978326 0x1e8c459878f021a 0x28c1e583bb0792 0x3c00b80ab0152))))) (q (q (q (q (w 0x2eb464380270032 0x1c0c36d848a8fd7 0x1f3c3eb803f0b8e 0xc5414d448b8f86) (w 0x275c09489b519b6 0x2c0c2458c410bb2 0x1acc3f48655045e 0x904506810101e6)) (q (w 0x5cc1c387bb076e 0x1f3c3eb803f0096 0x1eb40a587e50092 0x9c10884070dba) (w 0x3c00b80190f46 0x122e3df87c30fd6 0x93415786310fd1 0x5bc506823713b2))) (q (q (w 0x1243df848b01d6 0x643d18027009a 0x14bc2b7800f002e 0x1f0c3f5816b0d8e) (w 0x13402489e08917 0xa7405b806093af 0x1c3c4d482690536 0x27863e187cf007e)) (q (w 0x2b8614d80b70539 0x171c3f78bf30eed 0x9c41348b830e0e 0x1afc3e787d7007e) (w 0x281a58dc4730f86 0xf3458d8a0115c2 0x8bc07989e10e9e 0x275c3dd8af50492)))) (q (q (q (w 0xfc35987e91432 0x9c0a587e50fae 0x6420386dd0f5a 0x15bc239800f002e) (w 0x1fac0b586c70a5e 0x122c16587c3068a 0xe1c35982608917 0x8dc50680eb02e6)) (q (w 0x1f0c024804b0916 0x5c00c87a30422 0x9a245c027001e 0xb3c5a84b1b93b2) (w 0x275c18987bf0fde 0x283411b8b1b0552 0x124025817301d6 0x3c00b87e5009a))) (q (q (w 0x1f4c3e182110032 0x1efe013816b0aae 0xe1c3dd85bb0a89 0x1f5c01f87e50f7e) (w 0x3c3f587ad0f9e 0x155c3e98019002e 0x122c3f0802702d6 0x3c00b80190f46)) (q (w 0x3c1d887ae8917 0x170a3dfc019002e 0x23c3df88b302ca 0x2a4051845f0382) (w 0x5c3d784c90156 0x170a22fc019001e 0x1acc6c0826115be 0x22cc1a18019001e)))))) (q (q (q (q (q (w 0x1eec66583cf07a2 0x1ebc05580a90146 0x1f0c00c800f002e 0x1f82130c45f03c6) (w 0x17642ab84fd19c6 0x3cc58187d30bba 0xfc5068bf3158a 0x9c0b587cf0fae)) (q (w 0x1eb43f28a191796 0x6400b800f0fd6 0x13723dfc7c3068a 0x1b7c3e984ef0926) (w 0xabc5f88313034a 0x1efc11b835b15be 0x6a40d385c30cda 0x1acc1d58d810fd2))) (q (q (w 0xf441e988b30fde 0x28c0268049079e 0x1fac3d680ab0152 0x5c3f287af00de) (w 0x1f0c35f8019001e 0x5ac22f817103c6 0xcba037c02704c2 0x2c0c3df8a8718e2)) (q (w 0x28343f4810101e6 0xc4c154823704b6 0x23d4500841105da 0xb2c130829300de) (w 0x13402487d7007e 0x1f943d787eb0f5a 0x1f0c00c800f002e 0x9c22f817103c6)))) (q (q (q (w 0x1ebc3d184c902d6 0x122c00c800f002e 0x27bc2fd89d480df 0x155c63d87e109e2) (w 0x27643f481a50fa6 0xf5420487ef0d66 0x5bc02687cf007e 0x1fac3d68bf102d6)) (q (w 0x1f940758a0d046e 0x3c3d780270f86 0x1eea0b8c0170032 0x104466583130552) (w 0x13c2130c04d0092 0x155c63d87e114b2 0x1fa450c81a50fa6 0x1f3c3eb87ef0d66))) (q (q (w 0x1eb45f8816b009a 0x7b40fe83450fd6 0x9c506823704c2 0x3c3d787e50f86) (w 0x5c44ec8019002e 0x122c03780eb02de 0x643d1802702d6 0x30ec037c00f002e)) (q (w 0x15bc23989e082e3 0x268c1348c470a5e 0x1c9c6be8a0d0202 0x1f5c01f8703159e) (w 0x52c0b586c70f9e 0x1f0c35f8289068a 0x1f9403787f50b26 0x3c3f587ad004e))))) (q (q (q (q (w 0x1fba01fc019002e 0x164c36886e50c9e 0x1fd43f287eb0f5a 0x5c00c800f00de) (w 0x3ac54b81ba834b 0x84425d84c51946 0xeec4598407027e 0x1eb403787f50b26)) (q (w 0x28c05587e50fd6 0x5c00c87a30152 0x9860b88027001e 0x2fc4075869b0381) (w 0x694130803f0af2 0x1eec203813f0422 0x1fd41e4878f1b4a 0x1f943f587ad00de))) (q (q (w 0x3c00b80190f46 0x1da201fc171004e 0x84401f852b01d6 0xeec4598407027e) (w 0x1f943f587ad0b26 0x1e3c05480a30156 0x5c403787f50792 0x6400780270f46)) (q (w 0xeec4598bbb002e 0x28c03787f502e2 0x151201fc0ab0152 0x1fd42ab87d31586) (w 0x5ac40c83cb0fc2 0x1eb43f2803f004e 0x6400b800f0fd6 0xfe26784e8804f)))) (q (q (q (w 0x3c00b89d113b5 0x2bd43f4406f8032 0x1ba453286690f76 0xedc3fa878f0b6a) (w 0x44c1d883bb0f96 0x276c3e1802701d6 0x1bc00c800f002e 0x329424a861c80df)) (q (w 0x178c2f08405007e 0x16d437482df083a 0xedc6fc87f50f1e 0x28c027804d0776) (w 0x1f0c1af80ab0152 0x64007801713b6 0x1be03780270432 0x6400780171bad))) (q (q (w 0x1f2c03789fa82d7 0x3c00b89db02d6 0x162c3a3406f8032 0x1f2c4f9806e82d7) (w 0x2e2c20e41718ff2 0x5c00c8574834b 0x170a130c171001e 0xf043c78b251bbe)) (q (w 0x6400780171876 0x1bc0b88261080e 0x1ac44ee4027804e 0x9c35787f080df) (w 0x1bc65387c282e3 0x1fc405580a90146 0x1abc3f4406f804e 0x1be01387f100de))))))) (q (q (q (q (q (q (w 0x1fd2051c50f1c0d 0x1ac43d680a30d5a 0x6400780170fca 0x12c0248a090fc2) (w 0x452051c0270fe2 0x5c0bd81790422 0x1ac4024800f0096 0x12601387f10716)) (q (w 0x15b42ac80a30fa5 0x1ecc0b887e90092 0x12601387f100de 0x3c0248c390f5d) (w 0x1fc43568019002e 0x18a430e400f804e 0x9c3f8804f009a 0x1eec05587f91a5a))) (q (q (w 0x181c31c400f801e 0x66303846e802f 0x11c2013c6070c69 0x186427840498c0e) (w 0x13630e84f08097 0x13c2027c61b09e1 0x1884278406f8c3e 0x2a631184f08147)) (q (w 0x13c2055c62709e1 0x18a427841718c56 0x98631284f082f3 0x13c2157c61309e1) (w 0x19fc2784287850e 0x101623584f0865f 0x13c2140c28109e1 0xa14278445f8c2e)))) (q (q (q (w 0xa2e14584f0850b 0x13c2235ca1509e1 0x293c278446f953e 0xc3618684f088e3) (w 0x13c2146c28d09e1 0x30ac278448b9266 0x132668484f0892b 0x13c2267cd4d09e1)) (q (w 0x370c27845459ae2 0x162e52d84f08ab3 0x29022e1cd5109e1 0x5fc27846138c0e) (w 0x185e4af84f082ff 0x13c230cc8f109e1 0x272c278461b9c7e 0x187e303895a8c3b))) (q (q (w 0x8ca310cb7909e1 0x251427842338c0e 0x189657f84f08c47 0x13c2313cd5509e1) (w 0x34f4278462995ba 0x18d663d84f08c57 0xc22278caab09e1 0x1ad43d643098c0e)) (q (w 0x181e1e2882f0082 0x4ba31cc0f51669 0x372c413412f8086 0x114c6de467f911e) (w 0xb0416c80ac88a7 0x2ba46f982e91342 0x135c045818b0352 0x254a0d4c00f0996))))) (q (q (q (q (w 0x119461242b98572 0x1da61228ac68d37 0x23143d9c9f311c1 0x1efe2d4893c8f77) (w 0x12d2056c00f0159 0x3c52f44b5801e 0x1f2e0078a2a8f87 0x142a3e7c00f1435)) (q (w 0x3c511450b801e 0x1f5e0078a288fa7 0x2cea3f0c00f1499 0x3c5b147e5801e) (w 0x6c600781b08fd3 0x12c20d5c00f0355 0x3c48644b1801e 0x1fbe0078a048fd7))) (q (q (w 0x10b225bc00f096d 0x3c574442d801e 0x1fd600788ee8fe3 0x1c023fcc00f17d5) (w 0x3c67b4701801e 0x23be0078d4e9167 0x34fa478c00f16b9 0x3c390490d801e)) (q (w 0x24ce0078d2e8e43 0xf8a4a2c00f13ed 0x3c24743e3801e 0x1ee007807a891f) (w 0x7da4adc00f1921 0x3c6d041f7801e 0x26860078c5c92bf 0x294a01dc00f0075)))) (q (q (q (w 0x3c60a49cb801e 0x275e0078bb693a3 0x267a4ecc00f1895 0x3c173499f801e) (w 0x1156007845485cf 0x237a3bdc00f0ef5 0x3c49b48df801e 0x25be007896e926f)) (q (w 0x2e8a4eec00f1571 0x3c28349e1801e 0x141e3dd898a801f 0x6c161836b0331) (w 0x268410487f08333 0x3f45064209926e 0xbbc05b8c0a8f77 0x2e940e78a99148a))) (q (q (w 0x9c41a2800306d2 0x27de3568988816f 0x1bf449d87ed016d 0x358c08088650bea) (w 0x1bf450685f50dfa 0x17d437e87bb0bea 0x75c06880ac8dfb 0xf7c686841b05fe)) (q (w 0x101c4f2893283af 0x27a40808a8085ff 0x27961e1883a8fdb 0x30bc4e580a50d3d) (w 0x1a7e1c084591a46 0x2acc4fdc1370159 0x282616080ac940b 0x28561c082870c69)))))) (q (q (q (q (q (w 0x23d250dc3810c51 0x28a61e78a23822e 0x24aa515c31f183d 0x20ec5348a7302ca) (w 0x228450680eb01fe 0x1f92520c4071386 0x16a40dd8b29031a 0x20ec5348a731256)) (q (w 0xd7444080eb01fe 0x290445f8347076e 0x25cc40a894d080e 0x1acc4b447e592e2) (w 0x25c43f28a418492 0xee44d088be8fcb 0x29161c38b8d1076 0x29144a28c9512e5))) (q (q (w 0x1f9640a87e510be 0x20ec19c83c71101 0xdec20c48ef91de 0x23be4b983eb11de) (w 0x11540b880770c49 0x10dc11b8d8b1236 0x25a45428a0d1432 0xee435988811076)) (q (w 0x1f8c47d8931076e 0x25141a280fd0006 0xfb41f288bf015e 0x1bbc1e783ef0fae) (w 0x25b447788a112e6 0x11563f2894d12e2 0x20ea3f1c4b50755 0xedc1e388bf1522)))) (q (q (q (w 0x19a433388811256 0x199e3258c3112d2 0x115442f8a4112e1 0x19a433381f08cd3) (w 0x1f944a680fd12e2 0x283222ac45510be 0x1f944a680fd0cd2 0x276222ac4551142)) (q (w 0x25c4336892b0dce 0x1ba414789e48ccf 0x2b54333428f91b6 0x20ec45f888106d6) (w 0x20541e183b10782 0xa3c4a688db0082 0xa3e6c8897108aa 0x2a5420d83370e41))) (q (q (w 0x11561bd8d0d07be 0x1042333c54b08d5 0x1502334c31907a6 0x101409a47e5828a) (w 0xb4c0c582e6826b 0x1ce240ac7eb0fe2 0x9940264739870e 0x217e10d87d69077)) (q (w 0x14fa440c3090de9 0x62c05648a1880a 0x11043be84fe91df 0xf14147477d897a) (w 0x246e1c982b291f7 0x28e2495c073185d 0x25361c089318266 0x31606287cf0375))))) (q (q (q (q (w 0x44085808b1109 0xa3e1dd828e910b 0x2b24b4c3e50831 0x10624b6c33b0666) (w 0xf8420c49719272 0x24dc10287010fe2 0xb4616887ea926f 0x81438087f11b05)) (q (w 0x1fae3f582e093b3 0xa3c45f89f312e5 0xa3c47d88da851f 0x22fe230804c851f) (w 0x236e2248b410e01 0x14ea47dcbe5128d 0x347449649738242 0x27962c980fd15b6))) (q (q (w 0x24d2509c38b1425 0x2e046fe4a418d5e 0x1ac449481790006 0x320449d4a4591f6) (w 0x37f24f2c9e51226 0x24a44f2828f0aa2 0x1abc49a86cf0d62 0x5e40018a45101a)) (q (w 0xd8c46949e591f6 0x27941c68389101a 0x250a1b1c6c70dba 0xd8e1b189e58d5a) (w 0x234c35683c51285 0x24dc43c4a458716 0xeec1e48833118e 0x1b1c1e288d30796)))) (q (q (q (w 0xa3a4f2c9e5148a 0x155445045678ace 0xc35889291bee 0x291647d84e509c6) (w 0x2902222ccb30889 0x244c358892919ba 0x215c4f2880d148a 0x174240436386c6)) (q (w 0x234c10f841c93cb 0x24ec6108313064e 0x4ec44c88f5079e 0x29064968541022e) (w 0x1664296810d1065 0x1ad44a185d70b0a 0x166627284e10a9a 0x24d412486e30bfd))) (q (q (w 0x1a9427085d70d6e 0xc2cc892d0a6a 0x250a2ccc4e309ca 0x16662cc88338d6a) (w 0xf1407589f111a5 0x8ec22249f186ba 0x145c08b89f10492 0x14d429d89430d52)) (q (w 0xa3c2af8a410d6a 0x1394271851b0b32 0x10c447584a30faa 0x23d444c44458006) (w 0xf3c1aa81170276 0x31321aac9470dde 0x1acc4a185358b26 0x37f449a8355051e))))))))) (q (q (q (q (q (q (q (q (w 0x1542228929086e 0x2034240847d00a2 0x138c270800313ca 0x111632b883286ab) (w 0x10c421b84711269 0x14ee27184e108fa 0x24a435b84451269 0x192c19088790a76)) (q (w 0x215c47d8b331842 0x22da190c93b06aa 0x250c4a383bb13e6 0xc8446986b506ab) (w 0x10dc3598934888b 0x24a427084e308fa 0xc844698355088a 0x244c47d861a8643))) (q (q (w 0x37c449643558642 0x24fc27284e306aa 0xd5635a892906c6 0x1a32222c4050099) (w 0x139c27085d713d6 0xd54147893b09ca 0x14ee2ad828e86ab 0xa3a10cc219051d)) (q (w 0x1544147455b8aba 0x15762b5828e8aa3 0xa3a2afc55f051d 0x85c147456b8b6a) (w 0x84e109828e842f 0xa3a2ccc5af051d 0x16c414745038a06 0x16c62d9828e8b5f)))) (q (q (q (w 0xa3a2d5c5ab051d 0x15a414745098a12 0x153e2a7828e8ad3 0xa3a2a9c553051d) (w 0x87c14745498a92 0x167e2cf828e843f 0xa3a2d0c5a1051d 0x83414745a38b46)) (q (w 0x81e103828e841b 0xa3a110c221051d 0x179c147421d843a 0x16d62ef828e8b67) (w 0xa3a2efc5e1051d 0x179414745e18bc6 0x14362e6850c851f 0x88a2dfc5cd0b7d))) (q (q (w 0x17342b842238b9a 0x15de2e685768ae3 0x34d22b7c5cd0add 0xe644a845cd8ac6) (w 0x1796053899e8bc7 0x4d2007c37b001d 0x11457d41358aae 0x186e3608d9c8bcf)) (q (w 0x257a2ddc3210b75 0xc8456246c1880e 0x20360e489b88fab 0x2dd236ac6d50f09) (w 0x1b0c6c547858d8a 0x215e3628b829067 0x37c231bc1f30c6d 0x2f02271c4e509c6))))) (q (q (q (q (w 0x16bc37444e5864e 0x2266187868290f3 0x16d62ef80d30b69 0x1a3245bc4051b91) (w 0x138435b89350cae 0x24ec1aa894309ce 0x139e2ab88a089c3 0x24a41b184e3127d)) (q (w 0x153c29f436389c2 0xd544a1853509c7 0x1f7c20284e11252 0x27425184a706c6) (w 0x25e2548097013e 0x25e04b83211225 0x25a04ec40509c5 0x884147409791f6))) (q (q (w 0x1a0c379409f8a12 0x1e042328bcc8643 0x25c3c587890eca 0xd8e1df888e86ab) (w 0x128e3ff804110e1 0x1262253c0850969 0x12a62b484998a12 0x177a270c05b136d)) (q (w 0x26b44aa44e3843e 0x1f7e04b89be8a6b 0x2a0a1eec09707b9 0x25c53848d3812e) (w 0x23ee04b8a8a91d7 0x2b3a382c0970e09 0x25c38a4913812e 0x28604b80a08e2b)))) (q (q (q (w 0x1c6a38bc0970e2d 0x25c38f471b812e 0x1dde04b87768e3f 0x1c0a3c0c0970f01) (w 0x25c37c4703812e 0x12b604b84ac8df3 0x3012494c097165d 0x25c4e9492d812e)) (q (w 0x1cce04b8732926b 0x802118c0970461 0x25c5034201812e 0x24fe04b8a8c9277) (w 0x2f424a1c09719b5 0x25c67c4947812e 0x257e04b8ae692a3 0x16b24cfc09719e9))) (q (q (w 0x25c2f945ad812e 0x2ce04b80b28be7 0x2a024d6c0971369 0x25c41949b5812e) (w 0x268e04b89a29067 0x1b524dcc0971605 0x25c40646d5812e 0x26fe04b8bfe901b)) (q (w 0x197a2a1c0970a85 0x25c0d6465f812e 0x261604b8984835b 0x2da3ecc0970fb1) (w 0x25c3f640b7812e 0x1fb62d788d4812f 0x12a4e9c0b50401 0x16f446749e58ce6)))))) (q (q (q (q (q (w 0x110459e891293e3 0x1d9e3b3878c940f 0x2906226859916f9 0x1b22062c1930189) (w 0xdac0dd81c1031e 0x6c45a087208d93 0x1c8606580ac8363 0xb6401e84d305d1)) (q (w 0xe9405680d30196 0x2892522c2c111d2 0x2ac25041d783ae 0x1dc15644a18ada) (w 0x293610c841c944b 0x90c18a831d11a5 0x1742118a031602 0xfd44ac424384e2))) (q (q (w 0x38bc4ad43159b72 0x293e1b5820b063b 0x27c63a489f10379 0xc6464d823f11a5) (w 0x23d44a98411141a 0x78c3e780af1ba6 0x20441a283cf11e6 0x23a2529c0eb113a)) (q (w 0x6d404787ad1a0e 0xc7452989f10116 0xc546478a4f075e 0x6d62038db906d6) (w 0x36040da83c110f9 0x1f8437743158326 0x27c632b8e10863b 0x293e10682210159)))) (q (q (q (w 0x1bba529c6830dd5 0x11ec3be4a598fd2 0x180c34b8d030052 0x196c122831f0542) (w 0x13d40148b9488f7 0x31ac32a860309ee 0x11ec34b868f0542 0x321418f82450cb6)) (q (w 0x18cc2b386ce88f7 0x296e05788328efb 0x188a52fc2170159 0x13a30bc6170266) (w 0x154429f462384ca 0x42c082879694cb 0x29ac09e80ac94d3 0x2f6a09ec133020a))) (q (q (w 0xb343464a6b8cae 0x4fc4ac4a718d2a 0x1d242d38a819322 0x16e42de8a809507) (w 0x239c1738a831ab2 0x84c2b485b29503 0x2a1602b8c369507 0x164c07e86571495)) (q (w 0x1e5a040c0811497 0xdac174808b0dfe 0x63c0d48796950f 0x1dec20e41a986d6) (w 0x6a46ac42d185a2 0x3ac50641a98326 0xf7c04288ad036e 0x275c11b82d1096a))))) (q (q (q (q (w 0x2042d842d18352 0x36046ac40819316 0x263c53488210102 0xeb416981b71502) (w 0xb4463c84b5150e 0x26c44c8836b080e 0x6a44eb8b1112b2 0x26442c28b0c8103)) (q (w 0x192c58889591362 0x129c0db42d18102 0x135c6ac82d11b02 0x2060d489d70102) (w 0x264446d8a4b12b1 0x97c336898b12fa 0xf844ec87971ab2 0x69c410818f0326))) (q (q (w 0x275c10c877b0e02 0x20541b58d650422 0x35c05641a98102 0xc417482c1099a) (w 0x62c3cb80371be6 0xdac04781bd031e 0xb9c04287e28063 0x25bc0188d590326)) (q (w 0xc604088150352 0x20c1744037963e 0x14f41744081867a 0xdcc044866d06f6) (w 0x39c0568d590fe2 0x2a5452a87f5032a 0x4401b89910d66 0x268a008c3df0036)))) (q (q (q (w 0x1d9434d4037887a 0x48408f870511a6 0x6a633e869081cf 0xb4612380f91419) (w 0x37ec4658031108d 0xb9e36e83bb0796 0xdce1bd82871aa5 0x5521f0c9830835)) (q (w 0x31fa253c15313a6 0x2f42eb4691864a 0x49c4da469b8bb2 0x1c243c248db8d56) (w 0x1c2634d850f0a4a 0x175a19bc337091d 0x11d66f8875d08ea 0x310201cc0391055))) (q (q (w 0x2f546b4496f8242 0x14da4c1c8030ff6 0x23124e9c517024e 0x275e4208887102a) (w 0x10dc56389eb0eb9 0x2a061dd881e93b3 0x2622543c55f0bbd 0x2f3c0564a8b878a)) (q (w 0x99408b8d5e951b 0x1112548c44508d6 0x83c48a4a978502 0x1bfc3f083f707f2) (w 0x2e4c1484a9f820a 0x262c54f8021155e 0x1ad44a980411036 0x2314461888706d6))))))) (q (q (q (q (q (q (w 0x324a010ca8b0762 0x114c5718aa9019e 0xf436680150cd6 0xa3a067c4570116) (w 0x37fa147c21d0a12 0x1bbc3f487e1061e 0xa462da85df0dd6 0xa42010c3c10041)) (q (w 0xfd46c042918aa6 0x87450b80ac88a7 0x14fa545c2a31187 0x1a140bf453f8a92) (w 0x2aae08389549553 0x2ae623186bb18c5 0x1f4a561c6b10229 0x3e007821b1272))) (q (q (w 0x25f210dc5150a71 0x1b468f44018802 0xe0451c8b208a2b 0x21da562c00f11a2) (w 0x29e40564acf8782 0x24746a0887694f3 0x8dc12a825315ab 0x97412c8ad495bb)) (q (w 0x2b5611b8add0f0e 0x20c1b6888105c1 0x4dc056896d0ede 0x2b544938381158a) (w 0xccc3bc48819242 0x24ac1c088810667 0x2b3c4908ad5124e 0x8d23bcc00f11a2)))) (q (q (q (w 0x30bc1b8833b058e 0x1de43c3827f09aa 0xe04490892715aa 0xe044988b20846b) (w 0xb1e493800f11a2 0x116649884590d31 0x116211ac2c70469 0x41434c42c78702)) (q (w 0xb1e1c08931058e 0x17940b9810502d1 0x1cc0998381058e 0x290c05641698d76) (w 0xe041d888cb1466 0x5a60b48c2f0266 0xe0455082830279 0x11f42778910858f))) (q (q (w 0x10c44e580ad12da 0x22c01e8333133a 0x1e5c534806d04b2 0x22341d888cb15e2) (w 0xf0423188470702 0x2acc6a482dc88b3 0x259c09d89f90f2e 0xf0c1c0884708b2)) (q (w 0x345406a8d1a88b3 0x22061c08a048ef3 0x34cc3b78aeb0f55 0xe04688892b185e) (w 0xecc43f4a0592ce 0x9fc1b88a05117a 0x259c00788d90702 0x1ec26b83308767))))) (q (q (q (q (w 0x376417482b51b02 0x21fc4e2808304b2 0x25343d58c2f07ea 0x22f451c81370766) (w 0xe0400788d90762 0x3c46c83c112ce 0xe0409d8b768663 0xc2f28173108e)) (q (w 0x352405680731472 0xe0409d8ab107e6 0x2c9c4ed43b38786 0xecc5168699058e) (w 0xec41c0813b13f2 0xb1c59387ae8767 0xe641db878310e2 0xe0409d89f9001e))) (q (q (w 0x28e447342c78766 0x3c1c082c7115e 0x1762163c3b30276 0x8740bd43b399ca) (w 0xb1c19845e580e6 0x115c12e803c858f 0x35c284802684bb 0xc82198cd210106)) (q (w 0x1e1c493876f06da 0xe040528aeb014e 0x18cc24f43218266 0x8dc60444578a12) (w 0x1a323d5cd631a6e 0x255c37682b90ce6 0x35c356895309de 0x1dbc041895906da)))) (q (q (q (w 0x1eac1058ac3021e 0x4cc0528aeb0676 0x14bc02484570642 0xb1c1c085e502fa) (w 0x1ac4692894e821f 0x45c22b8321021e 0x14bc02483810bca 0xcec198410f858e)) (q (w 0x35c28482348573 0x146c08a80850f56 0x1794099833b058e 0x15d208ac38102fa) (w 0xae43ce81150416 0x5f40528aeb021e 0x43e1c085e50266 0x2aa41d8837113b5))) (q (q (w 0x14bc08782870ede 0x29457580a7058e 0x43e1c085e50266 0x4561638ab90469) (w 0x41c4aa8d251245 0x994318862f022a 0x96c30b82a90566 0x17940be8117021e)) (q (w 0x294575833b058e 0x10c44ff410f8702 0x1f340418e0f01ae 0x2bac19d813302be) (w 0xb1a159c381014a 0x2944463432199e6 0xc8408b8a391bea 0xe040528aeb0006)))))) (q (q (q (q (q (w 0x248c4c7855f12aa 0x2922190c5690aba 0xe0419082871a22 0x2ca43d143218aba) (w 0x1d7407580ff0b0a 0x1eb411b84371582 0x1dbc154879d0f0e 0xb1c14386171a22)) (q (w 0xe040528aeb0676 0x1eb46b1879c8663 0xaa411b825b02d2 0x294575833b0ede) (w 0x20da1b6c2350702 0xf141e1873d0416 0x45c30d817301d6 0x183c63186a50bde))) (q (q (w 0x118c1b6826508af 0x15a41908331046a 0x294575810f0abe 0x43e00182c70702) (w 0xe04132827f08ad 0xb1c11a84630abe 0x3732190c0030ad2 0xcc600783810d02)) (q (w 0x11645aa87e916e5 0x118c19081690662 0xc1638381046a 0x5a62b4855f021e) (w 0xa1c3408c2f05b9 0x5a6087838102d2 0xccc12c86811bad 0x4cc0568aeb0506)))) (q (q (q (w 0xe040b4817b16be 0x30bc3cb4169821e 0x2b4575833304b2 0x8d61c08133026e) (w 0x1574141ca59131d 0x43c0b4823502f6 0x28cc34c410f8702 0x4cc2ba4169815a)) (q (w 0x2bac199825902d2 0x84c10e8a17015a 0x3102087c381021e 0x29fa092c5c9024a) (w 0x87424c817b08c2 0x17820b4c0ad123e 0x2924617421d8b42 0x2aaa00dc01b04fe))) (q (q (w 0xae42488e0f1032 0x20c690877916b6 0x1241c0806d0676 0xb1c2978259142a) (w 0x5ca11ac98f185e 0x1b45b581070566 0xace16384630702 0x15bc0bd811718c5)) (q (w 0x30bc036810f0566 0xe0400788e3131e 0xb1c231852f0c3e 0x292413282871246) (w 0x1b44c78381185e 0x124c69042b38f9a 0x22c440817d1c1e 0xacc11a88431b2e))))) (q (q (q (q (w 0x1f3403682590666 0x24ac00d42358702 0xed200dc98f0702 0x30bc46380731bea) (w 0xe0411a8133129a 0x6c00788e3131e 0x26cc4e58b88846b 0x263c4a682350266)) (q (w 0x4ce433800f11c6 0xaa428a8027050d 0x9e1c0806d04b2 0x263c013833b185d) (w 0x20c53c40278bea 0x6c4c7810704ba 0x1b41c082590666 0x97440c895484bb))) (q (q (w 0xb1c0138979021e 0x272c421800f11c6 0xe0403682590666 0x20644214027846a) (w 0xe0403683331396 0x6c3e68259046a 0x2b2087c955058e 0x113c45c803d0106)) (q (w 0x230c0878563020e 0x1b412c8333004e 0x6c11a81330f9a 0x25e200dc8670702) (w 0xe043bc80279a86 0x14bc50a80491112 0x41e4c78c2f058e 0x263a087c3b7118d)))) (q (q (q (w 0x157a099c0a714a6 0xe044aa8b6b1596 0x344452800f11c6 0xa1c31382a912f2) (w 0x1b444483810266 0x6c083846d1246 0xa0c43382c70a5e 0x24c46c3837080db)) (q (w 0x238c225898f0702 0x219c0368889001e 0x112c471406d8036 0x6c4448867001e) (w 0x33ac0138286820f 0x1b4083893106e2 0x2224433898f0702 0x2ce200dc9870036))) (q (q (w 0xdec1f48939128a 0x2fdc0ec88e2804f 0x146200dc01b103a 0x358a036c0df0242) (w 0x1ac443e8abf06b6 0x1abc4418a2110ee 0x2994640888681bf 0x1ab444580df10fe)) (q (w 0x21f451088770032 0x37e35788830d62 0x221c4458c810ab9 0x37c0bc86ad0d9e) (w 0x1abc43b887d1106 0x22241c68a210d62 0x41e358888881bf 0x231a099c6f11bdd)))))))) (q (q (q (q (q (q (w 0xeec1898c351342 0x2124099886d17d2 0x21c206fc88b01be 0x221c06f838b143e) (w 0x37ba06fc8890ffe 0x37c05586cf0716 0x222464088770ada 0x221c083887d0ffe)) (q (w 0x273444640df9116 0x4ce3578882820f 0x222a06fc88901be 0x22241c5821f07c2) (w 0x37c50f8871111a 0x37e44486ad0ffe 0x382a0ecc6ad1111 0x21f211ac8250b7a))) (q (q (w 0x52c251825d8d62 0x7a2141c88901be 0x337443e42b38946 0x220c44480df0d62) (w 0x21f465388828573 0x37c44486b10d5e 0xe241bf886d1092 0xae2190c8890506)) (q (w 0x36c444142b98d5e 0x143c2b3887701be 0x154443f855b10fa 0xcc644486af1112) (w 0x21fa15cc2b91111 0x21f407e8abf14ca 0x220c27580df0d62 0x1b3c15c88490c5e)))) (q (q (q (w 0xae644483210662 0xeec46381d71aa5 0x21f45b687bb10da 0x21dc319862d0d62) (w 0xc8419886cf0572 0x75e444828301be 0x22240eb86ad1115 0x75c52580de83af)) (q (w 0x222412e81d91116 0x37e44388890266 0x221a099c0ed1285 0xdc444641d793e2) (w 0x9760b88a9683b3 0x21c2119c3f50465 0xa1c0ec4283945a 0xc8613281d88573))) (q (q (w 0xc1b88265074d 0x21242f483810506 0xe0414182b9111a 0x132424642b99092) (w 0x9841438d110d02 0xe040ec43318702 0x4520ecc8490506 0x28e43c781170ef2)) (q (w 0xe0406f8931185e 0xae444183310092 0x994163852f0506 0x223442481d904fe) (w 0x183c17c82788093 0x12415941158c16 0x9944fe82868093 0x1260248dee83b3))))) (q (q (q (q (w 0x21bc61a832119ad 0xa4c0a583970762 0x21c406f86c70092 0x266c43d4279910e) (w 0x5740b08383015a 0x22341b88d4b08a6 0x9e43ff875714ba 0x9941d8886f143e)) (q (w 0x21c44438c3519ae 0x1acc44140498092 0x270c6f7804902bb 0x2fe05f895e8093) (w 0x58626284c10905 0x9e1438171004d 0x5f2024c0491119 0x29c03a8169135e))) (q (q (w 0x31b203ac50f0ad2 0x1afc4e3416986a2 0x311c094836884f3 0x1c8c19482950e2e) (w 0xa564f9888c8507 0x1a32159c0bb189d 0x21ba05fc68f017e 0xd4451d4295852a)) (q (w 0x94015829c8573 0xc8637086aa804b 0x21bc1e289f310e1 0x2dba198c88d0776) (w 0x1ad44454351821a 0x209455a8dee86db 0xd4429682c50796 0x153423986b51116)))) (q (q (q (w 0x17a433e43838d6e 0x1a321c6c5fd18ce 0x49c4a843a793ca 0x197c2af85391656) (w 0x2f34218843b0a5a 0x34dc2318ced04ea 0x4a413743b58bd2 0xa6402f870b0e2a)) (q (w 0x1a3417884811a06 0x20341b3426f89ee 0x175c0a081a10d52 0x1afc3de8cc30a6e) (w 0x13dc06f804910da 0x1c5c3688dc087c3 0x1aaa1f4c5c919c6 0x2ec2ee86e1068a))) (q (q (w 0x21cc3de853107d2 0x37c024886d0d7e 0x68409489ac87d3 0x175c0a083e1081e) (w 0x17fc13783e91986 0x1a345a882f10f7a 0x12443686bf09ee 0x10d421d865701be)) (q (w 0x9be25687a48343 0x10d40d085eb0cfa 0x21cc5a882f10da6 0x68632b84f70d1a) (w 0xe34633859704dd 0xbc40d0865705aa 0x13dc5a886d30d1a 0xed432b814b10e6)))))) (q (q (q (q (q (w 0x221c35a888b06a2 0x37c35f838310fe 0x6863de804910da 0x28c31d82851515) (w 0x21b435f86c70096 0x28e2af80df0092 0x223419788c30b65 0x28c339868d09de)) (q (w 0x14b42188ced0d4e 0x195c1da81a10abe 0x11b443f87bd1106 0x222c1a884730706) (w 0x21b435f88870d6a 0x28e35b80df0092 0x222a0d0cd7b0a81 0xbc44af426f8796))) (q (q (w 0x32b43e542d58d1a 0xd461088387111a 0xe0e0248af510d9 0x220c19886b31115) (w 0xe3607588490706 0x288c0b943b5971a 0x21dc08c80a287c3 0x111c06143e98ac6)) (q (w 0x14b40dc8877089e 0x2bf408c810d0146 0xfa40bb817d0092 0x3722061c211021a) (w 0x28c2968877090e 0x84408683e902fa 0x222a061c1190186 0x220c5d486b503ae)))) (q (q (q (w 0x28c2968877089a 0x21241f4810d0232 0xdb208cc0c3070e 0x220c5d486030dc6) (w 0x14b443b8431089a 0x212408c85850146 0x4341f480c3070e 0x30e198888a8147)) (q (w 0x1c2429380db0259 0x4662b285d50ba6 0x5620ebc3991459 0xdb6220802d0052) (w 0xfa63d382750cf9 0x380a21ac489053d 0x10a415e443b83fa 0x1c5c38287450df6))) (q (q (w 0xd146af8a01039e 0x112e1ea8366857b 0xf4c6d4444d98e2 0x2832227c99704ee) (w 0xa2437d8a7b18ea 0x1ba41e1823488a7 0x13f43f086de88af 0x315222cc0af0656)) (q (w 0x186443f44898ce6 0x21b44f481270862 0x49c15e448d8092 0x183c4fe84650cea) (w 0x3632248c5e91abe 0x2a0c0e0887701d6 0x136c1e188250426 0x101c25185af0d3a))))) (q (q (q (q (w 0x7a435988830c96 0x1acc259887b08ae 0x338c3c2449388ae 0xd941a788568933) (w 0x1a3c34b82f90ba6 0x126433483d30632 0x29dc35f843d087e 0x12cc43d434f8a1e)) (q (w 0x1c7c1f444ad88ae 0x2fc42c3844d14f6 0xfa617c83450f02 0x136e0f683d50821) (w 0x19f222dc3d308b5 0xfa43b587a70922 0x136c22d87170e3e 0x1ef434783451432))) (q (q (w 0x12443686bf10e6 0x220c53b81e903ae 0x115c325888701be 0xfa625684bb0926) (w 0x29ec355822b0579 0x2fc42c3857d01e6 0xd143c086cb0a22 0x48c13a87068923)) (q (w 0xd941b389470c32 0x26541ea844d10fe 0x286420784910e2e 0xc9c18c8849068a) (w 0x1afc43987bd07d2 0x21b40eb84070946 0x220c53b81e90092 0x124c325888701be)))) (q (q (q (w 0x115c25684d30976 0x2f3430c41d790ee 0x1c5c4ca887f08ca 0x21b435f87bd0ec6) (w 0x7a420384a30092 0x124c32580df14ee 0x21dc22b84ad09a6 0xc9c424831903ae)) (q (w 0x58c5e643e9910e 0x49c091848d0e3e 0xfa437d840906ce 0xc644248345047e) (w 0x1afc43987bd064e 0x12443684070946 0x2fcc43b849314ee 0x192c0eb8c67087e))) (w 0x7a406f888708ae 0x1639106 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,119),(6,14942159955973048942596),(7,106115154387097),(8,9371815286989154263187),(10,14631403653),(11,1117020814115668071),(12,13423403111),(13,136351723749416),(14,14631403667),(15,14631403683),(16,917569),(18,22542538678277),(19,7416460417374965014630),(24,1144020420774961309),(25,62870636617056572025176197),(26,116561655931021),(27,17614319690375003425671461013129576452),(28,9298023770802817933340),(29,108312969625746),(31,114912388055181),(32,5704785945),(36,12282331180),(37,130857454583910),(38,127556637737062),(39,130857454321766),(47,9740061028098951421956),(48,9740205143287027277828),(49,9740205152083120300036),(50,9740205152083657170948),(52,70124191570778093304029317),(54,119989208389033215431745559),(55,1071984267951915110),(58,33400585753651654000619397882621648981),(61,66497819985342022083092628),(62,900812294115631236),(64,8707732492637753712773),(70,9334975827192111595653),(75,250093812170479058623748284422),(78,118210989703264),(79,972888033383817312),(80,1823983139865886726),(81,7859182264696888827948),(84,128108474212454),(85,136904835670118),(86,11678236816),(88,102261359853597),(89,16118715076226189703864604647917592582),(91,2089338274826751780060907243094020),(95,2292184664664640061592714541776902),(97,16912842796),(98,990912327095394452),(102,8412616112100734443564),(103,38053472008014293418654931751623884933),(110,17593998188563),(111,11543707692),(115,1315884175012868929282946525189309990944423940),(129,1703885825068828578298268649308164),(131,11543240748),(135,12483231789),(138,727944410211952903635519995938),(140,3099964212822567850091740599978367754380181527),(146,4464548962836026744851),(149,10256632915856673923093),(150,10256777031044749778962),(151,212945636025510547506212257796),(152,55616491376532992417751176),(153,1338775219638260272020190000185348),(154,968384431072108646),(158,55617339994323174164734099),(159,995364245246484544),(160,53332622581777),(161,76473302829213116002795564),(162,100065961246871),(163,963858841145106578),(164,963870386419851410),(174,139099764457516),(176,59928551694344),(177,76472970580581629544505388),(178,9335038892430503157908),(179,65289927079805032363884680),(180,4501537032622934777875),(181,68725584338964),(182,55531578957860),(184,128106594902118),(188,136904835407974),(191,1071974370401108070),(193,1825580282690812405835944039596036),(195,7969961774242463146025),(204,119859318202531),(207,55528692850693),(208,8117553799512282546328),(209,118478899763831958443261998),(210,74960522115103457088372888),(212,906206264896276632062570922030),(213,53199119357137855168815168),(214,2454426607009606097556889946890246),(216,842270448708493467),(217,76170444067893170131902528),(218,64080115875020560841474113),(230,4501271293853754974231),(235,76472970580600321712070700),(236,6752269531131862171749),(237,544758300720581955918033485964),(239,160630226750391141527820944769468277506052),(242,59380406312996),(244,139099764326444),(247,125907504767117),(248,1139540453801361428),(251,70124486718683272657010846),(256,237703832053155936910962720774),(259,88521357631584),(260,869297544769151129),(261,729669461565677652),(262,106113677910112),(265,88521223381088),(267,88521223315552),(268,106113677893728),(269,531474789647826966),(270,1139531116207931488),(271,106113677860960),(272,106113677795424),(273,7084274890716094791777),(279,454911396825112612),(280,2393487760056462351299445629517828),(281,9408681751338779066471),(282,1139532213302689820),(284,247724370804678691),(286,59380406231075),(289,255037713424214244062587461655),(296,2028404381750012634529708617285636),(302,968384432145981542),(304,128108473950310),(305,1144020420707934377),(311,138550008184861),(316,4464607518428148195369),(317,10847144907794660253730),(318,10847144912193109418018),(320,92919941062758),(321,4371106690965649915494708008006807880927952902),(322,96218610196582),(323,100616656707686),(324,6174711827),(325,100617059360870),(326,69218936178212807294337126),(327,972888030699462752),(328,9408830387720278974560),(330,106114415280172),(331,292170473846228521325665894420),(337,4381418948600595886251992049705010),(339,436879402505281556),(341,6862968011074758123653),(343,131407277514854),(345,62129654997009),(346,7895936133009253769302),(347,16912842811),(348,531454995149791251),(349,2150098839976533167854894152990724),(350,1182076980565666566810508611934786425433669636),(351,105565666148406),(354,125357748953229),(355,100616656592982),(360,30239321432069),(362,18777536138788881991925838679640244230),(363,563017030879158357),(364,4219248810406530747288944932692101),(366,17047175233),(371,17047232637),(382,14228324419),(383,77076142272400312480170028),(385,1076429038002413616),(388,16040419431),(389,4161200135),(390,8560181062994285052006),(392,34636696854548),(394,8080628770220660129857),(397,14647129172423097950214),(398,17114292368),(400,4612217497065729179698),(407,140203772993638),(408,11543748652),(409,55617339998828973620756616),(411,869292046204280985),(423,741812408284137754495781549230641761375462123767396229126),(424,7121217924507064541228),(426,7119417958886962507314070311993410),(433,837769594638090269),(437,102815948365981),(438,97926090784102505085403161),(439,64986884103283866579869856),(440,1148520721666203814),(441,869297544702009446),(443,57430765657765662059315344),(449,774674664198053908),(450,8117346601489736605829),(454,94569275498540),(467,8560181025057106870352),(473,455608181404310030359827562588),(474,58337164825025261281124396),(494,19042721724462630468452358),(496,55616491349508645068455991),(497,869297544769118365),(512,139653278957671),(513,50780861876043571369492520),(514,118210990497894),(529,3800358072196287201305),(532,14647169694374115295238),(534,108312768168068),(535,109412279795844),(538,79791760641907464358526992),(540,454914145604149284),(541,508960090381361169),(544,11953868503918762827780),(545,11953940561512800755716),(546,1044953324540182630),(548,8117526754271327133829),(549,4353724365611158724630),(550,35666890761348763844231199),(551,508963387104223279),(553,118780356360889134873853958),(554,106115422937257),(555,1139540459640070188),(556,9408681712851106668561),(557,4353931536691911606319),(558,76169041809067450147610660),(559,131404995551334),(562,179226167279687),(563,179227241021511),(564,179227241136199),(565,972895730502123622),(566,14362935495),(567,1031442525658071142),(568,8707894634869326946406),(570,36573585135081780534747209),(571,1076422440597069897),(573,4169419070403902808105),(575,9297888682611179692156),(580,131403518713964),(581,1071984269093052518),(583,106114550341785),(585,1139505270167707692),(586,140200685985894),(588,1182078346846480990967247469579196805022875654),(592,75263307021876616808693862),(595,1947269792179342745701316231856134),(596,60755828229077954347466848),(598,9335079434173802881068),(599,12953542768),(600,112710814679172),(601,130307430506668),(602,106115691405456),(603,120407396073604),(604,495452588020785193),(607,53332622811168),(609,5111694635776075894001662027694213),(611,495452590638030889),(612,8449369985366539518054),(615,1031433177661751398),(618,77075773301490041740353689),(620,995408229403304106),(621,436884901674221599),(623,140203706032315),(624,252565762612883706233334513673),(625,990910678230573152),(626,4169292959168036372505),(627,118210990121062),(628,114912656949392),(630,105784588312519601408966686),(632,1148535564469084262),(639,12396644407632368042000),(640,117269937010192386619605008),(641,114912724066400),(643,7516717114),(644,114912455172192),(645,131403519107230),(646,114912656490593),(656,59380406190100),(666,1117009266021957653),(669,119311307448416),(670,125355601207443),(671,118211795796064),(673,14794797680813739851782),(674,968384433085423718),(676,119311441764448),(679,119311441666144),(680,136903762042976),(681,119311441272928),(684,842268249416818790),(685,136903762026592),(686,136903761535072),(687,119311307055200),(690,10256772556582583205911),(691,136903761928288),(692,119310501748832),(693,139103053258848),(695,9150562459341049888865),(696,9150562459341049495649),(699,9150562458240732561505),(709,118210990096486),(716,121510330343520),(718,139101106634816),(719,121510733455456),(720,139103053766752),(721,121510732996704),(722,995415928467324956),(725,121510330736736),(726,279807395833705585917108101126),(727,139103053652064),(728,121509793472608),(729,990910679237263456),(730,120960775757920),(731,121510330073116),(733,30528955996465791244771334),(735,9298154428528259072097),(736,17114316911),(737,968384433085554790),(738,91812442480676),(741,1576312102422495262),(742,990909029500002437),(751,120960775880800),(752,120960239009888),(753,16912711739),(755,163424407381515613989675089924),(761,153824745646596532329866161666842381303812),(771,729663412841750553),(772,30830265051100523125858338),(777,94019519832167),(778,1139532214645030940),(779,8449433037409784758374),(780,7933005282983690838118),(782,1071982616738316390),(784,828762947690086502),(785,130857453797415),(786,70124191570778093102628966),(787,1031433178601300070),(788,855785096552456294),(789,1071984266005733478),(794,60755311598653848641806438),(795,30226724546072329909936153),(796,53328260309014),(801,4501537039771236974642),(804,9298154421375527026716),(809,68726658211932),(810,58830650449961),(817,105565599539264),(819,968391031363125350),(820,508942495712141344),(829,1648379043718709294),(830,1648378493627318318),(831,6715348961458999623708),(833,16040444007),(834,17047609518),(840,3800322043399268081672),(845,53332622934033),(846,16980254925),(847,631405641838443567087678070932),(849,508962286250303526),(860,1148518520494497816),(864,58337054131051667529867349),(868,544757697253868390576249012308),(870,8080633273820288024716),(873,68726725288027),(874,37178011110854255525986324),(877,14757953772948514619450),(879,1148522366168072240),(891,58337054131054968615149713),(892,1751958535203815490),(893,14499438098204019703812),(894,6198610468556302360631),(895,104466155282579),(896,106114550341789),(897,1806001730732261442),(898,1783450743219552262),(899,15089733908562725355524),(903,3252489),(904,3350793),(905,3350797),(906,1751925545827958790),(907,1765436344710070278),(908,3187015),(909,1805968741356404742),(910,3006729),(911,1841997538375368710),(912,95668317438089),(914,3252503),(916,3350807),(917,3219739),(919,59380406452265),(920,3350811),(921,16617074130405028361817667588107321348),(923,436900846605951005),(924,70125113998057619821215897),(925,3350817),(929,3350823),(930,3219755),(931,50583642480660),(932,9335038892430503157900),(934,454910294360227845),(937,1556592),(941,139100435546166),(942,50583374045252),(944,3187055),(946,3252551),(947,2875719),(948,3984951630217771065385),(950,50583239426073),(951,6789181034780523896965),(952,12483272816),(953,855785096552456355),(954,3219821),(955,1837526928123854914),(957,71333744642745472147267741),(958,1121506820483260512),(959,2760969),(960,1769972933713297474),(961,12886425756),(962,252568180981081323446043262992),(969,756693807639068712),(971,139648849559684),(972,7859177755599434850368),(974,1026909785281298532),(977,729668911339962396),(980,116560715817044),(982,954852191243370580),(983,864780198695960640),(985,140200282816576),(987,819744202422255670),(991,1139532215451099248),(993,842273747243344016),(995,34636696854536),(999,102815142985872),(1000,66498742336049359281397801),(1001,855784545856987280),(1002,3726679198787327787014),(1003,140200686117008),(1004,309519165554800374553581355014),(1006,66498742336053757865033852),(1007,21762362033678585266511876),(1008,140200551866512),(1009,106115422699664),(1010,972895729227096216),(1013,58337570657905630082474124),(1014,9335047916674335113280),(1015,70125667436400930001584260),(1016,106114751766686),(1018,986391133604241540),(1020,869295895434600608),(1028,729666712316706840),(1030,19042278908019373257129990),(1031,138553096503420),(1034,8117436689976502100125),(1036,53332153114653),(1047,1134996176338190460),(1049,255035597656455968619560566788),(1050,119860458913820),(1053,127556637212711),(1055,6899870508621260685452),(1065,19607877717934596599143690807701348358),(1067,164713615153442403996075804781166853144580),(1068,102265856204840),(1071,1148524020670668953),(1073,125356808290333),(1082,207996898847158477818741964804),(1084,139104060285024),(1085,119860459044908),(1090,57733070854604670048084101),(1098,65893984305373307922112576),(1100,16040583271),(1101,119860459126838),(1104,118761685852262),(1106,508962288934920237),(1113,140200686002345),(1115,118211795820646),(1119,127554489729095),(1121,95668317397088),(1123,12483231802),(1127,119860996178004),(1129,163424709612943488351884935172),(1130,119860459208768),(1133,1360506087170883773663677692306069638336266244),(1135,869297544232247449),(1140,65894279507321682803384404),(1141,31133492715769044853112836),(1142,1026913084218056728),(1143,842268798367260816),(1144,17114341520),(1146,4161200150),(1148,1026913084486492188),(1149,34154478955102280763031558),(1150,130298906443817),(1152,869297544769232935),(1153,1026913082406707240),(1155,4501537034272000852003),(1156,4501537037571811065906),(1158,869299194036560029),(1160,62870636635070970534658181),(1161,1783483732595408962),(1162,463042169349179571497212215443),(1164,981896881436475563),(1165,5030612043918997430657956332109960),(1172,2150158272886626212480041504374800),(1173,1148518521636069513),(1174,118781131196211020866011172),(1175,140200283398314),(1177,1148524020201029789),(1178,262470491963644309505084358662),(1179,869297544769151133),(1181,14610105065593773359110),(1182,14631403632),(1183,19345137664821423367127046),(1184,136354073247864),(1185,163424709428498568361369796612),(1186,106114751733918),(1187,15053020599040051159106),(1188,531454995149824019),(1192,262473817026188621641226010630),(1197,8117409660680814149780),(1199,158471136067117589551607054342),(1204,1148524020402421936),(1205,138552693702740),(1206,97318390276254),(1207,4464535452037144829977),(1208,869295895434625168),(1209,4353854987593880887321),(1210,12483272824),(1215,64877494984711),(1216,119860458881048),(1217,64380908375745644525223960),(1218,18777394186684084620597620641403895814),(1225,423386197889835030),(1226,436896996973273119),(1227,508963389318815791),(1228,391858252256043033),(1229,9334975827192111595665),(1230,6899798442230055862412),(1231,163424709797464981081071755273),(1233,262470491963644302907209203716),(1234,454916894383251476),(1235,680108419080183858),(1236,14647012050793696116740),(1237,52230963519519),(1238,158470228893074475671022075910),(1240,139654957080733),(1242,30529029805961730265759748),(1243,3763523139640452431888),(1244,2048763558447101491265794411118596),(1245,495452587550883862),(1246,104466155298973),(1247,14610330273066020192322),(1248,67627213692964),(1249,17114341559),(1251,4353927053985890885673),(1252,120960977461407),(1253,95668317429913),(1254,2089023),(1255,164713448857958632086563962337230621712390),(1256,119861063262405),(1257,531476438915145747),(1258,2292179711394543328832672076382214),(1259,66498041319215767084171292),(1260,9334507412693858197540),(1261,837758600931737658),(1262,869297544702042265),(1263,833258850064728128),(1264,869297543762411673),(1265,69218419556783805007446152),(1267,436895897662758932),(1268,5704810515),(1269,16979435613),(1270,864796144097034298),(1271,47834460618772),(1272,563012082607030308),(1273,17114341563),(1274,125357278396474),(1275,16711123056),(1276,828762948092846230),(1277,824254399589310608),(1278,531485236082286630),(1280,4161200166),(1281,328789163828887577),(1283,262470492258837264976979705860),(1284,842268249550995600),(1285,56631627382820),(1286,3691282452),(1287,106115422715932),(1288,8412580045369423429668),(1289,1121523864054538393),(1290,7416415369282788204646),(1291,88521357598816),(1292,55531041865733),(1293,855784545856987238),(1294,12550619199),(1295,16912842817),(1296,136902687924377),(1298,70125113921492577663877265),(1299,131403183644834),(1300,12819030071),(1301,62125427204134),(1303,140203705983159),(1304,101167351906367),(1306,140200283332778),(1307,50583374045209),(1308,1148520721666203798),(1310,106115422871725),(1311,869299194036609193),(1312,8449568162991060492384),(1314,19915323942185053488627733041973039135742476984404),(1315,8154415749262130225216),(1318,869299193499590752),(1319,106114550341728),(1321,17114185831),(1322,102816619552941),(1323,1787965339372404740),(1325,359033743667864827568477904900),(1326,102816619421853),(1327,783714856452989024),(1328,125906966970432),(1329,104466155413667),(1331,58337459977440638203617416),(1332,1144003376331301013),(1333,4612194980716322783252),(1334,531476438915391510),(1335,463906499706937385),(1336,62129789599789),(1337,9334975845334053494932),(1338,508966138030718993),(1339,508966138030858257),(1341,14499555219832951709702),(1342,59380540940324),(1344,138548666130456),(1345,8117504251666151710816),(1346,508929300431577105),(1347,990909026748538976),(1348,725141668923932745),(1350,17114054800),(1351,7121298991500185829529),(1352,8560262145931733680183),(1353,70125113998057619821199513),(1354,106115422937242),(1356,463901001410486308),(1357,64874877435911),(1358,463904850171019305),(1359,9408681745840482754707),(1361,508960089106333704),(1362,328785314464317460),(1363,531457195314110505),(1366,8412580083309285474341),(1367,76472638606797828695203973),(1369,55617007930405251917725829),(1371,328785314934104084),(1373,436889298781052953),(1374,454914145604149268),(1375,454911396825079828),(1376,454910296172298260),(1379,486444290798067748),(1380,3579096243393221804052),(1382,486445391383535689),(1384,4353854987594686259231),(1385,69218235075823471862808709),(1387,508960090381426720),(1388,508960089106317320),(1389,50583374045204),(1391,9334975835989278490781),(1392,22542538801169),(1394,563012082607071317),(1397,55617339989819574940057736),(1398,16782842184864790497845191094468395012),(1399,391847256133091353),(1401,50583239426068),(1402,55529028526100),(1403,30239321391109),(1404,67626139820052),(1406,117659959255191),(1410,6494033130149181694050),(1411,46731391868936),(1412,17047396476),(1413,17047396417),(1415,17047716032),(1417,436889300727308305),(1418,17047724116),(1419,17047724132),(1420,17046929467),(1422,55528558764040),(1425,869299194036592809),(1428,8117346601489669456017),(1429,531478088451285062),(1430,508966138030661649),(1432,247711724743057416),(1435,391843405828882440),(1438,3252549),(1439,802215371997000544479961743364),(1441,14351864145614343290884),(1442,220702223016165384),(1443,454910296507842580),(1444,17114292407),(1445,9150427335406491336856),(1447,8707642418445780492421),(1448,508966138030923824),(1449,1139541005369638956),(1450,531472590490353686),(1451,67626139820100),(1452,102265856696360),(1453,62870636635070971071570060),(1455,65288746528717261757423752),(1456,752184158818066482),(1458,1148465737426681881),(1459,1148518520494489624),(1460,4169401049959085973529),(1462,125355869667365),(1464,1328622920084013102),(1469,9371972926721147805725),(1471,1139532214243139642),(1474,454910297178931221),(1475,36876591420795475506798642),(1478,869291496448434329),(1479,1148524020402356384),(1480,106114684551231),(1481,1139541012483276844),(1483,34156250072246625629446180),(1485,2292174757820739162940200003551238),(1486,8707655931444424056965),(1487,4169419070954866581540),(1488,50583239802905),(1490,56629010030633),(1491,869299743993724972),(1493,16912957505),(1495,12483526781),(1496,65288783381671362860032133),(1497,74960522079071361198981272),(1498,5030582327614918996534729945268344),(1502,508967237542289425),(1503,382836206641291283),(1504,328789163828871193),(1505,102266796220470),(1506,436871705521192977),(1507,138555109671032),(1508,16979525732),(1509,508960089911697440),(1510,531486885618180166),(1516,436895898602283033),(1517,486444290798026772),(1518,486445391383207977),(1519,508962288599408688),(1520,16979460180),(1521,1677885447),(1523,7010586928184062844936),(1526,119989614221898740826267654),(1527,1148480032755671088),(1528,53332421550100),(1529,62129588445220),(1530,954848343355465860),(1532,136352394838070),(1533,119860459012136),(1534,100063477383175),(1536,14610379787920023584796),(1537,6051198665896525602885),(1539,302093036623936559932040830997),(1542,136902083248192),(1543,5704802324),(1544,9335119974268372779052),(1545,508960090515742797),(1547,64684615462110250754637849),(1548,11695532999000167858180),(1549,508942496181854240),(1555,436900847009046560),(1556,328785315336847385),(1558,26391030841349),(1560,59380406231060),(1561,8006715690937836839061),(1566,6174711875),(1567,1512804170622910521365),(1568,544987237797502998),(1569,12483739699),(1570,4353697344013394501654),(1571,688330328327437770552456183826),(1572,454889953395154949),(1576,563017031214661709),(1577,436879402505281544),(1579,68725584339012),(1580,220690126978818056),(1581,122105640140007374858846224),(1583,19042611016973841802141704),(1584,55528088870931),(1586,531457195313979417),(1587,59380809375812),(1589,61026049794084),(1591,4501537034272000925731),(1592,53332488216599),(1593,4612235519711112863829),(1598,486444291267928132),(1600,4612194980717128228937),(1601,14499438109751106387972),(1604,16913006621),(1605,64878568857667),(1606,454910296172339225),(1607,138552693751892),(1611,11544125607),(1612,76169337240737896247361660),(1614,212947450041573385342862540804),(1615,119860459159610),(1616,1148482779856912406),(1617,563009333223923732),(1619,454910295299923993),(1620,50583374045213),(1621,869295894494970001),(1623,508967237810782253),(1624,508967237542551600),(1626,563012082741321769),(1627,9298077851939752878204),(1629,531476438915391558),(1630,26391299301384),(1631,4169459609950059102241),(1632,7248584771),(1633,508960090515644448),(1634,563005484463063065),(1635,66498963701488990584733843),(1636,68726725304412),(1639,8560118005452541960325),(1640,9335119974267702583350),(1641,563003285574426649),(1642,49516217569339215357416406451875053602),(1643,55528558764070),(1644,130307430383661),(1646,454910296507883545),(1647,563009333827960900),(1649,2150175607069896720337866078683142),(1651,436871705521209361),(1652,3209981194294838632456),(1661,120960977199261),(1662,563017030409297997),(1663,53332622319625),(1664,15301369892),(1665,62129654865929),(1666,79793273545154528748314628),(1671,106115154280476),(1672,828762947891437715),(1673,869297544702009501),(1675,3726467505962992566307),(1683,121510330343571),(1684,973056536625236998775969464324),(1688,138551351246872),(1689,101167352037535),(1692,101553938307238249435103248),(1693,436899746289295377),(1697,62129320009773),(1698,139104060285085),(1699,7896062248644240433304),(1700,842274297670394025),(1707,92366560567303),(1708,17047437516),(1710,4381530368342878032642343640907921),(1711,3691298838),(1714,76774906955189633609343124),(1717,7527127368817571987480),(1719,1121524414817165481),(1721,120960977428637),(1724,463893304023736328),(1726,14647012054643261980678),(1727,9335169524311380041848),(1728,120409275457693),(1730,391847256401567769),(1732,10323059685930748125403900486127811574508193628164),(1734,486444290798067732),(1737,50583239335955),(1741,563012082606833700),(1743,76167935004421930546028585),(1745,486444290798026789),(1746,7121298991500185804953),(1747,486444290798067780),(1750,138551351377960),(1751,508967234253758473),(1752,454910297112125465),(1754,59380406591561),(1755,15952379012785535331404239574199746564),(1756,116560715481153),(1762,125357211492452),(1763,138551351492662),(1767,1135028616427438108),(1768,1135028610454421532),(1770,83022322073625),(1771,837758600931737665),(1773,46732599918617),(1778,138549739921448),(1779,16913006778),(1780,16913006748),(1782,1044961021390069893),(1783,16913006764),(1784,544987237797503046),(1792,1139547059998621724),(1794,2251609940123707495251472887627780),(1800,563009333827960868),(1803,125358956970084),(1804,972894623742074901),(1807,125908309475412),(1814,17047527548),(1816,1144053408404865052),(1817,76170739305850545184776217),(1824,1139532215987372060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191433b81691309 0x17ac0b1868f09b6 0x21cc3de81d70956 0x12443681e90d7e) (w 0x221c06f888314ee 0x12ec24984570c96 0x1c7402f4163895a 0x319c241868d0cfa)) (q (w 0x13dc01583270632 0x36345668b51086e 0x220c53b8163158e 0x115c32588870082) (w 0x190a015c1e90926 0x1acc01541638c8a 0x5a614787e08057 0x257a015c02b143d))) (q (q (w 0x75e34b81f503ce 0x177a0f4c9f310dd 0x87c0be41f5949e 0x27c3eb428f8ad2) (w 0xaf204fc54f0dde 0x335c15c80250652 0xfa604f888c8573 0x9be41286b504dd)) (q (w 0x21c415b8ba710dd 0x1f941d544578056 0x28c15b886f08ae 0x9bc024802b10e2) (w 0x29cc43d426f8d6a 0xd440158871071a 0x23c21a8c02b10e2 0x11ac419838d815e)))) (q (q (q (w 0x21cc4468ddb049e 0x220c137887d068a 0x21b401588710d66 0x269c1a887ff0092) (w 0x37c1a286bf020e 0x1ba2083c04910da 0x41c2d483518966 0x1acc1a841078d66)) (q (w 0x237c19b89e086a3 0x21f407f8382866f 0x1acc42488251106 0x21c419b810704de) (w 0xee443743838056 0xe0e08388250706 0x21cc3de85f3110d 0x2f641f4445788e6))) (q (q (w 0xac438823f08ae 0x17fc2fe843f087a 0x1ffc0ae88a10bd2 0x21f408388250706) (w 0x115e32583e984de 0x14ac1f485fb03e1 0x3dc22b86e90b0a 0x21f4083882502ba)) (q (w 0x30c1c187ff04de 0x3740e2818481ef 0x1ddc5df87310742 0x1b5c14a40dd9346) (w 0x17e428e86ab01ba 0x1614374864b17b6 0xac43888730f7a 0x93c07e83311116))))) (q (q (q (q (w 0x1afc1a28ddb047e 0x37606f804910da 0xe8c05782f311a5 0xf3c3eb8a0106ce) (w 0x60c44683450dde 0x10a43a783cd18ca 0x2fc406e8d9315f2 0x376c127823f134a)) (q (w 0x21c435f88730f7a 0xd1419880df0056 0x220c07e804910da 0x155c3ff854f0d66) (w 0x152c43e83311116 0xa5206ec19d01ee 0x21c406e88250772 0x250c1b440dd8056))) (q (q (w 0x3de2b484e281bf 0x21c441283b903d1 0x171c42b41078056 0x21fc40c82348307) (w 0x71635a887d01ba 0x21ec18983b514e5 0x2e4c37586730d1e 0x12cc325802b10e2)) (q (w 0x2d943ff81c50dd2 0xd143598819104a 0x37443f804910da 0x71644686b510fa) (w 0x8d60e285a106a1 0x87c2d9850310f5 0x21fc5b287ff0ad2 0x124436834501ba)))) (q (q (q (w 0x7140158871111a 0x32a44124049846a 0x21f402485850ad6 0x71406e887f0d6a) (w 0x222c1dd81e88093 0x223401588710092 0x17fc2cb89b48093 0x3761ad80ed1c22)) (q (w 0x22320e2c5490a81 0x1ad40614107820e 0x2af44f58d8c83d3 0x7a443e80c301fa) (w 0x30c0ae804910ee 0x7a607e8d8c82bb 0x161455e835b0871 0x3346d3864b0dd2))) (q (q (w 0x21f443b86b31106 0x41c01588710146 0x5743ff80490186 0x1262d681e88057) (w 0x22a2051c24d0c05 0x196c05140c38036 0x1acc6a1894e819b 0x576244841c820f)) (q (w 0xedc45d83e50dda 0x196c4ac84950e02 0x41c359894f0056 0x1ad44a988d70056) (w 0x8d61918a74820f 0x297a137cd0300bd 0x16843f64295840e 0x144c28889a285e7)))))) (q (q (q (q (q (w 0x161c29243238a4a 0x7b40fe87168663 0xe0e2bd85da86a3 0x17721d1cd3b09f2) (w 0x58c3c043838706 0x120405e8156876b 0x1154131405980b2 0x98e1dc8862817b)) (q (w 0xce4591885f0841 0xfa61c383b70056 0x1ed402486b5106d 0x1c346824457905a) (w 0x2c1c0a9811b0df6 0x20b42d6819f08ae 0x376c11f80fd0f6a 0x12060b88a2488af))) (q (q (w 0xd9405782651066 0x20c420e83cf0fae 0x8dc22b804903c6 0xce435a88371bb6) (w 0x1ed41db819f0056 0x1fec1a686bf105a 0x343c413884707d2 0xfbc4a243e98526)) (q (w 0x20f222bc41b0842 0x17ca1f4c5e307d2 0x12362f48437087a 0xeec248c6ad1089) (w 0x24ca1f4c3e91086 0x28fa249c3891166 0xe1c22b848f07da 0x128e3b28704892b)))) (q (q (q (w 0x234a0b4c1690ddd 0x1b0c4e389bb0be2 0x1fe401544ad84e2 0x136e2cb8c5089a7) (w 0x138e0e581c71325 0x20d2275c5c915a1 0x192227cc80f0ad6 0x16fa27cc4f90b5e)) (q (w 0xaa281c4b1096e 0xeec47d451584b6 0x204c020894a8a33 0x14de02088168a63) (w 0x1c1229cc12116a9 0x95c015438d871a 0x15362b485de84af 0x13e2074c0eb01d1))) (q (q (w 0x1acc4c4456d8b46 0x192c3bd81aa8aeb 0x15ee09f82d7102a 0x96e318825b1525) (w 0x175634b82f10d19 0x17961eb82731401 0x186e21e8b5719f9 0x16be2d085af1301)) (q (w 0x18a230fc9c31041 0x1ae44104027804e 0x260230fc61f100a 0x15ac374866d1ae6) (w 0xf0c1e087fb0056 0x2602314c3b11006 0x15ac316c6e90cda 0x32a42c2862c8c5f))))) (q (q (q (q (w 0x1ad4408862f0ff6 0x16d428485728c5b 0x14bc31685a1043a 0x293c3eb86b50d5a) (w 0xedc01586eb061e 0x201437783e51006 0x16bc2f045738c52 0x118421b847d09de)) (q (w 0x204c04f85471016 0x293c1b381170ae6 0x1bac377830f079e 0x205c35a88110006) (w 0x18a440283450d66 0x27e30f88011042 0x23b419385c506e1 0x101c36387fd072e))) (q (q (w 0x20243368b4f1042 0x1fec52e86ff1ad6 0x20841fa8a630786 0x206c35983c10056) (w 0x20845b383b11006 0x1c5c5a28b1c86e3 0x1d322a3c70d00c2 0xc7c65745738202)) (q (w 0x171619489ac8b5f 0xdc430fc6ad1039 0x131c359881686e3 0xac49b87fa8c53) (w 0x2a041e483cb1006 0x1b1c14983951a62 0x18a6314881f06be 0x9462f82ef11a5)))) (q (q (q (w 0x3272316c14f029a 0x25f2317ca03185a 0x18ce3538a9d139a 0x9e2321c6b5129d) (w 0x12b2319c4c70c66 0x113c6458a85185a 0x2f12227c32704e2 0x1dac37d871f004a)) (q (w 0x1acc31946498ec6 0x128a32fc9890c67 0x18bc232811f062e 0x18444dd85f1008e) (w 0x1afc4a48c8b04f2 0x1c12251c271150a 0x47c18b86779afa 0x25244dd8a030846))) (q (q (w 0x9c454286bf0946 0x18cc48587f30c52 0x163c37246338cbe 0x120c279868b126a) (w 0xc5c10084ad005e 0x280c211862d02b2 0x1a842f885ef00ba 0x2a142518043023e)) (q (w 0x26ec64582790972 0x113e13886bf089e 0x2ada251c0a118b5 0x2ada279c0bb06b6) (w 0x13cc31684a3081a 0x10c13884230486 0x3162121c2ef023e 0x1bec38f8053004a))))))) (q (q (q (q (q (q (w 0x90c23287630ed6 0x10c31782ef023e 0x12e42f8824384e2 0x26ec64582790c22) (w 0x113c13886bf1292 0x26ea227c6290c66 0x12b22c7c2710242 0x90c2798ad9005e)) (q (w 0x1924232842300ba 0x17c425c862f05de 0x2524021811f04f2 0x322c2c7844f0c22) (w 0x9c44dd86290d7e 0x19943ba870c8487 0x1a5405c84c1086a 0x108e658829f0d1e))) (q (q (w 0x107410883b91079 0x108c1e7831311f6 0x90c0a589771456 0x17bc4dd81cf0086) (w 0x1b7425c827104f2 0xc9c211444f898e 0x113c46e83c112ee 0x131c121814b0dba)) (q (w 0x113e13c85ef04e2 0x131c22783c512f5 0x1d541dd83da895b 0x26ec0e780430e36) (w 0x113c4bd84b904e2 0x24721edc4ad098e 0x5d44bb85631962 0x15ec1b5820b129e)))) (q (q (q (w 0xa4c1e58b6d107a 0xa7c460805111ba 0xbbc553848f0536 0x130646e86bf05d6) (w 0x22c4ce8a090fd5 0xdac10586ff0f3a 0x2db4460883d0af6 0x2b8411b83bb0796)) (q (w 0xa4c26083db015e 0x9c44dd81170486 0x12e41e782790d42 0x12b446e844f12f6) (w 0xbbc14143db898e 0x128a141c6bf0846 0x108e14d8ae105de 0x15d2227c3990a0d))) (q (q (w 0x113e22788c50776 0x23ac0c085890afd 0xeec26d83cb0a66 0x1cb43918283188e) (w 0x90c0a58d7d0df6 0x1afc30884c71916 0x9c44dd81cf0086 0x1a9435086a70972)) (q (w 0x91c13c85ef0be2 0x1dac38884348303 0x32c434a846509fa 0x1a340b086648507) (w 0x1dac3cd846509ee 0xca414c871f0a32 0x604093828305de 0x184426382430296))))) (q (q (q (q (w 0x26ec0e780430d7e 0x9e42f784b904e2 0xba40f7860482c3 0x13dc00b868d0c96) (w 0x1c7c3b5846508e6 0xa0c18982ef0652 0x2bda00bc2930d8e 0xca438289a9004a)) (q (w 0x58414d418185de 0x113c00b81270302 0x184464582430296 0x26ec0e780430d7e) (w 0x9e42f884b904e2 0x60200bc02b07b6 0x5860e78043024e 0x58462380db1419))) (q (q (w 0xa6c21185430e4e 0x90c0a58017046e 0x73c02186bf1916 0x1a9c25c82711376) (w 0x90400bc2790be2 0x6061db893e82c3 0x5c4dd81cf0086 0x58414d82ef15c2)) (q (w 0x176a00bc4b904e2 0x1d9c232416189da 0x1a4405c805b02c2 0x11e4204829e80b7) (w 0x1e343b5816108ca 0x102c02d871b0e3e 0xf4c0e7804304e2 0x9c44dd86bf0c22)))) (q (q (q (w 0x1c1202dc4b9002e 0x30b414f89a919fe 0x103438a850083df 0x14cc0f78327064a) (w 0xf4c02d81ad024e 0x10c0e785f1002e 0x322c13c86110972 0x5e13886bf1376)) (q (w 0x252a02dc70f0e09 0x118c30841ad8d6e 0x1bf4359897683df 0x262414986b512a6) (w 0x107419a81f48507 0xf240158ba5079e 0x7d61e288e1027e 0x210214cc66b1279))) (q (q (w 0x5c4908a410796 0x9c40f784c712ee 0x254a192c2430d7e 0x238410f832503ea) (w 0x90c49083c50ad2 0x1afc13881ef002e 0x10d20fac28312c2 0xa7c05c847900b6)) (q (w 0x11c1e983270d2a 0xa0e4f78a6080b7 0x24ec4d480250052 0x36da192c32911f6) (w 0x1a54616865d0172 0xa0a192c3250d1e 0x24ec4d48025005e 0xa7414f832911f6)))))) (q (q (q (q (q (w 0x23740f78127064a 0x322c263801711b2 0x16c02382790be2 0x1afc30889bb039e) (w 0x90c0a581f50972 0x49c6be402584e2 0xca4382829d1916 0xc5c25c89bb039e)) (q (w 0x7d43088047053e 0x6b20f7c6bf04e2 0xac0f7895d0356 0x131c14f8313063e) (w 0x18444dd81cf00b6 0x52c0fa84b90d7e 0x5c012821f04e2 0xca46d7405b8486))) (q (q (w 0x13fc3bf8434835b 0x1a3c34a865d08f2 0x87c5c841ef835a 0x52c00b81ef0626) (w 0x9c435f86110486 0x7d4012805b0972 0x2594359895c804b 0xc4c5c884b880b7)) (q (w 0x7be1218017043e 0xc9c0f7859d11c9 0x7be263802503ea 0x11e421a877f1a71) (w 0x7bc30881ad0d2a 0x90c0a582710d7e 0x19da0f7c1f5002e 0x26ec02381cf024e)))) (q (q (q (w 0x12e435f8c8b0c22 0x16c18b8329053a 0x7d413881ef053e 0x5f2012c025098e) (w 0x203a02dc17b01c6 0x154c0c340e38996 0x5e1218017004a 0x1dda012c3d111cd)) (q (w 0x61e28885650e52 0x2a741e785c1002d 0x1bcc01241ef869a 0x335c4be41f5879e) (w 0x264420e86b30626 0x19cc0fa821f03de 0xd3454e83cf002e 0x1f720fac3bb04e2))) (q (q (w 0x211c71882190d6a 0x92121c6f31322 0x90a012c3cf0dde 0xeec0fa80250772) (w 0xe6400b86730526 0x961a68a9d079e 0x39a0fac4f70705 0x10ac30740e7985a)) (q (w 0x2ec14f4243884e 0x39a13cc9ad016a 0x2a14121868909ee 0x35f414e40e784e2) (w 0x1e34073816102a2 0x262c542893b0e36 0xd7c5fe8aa7002e 0x25241218a9d07b2))))) (q (q (q (q (w 0x1afc1a683690242 0x9413881ef1042 0x164c03683b481cf 0xe0c3c587890b2e) (w 0x1b609081610bba 0xe7435585e9162d 0x19d458a8bcb030e 0x5c0ce82791316)) (q (w 0x2ff41b48aa714de 0x90c01283d906be 0x2a74073814b0d7e 0x9c41dd8991069a) (w 0x37a2012c1ef1632 0xb9c58740e7821a 0x1e5433241518dba 0xb1c42741878df2))) (q (q (w 0x82401541ef9122 0x90e170802a8413 0x2802138c1d31355 0xaa13cc2f905f6) (w 0x273450042838582 0x1ab41e589888583 0x2104249898a85c3 0xf144fb42e185c2)) (q (w 0x2382170c2e111c2 0xf244c442e78042 0xca6360802a864b 0x8447084951315) (w 0xf462a485de876b 0x1ad446283bb1311 0xf6e25782e687a7 0xf6c3b843d387a6)))) (q (q (q (w 0x66c15584b2881b 0x6f40e080e50226 0x1efa072c6e90d66 0x21c33842ab8b7a) (w 0x1ba435980e5010a 0xf4c3eb83ef0556 0x10344c483db076a 0x262a043c98b05ce)) (q (w 0x21c20e833f11e2 0x10543a9408785ce 0x2432043c2e7010e 0x21c470870107da) (w 0x21c17f40e58042 0xaae35a8989077a 0x21c15583e31189 0x115c47042ab85ce))) (q (q (w 0x206c15589530082 0x262c04380e5076a 0x21c1dc8840810f 0x87c2a985de810f) (w 0x21e04388c481cb 0xaae1e78a5b0969 0x844c587b3010d 0x3be0778b30810f)) (q (w 0xaa17fc5a90189 0xcec015433d867a 0x97e12f802a8677 0xaa129c2530055) (w 0xba4015425984b2 0xb8e171802a85d3 0xaa1dac66d0055 0x22401543bd8cd6)))))))) (q (q (q (q (q (q (q (w 0x23e047802a8113 0xd02172c2e50055 0xb2c04843418596 0xce619c802a8123) (w 0xaa161c2c30055 0xcd4015408b8116 0xb4e169802a866b 0xaa16fc2df0055)) (q (w 0x20c01542db85b6 0x216042802a8107 0xaa1e9c9e30055 0x299c01543db8f86) (w 0x103652a802a87c7 0xaa211cb290055 0xb2c513442b8dee 0x6ae0d5802a886b))) (q (q (w 0xaa227c4d90055 0x2a3c01544578fe2 0x11e644a802a88c7 0xaa249c8e90055) (w 0x3264015436f86de 0x12be1658c96895b 0xaa25cc76f0055 0x298c01542d985b2)) (q (w 0x13666b2802a8983 0xaa276cb050055 0xdac01544f39bda 0x1ee03d802a86d7) (w 0xaa27fc2cb1bdd 0x2454015450195a6 0xe161c2802a8a0f 0xaa28ccaaf0055)))) (q (q (q (w 0x2e740154533976a 0x158e4ad802a8a87 0xaa0fbc1f70055 0x20fc01545759afe) (w 0x130e261802a8af7 0xaa2bfc2cb1559 0x28f4015458995d6 0x167656f802a8b1f)) (q (w 0xaa224c4490055 0x277401541a5834a 0x15662ac802a8b83 0xaa2f7c6250055) (w 0x11c4015406980d2 0x17c6442802a88e3 0xaa307c96d0055 0x1a7c01541998332))) (q (q (w 0x33e067802a8c23 0xaa312ccc70055 0x20401541b5836a 0x46008802a8103) (w 0xaa314c6c90055 0x2914015462d953e 0x18ce668802a8c5f 0xaa15bc2cb056d)) (q (w 0x6c401540318062 0x100616584008363 0x41a199c3330055 0xb2c25941078596) (w 0x96e12d802a8597 0xaa14cc2990055 0x314312402b9b4a 0x12ce60886e8818b))))) (q (q (q (q (w 0x90a29bc53711b9 0x231a180c3070602 0x181c4044307877e 0x2b02303c01d002a) (w 0xc8a07dc43f01f6 0x180432c89b90bda 0x18965f986031582 0x253a324c43f0919)) (q (w 0x10440045378a6e 0x311232fc891113a 0x181a332c34d18e2 0x21c4324607803e) (w 0x19b62878db08cd7 0x21743fe8cd310d1 0x202c02089168ce3 0x207c02089568cef))) (q (q (w 0xdac1c284b68d03 0x112a1c2c1930c5a 0x19b44b2444b8252 0x168427c44b7903e) (w 0x1a466c0860689f3 0x2eba0e8c1d10b95 0x942104c3c90412 0x20e2114c229136a)) (q (w 0x1b3c3fd855519a6 0x94635888371426 0xfa42aaca0f1051 0x37a234cc6af1082) (w 0x1b9234cc6990d5a 0x1a7e1ae872f1c32 0x1ae642289f3175d 0x1a64423838f0d5a)))) (q (q (q (w 0xdfc5a48782871f 0x230a1c7c847071e 0xf14422430f861e 0xe2c41586ad0d83) (w 0x19744d1438f871e 0xe3c104465d8c9e 0x20da104c6dd1bd2 0x208c3fd8cdd0d62)) (q (w 0x9442b346c38d32 0x20c41c780ab0d9e 0x1b746f482090d86 0x25a2055c6af107a) (w 0x2ac5d78a990626 0x211c47c838f104e 0x208c36e86af1bd2 0x37a442389c30d32))) (q (q (w 0x1062055c4910dba 0x134c24783e7066a 0x2e5c53e420986fa 0x343c4138249002e) (w 0x5e41e80ab1086 0x94633984df108d 0x54c1e6811b1831 0x2e3c0f180fd049e)) (q (w 0x1b74203882d0f6a 0x115441383370ff6 0x9d442383391052 0x210c35d825113fa) (w 0x20a422a88270156 0x16145d0438f9046 0x3ec246864b0dd2 0x20b43da860114fa)))))) (q (q (q (q (q (w 0x9341c743e78bd2 0x9444fe827507ce 0xcdc22a87fb104e 0x5c41183e91052) (w 0x20f405588430d76 0x17a00bc6b31082 0x13a42198483015e 0x15e410e89a309de)) (q (w 0x178a10ecb430e16 0x2b200bc555002e 0x171c613407580ea 0xe3e18e884684a3) (w 0x211c1c780a714a5 0x13e200bc0170f06 0x26a41c6438f8dba 0xe36423882d0f6a))) (q (q (w 0x301c134839f1a2d 0x1b6401b860087cf 0x7341c644338d42 0x10cc41687b50576) (w 0x24220e6c82d0f6a 0x2a9c41342bb8dae 0xedc42381cd1386 0x2e1415d80f31432)) (q (w 0xc1a3824906ba 0xf9c6878826839b 0x270c6508826871b 0xd741c681cd108e) (w 0x7361a380030492 0x73441183e91081 0x1e0c41486b3107a 0x54c05a8062839b)))) (q (q (q (w 0x1c3c214811b01de 0x286402483cd0e9e 0x1ed4359883d049a 0xd741cc86dd105a) (w 0x7341a287fb01fa 0x10c430c40639082 0x20ac19b8062816b 0x120a031c823039a)) (q (w 0x116427b87d515da 0xa421c6c4370082 0x10dc4f4838d09f2 0x20b43da84e71062) (w 0x7343fd84070dba 0xfa600b88470082 0x319c41a88c30439 0x192c1da823f09e2))) (q (q (w 0xe342c286e913b2 0x2afc21b80f30eba 0x1fec41687b508e6 0xfa441c80411046) (w 0x73400b88471082 0x5a62b48168843b 0x32fc334438d839a 0x261422d84838632)) (q (w 0x126c2308df11656 0x1ba42c284d10512 0x112c25d869d076a 0xd72225c6bf068a) (w 0x8dc3d187f501d2 0x1f8419d82ad00d2 0x45c37586ef08be 0x7342ac846116aa))))) (q (q (q (q (w 0x20ec5004069802e 0x20d403486ef079e 0x1ed41c684590896 0x21041f48839105a) (w 0x1e400b8171108e 0xd1450c821d1062 0x210c35f81cd0782 0x1043fd88230156)) (q (w 0x139c418406380c6 0x3a6359883c80d3 0x27cc415406380c6 0x2da44d6421d8782) (w 0x1f54034438d936e 0x1fec12480170f6a 0x2282034caf501fa 0x27ac29243e98aa6))) (q (q (w 0xfa44188437158e 0x9245c2801700d2 0x3a457a80fd0ff6 0x60c4d1406980c6) (w 0x8b417a82b88307 0xd142f682691402 0x60c0b442b98492 0xae411789d91062)) (q (w 0x1a441c8847043a 0xe6400b882d0f6a 0xd1450c86bf039a 0x1fec1248bf301e6) (w 0x18c0748af501fa 0x250a00bc0ab1086 0x5c420406398e2 0x7345a48846802f)))) (q (q (q (w 0x2bca00bc017104e 0x1a607e8c310dc6 0x1ae2055c0170d81 0x5e055882b002e) (w 0x2ae368864f05ad 0x1fba00bc017108d 0x5c403c825d026a 0x4d619c825a81d3)) (q (w 0x37a20b4c3811865 0x73600b88370d6a 0x74307808905d1 0xa0c0cb8195015a) (w 0x1e4200ec3a90756 0x27cc0e640898e3e 0x65e4af8696832b 0x1a3c17682ef1401))) (q (q (w 0x1ad42f141cd84f2 0x20a200bc017106e 0x5e4238017032a 0x23220cac3b90161) (w 0x87640f89651b0a 0x195411e8b7104f9 0x196c12286a318d6 0xc7c53e868f04b7)) (q (w 0x5a15cc2450cb6 0x3fc5f842198432 0x2aec0f9836c85af 0x15e46ac887905ae) (w 0x192c4df86590ebe 0x295c2ff86010e0e 0x31841ae86a70692 0x3d448787f70492))))))) (q (q (q (q (q (q (w 0x13043cb8023162e 0x17041ef80111042 0xee41e388e71196 0x22b41e589910786) (w 0x5444c840119316 0x351a176c6ad03e7 0x92458b42ef86de 0xc446583471bb6)) (q (w 0xae615c8b1685eb 0x262c35a895905ea 0x239c0a88991002e 0xae44c542f58022) (w 0x208215cc1511322 0x82447342f585ea 0x28ac48088ca86db 0xbd41be836d076e))) (q (q (w 0xbd645688e71316 0xbfc107899b1ab1 0x232c1b583db14d2 0x101c00b8b0f0762) (w 0xbd445680110572 0x10458589588023 0x4617a80111042 0x27ea15cc1790d9d)) (q (w 0x230c0be817700e6 0x5f62cc801682ef 0x22b400880bd10d5 0x1e5c3738542817b) (w 0x29a4307813d0846 0xdac52e8d4907b6 0xf0c00b83c10702 0x21ac456800f11ce)))) (q (q (q (w 0x3c47382dd0022 0x46008886b115a 0x208447380411629 0x5a008c0bd0022) (w 0x440f940bd9a26 0x4f62fd81cc8023 0x5a16ec1511611 0x5a083c3c7020e)) (q (w 0xedc19c8b8d0772 0x186217ac3371196 0x259c218823f091a 0x279c5bd8a0d0a4e) (w 0x1fdc07f85951032 0x19ac50c85f5121e 0x256400883450526 0xf8c534433785ba))) (q (q (w 0xf3c50083e104ca 0x8441c380110056 0x18640c189668057 0x10c421e80f30bda) (w 0x28c1ae8bf30bfe 0xac12684010cb6 0x243c3fb847300f2 0xa4c3358a190bea)) (q (w 0xb744ac8011068a 0xaa051c337002e 0x10dc4528ad900a2 0xb744ac80a3124e) (w 0xcdc00b82930cd6 0xe8c4df8a768057 0x1bec386805f03fa 0x2b644f4823f0852))))) (q (q (q (q (w 0xc8a02fc4370faa 0x368c3268659128e 0x27a4312823f0e0e 0x9ea051c3451432) (w 0x28044a38465179a 0x1cfc1ea844d132a 0x1c1c37d87050ed6 0x8fc1a280030852)) (q (w 0x1e5c045803c83fb 0x29dc0e681fd01b2 0x243c3fb82370bf6 0x259a06cc4310022) (w 0x10c453e834f0c32 0x1e405180d917e6 0x29a40a5805f124e 0x243c1d888cb06d6))) (q (q (w 0xac47383c10fee 0xd1450c8337002e 0xa4c33582dd12b2 0x26c4374402b8022) (w 0xcdc00b802b0c96 0x264458b81511322 0x544716402b82a2 0x3a2191c97d01b3)) (q (w 0xdac00b40e98aae 0x232c1e183c1066f 0xbd4473434f8762 0x84c53484d885eb) (w 0xf0c1e080171c62 0xbd41d8834f1196 0x114430c402b8056 0xae01581f285eb)))) (q (q (q (w 0x3562083c3c1020d 0x2bd4075816514e6 0x2644015886b0022 0xf04473821102a2) (w 0xedc46583c7002e 0x5960a88991162e 0x2fcc11e80370e5d 0x1fdc506810101e6)) (q (w 0xb744ac8011121e 0x15e4015886b0492 0x1ba432583b51ab2 0x1acc4d8898b12fa) (w 0xde0b281511322 0xac4358af50021 0x256401b801701fe 0xae06c897d05ba))) (q (q (w 0x1e84382867d1779 0x36616e8958806f 0x9a45068c3f1abd 0x2bd419141658476) (w 0x3f406c41f38022 0xac41081f305bb 0xac16e882083e7 0x7e4681815885bb)) (q (w 0x7e46818b06869f 0x234c3ef815486db 0x16b411f81cd06da 0xd141ae819f0092) (w 0x36458b836f854e 0x26440f9890f0fee 0x20844c582dd02a2 0x2a420a8c0110056)))))) (q (q (q (q (q (w 0x153c23541f38a9e 0x1aac4b38117091a 0xf3c36a8aef11ea 0x5c0188a4d1196) (w 0xce4127823f02a2 0x1044738af510d6 0x17e40248927049a 0x1fdc48785ad17b6)) (q (w 0xc06c8ddb01fa 0xac410898b0646 0x188a018c011068a 0xf3c1558a0102e2) (w 0x163c5278685034a 0x124493803104c6 0x2bd4126824f10d6 0x10407e8ddb11ce))) (q (q (w 0x54419185f501b2 0x1b1c01588211316 0xd141af890f0fee 0xbb44c740118022) (w 0x71c47a40118022 0xc608884c28057 0x255a06cc10d002d 0x35720a8c6ad0d62)) (q (w 0x385a155c07300b6 0x84c00b42dd876a 0xbb651c80108427 0xc02062cd270189) (w 0xa0c29683a90076 0xc8e12c857a8603 0xe64718039109d 0x90a18ec31d0021)))) (q (q (q (w 0x421d1c60f04b2 0x1bbc00843df8dda 0x215402f885a87c7 0x21443dc866b10c2) (w 0x1006046801487d3 0x254a225ccbd10d1 0x23da22dc989027e 0x15b2213c4271be2)) (q (w 0x291c472419d833a 0x5262ab814888bf 0x10fc21b813d03f9 0x86010845a827b) (w 0x23420fec53111b1 0x10442d445b8cee 0x376c083448d909e 0x76a248c24d03ca))) (q (q (w 0x48444e4147828e 0x1a0447241db9296 0xa2e145804e8937 0x5a197c32f0021) (w 0x67400b44bb8b4e 0x13662d480168987 0x42273c1c1002d 0x360400b44e987ea)) (q (w 0x137e26f801089e3 0x371227cc9f30021 0xb72298c3bb13ea 0x5c0ce86e9070a) (w 0x14dc1e083c30022 0x14c44bd84f911ba 0xdb40cb42dd8a36 0xe1624a8010832f))))) (q (q (q (q (w 0x22ea24ac60f0a85 0x102415045318c52 0xd144e78aef00ba 0x21a445589650492) (w 0x1043f9890b12f6 0x15561da8d448a87 0x180412c80511805 0x3ac2f6885b02ae)) (q (w 0x28344d4894306c2 0x1f6c1ee8705057a 0x2834076802311e6 0x8e3ed83dd17e6) (w 0x8fc1ad88d302a5 0x1bfc3d6808b0046 0xf0c1a28017033e 0xe6447987db07ba))) (q (q (w 0x3443174023879e 0x14c437f808f0962 0xeac34882ff015a 0x24bc2068585002e) (w 0x22742ec80eb01ea 0x70c1ea81d30622 0x13040fd83990296 0x1eb215ec011079e)) (q (w 0x216c32586ff092a 0x335c347801714ba 0xbdc17d83c3113a 0xaf401183190cd2) (w 0x11640fd83cf0982 0x63c0da40238022 0xc5424941b58dfe 0x22c12c82430b3a)))) (q (q (q (w 0xc4c1b581b50f5a 0x306c208801710b6 0x36e40fd80230786 0x8e4ab840705ce) (w 0x85c0428749119d 0x1f841e180170aaa 0x446dc802307c6 0x8e4a783c512ae)) (q (w 0x420dac2590079 0x34cc30741fb8dd6 0xe04129827f09aa 0xc561418a34857b) (w 0xc544e5808d119d 0xdac3d6820b05fe 0x20440088db90c5a 0x8c1e18017191e))) (q (q (w 0x387a011c3c1080e 0x42011c023078a 0x1f844de408d9692 0xc54008420b815a) (w 0x20c12c82e885ff 0x1fd404183a286c3 0x183c1b043dd874a 0x2fbc60d4361814a)) (q (w 0x124e5aa82c688b3 0x82c3ce810b0845 0x1acc46085370c5a 0x42c28c8400892b) (w 0x18b418a87b71396 0xec4160888f0cbe 0xf0c00b83c1044a 0x1c0c36d42c1880e))))))))) (q (q (q (q (q (q (q (q (w 0x2e1421e86ab0afa 0x10063ad860117e6 0x10ec355857d1269 0x2fcc4dc8b85087a) (w 0x2c00380030146 0x261a48009000a 0x1c6c38185910875 0x2c003857d0db6)) (q (w 0x172c21d80888983 0x226288850f0a3e 0x173c27b8b3d167d 0x2453b868d0e0a) (w 0x19143208005000e 0x22435584c1094a 0xd74200827104e6 0xb9c16082270456))) (q (q (w 0x8c1d88003080e 0x161a4800b000e 0x5cc5d88149112d 0x19c42583910b76) (w 0x272c4ce863306c2 0x42c04585190416 0x1d6c31687b7062a 0x223c32f87c10cfe)) (q (w 0x120a003c0171126 0x49c070400984f2 0x3cc2c385cb030a 0x1cac229878d0a26) (w 0x1c1438b871b1352 0x17ec506400b868a 0x2c21d8a770a46 0xf0c0518a190012)))) (q (q (q (w 0x1252004c34504e2 0x1acc460836b062a 0x2263598e168017 0x2400585bd0b52) (w 0x441e18017080e 0x108c10540098046 0x3ac2c28149862a 0x201c6078c3d1162)) (q (w 0x1c1a28bfd0012 0x101c00282e70782 0xc1e180170082 0x1b1c00883c50762) (w 0x161403d40058046 0x303c61e88b101d6 0xc9c50d87928013 0x18b408586df0612))) (q (q (w 0x24bc1b583f5145e 0xc9c22c418580f6 0x8ae5f784108417 0x19341a581630d19) (w 0xc641958ce3130a 0xb1c28785c90456 0x2c0c2820b109a 0x161c2c885d10b9e)) (q (w 0xdc400484070b0a 0x5c00180110082 0x241a0c2c0230786 0x24d437d85110afa) (w 0x34444ed420b8e2e 0x21641c082bd050e 0x8ae17c867919ae 0x15f41988359170d))))) (q (q (q (q (w 0x8ac49a851117e2 0x196451786f50be2 0x1a5434b86730c7a 0x17740f181ed081e) (w 0x10ec1e180170012 0x12ac105422b8006 0x11aa105c003130a 0x216409d85570466)) (q (w 0xb1c60d83e910ba 0x141b885c903a6 0x4ee01180410022 0x82c18c89cd0821) (w 0x10ec0048a190276 0x13d42e985f50512 0xf0c00b81850456 0x44002804106e2))) (q (q (w 0x149a09dc0230762 0x8c09d86a906b2 0x4ee1d88005030a 0x4ec0058b4916fd) (w 0x4400283b1080e 0x355a09dc3c3002e 0x61602180470926 0xc0c283c10275)) (q (w 0x8c020800506e2 0xe42002c40705ce 0x6dc1f083a50746 0x272c04580671156) (w 0xf3c3f083f907ea 0x1bbc18a847f105e 0x4ee363836b0c5a 0x207c46480110782)))) (q (q (q (w 0x10420383b1000a 0x8c1e18017078a 0x2eac09d8010800b 0x10440f83c3002e) (w 0x8c1e284070782 0xfcc4e585068277 0x1ea0e9c6ff07e2 0x21341b5862d0806)) (q (w 0x10443458a7c8417 0x143c65d84eb08ce 0x8ae0f68cc30bb6 0xc9c58e857300c1) (w 0x1c3411582c70416 0x3404005892d0ec6 0x24c02083710762 0xb9c66186b30b0e))) (q (q (w 0xf0c00b85d90b0a 0xc20383c10022 0x82a049c1ed0046 0x119a115c00b0492) (w 0x10443b186890c1a 0x13ac37d85e70452 0xb1c2878cbb024a 0x8ac11f8249049e)) (q (w 0x24c1d880090016 0x16142c382e71986 0x7b42ec84bf0bb6 0x5c20380990136) (w 0xdc41af80030786 0xf0401180410022 0x5cc08289da8127 0x1e419989cb1566)))))) (q (q (q (q (q (w 0x2c127805f116a 0x28e415e8293046e 0xb9c02083710702 0x8c00883c3002e) (w 0x26608b83b1080e 0x161456d80eb0c21 0x109c08b8a390132 0xb1c297897f1882)) (q (w 0xc1e180170702 0x8c020801106e2 0x92404440998782 0x5c2d485bd17f6) (w 0x1409d80990786 0x2241d8822a8113 0x441b884070132 0x5c00283c10082))) (q (q (w 0x22609d80230786 0x251c5f8826714f5 0x1c2c388892d0e2a 0x33fc2b980610a8e) (w 0x104193829b163a 0x2fb4489409997e6 0x26e5f8835d1582 0x40407989b90765)) (q (w 0x22d403c809b01d6 0xb1c62081171472 0x1f5404c820b0702 0xb9c609818517e6) (w 0x2404984070016 0x4402083710762 0xf0c00b80030782 0x24ac0b940998046)))) (q (q (q (w 0xe041638c41022e 0x1bec1338714824b 0xa84030870d0e16 0x61427b83270536) (w 0x4945fd82e70082 0x2bcc0f180eb0202 0x176434d85d70512 0x2642c285bd0b52)) (q (w 0x24c04483b10012 0x10420383710782 0x1400183c3002e 0x26011813b0022) (w 0x148c00580a305cd 0xf0c00b84070b0a 0x462044c0230022 0x9cc13a87050e4a))) (q (q (w 0x9dc23a88568127 0x114c3918351025a 0x102c50088f50126 0x176434d85d7089a) (w 0xd1400180410112 0x22601180f30202 0x22c42c28149100d 0x2ff40758089187a)) (q (w 0xf040038345141a 0x5c02084070762 0x4400280030786 0x2401186c70276) (w 0x8c1ad8c0e8113 0x2660b189348127 0x46620483d50d1e 0x58c232860b04f5))))) (q (q (q (q (w 0x28449a876b0e82 0x280447a81230e3e 0x73409e89d30232 0x17ec2fc851d14ee) (w 0x93c5fe805f0146 0x2c1a2823f0492 0x164417383b1000e 0x10420385850b0e)) (q (w 0x5c36380110006 0x22404980230786 0x17e002813b0012 0x159411384530e45) (w 0x102c2938a0111ea 0xd145fe804106b6 0x28600185d903da 0x17c05083b1000d))) (q (q (w 0x141e184070126 0x8c363813b0022 0x1f02002c0890012 0x1e02180451abe) (w 0x2632002c3c10009 0x270c00840098792 0x444084882e8087 0xf146e7868080bf)) (q (w 0x139449240898786 0x9642968de50a96 0x24e41782370076 0x90c01882830e41) (w 0x11240ea89890126 0x314417808b037e 0x11240d8836b00be 0x314417808b037e)))) (q (q (q (w 0x34c4044836b00be 0x379c1e283c10d02 0x2261e18017080e 0x88c2a1855b1319) (w 0x24e340840707b6 0xe5c2a18a311835 0x13944928561131a 0x22c04481471a62)) (q (w 0x97c11b844903c6 0x14b441782591bca 0x1a0402f80c50076 0xf042038de706d6) (w 0xee1e283c3002e 0xc02050c25f019d 0x2b419180a10126 0x6fc22481d5080e))) (q (q (w 0x17c062882f0116 0x2622049c36b0d02 0x34404582430076 0x112469880890126) (w 0x1a0402f80c5105e 0x101c6f3836b078a 0xee1e180170782 0xe9440782d90061)) (q (w 0x314417808b0d9a 0x34401d836b00be 0x6fc04980cb01a6 0x20bc0458d310892) (w 0xf14340805f018a 0x5c2038de706d6 0x374404483c10786 0xf0c1e286810a36))))))) (q (q (q (q (q (q (w 0xb64268803c8063 0x19c65b803b8996 0xf6c03d892f07ea 0x74c417808b0022) (w 0x17e00b836b08fe 0x2a7425084391249 0x140401e897b046e 0x19c40784cb09a2)) (q (w 0x26740db80ad0326 0x18b44e5882f0116 0x14008898d062a 0x16146e885b7033a) (w 0xd1400b836b08fe 0x379c018805f1156 0xf141e083c3080e 0xbfc056403d9bca))) (q (q (w 0x108c2b1818b00bf 0xf041b5847f007a 0x379c1e180170062 0xea01ec3c5080e) (w 0x272c05681c100ce 0x23c18a83a9095a 0x287465b80110316 0xee1b5847f079e)) (q (w 0x6dc06b819301c5 0x1cc211820f0676 0x19e1b5847f010a 0x1f8418a88ef0755) (w 0xf4033807b8022 0x101c6f380310076 0xf0c00b83c50782 0x5c1e0807a8063)))) (q (q (q (w 0x33ec546403b8786 0xf045bf8555193e 0xec41e180170076 0xffa01dc0110062) (w 0x5bc0af86830c42 0x442ef86eb0dde 0x4140868dd7000a 0x231c5bf84230216)) (q (w 0x83c05280a7080e 0x1e4c03c84a8807b 0x14a421b8c310286 0x1ba415a864b0a1e) (w 0x12c4216842f0522 0x2c075810b000a 0x101c0a486ad0a66 0x83c042874906d6))) (q (q (w 0xc401d803d0c5a 0xf041d883c3002e 0x1ab44a0400b8046 0x2c2b585bd000a) (w 0xf410780850e92 0xf0c00b80310076 0x522005c3c10762 0xf1400585b7021a)) (q (w 0xf0c00b803b007a 0x4401883c10762 0x27c002861e8017 0x2c35a80230082) (w 0x167c407400b8062 0x1a3c33983de8063 0xc62d580308077 0x11b201ec295002d))))) (q (q (q (q (w 0x19e16386270a5e 0x23441e38a83002d 0x235c126809f158e 0x8c46b407b8922) (w 0xfe064803e8113 0x1bf2013c37b004d 0x14441984093810e 0x28e2128a068143)) (q (w 0x37a2052c38102ed 0xc29c40c58366 0x3462cd861a819f 0x34a2071c1c909c5) (w 0x1b1442941098616 0x4665f184a6821b 0x77a092c6a50be5 0x92405b412d92fe))) (q (q (w 0x1d64618074816f 0x1a7a09dc35307cd 0xe34100413d8492 0x51e1f580108287) (w 0x420a4c3e50021 0xfec008415f87fa 0x5de1f6801082c7 0x420c2c3ef0021)) (q (w 0xfdc008419d87f2 0x63e0c780168023 0x5a0c8c191002d 0x62400b41a7834e) (w 0x62e0c580168313 0x5a0c6c18d002d 0x64c00b41af835e 0x6c62de80168327)))) (q (q (q (w 0x5a0d9c5b9002d 0x41400b408f811e 0x6fe1088016820b 0x5a0e0c20f002d) (w 0x44400b41c9842a 0x42e08580168223 0x5a045c08b002d 0x81400b4085810a)) (q (w 0x756101801683a7 0x5a0efc5a3002d 0x85c00b41ed8b62 0x80e10380168403) (w 0x5a0ddc1bb002d 0x6f400b41b98372 0x5e0db8016837b 0x7ea0dbc2010f9d))) (q (q (w 0x81e34682058ce6 0x2b2105c03f09cd 0x80e2ef85b50406 0x2b2107c18b03c1) (w 0x1eba108c7d302c6 0xf8a10ac10b020a 0x289210bc1fb1132 0xba2111c0ad0c1e)) (q (w 0x77c2c14229811e 0x80428480d68457 0x8ce0458323015a 0x94e12982590f5d) (w 0x6643d780710465 0x62c0c781930c1e 0x7b40db81bc80e3 0xebc1158479011e)))))) (q (q (q (q (q (w 0x1ab427f419980e2 0x8ae3568c88836f 0x6dc11581991bcd 0x21406b41b78d5a) (w 0x328a115c0770a12 0x6dc2c9880501fa 0x237435688e50cae 0x6de51088e10d5e)) (q (w 0x8ce2a88d6f0d9d 0x195c2ae8acd0571 0x201435688e51902 0x237447088d90cda) (w 0x99e0db88d10d5e 0x239464085510d9d 0x234447081790d5a 0x99c35788dd036e))) (q (q (w 0xc4408c4179842e 0x29aa08cc8d311ea 0x1ab447280fd086e 0x23440bc89df100a) (w 0x1b1c35788dd036e 0xafc457417991c2 0x9241ae8347068a 0x6de0bc884f01fa)) (q (w 0x99e67185cf0ba9 0x3140f681df11a9 0x1ab447283cb0426 0x2da0dbc1b7100a) (w 0x1f2444883451432 0x238463981b6816f 0x213c12486571382 0x1ab447288e102f2)))) (q (q (q (w 0x5e435788dc82f3 0x6de0c784b082f3 0xf7a0bcc1791819 0x33543c0427389d2) (w 0xcb413a874b0e8a 0x17a400181cd13fa 0xf2434684fd0d1e 0x195c26d86d30776)) (q (w 0x125c03b850c84ef 0x5f42964077893a 0x19cc05f429181b2 0x6f416983ac852b) (w 0xae645b88d8856b 0x6f215ec1170b15 0x15641ee42bf810a 0x1ba416582170b06))) (q (q (w 0x67400880ad0b42 0x214064807a8583 0x1acc273864b11ba 0x283407580ff0dd2) (w 0x934259407b8112 0xb060a482c111ba 0x13a4448807b0d66 0x67400880ad0292)) (q (w 0xf4446c407b950e 0xd146ed8aef0112 0xb1c03d8804858f 0x13a444883cf0582) (w 0x39c0ba407b8292 0x234a073c0730abe 0x2014163819f044e 0x28040e6811701ce))))) (q (q (q (q (w 0x183c0d5808911ea 0x1ec47286570792 0x2b405783cf068a 0x2244466819d0022) (w 0x23740bc88e309d2 0x25c2fe40118292 0x29ac0688c5700f7 0x237421b86570f92)) (q (w 0x4dc0ad8588812f 0x1dcc1db89ec81a3 0xdd2073c7990702 0x1e6413f80e701a2) (w 0x6c437440e78702 0xba429e819a826f 0x6fc210415b802e 0x1364374419b870e))) (q (q (w 0x9fe30388d4844f 0xb1e0c281770159 0x21a44bd87691249 0x8e02080228597) (w 0x28a162c2c509cd 0xb1414842d3897a 0x23241b988aa858b 0x187216cc347068a)) (q (w 0xeaa17cc285065e 0x162c4b24301831e 0x9946af81170242 0xc4640f82871156) (w 0x42c18ac105105d 0x132408281308633 0x1ce440c8635128a 0xbe44728387091e)))) (q (q (q (w 0x1adc03c8957000a 0x20ba098c44512ca 0x95631a8ccf04aa 0xa0441783c70215) (w 0x87c147805b04aa 0x1e42b48387026a 0x95617a80e880b7 0x16c147c00b11c9)) (q (w 0x25ec12a831080b7 0x207c0908d5e84ab 0xa1c455826505eb 0x45c18c817285f3) (w 0x20641c3848f1abe 0x15a44ab800511ca 0x99417c86b700f2 0xa1c4558281050a))) (q (q (w 0x6fc1c3817a8503 0x255c002881911ca 0x1e46af811700b6 0x22ac13286310d6e) (w 0x259417a8281050e 0x99414388ab04aa 0x5ee4bd8869124a 0x22ac09088bf16a9)) (q (w 0x1adc4ab849b004e 0x11144b286bd103e 0x9e43489250c62 0x9c02d86310261) (w 0x24944bd863102f6 0x42c273402790d2 0xcbc1ef405b8116 0x4c61be84d28217)))))))) (q (q (q (q (q (q (w 0x96c2d7417b837e 0x1ac28280d684ab 0x97c1de808080d7 0x4442db84e68103) (w 0x1ac49280811c66 0x63c0c9882f101e 0xdf440f8337152a 0x21419e8147082e)) (q (w 0x132c01982e880d7 0x2b2019c08309ae 0x62c1d54081810a 0xcfc1634083833a) (w 0x96e1108caa833b 0xcd4527425f858e 0xb1a140c4190836 0xbe621082f5867a))) (q (q (w 0x25c2188c1c90159 0x134c0e981c908ae 0xc8e02188a28633 0xc9e35f812106d1) (w 0xcae3f1818b0159 0x15e02b899f01bd 0x37e0d9808f09cd 0x74c0d9c10b0159)) (q (w 0x72420e432d8392 0x53c02b4331815a 0x1ccc4698aa480af 0x5241dc88c0867f) (w 0x89e113835187c6 0x89c70b8351026d 0x89e1c786e8826f 0x115c273816f0841)))) (q (q (q (w 0x17840c68569007e 0x23041dc85830bbe 0x253c2d0821f05ba 0x4dc1da8e170d6a) (w 0x64c15f832a86a3 0x13dc1d3432b8b1e 0xd4e48e863b08da 0x139c04282c707c5)) (q (w 0x10721b5cadb01d6 0x173c3c24373858e 0x19cc163868d015e 0x11cc1b581fb07c6) (w 0xcac460802506a6 0x20640e684d9037e 0x205c10488a306a2 0x143c5a986c70c96))) (q (q (w 0x385c35a894f12ba 0x2f244308137076a 0x43402e8b36804b 0xc8c086c0fd068a) (w 0x23fc3f3895d004a 0x9635a894f10c2 0x1cda072c5a101c9 0xcaa059c0b304e2)) (q (w 0xe6405984d9037e 0x253c2bc88ff0fce 0x4dc1da8e170d6a 0x1502059c2091146) (w 0x45c21084e702de 0xb1c47a8457010a 0x6fc1f183cf1392 0x23041dc84d90657))))) (q (q (q (q (w 0x228c07281cd0166 0x2d4c32588170412 0x2ce09b83b51c2e 0x272410c84570841) (w 0x168416e828104c6 0xed470b86b5129e 0x73419f40e5826e 0xa5c08f80e5178a)) (q (w 0xb4450683950476 0x23fc3f3835f068a 0x52c5a986c70c96 0x253c01280b301fa) (w 0x21845e481370d6a 0x27d2012c3230006 0x9601280b3876e 0x106a072c31f1b11))) (q (q (w 0x9208fc37d028e 0xb241d14297870a 0x139c08980138026 0x8841dc8191010a) (w 0x52416381771182 0x16841f185831392 0x4dc1da8e170d6a 0xf8a089c025070a)) (q (w 0x8641c784070022 0x25dc1db83c71182 0x13c2008c113004a 0x7340cb41138292) (w 0x6463f3891d09ee 0x48451b8ac912dd 0x5142c5412181fa 0x257410b81458b06)))) (q (q (q (w 0x230463281910242 0xed470b86e70226 0x192c203800316a6 0x440128293026e) (w 0xd7c5e48297102e 0xedc46040b38166 0x228c22a837b0632 0x2ce01286430166)) (q (w 0x228c4a781210c6d 0xee446084550d6a 0x445e480250166 0xeb2008c297102e) (w 0xafc0de84b505b6 0xed411440258326 0x4400588dc8167 0xe3c109854c8023))) (q (q (w 0x2c27c88dc826f 0x441dd897a8323 0x156c0be85de8023 0x64400888c0832f) (w 0x157c06c82c48023 0x62c15a419182fa 0xce41bd84168453 0xad617a841a852f)) (q (w 0xb160df838b0842 0x113c01982c30a05 0x5c0c9818f0b7e 0xc62019c08509ce) (w 0x12142d942c386fe 0xb760a483a885b7 0xbd610c81490835 0x172a191c3890ef9)))))) (q (q (q (q (q (w 0x79e2eb878b03ce 0x238a19fc00b02f1 0xd4e19f83518016 0x1b744f885850189) (w 0x84c00888e10492 0x2042734375909e 0x2b21bfc08305fe 0xdd21c2c2ff0106)) (q (w 0x36d444b43758016 0x10dc03d8d8c871b 0xe460bc88e280f7 0x23421ccc4c30bbd) (w 0x9242ef8ac70ad2 0x1ba435a864b0112 0x2c10988e5071e 0x21621d1c01106ea))) (q (q (w 0xed45fd85830326 0x213c434838f0dd2 0x23421bac3750746 0x4432d8ac7026e) (w 0xe9635a8088826f 0xdd41d183c1109d 0x18ec41d8c2886eb 0x152429d887508da)) (q (w 0x224353813d033e 0x366c11e85ff02da 0x29f43708c6100d2 0x195c363824913e2) (w 0x1f241a988e10022 0x4f64728375100a 0x9240b6c1e51bb5 0x1ba435a864b0112)))) (q (q (q (w 0xdd4402813d071e 0x207a09ec00b0022 0x146c0a84353813e 0x196c2484151931a) (w 0x2c427437591c2 0xf8a09ec13d0747 0xc3e0fd85df061e 0x9240f8864b1861)) (q (w 0x23442b4830e83e3 0xbcc12480ff168e 0xe9e1e588e5074a 0x27c07a81f10749) (w 0x27e1e588e5074e 0x18404a80b90351 0x1d1a05cc70d0f3e 0x24b437d858d01e2))) (q (q (w 0x180c11e80290172 0x2b1c5ee82a10caa 0xc3a014c65b048a 0x2e646c855305e6) (w 0x27e008809f0279 0x27c078c3c30279 0x3d635a8150813f 0x213a09ec6470cf5)) (q (w 0x6ea04fc09f01e2 0xc82078c213042a 0x17e428e800306ae 0x3f46628ca317b6) (w 0xcdc03880f1100a 0x1b7422f83bb115e 0x23441c886570112 0x22404f8011012e))))) (q (q (q (w 0x7ba038c3cb11c2 0x25e1c886bd0d7e 0x1b74078c2130189 0xf7a0a8c07102fa) (w 0xaa402887c7052a 0x1eba0d4c3cf0526 0x91619b82590602 0x1a5c0e184fb127d)) (q (w 0x9140d483130c1e 0x2bbc19383cf04ca 0x1ebc08884e68353 0x2b40c780850402) (w 0x103427480830756 0x7da100c33702fa 0x9141ef81c3055e 0x357c1e7893f04ca))) (w 0x6408b805911ea 0x1f2429f81c508c2 0x11cc45782011122 0x33))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,119),(2,116556353511489),(3,1490951),(4,138555109081133),(5,65),(6,14942159955973048942596),(7,106115154387097),(8,1867876),(9,56221470840213115388338220),(10,14631403653),(11,720660612707876892),(12,19641303542365084941875311068502323299464882913305),(13,136351723749416),(14,71333633962277180995166252),(15,14631403683),(16,1135028616360304752),(17,14227611673),(18,586850077621892256734734811164),(19,76166901973243554691612712),(20,18777394174301661249107497114356875270),(21,34088551718943),(24,1135028616427438176),(25,41874982201103597483019781765073305628),(26,116561655931021),(27,8032114009535237776278403963666438),(28,9298276011421592977436),(29,104461188825136),(30,95668316930076),(31,14027391117),(32,5704785945),(33,1581239),(36,279804977391716503104524591110),(37,130857454583910),(38,127556637737062),(39,130857454321766),(43,160624244433294611387716967714339827032068),(45,8117288052494147354652),(47,102814941577260),(48,9740205143287027277828),(49,16118755594000350341136228266096590852),(50,9740205152083657170948),(51,8449509606301105332326),(52,4612140928721748262937),(53,41874596835323243721452530021043609628),(54,1393957206630356662638354644478207282345353239),(55,1071984267951915110),(56,68916594002280970182983724),(58,4077219944862545788633842321121365),(59,574469467749852551992032174177),(61,32644723777268577854889990),(62,900812294115631236),(64,783713206043770908),(65,12550660124),(66,79724055724060),(67,1384560),(68,14228652116),(69,77524495597596),(70,1532087),(71,112709404557340),(72,918813498284212269),(73,504459789893017655),(75,864775249081139240),(76,160631722050744379929568263652048187293702),(77,2150185511194600126211084349767686),(78,118210989703264),(79,125357211844704),(80,53332421550148),(81,32039855012065095822385156),(82,65288746551240207293907040),(84,128108474212454),(85,563012083009724501),(86,11678236816),(88,102261359853597),(89,9334975835988673527836),(90,7933005268139209703493),(91,3894673285208987080043081146638360),(92,9334917276544570933312),(94,869297544702009372),(95,2292184664664640061592714541776902),(97,136347495350312),(98,9298149910631490461760),(102,62129185521709),(103,391859901523484697),(104,455617249049000978223484543020),(108,117108257234972),(110,2535568626033900464090182703955972),(111,7859236301294742634524),(113,47832447066143),(114,1260139121817718277025936479099335716674519044),(115,64382384268454958831149120),(116,7933005268139209949286),(119,382836206574133256),(120,76170444067889317746835484),(122,14295203960),(123,990902431893364832),(125,454910294024724485),(129,1703885825068828578298268649308164),(130,84122639949852),(131,16979230765),(132,118781315506010375827144708),(133,12752117862),(134,26297272820378529901518854),(135,12483231789),(136,117107988668444),(137,120409476784156),(138,727944410211952903635519995938),(140,130679396326815997467817034904691854671876),(143,106115154313369),(144,4464548962836026941465),(146,18777434739126007520320986244756586500),(149,10256632915856673923093),(150,19608181976366106143532830172054233092),(151,212945636025510547506212257796),(152,869295344135118892),(153,1338775219638260272020190000185348),(154,8449514115398290841644),(155,344403642216471082836151470800740936876060),(157,2393574422810683387173394874392597),(158,1648379043718217771),(159,995364245246484544),(160,53332622581777),(161,1260130953213365679449002533137231382912827398),(162,66499000721093322410754150),(163,12953575607),(164,12953575611),(168,564558691998741596843784110108),(173,2631798307170481275710804717689505902959624220),(174,8818412966425591160940),(175,12819292319),(176,12913157748044910034974),(177,12819292335),(178,30239321514009),(179,65289927079805032363884680),(180,8006711179641628074133),(181,68725584338964),(182,486444290797764633),(184,128106594902118),(187,12953575599),(188,16711680064),(189,869295343664463900),(190,121510329843740),(191,1071974370401108070),(192,19345137610777678082867206),(193,90552633021741463960893533676520913425216325118115844),(194,12953575583),(195,307042076882518959892279607340),(196,87421577486364),(197,102815008776220),(198,120407194820636),(199,102814740275228),(200,68916630931817159900004380),(201,120409073868828),(202,12483076125),(203,1121513415941816348),(204,497709931131907817395085213724),(205,869291496448401436),(206,106115691323561),(207,55528692850693),(208,8117553799512282546328),(209,118478899763831958443261998),(210,74960522115103456215892012),(211,88521089064988),(212,647115656590599933482571027728706171115749860997930220033416238407686),(213,53198639584163750323159084),(214,508967233783996425),(215,121506437898268),(216,139103053651996),(217,104464209018982),(218,59243600827223463181721644),(219,7564007332422079250460),(220,8117288053044910587932),(221,990879889287708700),(222,990879889287643164),(223,106113677860892),(224,88520954880028),(226,118211795402848),(228,106113677795356),(230,62129655177263),(232,1576312102422495255),(233,106113677910044),(234,88521357598748),(235,153825576393799103154737628390564376584198),(236,6752269531131862171749),(237,7896161326729886113815),(239,121510732496924),(242,59380406312996),(243,980477830959753113290982826013),(244,486444290798067737),(246,121509792972828),(247,7084238822330750910504),(248,1139466236766527508),(249,8560257634628881088567),(250,508960090314317856),(251,70124486700667224745820204),(253,238),(254,963886881375977558),(256,527420492074819994387447382044),(257,990910676955037724),(258,111),(259,7584186448),(260,106115154255916),(261,8117508754716224552988),(262,106113677910112),(263,7010605009111549657116),(264,824251651145801872),(265,88520954478620),(266,7084279391566741110812),(267,103),(268,106113677393948),(269,531474789647826966),(270,76170222679938287591211063),(271,106113677860960),(272,106113677795424),(273,574464933171080219927644454956),(275,139104059392028),(276,544751048161878524514430976028),(277,497705094764506066768378560540),(279,454911396825112612),(280,2393487760056462351299445629517828),(281,1121514517064654944),(282,508966138030694417),(284,247724370804678691),(286,59380406231075),(289,792727003912568876),(290,475426405961861203065464782876),(296,436899197473169440),(297,7084310923361001144364),(298,4169423583349311905833),(299,125905155678252),(300,92919806599212),(301,869295894494847072),(302,968384432145981542),(303,869299743792373856),(304,128108473950310),(305,15302344733),(307,153825576576382888919847654766318410924038),(311,79793273545136935488528388),(312,6375792671),(313,15973441719),(315,170161456479589614853597162605113195814952),(316,7449534511),(317,10847144907794660253730),(318,10847144912193109418018),(319,119860459208856),(320,869299194035961900),(321,102816082649132),(322,96218610196582),(323,100616656707686),(324,6174711827),(325,1071984266945355878),(326,69218936178212807294337126),(327,16913006716),(328,7969952814325564178460),(331,7121298996997743968300),(332,1067479020398837804),(337,4381418948600595886251992049705010),(339,436879402505281556),(341,534854781291855228594036088977),(345,62129654997009),(346,869295895031840812),(347,16911917101),(348,7859218304485332533312),(349,4353913542086423437362),(350,118210989703191),(351,8117288053044708474908),(352,5132014196879754327970815727370277),(353,1121502422368616476),(354,1121502420355350556),(355,12953575568),(357,623990695951003994810305126445),(360,30239321432069),(361,32039855012067844601454596),(362,18777536138788881991925838679640244230),(363,53332421550109),(364,9298028300794751402035),(365,66498889977577386865328224),(366,12953542826),(367,130304007315500),(368,16711491696),(369,1062946280492531756),(370,1062946280492335148),(371,1572976),(372,1062946280089681964),(374,102816686727318),(375,477902285929814546825117630508),(378,869297544768520220),(380,869299743792300076),(382,14228324419),(383,12550791212),(384,104466155200540),(385,1076429038002413616),(387,102262970974237),(388,16040419431),(389,4161200135),(390,8560181062994285052006),(392,869290396399943708),(394,76168304069934185364553756),(396,869295895433543708),(397,14647129172423097950214),(398,1532048),(401,1121506821087240288),(402,16912351277),(403,4464503909245218242585),(404,58336906516547439484903468),(405,544759813907160452442450395164),(406,869299192492507164),(407,16040452198),(408,7121298993149788799004),(409,55617339998826774261727276),(410,106114751782956),(411,102815276302364),(412,106114751733804),(413,97318121644076),(414,106114751537196),(415,2040000),(416,797232802831663149),(423,4169450602746106511377),(424,16644571256),(425,83571205996568),(426,7119417958886962507314070311993410),(432,1062942430523858988),(433,837769594638090269),(437,544751953859736209400529256476),(438,4169450602750133084177),(439,18777394204017965253727615300308992006),(440,139100503080984),(441,106114684551312),(442,9334917247955120791577),(443,57430765657765662059315344),(447,8117409653533383688220),(449,53332421509152),(450,102814001233948),(454,7379517343996408668214),(455,139103052759068),(456,12885884992),(460,972865488764534812),(465,12886278184),(466,16980115540),(474,139104127393836),(478,130307497500716),(489,69218419556781605782618156),(495,1949886),(496,55616491349508645068455991),(497,190),(514,118210990497894),(518,102816619552812),(532,14647169694374115295238),(533,58336906543589930118029356),(537,167436538844779713884246411355742506369028),(538,131403116462125),(544,11953868503918762827780),(545,11953940561512800755716),(546,1044953324540182630),(549,9297915686059954774024),(553,118780356360889134873853958),(555,106114751643692),(557,954873085051469896),(558,76169041809067450147610660),(559,9298154425228381331520),(561,7121298989300558536748),(562,179226167279687),(563,179227241021511),(564,179227241136199),(566,14362935495),(567,1031442525658071142),(568,8707894634869057962028),(571,1076422440597069897),(572,65893984305373307787018284),(573,4169419070403902808105),(576,60755016450748669288915046),(580,131403518713964),(581,1071984269093052518),(582,954868685393428505),(588,1182078346846480990967247469579196805022875654),(589,1135023667216056444),(593,277317913421027124641863434246),(599,11476983853),(600,112710814679172),(602,106115691405456),(603,76170222526800505554509897),(604,6789163018731337588780),(605,121510733455388),(609,121504357154844),(611,495452590638030889),(615,1031433177661751398),(620,139103053766684),(623,15973490875),(624,252565762612883706233334513673),(627,990879888884989980),(628,12819325111),(630,6494019602855007895596),(632,120409275457564),(633,1044961021389742124),(636,1581243),(639,16913006637),(644,114912455172192),(645,131403519107230),(646,114912656490593),(650,125905424130092),(656,59380406190100),(666,1117009266021957653),(671,118211795796064),(674,968384433085423718),(679,119311441666144),(686,136903761535072),(687,119311307055200),(691,136903761928288),(692,119310501748832),(695,9150562459341049888865),(696,9150562459341049495649),(697,55531041792005),(698,9335169524311379607596),(699,9150562458240732561505),(701,6899870506421901688876),(703,8412580081103282741285),(709,118210990096486),(722,995415928467324956),(726,279807395833705585917108101126),(729,990910679237263456),(731,121510330073116),(735,9298154428528259072097),(737,968384433085554790),(738,18776643636008598421347891852605587462),(741,1576312102422495262),(742,990909029500002437),(746,62129655382063),(751,120960775880800),(752,120960239009888),(754,32439284391971),(759,70124191552760394246045740),(772,30830265051100523125858338),(775,97318121750572),(777,94019519832167),(778,1139532214645030940),(779,8449433037409784758374),(780,7933005282983690838118),(782,1071982616738316390),(787,1031433178601300070),(789,1071984266005733478),(796,53328260309014),(804,2292167331389244811841292552388614),(809,68726658211932),(814,2535581007851886594623714654994436),(815,954868686333870134),(817,105565599539264),(818,4353868501140803870751),(819,968391031363125350),(821,917544),(822,454911396825079833),(824,76170222598873492486791208),(830,1648378493627318318),(833,16040444007),(846,16980254925),(873,68726725288027),(893,14499438098204019703812),(897,1806001730732261442),(904,3350793),(905,3350797),(906,1751925545827958790),(907,1765436344710070278),(908,3187015),(911,1841997538375368710),(916,3350807),(919,59380406452265),(925,3350817),(929,3350823),(942,50583374045252),(944,3187055),(946,3252551),(947,2875719),(950,50583239426073),(955,1837526928123854914),(960,1769972933713297474),(969,756693807639068712),(980,116560715817044),(982,954852191243370580),(983,864780198695960640),(1000,66498742336049359281397801),(1002,3726679198787327787014),(1004,309519165554800374553581355014),(1028,729666712316706840),(1030,19042278908019373257129990),(1031,138553096503420),(1036,53332153114653),(1047,1134996176338190460),(1067,164713615153442403996075804781166853144580),(1082,207996898847158477818741964804),(1101,119860459126838),(1106,508962288934920237),(1123,12483231802),(1127,119860996178004),(1129,163424709612943488351884935172),(1133,1360506087170883773663677692306069638336266244),(1146,4161200150),(1150,130298906443817),(1153,1026913082406707240),(1160,62870636635070970534658181),(1161,1783483732595408962),(1164,981896881436475563),(1165,5030612043918997430657956332109960),(1172,2150158272886626212480041504374800),(1174,118781131196211020866011172),(1183,19345137664821423367127046),(1185,163424709428498568361369796612),(1186,106114751733918),(1187,15053020599040051159106),(1192,262473817026188621641226010630),(1199,158471136067117589551607054342),(1205,138552693702740),(1209,4353854987593880887321),(1210,12483272824),(1216,119860458881048),(1217,64380908375745644525223960),(1227,508963389318815791),(1228,391858252256043033),(1233,262470491963644302907209203716),(1234,454916894383251476),(1236,14647012050793696116740),(1238,158470228893074475671022075910),(1243,3763523139640452431888),(1244,2048763558447101491265794411118596),(1247,14610330273066020192322),(1256,119861063262405),(1258,2292179711394543328832672076382214),(1259,66498041319215767084171292),(1264,869297543762411673),(1267,436895897662758932),(1268,5704810515),(1271,47834460618772),(1272,563012082607030308),(1276,828762948092846230),(1280,4161200166),(1285,56631627382820),(1286,3691282452),(1288,8412580045369423429668),(1290,7416415369282788204646),(1291,88521357598816),(1292,55531041865733),(1298,70125113921492577663877265),(1300,12819030071),(1301,62125427204134),(1319,106114550341728),(1323,1787965339372404740),(1325,359033743667864827568477904900),(1334,531476438915391510),(1336,62129789599789),(1341,14499555219832951709702),(1342,59380540940324),(1347,990909026748538976),(1348,725141668923932745),(1354,106115422937242),(1357,64874877435911),(1361,508960089106333704),(1362,328785314464317460),(1363,531457195314110505),(1371,328785314934104084),(1375,454911396825079828),(1387,508960090381426720),(1388,508960089106317320),(1389,50583374045204),(1394,563012082607071317),(1399,391847256133091353),(1401,50583239426068),(1402,55529028526100),(1403,30239321391109),(1406,117659959255191),(1417,436889300727308305),(1422,55528558764040),(1429,531478088451285062),(1430,508966138030661649),(1435,391843405828882440),(1438,3252549),(1441,14351864145614343290884),(1445,9150427335406491336856),(1448,508966138030923824),(1450,531472590490353686),(1452,102265856696360),(1453,62870636635070971071570060),(1455,65288746528717261757423752),(1456,752184158818066482),(1460,4169401049959085973529),(1474,454910297178931221),(1485,2292174757820739162940200003551238),(1487,4169419070954866581540),(1488,50583239802905),(1497,74960522079071361198981272),(1504,328789163828871193),(1505,102266796220470),(1507,138555109671032),(1509,508960089911697440),(1519,508962288599408688),(1520,16979460180),(1523,7010586928184062844936),(1528,53332421550100),(1529,62129588445220),(1530,954848343355465860),(1532,136352394838070),(1533,119860459012136),(1536,14610379787920023584796),(1544,9335119974268372779052),(1547,64684615462110250754637849),(1556,328785315336847385),(1560,59380406231060),(1566,6174711875),(1569,12483739699),(1571,688330328327437770552456183826),(1572,454889953395154949),(1577,436879402505281544),(1584,55528088870931),(1586,531457195313979417),(1589,61026049794084),(1591,4501537034272000925731),(1592,53332488216599),(1598,486444291267928132),(1601,14499438109751106387972),(1604,16913006621),(1606,454910296172339225),(1615,119860459159610),(1617,563009333223923732),(1619,454910295299923993),(1620,50583374045213),(1624,508967237542551600),(1626,563012082741321769),(1632,7248584771),(1633,508960090515644448),(1636,68726725304412),(1644,130307430383661),(1647,563009333827960900),(1651,436871705521209361),(1652,3209981194294838632456),(1664,15301369892),(1665,62129654865929),(1672,828762947891437715),(1675,3726467505962992566307),(1688,138551351246872),(1697,62129320009773),(1711,3691298838),(1724,463893304023736328),(1737,50583239335955),(1741,563012082606833700),(1743,76167935004421930546028585),(1750,138551351377960),(1754,59380406591561),(1763,138551351492662),(1770,83022322073625),(1773,46732599918617),(1779,16913006778),(1792,1139547059998621724),(1794,2251609940123707495251472887627780),(1800,563009333827960868),(1817,76170739305850545184776217),(1824,1139532215987372060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2400c81a911b1 0x22440e683450722 0x234200cc8af0402 0x8041c980190332) (w 0x5e432b83bb115e 0x27c0a888e1100a 0x661e580710022 0xffc273828702d1)) (q (w 0x7741978569007e 0xf8c2ef85e10326 0x30442c1821703f6 0xfe1c782130dd2) (w 0xee405882c107c5 0x27c6548585141a 0x6447280ff0022 0x27c01f80b900b3))) (q (q (w 0x1d2038c01911ca 0x1d61c08211014e 0x1e403a8a1716bd 0x14a421b88d10ad2) (w 0x1c444881ef0a1e 0x27c149803f01fe 0x6447280030022 0x28940ec83fe807f)) (q (w 0xcbc339860f015a 0xf8c0c981dd02e2 0x85c468823703f6 0x30440f485210b06) (w 0xc1c786e90c96 0x28a42a0407181fa 0x2364468854f07c6 0x197c1a280590092)))) (q (q (q (w 0x20140388263011a 0x23343e48089007e 0x2394008809f010e 0x6447286b50032) (w 0x4da01fc3c90033 0x21c00c8011049a 0xfc47283c7013e 0x64202cc0890032)) (q (w 0x16400c83c70426 0x84c16d829080e3 0x14fc1e3855f02fa 0x1c402c801911b2) (w 0x24406485b280eb 0x5d42238afd0372 0x84c06c82910b9a 0xf1c03c855f02fa))) (q (q (w 0x6403880750a5e 0xf8a038c059013e 0x1c407380a502c6 0x16604f80590abe) (w 0xfe35a803f11c9 0x21c32d824d02d9 0x6404f80110112 0x6601f8059100a)) (q (w 0x2b4042850916b5 0x84c04182ff0c1e 0x660058018807f 0x6402cc4f912e9) (w 0x64162898d00e3 0x1d402c881e80eb 0x5ec45440758032 0x329c4ab4083858a))))) (q (q (q (q (w 0x1d4008807110d2 0x263416188aa80eb 0x6403a80710123 0x6410c819680e3) (w 0x6410c8a8680eb 0xbe40d2409f82fa 0x86403a809f072a 0x1c402180758032)) (q (w 0xbd408740718032 0x641e483530716 0xf24038409f80e2 0x24942b38398814b) (w 0x27c05288691c66 0x1c400480190432 0x2400c8219032e 0x10c425400980e2))) (q (q (w 0x21a457a801080e3 0x22aa04fc00901fe 0x255c04f80a58086 0x27e00480190796) (w 0xc1a053ca4f0839 0x27a05cc01909f2 0x2e4004409f8d62 0x25aa004c09f131a)) (q (w 0x5240c284570356 0xea04fc219080e 0x27c20e803b8626 0x80a04fc2190cae) (w 0x2e604284e702de 0x115c21083950042 0x1b1c0c282c702ee 0x275a073c21906be)))) (q (q (q (w 0x39c20e80210776 0x1082010c219013e 0xb1c0bb84570172 0x4204fc219030a) (w 0xd7c03a80090042 0x5240ca40218032 0x4de008801901cf 0x87c20e833d0639)) (q (w 0x1b1c0ca8281072a 0x64008813706be 0x27a010c0090042 0x4de00c83e30986) (w 0xc62af80310bbd 0x39c1f1415192ae 0x841a9813701cf 0xf24010c0190022))) (q (q (w 0x3dc1658150826f 0x6410f865b0986 0x255a07bc9890022 0x3dc48587f30052) (w 0x44010831f06a6 0x87c018813710d2 0x262409b83530032 0x51c5e14021826e)) (q (w 0x15a410140298292 0x227432b813f071a 0xdf419a8075114e 0x101c0148281083a) (w 0x6410f80090022 0xc0c1ef40298796 0x1072018c3131036 0xc41e580758432)))))) (q (q (q (q (q (w 0x440148801028e 0x4c2014c0210032 0xa41a988ab043e 0x2941e480210032) (w 0x2eca010c0190042 0xb1c22b82210d8e 0x840a58019030a 0xec03a40298012)) (q (w 0xcbc05340318032 0x19cc34784c70626 0xd8a052c65707be 0xa401880a509f2) (w 0xa600886570032 0x1d40ca840d014d 0x195c01481470076 0x8c2014c0110032))) (q (q (w 0x2a9c2518c49120a 0xc2c462834d18ca 0x5241e784070d7e 0x6445382c7015e) (w 0xbfc52740318022 0xc41f140a5883a 0x2400c80290086 0x5245ac40298042)) (q (w 0xefc42640318032 0x195c01d8075014a 0x19ac00c80110062 0x255a014c3c90052) (w 0x3ec018c117038a 0x259411883670496 0x2324057834d15de 0x242c1e78149058e)))) (q (q (q (w 0x6445583e30d7e 0x2401488690022 0x2600c80430042 0x8842ae83870555) (w 0x1064106850a8043 0x13bc10340298836 0xa9433782e88077 0x2142f080d703da)) (q (w 0x21c32b803b014b 0x96c11089450022 0x640048185058e 0xefc058403b8792) (w 0xec00c81490022 0x8425b403b87c6 0x1ac44ab8147058e 0xe241198323124a))) (q (q (w 0x87c25b4021931a 0x24941c48339083e 0x255c17088a50646 0x8cc19189250d62) (w 0x86010898d0712 0x24941b380490061 0x2bbc4b280a50a12 0x1afc48587f3010e)) (q (w 0xe1c40f80110042 0xf3c01d8009068a 0x642098415058e 0xc61db88c88043) (w 0x52401882630041 0x1d2010c03b0032 0x841f140a58672 0x22010c03b1156))))) (q (q (q (q (w 0xf8c010801904be 0x27a004c0190086 0xe3c3568395076e 0x231a010c149118e) (w 0x2401081490772 0xe3c05c40218032 0xb1c0a48011032a 0x64004841502ee)) (q (w 0x178434e8cd88077 0x440ca838f044e 0xec04fc4150292 0xe3a01dc0190012) (w 0xec1ca40a7832a 0x10c1f180210d8e 0x52405340218032 0x2fd4273403b87c6))) (q (q (w 0x4c0ca80a7857e 0x105401d85e10192 0x5240c282c702ee 0xe1c00886b507c6) (w 0x27c00480190042 0x861f180190012 0x354131838f0bc1 0xb1c11080210842)) (q (w 0x2600c80090292 0x64004802907bd 0xf2c47240098042 0xcfc00580198072) (w 0xa60e083848043 0x337a01dc23f0c91 0x1b4c2ee865305a6 0x1745f38c28813f)))) (q (q (q (w 0x199401b88e08163 0x60c62383cd04da 0x26a42f587230ea2 0x8f42ff8453001a) (w 0x1f5405b8003119a 0x2e14292843d068a 0x224457a80f31372 0xe442b987c90492)) (q (w 0x2e6014837e816f 0x2e4457813b0865 0x17dc35586410c2a 0x3ac1a28003119a) (w 0x3cc4dc8b850a4a 0x1f24124889115ea 0x201436e80b70ae6 0x2cac2a288d8816f))) (q (q (w 0x29ec4d1876308ce 0x10f429185eb01e6 0x8f430185ff1862 0x234400188cd14fa) (w 0x15cc3e482490faa 0x356638812a8193 0x85406bc6150171 0x3545aa40f7866e)) (q (w 0xd7c468854511b2 0x1d9423387770e52 0x1f5421e86d91226 0x10cc1cf8d1704d6) (w 0x26e429285f70d56 0x3cc46688050192 0xd1c1ae8b850576 0x1f2412485730006))))))) (q (q (q (q (q (q (w 0x32407b88ae8193 0x441d28805016e 0x238205bc0210012 0x32646687c901ca) (w 0x32432586150dd1 0x15cc4488af501e6 0x41c1db88af011a 0x2400880b70afe)) (q (w 0x1654579408d8042 0x2412483a501fe 0x23604680210022 0x23205bc4e909e1) (w 0x1041d2408d8016 0x2fcc2c8809a8083 0x26e124876d01fa 0x222064c0d30a19))) (q (q (w 0x2343e488cd0136 0x8435a80110012 0xb9c04680210082 0x10607e81f08043) (w 0xe8a046c3b517f5 0x6c45fd40218042 0x2b9404340d389b2 0x13dc10340d591ca)) (q (w 0x11e466484ec81f7 0xcec04285850976 0xa41c280b901be 0x36432b83bb115e) (w 0x22447283cb100a 0x4205cc08701aa 0x84044808715ca 0x195c07d40d58012)))) (q (q (q (w 0x1a5a07dc0090022 0x13d40fc81eb05aa 0x194c01780a3013e 0x195c3698cdf1c22) (w 0x19cc0e180be805f 0x99412283df03ee 0xa4c5778327079e 0x5c415c83910f92)) (q (w 0x19d413b409f9122 0x17a42fe80a30da2 0xd140e6819f013e 0x5e446688910726) (w 0x195c36983cb0296 0x146c017859711a2 0x1202017c2930f92 0xe1434181d90676))) (q (q (w 0x9cc20682450ce6 0x3ec468802f09d2 0x35400183cb1bce 0x4447280210172) (w 0xd84258402f8012 0x374290409f831e 0x8401780868173 0xcc1c2402f8016)) (q (w 0xcdc41781050052 0x26fc385826e8053 0x2b6411f84291686 0x10dc3ea89e90142) (w 0x127c06481748067 0x236a064c557080a 0x32446c850f04a2 0x357c1b28117073a))))) (q (q (q (q (w 0x1f2405982ad04ca 0x5c403c83451432 0x2ce14980971796 0x2e6c03f80650181) (w 0x179438987110e3e 0x49c15d81830eee 0x155c46c850f04a2 0xcc468811702ea)) (q (w 0x1f2446683451432 0xe4440280971796 0x1fe2ab816680cb 0x143c5aa8c6f0c11) (w 0xf5c1ce807f11b2 0x75403283671abe 0x1e4189860f0386 0xd1450c803311a2))) (q (q (w 0xa4c3e488cd012e 0x17945cd4065900a 0x19942ee82510306 0x3a407989b911b2) (w 0x8dc12c8a0d17e6 0x23445e580650166 0x25c1a28a190066 0x1f244668391100a)) (q (w 0x19640c140658526 0x2ec15d8c6f0d2e 0x26b4287812709fa 0x71c1eb839d11b2) (w 0xa8c6af83650aae 0x286401988d104ca 0xe444028097068a 0x78c14987c9119a)))) (q (q (q (w 0x24b405d81a28167 0x179436c89ad1736 0x1994117818318de 0x3a407989b911b2) (w 0x9645068bf3170a 0x286401988d1046e 0xe444028097068a 0x30614987c9119a)) (q (w 0x1e7c2308b2b0f01 0x19cc33e865900de 0x26b427e86950d2e 0x1a542e9885680df) (w 0xaec03782790bca 0x70c03f88d90a1e 0x30415683130c1e 0x1e403281e30166))) (q (q (w 0x286401988d102e2 0x23341c88097068a 0x3dc45782930f92 0x173c34a4065900a) (w 0x19cc189885715b6 0x97431585ef11b2 0x1940758215044a 0xcc468817100f2)) (q (w 0xe4440283451432 0x19614987c9119a 0x3fc29580b511b1 0x234403285951032) (w 0x20141a28a190066 0x19614987c9119a 0xd9c0918b9b02c1 0x1b641ce83551346)))))) (q (q (q (q (q (w 0x265c09282bb0d56 0xd92037cbcb0bd2 0x8fc13a822d0736 0x49203fc5e9068a) (w 0x1aac27e80bb17be 0x45c1b3839d101a 0x155c03781e302ea 0x201446687c911b2)) (q (w 0x1be2f4899711a2 0x268c219835b1349 0xe741b381270167 0x143c15d86ab0db2) (w 0x23343e4807f00de 0x22bc2f483451432 0xcc468807901ae 0x233404b83451432))) (q (q (w 0x19440282930f92 0x7440a0871680df 0x38409189d5024e 0x1e041d085fb0f1a) (w 0x1aac29487031346 0xcdc09288af0576 0x28345f889a5044a 0xcc03780eb042a)) (q (w 0x1f2446683451432 0x25c03285e9132e 0x2832037c293100a 0x3fc293852b0076) (w 0x1f24032806f0b2a 0x404019403b919a 0x94c50a4065957e 0x1be1c082871a22)))) (q (q (q (w 0x2b2059c6d90165 0x5cc19981c103aa 0x3841ae8117046e 0x6d205ac38101e6) (w 0x10c468887af0116 0x8fc1168a1104ca 0xe8405a80b3044a 0xe0446687c9073e)) (q (w 0x25c2f486ab0576 0xd1c0088a190526 0x85406889f8812f 0x29b204bc0970702) (w 0x282a059cc710b92 0x22ba05ac43f049e 0x1e403780f7012e 0x143c40c806511a2))) (q (q (w 0x201401d889103de 0x1f2401780210526 0xee0048011119a 0x9fa032c0fd06dd) (w 0xe141d58c11013e 0x1be19b84e9016e 0x173c2e485d51251 0x143c56d812d0576)) (q (w 0xdb446885c311b2 0x67c2d68049047e 0x1bc45783471bb6 0x26945f880030296) (w 0x2334032889101fa 0x119204bc2930f92 0x1d8c0708115023a 0x1e044d183a10e86))))) (q (q (q (q (w 0x2e8415d86ab128e 0x376c024823f024a 0x2d403788af068e 0xc0a580970bd2) (w 0x224407e89a517e2 0xa4c3e488cd00ca 0x10fc11f812e8093 0x279c3b68d9318e2)) (q (w 0x1242ca88190c72 0x1f2414980fd00ca 0x16142ee4049919a 0x84024803a80df) (w 0xe940088009005e 0xbe0108087005e 0x75401dc18d0375 0xbe005802e8093))) (q (q (w 0x28463e859100f5 0x13fc017407b886e 0x27e1e0802e812f 0x3cc0c140a18722) (w 0x122402740b5941a 0x22441c082870562 0x17b430c88d9016a 0x5c4218843d087e)) (q (w 0x350c0668bf30bfe 0x196c5cf88d100f2 0x284004808911c2 0x93401088cd0f92) (w 0x86008802f013e 0xbc010851b020d 0xdd40084021812e 0x27c4028097005e)))) (q (q (q (w 0x6740cd40218042 0xbe0df83870836 0x19aa04bc021078e 0x1174434409f9a86) (w 0x93453e8661059a 0x2840498be08143 0x25c008811f114e 0x446a18021037e)) (q (w 0x19cc26f4093878e 0x2866a18324812f 0x2ee01084f9021d 0x206a04fc09f0021) (w 0x24e0088d430126 0x440498041020d 0x42438b4093813e 0x24c050409f927e))) (q (q (w 0x72416340938022 0x106a050c4190842 0x82060c2c703a6 0x57426f40c985ba) (w 0xedc068c84d0292 0x139a06ac66b0cb6 0x44c00f80c70362 0x42c20e84350682)) (q (w 0x23140a484df0192 0x3540f880eb076e 0x254c00880210126 0x3404072401f8d6a) (w 0x11ec0038a1901e6 0x9541af8345141a 0xbc06a801f0cb6 0x934004814b037e)))))))) (q (q (q (q (q (q (q (w 0x7e01080930022 0x32440984af0889 0x200c0b88801016a 0x202c3fe83710f62) (w 0x36d40168ddb087a 0x2fcc1db8521020e 0x17fc2f686a7019a 0x24c335865b0012)) (q (w 0x254a05ac011049a 0x392064c81b0082 0x2a6c01680f30082 0x3340f2852108f6) (w 0x2d4064865b04aa 0x2435a801f05fa 0x24c008824d0006 0x232200fc3c70176))) (q (q (w 0xf2415b886913c2 0x10601081bf003e 0x234c3a0827b1abd 0x3b42f681cd001a) (w 0x67c2ff82351156 0xb6446480bd0a42 0x242c434881f056e 0x19ac1e4865b0fe6)) (q (w 0x93404980210012 0x36020801f0022 0x11ec08080f301c9 0x262432d8255141a) (w 0x242c3f9824d0296 0x26c23d40418792 0x10440f898904aa 0x341e487f31216)))) (q (q (q (w 0x7c00880930012 0x74c188400d878e 0xb140178866803f 0xce41c480a08083) (w 0x33a049c869131a 0x27bc218807708c2 0x15d40a289630ae2 0x30c70086e9076a)) (q (w 0x6c29a881d12aa 0x1de356886702e2 0x380437481a10ae9 0x248c2bb866d12c6) (w 0x6c4aa881d00ee 0x24c02082170d5a 0x8400680090022 0x139c0758af48037))) (q (q (w 0x6fc1f182c7010a 0x341628e010106 0x2fe2020c0210022 0x104356853515ea) (w 0x367a020c0210022 0x26344ab8091058a 0x84008801b0082 0xaec24c401b801a)) (q (w 0xdac28780af0b22 0x21341f1885d058e 0x2340e681130656 0xcc0df86e90c96) (w 0x82442583451432 0x1ee4428814b0cd6 0xc10b80d3005e 0x24008802f10b6))))) (q (q (q (q (w 0x13b2017c021001a 0xf8c18482c7010a 0xce19c85e903f6 0x1ff4335806500e1) (w 0xcc42887b910b6 0xbc010800d0022 0x4a447a40338012 0xf8c33983cf017e)) (q (w 0x51440981cd03f6 0x1ec44c0807b1016 0xed4325866b080e 0x1c03240418dd2) (w 0x3304335804100e3 0x99a020c6e90c96 0x143c0968adb0576 0x93c11f8145113e))) (q (q (w 0x269444b888f1886 0x7a41b681130a42 0x20043e0889b01fa 0x192c1da8cc10082) (w 0x10633580030dd2 0x136433580711301 0x1042c28c3d0362 0x13640d8889b0086)) (q (w 0x2fa020c0430082 0x44c45d8c65040a 0x192c1da81cd119e 0x39043ed84070dd2) (w 0xc0208811113a 0xbc019866b0086 0x8400680090022 0x115c042815a805f)))) (q (q (q (w 0x840a48185058e 0xb7c1b94033801a 0x10637484e7010a 0x10426c86e70065) (w 0x3ac1f18021001a 0x6fc008829303e2 0x390402040718042 0x1c444e8af501d6)) (q (w 0x3400881bf0412 0x115a020c02f0042 0x1c6050833d0182 0x10403880430729) (w 0x34010802f0526 0xce40cd402f8d8e 0x23d405780628083 0x18e1e782c71402))) (q (q (w 0x3cc4dc807787c6 0x5ec4558af50ae6 0x1fcc02088690492 0x296c163407b9216) (w 0x1943354083879e 0xce4050837b1156 0x255c48587f310d2 0x295c6004065903e)) (q (w 0x32346ed843f068e 0x1ec40f80650492 0x255c48587f3080e 0x10ac25c831480cb) (w 0x2804039826507c2 0x118c45583cf058e 0x3e0df800f070e 0x4400d802f00c9)))))) (q (q (q (q (q (w 0x6e00680210012 0x6c00880e70041 0x115a017c0f50037 0x10742db880f0076) (w 0xee06c81bf01be 0x169401688fd0065 0x9a406d84e70206 0xb1c50088f5010a)) (q (w 0x22ac506803b079e 0x242c3f9851b02f6 0x21a412481bf0296 0x8400680d90082) (w 0xce008801b0d6a 0x1fc32c80ed10e9 0xc53e8a0b141a 0x26fa01dc345033e))) (q (q (w 0x26a41a784fd0706 0xd6c0a9811b11a6 0x1961a2819f047e 0x1fc07681f512a1) (w 0x282c5068bf30076 0xbfc464898900ca 0x74c0e480ad05d6 0x67c04181a503c6)) (q (w 0xc48587f30a36 0x22ac1a2881f0d8e 0xee19c80a106f6 0x3ac0a6806f09cd) (w 0x234c32581cc80cb 0x283411b823f05d2 0x199c49284f700ca 0x23d40578085022e)))) (q (q (q (w 0xf3c0a482c7043a 0x67c363890b034a 0x19640f88ab068a 0x74c0e484150365) (w 0xdec01d898900ca 0xcc00480110142 0x1ad44348339005e 0xee010800d0036)) (q (w 0x2c740e18aa700ad 0x13e418984571192 0xe54001890b0142 0x1b1c1af8af505a2) (w 0x15e40f8c610526 0xde446486131695 0x53c6bc4065868e 0x1940cf835d10ea))) (q (q (w 0x92414987f3022e 0x21d2032c81f18c2 0xd740aa834900a6 0xbc4343813c80a7) (w 0x1d8414d860d1a2e 0x110443a875904d6 0x19402980f906b2 0x17a463086c70fe6)) (q (w 0x29f40018a0b098a 0x2c2029c249103e 0x2f04189841d03c6 0x51c28d831900a6) (w 0x1aa029c81f0492 0xd1c46483850392 0x15c02988aa80cb 0xa74132837880a7))))) (q (q (q (q (w 0x1372035c117029e 0x15e44e8880f011e 0x1a3c277864b137e 0x242c18b8c6b0d2a) (w 0xc4c198406f8b6e 0x9f438b829b0386 0x1bec4d4873f00de 0x86a037c90b0fe6)) (q (w 0x152c38c896508ce 0x28c220852d0eb2 0x8f430086590862 0x2fcc085806f0bda) (w 0x24940358ce71312 0x51c2db80eb0a36 0xcb420e406b9156 0x51c0358bc10626))) (q (q (w 0x67c1ae80531156 0x318402b88ab00ca 0xcc40f803b0492 0xc00680210012) (w 0xbc008801b0d6a 0x6e010801101ce 0xbe05081bf0569 0xbc05083390ff9)) (q (w 0x24572866a805f 0x342019c0110036 0x6fc33589030776 0xee00d8021070e) (w 0x17a029c3bb1305 0x260202bc1d30392 0x15c06f805f8226 0x204402983bb1006)))) (q (q (q (w 0x8400680330076 0x15c20b40338036 0xcc017403b8292 0x6c1e5800d0042) (w 0x6c02c8020805f 0xeec27c88c48067 0x1a32029c01b0042 0x2d4427b83170cfa)) (q (w 0x1e7c59e802d0882 0x1a9c3c0891306ba 0x34042ff86d30b2e 0x366c4f88cb517e6) (w 0x9240298ae50cae 0x4400d802f0012 0x14e08880de805f 0x1963dc837b000d))) (q (q (w 0x1ae19e83851189 0x1be03581470839 0xeec03780571189 0x52c3358293072a) (w 0x234c04f406f8d8e 0x340c036815680e7 0x2fc03981f909fa 0x1b41ad82a680db)) (q (w 0x7340cf80b9047e 0x33041dd888f1886 0x1ce00186570da6 0x84203801b070a) (w 0x1ee00680110012 0x1b4c29080f90171 0x24440db407f8cae 0x19bc26b84cd037a))))))) (q (q (q (q (q (q (w 0xcdc03d808505d2 0x101c1ca833900e6 0x8dc363814b0dba 0x34037806500fe) (w 0x6c01780330042 0x1e4a03dc0110012 0x2dc0c78bfb00a6 0x213442d8337152a)) (q (w 0x2b941dd807b06f6 0x34017803300de 0x2400d80110042 0x1ee0d383ac80a7) (w 0xe54039857b0506 0x1fc11b86c70296 0xdec02b884c8107 0x72420a80ad0106))) (q (q (w 0x101c032805303a6 0xbc019806f0776 0x6c0088021001a 0x11461440538012) (w 0x1fc07c85970146 0x1cbc61889f117e6 0x2b9436980530492 0x34010806f0cae)) (q (w 0x6c01780330022 0xd1403640338012 0x1a3c42581c304f2 0x101c189833908ae) (w 0x8fc01d80070006 0x1c039807f049e 0x195c66083bb080e 0x375419940458cd6)))) (q (q (q (w 0x72411b80ad06ee 0xa5c03f81e303a6 0x14e1dd884d0f8a 0x2a541c281c905dd) (w 0x19ac022814700a6 0x1ac01d40458296 0x2da4051403b918a 0x1b4c2cb80470002)) (q (w 0x27c46cd8bf300fe 0x1a41dd803b0cae 0x2401980450492 0x4400d800d0042) (w 0x600d83cb005e 0x2605682830759 0x46468182b302b1 0x63c3d6400d839a))) (q (q (w 0x4627381bb0116 0xd7200dc22908ad 0xb92010c34b01e6 0x12d4056828300f6) (w 0xbe0e981c908ae 0x2019c5f50001 0xc5c14f403b8d6e 0x1e2c0b0404584da)) (q (w 0x11a44db876503f2 0x14e3578000808f 0x202bc6b30001 0xef400040658c0a) (w 0x1ae019844280d3 0x2036c4510001 0x13cc000406f87a6 0x1ee237800080e7))))) (q (q (q (q (w 0x203fc28d0001 0x133c00040838152 0x2463138000811b 0x2049c61d0001) (w 0x185c000409b84c2 0x28612b8000813f 0x2051c033030d 0x11c400040a98532)) (q (w 0x2c609a8000815f 0x205ac5150001 0xcc013400180ce 0xce1e288e2804f) (w 0xd42033c4f91191 0x1a440740b98086 0x2f614280928177 0x2205fc03505d1))) (q (q (w 0x940e481d3096a 0x4fc3d440098326 0xce405f80ae804b 0x11f205fc03b016a) (w 0x30627b8ad909c2 0x1eb416481490039 0x97403d806d060a 0xec05780bf05c6)) (q (w 0x162a00ec0b50672 0x22ea036c07b16c2 0x13dc1dd868d012e 0x74325806d122e) (w 0xf2404383450076 0x192c4af8692803b 0x25cc05781f90ba6 0x121c3398ce902ae)))) (q (q (q (w 0x2340bf805108c2 0xda413282f700de 0x20440438aef03b6 0x1f6c14984070162) (w 0x14619c803b1296 0x12c3258477010d 0x14448b846d017e 0x741e4809b0076)) (q (w 0xec4ab83450006 0xf2c00f8328803b 0x122c1978027003f 0x14604d829308e6) (w 0x6fc07e8ad71015 0x164c1948ca303c6 0x1a5c153895e80db 0x13dc07e836d039a))) (q (q (w 0x1b40078027103e 0x75a036c293080e 0x9c56b84f7039a 0x21c03683cb0b2a) (w 0x1c02880bf0c96 0x376a028c293080e 0x83a036c345059e 0x52420b89450272)) (q (w 0x207c01881bf070e 0x73c0c0406d80da 0x24c132836506d2 0x73411a868d0ce6) (w 0x9c27b806d068a 0x1c1e380870792 0x1441498003080e 0x1b619780bc80a3)))))) (q (q (q (q (q (w 0x20640078121103d 0x3e036801f12ca 0x29c2013c293004d 0x12c339808709ee) (w 0xf24013847308da 0x74028809b001e 0x22ac1e4801e801f 0xec036800f113a)) (q (w 0x320c17d8364801f 0x9b418b87351962 0x2c4c02a814303fe 0x2540ff401d9546) (w 0x1dac3b2873b006e 0x25aa00fc01d08d2 0xde01d807f066e 0x266413885171285))) (q (q (w 0x994026846112e6 0xb440ed832719ce 0xec4a588f3068a 0x13602480ac8097) (w 0xb1c1ef832f119e 0xec273808f010a 0xcdc45d4051837e 0x14408283bb0f5a)) (q (w 0x1460df803b00b6 0x63c2df80730f59 0x52419b83ab0b02 0x12c4088051004a) (w 0xf2c1e48407006e 0xc041803b10b6 0x1140234025801e 0x13dc02e8b6918a6)))) (q (q (q (w 0x4619b8010806f 0x1eb2022c03b12d5 0x11419b8011020a 0xf2c1e4858500b6) (w 0x193c37240118076 0x175c0e5801f0da2 0x20440df801115ae 0x23cc1e58407006e)) (q (w 0xec4a984f70fb6 0x2cdc6738132808b 0x1740ed832719d2 0x14bc479834505a2) (w 0x32c418b85c4808f 0x38c0a483df0ce6 0x441dd8ad71176 0x1140238811037e))) (q (q (w 0x254c1e58025122e 0xc20387db10b6 0x2a2008c03b001e 0x275c0d5802f0012) (w 0x26203813f118a 0x6fc012c01b0355 0xcdc03f8671005f 0x101c09f884d0292)) (q (w 0x2024039805e808b 0x11e40183370602 0x6c0478049193d 0x6fc0d584e708ae) (w 0x40407e8063008e 0x20c02287d901d6 0x241448407027e 0x164c1dd80070792))))) (q (q (q (q (w 0x78c01240458796 0x213442a814915ae 0x96203813f0b26 0x2b5c2eb81cb003d) (w 0xbc45a404789ee 0x126203813f1016 0x22c03e81751005 0x15bc063801b15fa)) (q (w 0x14bc0d581bb09ce 0x12456b804703c6 0x3ac08080fd00c6 0x11405580250fb2) (w 0x30f41dd83c90012 0x4fc1e580070512 0xc20380110b26 0x357a004c03b001e))) (q (q (w 0x4603d8265057a 0x6fc0a4801b0051 0xcbc026880e8037 0x23c04282c707be) (w 0x1c52012c1bf09ce 0x1d64138864b165a 0x10c4035885700ca 0x27bc11b82470476)) (q (w 0x2a9c01280eb141a 0x164402d801b1192 0x6fc04184730b0a 0x26244b2810d103e) (w 0x242c3f9803b12ae 0x16fc039882e8053 0xcdc1d58581031e 0x5c0f08080808b)))) (q (q (q (w 0x12c40c48456802f 0x2ec2df82e500e6 0xb2400b8581035e 0xc342308b55022e) (w 0x2cb200bc03b12ae 0x114c03287170c96 0xcbc00b82250142 0x1144648aa707be)) (q (w 0xb40758063004a 0x1d7456d80b30862 0x20c0df80290512 0x444b2810d103e) (w 0x21a401d89571312 0x259440c890b0fe6 0x4601d89570022 0x1c2c33981ad00c1))) (q (q (w 0x9940808b43009e 0x28346ed844b0472 0x90418f8a2b0042 0x11cc04189890022) (w 0xec4ab83450006 0x46434890b0fe6 0x9c41ec802b1985 0x2cb404c868c802f)) (q (w 0x18fc32086aa804b 0x1474012c0250146 0x232455380170182 0x207c0df805b0036) (w 0x242c3f98345006e 0x161c2c2898909ee 0xa601d89570b22 0x232455380170049))))))))) (q (q (q (q (q (w 0x207c0df805b0036 0x1644014850f021a 0x1fcc1a285850b0e 0x13dc01d89571216) (w 0x1d9c2e540179312 0x7c00e84ab08d2 0x40403b401b806e 0x175c138801b15b6)) (q (w 0x101c00b828915ae 0xec4ab890b0fe6 0x2b5a00bc98909ee 0x165418d82d703ce) (w 0x262427b80171032 0x5e01d89570fe6 0x8e413686511c09 0xc7c51580e514e2))) (q (q (w 0x376c080898909ee 0x5c1208021141a 0x242c4348011124a 0xd1400489570fe6) (w 0x26007803b0006 0x3f40a4802f1001 0x229c1dd87d9111e 0x212c09f83c90796)) (q (w 0x22743e088931156 0x101c01d800f0012 0x32c48d400980ae 0xe1419d81ab0382) (w 0x2d41e583bb115e 0x239400c83c90136 0x2401d80050112 0x263402c800980ae)))) (q (q (q (w 0x244c680330012 0x8ac163400980ae 0x9c1e48339014a 0x24036803d08e6) (w 0x34c40118198801f 0xfa008c4ff0076 0x3c6f3801109fe 0xb7c057400f8012)) (q (w 0x183c0c581bd006a 0x29a008c03b0356 0x90c009891903be 0x6141638069010a) (w 0xce405a81a5017e 0x13e4036803d0076 0xf2401840138012 0x13e40078013002f))) (q (q (w 0x4c00b80408027 0x117c008401389f2 0x2c00bc03b0112 0xa3c6f3806d007a) (w 0x24007801309fe 0x4e0808af6801f 0x177a00cc16f0415 0x4fc467401b8432)) (q (w 0x760ef81ed0986 0x6c2f085690031 0xec0388395003a 0x660048219080e) (w 0x42c27380c70681 0x52403a84c301d6 0x90415b88c9141a 0x641e488ab10d2))))) (q (q (q (q (w 0x6600780090432 0xf14698810d11b1 0x31200dc08905fa 0x84c005801d88be) (w 0x20c01d81f30036 0xa3c6d680071b8e 0x5ac077865c8037 0x3f402e8165001a)) (q (w 0x3c4402400d8026 0x233422f88d1001a 0x371c005803b0112 0xa3c17380071b5a) (w 0x2400780190036 0xee403388e4800f 0x15c00383cb0786 0x1c4c68059000f))) (q (q (w 0x1e02b8007178e 0xcbc14540098086 0xa1c03d8c16801b 0x1c0028039100a) (w 0x2401d80890936 0xde40af8222801f 0x2d541e48117016a 0x24404e846103fa)) (q (w 0x340018089050e 0x1ff2001c03b0106 0x1cc00a4013891a 0xd0c06380a7016e) (w 0x3422f81ab0fa2 0x22424d80130792 0xf4001800b0076 0x1c041800d001e)))) (q (q (q (w 0xe01d80090936 0x379c0088a8905cd 0x164c01c845f0792 0x116c044849b000a) (w 0x3601d80090006 0x8c1e480170cc5 0x1b401e8d310076 0xbb2007c03b0936)) (q (w 0x2a940f187d1022e 0x8c07e8ab708be 0xe5c0098d310112 0xc22d800d001e) (w 0xf2c01d8009000e 0xe01d80090936 0x60008079013d 0x72002c0050071))) (q (w 0x14109800b0076 0xc000803b0012 0x15c0048c89000e 0x85c02980070172) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h26 h28 h30 h44 h52 h58 h63 h64 h111 h117 h120 h122 h123 h125 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3943,(R u1 Z3 1),(R u1 Z3 1)⟩,Z782,Z1603,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z284,Z4010,Z284,Z284⟩,Z947,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u26 Z460 26),Z4092,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u71 Z1163 71),Z2034,Z3323⟩,⟨⟨(R Z620 u5 5),Z4159,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1428,(R u101 Z2311 101),Z3701⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3959 u63 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z804,(R (R Z1658 u94 94) u128 128),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4043,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z1870,(R u57 Z2923 57)⟩,⟨⟨Z503,(R Z4110 u120 120),Z503,Z503⟩,Z1197,Z2126,Z3412⟩,⟨(R u30 Z668 30),(R u30 Z1457 30),Z2358,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3976 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u26 Z875 26),Z1734,(R u37 Z2708 37)⟩,⟨⟨(R Z360 u136 136),Z4059,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1051,(R u37 Z1908 37),(R u57 Z3013 57)⟩,⟨⟨Z535,Z4127,Z535,Z535⟩,(R Z1231 u120 120),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3505⟩,⟨(R Z704 u94 94),(R u30 (R u26 Z1511 26) 30),Z2378,Z3905⟩⟩,⟨⟨⟨Z163,Z3993,Z163,Z163⟩,(R Z914 u90 90),Z1765,Z2771⟩,⟨⟨(R Z410 u137 137),(R Z4075 u120 120),(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1123 u94 94),(R u37 (R u7 Z1962 7) 37),(R u30 Z3168 30)⟩,⟨⟨Z578,(R Z4143 u120 120),Z578,Z578⟩,Z1358,Z2263,Z3642⟩,⟨(R Z754 u111 111),Z1581,(R (R Z2484 u111 111) u128 128),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3947,(R u1 Z15 1),(R u1 Z15 1)⟩,Z790,(R u30 Z1608 30),Z2613⟩,⟨⟨Z289,Z4014,Z289,Z289⟩,Z958,Z1850,Z2869⟩,⟨⟨Z473,Z4098,Z473,Z473⟩,(R u71 Z1171 71),Z2055,Z3328⟩,⟨⟨Z626,(R Z4163 u120 120),Z626,Z626⟩,Z1438,Z2332,Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3964,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z821 1),(R u37 (R u1 Z1677 1) 37),Z2682⟩,⟨⟨(R u71 Z327 71),Z4047,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1017,(R u37 Z1880 37),(R u57 Z2928 57)⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,Z1201,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3430⟩,⟨Z682,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2365,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3980,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u26 Z879 26),Z1750,(R Z2722 u181 181)⟩,⟨⟨(R u71 Z364 71),Z4063,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1075 u69 69) u117 117),(R u101 Z1932 101),(R u122 Z3092 122)⟩,⟨⟨Z545,(R Z4131 u63 63),Z545,Z545⟩,(R u57 (R u26 Z1244 26) 57),Z2250,Z3545⟩,⟨(R u7 Z713 7),(R u30 (R u26 Z1518 26) 30),Z2389,Z3909⟩⟩,⟨⟨⟨Z179,Z3997,Z179,Z179⟩,Z919,Z1791,Z2797⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4080,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1128 u94 94),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z583,Z4147,Z583,Z583⟩,(R (R Z1365 u28 28) u155 155),Z2267,Z3649⟩,⟨Z764,Z1585,(R u57 Z2490 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,Z796,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2619 u52 52) u179 179)⟩,⟨⟨(R Z296 u69 69),Z4035,(R Z296 u69 69),(R Z296 u69 69)⟩,Z969,Z1856,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z484,(R Z4102 u63 63),Z484,Z484⟩,Z1177,(R u57 Z2070 57),Z3359⟩,⟨⟨Z632,(R Z4167 u63 63),Z632,Z632⟩,(R Z1442 u90 90),Z2340,Z3757⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3968,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z843 65),Z1712,Z2689⟩,⟨⟨(R u7 Z335 7),Z4051,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1021,(R u101 Z1890 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z520,Z4118,Z520,Z520⟩,Z1206,Z2181,Z3449⟩,⟨Z691,(R u30 (R u26 Z1501 26) 30),Z2369,Z3895⟩⟩,⟨⟨⟨Z141,Z3985,Z141,Z141⟩,Z887,Z1754,Z2757⟩,⟨⟨(R u71 Z368 71),Z4067,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1103,(R u101 Z1936 101),(R u57 Z3110 57)⟩,⟨⟨Z551,Z4135,Z551,Z551⟩,(R u57 Z1251 57),Z2255,Z3603⟩,⟨(R u7 Z723 7),Z1554,Z2439,Z3914⟩⟩,⟨⟨⟨Z183,Z4002,Z183,Z183⟩,Z926,Z1817,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z447,Z4084,Z447,Z447⟩,(R u7 Z1139 7),Z2022,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z591,Z4151,Z591,Z591⟩,(R (R Z1389 u89 89) u123 123),Z2272,Z3665⟩,⟨Z770,Z1590,(R u57 Z2503 57),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,Z800,(R (R Z1654 u94 94) u128 128),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z311 7),Z4039,(R u7 Z311 7),(R u7 Z311 7)⟩,Z982,Z1866,(R u57 Z2919 57)⟩,⟨⟨Z494,Z4106,Z494,Z494⟩,Z1191,Z2086,Z3385⟩,⟨(R Z647 u69 69),Z1447,Z2345,Z3813⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3972,(R u65 Z70 65),(R u65 Z70 65)⟩,Z865,Z1727,(R Z2698 u120 120)⟩,⟨⟨(R u7 Z341 7),Z4055,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1044 u5 5),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u122 (R Z2998 u90 90) 122)⟩,⟨⟨Z526,Z4123,Z526,Z526⟩,Z1219,(R (R Z2194 u44 44) u171 171),Z3472⟩,⟨Z700,(R u30 (R u26 Z1506 26) 30),Z2373,Z3899⟩⟩,⟨⟨⟨Z159,Z3989,Z159,Z159⟩,Z902,Z1760,Z2765⟩,⟨⟨Z387,Z4071,Z387,Z387⟩,Z1109,(R u101 Z1940 101),(R u57 Z3124 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4139 u63 63),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u30 (R u26 Z1294 26) 30),Z2259,Z3632⟩,⟨(R u71 Z739 71),Z1565,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3920⟩⟩,⟨⟨⟨Z187,Z4006,Z187,Z187⟩,Z938,Z1825,Z2813⟩,⟨⟨(R u26 Z454 26),Z4088,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u7 Z1148 7),Z2029,Z3318⟩,⟨⟨Z596,Z4155,Z596,Z596⟩,(R (R Z1393 u89 89) u123 123),Z2276,Z3689⟩,⟨Z776,Z1595,Z2551,(R Z3938 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3944,(R u1 Z5 1),(R u1 Z5 1)⟩,Z785,Z1604,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z285,Z4011,Z285,Z285⟩,Z948,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z462,Z4094,Z462,Z462⟩,(R u71 Z1165 71),Z2048,Z3324⟩,⟨⟨(R Z621 u5 5),Z4160,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1429,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3745⟩⟩,⟨⟨⟨Z35,Z3960,Z35,Z35⟩,Z809,Z1659,Z2676⟩,⟨⟨(R u71 Z319 71),Z4044,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1004,(R u37 Z1873 37),(R u57 Z2924 57)⟩,⟨⟨Z505,Z4111,Z505,Z505⟩,Z1198,Z2135,Z3424⟩,⟨(R Z674 u142 142),(R Z1473 u157 157),Z2359,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3977,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z876,Z1735,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z361 71),Z4060,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1054,(R u37 Z1910 37),(R u57 Z3014 57)⟩,⟨⟨Z538,Z4128,Z538,Z538⟩,(R Z1233 u120 120),(R (R Z2220 u105 105) u123 123),Z3506⟩,⟨Z705,(R u30 (R u26 Z1512 26) 30),Z2380,Z3906⟩⟩,⟨⟨⟨Z164,Z3994,Z164,Z164⟩,(R Z915 u90 90),Z1773,Z2776⟩,⟨⟨(R u65 Z415 65),Z4076,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1124 u94 94),(R u37 (R u7 Z1971 7) 37),(R u30 Z3178 30)⟩,⟨⟨Z579,Z4144,Z579,Z579⟩,(R (R Z1362 u28 28) u155 155),Z2264,Z3644⟩,⟨Z758,Z1582,(R (R Z2485 u111 111) u128 128),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3948,(R u1 Z17 1),(R u1 Z17 1)⟩,Z791,(R u30 Z1609 30),(R (R Z2615 u52 52) u179 179)⟩,⟨⟨Z290,Z4015,Z290,Z290⟩,Z961,Z1852,Z2875⟩,⟨⟨Z477,Z4099,Z477,Z477⟩,(R u71 Z1172 71),(R Z2060 u120 120),Z3351⟩,⟨⟨Z628,(R (R Z4164 u63 63) u120 120),Z628,Z628⟩,Z1439,Z2335,Z3753⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3965,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z827 1),(R u37 (R u1 Z1678 1) 37),Z2683⟩,⟨⟨(R u71 Z328 71),Z4048,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1018,(R u37 Z1885 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z514,Z4115,Z514,Z514⟩,Z1202,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3443⟩,⟨Z683,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2366,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3982,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z880,Z1751,Z2753⟩,⟨⟨(R u71 Z365 71),(R Z4064 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1076,(R u101 Z1933 101),(R u122 Z3093 122)⟩,⟨⟨Z546,Z4132,Z546,Z546⟩,(R u57 (R u26 Z1245 26) 57),Z2251,Z3546⟩,⟨(R u7 Z714 7),(R u30 (R u26 Z1519 26) 30),(R Z2408 u63 63),Z3910⟩⟩,⟨⟨⟨Z180,(R Z3998 u63 63),Z180,Z180⟩,Z921,Z1799,Z2798⟩,⟨⟨Z440,Z4081,Z440,Z440⟩,Z1129,(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z584,Z4148,Z584,Z584⟩,(R (R Z1366 u28 28) u155 155),Z2268,Z3651⟩,⟨Z765,Z1586,(R u57 Z2493 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,Z1637,Z2626⟩,⟨⟨(R u7 Z304 7),Z4036,(R u7 Z304 7),(R u7 Z304 7)⟩,Z970,Z1858,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R Z490 u90 90),Z4103,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1182,(R u57 Z2074 57),Z3380⟩,⟨Z635,(R Z1443 u90 90),Z2341,Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3969,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z849 65),Z1723,Z2693⟩,⟨⟨(R u7 Z338 7),Z4052,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1022,(R u101 Z1891 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,Z1209,Z2188,Z3469⟩,⟨Z693,(R u30 Z1502 30),Z2370,Z3896⟩⟩,⟨⟨⟨Z155,Z3986,Z155,Z155⟩,Z891,Z1756,Z2758⟩,⟨⟨(R u71 Z369 71),Z4068,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1105,(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4136 u120 120),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u57 Z1253 57),Z2256,Z3608⟩,⟨(R u7 Z725 7),Z1558,Z2444,Z3916⟩⟩,⟨⟨⟨Z184,Z4003,Z184,Z184⟩,Z928,Z1818,Z2806⟩,⟨⟨(R u26 Z450 26),Z4085,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u7 Z1141 7),Z2023,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z593,(R Z4152 u63 63),Z593,Z593⟩,(R (R Z1390 u89 89) u123 123),Z2273,Z3666⟩,⟨Z771,Z1591,Z2511,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3956 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z801,(R (R Z1655 u94 94) u128 128),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z314 7),Z4040,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z1867,(R u57 Z2920 57)⟩,⟨⟨Z496,Z4107,Z496,Z496⟩,Z1193,Z2117,Z3386⟩,⟨(R Z651 u69 69),(R u30 Z1449 30),Z2346,Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3973,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u26 Z866 26),Z1728,(R Z2699 u120 120)⟩,⟨⟨(R u7 Z342 7),Z4056,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1046 u5 5),Z1905,(R u57 Z3001 57)⟩,⟨⟨Z529,(R Z4124 u120 120),Z529,Z529⟩,Z1220,(R (R Z2195 u44 44) u171 171),Z3475⟩,⟨(R Z701 u94 94),(R u30 (R u26 Z1507 26) 30),Z2374,Z3900⟩⟩,⟨⟨⟨Z160,Z3990,Z160,Z160⟩,Z903,Z1761,Z2766⟩,⟨⟨(R u1 Z389 1),Z4072,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1112,(R u101 Z1941 101),(R Z3129 u63 63)⟩,⟨⟨Z574,Z4140,Z574,Z574⟩,(R u30 (R u26 Z1305 26) 30),Z2260,Z3633⟩,⟨(R u71 Z742 71),(R Z1577 u63 63),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3921⟩⟩,⟨⟨⟨Z189,Z4007,Z189,Z189⟩,Z940,Z1831,(R Z2830 u63 63)⟩,⟨⟨Z455,Z4089,Z455,Z455⟩,(R u7 Z1149 7),Z2030,Z3319⟩,⟨⟨Z597,Z4156,Z597,Z597⟩,Z1425,(R u37 Z2278 37),Z3690⟩,⟨Z777,Z1597,Z2560,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3945,(R u1 Z6 1),(R u1 Z6 1)⟩,Z787,Z1605,(R Z2590 u113 113)⟩,⟨⟨Z287,Z4012,Z287,Z287⟩,Z950,Z1845,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z467,(R Z4095 u120 120),Z467,Z467⟩,(R u71 Z1167 71),Z2050,Z3325⟩,⟨⟨(R Z623 u5 5),(R Z4161 u63 63),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1430,Z2329,Z3746⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3961,(R u1 Z37 1),(R u1 Z37 1)⟩,Z811,(R u37 (R u1 Z1666 1) 37),Z2677⟩,⟨⟨(R u71 Z320 71),Z4045,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1010,(R u37 Z1876 37),(R u57 Z2926 57)⟩,⟨⟨Z506,Z4112,Z506,Z506⟩,Z1199,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3425⟩,⟨Z679,Z1487,Z2361,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3978,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z877,Z1737,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z362 71),(R Z4061 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1072 u69 69) u117 117),(R u37 Z1911 37),(R u57 Z3015 57)⟩,⟨⟨Z540,Z4129,Z540,Z540⟩,(R u57 (R u26 Z1239 26) 57),(R (R Z2221 u111 111) u123 123),Z3519⟩,⟨(R u7 Z707 7),(R u30 (R u26 Z1513 26) 30),Z2381,Z3907⟩⟩,⟨⟨⟨Z165,(R Z3995 u120 120),Z165,Z165⟩,Z917,Z1787,Z2778⟩,⟨⟨(R u65 Z418 65),Z4077,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1126 u94 94),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z580,Z4145,Z580,Z580⟩,(R (R Z1363 u28 28) u155 155),Z2265,Z3645⟩,⟨Z759,Z1583,(R (R Z2486 u111 111) u128 128),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3949,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z794,Z1614,(R (R Z2616 u52 52) u179 179)⟩,⟨⟨Z291,(R Z4016 u63 63),Z291,Z291⟩,Z964,Z1853,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z479,Z4100,Z479,Z479⟩,(R u71 Z1174 71),(R Z2061 u120 120),Z3352⟩,⟨⟨Z629,Z4165,Z629,Z629⟩,Z1440,Z2336,Z3754⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3966,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z833 u145 145),(R u101 (R u65 Z1692 65) 101),Z2687⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4049 u63 63),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1019,(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z515,Z4116,Z515,Z515⟩,Z1203,(R Z2165 u105 105),Z3445⟩,⟨Z685,(R (R Z1497 u94 94) u125 125),Z2367,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3983,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u26 Z882 26),Z1752,Z2754⟩,⟨⟨(R u71 Z366 71),Z4065,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u30 Z1091 30),(R u101 Z1934 101),(R u122 Z3094 122)⟩,⟨⟨Z547,Z4133,Z547,Z547⟩,(R u57 Z1248 57),Z2253,Z3550⟩,⟨(R u7 Z716 7),(R u30 Z1524 30),Z2435,Z3912⟩⟩,⟨⟨⟨Z181,Z4000,Z181,Z181⟩,Z922,Z1813,Z2799⟩,⟨⟨(R u26 Z443 26),Z4082,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z586,(R Z4149 u120 120),Z586,Z586⟩,Z1384,Z2269,Z3661⟩,⟨Z768,Z1588,(R u57 Z2497 57),(R Z3931 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3953,(R u65 Z23 65),(R u65 Z23 65)⟩,Z798,Z1638,Z2627⟩,⟨⟨(R u7 Z305 7),Z4037,(R u7 Z305 7),(R u7 Z305 7)⟩,Z971,Z1861,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z491 u90 90),Z4104,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1183,(R u57 Z2076 57),Z3382⟩,⟨Z637,(R Z1444 u90 90),Z2342,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3970,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z859 u89 89) u113 113),Z1724,(R Z2694 u120 120)⟩,⟨⟨(R u7 Z339 7),Z4053,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1023,(R u101 Z1895 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z523,Z4120,Z523,Z523⟩,Z1210,(R (R Z2191 u44 44) u171 171),Z3470⟩,⟨Z696,(R u30 Z1503 30),Z2371,Z3897⟩⟩,⟨⟨⟨Z157,Z3987,Z157,Z157⟩,Z894,Z1757,Z2760⟩,⟨⟨(R u71 Z370 71),Z4069,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1106,(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4137,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u57 Z1254 57),Z2257,Z3610⟩,⟨(R u71 Z733 71),Z1559,Z2450,Z3917⟩⟩,⟨⟨⟨Z185,Z4004,Z185,Z185⟩,Z932,Z1819,Z2807⟩,⟨⟨(R u26 Z452 26),Z4086,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u7 Z1143 7),Z2025,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z594,Z4153,Z594,Z594⟩,(R (R Z1391 u89 89) u123 123),Z2274,Z3668⟩,⟨Z773,Z1592,Z2541,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3957,(R u65 Z32 65),(R u65 Z32 65)⟩,Z802,(R (R Z1656 u94 94) u128 128),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z315 7),Z4041,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z1868,(R u57 Z2921 57)⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,Z1194,Z2122,Z3388⟩,⟨Z652,(R u30 Z1451 30),Z2353,Z3818⟩⟩,⟨⟨⟨Z87,Z3974,Z87,Z87⟩,Z868,Z1729,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z343 7),Z4057,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1047 u5 5),(R u37 Z1906 37),(R u57 Z3002 57)⟩,⟨⟨Z531,(R Z4125 u120 120),Z531,Z531⟩,Z1222,Z2205,Z3488⟩,⟨(R Z702 u94 94),(R u30 Z1509 30),Z2375,Z3901⟩⟩,⟨⟨⟨Z161,Z3991,Z161,Z161⟩,Z906,Z1762,Z2767⟩,⟨⟨(R u1 Z398 1),Z4073,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1115,Z1957,Z3158⟩,⟨⟨Z575,Z4141,Z575,Z575⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2261,Z3635⟩,⟨(R u71 Z745 71),(R Z1579 u63 63),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3922⟩⟩,⟨⟨⟨Z190,Z4008,Z190,Z190⟩,Z943,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2832 u63 63)⟩,⟨⟨(R u26 Z456 26),Z4090,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u71 Z1158 71),Z2031,Z3321⟩,⟨⟨Z598,(R Z4157 u63 63),Z598,Z598⟩,Z1426,(R u37 Z2290 37),Z3691⟩,⟨Z778,Z1598,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3946,(R u1 Z10 1),(R u1 Z10 1)⟩,Z788,Z1606,Z2594⟩,⟨⟨Z288,(R Z4013 u120 120),Z288,Z288⟩,Z952,Z1848,Z2863⟩,⟨⟨Z470,(R Z4096 u120 120),Z470,Z470⟩,(R u71 Z1169 71),Z2052,Z3327⟩,⟨⟨(R Z625 u5 5),(R Z4162 u120 120),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1437,Z2330,Z3750⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3963,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z814 1),(R u37 (R u1 Z1672 1) 37),Z2681⟩,⟨⟨(R u71 Z321 71),(R Z4046 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1014,(R u37 Z1879 37),(R u57 Z2927 57)⟩,⟨⟨Z509,(R Z4113 u63 63),Z509,Z509⟩,Z1200,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3427⟩,⟨Z680,(R (R Z1494 u89 89) u94 94),Z2362,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3979 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u26 Z878 26),Z1749,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z363 71),Z4062,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1073 u69 69) u117 117),(R u37 Z1913 37),Z3052⟩,⟨⟨Z541,(R Z4130 u63 63),Z541,Z541⟩,(R u57 (R u26 Z1242 26) 57),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3524⟩,⟨(R u7 Z710 7),(R u30 (R u26 Z1517 26) 30),Z2383,Z3908⟩⟩,⟨⟨⟨Z178,Z3996,Z178,Z178⟩,Z918,Z1788,Z2796⟩,⟨⟨(R u65 Z424 65),(R Z4078 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1127 u94 94),(R u37 (R u7 Z1974 7) 37),(R u122 Z3201 122)⟩,⟨⟨Z581,(R Z4146 u63 63),Z581,Z581⟩,(R (R Z1364 u28 28) u155 155),Z2266,Z3647⟩,⟨Z762,Z1584,(R Z2487 u128 128),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,Z795,(R u30 Z1620 30),(R (R Z2618 u52 52) u179 179)⟩,⟨⟨Z293,Z4034,Z293,Z293⟩,Z966,Z1854,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z481,(R Z4101 u63 63),Z481,Z481⟩,(R u71 Z1175 71),(R u57 Z2067 57),Z3353⟩,⟨⟨Z631,(R Z4166 u63 63),Z631,Z631⟩,(R Z1441 u90 90),Z2339,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3967,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),Z2688⟩,⟨⟨Z334,Z4050,Z334,Z334⟩,Z1020,(R u101 Z1889 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z519,Z4117,Z519,Z519⟩,Z1205,Z2170,Z3446⟩,⟨Z687,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2368,Z3870⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3984,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u26 Z884 26),Z1753,Z2755⟩,⟨⟨(R u71 Z367 71),Z4066,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u30 Z1094 30),(R u101 Z1935 101),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z548,Z4134,Z548,Z548⟩,(R u57 Z1250 57),Z2254,Z3601⟩,⟨(R u7 Z722 7),Z1553,Z2437,Z3913⟩⟩,⟨⟨⟨Z182,Z4001,Z182,Z182⟩,Z924,Z1814,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z444,Z4083,Z444,Z444⟩,(R u7 Z1137 7),Z2011,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z588,Z4150,Z588,Z588⟩,(R Z1388 u89 89),Z2270,Z3663⟩,⟨Z769,Z1589,(R u57 Z2499 57),(R Z3932 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,Z799,(R Z1653 u94 94),Z2639⟩,⟨⟨(R u7 Z306 7),Z4038,(R u7 Z306 7),(R u7 Z306 7)⟩,Z973,Z1865,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z493,Z4105,Z493,Z493⟩,Z1189,(R u57 Z2080 57),Z3384⟩,⟨Z644,(R Z1446 u90 90),Z2343,Z3811⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3971,(R u65 Z69 65),(R u65 Z69 65)⟩,Z864,Z1726,(R Z2695 u120 120)⟩,⟨⟨(R u7 Z340 7),Z4054,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1038,(R u101 Z1898 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z525,Z4121,Z525,Z525⟩,Z1213,(R (R Z2193 u44 44) u171 171),Z3471⟩,⟨(R Z699 u94 94),(R u30 (R u26 Z1505 26) 30),Z2372,Z3898⟩⟩,⟨⟨⟨Z158,Z3988,Z158,Z158⟩,Z897,Z1758,Z2764⟩,⟨⟨Z386,Z4070,Z386,Z386⟩,Z1108,(R u101 Z1939 101),(R u57 Z3123 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4138,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u30 (R u26 Z1293 26) 30),Z2258,Z3613⟩,⟨(R u71 Z736 71),Z1564,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3919⟩⟩,⟨⟨⟨Z186,Z4005,Z186,Z186⟩,Z935,Z1822,Z2810⟩,⟨⟨Z453,Z4087,Z453,Z453⟩,(R u7 Z1146 7),Z2028,Z3317⟩,⟨⟨Z595,(R Z4154 u120 120),Z595,Z595⟩,(R Z1392 u123 123),Z2275,Z3670⟩,⟨Z775,Z1594,Z2547,(R Z3937 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3958,(R u65 Z33 65),(R u65 Z33 65)⟩,Z803,(R Z1657 u128 128),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z316 7),Z4042,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z1869,(R u57 Z2922 57)⟩,⟨⟨Z499,Z4109,Z499,Z499⟩,Z1195,Z2124,Z3390⟩,⟨Z656,(R u30 Z1456 30),Z2356,Z3820⟩⟩,⟨⟨⟨Z88,Z3975,Z88,Z88⟩,(R u26 Z873 26),Z1732,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z344 7),Z4058,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1050,(R u37 Z1907 37),(R u57 Z3003 57)⟩,⟨⟨Z532,Z4126,Z532,Z532⟩,Z1225,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3500⟩,⟨(R Z703 u94 94),(R u30 Z1510 30),Z2376,Z3902⟩⟩,⟨⟨⟨Z162,Z3992,Z162,Z162⟩,Z909,Z1763,Z2770⟩,⟨⟨(R u1 Z402 1),Z4074,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1118,Z1958,(R u30 Z3167 30)⟩,⟨⟨Z576,Z4142,Z576,Z576⟩,Z1341,Z2262,Z3641⟩,⟨(R u71 Z748 71),Z1580,(R (R Z2482 u111 111) u128 128),Z3923⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4009,(R Z272 u5 5),(R Z272 u5 5)⟩,Z945,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2850⟩,⟨⟨(R u26 Z459 26),Z4091,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u71 Z1161 71),Z2033,Z3322⟩,⟨⟨Z599,(R Z4158 u120 120),Z599,Z599⟩,Z1427,(R Z2299 u173 173),Z3696⟩,⟨Z779,Z1600,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3941⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
