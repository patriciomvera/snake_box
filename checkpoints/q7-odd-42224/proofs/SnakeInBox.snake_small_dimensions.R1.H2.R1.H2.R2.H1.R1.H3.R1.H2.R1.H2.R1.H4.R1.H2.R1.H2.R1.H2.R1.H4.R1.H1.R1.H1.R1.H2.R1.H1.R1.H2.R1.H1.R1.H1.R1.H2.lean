import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (lf 10994736881380318601250) (lf 1761367) (lf 1007733)) (node (node (lf 9961593105864873607174) (lf 12214362166) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499191) (lf 123709890978005) (lf 14020088513050675347548)) (node (node (lf 100615985504407) (lf 16913129596) (lf 100615985504407) (lf 100615985504407)) (lf 1613893) (lf 107598678076771388835266596) (lf 3277083)) (node (lf 6509830161) (lf 6241787981) (lf 16040943843) (lf 3342673))) (node (node (node (lf 873787397950718084) (lf 13422878792) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351139265060569100) (lf 53332287348821) (lf 2056403)) (node (node (lf 82209907429036952849055752) (lf 13893058618) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 991257) (lf 6376054815) (lf 7449862207)) (node (node (lf 87971199107220) (lf 131956428636256) (lf 87971199107220) (lf 87971199107220)) (lf 125908377247941) (lf 108203214782563847118569510) (lf 3375405)) (node (lf 15235080355) (lf 1712335) (lf 68726792429645) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 98966247473176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226791) (lf 66526963769417) (lf 8121147447)) (node (node (lf 10403094675) (lf 15301640259) (lf 10403094675) (lf 10403094675)) (lf 12685099188) (lf 12986944727638820388896) (lf 3219847)) (node (lf 2214813717) (lf 40136939708425) (lf 66527500755017) (lf 3277113)) (node (lf 15369281669) (lf 132505178579145) (lf 7584211047) (lf 3506535))) (node (node (node (lf 110511187370117) (lf 100067638165556) (lf 110511187370117) (lf 110511187370117)) (lf 3557187619) (lf 9224371956933029675162) (lf 8389615707)) (node (node (lf 117110136283283) (lf 131954818023496) (lf 117110136283283) (lf 117110136283283)) (lf 105015844192430) (lf 7181492323) (lf 3211535)) (node (lf 10805829783) (lf 1044949476249747592) (lf 15638241481) (lf 3227973)) (node (lf 11879637129) (lf 14698602707) (lf 62129856716849) (lf 3375481)))) (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (lf 128655344124075) (lf 103367511432038939215151174) (lf 1007735)) (node (node (lf 1302663) (lf 13893025846) (lf 1302663) (lf 1302663)) (lf 105015642742935) (lf 139103322218709) (lf 141304224768189)) (node (node (lf 118209782210711) (lf 126458065109076) (lf 118209782210711) (lf 118209782210711)) (lf 55530236715013) (lf 128108474179749) (lf 3473693)) (node (lf 123705863905425) (lf 5167947789) (lf 1941613) (lf 3473749))) (node (node (node (lf 2483101701) (lf 14362001415) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 53332287348809) (lf 8121131109)) (node (node (lf 11879587985) (lf 125356808634426) (lf 11879587985) (lf 11879587985)) (lf 11584834533905444192282) (lf 123710025162911) (lf 1720442135247568958)) (node (node (lf 1269787) (lf 131956697071716) (lf 1269787) (lf 1269787)) (lf 8412670172895966150788) (lf 131407143297191) (lf 3522861)) (node (lf 3557072931) (lf 1712209) (lf 139104396091627) (lf 3514795))) (node (node (node (lf 581639) (lf 13087473688) (lf 581639) (lf 581639)) (lf 1450033) (lf 6376104027) (lf 7986798679)) (node (node (lf 945840594210685075) (lf 16107044931) (lf 945840594210685075) (lf 945840594210685075)) (lf 4228341791) (lf 141302345474209) (lf 3326211)) (node (lf 1279039888104259596) (lf 48933703852041) (lf 66528037642313) (lf 3440955)) (node (lf 10846928735012479320070) (lf 132505178546321) (lf 7449927727) (lf 3285391))) (node (node (node (lf 13490069641) (lf 109963242962996) (lf 13490069641) (lf 13490069641)) (lf 3959840787) (lf 68725718605909) (lf 1007675)) (node (node (lf 117110136283269) (lf 14228774996) (lf 117110136283269) (lf 117110136283269)) (lf 516145) (lf 15369789603) (lf 3326223)) (node (lf 12819095707) (lf 12175328519692063703106) (lf 16712016073) (lf 3375433)) (node (lf 15637717129) (lf 102762974726248130400632900) (lf 13577312604388730732592) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 10201653272) (lf 1204357) (lf 1204357)) (lf 7315218469) (lf 103367511432038389123694614) (lf 1007715)) (node (node (lf 927837191354318982) (lf 125356540198966) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282282134) (lf 1135028616763703500) (lf 141304224522429)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 97926090784102505085681668) (lf 1062975421309026468) (lf 3359011)) (node (lf 2617548835) (lf 14832738501) (lf 68726792478821) (lf 3408215))) (node (node (node (lf 10000343173) (lf 15301927012) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 48934106505241) (lf 8389566549)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 105016045559979) (lf 1843297) (lf 141304224686305)) (node (node (lf 6107127827) (lf 136354877866086) (lf 6107127827) (lf 6107127827)) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 3424565)) (node (lf 6778429477) (lf 53331750395921) (lf 139104396091597) (lf 3424613))) (node (node (node (lf 1630343) (lf 116558433779736) (lf 1630343) (lf 1630343)) (lf 925745) (lf 104576584825608357357961242) (lf 17181909224)) (node (node (lf 5704425491) (lf 16912449603) (lf 5704425491) (lf 5704425491)) (lf 516127) (lf 1153045214564941984) (lf 3482023)) (node (lf 1302559) (lf 99135754527527676485877768) (lf 136905372803303) (lf 3375425)) (node (lf 12282355879) (lf 5839167571) (lf 131407411994799) (lf 3457393))) (node (node (node (lf 106501) (lf 117659824472116) (lf 106501) (lf 106501)) (lf 3557072917) (lf 68725987057749) (lf 16980598971)) (node (node (lf 47830836387863) (lf 15301640271) (lf 47830836387863) (lf 47830836387863)) (lf 565315) (lf 8634112179769926238370) (lf 3162391)) (node (lf 14966841503) (lf 1925325) (lf 7449960547) (lf 3162443)) (node (lf 127555161342088) (lf 102762974726246480931749908) (lf 132507057660081) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 12214919222) (lf 1335431) (lf 1335431)) (lf 7315169293) (lf 122060220809366) (lf 811059)) (node (node (lf 3288473609) (lf 138550679928886) (lf 3288473609) (lf 3288473609)) (lf 991287) (lf 53332690034719) (lf 1153060609606779068)) (node (node (lf 88520954929301) (lf 136353804124246) (lf 88520954929301) (lf 88520954929301)) (lf 112713432342661) (lf 61029942616135) (lf 3260711)) (node (lf 11208532131) (lf 663631) (lf 7584194661) (lf 3539287))) (node (node (node (lf 11074117765) (lf 16107233392) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 53332287332377) (lf 7852433461)) (node (node (lf 5570207763) (lf 14228676692) (lf 5570207763) (lf 5570207763)) (lf 1126004373065261210) (lf 12986944728738600517712) (lf 141304157569248)) (node (node (lf 120409073901723) (lf 138555109113976) (lf 120409073901723) (lf 120409073901723)) (lf 8486430125394151096454) (lf 66527500755045) (lf 3522871)) (node (lf 15369281699) (lf 62128917192721) (lf 1135037413930598604) (lf 3359079))) (node (node (node (lf 40133852209157) (lf 126454038577176) (lf 40133852209157) (lf 40133852209157)) (lf 16174686353) (lf 14967070931) (lf 17181909224)) (node (node (lf 5704687637) (lf 117661166649416) (lf 5704687637) (lf 5704687637)) (lf 4228309039) (lf 1859683) (lf 3383707)) (node (lf 6375596059) (lf 1044949476249747652) (lf 15638257865) (lf 3506497)) (node (lf 8486322024707295297670) (lf 5839151123) (lf 1974385) (lf 3391859))) (node (node (node (lf 13691363460) (lf 131953475846196) (lf 13691363460) (lf 13691363460)) (lf 12617949332) (lf 68725718556749) (lf 14020088513050675347548)) (node (node (lf 84023517546408279781031942) (lf 16107044943) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1614019) (lf 107598678076773038304280644) (lf 3408153)) (node (lf 6509830175) (lf 1925315) (lf 16040960235) (lf 3342667)) (node (lf 3959775267) (lf 120960574963860) (lf 9445818464107209818288) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (lf 102816082649251) (lf 48934106587207) (lf 958563)) (node (node (lf 1302673) (lf 13087719478) (lf 1302673) (lf 1302673)) (lf 4228309015) (lf 139103322218715) (lf 1711436585663037532)) (node (node (lf 118208171548823) (lf 117661971955796) (lf 118208171548823) (lf 118208171548823)) (lf 46734412161093) (lf 107598678076773038304034852) (lf 3375389)) (node (lf 794657) (lf 7315529805) (lf 16846282987) (lf 3375445))) (node (node (node (lf 1089541) (lf 1695879) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 48934106603593) (lf 1859795)) (node (node (lf 10805715081) (lf 116560715481146) (lf 10805715081) (lf 10805715081)) (lf 1405189058061565976) (lf 105784551419033653416149022) (lf 1720442135784570974)) (node (node (lf 84122707067016) (lf 136354475212896) (lf 84122707067016) (lf 84122707067016)) (lf 125908377182341) (lf 108203214782563297027211302) (lf 3391789)) (node (lf 15235113123) (lf 1695943) (lf 8389501029) (lf 3408225))) (node (node (node (lf 73735) (lf 100065759117336) (lf 73735) (lf 73735)) (lf 16040452263) (lf 53332287234073) (lf 974951)) (node (node (lf 14161191059) (lf 15302418532) (lf 14161191059) (lf 14161191059)) (lf 16912982202) (lf 141302345490653) (lf 3227907)) (node (lf 2214813709) (lf 57729796874311) (lf 66528037642341) (lf 3309881)) (node (lf 125906229436549) (lf 132506252353741) (lf 7584210991) (lf 3539303))) (node (node (node (lf 13490004101) (lf 102266661453876) (lf 13490004101) (lf 13490004101)) (lf 3557187603) (lf 1810525) (lf 8389615675)) (node (node (lf 99516071190661) (lf 136352864600136) (lf 99516071190661) (lf 99516071190661)) (lf 105015844192414) (lf 6913024035) (lf 3244303)) (node (lf 12819112095) (lf 1044949476249731208) (lf 136905372803273) (lf 3227975)) (node (lf 15637733513) (lf 14430134419) (lf 13577312605488510992464) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (lf 128655344099490) (lf 103367511432038939215151126) (lf 974947)) (node (node (lf 1433759) (lf 116560447045686) (lf 1433759) (lf 1433759)) (lf 104465886920854) (lf 139103322218701) (lf 139105067180221)) (node (node (lf 6715326495144419672198) (lf 131955623329876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 55531042086981) (lf 1062977070778040516) (lf 3490077)) (node (lf 88521290481808) (lf 7315628109) (lf 62129722712165) (lf 3490133))) (node (node (node (lf 4630585349) (lf 14362402902) (lf 4630585349) (lf 4630585349)) (lf 7449468971) (lf 66526963769431) (lf 8121131093)) (node (node (lf 14027071633) (lf 126456320278586) (lf 14027071633) (lf 14027071633)) (lf 11585104751532957909034) (lf 1008928926708908190) (lf 1720439936224313406)) (node (node (lf 2080595987) (lf 136354743648356) (lf 2080595987) (lf 2080595987)) (lf 1630279) (lf 1071984270166999238) (lf 3522863)) (node (lf 6778298403) (lf 53331750395977) (lf 139104127639781) (lf 3539297))) (node (node (node (lf 1122439) (lf 109961363914776) (lf 1122439) (lf 1122439)) (lf 401455) (lf 6241869851) (lf 2039929)) (node (node (lf 1220629) (lf 16107724912) (lf 1220629) (lf 1220629)) (lf 516155) (lf 141302345375905) (lf 3350935)) (node (lf 1279072873855795220) (lf 99135754527527676485877828) (lf 136904835916005) (lf 3473723)) (node (lf 11745419427) (lf 132506252353681) (lf 110620845065368920025317422) (lf 3375473))) (node (node (node (lf 13490135177) (lf 12080242740) (lf 13490135177) (lf 13490135177)) (lf 1482805) (lf 6241869909) (lf 8255135803)) (node (node (lf 954846693886673028) (lf 14362001487) (lf 954846693886673028) (lf 954846693886673028)) (lf 516129) (lf 15772475619) (lf 3408145)) (node (lf 14966579355) (lf 1695949) (lf 9150666052579048063176) (lf 3424585)) (node (lf 96768164659336) (lf 102762089264516544363790356) (lf 141303419363505) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 12080021511) (lf 1335429) (lf 1335429)) (lf 3288637453) (lf 118211661586583) (lf 1007699)) (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (lf 104465886920854) (lf 1826911) (lf 139104127525053)) (node (node (lf 1677893641) (lf 125358687682646) (lf 1677893641) (lf 1677893641)) (lf 97926681079912863791333380) (lf 1062977070777794724) (lf 3457315)) (node (lf 2886000675) (lf 15906480325) (lf 7315742821) (lf 3424599))) (node (node (node (lf 11074084997) (lf 15435874311) (lf 11074084997) (lf 11074084997)) (lf 91277957943850287122169894) (lf 66526426882073) (lf 8389566517)) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (lf 138001528627387) (lf 53332690018385) (lf 141303956250849)) (node (node (lf 6107389979) (lf 138553901154406) (lf 6107389979) (lf 6107389979)) (lf 98531217821735768159698950) (lf 1071983720075411622) (lf 3473717)) (node (lf 6778298373) (lf 62128917192777) (lf 139104127590605) (lf 3457381))) (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (lf 7583703057) (lf 14967087323) (lf 17181909224)) (node (node (lf 5704458261) (lf 16913031292) (lf 5704458261) (lf 5704458261)) (lf 4228341815) (lf 9445746397716005126304) (lf 3514795)) (node (lf 4228128799) (lf 99135754527527676485861384) (lf 16175145191) (lf 3408193)) (node (lf 15503581351) (lf 6107603027) (lf 1080995317913796814) (lf 3482023))) (node (node (node (lf 630797) (lf 123157382692916) (lf 630797) (lf 630797)) (lf 11363716796102272647188) (lf 6510321749) (lf 16846250171)) (node (node (lf 47830836371475) (lf 15302516836) (lf 47830836371475) (lf 47830836371475)) (lf 581699) (lf 1876069) (lf 3211543)) (node (lf 8191210140627843104918) (lf 1794255) (lf 8255299691) (lf 3195211)) (node (lf 127555161325704) (lf 102762974726248130400518164) (lf 9445818464107210014928) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 12483354682) (lf 1335443) (lf 1335443)) (lf 1351106279309082636) (lf 118211594469526) (lf 679987)) (node (node (lf 5435957257) (lf 12482797626) (lf 5435957257) (lf 5435957257)) (lf 8120623129) (lf 6510338135) (lf 1139548160517701820)) (node (node (lf 84122774184073) (lf 138552827412566) (lf 84122774184073) (lf 84122774184073)) (lf 125908377215173) (lf 108203214782563847118798918) (lf 3309863)) (node (lf 11476967587) (lf 647239) (lf 68727060930637) (lf 3359067))) (node (node (node (lf 11074183301) (lf 16643981319) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 66526426865737) (lf 991351)) (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 1126003273486385306) (lf 12986944728738600517664) (lf 141303889133792)) (node (lf 119857371898002) (lf 8486466157489704943750) (lf 57731273498697) (lf 3178809)) (node (lf 125906229436579) (lf 101553310987325458780586000) (lf 1957999) (lf 3408231))) (node (node (node (lf 9739988966106397196292) (lf 131951596797976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 131953275027600) (lf 16846151899) (lf 2056315)) (node (node (lf 83418980840614172431630340) (lf 123158724870216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 4228309023) (lf 6913040483) (lf 3178761)) (node (lf 4228112407) (lf 936859236700815496) (lf 136905372803301) (lf 3522881)) (node (lf 11879637157) (lf 14430150867) (lf 62129856946257) (lf 3424627))) (node (node (node (lf 253969) (lf 136351522422836) (lf 253969) (lf 253969)) (lf 12148048020) (lf 6241820749) (lf 1711436586065756268)) (node (node (lf 87421443301523) (lf 16107823216) (lf 87421443301523) (lf 87421443301523)) (lf 1630403) (lf 107598678076773038304280612) (lf 3424537)) (node (lf 270361) (lf 1925339) (lf 15906726115) (lf 3178833)) (node (lf 7181000739) (lf 117112082825364) (lf 9445818464106941382832) (lf 3473789))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 286725) (lf 286725)) (lf 129205167022243) (lf 52232775721031) (lf 958547)) (node (node (lf 1433745) (lf 109963377180726) (lf 1433745) (lf 1433745)) (lf 3691307031) (lf 139103053766869) (lf 141304224768237)) (node (node (lf 118209782161559) (lf 123159530176596) (lf 118209782161559) (lf 118209782161559)) (lf 55530505183301) (lf 128108474425509) (lf 3391773)) (node (lf 6509830169) (lf 6241755205) (lf 15772442795) (lf 3391829))) (node (node (node (lf 872488965) (lf 14227767303) (lf 872488965) (lf 872488965)) (lf 3288719403) (lf 66526426882133) (lf 16779067602)) (node (node (lf 11879456905) (lf 117660227125306) (lf 11879456905) (lf 11879456905)) (lf 1531963) (lf 123710025195735) (lf 1720442135784570942)) (node (node (lf 87971199107208) (lf 138553498501216) (lf 87971199107208) (lf 87971199107208)) (lf 7822338331541218279556) (lf 128108608643271) (lf 3440941)) (node (lf 1017906985415508131) (lf 1827023) (lf 7315693645) (lf 3440993))) (node (node (node (lf 188423) (lf 102264782405656) (lf 188423) (lf 188423)) (lf 16040583343) (lf 66526963769369) (lf 974935)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 16912982196) (lf 141302345490593) (lf 3252619)) (node (lf 6241345557) (lf 57729796874309) (lf 62129454227529) (lf 3359035)) (node (lf 1026919682161262724) (lf 132506252353737) (lf 7449960551) (lf 3359083))) (node (node (node (lf 10268844169) (lf 12080144436) (lf 10268844169) (lf 10268844169)) (lf 3959873587) (lf 53332555817045) (lf 1007723)) (node (node (lf 117108257235077) (lf 138551887888456) (lf 117108257235077) (lf 117108257235077)) (lf 105015844126878) (lf 15504023779) (lf 3260687)) (node (lf 14966595743) (lf 876621) (lf 16712081641) (lf 3260743)) (node (lf 11879620745) (lf 8043744303020015894674) (lf 13577312605488510992432) (lf 3424633)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288686629) (lf 103367511405016791359471638) (lf 974931)) (node (node (lf 1695903) (lf 117659958689846) (lf 1695903) (lf 1695903)) (lf 12752183462) (lf 139103053717709) (lf 139105067049149)) (node (node (lf 7895918115861830975622) (lf 136353669906516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 46734412128261) (lf 1062977070778040484) (lf 3522845)) (node (lf 123156108132496) (lf 14027432133) (lf 68727060930667) (lf 3539285))) (node (node (node (lf 4630814725) (lf 15033491552) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 53332287348761) (lf 8121131061)) (node (node (lf 14027202705) (lf 131953878499386) (lf 14027202705) (lf 14027202705)) (lf 11585104751532957909018) (lf 1008928926440472734) (lf 141304224751857)) (node (node (lf 3959676955) (lf 138553766936676) (lf 3959676955) (lf 3959676955)) (lf 56630687899719) (lf 1071984270166999206) (lf 3375413)) (node (lf 55528894275619) (lf 62127843418185) (lf 139104396091621) (lf 3375461))) (node (node (node (lf 1237127) (lf 10201194520) (lf 1237127) (lf 1237127)) (lf 7583703087) (lf 6376087579) (lf 8121032793)) (node (node (lf 46730922074131) (lf 16643981379) (lf 46730922074131) (lf 46730922074131)) (lf 516151) (lf 1153045214564942032) (lf 3416479)) (node (lf 1279072873855795212) (lf 99135754491495030974873608) (lf 128108608659657) (lf 3522875)) (node (lf 12282290339) (lf 8855446076609906966672) (lf 132507192090855) (lf 3408241))) (node (node (node (lf 7379382255801213173892) (lf 13893009460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3557187621) (lf 8389369947) (lf 16980599019)) (node (node (lf 954862087049461892) (lf 14362992726) (lf 954862087049461892) (lf 954862087049461892)) (lf 401441) (lf 15504007331) (lf 3490065)) (node (lf 12819095703) (lf 1679555) (lf 1925227) (lf 3457353)) (node (lf 127555161342116) (lf 102762974726248130400632852) (lf 141303419347177) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 12080701492) (lf 1597573) (lf 1597573)) (lf 7315267621) (lf 122609976533143) (lf 1007667)) (node (node (lf 5435957261) (lf 131953610063926) (lf 5435957261) (lf 5435957261)) (lf 450613) (lf 53332690034775) (lf 1153060609606910172)) (node (node (lf 5972959257) (lf 126458199326806) (lf 5972959257) (lf 5972959257)) (lf 117111747322053) (lf 1892455) (lf 3211559)) (node (lf 3422904355) (lf 14832738445) (lf 68727060930661) (lf 3473751))) (node (node (node (lf 13221568645) (lf 15436144742) (lf 13221568645) (lf 13221568645)) (lf 11879702699) (lf 53332287332425) (lf 7852564565)) (node (node (lf 1812111379) (lf 13423370312) (lf 1812111379) (lf 1812111379)) (lf 855787295844155546) (lf 53332690018337) (lf 141304157634800)) (node (node (lf 10404369013426501148690) (lf 136355548954736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 127008023060679) (lf 1908841) (lf 3522869)) (node (lf 55528894275589) (lf 53331750363153) (lf 1080994218402152652) (lf 3506533))) (node (node (node (lf 13745036271621) (lf 123155503644696) (lf 13745036271621) (lf 13745036271621)) (lf 7583703057) (lf 16846135515) (lf 2097401)) (node (node (lf 3556941829) (lf 13893173320) (lf 3556941829) (lf 3556941829)) (lf 4228341807) (lf 1153045214564843680) (lf 3522821)) (node (lf 6375612447) (lf 110514274869385) (lf 136904835915977) (lf 3440961)) (node (lf 15503646887) (lf 5704933395) (lf 1080995317913600174) (lf 3506545))) (node (node (node (lf 9664831620) (lf 125356405981236) (lf 9664831620) (lf 9664831620)) (lf 103915996881045) (lf 6510321741) (lf 16846119099)) (node (node (lf 84022336846697872777953286) (lf 15435874383) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 680003) (lf 57731139018789) (lf 3227927)) (node (lf 1318945) (lf 1925327) (lf 7449960491) (lf 3244363)) (node (lf 1400875) (lf 121510330785989) (lf 9445818464107210014896) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 1597575) (lf 1597587) (lf 1597587)) (lf 1351139265060618276) (lf 122060220711062) (lf 111830139851395718072385586)) (node (node (lf 5436088337) (lf 13087752250) (lf 5436088337) (lf 5436088337)) (lf 434201) (lf 6510338079) (lf 1153060608667254972)) (node (node (lf 88520954912905) (lf 125359358771296) (lf 88520954912905) (lf 88520954912905)) (lf 117111478853765) (lf 108203214782563847118798886) (lf 3326247)) (node (lf 15235063971) (lf 778319) (lf 8389533805) (lf 3318163))) (node (node (node (lf 13221666949) (lf 16644104312) (lf 13221666949) (lf 13221666949)) (lf 11745452199) (lf 48933972287513) (lf 8121147495)) (node (node (lf 3422773267) (lf 14362894422) (lf 3422773267) (lf 3422773267)) (lf 1126004372998013082) (lf 12986944728738600452128) (lf 3187075)) (node (lf 119859250970779) (lf 1646665) (lf 66528037642343) (lf 3211577)) (node (lf 12148056197) (lf 101553901283135817486237712) (lf 62129856929895) (lf 3424615))) (node (node (node (lf 9740205138888510980100) (lf 136349643374616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3691421747) (lf 14967070875) (lf 1024123)) (node (node (lf 99516071190675) (lf 125357748158536) (lf 99516071190675) (lf 99516071190675)) (lf 105015911309487) (lf 7181475939) (lf 3227913)) (node (lf 6375596055) (lf 8560226109437932765320) (lf 16175145189) (lf 3547567)) (node (lf 11208532105) (lf 14698586323) (lf 62129856946225) (lf 3506547))) (node (node (node (lf 385041) (lf 138550545711156) (lf 385041) (lf 385041)) (lf 103366241058964) (lf 8389369941) (lf 1711436586065756252)) (node (node (lf 100615582834835) (lf 16643981391) (lf 100615582834835) (lf 100615582834835)) (lf 1728707) (lf 107598382910851810972958756) (lf 3522841)) (node (lf 6509830169) (lf 1053962173398220994) (lf 16846266603) (lf 3211601)) (node (lf 7181131819) (lf 990909030104334484) (lf 9445818463007429755056) (lf 3506557))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 548869) (lf 548869)) (lf 128654538793122) (lf 48934106488855) (lf 958515)) (node (node (lf 1695889) (lf 12214460470) (lf 1695889) (lf 1695889)) (lf 93696104730988573316399126) (lf 123709890928845) (lf 141304224768221)) (node (node (lf 118209782145171) (lf 125358553464916) (lf 118209782145171) (lf 118209782145171)) (lf 55531042054213) (lf 125909316706469) (lf 3440925)) (node (lf 123705863954585) (lf 7315497029) (lf 16846250155) (lf 3424597))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 1409359877) (lf 1409359877)) (lf 3288719399) (lf 48934106603545) (lf 8389599349)) (node (node (lf 14026940553) (lf 123157785346106) (lf 14026940553) (lf 14026940553)) (lf 34638576050203) (lf 123710025195679) (lf 1720442135784439870)) (node (node (lf 87971199090824) (lf 126459138850916) (lf 87971199090824) (lf 87971199090824)) (lf 8412634141899923931268) (lf 128108608413863) (lf 3457325)) (node (lf 1351717) (lf 1958095) (lf 132507057873125) (lf 3490145))) (node (node (node (lf 319495) (lf 10201096216) (lf 319495) (lf 319495)) (lf 8781505959783715651750) (lf 66526426767385) (lf 974903)) (node (node (lf 14161207443) (lf 15436636262) (lf 14161207443) (lf 14161207443)) (lf 1564735) (lf 123709890896033) (lf 3285391)) (node (lf 6241394701) (lf 44535120437257) (lf 66527500738633) (lf 3391803)) (node (lf 1368103) (lf 123709085524113) (lf 7449960495) (lf 3211631))) (node (node (node (lf 110511187435657) (lf 13087703092) (lf 110511187435657) (lf 110511187435657)) (lf 3959840803) (lf 6510321755) (lf 1007707)) (node (node (lf 117110136316053) (lf 14227767375) (lf 117110136316053) (lf 117110136316053)) (lf 105015575691422) (lf 15772459235) (lf 3293455)) (node (lf 10671579287) (lf 876635) (lf 16175145161) (lf 3342663)) (node (lf 15637815461) (lf 1744981) (lf 13577312605488242360368) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 10200743943) (lf 1106053) (lf 1106053)) (lf 3288686605) (lf 103367511432038939215052822) (lf 974899)) (node (node (lf 1695919) (lf 123157516910646) (lf 1695919) (lf 1695919)) (lf 12752183446) (lf 1135030266232520908) (lf 141304224653501)) (node (node (lf 7896026205551422750854) (lf 138552693194836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 55531042021381) (lf 1044961022799544484) (lf 3522847)) (node (lf 1335331) (lf 14832771277) (lf 7584194667) (lf 3359063))) (node (node (node (lf 78582687194285503361908741) (lf 15301640199) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449468967) (lf 66526426882121) (lf 8389566565)) (node (node (lf 7674638256168252833928) (lf 136351925076026) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11585104751532957843482) (lf 1004422578034032798) (lf 141304224751841)) (node (node (lf 3959644179) (lf 131956831289446) (lf 3959644179) (lf 3959644179)) (lf 98530627489893313900199942) (lf 1044962122311188646) (lf 3391797)) (node (lf 3557072901) (lf 62128917192781) (lf 132507057823949) (lf 3391845))) (node (node (node (lf 1368199) (lf 13892780056) (lf 1368199) (lf 1368199)) (lf 401425) (lf 6107586587) (lf 13872496543863466164312)) (node (node (lf 3556941843) (lf 16644595832) (lf 3556941843) (lf 3556941843)) (lf 516143) (lf 1013431976714698912) (lf 3449251)) (node (lf 1279072873855746060) (lf 99135754527523827993837576) (lf 15638257893) (lf 3350935)) (node (lf 15503515811) (lf 1728595) (lf 132507192058031) (lf 3441009))) (node (node (node (lf 139277) (lf 116560312827956) (lf 139277) (lf 139277)) (lf 3557187605) (lf 53332555767885) (lf 16980599003)) (node (node (lf 1237015) (lf 15034081376) (lf 1237015) (lf 1237015)) (lf 175926021586976) (lf 15772442787) (lf 3227925)) (node (lf 14966579351) (lf 1794253) (lf 7315742763) (lf 3490121)) (node (lf 127554490237064) (lf 102762974708232082422267924) (lf 141303419347121) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 12214255623) (lf 1204359) (lf 1204359)) (lf 7315267597) (lf 122060220809414) (lf 811091)) (node (node (lf 2214731785) (lf 136351656640566) (lf 2214731785) (lf 2214731785)) (lf 450585) (lf 6510338139) (lf 1153060609606910140)) (node (node (lf 84628054144109948558278664) (lf 131955757547606) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 125907840344261) (lf 61029942616163) (lf 3227943)) (node (lf 87650737709102135901454371) (lf 8707854109071898083468) (lf 62129722662989) (lf 3490135))) (node (node (node (lf 10000375941) (lf 16107044871) (lf 10000375941) (lf 10000375941)) (lf 11879702695) (lf 66526963769429) (lf 7852564533)) (node (node (lf 3422724115) (lf 1695939) (lf 3422724115) (lf 3422724115)) (lf 1126004373065261226) (lf 53332555735073) (lf 141304157634784)) (node (node (lf 102815008776339) (lf 138554572243056) (lf 102815008776339) (lf 102815008776339)) (lf 7896134315035445444742) (lf 62129454243941) (lf 3359031)) (node (lf 12148056227) (lf 62127843385361) (lf 1135039063399416012) (lf 3539301))) (node (node (node (lf 40133315338245) (lf 125354526933016) (lf 40133315338245) (lf 40133315338245)) (lf 16174686383) (lf 14832853147) (lf 2040040)) (node (node (lf 5704425477) (lf 116561655005256) (lf 5704425477) (lf 5704425477)) (lf 4228341791) (lf 1153045214430625952) (lf 3547567)) (node (lf 4228112411) (lf 128106595147913) (lf 16712016103) (lf 3473729)) (node (lf 127005875298467) (lf 6107619411) (lf 1076488969238724782) (lf 3359091))) (node (node (node (lf 13691388045) (lf 126455917625396) (lf 13691388045) (lf 13691388045)) (lf 12617949348) (lf 8389402717) (lf 2072701)) (node (node (lf 84023517438318590189256710) (lf 15436734566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 811075) (lf 59930162274341) (lf 3277079)) (node (lf 270367) (lf 1794243) (lf 109412288176133265261609002) (lf 3293515)) (node (lf 3959808043) (lf 120960574963908) (lf 8892402629997261095088) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 13422362631) (lf 1597603) (lf 1597603)) (lf 1351139265060618252) (lf 999917328870719638) (lf 2056419)) (node (node (lf 5436219409) (lf 109963645616186) (lf 5436219409) (lf 5436219409)) (lf 991285) (lf 6376087639) (lf 8255299679)) (node (node (lf 720660063086346376) (lf 126458870415456) (lf 720660063086346376) (lf 720660063086346376)) (lf 125907571875973) (lf 108203214755541699262988326) (lf 3195179)) (node (lf 11476983971) (lf 909391) (lf 7584194637) (lf 3342687))) (node (node (node (lf 13221798021) (lf 16912539772) (lf 13221798021) (lf 13221798021)) (lf 12819226795) (lf 66526426865689) (lf 8121147479)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 139100906021045) (lf 12986944728738332016672) (lf 3195139)) (node (lf 119859250946194) (lf 44535120453701) (lf 62129454243913) (lf 3227961)) (node (lf 15369412773) (lf 123709085556937) (lf 7584211051) (lf 3457383))) (node (node (node (lf 10268778629) (lf 138548666662936) (lf 10268778629) (lf 10268778629)) (lf 3959857203) (lf 14698569883) (lf 8389615723)) (node (node (lf 117108257235091) (lf 126457259802696) (lf 117108257235091) (lf 117108257235091)) (lf 105015911309471) (lf 6778806307) (lf 3162383)) (node (lf 86441664369572614550798358) (lf 1044945627757707400) (lf 16712016101) (lf 3178821)) (node (lf 15637733541) (lf 14295916691) (lf 62129856913489) (lf 3252619))) (node (node (node (lf 647185) (lf 102266795671606) (lf 647185) (lf 647185)) (lf 103366241058964) (lf 8389369933) (lf 1711436586065690716)) (node (node (lf 118207768879251) (lf 16644694136) (lf 118207768879251) (lf 118207768879251)) (lf 1859779) (lf 107598678058756990325784612) (lf 3195163)) (node (lf 270353) (lf 5436448837) (lf 15906726059) (lf 3244369)) (node (lf 58827831861283) (lf 120960574849172) (lf 974965) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4013802b004a000c398844b08f6272a51bc8950e4a224a51ac90b0e4a24224e5c9cb026a086c12f872704e61b443994a3387420e8c1b04a3188e61cc60a787070d9e1cc43c382730c360fc2386c6d70e1928be3fd8a2d8fa61c9a4f2c8dd13ca25f413d4a2b8636277c2874a298f9a289e3fb87ae944b0c6c09189df0a1e037c0dc8020944707cc0f88199038928860db8276943f24d43928930941b168c23e8a0d0441287617c82ff0a1d286e1b0835f071a0ca250cc62309d2008406e80c8942f18ac1f98473086e26aa50ac6cf0f49277e31184e913be0fea509c42514230f441f74a0f843628360a787270fa61c22505c33506c1282619a852e87e711cc21b83f2940f1bcc502c7f10dfd1c8e3fb87229407037413c4a0192ba27fe06e8122935713043c2c9ab0f0925e64bc87ae93fb1c1c0a749fb8e5e1d4a4fcc02113ef037c09149f58fe21c7a4f9c4a708c127c643d89d11219272e03e80050e3e27344e549c980f601f402a8285139127be45c802093db0f4431a861c93d70f141b049e990d2279e4e888d693cb21a40df88dc93c71abc32c49e1878a135a4efc0df004127761ef80c88e4b136c2cc853704421c9427e49db916a20844ae49d984421404392c72513af1f9c3d849d5913a206c01049d391ba157447049d181ce048a4e7c561037e07ba4e6c367026608024e5c7730dfe01fc03d8007000604d40fe836893930014001800101ea072437b87198f921c62278c4f10ca9271e40082ee938b1fbc37849c3934a1e824e0c08106d21b843f88772937f0a34148816d021926f62ad8650937712241fc49b98eb21e9e3d487a6936f12ec4d6c7f513571fdc3d1499987b6106a278c4f111ca189c471865709e2239431788dd0c4e157c471499792ea1f324cac9a50f95262607483fa8a4b038413c44f18a4a212c27882a111c513c6278855f136e21a427881bf09e226dc43489890a4a212c35788db030a1ab447086010bfe265c27288df04a2170417788010d49262641088b5058e0b2c44f8671057e09e413b82b901822662400c9891001149627886030c0217fc4ca88db0a4a0b1c4d588690c5a238c35688e1059a221432b828d051e14d42a581c7020a237c46c85c109361a8c4d1851c8f7b1f9c3de49ab8a4a13c441088b5135a03744cc89ab04ed26b613c89ab857e0b2c44f4525932a149446d499589e2208445a86af11c618ac31688d710d2039c24483f907be26aa292c995136e21a429288e30c56235c07383db1359149627886010bfe1ab447086570a96237c2e086a510021b643a88524936f13c431688e31353157c32b47398dae1ce24cac6010bfe236424d86a710021b643a889a910d218b44ca88e2936b094417749af8abe14324d4c8d9135218042ff849b0d4e200436c87a1135e235c4d9c421136311cc0c184ba935f039c4d6c3f90d2209e24d4c4f1104222d44d488e30c5618b446b886907be039c4d5c99904f526a630085ff09361a9c40086d90ea2265635688e10a4b09440c182ee89e3180c30085ff11ba18dc314863510d2238c46b86ad0d5e238446d84f10c420f6c1ef899511b2126c292884b01ce09e413d8691057e069c1ff889f0602166416584fd0d4e1eb44d2c8031001149646c849b104204442168297110a149416382cb051e227c08682bf02ce0ae2292c297110a181430085ff0d4e201c3678793081603bc4d2829089e3237431a88d70c6e21a445a852509e2212a292c0e707f20fec348848d064e00fc13f44f19326237431488e30d5e236c0c286ad11c218dc43486010bfe13c412882ef0ea21d4c36c86cd10021ebc35286a70b82149446f49a784ee09e4070895c934b180c30085ff038e075446f85c10a3a1a944d1c7bd0fce201a278c8b5058e0b2c146889f03aa073433882bf056e18942c284f08d0f19c431245258c6e21a431488e30cae265435788db0d5a238431a88d70c06124c24d88d9082e149431286890d0e09dc1fb81a70602166427e49a18fce1f924cfc4e50a9e14b24cec9710fc1266e2e085e4933306ec0e18020932f14343478276932b14d432b4993852e22124c8c1d5051a14bc29884eb048a17524c7c40b131b201c4c5c7e70f2526264018750930f10cc46c47358dae1cd24c2c3db082d260e30e867d0fae200c3f9498181be0f7c1fc497d904222d407380e301ba0084274850f12fa14324bfc47d0cf925f61c9832492f7062404846db8fae187202ec08100ba1b7c3f786da8dd31d9c365c0810d961ba23c5c47709751b4e369878a92f31fdc3a949778ea625d63fb87f492e71eb44b8c8030f711cde401873692df157412c81f3014e17f24b6c5650ca525ae3f287e70ea91b160a7814b00e204bc096800d01021afc3f886e08d87003436286c292d31f4c3d9475b8dae1d6a4b3c7f70f092596241848b06f9258e00683690d861f7c3ba496189121a524afc7f50fee1f8a397c7f70e5d25760db81bd0041256e2a981d503e125660cd820706f30de401043eb87d618141f9495788ce125425d495592aa10ac22088d892ab244421788da92a710ac222885292a3240c2158904929f0c6c1fb494d911a10ac447494b9292249c29e89289293150c29c892e928f22442a18894928b09dc13c894381ba038c0db802092830a5414c887a927f206449ec299107924ee14a82971081) (q (ReplayFast.packedGroup 6 0xfe2392c9a50fe51c2e0f8819903e51bfe2b486568db3074404846c784ae07c2320c6390c66243a153c87b0c72243212ec73110de18d443a4089837207ba03fc7f70e09001e4e4805700aa01fc03d80290056001c00180010112212c12e85350ab215842b4885910ae1ebc42e425d80aa022412e8841054e008c40888490cae217409480ef00a6269c52a81ef04f6038401081cd09970a6442144078b5a1432153c08900aa00ac01380970136195c42e8851142e215431580571096272404c809300fe01f403d8029004a014c002800300020a6407a88430de61bdc36086c70dfe1c7c3b28407078a132c3208463029e283c38289cd0d9a04d43a982a705dd190626684d702ca062a265c6b110be11f432e814f0e1619f2203c0ef10b6101c14581f10472096a203c0070002075442c863d0a7a17042f387cb0f9e1b6436787b90fca14843278407065d112e1c983910d290c5e0ea81ee84bb01540448657053e2172044c057062e022422584cb0a6a022418b809700ae015403d8029004e00ac01280030002157c2ab88dd04ba237a265c05701120c5c32b844b853e238a044c317053e0c5c04b805500f600a4013802b004a000c00080890a6a15642b08569126224ac12ec4db0c6e13fc3d887b30d9e1b443838733029e09cc225825d04be04d450380f4811303bc04980530c820144044883d06c204940c684cb0cb11906029831700461c940778093024a2934320818d02c628ec4f246418046014c0778725149a0c5c0928a490c8228cc1358093030e02440e58a2304720a2c4f2c65713b30a5444b47318c6e18e44834725862e015403d800300022764392826b004603bc029812301da006c39849d984d6008c0778053024603b400d86390e63195c4fc4725852a1cc452180f4862f272402b805500fe01ec014802b000e000c00089d9062e14d439288690ab2158443b88750f5f18f426d862909fe1eb43d786d90d9a1ee43f1851f0c9e101c07b832f0dee1f243b24725862e14d44ec89c901de015c014802b00a61c940278821139e159c2ac8a45106220e441a863d09b6293c3d686d90f72170428e4725862e2764325812901de026c04b80570126009c015805300461c9445a88d5143e235c50b88db12bb0494091818701ba0244010895d039607ac12b8235034a13a4276856a8e4b0c5c2b085590ace0264014802b004a279446188cb0e4a231a4f2c0ef00a60494012802b004e00a404b80990136276418b85670ab215844e889e5030e048c06e8093004600844ae89ff145602440e581eb04720a2c14c8a3694570dac1d083a306520d6a4ffc0ef0126014c4798091039607ac14c8239051622424f2c9e513fe285c51a49ff92421c9448f49e593fe241a18bc0ef00ae014c01189e513b203bc04d809700ae024c013802b00a6008c18b8a1d10d1289636687e30c9d287e07389a714aa09ea50ec8d5116a049409180dd01ce00844ae88d703de285c0e5897311b5286619a841a928719742d1867a8c830c6c51581b90042037c1ef83fa862f03bc02981250046014c01580270052024c04b809b01de27244ec83170c8213cc511886d128628640c38a1f012128660778093031a058c50e494390da08dc048818710e6285c4378a4d039a250a320c4f313a2291c092812301ba29244ae802103de072c3208973830e0242320c62909e6008450d81cd039e0cac3208a17121218f44b946418c52223c48f864112e714e426d8a4f12e6147a18bc9d9025203bc04d80970126009c015805300460c5c433886d10ea28944378a1710e604940c38091143208dc50fc239143b0a2c4a14a1983e207444a1c29910c10c5e4e88a5d062e250a506c2991115251614c888e862f06fc50e827b01ba04944e7823704b606fc50c8021128a143c286819f062e17c42d685a706c20b0c1d1809106fa058c33a82bc928723cc4838a17123a049409181871286024411b81ee93ff285c48e49d98132015c014802b004a27644ff8a3f11c52806331867c93ff159c2ac85610ad2287c49549d981de015c029802313ca27624f4c6130cf9279640e804f00a2205441089cf13a2286a4ecc02300a60094013809300ae025c07789ff013200a44ec88b510d2238c4f4894513ca28344728a0104ea048a500c1ef046e096c4f8c6ad0ca527964f2886893b3014c07789d90cae233c500887a928721d4461894293b3008c02980250056009c0498057012e03bc09489ff0132015403f807b0052001c001800103de08dc12d8a5b09e6195c47f88cf10f627c450689d10c6a24e413d827701ba0afc01088af039e04cc49884db13b216942c983690ee61b0437980f708020cec50d4a5b8cae24ac467887b13e2286428685890b5a088449c872708fa1b44384814e93ff07c40f9804f0332296c45a886913fe008252dca5b144629760f8804f03e6048c06e8a4912b9296e0f981bf0cae21ea52cc4cb031928be1108a2f0cf5295e3e987fa94ab257413a89dc94a70c6c2874a51839a0a42527c4db0a7213fa526c9f714970084524c2f905f60d7a523c36b116e0e841d1832906b92916314862b10ea27444834a438fe21bca4fcc8cf13f22432520c7b30fa61e2251fc55f0aca155c46e88e10e4a237a51ec02114770734145470b8e161ea43fe4a398472272e0b180908e631bfc04c809700f6) (ReplayFast.packedGroup 6 0x12419743bb87320eea07cc04501f103de02280f6864b0be4192406d809601b21e6c3a107990436026810c821f0134087410b809a042a0ecc04f03b12546558895089570e9425543e585fa0f92193c2f9064d174e1d385d28bab0e9c2ea44af874a12ba256c3a509590cee17d833a866f0bec19b45d7874e175a19cc2fb067129ee0258a7a82d70e940b54acf8b82136c28e4a6f866a29ba372c6e501011afe35f800c959b1d1c3fb88048e9b1d743a6474590061d1251cc0a914712a6627481a48f8f041c14747738a82193a36dc8030db50b8e33982b685c30b8c04582e08b970da42e587730fe21f1a1cac9a50fc100de0328a99024e0e5401b807895971a8c24984169593109421f8852958f04241474ac5802603b2532ca650cf92b0e082841c95830244145c04d009e0a2a55fc95f0cf12af631e853d0c9d2aee09d82b89573128424f89c0956f071c0f84ab589720cfc20447c98cba19f2372c7c90dc92ace21b843f10a92ac621b842512212abe453849b11490ca617c8328953f2a7c1948362955b0cd420b4aab81fe1062554c3d107d928961d383a30a611fd651287f48db30a3c14681010db12a861958aa0954f03f408f4aa5858e2a8e2dd86a495430c041ac4a9f85f20bec1ac4a9d820a049254dc78f0fc1282e0358a0a953301940574a97874e0e842fd4a958c260fa2549c3d108192a462d1859d12512a3e272852a8fcb018c3f24a8d8c3609bc1f74a8b83821432544c25900d207c2543c28903e12a1612f8272892b0f5c24a840895071fe433c4a818cba1a9a3b0c7df0ec129fe31f85430c9d1b763ef86dc942b01ac1b14793897628543c94a7d883610741f084aa94f7028c018811d00d91de63bc836894f3195c32a85630d7129de2c4869a88c3121423049cb85220a3c12089ca86ab0d541fd4a7594d601f433e4a7387a2108c18383ef148213e2538c56914df01ac1af4a6d89c2138c4b14a6b8c6211c41f64a698c260fb2533c1c7052127b618389ec94cb01f41f64a638cf6265c2f44a61839a26fa52fc32d0a3d29763d984f894af19e43d9ca570f65296e31786fd8b2a19ea37dc7e70df51b5e36b86fc8dc31b840404a59865a295626d851a949b0ef4040877b0fde1b7a523c75b05dd291611a82089487075414649b99372130251fc6ad12d928f6329868904f128de1d984c0946b041c14847758eea0da24f6c4db09f11f5e26d83d10c920fbc4f6878310061f5a518c105083528ae18385450a05287e06c8a1d88e6283e21a8a0e942f0c1c5084a0f860e0faa503c2c7051927fe082828e93f3153c28649e78ace17f24f2c1cd0519259630f84e712ca1a524e6c31f0a1d1dc63b881c103de14342878393006a0c924bdc18712f527260828290934f153c0f649438d4e1c9433e42b58c5e250a0b3c2b7056a19d40b3813a8f0f12143c349738c92170424d85e708121f2c3c7c8030f1d2576060845788ae04ea45cc5430b2a193c4af867a913b157c3f2c1c103dd1e1e1ee83fc8ee30704191850e8e6712941f084168e4f0f741fb45838b06189238fc25701211c26273850a80c3018418e835e8d7b1af43b883688e0b170424d860e8da318a426d84fa8d9f0cec2ac83368d9b197433d416b82d6117425546c187a2102a04dc34f01360d2a355c61b07dd1aa60e381d51262136c321851c8c1f1aac30486a88adf19a415542838c1e18543534097848608ec0f8407d8ff2015e3f3878680ab058452c402b879e1062014c31b0a15009e1e9846907e100962e085e2800f13a42864001804a009c04b800700020522002ca290bd1000e3b9836880031c2436887270e0a1b343a980550056009401480970132015c42586ff10ba01f403d800500060004177829901ea1bcc360871f059615ba015c733050603bc04d809700ae024c013802b00a6008c36789e71042235445a864b142e236c4ae8a1c8f6306fc13d46cf80a603bc39989d10506001c04b8029004e00ac01280230fca20740278051104e273c0a4862b1062286c38385590d9e20d43d88a4e8fcb008c02980ef0e66274409180dd0506001c04c8097004e00943f288b90042052438286cd0ea60bbc14c82c71476222a3f2c02300a603bc3998283000e026404b8027004a1f9415282830c56001c04c809700aa01f403d8029004e00ac0128005000600040a487070e121b3c36887870e4e284c07b86f30d821c7c2b747e5824603740a487050d9a1d4c17787e505320b1c44e8a3d10fd1f960a487050d9a1d4c16582ee8f730a7c43447338506001c0778099012e009c01287328ecb126c3534733853e052438282990d9a21843a982ef0de30b1c1474283800e026404b8057004e009402980230de21ccc0a487050d9a1d4c07782ef058e0a0c14788848e6703bc37f883d119e048c06e802101de052438286cd0ea60bbc16382830e651bc6003809700ae00a4013802b004a1bc43b247af83a20b7414546598ad219623b2c86911c6195c0a485350abe155c38388dd11be1b3c31b84db0f6213fa378c00701de026404b8055012601ec0148027005600940298023000600040a487050d9a1d4c17782c7050603d437886bd0e760a8c09281230eca03b400b801b0dfe23fc4fc82a7112e28c4145892303a225ca3b2c3e70dfe20f44fc87339476225a2b7c21b044215bc10047318c46))) (q (ReplayFast.packedGroup 6 0x8f61e08396833f08f40cf82068e3f096438f4b518c860cb424d851b097e1e9c3e04a11860e18d426d843d0c920cb450d8a110f061e244b886ed0a36176c1a54b4f8ad223942af892d060e18d42ab893309b6159449b85350b8216641288ad909f12d36180835a9697071c5034b49878a0d8a5a3c03d064d2d161eb83d912c52d0e0828998840b08140d24b418636143c59fc62307f526564ca85e2932f1b344cb85e4967b25a43fd867a9677191424d86a2966319ec4cb85e2965318c4069847d16622ca259cc63107a611a4597cb2f0cf92cde4ca85e6966b041c1f18a189423109c5084aa9884e2aa22b8c5710db52cce21c8a6a82ab04cc0aa4b318ff2015c1f54b2f8ff2015c1f44b2d84ce137c3734b2b84d20f543734b298cc625fa593c5c50a352c963ba84df0d852c8e27681d70a592c863f1897512fd171e2e386a4963f20dc46489c0963b0bd417883e8905f23c4460882f138116f62de851a963713a42884b199202007c00a801d0f7d2126337866d109e00544244b178b5a1a52461c8c30b5a16cc47d801f002a007401048c3925223cc2d8801f002a230a58ac8790b5a21d2589c1c70a392c4631f86c085b70f1426942d985b60b643704849909e19b43378848961f0604260446588ca12ea24cc49909751f4e1c0837f07d51d7e17e82ff0c491af63bc86bd001a1d7c13387d306252c361cc839d097d0e161f6838507dd2c2e2b886a296130f4c099846b16061142583c2c7119d2c1617a82f107dd2c0e1e9844907d905561e98465092e11420a9c15302aa1a9a580c39f073a1a8a57ac669093a2bd216ac66905aa170c3524aff95f22bf64068afb8eb626d257cc2cb1569261e0be84730766261a57bc5c10c861a8a57ac2d70d4d2bce47f869d0d3216a42d8866f0dd12bc6322891895df170455a8aed932a1792575c66d0b561a6a56bcad708352ba616782d10d912b9e3a889a515c12b961838ae38f1225a427f47b78f6e13fa570c66905961d9256fc28d052205b456ec0bf02192b6e4b383ea95b328a42f24ad7821212ac20b4987930e179a56ac7a70fa92b4e334876495a313942a5850c956b19a44674a738eca2232121c52b0a5e090c2ea49f38d46263420449ef88ca11bc3bc48019002233a4cdca270f9a266a4dcc3b50756231a4c3c7d50f4e1302469c3b3086a11cc0c189b905dd1d9632287648aab155432b48cf8c86170435248cb89b6147a41cc01510711ba600a86e8918f125c24e89c0832f07e42718196918700743b648bf87aa0fb201cc0390f3922f62cc8a2a916f155446c48b5875e2702441c3350a56188c20b4867934a1a92424c01f003a1ea241cc01f003a2752015c49300551ba600f801d0f390e6e1f584c106020ea41b1433387361ba4199483584a217a2418c54b09ca20ae287850d07260c92413c6ad10431544328481d80de0ed436f480388ee060c0a547f78c420fe23f8c6cb0f3d04de06f80fd026e047c3d7806501211f7e3ef88ee8fdf235422088ee8fcf1f1422287a88867254c488843310a91f7e21588ec8fbb1f744c3884a8fbb10bc22388528fb71f6c42a844711b51f6e222844110951f6603383c9015d04e61ee8675027212044f947d389be1b6a09bc3df01f604dc064465f8d0619ec236847f0cbe1dd2010c83900411f1641687c48f7f20fc3df47a990221ea23cec83d0f391e6e40c879a8f2f20543cb47d1904e27ba3bbc82b0eed1dbe41a876e8edb20c43b6476390421d8a230c66f08c11b3e1d186ce86fb208c1be42fb80a20bea19dc3a306750cde1d1833686730e8c19c474f90461d3a199c39b06650cc61cd8330865f0e6c197433385e60cca198c2f306610cbe179832e86fb20741be401f803e0df200ac01506f9007600e837c8043232c01047c5917e00823dfc8d300411ea642480208f3b233c010479b910600823cbc86700411dde45e80208edf231c010476d918600823b1c8b500411d3e45b802086ef0ddc01042fb85f6008217ec2fd00410db61b6802085f30be401042ff85fe0082006c74f00191c763a7871c86d31e741b440818f3a020239fc7df0e7d1c5e3ef87168deb1f7c37a46ef8fbe1bba3aec7df0ec5000e3f880028d7f1fc435f46d58fde1b52119c75d0465057e3ae815e805f1d7401747298eba1ca2375c7e70dd51dae3f3876a8dcf1fdc37347478fee1d1a36fc7a90dbd1cae3d487968e271ea43b746e38fa61b8a388c7d30fa11c3e3e987be8ddb1f4c3b64577900615da228c80308a1065e40181968c3b1f7430e46eb8fb61872373c7d90c3915de3e2857688a31e6c22843698eee0da2119c72b0465065e38881968dc71c4c0cb415f8e1e057a050c6eb01411b7e37680a081031b9c04046d58dbe0202364c6e3010100be36a802e801b1b240064a6d88522ad23ebc6350fad1dc600a8770917318bc45c45cb873e172a524c2f714d9286e31a8a7293bf0bfc4ef405d9492286a021c04300b92a363038a8c945718d45154a7f8c5229fa4b2c2ff12c90fce31583f2956318cc5424a898ace2a22230c3dd08c128063198a008da314e436846cf85f61b3a02ac0ab00a9009e3188026942718ac50949cf80d6273a527c629149d072602381c881eb011407a43bd87320ef2189c2f10625128e1ce84a286230bc4188405b8086016a199c04906650cc60248330865f) (q (ReplayFast.packedGroup 6 0x6142168582984311f4532c63114c9307e2fb835d183b0e4c1944c1b8b7614c260cc90f0d5a242a60bc49b0c8a30565408c0310092d6e1e8864909362d6c2e081c7131d2ede2ca8bb718192d6e2e0864517fa2d6c3de80ef100e0a3c163870498270fe41fb80e105f129d6318865d01a629d25fbc29717ed304614b888c981f0a5c4474c0d8c5e165460542d98c8e0b64370849d0d4d302e26d853709f52d7e5af84ba98131c2c0ec493b9276210a600c5950cba3002603c29d10f1300633c864318012fe614e8bf8980b15e42eb4c0392ea0ad2600c5c10fe62ffe4b88bfc96b7126c2e08bfd0f821ef4395880716b6102a169c26505a60a1a5fec4db0a6e14725fdc29711312fe649d886097ef094444a4bf58ad201ac0f94bf380d207ca5f8c2bf059622ba5f7c1d705212fb609080310249219e249894288a3197432185c10d9a265c3f982e910cd055e4d2878f0cba191424f845108222a040ab80f497d712bc26740a583da02940f74be9853a21525f3c29d10e52f960c1865d0b0711dc4db40c7851a091414880c717ca160c2ea4be589d617525f1c4e5038206e417d852e8f0b1e1425c4be18cba19142ca8545116216fc2e1862f0cf62e743f983ad076e269455c86a696bb1ef440387c10e56191420486130d4527ce19686450852126c5ae86110c2e27ca5efc8ff0b5616cc3744bdd91fe16c42d486e89633156419a85308ceb19c433a8b1897b706ec13b4bd987de185c27c4bc188ce125c25d4b2589ba2c92236c46d17812f5e4af86cc97ab04040924161824e05840914bd383aa07c4093812302c21c7a5e8c505053e22ba2e6c5cd09d614b25e7c3a90bf52f364ce8520979709240f84bc987b60fe2599c537103527a64ba896708e227a45994bc5810a01b25cac6a7138612ea576c3db130a26644b9816f07f2114c25546518d661942458caed0d49206e46785c115d9141640d88b10a0a195c29a85570aca2e5445588ad0cba2f1433d89970fe60ba44d288ce978f1c945404b95903622c42b2855f172a22b25e2c5570aca22ac5e1c5c111592f06330867c977f1eec4b383e8977b152c32b49bd8d6626f25ddc0cb00a6049a5dcc70f0f112ede4eb8bb695cb136c5724bb78ff21b325a9c3d7093e19142e08b52976b0b3c5d9c2d113812ec618083fc975f170c2df89c094eb0f442388a74936f26dc33e4bad806200ec0f74bab806a00fc0f7478b82fa1e2a4bcc97905dd2ea62ab8530974f09141724ba5858609da5d1c5650cad0d1e065827a82270d1c08983ea9743071c2904b9f8b221b325afcb5f0f452e762ca854514c52e6e39286cc816702cc07a46f58dea03d25ccc419052209040b882e4972f154432b4a558a6e190c2e08a54959f14dc5674a598c8a170452c4b958b2a22a25c9c49313092afe55f864e96db2db42044b918c4628c25c7c4770f912e36073827a97170c0427c4b898b82265a5c1c6990bda1a6a5a8cb55081d2abe274850f0a1a16cc1924987876612fa4b9c41b082e05bc05f810a916b233c308851a9037195435688ad15aa229c40d8b851156195c29a86ff113e0ce41d98973116a21fc166855f1152170428282510b32179c3e587cd134a289c30789ed0926261445148b595aa195435688ad170a22ac32b85350dfe227c4b988a70766206c19c85c1114222d453e8105108a061412885e7130e1f5445187a7130a124c25f4a7d883a29f40b88ac692e7229432188a7170610a4175853f114e0ecc32185c1114a2abc1968b5105d2185c4b9498f851a0a4416380ef131e183a5c3c1d505212dae5688b6b0a152e162ab8656970722944538429155d2cde16785c3049a2cdc30747858f0a0fa25bdc66516f52e061e8840896ff09442f34b7d87b60fda5bdc66713812abe2e088a7114a2abc382832d10162024395870f08122de630b851a96ef13ac3124b7581ca0fec01a8122916b110c21a88451686228a1dcc3b911692dce30b850096e325c428d4b6f8bfa17cc11d85d696db184c3b24b6b807e0c925b4c5570ca52d9e1d98b6296cb16642f24b63886a13025b0c5350ca52d7e4b383ec96bb146c3e087bd0e56201c2048b5b8c262cea5acc66d0d2d290652083e8907311cc1d98435030620e25a9c32d13e52b2e35084be8a0b141456588af0c5618b4451886301ce0a844224b07960e28ea565c5051036195c29a85570abe15942b488ab115222b444f83390c5e18dc31a88b110c6228c07388450b3205ec30186010bfe195435788a70b82110c1d985e316a21f2c45289a507b62b2a282c505114618e431a8b5310c52d5639587c095ab1abc32a45098abe194a282c505115218dc431850907be09ec51ec1bd036e275241cc4c115aa17a2284cb55115e1414454862f116218dc43183f904f21a4432a45058a0a218c31988b10a121e1e1ee848507f114264508787064220e4273850510c618cc4588b5916aa22bc4d78b55115e1e1c28486568f0f1414431863311622d54457878716b228f42af850a947b1e1c450862309ce28f41fe4b59914216ac2d988388a0b141413d4b5789ca14ba282cb55115e141413c4b558c5a218c3148b538f6222a251ec48d107125de2ae84068a0b06ec0e189d507be0b0c4bb86250a0a141c329869107f925de51e868d0a120ff21e0c2ef0bd21c443ab439784a2167417789770cf5) (ReplayFast.packedGroup 6 0x156e1ba808f040e067c0cd855a994307b42f785088ab7156c64fc96d0bde07b23f7c29511111dce46a87ef0ee5327606e80e30e9d26be27489ae800b15141d980049937170464d8ad910e5326e2e08c7715b3094456c4c75924e31d448e4ad98b32310c29b8ad8935f06e44d74c99864a143a605cbf9137e02424cdc99b1815325e0eb828c992b19144384c938ce61752646c23b0ba931a62e08c3098bb24ac49a85951271312e32e8764986b264c4994c01922e16544894be390f2233c43b4a7394e6223a45fc5950a05033606688be92bf257c15a4abf88e210dc55f4b5b848a17e22bfc5a70a190b8e2bf82e295570f8c55540f98dca1bdc07c4a6d859a22424ddc47d07a2108c532497397f20a340d2823f05c9042e1ed898512e605bc6298011021512e6311850a866310845ad4137802e04da102c3db1375056e2778204813b11c4318865d0cfa1fcc4d28b3b08421e3c1e88645093610243fc805707d21ff43d38a6d0eca08c4360815b073e011425d84b9013a1b243ae833106fe1b543bd85c107791af617886bc8cff18bc33f415787ae055a4c7c645131d2f6631a8c4a97a7154c5e94baf8c9232325cec2f118d126e61ce89b896db19145b64b538c6a2f62515c63714552d161cf8bae87730e641dc4b098c5e2e7255cc39d157119ae3358b08918f0e744634b3d8c5e2cf259cc62318b928463178c00869314dc508417d887a05f2089c34902252abe0098aae963f199c5a949e98c6227a217ac2f51689272e47c8b1e903b060440e47e5989e272a3b8c7e50ee129862a78be2803300645304a598a6e2962330c661167105563358154832f099c0cb4b9f8c5e2e7a4f6c53b13d92c462b08c3485a7191c1694839822220e2457c42516210cce02483328dd323fc37446758ce619d2367c0510d9d0cee028833a8673014419c47678a0a22ba2dec3d307aa00343b38779065e16f2648c0bf0249323e26d863507a20cb421183070a3e2ee65dc83ee991b108c19683d10c6a136c29d830709fe1eb43da878f0e261b4c206834f07de03bc0298c8b8196048a44ec05f113a07cc11b81d89913038c643c1bd04f532163d684fe990709c427f410f82c2043a02ac06b024e0d8402a81228ca315943284c7f81060194087812498f318dc18481b509fd31de434899310e131d646e89931225319e48683db1231318e26d853b09f531862218429086a217448c8b4312192de629f832d0f1e25c45bc840c818f0a740634c459262303e0ea8b56818f031c5b5c2a110f51f962b087e48e130c6c2b0870896af153c5ab45798b561a5a063c29d018d090e272852b04860dc42bc8b6a866f014419b493b814a01b40f740c7935221d4088893b188a031c40a83b308860cf42588c0f02fa21ba4dfc1d105ba0a32063c815067a17644388337132621dc2ab81d50a62031c4df4c5d87ee0fe401e80bf05fd2c4e4b88b130519311637f8c44988718dc0d885991815303e32b83db0abe155c19c8aed930a2b5c1b7845313572f245a383f69277044449d4839907219524c9c53f0b8227ca41ccc7f127620e45d18c750dfe264c6078505170a2bb20bec17d08e626ac608c0d31439303e2a281bd04ee09ec15f80e917f6317432e85950c5e296c21e8c610ff12bb66318c670dfe0ce44c98ba318ea1514334829715f22014405880912ea1e9c3878a5b14b2226460886af181e2bb40be84430766317423984c090732e8c49d86ff10712fde27681cf0a5920e663a8993052e31e463b86b9181e310c632854517ee16641e0883905961e6c2828c81857e2882621cc7504ee1a3c15f8ad117ee14146318c4315f131de4c986af17f631dc63fc9a918c931f629f8c7b8b3a114263bc2970a8a1654317845118ed31e614b8c75034e06dc0df879b18ca2fdc2a285991072303c3578bfb176e31de5c28892907331d425883c10d720b2c2828839057e149462e4c75852e2252639c53b1195298600d8a608bd7075429885eb03d931c61f1810705220a3c06481d118df05a41724c6d87c6041c20f4b0f876a2c3a635c3b5097d297e29d84db14bd0a16142851e98d30c14184896298cf206414b881096db126c5b64bf9852205b4146493b97f224ea632c2971121318e14b889298c3275c02b830701a62f6262fc40d0e56187262ec2971115316e1f28624878306141d983c09423034c5084a2b8a8a0c1c02b89d717b209c451549ed8c6a27b262cc3df04f6315e0db81bd05f926b623b818313593156144841e8cff0fec1fc830108c613e43d9867e98a70fec1fc8391064d314614e887c989f01340278290935b13044d6867e989b07b4052825a989714ec26d830700ae275c50784ff1893032c623c1a704f5311614e8868981b2d542064b3d8b2a2cf4606468383da00cc0f8467f8d06180433f4a75885a29d2621c80d0eb60b2c0c282ee988316743664c3f853a21ba61ec29d10ed2cce32185c10b2a14dc59985e5058e1f2c1468971038e2ff261dcb8510b115de26d864312e219744e086c90b2217142bb87170a4630e60c981c8986f190c16785c90d4930d60318c33838207ca5afc18308e62d7a599c65d0b2a2cca618c62f0b2a265a617ca2909f530b60698c209003247c40082ee976f18bc5db4c2b8ce20afc15c4c29837a09fa203c1bf080d309e49286ad1241309617589b69847)))) (q (q (ReplayFast.packedGroup 6 0x213c043855f0ad223cc1a488d4850f16dc48086af010e0e841d2828713c62da426688d50abe23dc2318489065a23cc4748a55060e108c1e88635177d0b9e1738cb086d70ecc18383d10c6a1e12173c27d083e021a143c569146509f604385b712020e8c1d288ed130a23a437f86551352195c46a86af11e614d42ab88ef11ee023e1d985c10b3227b451485e2811b156c47f828711420e9c47b8c9d111216dc1b586751202023c04682e7052a21b415f837504fa1a6a20fc9930a550e9e2ad88ff010e17042db89010fd21c441d386af11de107c295c6ff11a9107e043853f07662dfa1d3c55b0caa23fa143c55b11fe19a43f089a50e6e16dc480808707460e941d382cb15f21a9c47b8c9d1752155c44481c70a560994143862301de107c4f188ed093623ba2adc29f10da156c4ae8cac86eb16dc48082bf010e17641ba836b195125762db8901010e17641ba836b12ba228433a82bf0d3632a613b81bf0b6925763f089a5054a25722adc29f10da1f844d2855b053222244aec8a1010e023c0468af905ca290c47b455b8b6e240415f836b0cea023c04683750ab609e4103895d0575329e38b8ae898d30e8c1d2841c944b156451249af86020d724b6c1bd14ad230e1d183a10ac225b22dbc08704a216dc4798caf11ee1fbe29b8c688b6f19dc6548ca70fde06fc461855f010e1764047837506d616dc62689af03b132a66548ca7111132c65c288f6995f329c4448299170a23fa653c7ef010e32bc13d82510b3a06fc479862f056a2ccc3fc88f713ae329a657c087195e14d451288f70a7a195c47f4a2583aa2892657c7ef07460e9c65788f703aa3274299829111fe13b46584caf810e167412885c11666265c4798627135223fa655c53d18f523ee12888fa994f0e8c1d381d5144a328e299853509b2311c27d4c9f865a10223f7c86d010e1fbc1668889194e23dc14f82e9194623fa3f7c86d0cba021c64f88cf11ee1fbc653cc9d194d327e32e886d0c66021c40289750cf60a7c2ca8c9f11fd328e5998c9f935223ca64ec1d50aae289260fcc1f11d932661e7840a983f0e8c1d28ac297af0b2c4e3c9c715692a9e1ef82fc951f0f4424d8b5e94af038c13f407d8c620c1c2ca83e900fa19e23c2c4730f0923ee2ce89969187152c547474f81de103a043c08711f6159432b808791fe021c31586290c5a23a40f3c8f310da0a8442781e581ce1ec20d1c1bf12ed021e47f8ca103ce0e9c1d081a311f6021c2fb88ff07460e940f288ed083a041465641e5920228cc46a865d05320a7c444886d03ca032c07389bb11d107960f2812301fa09ec0de81b70e9d07960f2827a8bdb03f414841e7874e0e840d188fb010e17cc2fb88ff0d62079c14f82a110da213c13b8279144206f465541e791de0924047808d05320a7c150888910da213c15f88a105ca0b2c0c182ef0ea2269457089ff11d9021e47f81a311f6023c04683a1074e295c48080870d6217e414c829f05422224436884f03ce09ec13b80dd01c60afc3a782e513c909f6047808d06ea0adc15c820712ba066c13e408791f6021c2ae88f2810f23ec47f863b053e21b4477853505320a84444884f0ace17b446a864f0fc6259c04380cb01ce28744744087811a021c13d81b7037a07a40c688c2952f0afc13c4a5791fe327c47f88fb0aba154c2b388f311ee23542d182b50ff20a844eb884f13da318c47481a71719230e553874e8fbf257c32745ed87460e942f64773891213322f6cac30fbd17ae51389ec86e718bc2388a5713d9068e64c88ff06e6068c64f437386e60dd43138629118624020d1c8fb0346326447f8a970bda17bc2c4837306ea17ac48085ad11861ac4347863b17ae1dca519c06b14651dce1d183a1074e0a8414c884f1112075447b827704f21dcc0ee81bd01ce307a5ebc7e3144e0a6444481d519461b4447b45eb8bda17bc2c4837506d619dc2dc8bd7037e23fc31d8c9d11aa06fc1d18caf0c9e150414c85ea995f111c21d884f171a23a264ec1f300d632822f5c8f70bd6222254bc8fb0346326447f8caf11e6157454b81db053e0a8414c886d109e22240e68c9d04f532be1ba836b09e616e464f8cb3038e0e8c1d285350aa6159c0ef88f711aa0a6431e8889039a09ec0658caf0e9e038463688e9191e23b2659ca9703b6023c046827704f60afc1728299111207341478cb1817e1d3c657c0e3194132b614c8888995703743a74c9991f6326451f890099330dd41b58677135216e2547c3a3074e2a3a0d1c58911f60dd41b581a3120216e464c81b9037e07043a7886d0c6632ac47f85090d6623bc36687f3134a0a544448a3511da0a341638c4a995706fc64fc29f10d932661ba836b0b72157464c886d193e23fc0f7829911120a4413d811b19430a844274c9986ea0dac2dc855d053e328447f496d86360d620d1c8fb034625b464c8889147e32a614c88fe9933023c0468c989947069c0d8827710d93266172828c92db32a44b6886d04ee06dc6518c9892db25b43568ca699531a3c15f886d12db25b4653c29f11fd328e338829f10da0aec13b81bd0e9e030413c41a391f6023c1ba81a30412328c1034ca5857e09da651c55b193328fc47f455b853e320443641a391f6023c1ba836b040e067c2dc80130336068c2ad88ff0aba0a7c150886d109e09ec4e780e71931) (q (ReplayFast.packedGroup 6 0x2034405880908ea119c3ad874d0e561e9c38782ef055a103c2048181025a02ec30b822682a3060c24d832d107623f414081110f5e1bc4406880b10121d6c39587a70e1e103c24a8409030212fc0f3861707b20ea40a882ef05a21bd20a8c993126a0cb441e883b119a23f414081110492089c0a8809100ca2adc2dd81a8956f0cb44f985230a6a2ada113c0f50de61bdc00186e50b8a089c29146f18de2060c4c9893509360cb4353860f16da18442dd87990f2a1e3c3ad870f0f420bbc25f8249075206a60d485350a7617dc2d6892a8353299c28f415f8306126c196840f0f321e3c3d08bc1030212ec0f3815f05a233a20afc7350d4e0a0c30786650b9227043ba815f0256051413981a9035e1b0a674c2cf13822dec2e28b3a99cf189c316887c99af15041968cd699cb204c432886b10d221c419685410306335c32789f30fc21fac2e285c90f1e1e9c5b684950302079c5d94ce3853e21ba3ecc2c713fd00e603585670b6e1f64385803903e5230e14588c305252f0e29a85670c9e1f844d286a70c1e19a45e14ce18f421e943c789a51342102430785190c9d337e3528c370b8a231a60dc47303062e543098c1a99bb0a7c43b4cdb819626ea520c4db060e290427f4cd988fa1f2266bc80b100e1cac4d084090c0a193a3c9c32d030611cc3c98b8099ab18d44954c1b8c72306a37ac6f515d1334e14f887080cf012c0334aa38cd22a8a668c29f0f2d333e0ea829101fa04145fc828d189e09e413d82bf036e06f41728ccd85fe332e12286ce9993126c2c1c1830b052f3e1248bce998f313c662c2bf0ce209e406e80e30ebd31ae14f887296af21c44348337130e2d5c3d28875134229fa503c55b03d51d960ea8a070ec906060c08c6a998705dc0bf86c89703126c5c04cc1808a0124549882884c7098c07a41d7852219c462781d70ebd05e60bc84ba997f0374071879c948f28dc52387aa80fb11f403e46c189362b4c4c686c0997b126c5708805101625d439586c1121e0ad44834cbb80ae1e9451b4c8d8a5e14c42758c8c997319744dd4cb7893632c60c18cb0995b190448d8cad121d32d64898cad893632b2659c49b0a9718e465642438a96090a658c65d08ee18cc4db4caf90f624341538cad87a2306a654c1b7037a1e72650c27b037a314a2a8c6570caa154435c416b87c6041c0b580c8993b075427681b712e52f4e510827917a609da5bbc66d16ed28262768a08806700cc01f835c992b0384074875e98d3257464a4c1f8aa614c25bac10516862dd417d4c1b81b22d7a605c48d15af005400f8ad692bb18ec4ae4bdf83aa0a4a5e9c03b0f392efe64b879c9753191448b4b7f8c8624ca5a3c0ff02452b5e00e87a8958301940484a1b8196166450d495b8b6e256a53ec4870dd128260eb852e8113073404446fd94121bf251cc085031928ce5198421086a2362519c9030852235a033c067012125764ae8a2b0c8e225a515cb851453190c323889292bb0a744ae885d0c8619144988919144b07544e449e38a9e1dc24b2c05f17da048c2ad803b03d525764f1896512ba13165c281050dfe195c32a8339083a13144e481e3024928261838a5c93c725744b289a7820a1b644c8c65712f7155c2b4833892cb0a745c288ec92bb2e1447749018656306a47fc0d907dd149e4e48527146123de51587f891e7195c5a18527139123be3218645122923b632188588f8f1f1c3ce46cf8a661b3c29648e98b56144246ac4e50c49228624688a09187074404841e583ca2822450c01d002a007c3e2488986460c84436c37d003a007c17c484f89d218922a6c31d07fd00a62a684e500522f7c1ee8485129d1bf630485ff0df9208e48e89ed123d1f960e38773858e0a4a399c13313811c7e46f84311229042e1ed810b0835161e2c381a4810f021c60546d9810e29f233ac08717a516de043871e802b021c00a401d810e007209bc087026d007e043801e8ab7021c51c452b810e1b62225c0871581111e04387e4883f021c4b243bf810e25ea1d3c08713210246043809082d705ac20c43a594c2269a1c0c54f07010c660ea8559166a0cd4399852f09d613b437483190f390e8e1fb803d07f10e861fb83f908962d1a1c0c4e514c21dc449d40a7814e02b40f843758dfe237a1a4c9a9124d0c6618c83bf06b10b9e01e835a85370c7c17c42879262246444b8c67121a238c19a81e5130a2b5c13ec45b0c49079e25d8381097d07962768623066a28644c28ad7009a114c59c408d926215944974087810e023447f86430c8e23dc64e8888811b18ec043c27d11fe021c04685350a7a152447b88d5144a222414d8a33109d023613e88ff03ca23a4315808d03ce213c21f864e840b10ec32741e784fa23fc0f288e90c56023414c864f1112109460f41e584fa23fc2db89011046079424481e711aa0a6444482a1053e213c436806b01ce048c1fc827b01fa315a0f3c5b712020794244827d11fe021c1d083a50a92079c223842f099e213c4768c69023208120f3c27d11fe023432786290c5a079a0f2c27d11fe328413e88ff074607944768b431959079613e88ff010e23bc046842b14fe23cc46188d50a92193c31681e510d909f62db890107420e9417388ef0d5e09f43b988e884fb16dc48082e711de1abc5b488f704fa0b9c47782870b6e278c4804287850e) (ReplayFast.packedGroup 6 0x7fa012c02518d500ae08280a307b6294406f8b74804b009435b802b107a21ec49c86330cba02ac20189191a061d92055c9390cba18cc49880ab0676246424d8183171e11dc65887f30ffa10a44d287a711c62bdc25e806b126a0ea42b38360815724c432e81051a1e1f6419c806b03062e3c09287f30ffe26943ad88cf0d4a0bbc49a85bb0492159c05585fa80570094673802b189e100c669849b08561cba015c025005625ac2158cd292d7334c24d8ce70e5f0a7c5f2887c805704140518d0f14a2032c19c806b0a0e00ac21b8ce28a0f27dc07282fa8057339c14f886f10fa11c432e802b0b0505462a0832d0a0d00a65e0864e804b0094627840303aa25ac43d89190936060c0a88b110852238c035855900520a3418b81f112560b1c0d382490ab618dc17781270ea21d4c06589a50e5e0a0c1394b119232126c0ea829101de2b643a887a1051a12ec23181d50522040416382ef04922c44032811b01221cc46654b1183aa256c0f889350ab2261c4714ad989361e3c4d2840b0c261d924cec1d50a9e298418b496b989e100c669849b053e060c0ea829117f20a3407e896b00be01943cb809109da332a4b5c1d5051a0b1c14880fd17f210ac4ad887916ae156418b81f114c2092443a82ef12d629fa201c1d5020a343c51a8bdf14a2259417d429b926a089e2e08ad8844b01ac18d856106bd07fe2db81f081db20f4495856106be022414d40bb924e15841af8089063e1dba019c5411621009607680bb00d6009419d803310f621dc43886290a72126c21581830c9e1f843f587a7097e0ea45a58361038b159c43c403381da02ec0358025038a0cec6278637053e24c448c84db0306089c07e810103fe08945e886690596097c570880d100a20243ad86e70e1e0bbc201824914aa24d42b38032844b313c4ce41ff8306126c26d883b119a23f431b899d17a219a4165825f15c22e544068805101611d4233875b0e6a1d3437387a705de0ab42b783d9097e04b40a28225013e270413986e103fe06d435f499d937e02441c38c4312690e1e2b38d10844f01ac528812313ee03943ce403380661c2c52541c589e60974680849b02a233744a8829f0a72193c113886e82a332bc4864025817601ac07684f3020a343c528832b02a2097414881c7004a21ec43b886f09b614e421b851f133a193a012c10501760a440e380ed09e6343c19580a3189e0a7c49884db00d604145288151121a11cc3ec825d024a05d406589ff088e156c0498c1b004a07cc01d81c4804b20ec46685350ace147c49a87c30f7625c43de85c10eb6259c3e588070d4a183c17786130cca12cc12683f1118e0e1c0124c1b88e6032c60d849308320f3c1f182fd07da00ec3c181f312e214d428f4b9d8c5214e4588c32d0936141e5ce864e81db313c05d80ed0676141c4aac06b0ac202241b0835f063e292c07e8125015702ac22340ed814603b4283c92b053e21d20a8c10507b627dc5ba40ed80d604140928c4f13fe28e42ad80ed162227dc0d040ed8ac201ac08281250ce227fc223855b01562c440f9836301da141c061862481770ce46878d010176126c43d881310ca21ac43b886912aa15041968cd7030633944f981a90c0217142e487a10d4e060416881e681770ce4140811102a20a7c47e88cd107624c4471876718c202ea0a8c339053e23f4466883b1262238c630815f01de05425cec1a90fc12e06471890d17021d9a5a8cc7710ed1d3e0e381ac83531e3c3a781a8835b297c214832d16a103ce31b860f0d4e0bbc2df86110c26199c2ee8255081613e427d8305035a27040798b9c98872d2c3d68c42969717044b889a517fa2d2c3824d1385ba0242688c3c906c12b1600d8ac49a1f041436c4d0d81fa2772685c10501461b645f78d0981ba341e07182fa87cb341448c849b121a060c239842107a212ec3d0878f134a102c57080ef0ece0a3c1f282c7189624e2682c10501462fbc65f43e5998e0afc33882770036004c276819b1a0a189415d845f07c9341608286d917de0bea4abc62b0c5a21ba0f3c1e712ae27025ccc10507b62e6414741a18ce204141ed8291189e1d7c0d08686805700ac53240a3820a048c09080a3088d340e4028975171d32be2108cae9a03334c48c4cff87521302232c49708c91bae37587488feb1fd433e4033820201ac2db81f103e60a2401983c90a552ee61e883071772296267ec55f0aca247452c8920996715946598cfc93e321c431c88d9034e07044898cf509b614ec18384ff13ae1fe415a89f112351e4e438886910de126c3c94cfd91ae264c4854cbb88e632ec50f4c7798ee21e267dc7970eee32cc3e84a3982c628e41724cb584ba21d465a890697032b84196880b0e562e0267cc993004133de63a892899eb244c64d891699e7038c52887c499e306dc0de87c498d731ac4914cef8d7e1c540e441a9934a06a2676cce904f533ae0db81bd0fa133a60db81bd0eed2f063d387ea97672fc449c4ab780d618ac31489070ac206fc044827b01ba038c3e847e5857e1bd613c8a2101ba038c3bb4227844e1faa378c6270c5224b224ac0e304f5089e3d389b083531e3c4b884090c26185c35387e50a3d057e196849b081e262c403878f0f42060c0af8bc10302079c3008b3b0d4e30dc2e28bb28177060c24d832d0cd20b2c570825f172a))) (q (q (ReplayFast.packedGroup 6 0x22120cec671057e331413b819d0336189415b82bb07c205a409d47a58ce20afc54b82b704ee0374071819b0f351e4e19c810308391e164c6860e8ecb1974612865d12850d7e02e803f06bd1d3e33487668e5f121445046ed828a0fa2360c66916be14140658a968a97222c44c888d0cba18c46644243904e090a1f2c1a709fd0dae16682cb10fd0d5e1838a4e86633354486408f912e18ac445404b86ae0ce2014c3a916990096012802b00521bfc4d48b850cae0ce432a85651a1e1ae467b86770096247c48288db1222309c67e85990f76289c411404b8aca14d43258a330096126c047890911be0dac046408f811e235c4c98c18811f126c23989b306621e945ec88e08097245448188d9011e245a015c1e301e612f2014c0250052012c02f806503c600ac68581d50a560a445fc808701fa024464e8ccc83c701ac02f804b01ce09ec0db81bf154e314a015c02900ca009401580dd01fa111c090402b805201ac19c8d0f00a600940f1802b1246247c48288db122224744a886290a720cb4183864f069e1bb43f4402b80d6019402f804b14660f94015854b12622e043ce81cd010d152e24d8a330c52152c484815111ad152e519852b058e152c3b781cd14a2021c07786c11155152e1e8849b146633844d9402b8056249a1f2c05f0eee294408d8cec83c701ac02f804b037e09ec13b811b03fe0a4417f81e3105500a601280f3097a00a40ea8c4f17f2256c1f28559074e0c5c0db81bd05f50f960ea8bf912b60a34079899d1a1612f41f28923120a236c4888cf1123a24844a881eb14fe156c3f1812712ce032c1b943e583aa2fe44ad8d0b066e0e9c29a829101de0a34079899d097a0f94519854b15b21f84327862b0c52241a2a5ca331206236467489130c6a07ac327855b0fc6049c4b380cb143912f6073812304f6322402681b718ae0be41fd4457893626ca201c0f306be01744e78089063e013c17c4029805200940798c4f08ae0cec4aa854b080624744908923123e33c429e85c112a22adc32787e10fd225c43888bfd038e07ac1248b6488070cec07984bd09361d3c397893101762424497840314fd1d3e215842112191cbe24d872f0e9e24344858ab7157a2d2c3f0474f893618d419889351296193c3f0878f134a22bc570809d01de22b449b8a51198d1cbe495890712522adc4a583d10b822af44c787e1038e16f64b889a50a3a184457b454b92aa159c055805d037a07ca25ec33b067a03cc48c88eb105222ec48a89031226254455b84db0a7233b432780cb01c61f843f187eb030611cc02e877712e2259c3d383eb0ace063c1f684c106fe0c3c2de891688af04140518d0f14a2341a201c7eb0f4e26ca1b9c635142d057e0df855d006709ec071882a80530ce401280f31a1e00a4491891f120a236c48889510a8218ac196864f0fc21e3c54980ef19e6048a014c3391a1e313c01280f3146600a41b98cf70066126c0af89311212237c497862907a20c1c1d9878482bf057c46b833111c1057e24d899302be24d2019c919122a14e426d803286e706fc13d827701c6100c0ffc1cd13ca13a44b981ad85620692014ca3301e600a405581f30e1606f40df8ce919521dbc3b68b9d0ec5057e314815081e7037407e8122815716dc12c8101088e2f52014ca330a6a15740148931124e245448488df0c52126c183864f0fc21f8c3c78967115e284c0778c8a8053157429a8a330056136c019849b0156238c46b8629005226ca055c0ab02be032c06e81ff01de04040d685b701e507fe1488a51038e323c3e8415f82c2048c2db80ef01fa06b4079c1c703d6069c5d78cea8157038c0de8161024616dc077874f03d500ce51989191206236431483070c9e1f8c4b38a2709fe069c1a38a1c805728cc4958907122623743158032804b00945c2802b134e26a448e891f0cae1bfc2b28c9b124100ae01280ab01e6195c37f802b0aca2d42079c0ab004a269c37f886f10e210843c988768157009462789a90156017c032806b01e6195c0f181e9052203f4080811b0122314c4df862312e60bf2079c025015601ac19c8d0f00ca017c62789a9146632d407980ef01fa040467d809113ca26fc0ff82c70a0a195c25e8cb30d822422079c29103c6195a055c025135202ac07986570dfe00ac2b28cf702be10a446f8c9b11c1057e4d486ff0cae159439740f39352269c19d8373146502ae01289a90c9602ac32a86570dfe00ac2b28cf70d72152c07780fd0e5e126c079815f06ea02343b783b30306279425f82c715f61eaa079c9a90dfe195c29a856519ee152c07e81010e5e126c07786550c960394093817502be20cc46288f506ea02341d98987166e1e843d587a30f1e26943ad8a2708162b8407983cf0a0a0b1c1fc867108ae1a4415c415f9936238441b88c911f2057a397ccf51229152e0918a5101be0394201c7770ec633e43b740ab804a26a44d3833b01560dce32c856914e2015401e805c815700944d489a7196a313c1b980fd020202ac32b8403097b240c46c8917030632ea055ca3f0aca02ac2db8cad039a07cc67d8cb7122a27c44814373804a269c09182910196071c5d189a9196a195c1b98403893632cc2a5890886e7245448188d9122e28742e08bff0f0507fe4df85050cd226a451f8cbd122a244c48188d91236168c1b940ab8aca) (ReplayFast.packedGroup 6 0x264c44243b180d615a45388361062a0ec21cdc99107b61bfc4c28999135205bc255836f090a26aa002c29512a1000600280251116000414c80a91219001600080050153195432b85650d7100160028001004a1adc0548421086e10d444b89391232238c23883cc81530bec37a809d0e0602a41cd829912310e6e31884710f920b3403587ff0eb6060c1778299128203dc0fc40a980d618c423887c90ffa1e9c3fc89a100ae027444b888d10c2193c3b2853509262aac4aa81f303060e6c065812702c202a40c6470585322232381c6f50e0618c423887c90fe6269432e82cd0d4a16ec54087f900ae2c743fe87a70ffe1d6c0c1829905de130441d88e30492027c12883a9075624d466f85fb0aa624c2381c2fb0dea18c423887c90ff2268444b888510c2193c2a385490a82224444a889309ca057a37ac9390a970a6444c44b59282225a17dc29f13b10b6625987f8800b001400084b5059a0b642108435052a0bec203865d0c62060c5c787f3134a2a042498aab0dfe21a41cb86f485b3000400284b5059a152c17d865d08e218c40c18583013a2e3c249839d080e1fcc3ff87f90ffa26943ad87a713522aac35282ef0982092404f82290752178437a88790aca0b640358bf506c600fc51146f5944225b432b856500410b66238863100ae2c7432e881310d221d416c8a1d060e168c06880d7096606ac35f454b8002001414a84b5804a22642388631096a21843e487f900ae26a44488a1f0dfe221225aca2112da280c3cd44b393ae015c5b983e8880f1bd443842fb90fa28844b68a030f7d00160008025000a0bea1e6c63100d60b343e487f30ffe26943ad8a81092612d4177894103f22aac65442fb9132225c047865d08e20a7c21b88610306160c2a58b8f09261fe43fe8aab00ae26843d389550c9e130413f85350752032c1f58301068a2854442400592820a641f04001800a0bec1668001079a28fc4858b8512120a5443782bf0a0a09440c189c6879b001417d89a7052a21ba1c6c06b0ad229c41b0838d07630f3404280ad1812029a17dc001000a0b3417d83b1086a28fc5c28295080e0afc28286690dfe195c4d488e111be14d446e83b98b8209442cc88b087630bec00282cd0002060c14a8a3f170a0ec41dc86c1057e126c282891715fe24521dcc87110f20ee443b43b1947e0b340c1829508e61bfc4c683b10cae26a419c86c1057e14d42498505082e107433483cf009a315c13d80cb0966238446f88dd0dbf094430ec599103512ce132866908e6060c166839f125e24a431a84db0c3a287222bc5450b320ecc41a42fb800a000417d8435052a101c5108a0312da1bfc3b144078dfe21a217dc005059a00042038a21140625b417d86c10926126c3bb841d082e09dc0268c56880f00141668001030611cc14a8a3f170a0ec21dcc7051386115a1d8c8790dfe26a4434825d10ea28dc18387a10f4626944b38a9517c5000600280011365028627284068003001401282cd13e224fc14c83e1057e060c17087670142108421a891911c601ac07b81f905de1d4439b800083f3092412881f30ace24d207bcca904ea2d1a000c06b1232099433481831076233447e82cd02221d144d282ad0ade2bd435386a5025e07dc0fc8493096616ec5558ca9061a071c16980f70de61bdc35f86e500e2000412786df0eb20bba186cb1903de24c42b388cf12690286334847303060b345ca8493093624645558ca9061a1cdc050430d995220ec46688fd0e061d44177824f049632243ce827b031e032c36240a188e619a41668183172a126c24e849704ca20ec46688fd02221d144d282ad0ade1a9409781f503ee07e40fe85bb0772071c16980f70de61bdc00186bf0dca01cc18680d70002093c1d88adb01410ee624d8919093a125c249883b119a1e4c17787590f4e13044dc83b911c624d4035856703dd1e4e124825103d607b4123893500ca01ac04885530f2527c64a0800482f312740bc49b3853224324d3ca2114061f446758a56931f151c327461d8da618721f0ca21197e09e21cfc251148d05560df8276806b0e7c1ce860e800b00944458035000a21844b5850506d628fc44a825108e6060c1778751134a055457a83e0800b00d4012888b147e225437f89a9110a22440d8859904a2001445e498d87c603fc32b897b083500d6012888b112e023c4a8886112d60dac21b818308e621fc3348b950936223424e8493006a22444c682ef0eaa1d644d087a70c9e130429a85470a720ea44428a0b11252636555895508e6060c21b88871102205c1258251049e1b543bd8c890f3609ec0c780cb0d8a1c1c03f80570f460fcc50784c106160ef201ac96b06d6060c43f8669172a126c4468493037e00d417787510eaa1d644d289a10f4e1a9432784c10bbe22544bb84e9155632243cd40358492094444a85ad0aba25dc28981f309d22aac01a879a92a300944a8496b857e288454b8c8901ba1e6a4aac1b7037a1e6a4a8c29f112d13f627e86030a05250e19b85308b6b0e4c2da48eb89da1a1a455c899111a253445588af8cba3322455c8970c4e2262450c26b0c66339c49c45bd8b8216f20cec19d00363312360c47303062e5430086130d81209e5a28b7b0d491f660ba82ee87c319a4440881705de1d443ac89a50f4e2ad435282d5112616fc2aa83b916c6)) (q (ReplayFast.packedGroup 6 0x85c0008439030a083c15f81f90a0a19a416580d308e62e54249839d092e126c41c83af17461bfc5c288371192245c4708339125e31b43be827b01d600c420b81ef03e6071c12486fb05dd105e29a855f082e24a23bec1bd036e008220bc63515ca28720fcc82d041e0afc10b8185087200040698473052e0a8444b88fd17e21d9c3348b950926125c24d83af123224d40648275106a0cc449581f9006203ac05f80c3083107e641e883b119a23f412081c703aa24c437d82ef049207e40f988e3067214d420b83cf14811bee33487510ea626940cb807f186e1b142c2c06f029d09065fc85b703d5032613d81bd036e32a43e3810707c628d4064824118dd083e10b8439105a0004107883904f209dc065803b01d602fc14782c70d82124c1ce84970936161428283af17461bfc5c2877d122d0ebe3348439030a11cc36a8251073e0bbc3a887530eaa1d644d2807f12ce1bec3d382d5029e0fac1d7807100de0bc42378043008a045a3bec33918d9161613c80bf051e0a4412080c30182006c33882bb0d0e161410346e384f2030413b8c4f0076066c3af46d5893a05e45ca87a312ce1dea107c82d042e083c16382cb05421d9c6158389952e03045e9420f842e061421c882d0daa23f4466883b01a611cc14b889717a609dc05881bf066224ac5478919146a071c0ea893109b60e244068805101620243ad870d12ce1e9c177814f07da05e4125824f00e2083c30d86e10dc61afa1c4c4730efa0bbc3a9875900fe259c3d3814f07d61dec4d8838900de337a3bec473049e1df43d587a30e1a259c0a783eb0ef60e2466f8b948efb093c128847308ca26c40bc84c1092631b419c833d0b8e01cc25989fc8ef7180453446d58542085a259c37f070612ca2e3c3bd0efa1dec00186d50cca171a416c217086e21cc416889d9746031c43c482d842e10dc5b54217886e0004420821710ba1ce442a844597461bfc42d884b030611cc2224217800210dc420885515660a6442187d508e6085c16382cb051e211405f82bf0f2609da10bc0cb0c5620b415f8275108a060c547866910a62e54249821710b6094417787510eaa1d644d289a10f4e1a9432785df0981085e065883510ae085c42c855303aa2eb451a80ea906b16b42ae89770a26188c01e80eb017e1062416c0cb0c5609dc0df879310ae060c5478853146a075442c82178a72193c3f687e30eb61c3451382ef029e085c36847d5952e09ec42287930cd20b2c0c18473172a126c63888528f2706dc0de87a88e730b1c16682cb10861414147828d057e2a5c13b80bf033200ec3d447038b32266a373c22d0a3911be35286e70d4d10de13580010e0610dc237829d00022e8c42d446f886e11bc39c82c7059a0a742ec86b90002215442f884308e214245b48857051a21640e38a108e7311bc320843700020a7442a885f0cba11c43e487f3134a233c61d446f84d600042378703987e21422f1cc2f0bc5196610b814888df00045f4829d0cb10ebe23783af09811b9e24e8b448cb310dc000884d108e203c32c82c7059a0b2c16882cf108614145d186ff05d20bac145828d137e216c42581c703aa0ecc42c85c1132614fc42985e7158e1f2c3ea809112e21e9c049851d16ce1b2c27089ee8cb310dc000818308e628fc37f885b1096111621a839e886f000414f829d10b910a6370824d168a1792153c957054d10862228ab310a10bee0b085b68143038c0e1827e80ab03944ef4001804a000441680a10852108443980e705f631644a28923170a0cec02a442980020284492865d004a223c16689050532248c1d887f3134a154448f88cf174624821d8c63119b10e36566856e8143000401280a1084221cc1c68923170a28fc4c883b103c50e3601280011289090e2e08971134a22d2050c001004a223c16680a1147e26444908b85123e0e3446d853f084221cc21b8243114e247433486de850b0cb429d84db0dce317c3dd82848487157c0df8243155e10a43e284bd81ba09ea21bcc81057e25b450187c48853157c44e4421804a000414a888e879b139c47440a1800200944478299124500162a7850e8003000401280a1000a0bec05483cc80ab1cdc32c856900a90f3607383cd084210a4313862f0f6224aa214c2cd053224646818c4a88430a6449c43cd9156225a17dc0e707b60fec1fc8391091e114c41a4005814202a4012800508410b4e17d84208143000401283cd01422e1451f899107360ec45a881e381ce078c25e83df0e6d02861e68001004a10dc07380a1059a1c0c54b829911fa233441d89190ece126c0c1866904ca2b84406880b0eb61ce43a687a705de15bc1568249049e094412581fd025a24d40f3842911c601ac4e8856701de07c40e382d28e07039c1ed83f9090a1c0c3c988359556204e0f184bc8f270594255473784f606fc650470381ce078c09340a181ce225c4b5836b10fe060c3348703111a2534539849b0142202c5ca806b13a21cac23180ef19320fe2381c70300d6274407f84bc8e07039c1ed83f908c625ac43f866903060dac4428441172a124c5558955171910de01283cd0843250443040a1912e2184446888512d6126c43f818315c2202c4038cd70f4e26844498987112a02844488629131d02862a980a0879b00040128005170a28fc4c8839b07620a544498895111a) (ReplayFast.packedGroup 6 0x245204ec65d0c620b34163884308fa19f43fc89d7013a069c066885d037e215c2d186d114862162066c09d034e18c432e847d0cfa1fe44eb8ba30dfe06fc42d884b117a215a04ec6310cba11f433e87f900ae1ffc38687f312e202741a3885d059a210c426880f05d60b4416782cb058e053c0a5807100e601bc57486e10ec21d7450280cd07da0fc4326842508760c4c197828d038e0754465885881f300c401e8b48819b113c1ea8134813b11f4166884d101e09ac175864b04f6032c0a7806f15d21cfc151409584ee195c0ef828c80ff00b400083e7086e21cc03f88550542248c37f8ba311b624841288095124a1eac15f850502f62e143348800812b248433b86310b3a1ae43668b690a121fe44eb882280ff00b41f3843710e601fc49281f9034e09da03fc07f005a0004318865d10aa0a844918ba3124205ec1cb407f805a0f9c21b8873058e0b3403f888e800f06ec003407f84ee0a3c13c828d007602fc0cc87c4805b0f9c21b8001005a011642082d916d500b60be80450002027401680f9087206140d383e702260a840bc88cd107623f4334827b019611cc36a8b950926126c24b8919075e24d441a8331125606cc0d580cd05de1d443a98759134a01fc4b387a7029e30442608073012a171a066c24b049e1b8436286bf0e0e015c066417d800203e4022885d005a0274559885d0c56217c4268847101e069c14c8179108619a43ea80cb030611cc54786d5172a214c249849702fa0bbc3a887530eaa1d644d2807f12ce26843d386a5029e0fcc32784c100e602541a285df0b8d05f62398183019618ac0d383e7042609440a7885b0e0e20d402b89a110ae0fcc27a864e808b011428280f9005a02740d38001086a10e413d80cb05da1b041ce8497075e05f45d1883682fb10e41f3883904ee1b0424b8505073a09ec065866908e6126c1d784930dfe2e8c5c288e11192245c497833918da03ac01e844502fa24a2222c5090abe1a3c289417d97b205f440383b50756337a21ac0f900021112022c02d008a027207cc02d013a000407c83bd859608ae0d381798226329442282a10ecd044e42f82a1127103e61658505008b069c13b82bf05d900b600083e7086e00b44208b6b00020f9c21b82d9005b19dc02286b7013a03e4150863108e210e43b28297112e127453a891911fa20ec46681850cba069c13d80cb0f9227a43fc87530df21e8c402805709820fac1d487d3005a044c35282ef0bc2092404f89350686337c2a9808c82270b1c167828d051e2b1c0e880ef0896045c0498113008503e602284710c620274000885d15661d9424e884d101e11c432e8631034e09ec3e480cb0fe61ffc3fc89a50e1a015c4d083eb0c9e0c0429a84f510ae143c28984e50b1221644d68183029e150455e8c370fa60254526404588e219743188677013a069c07c818508720a5c53a8765073a1274259827b01961f244f48a650ff21d4c37c87a3100a0f5402b82ef09821a94114809f0bc201141de8113022d03e623886310cee02740d38001101e211c3e487fd14f21e9c4258435161e1d9424b80f90a0a0d1c23886310f921fcc4d2865d05961a9424b84350ffa1e9c58787f900ae1d1453583eb0c360c0c2b7846f19be08ac2ba85ca81f311c431887c90ffa1e9c0bc87f900ae1ffc386875b109a203c0d382a504f6032c53583d50306200c09a814f0e02084c37282cf05dd02761f381f901f20274176cba30d722d3c32940f987ce02740fc80010c62197423880f90cfa1ff453c87a7109610d45d1885b0d7228dc1d9850905da2c2442b40f988e2197431883e7013a07e414b8185087229d43b2839d093a12cc33e87f30ffe1fe43fe89a50eb61b5c02b87a70d4a0bbc06684c10452027c2f083bd02261194022c04501f112ce41c8439030a11c432e8631058e0ba4350828f0cfa03bc3ff87f90ff61ff436b80570e221e9c26084b30bb216742f286b916c112ce1de811308cb034c08b43bd8dfe2e8c47043438cba17ec2fe85bb0b12119435242d9913a210210bc3e3020e106204ec1f9086e000410b82d9058e0b3416582d1059e0bac04e8439054223f4466883b1272225c3b3865d08e218c453a89b70f92246435087f30ff21ff4563828d13ca26fc4b880570f4e112c0e381d50f8e033426080931262008c57486c30eba138c291851d06860cba04ec84d101e217c42e8843108a11c4318809d15661f2442987f90ffa2b1c02b89a10f4e0a3c14689bf0896193c260810703aa024c3c988590d9609ec29e85410f02032c3e983bc85b31adc2c88439030a0a8447e88cd107624e432e84710c622e541cb87c9093a24d43f987ff0ffa26943ad87a70d4a0bbc26085bb0492092c12783a905b212cc2fd45918d6e000442f885d0cba11c43188ab30f921fcc3ff87f90ffa26943ad89a10f4e1a9432785bb0a6a060c1cb82ef09822f3c42d44b38aba24aa232c7250cf10b6636587810c6211c432e8465098212cc4e083bd0b220c1c16c8678896718c42d084b315050aee67f85f8842f2dac42041f9842e20b40fc86fb02f61eac51f8b851242247c12882ef0ea21d4c4d28723156a141415f8671152e09dc67881bf0182247415d859903ea08723d5c2c7059a0b2c44786e38a0a19c415f8c2b0dc60ada37dc1f9042e105e1508922841f1fc425141f9905a))))) (q (q (q (ReplayFast.packedGroup 6 0x217414f884100fe0b1442d86b103c2215c0df83138b5a107c4bb41e180fe04c442f803b10ba0a7c42082c510b61ac431580090a72136c197884b0ace0f140f08c4f075e071c0e681d106260d845a4832b0602147c3dd87bd144e201c52784f9034e16240bc8aa30be5078603f803b10ba0a7c4208131058a216c004885f065e212c1e285670a721ac428a862b15920cec32787e10fc625c451381e107a72a241cecc4f051a2fe42db8091048a17ea0f0c56709b6071c28e85bb0be617ec2c481e1135e13e2197c5390c5610ec183864f0fc21f8c3a28967144e293c4f681a7042205e413d856f01961aaa162c85d053e2104315800900fe12c429e85c104a208ac42b81bf02f219a455a881b101a202440385890b3e1d6c387871113420bbc2f3864f02fe109421d884b077615843bf850d0eba1364197851a845709442cc881b133619a411541318076217414f884100121974098885903aa313c1488bf901de0b1442d85530b6e0ebc0f68853159206fc42b82b5068b1fcc3c789a51526240435242c583aa0a44077865d0bb20b144258559074e0cac19a885315922a4c3c7898b0fc2201c53f86a510ae16ec4cf42c58cba18ac21d85490c9e1f844d286a50b76267c45c8856826300ec42e829f1082002409882c510b50c4e0318069073a1ea2162c65d0c5601fc1f382c5189e0c4c4258567068a215c0df827b01f203ac23e8867042d0d162b383af0a720d121d7cbf9146a16dc3c981ec868b0f142b381c70b460d121cec0910952085a1a2c4db0d9a1fcc3fc897113ae147c55084f88627197431582d988761504590864e858b1974315885315920f441038857037e09ec0658c20840f14e43ef4131807621743158caa807701fc09888410c7200ec61d86ff10962e8c63e885a8263192c140800900fe09ac5d186ff0546216c425873d170a216401d884d108e025632e86310a7e233c22888050b3616344ba800308d219f201dcad510bd009e13d80cb004d002603f82cd0012025401d886111320a7c56a8896813b108c5d78271177100ee04a8009058e081c14682c7058a27fc680828b00fe071c0e681d503a20cec1df82e705b20a7c49c893111c604c4065809d03ba00ec09280fd02cd0276176892b05160a3c29580ef013904c60ea8931065a108c14581d1077e07340e381310f3a017c08f80ef152614ac3ca870f18e624ac0e0809d813a24d435885ad12dd02762e0853f01390bb629d8c8e85b30f9c153887b10ee21a421282d885cf0efc0358bd5024e049404880bf078e0b9c0b342d982a2150419686a1179a193a162c07f051e0a3456a80ef020a03f40e3891b0ca227940be89a903aa24dc3df892d12660cec01e85c10a6e29c404e88e4840f01fc420885f053e2b5442e409580120ba4166807f012a218414f88970ca222544d486571122155c3f7889282af20640e981cf077e32443cd40c182ae0a7c49888e3018224aa0abc87710d221d4060c2b50b461ecc6314095801202540ab82cb058e0a2c03f80c1051a07340e883bf026207ee0b3805f024d07e60f581ef0b6e14d40ca829f126231ec49a419590ee31ec43c413181fa0a3a060c1bb01820a34065828b03a20efc4ff8d010cba065414f8cb911c601ac0928bd501fa04c20ddcbd110c506561e8887b084a30820b3ccd10f39055e06082cb0a0a0b1c147810101fa0a34098c167033e0dec3398aba819b300406640c18cee0b1204ac00905d20b1c420829f10ba2e8c42d828d03aa216459989a910ad002616682c7001202541b588430f4a226204ac00905960b1c03f8095018204c45018a3d14060a2c13c803b036e1efc1bc83770ce230ac15b813b0116081a098c2c705160b2c13a8131147a03f414981dd03a20b62098c27505160afc0db81bd05da1efa060c84510be2a5c15f8671185600ec15b80c103361ea204ac0090596025413b82c7059604c413d8c8901ba27944ea4131857e09ec05ec0e301ba27943df409d88460cb45498b550a4102564228ca510bd002617482cd0c62197404e8009102e221c4408095034e06fc4aa889101620ad42d187ff145e1ca410e865d0c620b44167847d00e201cc0378ae90d86137c0fd819513820f4c4c14095859a0bac04a889704f60b344408887102e197431882d1059e01fc25880cb01c603743cd847d031e19f43f987ff0ff226943868057029e052c0dd807100e601bc57486cb0d861e7c1ea8131017a27042518b0b1305025613d86310cba0b3423e867d0ffe1c344408887102e0b4416780cb01c603740a5814f0f3601c4039806f031e2ba436183d5026202f44e0898309ba13845368bbd1125002604e82eb001209e4163809502ad002604e82c700fe07e400442ed81fa0a4c3d781dd05b30efc08f41f984ea05f2004c009013a0bac0ab827a82fb0a2c29580650312049a0abc65d0c6211f433e87f900ae0b1c06580e301ba055c0dd828f020a05f20ddc3d1084a0fb20bec9e50eed055e318865d08fa19f43ff870d11fa20ec46682d1059e0b1c0658cbf029e052c0c78c9700e201cc037893115d21b2c36183d5026202f43bc84e11305002604e865d0c6209ac17582d1059a0b2c163864b051e09ec08280cb08fa19f415187f30ffe1cf439d873f134a1c3450289c51602053c0a5806f15d20124004882902ae04d2066c91708a2) (q (ReplayFast.packedGroup 6 0x1fc1ba862b054620cc47a88c511be0cec48a806b084a03cc1f680bb129224bc32787e30fd2259c513871104a20d442cc80290bd10dd6151837503aa313c146829117f203f41c286cf048a02445c288e319521564052437586ea24c20a1c75b0e9a1ca417782211986050c03886c304d20ab2033c3bf0242049c080806682ab24642aa88d8813f0cf404f82a3037e0554644833704f6037460781ff0edd027e04f833d07ce0a8c19b83e503aa313c146829117f203f41c286cf0a5e09142a982e507e71754649837b18b50fa62cc84f887cb10ec315883311ea23144938915060e151c10287e30773259c5138350870b187c2768c890ebd0d4631583d114260fa406580d701a211ec235827b164a0f9204fc33d00fe0a8c19b809f1352311204fc2a3013e24c449581d5060e0a4407e8ca906a224e46678ca5193a32fa1a8c91908460f44055c65d0131027e1518657170a2b5429a808d124e2454499865d19b6311c04a40998c6211f459740958c620c1c06687b3117d013e01d800907ce145404a804f0132027c05582a3037e322419d827b01ba0d4405e83b9113e19a41c243b980d6158420143858c56236421a8425068d0d4647287bf039a273a1a3c8cf072a2af205ec1bf194902ae1f3807f013e18ac28a82a3067602ac30986650cce19a405e8c89068e01ac07983ed0806252c1a884250c9e1f843f687e30fd21e3c4d2875b12ce289c3888cc1006a0ee41f9827b194a032c44d88ad17860e141b485990942000c21443f3834e1df42cc86d087731db464088a886a31f944524347913e0afc5018a210ec502f628a82a3067618ac496891b11ca14e4212806b0c9e03cc1f687e10fc624dc4b889a512ce1704567860f038e124c05e8c8904f606dc3df40bd80d60fb435a80f3107e032c071877b0f7e118c0db84d1140e02f2151c1050146112c5288d08815718ac28a807f067602ac03580f307da252c15183d1084a193c3f087ed0fc61e3c4d2875b12ce330401a86a5186e1a9c46785c5093e1284464877d04f6032c1c2836913810a8e28a891307720fca055c62b1166207c46e88d90a720f44212864f0fc21fb43f189a50eb6259c3528c370d4e17141b48ab908f60c2c1f4409f8a2a24e447180ab068e01ac64483e104a20cec0798403057e03b429a87670b322bba04dc6b10cb619a43b382bf15e61a5c2418bdc8133013c28a803b00120cf419c82a30c561504102843b0fc21fb43f187eb0f1e25c44d2875b12ce1c4c2258cc1013606fc13d8c890196037422783d102a20cb424f84a1088a0e1458280350d4a30dc2e289c102fe0bbc04f809906a1113e0df891b0fca1ddc45284e9156a25dc48b444b820a028c5188c4f14a20bb607180dd05f9026e3158541040a1f844b8878f08760a0466082ed02a20cb404d84458c220ebe34f851a8137128424f832d07a218ac2a082050fc21e3c21d840d134a00d43f587130fc6289c4b387ed0eb61a9461b85c5065a10ec3158c8901360ebc13d409b887615040d381b706ae23043b680b1013603d21d7c3d101960dcc1c2882f06d305fc12782ee85db18ac2a082050fc21e3c21d8cc1134a00d43f18a270fda1d6c48d87e5122622ec45284db060e293c4f68669165606cc0d58215186e1b0c66182ee85470cf4027809504d600ec140800907ce24e446688fd05461cf43a0874307c21c6415f87670cd20d1c48c842305da0e7429f8251163e206c2c7859f06d10d1e08280a314a232fa176c92b060e14ec26d83e7066223f446683d108460cb4176827b034e13fc52087ad08f611ac4b88b2700050bb621180cb197e0dcc176818f0f0607244d28c3681371bcc37b80030dca0c0c04d404f812a00ec004832f068e02ac1d781bf191209ec06e843500d615844e78089009e292a21ac4f313a625f21d7c65d00fe033431885150fe61fe44d289a11502124c1d7864f0a6a14e44a588dd078a01ac1b080f300a20cec08280a3086a10621d7c425075e01ac07983f3020a028c20c8c4f086b294407182fc87e70cec48b83ed8ace27aa1d7c33915862362055c83d11c624d4035856701e632a405581f2868f002401d8095065e197431883e7067a0d1c16c839d837e09ec49a8cbf09d2057a1a3c65d0c620b6432e809504d600ec140800912560a8c3a180cd11fa233428a833d067219743f987f9134a275c54086a513da124c2e285a115860da424f8918865f1974162c8cf100a25d406641318a6e04c2066c63112fd0256135803b0502002403f864b0caa195c56a86b3098a1bfc4d4897b05461cf404a8937125a246c4728635175e108c0d383471771025603f86570a6a195435985150c6203341e8809511f2232449488e1058a0c1c21187830fe619841f48b9f08f2000a04ac63102622304478809511b90b1632e86550d661e3c4d28a8109262b0c48b8423065a0b14549818901de111a162c423065a2a4c0778cdb0241078617982f70a3504c62ca8450807701fc01d885d053e2104098885f03c221640ea828d065e216c1628857037e153c4cf824518990cbe0ea8bf905220a3462786b10aa6256c1d785b715ba1a0c54b82e5010a01b41e2839c858b075414880ef0bb20b144258559074e0cac19a8853159229fc54d8a92858b16642a1862b08760c1c32787e312ce289c5a98c4911790786098885f0076) (ReplayFast.packedGroup 6 0x26944b38a270d4a0d5c4f685c5034e09ec06581ab03661694335896284bb097414c8097125502661e884230131097604b8890803724fc03f83e70bb20974131806b04de273c0df856103e608dc1df81d9024a006c5ed84e9000e143c1c9825b18fe0f1c1b08413082a1894267868b08aa1242137c32f0dea09bc14c892b07c214dc130426f8b82176444b8891128e25ac43f8ab504db2024388809c84c7221414c88e284bb170429f826300761bd405e825d0532233441d88fd0ece19a455a8265101a2024128875b0e9a1c442f282ef06d215bc156858f0b3e05dc0fb8732807714fc01d42638a7e0cbc37a825d053224ac1f0826184a2166440d82bf0e9d09761f38897011e25ac21d887f0cd20d1a07ac7051231019e014800900fe194403381bb01ea21dc119c295112506ee43c8295112903d6004802900ce26a41f3825d037604c407a8ad500fd06ee43a8295112103d643e82951131019e03f865100ce1bfc46f88e100ce01fc1978ad50dfe2392033c07f0c962b544d486570a6a019c499808d124e18c42ca830707621fe402b89d70a0613e40d3861704f6032c23e83f080cf01fc4d48ad50ca2019c05dc9371252025e15a85a30ff2275c4f6406780fe195c29a89a915aa1704033865d125a02742cc85eb0f99019e2e0807f0cae14d44d48ad5119e202438882c5013a24b2027c02900fe210c42c829910ba2e8c42d8ad51352217c42b8631026100ee3188c7a8053002403f83e7007600a4027829f102a019c0ea80bb10d2156403581f101ea03f4080899d012e041406c409780d607c42db809681eb2f7c2ad81248177075414f88150176041451a8bdf17de25943cb40bb88760cf40ea829f102a18ac325807f1a020cdc6078875060e151c10287e10fc6259c5138373019602ec33481bb137e021c1df80ed80ca049a05dc9a50d4a02ec2dd8c1f10f102ee4d286a50b761b3c26c83e8813b09445b240678052013c14f803b001201fc04e886900d6019c08281250312111a033c06b00fe0a7c43b88150c56192c1f38d01067610941f68879068e19a40dd89bf05ce2b14033409d809e0a7c0148877102a18ac325803b001201fc19e843b0a820ce432787e10fc625d404e80bb1a0102764d2878f067a01fc1f3832d04860ebc54988790d4a03bc2dd80f510ea1574066887d0d622c54137404f805200ec004807f07ce013c0ea8c4f170a0274471855900d60c64148831703e203f40808a610b6e036404bc0970baa019c0488371175a0f1c54f40d980d607542ac81f10d9e2c8c17f828d175a08e4033409f83aa07c41248c4f0cba165436687f30ffe26943ad86a505de16ec0ba86cf1646049c5d682fe813b0f9c03f8b85054e21ec62781d5067a0a4408280fd0202340419b83d10846303c495830701b224d42a2809f013a18443348767137e021c1df80651436049a06cc55312b6282402f8166813f0cf419b8c0f12561e0c06c8372813b269435285bb0d9e136436d826d15c62a32027c029007601fc1f3804f013a238c035807f126221ec04f810501fa0cec07683ed053502ce0358931020a03f419d80ed07da04c449a409f907a0a4409281d1077d027632889a915aa313c12e84c50676027446e88e111ca04c446f409d935215a40358a7106be01745fa81ef007a08dc033404f805200ec004807f07ce0cf419c804f10f624c4153809f12720fcc1318d0108460cb404e86150c2219943338669075e1d9c39687510ed21e0c3d687cb06ea0cb421183d1107a01fc4df80b3077e09c204ec42307ce00a4153887b00120274495842307a201fc1a8878307c623fa04ec09d0f061eb41ba409d89b60cb41e8828112e2269436d809d18e630dc13086f70e320722059c92b065a24e447e883b119a0a0403f830106060f9400189350de6170428d87c30f822d7439584a1152602cc077827305220da40e382510dc210a41088232875f18444b883af03510fce498833d0a6a14ec29f892b126a1ac42d683e5083e2a2c192837107862dba1f1c32d06020f941f1893487cb1ac42ae85ad083e142a1f1c5c1119e202c404872b0e1e2a4c29080ef14cd0dd626d830719060dca1a8c32d067a0f9c3c789a504862a4c352893501de16ec35880f5125615742d6826f8be6107c545850b07860c9207ac97114ce31ca04fc04f126200a403f803b067a0ce41318d010cba002407a809f07a219741f382a710f6269435285170db609bc4dd40f5809e00a403f803b067a0ce41318d0108460f4432e80f5013109c61a78bbb07dd03d60278931005201fc01d833d0672098c68084230cba0cb4181809f11fa233441e802900760a04004807f0f1e26940d48a930d4a127c25080ef0b8a0a44528800303a21bcc1df80f517da02c40b34263907a02ee0828a31052229441f182fd03a20efc5f6409d87a20a043c781a90db62a4c2508262809f00a401d807f07ce19444d48ad504ba1314027887d125a24cc49b809d1235013e1f3802900fe26a412e8651009e21dc1a4892f122a165421188f70d99013e32e83e7005201fc01d89a904ba1944004804f122624a4196853f0175013e32e8131060e21e448b8423175e09c402740bb8486027e3f980cc809f09b43eb402980760f9c027809f054600a40ea8c4f051a0a445fc80fd070a1b3c12282e5012201944ad83f28053))) (q (q (ReplayFast.packedGroup 6 0xa8414e887b037e09ec065865d0c6223f441d859d0cf61fcc3ff87f9134a1c3402b88cf15ee30dc16882eb08fa052c0a78aa9089a01bc107408f8176006c150803b11c6176408881130c620a5c44b807f125604c449881d50ab20c6414883a7123203bc19584271526300c3c8403b80360a5c15080bb112e0a7443d8111067a00ec49881d50522023c1c081bf017e09ea047c01b052e0a8405d8897007624c40ea828d058e176408881130cba18c447e883b119a24ac62e808e81af151413d80cb01ad00ee00d8111017600ec08940bb803601fc05d80f715aa314207bcb850c6202ec00d829d0dfe21a45d18c07187a14fc0ca40bb80fe2b545d186ff170a02ec46f88e111ca13c409889a911b902ee4d480ba81eb2eb449d40bb97462e1405d80f504f6069c07b8933125a14fc31a82510e0503de318865d01ee249c128853f0b822a444cb40f78a8a025205dc0bb125d03d6065801b087a2e1432b8535169e18c432e80d718f6249a06bc6310b2a0c1c33d87f900ae275c5a940ab837e09ba04cc30709b61d1c51382110555019e0ea883d05222fe408d895a806701ac1f68123020a0cea014caf30916120c3748bdd16b1006e00480290036019c14d82d3127e01fc1f3803305320264055813f139d02ae0df854f09ca20ac071805f01ae278a04cc033053220ec466893f00fe0f9c495833101321bd41f082bf0ece19a413280f504c61564035813f03de07c40d38ca906be09d407b8249065603ec091812702aa088c12b80ef01560f4449a87510ea616643c786db0e46088420884dd00e601bc55c413f80d6074c0e783bf197e049a07ac0330532026437a83e1057e0b8449f807f01ea0a142a986b1027e06dc654827501f6074c2e78257048e17d42d4820a81f70efc093812100ca03ec048413f927e09ec2a983e1057e037465f8385039e06940f685cd148903d619e80330532026437a83e1057e1d9c132866907ce0cc4495883b119a15141288599116216ec08182ef02ea03d46548275024e04840f481dd01fe250a07ac307127e03d413d41038cd222c43a887570e8a269438882ad0d4e17a40998159076e0eb45a240f58196037465f8385039e06940fa856f0e921d2c3a2805713ae28b43a884f9043e0bbc30b814707e1035e0e983bf024d02660198299127e01fc32e809904c6156403580cd0ffe1d6c055812701ba32fc65481cf03dd02ae0ba83bf05de074c5e5409980660a6449583070156026414240d18b9e024204cc5530cba00cc14c893f0132033407a87f3134a2a0435284930b762aac6548bf7197e1e7402f82fb03e502ae32e83e705320cc449588fd107623342ca808f84ba170c2a28595060e033423e87f900ae275c27c861709be0fc406b80d10d86330c1cb405d8a8a072a019c93f00fe0f9c019828500ba06fc272808f02bd017601982850aa6225c49f807f07ce224402e826300d60f141f68b49066a0c0407a83d1084a02ac37a86b1011e06f44aa8c1d01ba0bec2fe408f80d6154c0f981ef0b6e0584071815680bb00cc142855307ce023c44b8881110e205c49f807f0876151c183864f0fc21f8c3a289a512ce289c4ba82b50dea1ac44b582e110fe19a435286a7054e16ec24983b90b1217d407a85b71556061c08181730832117c09f4033927e01fc01982630ab201ac02e81bf09ca273c28781d3063e0efc0ab812680bb00cc13185d907ce023c44b8881110e205c03f8891128e054c37a896b10fe19a402e80f5084a29fc10287e10fda162c2cb89a50eb61a9435382d50bba2ae40bf82ee80bb01ac2ac833514de0d8402e835f078e2eac0f981d304b5081633483d1084a29fc3f087e30e8a26944b38a270d4a1a9c15385bf093e0c2c18786bd04d204bc1564153912e17644a388910066098c2ac83e7011e31042ca87f30ff209744d289a10b762a043278493084a220c07a403387ce023c44b8881110e205c28a833d0a9208143f1897518821bd44b5887f02a622440df854f09ca00ca0a9c549040a1f844d286690d4a0b543f587130fc6289c4b387ed0eb61d1421d830707720a9c2ee85db05de0d2c0a9817f06650a9e27c8b530c32185c37682ac85372e1400d425d8cba2e6c35241cb834e0252033c8430532013e5c2885c803700a4004804f00ce072c00d82d28397224c14c8930803724fc03f801b050a072c0df825d04c601ac11b829586760fb212ec07f050a06fc13786f507ce0cf412e8299073909be358831284bb197431882d9112d072e00d8285127e01fc1f381cb04ba098c13786f4850b24d4138c299112909be0358567078a0fb43588b49067608dc0de8c1d06520dc45b742378ace01ac11b81ee84bb072c131806b00fe006c49f86310cba097414c892b126a136c2b383ed16920cec18082b50b461fcc3fc89a513ae1a9428085bb034e0c3411bc1f3046e16dc1df8103024909760358897112a22442b384db0a722d2418082b50b4629720e5c01b127e01fc1f3833d0672097437a826f053224ac198893507e60f8404d86b1057e1d9c132827101ea0a143538493083a2aac0818c890f3a32a42db827b0232046c26a81eb0796072c0484285860e136c40688050e9a289c2b7821193da084427f427187a2108c142426f87ce205c4438881112e2244047896b0a8210ec10284db10fe1f843f186691656) (ReplayFast.packedGroup 6 0x3431d86470c8a190c4ae802703b6013c0258af110f606764988d05112d012e0ef8a2b12ba313c0ce82510095067615f819d080d012e56a81cb020a27fc32b86d91a1628e402541cb922a244446988b70395076e006863b0c8e190c0ed804e83bf25740eec0ab10f5076e0ed8af11262289444b41db94562e1447784c50151012e02581248187028c1768526809f003431d804f11d9009e006863b0c8e1914321895d058e0b2c3b3802703b6030c0cb41db90ba1ce44204027801a18ec17482c70c8e1914321895d03b6030c44c8a2910c2009c44b40c393fe030c14641db9086290c47641cb8cae2462013c817004d066e1b2859f00e6080410f419792d62182076c0ed012106562e08a770bc901660ef8058832306e40ff415f80d6057a0bfc631157d051e217814682e72c340f34035806a209a02cc1d500b1057e015840282af14dc4cd40fb989e090200bc01701f5055615f838882a7190c2de414b8c86090a0a3c64919ad003e0078964810f313c04341438c922de2014c6b1005104fe31788be800b1394002406980d20e1a09dc64914bd04be31986cc809b013459c40f789621082075c4890e5d035e33882bf185609e415b8a0305163294071819b06ee04ec045895881a701340848090819b05d41d484d48187075448a40bf8a7a23ea05dc6af0a1102ae5c28876804714dc2e085950cba1b345db87ef16621fcc12a824d073225c44d28acf0d4a011c0c882cd0045026e38b81c880bb10f402e40998b8214dc04e405d80ba035a04ac8cf13462962047c4a10d91015e17882f709f1009e166888105a219743188bbd0cae15544488535110a03342ca8c3114c6025418387f9076e0eb40d38057004e2d1201dc975188100be29a88fa8047329c0e4400d80fe006c14e82a1052e02ec43d889700460034471802f0d62159c1e2803b03aa0f4a01dc6b1078a159c01d827b07a601660e881db011d00ee358802907ce159c41e811104ea045c01d805901d5023e2fd85fd0b52175a02cc083078a1ac405f80c3051e111c0b882db0916120c3468693003a18942c085f28077159c07c402f8176006c150800d11c60a7443d8297112e008c47e883b119a044403f83e7126a0944017893103aa15641d38319051a0a445fc80310656246416380ef152e09ec1e884270ece0b940d381bf152619a4111892b06621e643c88599165a050a017c2a1053a21ec12886770222023c128892b0662166429b899b077a08aa006c01b054202ec14e887b052e225c0118677107a044403f83e7067a00ec49a86b1013602ac014892b06622ecc15f876702f6016413d81a7195206f400681d5051a2fe44ad8bc505c900360698307087a0f9c49883f309b600bc27f800d0f6a28d436983731231016608883e700b20754018405981a60c1c21e811107ce24c41f984db005e0034018402f80e206cc02c802f0f6d003618381c701ee136c47e883b119a00343c1878d0f1225c438689690d5227b427f85c50b4a08640a7814908d604bc4b1400d860e071c07b88fd107623341f583ef08f611ac30d83d5013200343dd87790b8a1aa207bc4db0356065c642403b85420a7443d867704a200ec13c827b1766069c0df892b02f625e445e403b85420a7443d8297112e04441f3803b0061023e0df817902f62f5a01dc2a1053a21ec14b889704a219dc08881d5126205ec5eb83f302f2069c0df892b06621c0a018c28d05222fe405f8ca9194a0b940758239006207aa011c01b052e0a8405d8897053a21ec088807f0226197401d89350046023c471883d037e045c13d80cb04ee157431881ff019a11f43fc80571552246425480f9042e1e72047c1bf04f6032c13b855d02220cf421e80f503aa0ce40bd80cd08fa26ec61687ff0ff224641e7870d00ae052c1f581290602144c28785af0b4e187c0cf82c30dd20af42528c54804702ec00d82a1007624d408881130cba0a5c44b829d10f620f449580230aa60754146829117f20b1c07785b703da32a451a8919056a109c1a2402380360a8405d892b011e006c15080bb1262008c03f803b126a238c1e28567022203dc08941178ace16dc08a81d103d904562b385b717e6024207bc65d00360a8405d8931056a1fcc4d28c370ff2275c2d184db0c620a5c44b829d10f609ec0d381b7195206f4280830b061e0c0405889a511c624c432e80f7058e1a9435385c50926085c18088e30cba18c447e883b119a20f448c833b07a2127c55c835d0d7a024c0ee80870ecd03de14687c703ba0cec1ae40238176006c150803b126a238c2b381110226197414b8897053a21ec03f82b50fe61ffc4d2875b0046045421380f91232010c16386a705de124c124821719521e740e681ec808727943e340238036044405d81130cba0ad43f989a5186e1fe44eb80570ffe1c3436b80cb054218c414b88fd1076233401186a50d4e171458180430a32197415a87f3134a30dc3ff870d0eb605ec23e8369029e052c03981590aed010e2d184db0cba18c447e883b119a13ec27c81ab03660c2c3bc800d07aa30b2011c0cb052e0a8444b88fd058e0b44175828f13ca03bc05f81170f3a008c23e85850085023e00d82a1017624c44958111012e044a01dc01b022202ec08982970542225c14e887b00fe12c401d88e3011e06fc13d80f71262075418c8ade81ef)) (q (ReplayFast.packedGroup 6 0x5e0178025096a00bc01a885d0156009443d895d040a0cdc60789311232077449c865d114223f441d88cd0182005c097867d08da0e2c231898102821d9c12f81b50e5a09cc06580cf01aa05141fc8a49055a0f3c3754141805e2174012887b127222844ae8001015620f416f82dd077e02440328125024e0a24072879d037207e200bc02f10ba1974012887b12ba0004055883d0fe61ffc3a289a50eb61cd446789350aba072c3b3825f055a2ac409480cb02820bbc12480170d0607b40dc8d0d02cd005e0e881cd05120efc00b8bed02cd072e16f82dd0b6e0efc0488065150e0492060c02f006a2174055802510f625740008205066e303c498891903ba24e441e883b119a019c3b380c1036a1cb455880cb02f906d6500847f04be19744ae8745134a0ab41558a810d4a30dc0a2857515722ac44fd836881830094017887b04be217432e895d000220f43f987ff0e8a26943ad87350d4a233c2dd89350aba0ab41558ab1028207d406582ef049203040e881cd077e005c0fd40c18526091c0f881011581019e4f2828d03a20efc09b81b502cd00d60178025096a00bc495893903fe0ad4017885d0156009443d895d040a0cdc48c82811256077447189390cba228447e883b119a1fcc3fc89a50ed6275c35285bb01821d9c0e5893100ce075429889350a6a00d2060c02f10ba02ac012887b12ba00041028939114220f416f82dd077e024409b8065024a049c14480e50f3a030427686ce840b2d0c0828b870671080607283fe839714ec0e541ff804a00bc43d89391142290c06041dd805e2174166889705961d9c163802510f6257400080ab107a27940ee828c83d3170429f851a83bb07441df8137036a1e7201fc03f05f106ee03583ed062e08dc19d413180d627fc521829481871a8428d40679262154c41e806703aa19d4148805f020a03f419b8a090f3902ae017802510f6257400d890c805f26a4017405b91120fda017c05b004a077406180ab12ba00040178ad51259016e017802503ba030c055895d000219445c28ad51266089c49b402f804a077406180ab00b62e14493895d0002194449485c10c6600bc32b409b81361dd202dc02503ba030c0558b8500b608cc06181dd170a25740008651125e165409787f913ae1dac3f989a5118a23d441986ff098a195c46f89150a6a00d416389e502fa037c072876e80b7257400086510c66008c0dd895d000219443198023106e232414086ff098a195c47089170a6a016c09887670c6619740e582b483bf1d144b889a5055604ec61b8c388397097c26d895d0fe61fe43a28971134a1b6c4eb82ab027630dc1ec8c79032633ba098c95d000218cc011805b02620ad20dac05f01ca049a098c32d09b619743f987f912e226944eb813b0a3630dc54081c70b8a128424f80870126272c18281ca80b70b1c4f2828f02fa03f40728020806b19744ae8a810d4a2f84250849f0b86178412a80350d920c1436e813f036a016c1a6840506a502ae43a8131000202ac56a887c8263190c3238c6910ee23cc43040ab8c5e1944055813110f1030e0ee80c312ba00340008ad5121e19040ef8907177a195c4de89090a6a31ec48541df970a2574006800115aa243c484865103b6242a061c025018621ba0eec0251082257400681dd10a105d63c384890d622f743fb8960804b09ac061802503be07a4486883d112e039c323800102ea24e42448c5907f105d60ef826b018607a44868025112e191c16680e70f620004073883d18b20fe4231865d125607cc31781270cfa05d426484c70fe61ffc4d2875b0d4a0bbc2dd824903fe24d41a185f90a6a154c046858909b619fa0ffc62f0cba0e5a0f4c1df03d21bfc0f141f380d6017c62941e984d6030c0ef802511160b343238001134e19444d48b851216241c484853703b6098448741e7952e03843c9402584d6030c0ef802500562432012c1df04d6030c0f3802b121e2e1456a89090c8600920f3c26b0186077c0158b851212190c00086511352242c0ed890683bf09ac061885110ba077637f884b03ba217c51f8ad510b62e1442a839b10b2264c42941dd8cae26a42b2885710b630ec0edc62f0261070e07480e10f5106763e5809c82bf1704321865d11f6167430185e511621f2c1638b1281f3038c0e1827a818f18ec00640338066159c07c815e80930124023851e818700343218647018621ec42e819d15e1030e00686430096030c43c8b9710ed030e00686470c8a190c02580c7189e030c5cb88ed11de195432b86b30ac60ce468740c390b6245c497810517de030c32b41cb8b4213e2063c89714522e5c44a404b804e0a840e5804b004e031c14e8be715aa21ea0e5c027054201720aac297112d017602e8155112e0a5c01341559456003202ec04b004e04441f3805d001a190c578893103aa00c454b80c880fb0b1c165876702aa30aa02ec04b004e0034321804f15aa2e140bd891f0dfe10e4239839f11bd013e16382cb0dc5012e006895d0c8618ec0ee800d0c76191c0258a29170a225a025c5d9001a18ec321860d0c1618242ff8027009624e4578893103aa28d41468bf91952013c64e82e50f3a091411c899f16321a0c4958c5d11c614d437e404f83aa021c052854f0ab224ac471843d00f9012e5c2800d0c8618240138b7f0dfe237c02e8348804f) (ReplayFast.packedGroup 6 0x1c4017887d17f60f6c49680350cae194429a89370e6e2e144bd80e901c224cc4c287bf0b82124c4f282c704da183a038c02f002e2fec017891b11ca01c44928ba3126e2e1461a4071805e246c472892d0046005c08880b3170a1514499832d0b8229544b8819c805f008c00b8111005e02ac0548657170a194429a897b124e24a4038810a8157244c00b80ab123a237424d84310c8a22bc3c58b850c0a1e84493878f193d02ae6328b85124e237432889290a7e01c6128815e80af0e8c609402f805e20e400b402f804600bc02b886900e22e1446f407191b218bc32e80170222076c05588db0936308a017c02f006a2e141ed862f067221dc32886571332261432a892f0a6a041c2498737098616540748b7d0d9a1dbc18087f30ff227944d289d7058e13e43058a80805f145432181db067200bc0568339130a124c01783db0ca21cdc01089e5058e305202bc62f0046005c0608057004a2e1448a88af123d015e08880b302f62e1438f88ef106624542a2862f0b2a1b343fc89d700ae1fcc3c7865d04a223ec1cb8b09058e0b4435083ad076e0a3c5a280ef00e1030600b811103b602cc31781db002e00945d18921115e245a059c0ab015b194443c40ab989e194400c802118b21cda010c0e901c2008204fc42d115d01c61eb840a806b00bc2a88338805f0f6c5764025888610c44884023804a2e8c01140258c86195c5c2890900960232011c00d120e0034487862f12162e140118908802f00bc01a8935002e069c42e802510f6257400080ab107a01c42ae806700aa027c274850d015a07b42f785f10b6e061c26b40ad804a00bc43d81cd13b1019e273857e80ab120453e4035802e069c017885d004a21ec055883d00ce00d418d856114a601545a04067805e0094055887b00e2019c42e895d0002122404f84e9015a00bc038885d0156009443d895d0002019c00b81a7035e094406084b50912027c33884e9031e238c4ae883d11fa20ec10281cd12320cdc0d28c0f040624c41df85c10a7e0cb40a587cb032a179c2f282b107520eb42c780b314750306017807110ba02ac012887b12ba00040338489013e0b1c16689e5112d019e0558071002e069c012802f10f6257442e80011272228403387670182118c24084870f921ba43f984e7134a2be4498854f0a1e14341fa857d11a903060338025005e02ac038885d013e13a4056c4b5002e069c0e6897280cf00bc49c865d004a21ec45080ab00e2005c0d3895d10ba00040ee806708c6120424387c90dd21fcc2738673134a233c498854f0a1e0fd446a4067805e009425a802f10ba02ac012887b12ba00040388981107a081419b8c0f0282019a04fc03913021e72038c017005e009443d8035836224aa00bc017005e009425a4017805e2174055802510f6257400080170912260441e8035013e01ac3ce80ad018224d4038892b0ac20222060c5670b6e1c2a038c02f10ba01ac055802510f6257400084891302027c056883d00e2089c5cc893101b22e9c5df40ad830e2f52038c02f10ba02ac012887b12ba00042448981013e1e740e6883d0342089c49888eb137e2fe404383dd077e0f1c5f54035805e2174055802510f62574000801709122604471820512320cdc01a8039181e1e7449881cd037213a4196826f034a24d40fa853f015a01c43b3825f071a2be2038c02f002e009443d895d10ba000401a80ab0912260401c879d037209bc49a88e3040a246419b8c0f12620cb429f81cd09d20694056814b0f961c842e081f5031e20f447e883b0ce2080c1df8251043a086c0ca85e70b3e163c15883a9147601c4059c4cf01de0bd42498785082102b62e081cd031e00bc42e82810156009443d895d0002122441e88fd1076233416382cb05a20b3c0be8a3b0ece040408d8119040607ac0488249015a024c2678ae90dc2124c38b89f5039214840a987bd0e42201c0cd8b7b0d4500d600b80ab005e21740128035016624d201ac87b12ba000401480350ce20b02059c017016600bc495885d0156009443d895d0002081419b891911c612244c0883d01821d9c3348095126207541488101019e004c02f80e5009a049c29983bf048a290a067c79d177e13b417282450a650306017885d004a21ec4ae8001107a03040be82df05ba0efc07640c1805e238c4958545002e02cc012887b0c6e2174055895d0002081419b8489130203943ce81cd0b320944113893109da23ac0eb853317f20f7408c85bb095e22c426786110752178a059c02f12562174055802510f6257400082c705961d9c3388035148624d41138930813f03942a640398646080201ac4890d620e844b083dd17b9005e012802f096a00bc42e801700d624e432e802510f622844ae8001015620f401a81dd063615841b183c700721d9c12f80cf025e19f42c484630972253a01cc06705be344a01ac02f002e009443d8939114224ac060803501aa0304017885d00d6009443d895d000202ac41e82df05ba0efc0488137024a00e408280b3126a156404f4035805e24e400b8035125503563b3825f056a033e017885d002e01ac49c865d004a21ec450895d000220f43f987ff134a1cd435282730b76032c091810501fa03640594035805e2174012887b12ba00d400040c1805e2174012887b12ba000416380358262290c49a81db1261)))) (q (q (ReplayFast.packedGroup 6 0xb1c1658a430ece24c40ed8935013e24640218ac7137e06f408a4055809a023443d804d00aa0034027883d00c70c6c2b081bf0a1e2d0430f84e91929015602680170152013402a892a80b31a9430786430c8a2bc4249893118ce2ab202ac04d009e0304161804d1272005c02780c1056a1fe44eb87ff0e1a1d6c3f989a50b46016414b88970c5e003432e82a502f60da41cb82ef126a0924125856700ba069c654827501620f7c1fc83fb08c60154180856d0a02018c59a84db1261018e47e883b119a24645788a81093e128436586e1140a04d40a680730ef1017613d81ed01d203840e6879c80b3013400b8297112e013c49c862f001a20f416382cb1486034c3b389310676136c0ed89350b460ad41e2856707da1fe41ac806313ae0c0418a8501034e09ec08b80e102721e7437481cd02b5013e026890d002e0554056804d8dfe003201ac3a307ee0c5443640318c4613b402b402d804a005a010c5c10139003600b8021015200840068023802e0a5c0608897015a2432006c0170042008c01682bf006200d400640458cd204b424e8283055900d614b88970192064404d4031801a008c15f802d0042005c0888297112e034c06480e901c209d43ce8a51039a327408480f505ca15ac042806d01f500360108023057e00b400b8111121a003432186471262225c0ea8031019100b601a8767004600b419b802115e2005c14b829d001a225c43d890d037e303c13d893101d203840bd879d09d225dc04b8934806b008457880210046005c14e800d10f6243415f80c0805b008400b80a9004224ac4718017123210c419b8af1107623340118677006a248c0168185093624340608bb3057e1d9c3348ae1009e2e54406880b126a0a5c231875b0e561e9c44b836905de092c02289310aa62e1c0ea8c9d009a14ba022c49b086214ec19689f3081e17140788172806b008c01080170222011401a805d02aa1ac4244883d00e2316413d83fd037a0c9c2d883c300b20a345fc85b716b60b92038c0e901c200643ce405d808a1d9c0108935009f008416588e30cd224ac48c809512621514578883b119a005c08882510b3205ec14b82ef0206225c3a986070c32075451384fb15be311a01ac02115e200d2022c02300420afc014893500ba03044864035801a2432010c021002e02ac012c111053a01145f34021809e008c56a839b13522e8c00b8023009e2b540128035022201c44708ba9122e24a4490849b030a020c3b3866915c22e5441c88051016118c00c8c4f144e1cac0108c5904f60ff40d38301170a24bc26d853b065a13fc3028408810732040108a9680e3008c0278ad5006a005c03887670106236446d8ae1030a2bf2041cad510720cdc0418557074d020e3348c750a8a1664128861d0782247a038c1110ce20afc0388838809f008c0278023002e020c05d8509037e1ab465287670166241448580c31212001456888310d1e00f413f40c3830a025e1288bd6810700d40118017015628fc04180b3120e24144858545012d02ce025800d0c862e1449740ab95aa008a04bc59904a20f02041c8d70096238202dc6210cda19bc02d407184ee09e46278adf0332325201ac023006a005a027c04f12ba2b5421b404f90de012c51f8878806b044414e8839009e011456a88728047008c0558023006a023443d4035804600d4041809700e1026e07480e10f3901c60118070812f06fc13d8277032220f405680d3121a0acc64a40838046005c05480350046238c0418919066e303c49880ad121a0cb400b8111037e09ec07480e10f3a07340bd80f50a6a157449a814b0ea226d2041c023058e034c1658767058e00d4011801702220a74056887b121a06fc13d80e901c21e740e684e9147603d40d2810d0aba080c041806d04b607aa01ac023002e0554011803500e302b448680230186005a01ac023006a248c49c892b11c6025c038801708860614317865d107a20ec466829d01a626fc43d82df0122024c5c785830b460e5c3f989ad126a26941d5809b1262190c66f4071812e008c495801700e202a204bc0170046238c4958939058e02cc0548a43008624c40de8097019e2432069c017053a02b4021887b121a06f4067c0e904f502ce00b802311c600d44918443127224ac31788af123100d6011892b002e00d43b380b3121a030e14e887b058603062928bd28167008c49c88e3002e10f41838b28815b012c49a8017053a003443d864315e224c45c381d50aa6026c0838257195207b201ac023006a02ae44b8297002d00d6011892b002e008c01a80a9853a21ea046c29d002d00d601189390c5e19744718017022200d4038840101522434633873701d203840bd879d1952168c15a8397039a056c07a87f9126a015429a8553011a275c5be84db171502a64df804b126a026c04b893081372e1c0ea8553020e034c65480a480e30a0401189390c5e197447188fd119a005c088891915e20cdc2d182b50fe61fe44b889a513ae2a04352849f0b7601c449881d515be328c298407189b614ec61b813b18c6171427c81ab060a026a01ac0231272238c1638a43126200d448c8043012e243463380e90e6d00d61638a43126214ec26d8643002e10c419682b50fe625c406181a8804726a4011402f8b5e142a012c02511b6009421688d88047005c14e80170046) (q (ReplayFast.packedGroup 6 0x61c00041ff894a00020fdc4c9000107e6240800083eb0f2c00041ed878e00020f2c3c50001077e253800083bb0f0c00041d9890e00020ebc48900010756358800083a71884336866f0069073e2178c9e83970944485400180022154026841681570dfc18880ab077506f62b089cc80030134491863b000106ee4af802c83470e441c7836281d713a40d1403581d600d20abc11502d60f7c0ab41b58b561c220d7c12d0c49050e4b885c10a7a0cb45d0814281a72a94146407181a601c201fc0d3007d00c6069803080af034c02b411781a6045a0d6c0d318b105b6069816c8353034c64a41a181a6315a0cec0d30b6d066e06982f88297034c2ad40d181a614aa048c0d3012102b606980290f520db41bb83790332000406884b101d602b20a1c32d0a8217040a180ef0ee6052a039c0d30f520be417e843f0fce01cc3e841998c760032066c5150199031e41080c68183030406340c38186031a018c031018d065652180c6830b303c0634005800a031a0becc8d018d05ee4ce80c682eb2fbc0634173993a031a0b7c99f018d05b64ad80c682d7235406341679412031a0b2cb87018d057e36780c682b7325c0634157874a031a0aac381018d054e5b480c6828b29840634141970a031a09fc5cd018d04e60e980c6826b14a40634131839e031a097c5d1018d04b627680c6822b0754063410f8aa6031a086c54f018d042e2ac80c6820714540ec40f38a62031a078c52d018d03b628a85d281c3139406340d98a2a0cea06bc5150ad5035628a833881a70034325893d189e2062068c0230fa1033e3198ce710f5031e063809f10ed03361e480850ace17ec60280328193017c619404f839a013a063c00d018e0a6444940c7818e008c48440c7818e00ac42c40c7809a0a8449840c5860213f2022c2d70089030e035855903dd030627289f8817701ac0828b4314a2141c091405180a22162059c0e10e6d02c6316862910e902b61be801f002a007417c82fd07ed02ae3b0877e80a3014400d800d10220a7c14c88411086023c05587b1190e09ec62c8c530f2606dc1fc83fb062a01c42408ad7058613ac33986248157075452181c304ea13b40d68c9c81370f6c3124051801a014404ac29f108101d624d840e80a3025442a800d0c76192c00d881100a20a642ac8843148607545c3816d03ca03bc0868add10a61ec424d885701360cac20787910f1e25d43f082b500ea217a04dcb87148605b40ea8559074e14c454480d080a301441ed8335143226140b784ab08b6114c0188624812b026c42f801b013e210400687db0532210c04782bf108a32740e18c87012a1ea2047ca21011d026e04f8841001a1f6c42a84770cba0034313884b0c761fd414c85471086215c3d881bf013502a62928792813f0a7c006401b8036214204dc54f03aa03d204bc48518150136325804c812b02543d88856812b0b2c3348855001a18ec03a87e1134a1a9c5708493042e214a03ac00d0c520f7c008863b0c9e150c29c854710b6216442581d5170e2ddc5fc8a3515120314256807508c22b5c18a848d0b6208f2047c1c304f101c61ef80710912015a046c543027d020e51387e30f5a26944b88a5515ee1014327407f86de0dec2dc407d8c5216640ab407389120fda038c16b0865018e087812280bb293c454405188662464028885c80b306240004051885a248a017c889005d013e0dc81ec8087116425740338792279a014c2a1001900962e281c90a39002600d8851001200944838029104a239c006863b05320a7c445886f0546322448189a7057e228c334805112120cec02c890b008600cc3f087ed11ae26943ad804f0d4e30dc1b48717011d016600685390dbd01465c38c9d01fa1f42027c9a512e230dc0ef813b04ce0722014c90f120e0ad43fc89a10052010e006863b05320a7c445886f0546240c01688d70ace01ac07983ed19d601440dd402d8c52151c217864e8053243c006863b056a1fcc4d28a8109261fec38885a30cba18a432586b51216150c1cb8251019a17a2004c00d00360b1c00482cd1116214416588a301ae338a00dc00d0c76006a004c009004b003431d800100fe2142011c0c70019005e42289ff1149002600686f1059a0b1c31d800910a2241c445890f13fe290c481890909b6076c29c890b0262235c217832d02a2193c3508b710fc10036026801702aa00a40168023009a248c00b817b004a013c026883d001a005c0608bf1057e159c3b3866900b22464578842d0936010c5ca824908c601740db8ca907be015a02cc83d019203a407082750f3a045c0e68bf880470134011804d124624d40128251002e05ec140804f07ce003419e82bf00861d9c5eb8286808700940268bf1057e0bbc57387668053005c0268025009e00342448043126a05d435883c50052278426681650152013441e800d04ea045a021c04d002e02a4006804f004a122400b817b009a0f9c41e804304a2030415f82ef0ece1d443348bd7134a016449885bb0062075418c86ce80ab19c415f869a80870094026807c804b005c02a8025009a003441e804f00c6005c026892b0152013400b8155009a24e4317801700aa248c0c2804f0cba003415a87f30ffe26943ad80c10086312c1cb82ef123224d4124856700ba32a413a816a8087013400b893900aa248c317883d001a) (ReplayFast.packedGroup 6 0xffc4df832705820e4c34d4013801e004443a80a30802048c0b0812701fa062404881d100261e5c634800d00fa02c400a887d03ae1fdc1ff8731060203444df8973048a218c16081a702be19a45c18a4f010621e200ac00d037621a42b3810b03b621e2009c00f02c2049c0c4809103a2048c07e801110ea028c2008013004e069c01f8b3f07fe26fc23181d703b207e40fd886310fa005432a8663019e168c43d86810ff2275c368812f02bd009e0078161024e062404881d103d6052c0684011801e009c02f801110de039401c8127008207640c480768023012c013801109e6003c43c8225014e04040c38bec804f13cc03a80fd0202009c43c8225014d009e03a80ef0332003405184010222009c437808b066e21a40c2842f065a050c3f08abd0c06181460681e880eb0034279800f01461004088816501b201d4013886f02ae10bc19681430fc22af4300860319ce07a40bd87bd0f2e201c583407580ea13cc0078879044a013c3cb825501be0f7c4ee812107f208d40c381f9027901d611f800f8146100400780fd0202095403a808b066e0614064855d18ed03260518401066e061463b80a7833a013c064879680eb028c026887b0856003c08080ef10ea04140488065023e029c08a816d03e221e40be8a7f065601d208fc0a30936013443d80b1085618fc00780ef0a6a193c3f0878f134a102c3098b3b0d4e0b1c08f41058146126c43a804d10f602c4215863f001e040407e80ef020a14d432787e10f1e26942058ae10c26218c59d82dd023f065413385c1023b071443441058146100403e806b00be0cdc434879704ce059a03ec1d103de07c40d38249033a08e443c807d0329029e0328875009a21ec05880a3085618fc12a800f01fa100406c85390c9e1f843f489710e220184434813b038e07c412c845710f10186032806106c21e5c0e680a6801f003c147404186460704020405985521854157400f8146003c08a864903a2095402c800d0146003c08a8649039a07443cb810500be039416f8131023d003e0078a510bda1e5a02cc0df13ba05a404882e500b204da082c0a30936218c1728ae102c6051c10e8208814708cc4e48115020a028c08e800d0c7a054a082c23b04660414092806b00ca27240e8811502e2024212dc23b046604144e481d1022a08fc2238091043a05c60b880d5158508fe0328189024908ee4ff82338222027c43882330f62039c0118902846b1ebc04882df051d08ce015800884130824470804b11ae08cc3b180e5190e1ee2119c04b11ae0a7c43480e7036e09ea104c7b913b608242ae811104690826088829f10d208cc02f82090ec606dc11acb8d001108ce1198c890ec508ce0e681b703dd0826027805f0ec608ac3dc404f839a06e454c804f046a0674080829305be019c10441f583ea035a02ec0b10fda1f8c39a8a27149e01745428874844b21e42ae8874843b01ac09241cb8c9e0e5456940bb8312061c048408b80d602ec11280d9011506f60f2820082f7075c4c040758fc21e3c03a415790de2104434822510e905160358126826b04d42fb410d822a05ac0b7810d02ae2fe41ef823b033a05146264153953a041402c84468263016404840e382721b1a06ec11517f205b2063c5a50b2606ac10e40a183ae1a52045c16501fa05ea044c5670465001667180890396022c487890b0b3a003431380050a7a2e22045c00d018e00340528a0d037e12f405082bf0f6203e43e881cd139e2a6401e8371064a0f3201eca45041207ac042808b047e046c4614005814a037407081bf021a0014415803d0f610376052800d0262031e150885081432f6c50180a10fa10226052800d01120a8442881bf0aba03e425e80070fa1022600680c70c8602942c485ad121e189c36687f9134206fc2ae808911ae03542a082990c9e0a84445842f10a203e44818b9110550226052800d0aba06fc14c82a104f6222c42880e301ba01ac04487d0826303840df81bd018612f409887d0818f054c42880a5018e243412d81151419054e0a982a11219033612c80cc84cf10bc24d815084cb17044ca8ab4814b097c006409389b618f404985430c52192c2cc87e10fc61fa44b88a270e221b4427c85e9034e06cc055833f067a31cc06b81c70149098631484fb09b2189212fc2a10011097600f8b1684b703840df810d139e1dc4415409b87ba07e44a740638062026a02dcbc91302018a00fc05b003e027c12bc1bf04ab008c437421d843a258a126c21d1769091e10e89c0800708740014243843a1de2040c21d0101090610e8774847b0874364419b843a197a0b7c11502dd016e006805b003e008c671405b84f6187c02d85b30a2200f400f827700460a8414c8851111603740c8819a80b719bc336801c803f19b433788890c3e016c28885b3003b007400f80150159016e336866f038206e402d848d003a02b211bc45904f908ce0f28358845706fc25e422381c206fc086850c84430f6c4d54035806a074c2d48694843b087404f886a843b003401188e70542213414c802b110d08460eb869882a3190c0a841438c86050a041c5370105011e0238cee805f0dbc01740758c8a01d20f4c64303d1033e33b80ce831b12c40c6420f8962123a105c4b10d7500062678000840b134c0004203899a0002100c4d7000106260c48000830f))) (q (q (ReplayFast.packedGroup 6 0x14d429c8543022a05cc42d813f0386025c0d683f88007003414f8841057e211416586690306006c0cc880f108e1f843f687eb0e8a26943ad87a715a61a9c35282ef06d2214c24985bb04520924128885b000600c42d4868f0b6217ec00e83a908c213040948475055e07f4463403187b616ec02985f50bee1a241d48625098211d446385c50061000e2b3810f0006212a029c4630d220aea023c00d012a006c0df80468097075c00d800d053e0a6442088430026213c02b4049803606fc06088cf10b6011e07581c304f501160eb869a8087013443d82a110820006026887b0532000443040418046242a01bc3dd129d00963858102802f05bc08a80d2802b18ec103400f81ee254c1ed8686801718f43258299053e0a8400588431116078c430400b81aa13cc12d801510a2214c42083db04f6261407481c3092607fc0e689e5001e03d41638ad701ae07740ec80fb14f601b4100808503aa002c5e3885e802b096c428885310821e4c1ed80b28017096c428885310820f6c20d827b0212070c4f282e5056a0a94029825b00b9000e31e86290a8e110432787e10fc61fac4b88a270f4e012c17883050306005c125824f0532000c005801506ce019419f8040802b136c2a3863d009208f438b82470b261b440d580248017136c2a3863d088218a432787e112e2012411e8717060a0bc43f587a70fc6289c25d84bf08ce0cfc12380150b2606ac3684003830618f42a384410c52193c3f587a70006119c24c40038c7a151c22086290c9e1fb402182a1053e0a6400b824b0306012c1848305060e0bc43f587a70fc6289c38687e112e21d1426d864b006e146c28e832d067e130425f847702b2000c2c986d1034e083402c80448007000c12087150dde072400581ab01b6196436840378c7a151c22086290c9e060c02587eb0f4e00dc19f849d097d011602980a300b900de314863d0a8e110432787e312ea012c1788305002e092c15a87ed00860a8414f829903060c24513870d0fc226944b8878f0e8a136c2798c73008a164c36881ab006e04ac023404580061c5400a818f008a2db400480530146217c420884503862a5a02ec1791081014e02f889880870ba400b40378356084c0e4804702921c5405b80b9006e000a00bc1830c7a151c22086290c9e1fb43ad804b09b61f844b887eb0f4e0bbc00b8c730a3a0cfc56540178a8e18f426d84410c52193c3f0897103061fb43ad82ef00ba0a640258309060a0bc402487eb0f4e1f8c4ba87290086069c27b81ab03921c5c38e819b002e08f4037881d00ea087c1a082430aea146a00bc2c705420a7c325807b05920184029801700bf210c0cb887e8087151c31e84db088218a432787e112e2060c3f6875b05de0a64025830505e201243f18a270e521b442c9804300061c5402f8193043601bc126406580ca130203acb0f076a019622484be80c318f4220864f0fc225c43c782990c7a0cb428d822f00920054023871b07b20204206815d039d012e0c1804a80bb08c4373404b89b6151c31e84410c52193c3f18a2709f2012c2d2859309fe08540d587e112e201243f587a70fda1d6c177829900ba1c54021805f0a3a0934350818080bf08b40e4405d8c7a151c22086290c9e1f8c51384db09f2012c2d285930006010e233804280a7044c11d8898802f005c11d8840802f329400b404b8b46162431e8547088218a432787eb0e261f8c51387ed0eb6136c17982f111a213fc1a581b1042a21940218463096e015417782cb1135010e220863d0a8e18a432787eb0f4e2c3c26d87e112e21f8c51387ed0e1a1d6c0c184c10976010c17881e109fe085435082ee808716942c984db0a8e18f4024862900820cfc27f81b3043205340a7844d016a031a020c4db009231cc28d822f118d00fe336857880730c744c440378ae615c2016c0e70289009e108869d0c4219b42da83f68033007c34c40158a36147c11781c880270f6c1ef81a104f6039c00c81a880231214393400f89de161c3124001802204440048011001e028c200801301ca009c01c810102320054016800d007e192c02088750a7202c426d80d90002096443c80d70b320d6c18084f913ae1f3c0104001815e00dc03c800106de12ba020c1ed03e900fe00880b10146100401680d9002a009c00980e501be1e5c0e683e710ea003c0f88061049209644348879085e024c55e402d802a009c00980e501be1e5c01c8101039a003c0088875014610040a0816d025a057c43d88790b7618fc2a18599013a1f343e78a27134200b443481ed0216030c1b181a70189005601c81010026039406f8797039a028c2008091002a04b40ad824502bd005600780a3002221d4013801301ca037c3cb8039020210046348091001a01f400a887d03ae14d408c81cd019626fc068886305820b1c11c81eb034e00fc18083f70c42010c34d8b830002162443c83a904c900fe4318669016221d4527805d010600b408e4039804e003c11f84470249009e00980e501be1e5c0c7801110ea219405184010502014c035811b10d205d463484db0a760cb400680b1085e00b40a887e10fd6127c4b8871318e6146c1a785c90b8a0c140e4871d0485004e007801300ca009c0488101030e0482013c013001a028c2008c6900d621a40088875001e009c0dd887c804f017c03581d70fee) (ReplayFast.packedGroup 6 0x14e426d85a3035a19fa008c06b0ace039c016802b02c2016c0d1819d031a083c0f88085079201a403f80110269004e00785430015003e011800d014a0a64010802b1121001e0068007014a003401282990542004c00182bf01ce06b4013802d00d600ac1fc812302c20dac43f889103ae1a4434986291026063407f800f111a251c00b4027814a003415081e30005004e5108525002630a40564025801a029432581130056152a00dc06b005a006c05d4023800e0032010c2a110ad007e1508002802f18fc00b401b821e038a007c259006500260118004800f0a7c0214005801a097c00682a1001a28340068003000a010414f886f0aba03e4115804f0fa10016003800d0cee192c2ec86b50009001e00388a3121e003414f82a110de02f40044007801a0a84006864b0036243c003809f10de082c001800904ae08ac07584950fa1001e48780290012003432582a50036003c14f829910de095c445822b01f2269c3d880ad0d1e13a458d8007039a06942b0803d06e20c9200ec0290005006e002890c80330c040d3808c802f10ac0e5401587ce0292009c0e70052070a008c02503e1002e0268935008209c402689350016013449a829f005621e2005c2a110b5000e001809f1082023c00d40038016004442f800f0006215c023801880230034313800f0016006c14f82991082210c00b8013108a215c1658015182e04540b98853038628d43c9827a801f003c42f8011108a005e00686270cba002c00d8199053e0a6442088430026215c15a88b9002a1fe442d81151342021c3278a890a8e212a009c1bf0f6209dc0c881c28023003c42f800d0c4e002c1528011002a215c14f8841037e2e92008c00d09960034007885f0c4e0b2c0cc800b0022216c08782a50cba006c08a801310ae0ad43f987f9134a268414f86a50c9e21042dd854702e6037407880f31096070c31183548027043c08a813f01c206140178ad7013608dc19b821702a90046006862705960664005865d18820d1c45c87f30532215c4d280171085003e00d81d7001e007c42480110b621a2c34280268023003c338884500160664006801f10ae18a400d81d31096151c327809f10820b2c32d87e1134a1a942dd86a709261f8c51387ed0eb621240eb801110b60d1c14c85991086008413d8173038500460ea81dd0bf2081412487d8801f012c00d81d7001e215c008885b001a00c430080350b1216ac2d9801d04a20f7404d884b0a9205ac33b881b0596004a01ac0310c0e180400d81d7001e215c008885b001a0664407884700aa211416582510092203440481bf0eb61d3438880c105de0da415682ab0b8214f40bb813303fa07dc2f388b10706091a018c01b03ae003c42b801110b6002c006803100aa211433482cb068e088a018c01b03ae003c42b801110b6002c00681990b1216ac2d9801d04a200dc42585490c9e1fa438885e50b8200c403183368027004c4224031801e215c0068185099500460ea8b16801f006c0eb801110b60754050809f108216a42d8801d07ba003c0d780568023003c0084013857e004a010c1a7036e1e4c27e81c307be2ec2009c26b001a192c00d80a900b900462cc800b0332003431485430c9e1f8c513801b05320a7c4218841002606bc13081c3188d003e00686290016066429c864f0fd21c44007802110b5003e0058199001a18a429c864f0fc6289c26d801b03aa02842c485a90b6213e400e83010021002e00680950062006c006800b091a075c04b884912a611041ed884b00720a64421862509de070c03880728017003c42d800d0036002c4a9844107b6212c02b81b70532210c0e68bf9022d002e018800f10b60144006801b03aa097442b803b0532210c00581d303ca033400982030316077c01a400b80a2006c1f3800d109610bc005403b840206f40ee82210fb900c642f800f10b6014400d800d007e215c0188843008a00ec1ed83fb0096070c0c88a208097025400640458aba0c6c191832110961f7406a8441130a26640ff810715ae1ea40dc8066807f168c00680510a72136c313865d001e216c00d8199013e210433d87f30ff20a644d289d7108613ec27c81a7060209ec0e181cd00760a345fc82c7022e1a9c06a8b9280771f7406c89530111003e02885c1001a003c42f8627017d003e02885d90036003c42282cb156a2024388809910ae006400f804a801f1764028800d0c96006c338805310ae011401d820b001e1a6401f8696808b0afc1138840807700ec028800d0062210c00d82510ce201142c4853d10360b1c15b82e3033e0a32029c5d9001a006c12880190076014402982bf0129014e0eb86710a7a011457585890b66206c00e82c7006e0ae43ee80d508ba261201fc57b012d00ee33488450cba217c006864b00360a7c02e81e7108100c614c800c8033007c00c801b001a0a640868842803300c400f86770032006c006864b0416216c07685ab0d2a1c24231884b0766060c26087a1053e26944208af9037e05e2018c01900360034028844101da06d4425401990b6003400c885f0c4e00fc018803b0fc500c60068627157a00c201fc00d0c4e32ac0284019801a192c105801b00a6006401f809680a7216c00680950306003415f884504a22f5c018c16f0995000e006801b033218a414f82991082210c15f80030c9e)) (q (ReplayFast.packedGroup 3 0x7401180e70f620034001801f014a0cf40f180010019000e006801f00460014003865d001a192c001800f014a0f9c07381ad004200ac09383fb01760c0452d800b0ff204e44eb808d034e030c1314001853e0002002c00d003e003c0018599000e003431d85d9002619740bf80050046039c0d68a5b0ff2275c1fd801904f5002e32e8003001e296c3fc89d70c5e16642e084db0a6e2cf43f78b3109f206cc12980aa8007002c01480030046004400a81e30009004601180170022006c0524017801a001c0118015000a039c00b402181ce06b40f94011801600340118015000e001415080030cee00440f14017801e) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h32 h63 h64 h84 h89 h108 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1049 u5 5),Z2170,(R u57 Z2915 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4036,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1341,Z2356,(R Z3183 u30 30)⟩,⟨⟨Z525,Z4129,Z525,Z525⟩,Z1712,Z2566,Z3446⟩,⟨(R u14 Z773 14),(R u37 Z1907 37),(R u101 Z2738 101),Z3696⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3916,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u22 Z1102 22) u30 30),Z2224,(R u121 Z2940 121)⟩,⟨⟨Z360,Z4055,Z360,Z360⟩,(R u32 (R u28 Z1413 28) 32),(R u63 Z2401 63),(R u63 Z3231 63)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4149,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1755,Z2619,Z3527⟩,⟨(R u65 Z853 65),(R u101 (R u71 Z1988 71) 101),Z2770,Z3758⟩⟩,⟨⟨⟨Z87,Z3942,Z87,Z87⟩,(R u71 Z1172 71),Z2240,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z418 65),Z4091,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z2461 u64 64),Z3320⟩,⟨(R u14 Z653 14),Z1822,Z2655,Z3585⟩,⟨(R u84 Z906 84),Z2049,(R u63 Z2811 63),Z3791⟩⟩,⟨⟨⟨Z182,Z4017,Z182,Z182⟩,(R u57 Z1244 57),Z2325,(R u57 Z3111 57)⟩,⟨⟨Z476,Z4110,Z476,Z476⟩,(R (R Z1601 u96 96) u127 127),(R u57 Z2499 57),Z3384⟩,⟨(R u71 Z736 71),(R Z1869 u108 108),(R u84 Z2689 84),Z3635⟩,⟨(R u84 Z1002 84),(R u121 Z2102 121),Z2869,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1073 u69 69) u86 86),Z2191,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z327 71),Z4040,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1384,Z2367,Z3188⟩,⟨⟨Z538,Z4135,Z538,Z538⟩,Z1728,Z2583,Z3455⟩,⟨Z802,(R u37 Z1912 37),Z2753,Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3923,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1139 7),Z2228,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z368 71),Z4059,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1468 u30 30),Z2415,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,Z1763,Z2639,Z3534⟩,⟨(R u22 Z869 22),Z2011,Z2781,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3947,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1182,(R u37 Z2278 37),(R u57 Z3013 57)⟩,⟨⟨(R Z436 u89 89),Z4095,(R Z436 u89 89),(R Z436 u89 89)⟩,(R u32 Z1556 32),Z2477,Z3327⟩,⟨(R (R u14 Z673 14) u30 30),Z1836,Z2664,Z3593⟩,⟨(R Z938 u20 20),Z2056,(R u63 Z2824 63),Z3823⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4022,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u57 Z1254 57),Z2335,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z486,Z4115,Z486,Z486⟩,(R u32 (R u28 Z1611 28) 32),(R u121 Z2523 121),Z3390⟩,⟨(R u71 Z745 71),(R u37 (R Z1888 u5 5) 37),(R u84 Z2693 84),Z3652⟩,⟨(R u84 Z1012 84),Z2138,(R Z2885 u64 64),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3896,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u22 Z1083 22),Z2196,(R u57 Z2923 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4044,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2380 u78 78),Z3200⟩,⟨⟨Z546,Z4140,Z546,Z546⟩,Z1734,(R Z2592 u122 122),Z3477⟩,⟨(R u1 Z814 1),(R u101 Z1936 101),Z2758,Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3928,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1149 7),Z2232,(R u57 Z2952 57)⟩,⟨⟨Z387,Z4063,Z387,Z387⟩,Z1475,Z2435,Z3304⟩,⟨⟨(R u14 Z606 14),Z4159,(R u14 Z606 14),(R u14 Z606 14)⟩,Z1788,(R Z2645 u123 123),Z3566⟩,⟨(R u22 Z882 22),Z2026,Z2793,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3951,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u32 (R u22 Z1197 22) 32),Z2299,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u14 Z447 14),Z4099,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u63 (R u32 Z1563 32) 63),(R Z2484 u108 108),Z3335⟩,⟨Z705,Z1843,Z2678,Z3614⟩,⟨(R u84 Z948 84),(R u57 Z2067 57),Z2845,Z3829⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z4026,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u28 Z1302 28),Z2341,(R u121 Z3138 121)⟩,⟨⟨Z500,Z4120,Z500,Z500⟩,(R u37 (R u1 Z1666 1) 37),Z2537,Z3422⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),(R u37 Z2712 37),Z3661⟩,⟨(R (R u84 Z1021 84) u92 92),Z2142,Z2901,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3906,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1095 22),(R (R Z2219 u108 108) u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z340 7),Z4048,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u32 (R u28 Z1401 28) 32),Z2386,(R Z3207 u122 122)⟩,⟨⟨Z573,Z4144,Z573,Z573⟩,Z1751,Z2600,Z3503⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1962 7) 37),(R u22 Z2766 22),Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3932,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1163 71),Z2236,(R u57 Z2956 57)⟩,⟨⟨(R u1 Z396 1),Z4086,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1496 u89 89),(R Z2456 u64 64),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z641,Z4165,Z641,Z641⟩,Z1814,Z2649,Z3579⟩,⟨(R u84 Z894 84),Z2031,(R Z2804 u86 86),Z3784⟩⟩,⟨⟨⟨Z156,Z3955,Z156,Z156⟩,(R u84 Z1227 84),(R u101 Z2313 101),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R u14 Z459 14),Z4106,(R u14 Z459 14),(R u14 Z459 14)⟩,(R u63 Z1571 63),Z2488,Z3341⟩,⟨(R u7 Z720 7),(R Z1865 u108 108),(R u84 Z2683 84),Z3618⟩,⟨Z969,(R u57 Z2080 57),Z2859,Z3835⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z4030,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2346,(R Z3179 u64 64)⟩,⟨⟨Z519,Z4124,Z519,Z519⟩,(R u101 (R u65 Z1692 65) 101),Z2562,Z3433⟩,⟨(R u32 Z768 32),(R u101 Z1899 101),(R u101 Z2729 101),Z3670⟩,⟨(R u22 Z1028 22),(R (R Z2166 u108 108) u122 122),Z2909,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1060,Z2172,(R u57 Z2916 57)⟩,⟨⟨(R u71 Z320 71),Z4037,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u28 Z1347 28),Z2358,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z526,Z4132,Z526,Z526⟩,Z1723,Z2567,Z3451⟩,⟨(R u32 (R u14 Z774 14) 32),(R u37 Z1908 37),(R u101 Z2740 101),Z3707⟩⟩,⟨⟨⟨Z35,Z3920,Z35,Z35⟩,Z1129,Z2225,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z365 71),Z4056,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 (R Z1418 u20 20) 28),Z2404,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4150,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1758,Z2620,Z3528⟩,⟨(R u65 Z856 65),(R u101 (R u71 Z1997 71) 101),(R u22 Z2771 22),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3943,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1174 71),Z2241,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u65 Z422 65),Z4092,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1550 u78 78) u86 86) u96 96),Z2464,Z3321⟩,⟨(R u14 Z654 14),Z1824,Z2658,Z3586⟩,⟨Z910,Z2051,(R u63 Z2815 63),Z3792⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4018,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u57 Z1245 57),Z2329,(R u57 Z3112 57)⟩,⟨⟨Z480,Z4111,Z480,Z480⟩,(R (R Z1602 u96 96) u127 127),(R u57 Z2503 57),Z3385⟩,⟨(R u71 Z739 71),(R Z1870 u108 108),Z2690,Z3645⟩,⟨(R u84 Z1006 84),(R u121 Z2106 121),(R Z2880 u64 64),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1074 u69 69) u86 86),Z2193,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z330 71),Z4041,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1388 u89 89) u92 92),Z2369,Z3193⟩,⟨⟨Z540,Z4136,Z540,Z540⟩,Z1729,(R Z2588 u122 122),Z3456⟩,⟨(R (R Z805 u78 78) u96 96),(R u37 Z1913 37),Z2754,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3924,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1145 7),Z2229,(R u57 Z2949 57)⟩,⟨⟨(R u71 Z369 71),Z4060,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1469 u30 30),(R Z2432 u127 127),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u14 Z600 14),Z4155,(R u14 Z600 14),(R u14 Z600 14)⟩,Z1765,(R Z2641 u123 123),Z3543⟩,⟨(R u22 Z871 22),Z2022,Z2784,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3948,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 (R u22 Z1184 22) 32),(R u37 Z2285 37),Z3052⟩,⟨⟨Z440,Z4096,Z440,Z440⟩,(R u63 (R u32 Z1557 32) 63),Z2481,Z3328⟩,⟨(R (R u14 Z675 14) u30 30),Z1839,Z2675,Z3594⟩,⟨(R u84 Z944 84),Z2057,Z2829,Z3826⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4023,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1288,(R u14 Z2336 14),(R u57 Z3124 57)⟩,⟨⟨(R Z488 u78 78),Z4116,(R Z488 u78 78),(R Z488 u78 78)⟩,(R u32 (R u28 Z1612 28) 32),(R u121 Z2525 121),Z3393⟩,⟨(R u71 Z746 71),(R u101 Z1889 101),Z2694,Z3654⟩,⟨(R (R u84 Z1017 84) u92 92),Z2139,Z2894,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3903,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u22 Z1088 22),Z2211,(R u57 Z2924 57)⟩,⟨⟨Z334,Z4045,Z334,Z334⟩,(R (R Z1392 u92 92) u123 123),Z2382,Z3204⟩,⟨⟨(R u28 Z560 28),Z4141,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1735,(R Z2593 u122 122),Z3483⟩,⟨(R u1 Z823 1),(R u101 Z1937 101),(R u22 Z2760 22),Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3929,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1151,Z2233,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z389 1),Z4079,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1477,Z2440,Z3307⟩,⟨⟨(R u14 Z609 14),Z4160,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1791,(R Z2646 u123 123),Z3568⟩,⟨(R u22 Z883 22),Z2028,Z2796,Z3780⟩⟩,⟨⟨⟨Z141,Z3952,Z141,Z141⟩,(R u22 Z1198 22),(R u101 Z2304 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u14 Z453 14),Z4100,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u63 Z1566 63),Z2485,Z3337⟩,⟨(R u7 Z713 7),Z1844,(R u84 Z2680 84),Z3615⟩,⟨(R u84 Z950 84),(R u57 Z2070 57),(R Z2853 u127 127),Z3830⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z4027,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R Z1313 u30 30),(R u14 Z2342 14),(R u121 Z3149 121)⟩,⟨⟨Z506,Z4121,Z506,Z506⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3424⟩,⟨Z754,(R u101 Z1895 101),(R u37 Z2714 37),Z3663⟩,⟨(R (R u84 Z1022 84) u92 92),Z2143,Z2906,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3908,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u22 Z1097 22) u30 30),(R (R Z2220 u108 108) u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z341 7),Z4051,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u28 Z1404 28),(R u63 Z2388 63),(R Z3209 u122 122)⟩,⟨⟨Z574,Z4145,Z574,Z574⟩,Z1752,Z2615,Z3505⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1971 7) 37),Z2767,Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3933,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1165 71),Z2237,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u1 Z398 1),Z4087,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1498 u89 89),(R Z2458 u64 64),(R (R Z3315 u96 96) u127 127)⟩,⟨(R (R Z647 u69 69) u78 78),Z1817,Z2650,Z3581⟩,⟨Z899,Z2033,Z2806,Z3786⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3956,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1232 u86 86) u96 96),(R u101 Z2316 101),Z3105⟩,⟨⟨Z464,Z4107,Z464,Z464⟩,(R u63 Z1572 63),(R u57 Z2490 57),Z3351⟩,⟨(R u7 Z722 7),(R Z1866 u108 108),Z2684,Z3619⟩,⟨(R u84 Z997 84),(R u121 Z2093 121),Z2862,Z3837⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4031,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u14 Z2347 14),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z520,Z4125,Z520,Z520⟩,(R u101 (R u65 Z1698 65) 101),Z2563,Z3434⟩,⟨(R u32 (R u14 Z770 14) 32),(R u101 Z1901 101),(R u101 Z2732 101),Z3689⟩,⟨(R u22 Z1030 22),(R (R Z2167 u108 108) u122 122),Z2910,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1067,Z2175,(R u57 Z2917 57)⟩,⟨⟨(R u71 Z321 71),Z4038,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u28 Z1349 28),Z2361,Z3186⟩,⟨⟨Z529,Z4133,Z529,Z529⟩,Z1724,Z2571,Z3452⟩,⟨(R u32 Z777 32),(R u37 Z1910 37),(R u101 Z2745 101),Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3921,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1132 7),Z2226,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z366 71),Z4057,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1447,Z2409,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4151,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1760,Z2623,Z3530⟩,⟨(R Z859 u89 89),(R u101 (R u71 Z1999 71) 101),(R u22 Z2772 22),Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3944,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),Z2242,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R u65 Z424 65),Z4093,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1552 u78 78) u86 86) u96 96),Z2471,Z3322⟩,⟨(R u14 Z659 14),Z1830,Z2659,Z3589⟩,⟨(R Z915 u86 86),Z2054,(R u63 Z2817 63),Z3801⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4020,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u57 Z1248 57),Z2330,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z481,Z4112,Z481,Z481⟩,(R (R Z1603 u96 96) u127 127),(R u121 Z2516 121),Z3386⟩,⟨(R u71 Z740 71),(R u37 Z1876 37),(R u84 Z2691 84),Z3647⟩,⟨(R u84 Z1008 84),Z2112,(R Z2881 u64 64),Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3886,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u22 Z1077 22),Z2194,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z331 71),Z4042,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2372,Z3194⟩,⟨⟨Z541,Z4137,Z541,Z541⟩,Z1730,(R Z2589 u122 122),Z3458⟩,⟨(R (R Z808 u78 78) u96 96),(R u101 Z1932 101),Z2755,Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3926,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1146 7),Z2230,(R u57 Z2950 57)⟩,⟨⟨(R u71 Z370 71),Z4061,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1470 u30 30),(R Z2433 u127 127),Z3301⟩,⟨⟨(R u14 Z602 14),Z4156,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1773,(R Z2642 u123 123),Z3563⟩,⟨Z873,Z2023,Z2790,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3949,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u32 Z1191 32),(R u37 Z2291 37),(R u28 Z3072 28)⟩,⟨⟨Z444,Z4097,Z444,Z444⟩,(R u63 (R u32 Z1560 32) 63),(R Z2482 u108 108),Z3331⟩,⟨(R (R u14 Z676 14) u30 30),Z1841,Z2676,Z3596⟩,⟨(R u84 Z945 84),Z2061,Z2833,Z3827⟩⟩,⟨⟨⟨Z189,Z4024,Z189,Z189⟩,(R u28 Z1290 28),(R u14 Z2339 14),(R u121 Z3136 121)⟩,⟨⟨(R Z491 u78 78),Z4117,(R Z491 u78 78),(R Z491 u78 78)⟩,(R u32 (R u28 Z1623 28) 32),(R u121 Z2529 121),Z3397⟩,⟨(R u71 Z748 71),(R u101 Z1890 101),Z2700,Z3656⟩,⟨(R (R u84 Z1018 84) u92 92),Z2140,Z2896,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3904,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u22 Z1089 22),Z2214,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z338 7),Z4046,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u32 (R u28 Z1395 28) 32),Z2383,(R Z3205 u122 122)⟩,⟨⟨(R u28 Z565 28),Z4142,(R u28 Z565 28),(R u28 Z565 28)⟩,Z1749,Z2594,Z3500⟩,⟨(R u1 Z828 1),(R u101 Z1940 101),Z2764,Z3721⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3930,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1158 71),Z2234,(R u57 Z2954 57)⟩,⟨⟨(R u1 Z392 1),Z4080,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1494 u89 89),Z2442,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R Z625 u5 5),Z4162,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1799,Z2647,Z3570⟩,⟨Z884,Z2029,(R Z2802 u86 86),Z3782⟩⟩,⟨⟨⟨Z152,Z3953,Z152,Z152⟩,(R u32 Z1202 32),(R u101 Z2310 101),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u14 Z457 14),Z4104,(R u14 Z457 14),(R u14 Z457 14)⟩,(R u63 Z1568 63),(R Z2486 u108 108),Z3338⟩,⟨(R u7 Z714 7),Z1848,Z2681,Z3616⟩,⟨(R u84 Z952 84),(R u57 Z2074 57),(R Z2856 u127 127),Z3831⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z4028,(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,Z1331,(R u14 Z2344 14),(R u121 Z3150 121)⟩,⟨⟨Z514,Z4122,Z514,Z514⟩,(R u37 (R u1 Z1677 1) 37),Z2557,Z3425⟩,⟨Z758,(R u101 Z1896 101),(R u37 Z2716 37),Z3665⟩,⟨Z1023,Z2148,Z2907,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u22 Z1098 22) u30 30),(R (R Z2221 u108 108) u123 123),(R u57 Z2929 57)⟩,⟨⟨(R u7 Z343 7),Z4052,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u32 (R u28 Z1406 28) 32),(R u63 Z2392 63),(R Z3210 u122 122)⟩,⟨⟨Z583,Z4147,Z583,Z583⟩,Z1753,Z2616,Z3506⟩,⟨(R u65 Z847 65),(R u37 (R u7 Z1973 7) 37),(R u22 Z2768 22),Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3934,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1167 71),Z2238,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z404 1),Z4088,(R u1 Z404 1),(R u1 Z404 1)⟩,(R Z1499 u89 89),(R Z2459 u64 64),Z3318⟩,⟨(R (R Z649 u69 69) u78 78),Z1818,Z2652,Z3582⟩,⟨(R u84 Z904 84),Z2034,Z2807,Z3787⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3957,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u57 Z1239 57),(R u101 Z2317 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z469,Z4108,Z469,Z469⟩,Z1590,(R u57 Z2493 57),Z3353⟩,⟨(R u7 Z723 7),Z1867,(R u84 Z2686 84),Z3620⟩,⟨(R u84 Z999 84),(R u121 Z2096 121),Z2863,Z3840⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4032,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1339 u89 89) u122 122),(R u14 Z2348 14),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z522,Z4126,Z522,Z522⟩,(R u101 (R u65 Z1703 65) 101),Z2564,Z3439⟩,⟨(R u14 Z771 14),(R u101 (R Z1904 u69 69) 101),(R u101 Z2734 101),Z3690⟩,⟨(R u22 Z1032 22),(R Z2168 u122 122),Z2911,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1072 u69 69) u86 86),Z2179,(R u57 Z2918 57)⟩,⟨⟨(R u71 Z322 71),Z4039,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1367,Z2366,Z3187⟩,⟨⟨Z535,Z4134,Z535,Z535⟩,Z1726,Z2577,Z3454⟩,⟨Z791,(R u37 Z1911 37),(R u101 Z2746 101),Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3922,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1135 7),Z2227,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z367 71),Z4058,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1461,Z2412,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4153,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1761,Z2630,Z3531⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),Z2780,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3946,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1177,Z2243,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u65 Z428 65),Z4094,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1553,Z2476,Z3324⟩,⟨(R u14 Z667 14),Z1831,Z2661,Z3591⟩,⟨Z917,Z2055,(R u63 Z2821 63),Z3820⟩⟩,⟨⟨⟨Z185,Z4021,Z185,Z185⟩,(R u57 Z1253 57),(R u14 Z2333 14),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z482,Z4114,Z482,Z482⟩,(R (R Z1604 u96 96) u127 127),(R u121 Z2519 121),Z3388⟩,⟨(R u71 Z742 71),(R u37 Z1885 37),(R u84 Z2692 84),Z3651⟩,⟨(R u84 Z1009 84),Z2117,(R Z2884 u64 64),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3895,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u22 Z1079 22),Z2195,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z332 71),Z4043,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2379 u78 78),Z3199⟩,⟨⟨Z545,Z4138,Z545,Z545⟩,Z1732,(R Z2591 u122 122),Z3467⟩,⟨Z811,(R u101 Z1933 101),(R u22 Z2757 22),Z3716⟩⟩,⟨⟨⟨Z61,Z3927,Z61,Z61⟩,(R u7 Z1148 7),Z2231,(R u57 Z2951 57)⟩,⟨⟨Z386,Z4062,Z386,Z386⟩,(R Z1471 u30 30),(R Z2434 u127 127),Z3302⟩,⟨⟨(R u14 Z605 14),Z4158,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1787,(R Z2644 u123 123),Z3564⟩,⟨(R u22 Z881 22),Z2025,Z2791,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3950,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u32 (R u22 Z1196 22) 32),(R u37 Z2294 37),(R Z3073 u64 64)⟩,⟨⟨(R u14 Z446 14),Z4098,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u63 (R u32 Z1562 32) 63),(R Z2483 u108 108),Z3333⟩,⟨(R (R u14 Z678 14) u30 30),Z1842,(R u84 Z2677 84),Z3613⟩,⟨(R u84 Z947 84),Z2064,Z2839,Z3828⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z4025,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R u28 Z1291 28),Z2340,(R u121 Z3137 121)⟩,⟨⟨Z493,Z4119,Z493,Z493⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u121 Z2532 121),Z3415⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),(R u37 Z2710 37),Z3658⟩,⟨(R (R u84 Z1020 84) u92 92),Z2141,Z2900,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u22 Z1092 22),(R (R Z2217 u108 108) u123 123),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z339 7),Z4047,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u32 (R u28 Z1400 28) 32),(R u63 Z2385 63),(R Z3206 u122 122)⟩,⟨⟨Z568,Z4143,Z568,Z568⟩,Z1750,Z2595,Z3501⟩,⟨Z833,Z1957,Z2765,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3931,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1161 71),Z2235,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z395 1),Z4084,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1495 u89 89),Z2450,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z637,Z4163,Z637,Z637⟩,Z1813,Z2648,Z3572⟩,⟨(R u84 Z892 84),Z2030,(R Z2803 u86 86),Z3783⟩⟩,⟨⟨⟨Z154,Z3954,Z154,Z154⟩,(R u84 Z1215 84),(R u101 Z2311 101),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u14 Z458 14),Z4105,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u63 Z1569 63),(R Z2487 u108 108),Z3339⟩,⟨(R u7 Z719 7),Z1854,(R u84 Z2682 84),Z3617⟩,⟨Z958,(R u57 Z2076 57),(R Z2858 u127 127),Z3833⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),Z4029,(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u14 Z2345 14),Z3158⟩,⟨⟨Z515,Z4123,Z515,Z515⟩,(R u37 (R u1 Z1678 1) 37),Z2560,Z3427⟩,⟨(R u32 (R u14 Z761 14) 32),(R u101 Z1898 101),Z2722,Z3668⟩,⟨(R u22 Z1025 22),(R (R Z2164 u108 108) u122 122),Z2908,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3915,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u22 Z1100 22) u30 30),(R Z2222 u123 123),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z344 7),Z4053,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u32 (R u28 Z1407 28) 32),(R u63 Z2394 63),(R u63 Z3225 63)⟩,⟨⟨(R Z593 u92 92),Z4148,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1754,Z2618,Z3519⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1974 7) 37),(R u22 Z2769 22),Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3936,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1169 71),Z2239,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z415 65),Z4090,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1533,(R Z2460 u64 64),Z3319⟩,⟨(R (R Z650 u69 69) u78 78),Z1819,Z2653,Z3583⟩,⟨(R u84 Z905 84),Z2048,(R u63 Z2808 63),Z3789⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3958,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u57 Z1242 57),(R u101 Z2320 101),(R u57 Z3110 57)⟩,⟨⟨Z470,Z4109,Z470,Z470⟩,Z1591,(R u57 Z2497 57),Z3382⟩,⟨Z728,(R Z1868 u108 108),(R u84 Z2688 84),Z3632⟩,⟨(R u84 Z1000 84),(R u121 Z2100 121),Z2865,Z3854⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4034,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1340 u92 92) u122 122),(R u14 Z2349 14),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z523,Z4127,Z523,Z523⟩,(R u101 (R u65 Z1704 65) 101),Z2565,Z3443⟩,⟨(R u32 (R u14 Z772 14) 32),(R u37 Z1906 37),(R u101 Z2736 101),Z3691⟩,⟨Z1041,(R (R Z2169 u108 108) u122 122),(R u57 Z2914 57),Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
