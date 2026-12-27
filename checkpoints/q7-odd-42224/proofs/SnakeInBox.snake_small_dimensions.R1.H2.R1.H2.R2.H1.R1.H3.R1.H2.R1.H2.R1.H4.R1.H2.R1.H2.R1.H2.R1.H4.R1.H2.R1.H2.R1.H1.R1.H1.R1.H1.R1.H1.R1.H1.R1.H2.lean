import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2459867 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13087801408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416572945) (lf 9298154428528259072156) (lf 3490073)) (node (node (lf 11879456909) (lf 125358553464916) (lf 11879456909) (lf 11879456909)) (lf 1581121) (lf 57731273498697) (lf 3408215)) (node (lf 18143888236565) (lf 12175328519692063703106) (lf 139104127590605) (lf 1105974)) (node (lf 15369347237) (lf 103367511432038939215151126) (lf 8523800631) (lf 11274764328))) (node (node (node (lf 319495) (lf 14228676692) (lf 319495) (lf 319495)) (lf 132504104607913) (lf 8265145767599913156766) (lf 3457321)) (node (node (lf 46731190509573) (lf 2031840) (lf 46731190509573) (lf 46731190509573)) (lf 811075) (lf 136904835915977) (lf 3506533)) (node (lf 10805829787) (lf 14832738501) (lf 140203907735787) (lf 15435874311)) (node (lf 126455515504774) (lf 136903762043093) (lf 2072701) (lf 1409078))) (node (node (node (lf 110512261243017) (lf 17047249022) (lf 110512261243017) (lf 110512261243017)) (lf 31339772715033) (lf 1013430876934635680) (lf 3440955)) (node (node (lf 84023517438318590189256710) (lf 17047683198) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8412634141899923931268) (lf 1925227) (lf 3457393)) (node (lf 35736342700049) (lf 62127843385361) (lf 13577312605488510992464) (lf 13087473688)) (node (lf 1342130966160039970) (lf 1794139) (lf 14093884496544902398014) (lf 475190))) (node (node (node (lf 1302673) (lf 1835087) (lf 1302673) (lf 1302673)) (lf 35738356211743) (lf 129757943210148) (lf 3424585)) (node (lf 84628054252200188107210760) (lf 99135754527527676485877768) (lf 62129722662989) (lf 3506557)) (node (lf 8264866511433774596240) (lf 102762974726248130400632900) (lf 974965) (lf 10469457948)) (node (lf 7449468967) (lf 123709890978005) (lf 3514795) (lf 12885426234)))) (node (node (node (node (lf 1089541) (lf 117660629778496) (lf 1089541) (lf 1089541)) (lf 11216124826914795094032) (lf 52232909938719) (lf 3326235)) (node (node (lf 11879587985) (lf 138552693194836) (lf 11879587985) (lf 11879587985)) (lf 11806208975238779502624) (lf 57731273269289) (lf 3539287)) (node (lf 720662262378037388) (lf 1794255) (lf 8855504637150434525356) (lf 12886007872)) (node (lf 1368103) (lf 122060287959238) (lf 16712007896) (lf 109962437656616))) (node (node (node (lf 1368199) (lf 1835203) (lf 1368199) (lf 1368199)) (lf 1351829) (lf 123710025212113) (lf 3309867)) (node (node (lf 14295441557) (lf 131956697071716) (lf 14295441557) (lf 14295441557)) (lf 46734412161093) (lf 132506789388457) (lf 3424615)) (node (lf 12819095707) (lf 15906480269) (lf 140203907735727) (lf 2031623)) (node (lf 57728185999399) (lf 136903762043033) (lf 14020088513050138345532) (lf 13423181896))) (node (node (node (lf 1155085) (lf 117661166649416) (lf 1155085) (lf 1155085)) (lf 94905178124558541550600218) (lf 1876069) (lf 3350935)) (node (lf 18143619768341) (lf 98530627489893313900199942) (lf 7449960547) (lf 3391859)) (node (lf 123705863954589) (lf 123709085556881) (lf 13577312604388730732592) (lf 116558433779736)) (node (lf 130303739076749) (lf 14967087323) (lf 17114710238) (lf 13422362678))) (node (node (node (lf 1433735) (lf 15435874383) (lf 1433735) (lf 1433735)) (lf 34638576148527) (lf 1892455) (lf 3195211)) (node (lf 720660063086346376) (lf 128107668906183) (lf 132507057873125) (lf 3408255)) (node (lf 6644129827) (lf 102762974726246480931749908) (lf 1007735) (lf 13892812828)) (node (lf 12819243183) (lf 121510733455517) (lf 3211535) (lf 647226)))) (node (node (node (node (lf 13221568645) (lf 131954281152576) (lf 13221568645) (lf 13221568645)) (lf 106114751783081) (lf 123710025195735) (lf 3178785)) (node (node (lf 10109185061857406386195) (lf 126458199326806) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 12953567408) (lf 62129453998121) (lf 3277151)) (node (lf 1302559) (lf 1053962173398220994) (lf 69826572574823) (lf 14227767303)) (node (lf 56628003282983) (lf 122060220711062) (lf 16712007896) (lf 117659019165736))) (node (node (node (lf 40133852209157) (lf 15436636262) (lf 40133852209157) (lf 40133852209157)) (lf 11437260579666835849238) (lf 123710025113761) (lf 3359031)) (node (node (lf 954848893111279748) (lf 131956831289446) (lf 954848893111279748) (lf 954848893111279748)) (lf 55531042086981) (lf 136905372803273) (lf 3309933)) (node (lf 14966841503) (lf 778319) (lf 8855513644349823500462) (lf 17046757502)) (node (lf 89464347826474012186542088) (lf 136903762026697) (lf 2072812) (lf 14362706006))) (node (node (node (lf 112711552966797) (lf 131954818023496) (lf 112711552966797) (lf 112711552966797)) (lf 68723570860061) (lf 59930162274341) (lf 3473729)) (node (lf 48930482233367) (lf 7896134315035445444742) (lf 15906726059) (lf 3449251)) (node (lf 123705863938201) (lf 132506252353681) (lf 132507192074417) (lf 126454038577176)) (node (lf 1062944631225090188) (lf 1810525) (lf 3195139) (lf 14362001462))) (node (node (node (lf 927837191354318982) (lf 2031695) (lf 927837191354318982) (lf 927837191354318982)) (lf 69823216705567) (lf 108203214782563847118569510) (lf 3342667)) (node (lf 1269787) (lf 8560262142083443769540) (lf 130307900350637) (lf 3539327)) (node (lf 1315073083908046852) (lf 120960776315076) (lf 1007699) (lf 125354795368476)) (node (lf 16040452267) (lf 123709890928797) (lf 3326223) (lf 1835066)))) (node (node (node (node (lf 13221666949) (lf 13422362691) (lf 13221666949) (lf 13221666949)) (lf 106114751766673) (lf 140202833862815) (lf 3326247)) (node (node (lf 46731190509587) (lf 139652339056726) (lf 46731190509587) (lf 46731190509587)) (lf 12953452704) (lf 128108608659625) (lf 3375461)) (node (lf 6375612447) (lf 14027432133) (lf 69826438291503) (lf 1835015)) (node (lf 88858040197222780681601030) (lf 48934106505241) (lf 8389615675) (lf 131952670539816))) (node (node (node (lf 92919001325701) (lf 2031811) (lf 92919001325701) (lf 92919001325701)) (lf 93696104730989123407757334) (lf 1013431976714764496) (lf 3506487)) (node (node (lf 30238650343447) (lf 16644964464) (lf 30238650343447) (lf 30238650343447)) (lf 117111478853765) (lf 8855486620552901755048) (lf 3342703)) (node (lf 35736342749209) (lf 1827023) (lf 62129856946281) (lf 10200989720)) (node (lf 1044931881915957412) (lf 136904298930329) (lf 2089087) (lf 16107536496))) (node (node (node (lf 647199) (lf 14227767375) (lf 647199) (lf 647199)) (lf 35738356244527) (lf 107598678076771388835266596) (lf 3227975)) (node (lf 48930482233353) (lf 44535120453701) (lf 62129722712165) (lf 3391869)) (node (lf 123705863905425) (lf 5704933395) (lf 8892402629997261095088) (lf 139648178307096)) (node (lf 3288719399) (lf 68725718556749) (lf 3293443) (lf 16107044918))) (node (node (node (lf 3288473609) (lf 17046683727) (lf 3288473609) (lf 3288473609)) (lf 140200686117039) (lf 127558852591782) (lf 3473749)) (node (lf 10404368998033204142098) (lf 647245) (lf 132507057823917) (lf 11274616839)) (node (lf 11342749829) (lf 990910679573102740) (lf 8389566549) (lf 138548935098396)) (node (lf 1450033) (lf 121510330736797) (lf 3375385) (lf 2031674))))) (node (node (node (node (node (lf 1106053) (lf 109964048269376) (lf 1106053) (lf 1106053)) (lf 62126769446953) (lf 9298167940976408625308) (lf 3522841)) (node (node (lf 14026940557) (lf 126458065109076) (lf 14026940557) (lf 14026940557)) (lf 96716463925156082222497824) (lf 57731273498665) (lf 3424599)) (node (lf 51129237069845) (lf 1695949) (lf 139104127590573) (lf 475143)) (node (lf 125905692565637) (lf 103367511405016791359471638) (lf 7986798679) (lf 105564391079976))) (node (node (node (lf 581639) (lf 14362001475) (lf 581639) (lf 581639)) (lf 132504104607889) (lf 9371954918371161129118) (lf 3506473)) (node (node (lf 86321931657349) (lf 16913268860) (lf 86321931657349) (lf 86321931657349)) (lf 1614019) (lf 136904835915945) (lf 3539301)) (node (lf 10805829783) (lf 15906480325) (lf 132507192090799) (lf 15436144742)) (node (lf 1384489) (lf 123709622509769) (lf 14020088513050675347548) (lf 1409082))) (node (node (node (lf 6198790635083801870468) (lf 13422420040) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737953443865) (lf 6913040483) (lf 3473723)) (node (node (lf 86871620378758) (lf 139654889193596) (lf 86871620378758) (lf 86871620378758)) (lf 8412670172895966150788) (lf 7449976939) (lf 3482023)) (node (lf 10625473221738958618640) (lf 123709085556937) (lf 13577312605488510992432) (lf 109961363914776)) (node (lf 129204361732267) (lf 6376104027) (lf 14093884496544365527102) (lf 12885426230))) (node (node (node (lf 1433745) (lf 1835215) (lf 1433745) (lf 1433745)) (lf 69823350956087) (lf 127558718357668) (lf 3457353)) (node (lf 84628054252200188107194376) (lf 99135754527527676485861384) (lf 68727060930637) (lf 3539325)) (node (lf 2617548835) (lf 102762089264516544363790356) (lf 1007733) (lf 105563585773596)) (node (lf 7449600047) (lf 139103322218715) (lf 3547567) (lf 548922)))) (node (node (node (node (lf 2483200005) (lf 15033958464) (lf 2483200005) (lf 2483200005)) (lf 11216124835161333678096) (lf 69825364418591) (lf 3375389)) (node (node (lf 14027202705) (lf 139652204838996) (lf 14027202705) (lf 14027202705)) (lf 11806208975238511067168) (lf 62129454227529) (lf 3277149)) (node (lf 990879889489084556) (lf 1925327) (lf 1957999) (lf 13422362631)) (node (lf 30239321546787) (lf 122060287959190) (lf 2040040) (lf 11274936360))) (node (node (node (lf 1630343) (lf 15301640259) (lf 1630343) (lf 1630343)) (lf 1343636) (lf 123710025212065) (lf 3326251)) (node (node (lf 10537312389) (lf 16644866148) (lf 10537312389) (lf 10537312389)) (lf 55531042054213) (lf 136904835899593) (lf 3457383)) (node (lf 14966579355) (lf 1695823) (lf 140203773485287) (lf 2031751)) (node (lf 57727112241161) (lf 123709622493385) (lf 114852565098911132447113276) (lf 1409103))) (node (node (node (lf 95117487743109) (lf 15034024008) (lf 95117487743109) (lf 95117487743109)) (lf 11585104751532957843482) (lf 59930162520133) (lf 3375425)) (node (lf 13745439023113) (lf 98531217785703672605851654) (lf 7449960491) (lf 3424627)) (node (lf 123705863954585) (lf 132506252353737) (lf 132507192107241) (lf 117657945423896)) (node (lf 792728653582860428) (lf 14832853147) (lf 17114710206) (lf 647222))) (node (node (node (lf 1433759) (lf 15436734566) (lf 1433759) (lf 1433759)) (lf 34638576148511) (lf 108203214782563847118798918) (lf 3244363)) (node (lf 972865490711134356) (lf 119311039013061) (lf 139104396091627) (lf 3441023)) (node (lf 1351717) (lf 102762974726248130400518164) (lf 974947) (lf 116558702215196)) (node (lf 16040468655) (lf 139103053766813) (lf 3244303) (lf 1695802)))) (node (node (node (node (lf 10000375941) (lf 16644571200) (lf 10000375941) (lf 10000375941)) (lf 132504104607919) (lf 140202833862875) (lf 3309861)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 12953567392) (lf 132506789404901) (lf 3318163)) (node (lf 2214846491) (lf 6241787981) (lf 62129856897071) (lf 14228185172)) (node (lf 56628540153895) (lf 1777753) (lf 8523849851) (lf 15033761832))) (node (node (node (lf 22541666230281) (lf 16107044931) (lf 22541666230281) (lf 22541666230281)) (lf 11437512784544570728486) (lf 123709890961569) (lf 3408183)) (node (node (lf 1237015) (lf 16644882534) (lf 1237015) (lf 1237015)) (lf 55531042021381) (lf 136905372803241) (lf 3211631)) (node (lf 1318945) (lf 909391) (lf 9372026984762365821102) (lf 85772107743256)) (node (lf 89464347826477860678582280) (lf 136903762026649) (lf 2072796) (lf 1835180))) (node (node (node (lf 918820095555379332) (lf 16644636744) (lf 918820095555379332) (lf 918820095555379332)) (lf 68723839311901) (lf 107598678076773038304280644) (lf 3522881)) (node (lf 48929945346057) (lf 8486430125394151096454) (lf 16040943787) (lf 3187075)) (node (lf 106113677893777) (lf 8855378520966094717072) (lf 132507057856689) (lf 131951596797976)) (node (lf 1062946280693858444) (lf 68725718605909) (lf 3227907) (lf 1835062))) (node (node (node (lf 1187857) (lf 2031823) (lf 1187857) (lf 1187857)) (lf 69823216672815) (lf 131407277777095) (lf 3375445)) (node (lf 32437673631771) (lf 7969930299079227113608) (lf 139104127639725) (lf 10200743943)) (node (lf 11611218085) (lf 120960776315028) (lf 811091) (lf 126454307012636)) (node (lf 12819226791) (lf 139103322218701) (lf 3358995) (lf 15301640250)))) (node (node (node (node (lf 13221798021) (lf 13423370312) (lf 13221798021) (lf 13221798021)) (lf 132504104607917) (lf 140202699612375) (lf 3375401)) (node (node (lf 15944596496389) (lf 15302656100) (lf 15944596496389) (lf 15944596496389)) (lf 565315) (lf 136905372803303) (lf 3391845)) (node (lf 2080595991) (lf 14832771277) (lf 110620845065368920025317422) (lf 1835143)) (node (lf 88859811084653856798556166) (lf 48933972287513) (lf 8523833451) (lf 16644374568))) (node (node (node (lf 110512261111941) (lf 16912449603) (lf 110512261111941) (lf 110512261111941)) (lf 11437512784544503480342) (lf 1013431976714764448) (lf 3522871)) (node (node (lf 47830836387863) (lf 138554572243056) (lf 47830836387863) (lf 47830836387863)) (lf 125907571875973) (lf 9150634525732254580904) (lf 3375473)) (node (lf 18143888220177) (lf 1958095) (lf 62129856946257) (lf 10201022488)) (node (lf 1044928033423917192) (lf 136903761928345) (lf 69827243663455) (lf 2031788))) (node (node (node (lf 647215) (lf 14228774996) (lf 647215) (lf 647215)) (lf 35738356244511) (lf 107598678076773038304034852) (lf 3342663)) (node (lf 84626873552489231146975240) (lf 44535120453641) (lf 68727060930667) (lf 3416479)) (node (lf 123708011454617) (lf 6107619411) (lf 1085498367919390896) (lf 92369446043676)) (node (lf 7449485359) (lf 68725718556701) (lf 3326211) (lf 2031670))) (node (node (node (lf 3288604689) (lf 17047347326) (lf 3288604689) (lf 3288604689)) (lf 140200686117023) (lf 130857387475110) (lf 3490133)) (node (lf 10404369013426501148690) (lf 745551) (lf 139104396091597) (lf 11275395112)) (node (lf 15369314469) (lf 1761367) (lf 7852564565) (lf 139648446742556)) (node (lf 35737416622121) (lf 139103053717661) (lf 3408153) (lf 16912449594))))) (node (node (node (node (node (lf 1597573) (lf 13893107776) (lf 1597573) (lf 1597573)) (lf 62125695639569) (lf 1826911) (lf 3244315)) (node (node (lf 10805715081) (lf 131955623329876) (lf 10805715081) (lf 10805715081)) (lf 11806208975238779568176) (lf 62129454243913) (lf 3473751)) (node (lf 85837127663781805736280084) (lf 1794253) (lf 130307497500845) (lf 1105978)) (node (lf 15369281669) (lf 103367511432038939215052822) (lf 7986798647) (lf 11274838056))) (node (node (node (lf 1122439) (lf 14362894422) (lf 1122439) (lf 1122439)) (lf 8855234388183685070992) (lf 9371950412022486253726) (lf 3522857)) (node (node (lf 10537345173) (lf 17047486590) (lf 10537345173) (lf 10537345173)) (lf 1630403) (lf 136905372803301) (lf 3359079)) (node (lf 12819112095) (lf 13758931085) (lf 140203907735783) (lf 16107044871)) (node (lf 26940786663461) (lf 136904298930391) (lf 14020088513050675347516) (lf 12886310976))) (node (node (node (lf 7379382255801213173892) (lf 13893173320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11585104751533025091626) (lf 7181475939) (lf 3522875)) (node (lf 963857191877664902) (lf 1630279) (lf 7315742819) (lf 3539313)) (node (lf 10625612834976808796176) (lf 132505178579145) (lf 13577312605488510795824) (lf 10201194520)) (node (lf 15704899755) (lf 6241869851) (lf 14093884494345342271550) (lf 548918))) (node (node (node (lf 1695889) (lf 15301640271) (lf 1695889) (lf 1695889)) (lf 69823350956079) (lf 129757741613220) (lf 3490121)) (node (lf 88520954929301) (lf 119310502125765) (lf 68726792429645) (lf 3359103)) (node (lf 2886000675) (lf 102762974726248130400632852) (lf 958563) (lf 13087506460)) (node (lf 11879702699) (lf 123709890977949) (lf 3383707) (lf 1597498)))) (node (node (node (node (lf 10000343173) (lf 125357211287616) (lf 10000343173) (lf 10000343173)) (lf 106114751783085) (lf 12913148743045081579550) (lf 3391773)) (node (node (lf 7674638256168252833928) (lf 15034138710) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11806208974138999439392) (lf 62129454227497) (lf 3162463)) (node (lf 990878240020267148) (lf 1925315) (lf 69826572574827) (lf 13422878792)) (node (lf 56627600613411) (lf 118761685827734) (lf 2040024) (lf 13892911144))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 31339772698647) (lf 123710025179345) (lf 3178801)) (node (node (lf 14295474325) (lf 138553766936676) (lf 14295474325) (lf 14295474325)) (lf 46734143692805) (lf 136904835899561) (lf 3506535)) (node (lf 12819095703) (lf 663631) (lf 140203773485231) (lf 16912449543)) (node (lf 89462576903014139050622984) (lf 136904298930389) (lf 14020088509751603462204) (lf 1695916))) (node (node (node (lf 95118293082253) (lf 125357748158536) (lf 95118293082253) (lf 95118293082253)) (lf 35738222026781) (lf 55531981545509) (lf 3408193)) (node (lf 31337759301653) (lf 98531217821735768159698950) (lf 7181459499) (lf 3539315)) (node (lf 123708011454623) (lf 123709085524113) (lf 132507192107185) (lf 15033630744)) (node (lf 1062946280693907620) (lf 14967070875) (lf 17114579134) (lf 1695798))) (node (node (node (lf 1695903) (lf 16107044943) (lf 1695903) (lf 1695903)) (lf 69823216705591) (lf 108203214782563847118798886) (lf 3260747)) (node (lf 972865490711134344) (lf 128107668971721) (lf 132507057873069) (lf 3473791)) (node (lf 55528088969251) (lf 121510599237781) (lf 974931) (lf 117658213859356)) (node (lf 11745452199) (lf 123709890928845) (lf 3260687) (lf 14227767354)))) (node (node (node (node (lf 11074117765) (lf 138551351017536) (lf 11074117765) (lf 11074117765)) (lf 106114751766697) (lf 140202833862871) (lf 3227943)) (node (node (lf 15944596496403) (lf 16644751446) (lf 15944596496403) (lf 15944596496403)) (lf 106115624206496) (lf 136904835916005) (lf 3342687)) (node (lf 2214846487) (lf 6241755205) (lf 69826572574767) (lf 14362001415)) (node (lf 56628540137507) (lf 48934106603593) (lf 8389615723) (lf 125355600674856))) (node (node (node (lf 40133852274697) (lf 16107724912) (lf 40133852274697) (lf 40133852274697)) (lf 11437512784544570728470) (lf 123709890896033) (lf 3424567)) (node (node (lf 30238247673875) (lf 138553901154406) (lf 30238247673875) (lf 30238247673875)) (lf 125907840344261) (lf 132506789159081) (lf 3285391)) (node (lf 18144022470681) (lf 1712335) (lf 9372022478413690945710) (lf 92369177608216)) (node (lf 89464347826477860678565896) (lf 136904298930377) (lf 16980476124) (lf 15302230116))) (node (node (node (lf 647185) (lf 138551887888456) (lf 647185) (lf 647185)) (lf 1564735) (lf 107598678076773038304280612) (lf 3547567)) (node (lf 18143619751945) (lf 8486466157489704943750) (lf 130857723322538) (lf 3219847)) (node (lf 123705863938193) (lf 5839167571) (lf 1085498367919587536) (lf 16644243480)) (node (lf 1433647) (lf 51133398294557) (lf 3252619) (lf 15301640246))) (node (node (node (lf 3288473613) (lf 16912449615) (lf 3288473613) (lf 3288473613)) (lf 69823216672799) (lf 130857454854342) (lf 3391829)) (node (lf 32437539397651) (lf 8560262142083443769480) (lf 139104396091621) (lf 10201653272)) (node (lf 95119098552453) (lf 118761551593620) (lf 13651140118578578866258) (lf 131951865233436)) (node (lf 16040452263) (lf 123709890863261) (lf 3490067) (lf 15435874362)))) (node (node (node (node (lf 73735) (lf 1695811) (lf 73735) (lf 73735)) (lf 132503030833297) (lf 140202699612319) (lf 3408169)) (node (node (lf 46731190542357) (lf 15436873830) (lf 46731190542357) (lf 46731190542357)) (lf 581699) (lf 132506789404873) (lf 3424613)) (node (lf 6375596059) (lf 15906513101) (lf 110621361574202983892762670) (lf 15301640199)) (node (lf 127005338443943) (lf 123709622509781) (lf 8523833403) (lf 138549740404776))) (node (node (node (lf 110511187435657) (lf 16913031292) (lf 110511187435657) (lf 110511187435657)) (lf 35737953558569) (lf 1013431976714698912) (lf 3359035)) (node (node (lf 47832447000599) (lf 139654083887216) (lf 47832447000599) (lf 47832447000599)) (lf 125908377182341) (lf 9150666052579047833768) (lf 3408241)) (node (lf 35736342732825) (lf 1712209) (lf 62129856913457) (lf 105563317338136)) (node (lf 1044931881915941000) (lf 8265118743802991411352) (lf 14093884496544902529118) (lf 16912842876))) (node (node (node (lf 9961593105864873607174) (lf 14362001487) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 69823350956091) (lf 130307766132901) (lf 3375433)) (node (lf 84628054252200188107210772) (lf 99135754527527676485877828) (lf 68726792478821) (lf 3441021)) (node (lf 123708011454609) (lf 5839151123) (lf 1085498367650955440) (lf 11544002588)) (node (lf 3154468903) (lf 68725718491165) (lf 3350935) (lf 16912449590))) (node (node (node (lf 5436219409) (lf 117661971955796) (lf 5436219409) (lf 5436219409)) (lf 105565935485086) (lf 1908841) (lf 3539285)) (node (lf 14631026843) (lf 876623) (lf 139104396091565) (lf 1409159)) (node (lf 125905424130181) (lf 52232775720983) (lf 8523800679) (lf 11544100904)) (node (lf 62125695688745) (lf 8265136760400524181660) (lf 3424537) (lf 17046683706))))) (node (node (node (node (node (lf 13020217476) (lf 116561118134336) (lf 13020217476) (lf 13020217476)) (lf 62126769446929) (lf 69825364451415) (lf 3277083)) (node (node (lf 11879456905) (lf 16644735060) (lf 11879456905) (lf 11879456905)) (lf 11806208975238779568160) (lf 62129454243881) (lf 3490135)) (node (lf 85837127663781805736230924) (lf 1925325) (lf 139104127393965) (lf 12885426183)) (node (lf 1026915284316102788) (lf 122610110881991) (lf 7986667575) (lf 13087604776))) (node (node (node (lf 1237127) (lf 1835075) (lf 1237127) (lf 1237127)) (lf 8855301943827497287824) (lf 123710025212121) (lf 3244331)) (node (node (lf 10268876933) (lf 126459138850916) (lf 10268876933) (lf 10268876933)) (lf 1613893) (lf 132506789388489) (lf 3408231)) (node (lf 14966595743) (lf 15906611405) (lf 132507192058031) (lf 16107233392)) (node (lf 22542605918217) (lf 136903762043081) (lf 14020088513050675216444) (lf 1597612))) (node (node (node (lf 7379454313395251101828) (lf 116561655005256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11585104751533025091610) (lf 6778806307) (lf 3277119)) (node (lf 1253401) (lf 56630687899719) (lf 7315742763) (lf 3359091)) (node (lf 106113677910173) (lf 132506252353741) (lf 13577312605488242360368) (lf 13892780056)) (node (lf 97318390243469) (lf 6376087579) (lf 115457101795695841518534718) (lf 1597494))) (node (node (node (lf 1302663) (lf 15302516836) (lf 1302663) (lf 1302663)) (lf 69823350956063) (lf 1062977070777794724) (lf 3539273)) (node (lf 88520954912905) (lf 128107132035271) (lf 13429734148749317144652) (lf 3383707)) (node (lf 6644097059) (lf 102762974708232082422267924) (lf 958547) (lf 109961632350236)) (node (lf 11879702695) (lf 139103053766869) (lf 3162383) (lf 13422362682)))) (node (node (node (node (lf 11074084997) (lf 126456722931776) (lf 11074084997) (lf 11074084997)) (lf 132503030849709) (lf 12913288357382577569822) (lf 3522845)) (node (node (lf 1812127763) (lf 125358687682646) (lf 1812127763) (lf 1812127763)) (lf 106115624206496) (lf 57731139051561) (lf 3211615)) (node (lf 990879889489035404) (lf 1925339) (lf 62129856929839) (lf 1695751)) (node (lf 30239724216359) (lf 999917878962077846) (lf 16712007896) (lf 116559507521576))) (node (node (node (lf 22541666164741) (lf 15435874371) (lf 22541666164741) (lf 22541666164741)) (lf 34638307581975) (lf 123710025179297) (lf 3309873)) (node (node (lf 14295408773) (lf 139653278580836) (lf 14295408773) (lf 14295408773)) (lf 55530236715013) (lf 128108474212521) (lf 3539303)) (node (lf 14966579351) (lf 647239) (lf 140203773452463) (lf 16912539772)) (node (lf 89464347826477860678582308) (lf 123709622493337) (lf 16980476124) (lf 14228488276))) (node (node (node (lf 95118293049477) (lf 126457259802696) (lf 95118293049477) (lf 95118293049477)) (lf 68723839311931) (lf 64328745918501) (lf 3440961)) (node (lf 18143619768329) (lf 127008023060679) (lf 16040960235) (lf 3252619)) (node (lf 106113677893785) (lf 132505178546321) (lf 132507192074449) (lf 125354526933016)) (node (lf 1062946280693907596) (lf 122060556427418) (lf 140203706269886) (lf 14227767350))) (node (node (node (lf 1695919) (lf 16107823216) (lf 1695919) (lf 1695919)) (lf 69823216705583) (lf 108203214755541699262988326) (lf 3293515)) (node (lf 972865490711117960) (lf 128107132035209) (lf 139104127639781) (lf 3506559)) (node (lf 55528088969221) (lf 121510330671253) (lf 1007715) (lf 15033663516)) (node (lf 12819226795) (lf 139103322218709) (lf 3293455) (lf 14362001466)))) (node (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (lf 132503030833321) (lf 123710025162911) (lf 3260711)) (node (node (lf 46730922074131) (lf 138552827412566) (lf 46730922074131) (lf 46730922074131)) (lf 106115624206496) (lf 128108608659657) (lf 3514795)) (node (lf 4228128799) (lf 7315628109) (lf 69826438324327) (lf 14362402902)) (node (lf 56628540203047) (lf 48934106603545) (lf 8389615707) (lf 126455112319016))) (node (node (node (lf 40134926082057) (lf 2031683) (lf 40134926082057) (lf 40134926082057)) (lf 11437512781245968597014) (lf 123709622460577) (lf 3473719)) (node (node (lf 47830433718291) (lf 139653412798566) (lf 47830433718291) (lf 47830433718291)) (lf 125908377215173) (lf 136904835670185) (lf 3309935)) (node (lf 35736342749213) (lf 1695943) (lf 1974385) (lf 11543969816)) (node (lf 792726454291169416) (lf 123709622395033) (lf 16980476124) (lf 15436447846))) (node (node (node (lf 385055) (lf 139651399532616) (lf 385055) (lf 385055)) (lf 35738356244535) (lf 107598678058756990325784612) (lf 3211591)) (node (lf 31337759285257) (lf 1646665) (lf 1941613) (lf 3375485)) (node (lf 123708011454621) (lf 6107603027) (lf 1085498367919587504) (lf 138548666662936)) (node (lf 3288719403) (lf 68725718605853) (lf 3285391) (lf 15435874358))) (node (node (node (lf 2214731785) (lf 16913129596) (lf 2214731785) (lf 2214731785)) (lf 96114251522628260181950494) (lf 130857454854310) (lf 3424597)) (node (lf 50031738724379) (lf 8560262142083443753096) (lf 132507057823949) (lf 10470088732)) (node (lf 125905692598437) (lf 120960574849172) (lf 8389566565) (lf 16644276252)) (node (lf 16040583343) (lf 139103322218653) (lf 3227927) (lf 16107044922)))) (node (node (node (node (lf 188423) (lf 14227767363) (lf 188423) (lf 188423)) (lf 106114751733905) (lf 140202699579551) (lf 3424553)) (node (node (lf 46730922074117) (lf 16107962480) (lf 46730922074117) (lf 46730922074117)) (lf 680003) (lf 132506789404841) (lf 3457381)) (node (lf 6375596055) (lf 14027432077) (lf 132507192090855) (lf 15301927012)) (node (lf 95668787273862) (lf 119311441764553) (lf 8255266875) (lf 139649252048936))) (node (node (node (lf 110512261177481) (lf 17046683715) (lf 110512261177481) (lf 110512261177481)) (lf 35737953558553) (lf 1013431976446263456) (lf 3391803)) (node (node (lf 47832446984211) (lf 16913465468) (lf 47832446984211) (lf 47832446984211)) (lf 7822338331541218279556) (lf 9150666052578913616040) (lf 3441009)) (node (lf 35736342732817) (lf 62127843418185) (lf 62129856716849) (lf 10201096216)) (node (lf 1400875) (lf 9150562459341049888920) (lf 14093884496544902529086) (lf 17047060606))) (node (node (node (lf 1187975) (lf 14362992726) (lf 1187975) (lf 1187975)) (lf 35738356211759) (lf 129757943210180) (lf 3408201)) (node (lf 84628054252196339615170568) (lf 99135754527523827993837576) (lf 68727060930661) (lf 3473789)) (node (lf 7084274890716363292816) (lf 1744981) (lf 1085497268139327664) (lf 10469425180)) (node (lf 7449468971) (lf 12839352759550854397980) (lf 3482023) (lf 17046683702))) (node (node (node (lf 10805715085) (lf 15034122324) (lf 10805715085) (lf 10805715085)) (lf 139650795946142) (lf 62129454243941) (lf 3359063)) (node (lf 1286173) (lf 876635) (lf 132507057627309) (lf 442375)) (node (lf 11611185285) (lf 103367511432038939215151174) (lf 8523800663) (lf 11274731560)) (node (lf 62126769446959) (lf 9298167940976811344028) (lf 3473689) (lf 12885450816))))))
set_option maxRecDepth 524288 in
private def p2459867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c06041278672049a15fc2a3057d011e0128046808700940214045804a01121a9c33506a5030e01380c2818b009c0624531867614c20cfc029033d068601481a088470ce421142c185460b02299c33b0a65109619c842488430ce421042d5854a0b52168c2a505a114d619d853485a70a9416949d7804a275a073c02501cd28462888a0f888611b2506c4150875251e167847491eb0d5405e83808bdb17b402e45d18ba20002359c2ab05bd191632a86448c7b1b9c31e40898112251a302c41506960e8c21c421d8dce23d2107c21d041e01c22eac0f90002175430246698602146c33486d50d6518ae0e085dd860217743154a0b87921732504c9c10b4d27b63f589ec940f13e42334a058816101c49245e780ba179c36986109407018c030827e94030ce419a843e93e7164c2d346b5859e0e3a2f6c6b50bd90ffe4f983fe85870a8c161440181fe10024ffc2cf071127f60fc855a93f70d541b249f98022118a1ffc55d0abe0c9c2678310829f053c0ad83fe93ef142c2df431b86420c6c17849f584aa260a4f9c2a3054a0bc24a1c21f1285231e18388c693e30cec19a855c8ae3169c2b8836093df0d541c14403894e117a1ffc403060a0ffa4f6c70500e127ae0598405071527a62c985c08ceb1b6c153867506c1279e05a80de93cb149423a49e385ba0dfc4f0c6470cb9039e042800d01ce010a4efc8b70b0a1f7a4eec8990b0e1f7a4edc4a30b15276610a829093af021400680e70089275623788e10c35164625985908ce319c418049d381c22624146497d8886120c4be899f08a927461da858c85df0bbc2c449cf86aa0e5415583671292114a4e6c23f04ae0a0c4e5c8df1379272625889c7876a16424e2c57106c9174e02e85eb0bce1b3c36985d30c22000404a814492ff02e405a88d684ef093c4bf4191850a0a340d98117028206440c98276926f0aac49b49c38af216ac4e0c96f06c926fe1d2858c937b02f42c3823493770b1c237494d84320834038415582aa017234fc94d0d3d26e61d6858c936f15dc301c4df0b4917f636885fc8bc7178c30145e98bd201724dac2c71367110c23545e5844a0a52095c12b01f9159e2f28587017a159a4d8c64f0c6a260a310c4a10b11177e2ef8620935f23640da461f8da2187a4d6c32508c926ae24984609353095c0c989a7930624bc0d949a58516236646c861e934709344d1466b8cd60c024d1c13d050d268631086c30bfd23fe47f8674933f1a6c30e49378886114a363c44306aa160c1b389370ce61b9c363499d8776163a4cdc2ab0916116a4ccc4570ae60d9a4cbc2ab127d26561d4858c93270a9c1b14991876a12ac2c4498f873600dc071468b87721632336c68b0baf0c042eb866c80a301440e94269831e09a4119498d83da0712300c6970c01262e15d8462931323642fe48f7829623da4c3c3e30b652616167849708f1260e2c28193046525762cc826d0b0225742d2498180c6086413f829692ff166412b85a511ce0a124bec483032606ba33fc193091206c2323c6e70cfd09de02e82770bda1ad43234127824e25ee044807092f305f415e846292ef10441c4497584c60a1247dc8fb0c7925ce46e86d68b8b088c109807086d7164c2d240798b02098c1b5407780f201dc14545c38b8a15a42e149718b3a09124b7c6dd0cef1b4433b496d8b0209b411a496b856e117a4b4c5110a81259e167839092cb19a41804963882a17324b0c26d102d0fee1fd83728bbb1774338495f868611024aec5c112b7243c36b492984f209ec03846a592521a924acc1810a061182306c6db0c19255e26b855892ab05cc10b81bc92a70c8c19085ae92a30ee42c8494f859e0e324a6c6c30dbd252e15b846292931a7c3618678928f07a40928070928b0cd419b82f48c1f178c3074943842201c234dc6db0d35250627e85b0927f0d541b3493d882a0e2a49dc21502e606da49cc5030b6120864108006926f0d542bd8574926b1c4c42d80708d3b1b4434e47e58fca1c1400349338442157230bc6b50c2d24c624a8588925f237430d492d87421632495c58d075a212a494c6e70d75249e13685c08c6318c437385f8924b017418085e90daa19a2491c64b050d24861f88372923f12942c4491d875a245a48dc3fb0b652466252858a922f0fbc1b94915892a162a489c8e70519244636c86bc9203243c35d46e592021b92354c6d10d5118ee2f1863a921f1b9c372490d815e08aa485c6a90da21baa484c49908ed241e09e828c920b1bac31ac6d10c69240e37586838da21a0a480c6e70c9523fe36d85fa91fb15d42d386c711f71b9c36b48f987b6169a47bc15900e123d6363857491e70f442d1465b8cb617c602e85dd0be123c60a6815d00e119ee252867a91df13e4476c18108c119ee27c84608bc3178433d48eb838a073a474c28711cf193436cc6db0db123961d9858c91a323442d848e38d32238637386a491bf192c46ec6e70c61236e259858a91b31b4432748d7800201742e886d50bd1235600085d58baa174a469c6c30d3d234627e87a88ca7178c32948cf8c9a233636d867491970184031827c9193000418085d30d9e19aa463c30f080118b62cc85a48acf18c411a41558bce1b4c316414982aa0524038430d861a001a1b5c193047a08ca1b1c3630ace0daa289c1970a2611b2462c2b706e1) (ReplayFast.packedGroup 6 0x215401b8a40954b00bc0b781b4954706d40b181b2951b132c0e04a61951a11da287c50f0a8509ae13582349073298441c84e10d19176e04b88c889b3138426c84510ce2176c1ac809706cd2a8643b80050da9295e42d8a56953f13d42d74a9d868e10f254dc0330276038a54cc4fd0a0e21bc0028006952f152441885c0952b09d413985e8952705b422a4a9181561f92547c0330282038a546c18902d606ba545c0ab0da52a262e888d50bd2143c3354a878f66060444d4a85865a0ccc2a34a838d1a0c561b2831506cd2a0614f829b06cd28ce24b8a3294ff04e412d828694fb1744347840c94f708040a0828a84e3167408f8270828b179c0a24a7986660cc42de4a77853e0a8410e4a758b3a09bc539c5150b7d20e6530845b05621a320e4c1c9107129a63c68a6894e3142c23b4a6f8eb629b63be8693015629ae0bf822a8c2f16742c08257050e192c46e863d121e25b41198971048e299c2e085bf016a02e40f08165078e03e40cd86170c0d20d61c9836706aa20d2534c0050d25299e12e8a36839307242d987dc94cb0ed43104a638a2215f42de4a6189b2111422a4a5f8a1a13642a1427184e21702201c2b5080529762bf889494b724042a14a5983ee14ca52bc0050d95295612e89a28b6b20142da4a5388f621aa512c39b1449294600286c0803b007c00e80de949f02dc46a4a4d84ca099c2ec4a4b834a0a32524c69b0cbd291e16385830d761afc323866106fe20c41704a458b1a290e1d287f094830aac1714a3f827a1dba51ec7cd000a1b3a51dc6470bf128e624a8460946f167432a4a3588ea11e40fa853294670b3c4c28a3188ea07d40cf49038b7a240c1bf4a2f83d614c2516c4d70a16150a372c59d04ba0a1437286549063101419e843c8cab15f428885be839307242d988890eae20c445f4611817a0d541cb82410c6618e446686010d0e0d9406f80dd0dce0f0c0198119028a103c32a8610944f16140c98483144d28ae33086be9453064c513c44308dd289624782ab133120c640a8a251062230c397887705320a4c49482190f7920c63fd88a30b1a09041c983a5076a225c42a80bd10612896049809d04561de436a8015021d288e00287e4944300143684a1f80ba17b43148607038203e412549f1806e12440da409186b202d4048483d86b20d922dac0050d99079e2c0818f0a2a08cc48285be839327c43dd89f1117e1fe412b8755110e20040e4883d0eee05fc09e809d134608ac325864f0ca2004c46e85fd0cde16d44de8983131e135c27e8503112a22cc42988b911560b3c101848d0a86142c23d819f03ce07b40e541c9943a08ac08781c90b69287605586d093e316cc3fd87bd04ae1d5c444880113e21de409e809d1346192c32788dd0bfa26f44c1898f112e22d442a8a1b894228661d3858893e327c436a4a17912e0e944514a158996017435b851a93e3013c055810e8d67123c3594965800218a40e048f58936162a420c26d0b0209044b68829046520f64008841107a221c3aa87f90eee095c04e813d1346192c32788dd0bfa26f44c7889510a60e8c450483d91ea20f42d987790ff60274126813d04ae0a1c325864f11ba17f44de898f112e0e9c42a4841907a1b4442088f58b661d5a420c8410b661fea420c8410b661de2420c2571002027409e89a30c96193c46e85fd1306263c2c485b3116a128442a483d8b66222241cc5b30f3920d63c883a50f2520a60c78828906300dc412482d8b1a1eea414c18b12fd209606f863112d9208631c86870705206e197865b0599200611e823f0e691e9e3d3875c8f8f118c2308323057d1e9e12687a28f0f126c2c447658b0208ca3a0c1ff09b6249237dc79509be1e6237bc5ad0b4a0f5c1ee85950cd51bd600b80528dcf161c47a40078e4e001a36dc71b0db51b5639786d48da71bd436946d18e561b42367c7010d9d1b3638486cc8d971c4c41046c98e2e1b2a361c7230d911b0637b86c28d571c7c36046978e621aaa349c6fb0d2d192637e869286231c3432442a580560a9216ac33705a90b4619b82d085a70cdc16942cd865e0b32165c32f05950b2619782c8859b0a7416642cb853a0b2a164c29d059100160028310800f20d400346db9052001a36ac83d000d1b4e3a080068da320e400346cf8f8e001a366c801000d1b2e41280068d9320c400346c38eca001a360c82d000d1aae42080068d2f1e1c00346938f4e001a324c81b000d0a96152800685470a8c00345db8c92176a30cc6490c311826324860886031a4c180405d8d260172000c6930001185636786148bef1b3c2fb46598d9e1962346c6d512c9174636a85d08cab1b4c34646258caa18922f9c6d10be5198636886608bdf1b6c2f7463f8db618fa2f5c6970bd51a1e34b86868ccb1a5c332466f8d861b02331c6c30d5517d6361866281231b9c04845758d9a15d22f9c6cb0ae917be3648574860319bc18040918be602422f5c5f5012101762f7805c8bb317ac02e40018bb200022edc5db00010ffe4f883fe92ff007c4bf46c78af61b1a4c0c061130126662bd89988cd30ccc33449cf8af6273a4d4c23d135123d61cb88f4933715ec4cd45138b0a144a509c3a7129d06660108198833700840cd451b8666146a28ec3330a391036198840c881f0cc420742cd80460b32165c02305950b2601182c88183)) (q (ReplayFast.packedGroup 6 0x80c13189b112e90ab61568b210fda15ec41842ad96421fb42bd87f30af21fec2778b210fda15e43fd857b0fe61fe43f28705055a1f842d98b170b16163448a83c909560b4c4f683bc855b2c843f683c10af61fcc48e8a910ec21fe43f2873b164a1fdc35f87810aca158438187e30fd21fc44c88b1b0fce11f424a8aeb0fea26fc2f182ac8fcb247405387e4964b1fe459087ed0af624643f94b23858e1fba2a1cae50a852c7e1c08a3b01b91afe3fc891d0d7e12b43f9857b163e1fb235fc6bf0fe615ec3f68b21923a2c7e05787e48d7f05ec48e86bf08c513d627a85b0963b260c46fc8df05152c3634386ac923b24743f6857b161a1fca58dc58b0ff12c66256858a962f16cc2d883e309dd2c5626785b0934306d44d080e0962705e41154b118486080c4f8491d8ff22c343f985770ff624743f84b0196021722277c7eb09de14045114b0f91b206ca583cb0706e92c3611581810f4526be4d7828c961705ec1154b07857a0a8a582c7c10b321f7255ec24f15792b9e25b858e95cb19bc32849c18af202741ed89c11585291e1d08388948326f457286e68cb7162424d84b105a50f5623e809d1146196c45d83d50f3a12dc25184ad10aa22d44568a410a770aac2bd84430736160c16389cf127e19cc33c88e10bea11ac29d82dc87ab0f5445684ab10aa0e6c24a88b5114626fc44b8583058e2b9c2fc8647148e27ba573c89707aa22b42558855013a2c1a1eac65b1176228c04e847d10ea20ec396857b15ce22d4250885505562c1435083d50cfa178c4df8897160f2c1c584c2410fb92c1e01b839b01be291e05e87dc87ab0aac1cd857b013a0d8c1b38a2507aa15cc0b78a46960b02742f0893f14812b9e22481a30cb6228c23489d109712a5e4bf8236948f114c0b684d88cb7228c04e847d093612cc25884a5116a1e7442a88ad073600dc15587dd0b0a064c120865b01be02f4520c9bf112d196e221857b0bf217ec2ff88e10d36177c2fa846d08a606cc520850b09ae27f2289c1930b0a19cc33e88e10bc6144c23780dd153602f405c865b059127b61c8895f95ce244e09180c29223198c31b490386e60064160435d87c2104c21d402f805e026c071435b86b60d74464440987060e141ae88d50cd610242ec40bb817602dc46b46df882a0e22296c9130b5906463fb873b0fda06443f086df0ffa14b426b84df10631e8c3f981810456119435fc0190fc914b62c9852d0fce0e6c01b847d0d7e1fcc24a87f50a2215f43f888310fde0e9421d8441080a0cf448848318afa14441aa82c7148e240c41885408d7f164c1cd857905561fc455789bf0d7e1bac3f7857f152d1b7e39d87f703221b7c3f0452d88fa12ac25087f30fea137c3f88acf076a1014220895f067a0d3429687fd0b2614442be89118b7a24042a0452d8fd61c1420c8413125227b4511852d0b951b7e3f5870504321e8a0c8c7ed03221fc2156c2ad0fdd176e1b581e39222150a0c8cabd0406090c23e87e90fc61c0c0f187f3095612543f387f5006e176c2b4856f0b26165c3fe8a0d0fde0ab4329862503210ab6163839b006e199c34486af05be0b844f7846f08d60ab41548341016e02ec0c68a888bb700dc10182430af21fa43f187030f82064c0d9861d0bbe1b6432885a70b4a2ac455b828507a6136c346826104be17a20f1cabd048611f42bc87e90fc61c0c26f89d10fce176c155856f08a61a8c469869b0ca61b7c35e81e2957b094c3d18761157a05fc3f24b0389120b1c16f82a708bd2c06285846a95ff234c36f85a495fb1694488854095f715e404e83db159a2b0a57cc21b053128c6518847895ef0e942c44af586ce23fc06f4a078302281a579c2ab091e2bc6229857306c12bbe1a583b508812bb6123808f0ce3091412384c701f21826304867095d7090c04e813d131d2ba62bc835707a62b2c2d34a0d874a2832573c391018604b41494ae58d0e18e2571c22b15c306040c2864895bf22744df889095bb1ec44df87b295b71dcc05586c295b31d7c05586ce927f0e5c49f4ad7865a0cbc5428a2b05c12b562fa8678920f080c4834ad38482090c3e149fb872e27ea079c0f3026a0412557c6770d3a116c229816b0ae608ac04983668bb70e6c01b857909be0aac2d286dd0dbe198433b869d0cde0b7c1718a9308b6143c2298aaf00460a7419f816f0ae60d841b383d30bb52a5e149829904aa07e454b4ad184da260c4828a36959f10f4176843a959b1b7433b836295971b7433b836083c7080c0f1854295930b3417045238a46156a10cc29305320864494411384b6044c1434ac781561b2a2f7c4470bdd2b161ac85ee9587166412888f88227044c1234115822a037a287c44508a509ae05c826a83fb07f42874ac18a421722555c66b088e235254ac415155529ce3468a9514e6249255fc1fb04ca0a120f1cab70b4a16b414682850b2a165c1ec813903c6249255eca9104551ac634d88cd056605bc4cc462f84da16fa125c26d0495082e317820a89cf139c18086b095770d5c1b04ab98e4a20cc4924ab784020504146466d8a1a16fa1efc66d07bd046e08d8246956b1dbc559c0ab0db52ac61ec84e30b452abe19683330a812a4e2238a92955b125c2304a81803a2a04492471d90ca20ac38e892495570e8c21d4aa9846620a411a4aa782821762520c33d0696) (q (ReplayFast.packedGroup 6 0x1fd42c584a10fce126c3fb814506820cfc3f287fb092a1fcc26f8b3114560e6423e87c1017a161c15687030fc61fa434486a30d8a1b8c3788a9300ae0e0415782d9070a0e0c0fe835a8703137c2c384530a1e15bc2b985a307020f0c3468a730d1e103a02bc6a30d1202543f087f10fca1fec4fe87f50b16126c3fb84950fe6137c5988a2b09421f9c1cc847d0f8202f42c382ad0fd61c1402b8111070a114c2b987a307022534205829105321ff42ffc27911e10e164fe87f50b1612543f9847d055a1f943fd849b0fee137c3518a930dc61a2425087e7028a0d0419f833d0fe22cc451583990f8202f42c387030fc61fa415782d905560e1420487ed080a16541d688f3087105163f889fd0fea162c24d87f7092a1fcc23e84a10fce2cc45158399006e1f0412085ff040a051408b86671485045e05e85e30c76038408b89bc8bff1fc43f287fb13fa1fd42c5849b0fee12543f984df08fa12843f38b3114560e6401b85ff05b5051604a87f113fa1fd42c584950fe611f425087e7166228ac1cc80370f8202f42c387030fc61fa40a285f514870b8c2ffc2ab0ba726e43f64145848218dc2ff809b846e037c070818f0316174c04d814491af063c0c588d693fb27f45a2858c945729143f749fd8fce16343e08b310482064c2448a4312fb161405e8399058e25f41c18573046e2444237497d8b0a1a241ffc63b046d021e24d89e480870ed41a582f105ea00440218085010e2bbc21f83c907fd23261d08b2e905313740b688c88ec316fc48282388def161405e82c713dd025604a858a8593060451c42618dd21a6c229422f836624bc11c419181be036e04b809f0ba1025659887c104821f943fd82ad0e061f8c3f4847d05921fd4250849509361f9c3f987f7006e137c101809504be098406d87610fe206443f6839b05560b6c19f83410bd21bdc2f1862503662a8c552822f0ba2025c06f46f7855619f43518af30a1e14b61e9892485b7152451582e283230eb44ea40db840604f4129852d120e0f5c1ee864d0ca21b643378b430a920d04492409585921fd424d87f704061f943fd84950fe6137c59884a10fce00dc23e87c104820ab438187e30fd225f40d98aa3154a0b6c326864f0ca2233434d86d90bfa19bc2a483410fe220a40c887ed075a27543b0813d04a61bdc06d809511a906463f287fb0fee137c59880370f82090406382ad06be0e6c57980e107a204cc0c842db96620b243fa849b0fee1f0410182410fca0b6c3fd49d5815a24824bec2c90fea126c3fb82030fca1fec59887c10482187c32782da859311f459887c1048216140c982c90fee12c425287e70fe627544be863b046525f623e82c90fee12c43f384a50fe627542218b31006e11a438282d30f82064c2c282410fca1fec15687e30fd2199c35186af0de211b4237850b058e1fbc4be87fd13d214642028a470fda0e6c155893708ae0b8c26b816f02da0cf453d89fd036529ee120861b0c3e2374327823914f625fa4bec97d0b9127562218b31006e1f040c985850fc61fa412a82630ffa0e3c357846d08de142c2e78b2312fb10543f8438f84be090431d8625036206cc0b7816d04022a5a164c7c103261614234847d16620904382820305921f9c16980370366186c46e80790ffa08dc05980bd0fde1fc420a83a5071d0b6e55e82848593080c3e081930b0a11f459882410fca1fec15687030fc61fa416b84ab0fe6137c221897d02de05b416d825f16b218dc11b81930b0a090405a80bd12fe1744019865703660b244ea42db89561fcc22187e50ff6137c10187c10326161423e8b3104820ab44c186330c6e1a6c2ef82da96b312ac3f984430fca1fec26f82030f82064c2c2847d1662090415685df11a60b6e331866f036611bc2a482db0fe1296e32a851114b52d5e250899c96ab191c4f74a4988a6292416e4b358fca1fec25984ad166a1fda5a9c18902d606e25a8c4ad0b1d2d3e251858e969b165c2d34b4b8d4e2d26466836096632cc439d44718a2211c24f1c2ab13c513be11e84ee968f198c33c4b45876a1fc2521ca430fdd032e25b84a30fce032c3fa426784ca099c4924b4389b62d0a3a0c1ff0e8224945a1c5950b492d0625883b10b1d27864f082de967f0a1c4c480e082eb05d402781d3039613440e24ad595aa0b8a59ec3a715cd2cee1538b3987a20dc2238c655121611c24d9c47f0afa14444d94a1188fe284259bc0a9160d26d62bf851113692cd626f87f285e70dac13188e885b70b14016847d067a0b6c3f384ab076a1fcc1798b33854e114a598c58d07721fc2586cb0d07092cbe1c68389025e030a596c6550ade11aa16ac2d5074e0b4a595ca3916372c6c22f4b2986aa0dfa593c2dd08d62c96470865c964302cc1c74a198962286258dc01b057d069e2408443034d2c5e25b858a934302f412089a1036a04cc30d829311ba09544de46a58d4a11aa0d3c6810d0a1a6c2fa866308ae0b7c0d3846e9523142c2e447e58fca1fc2511c15313db087c14c491d846e18c406f48ff919a1a02418c5e10c71032e240844306aa0ab41ca80cb05560f44229894906c1032e1ca82c70b060d5415684430556273c22986990d42191c332838306fe0b7416f8405067a032c21c83b90e751f962d985b10fd60fcc1f18a2309e61e8a35fc13d06ca159647f80dc89df) (ReplayFast.packedGroup 6 0x266a5a4c2550b9911be22185810326120c2378b4796561aba1f4c37307d22d9a11cc0e10c6208e24d2c9a503650e3e0c98585006e0e3c595c63b130529c60c48a70954313fc2768aa08e830ee42c84513890e144a30bc23f0c2d1afe04e86be8123025c04845138482144a26cc2070e81113e22784d8963b15dc5b44a8986662a22554c24115511afe2bc86be8bff15e42ff4aaf8af62aba41cc57b1071270e11e89c296030e6458047eb8af61faa3fbc5790fed235e01088d68177007c05d4a0586622812579c57b15e5296e11e8b1c87f315e41fc441f8aee296a1adc47f083d0a7e14f835a8a77121429d4ab990da2ae258ac1a3039126d623f89b48def0e5437b45d389fe174a021c4b10085196e015865a95d3165c5744ab18af22ac255bc243156d2a3e1218a8e920f090448347f38aee1fca49bc481126d08ee2c0823a819b031c066440389ee100a40dc02310351c1624e8704958f02b45634b0d814a2a2a54cc4f3153128864398a2085ab00ac16a46f5864a1bd2169c02b05a52b5643d80050d2d2b0e4de8a458c7615d235fc3db0d7d28d65a3836694132d2432f49e189e616c24e1c59904ae29124ddc98901b9241e0c9848912f920c641889bc8e4f193c145471796261a5a386c243120d0ba61c882e9071516a623a8a35060e133c59542d180560b42108cad506c1033646d80d7162e16a4561871713b61c3458c821116c612142be89bf169a26d416380cd13722bc2066c3990af60aac066471f8032118a356c6d90b551a9e2408443137515c6155857b08ad033635386ad119a1a1c49f80cd13dd07f600c82be81af035c2b881fd11b61c5e504881083fb035c46d872710de0b643dc40d78ae22c640fe80d704211c4e3b880ab0d55035e0fe858d0ae22c340fe858d0ae22d8458b857113b6162c23e858d072607f406b84df0b522d3457889c30e1b203c11f87d683fb035c2c683930b1611f44ed8571162e1c7c26f86fd075a26fc386871303fa21ac42d89c310bd1c4e391871313861c5a386c8450e1a07f24e1c9370b0614ec1638699019a2d5237ec8630e360b643d94029804a00a449d86fc8e3f2c6438f886705b21ed2210c35507b602744e140d79632035c38f8867115a108458c80d70ae20846406823f0fa9035e2c683930b1611f44ed8571162e08442d48b15169a2dac40787c30b060b1c05e880b075a2bc4155853b13de035c4f04b6b93b62c545a6858b08fa163411f87d71662107c3e78b61875a2d8a5a6c809047e1f4258ac58d161b0e945b14af18f9e08fc4034a238b9a14c62e481f70a611cbe1838b4c884f1a1c350421193b6084413c84270e5e21dc494821f053202140d086d502f206da213c58d0a6e2c6453984210b6616c40128029064e24ec28484cf0b92109c38d441f813a14ea108c571162e107c1088290883f14dc4ed8a230b1a0e4c2c5847d14e617342e584050a162bc442a88b50fba110c58088970742107c444807107aa087c3bc850f052d2c062c282c7017a2c342354af194e61082511c0690e5e172c298cb150a6117fe2d586dd0cee1a745784387870e17220fec1fd052217fc14c4571962e1d0c58c874f11b61d4c4ed875116c21d34221858b08fa16341d689bf0e921d2c4e7857109be1d5a352c6a50a8124de2bd89368ae30b1c2c18355055615ec2218393139e0d9c26b86730b5e23842138b008843163446d8b1903fa16c42d9829905220c9c21981251252288c21082d90a111086193830f099e0ff42e4892d08410fe646686d90ae10fa61fc83e900092da61ba8373054e0f44229869f0a312d9e1ba837306420b025b1cb6310152d96128876296c708fc3e945ad8fba08fc40a45a9900608fc3e445198b5a158c2d442658afa099428c85be828b164c26f814496c3024c11581790da52d7e0bc869696bb1dbc5adcb130db52d663648b1381562c4a5a6c30f07f9176e2bb84df0bb5032e2bb80ca968b05cc1154b35876a2b9a598c6cf15b22c4a597c3d10b65282611f87d888ab15e450440cb89be032c22a4b2384da28da577c2a306e12b0e40b823f0fbd11562bb84df088611fc22a4a5b89be164c52d4aab8db22a5e2bc8ac294b7168c2be8a5a94f7024c1154a7386760ce42e44a5b8a221b5c4708a5a847709b411d4a5b888611fc23646078e9a21fc2f6c3971119167e338836a81f317b4303892501f2167c1234a5188261732522c24f130625cc2d342c3808e03b2075c0eb001a03b2008c0110585290e1ed89fa9333233434d899894571da4528497b847e25d2090c12112f527f643984fb09d628824d6c06d00de09fa4a3c32913591fe64c189bd0ea11fde4e285a28fe7165426e85a48fd70d9c3f4c57308a51f9e2228aaa8fcb0f5c5a647e383b6076423647e1892623ba3c0c1d3039613b40e2450f82a6143a382c51f128d1c0e11081b88d8b147c23b45d3842e0142287c14700e10e1620a85c88703015c3fc42d98b1612dc4ed8215043205cc115829113ae09e40d081b6855b256c2df40578fe2174c4df80570fdd07f610f821112520a4c09385cc828b11fc52d40cb8d3e0daa04dc1570531015e02b87810b1612b459a80cb0fe502561c9858c80af2cc451589fd0fea162c25087e7073200dc24d87f70f8202f42c3809504821c0c3f187e9028a0d0402b85e30c76045c04d405793fa)))) (q (q (ReplayFast.packedGroup 6 0x16ec2364bb18af62ec25d9c57b11552ec615581a6807b0a14143820102850096012803c81fb03f40948108975f05fc36d4a4d840229325d6c137027e176200fc01f004627bc38a40e982da2352023c061024a03a400780469757029c36845e78b26179a2d4c4950b512bb60bc86d08237046c57643fb815a0fea5d4c88b0afe21f25d3c8570afe212252eca5d11812e9600286d2857b13c42324183857a060c2324ba3917a15fc4494ba1914a15fc4464b9f918615fc44b4b9b8f7613fc2768a209697106c2e44ad58a0a13c4510498584ae0e0212fc25f03fe0a124a4c0050d5515b63d984f31309028e05186d08ac315b42b5856108a625241b44aa187da2882539c4650a0a13c451083e106e100f601e807083c7078c2d249df93be15f42c087d693bb27742c0857f0fa1294e3ac8a178b021ce2500c4a3096e0b4a1e5c5b316fa16c43bd83cb0f7d23de47b857d0afe22424d6c4f3144105de26b846102ee1eea18cc319088126961d1843e933f00143644985800a1b6a4a6c0050d85251e2d98b7d07ce28821c2c5250709251640d82de804f009c015838c928715a42b086029253215c25b879e91ef22dc2c1889891e32274471c5850fa521ce1d383b510e521be292847687d30fa443744e7898e139a43dc84f0732224243bc8770f1212043cb4877891e120c4274873913a160c44643e98b0a0fa2437c7d70b0e22421f4c5830fa1019603283e890d701944a1412180ca048216cc06505b1143e032850e8433019410c400580ca0012433c06512990226032808890c70194494420f80ca083a2e2c0650b89217e03288f690b70194478407180ca01c20a4c06502910f2e1f584f315a903f6084810f079603f2422c7dd0b0e225a1efc4e507bd1e363c687ba903b0dc400c8372900b0e6c42547cd894612843c447ad802e251c15f478d8b660fcc1f189e114411da62528af68a87142c2a14747933e115a28cca17117d0ce61cd8852866b22cc44a8853130a22aa0d0c2b706f105c645984b311610196439817110ee0cd419c886300ca216c1d68a7280cb01944ed886b0a32218c0d0858a8e1f1bdc34486138c7626f20d0c6130e8e05c443b8065034212b425b8867108a0d6c5bb87688c2705c443b887b00ca068419a83390772184c4a889db08722114256886b07a20fbc163886710b626cc155839506aa15ec5a5461380ca12dc1dd89448a33146442f45478a8e0a2a28cc9bf10c5144e30a8a4c867705e4036417190e6019443d8863137e217c59a884502e206844dc8b1910b6219c26f89b511c624da0b8c33b00c90006000861302e10196032878c8677276c4354337872e0d5422a432b858e0dfa189c4e30a3101960328872821b02ac027810c8617080c142430991ae08da181c1f903a5057e189892480df064c508406d814e08aa032c8630a2620143e6887b04c606841818309061601bc515881d0e1e0cac03680650d161d1c0af813d14020ed41d68845134a216a037c863137e217c19b81510e8e01bc4e88844866f26fc42f8a01076a0ee4422874700df068c19b806f06761f340cf890714a5144e184830b0606218c2898a2b02ae26b414945138f5a1d1c43189bf10be2e6c42d83970f9a02f4550809d0a2600dc48380df10d617ec43788cd10ce15ec155893e8a271eb43a38b9b10b6027443189bf10be0e5c3e681a10e1e0cac19a8339108a0ed45328991087e10e4435886702660f442bd84430a2627ea5cdc9b910c529ee0b58a7a8f5b1eb44314aa195421d1c12087cc95cb15e415584df06c225be4b785a2939f0294115454795ca151a437c49517351eb61dc89ce834321cc0d0886f066a0cec5cf84b30f592e7e3e6878d10e6068443783350676155424d84b110d62114431868b137e1d1c483885e95431a2c43147ad8ab2085c3d64a99832608c20d0c1a110e529ce1f78438939f056c50041a190de068443384f90f5906863d681a110de0c2454c8aa1139e23d443549cf89ae273c42289c910c5273e43d89cf0b2629cc42d886300da019419a83390d160eb421c8a0107e2057a539c4830aee0cd419c893705561a8434e88630cca1b7434585a30e8e0f4401b839b08720b7c1d282c710bd273e221848306120c2c19a83030676086c2ae858d09622114431809b0d1626fc1d68a2b0e8e217c42d809d139d21ee539887a973b080414441a190de1e343d688730966085c0b981a103712516020894483430cdc037833b08ea06825cdc337067611d2381c4a902f61c0a5ccc13d139926b653989ac972f25d45cac8e706d52e4e1e8843897230ed41d282d0971f15e42bb8880971b04cc0874b8b891a15dc0b782b3170114ce0f58532971322ac45c84df117d2e1e3c98203113d2e1629b8b8309161e525c1cb83091a12444264b839152123c4284b8189be116a5bfc3a907760b425bec5b1064e16ca5bdc5610ad216923b2c26d0ec92de604f86b0907b025c41e4b7787ee16ca56ccad904550c6618c837896eb0af41bb4b738aba0c742ab4b7185a60e425b7c1ef03952db601980e096d7017435b47f7919a1b643fb4b6989d211825b0c8af04c61f522f3c3db06aa0e5422a41438bce050a564c631046926962488203006e090c1cd828b134a193c0c9818f031617f433080e301c2027c06d80bd12fe195c1a08ac896ab2c4c36a4b4d933e) (q (ReplayFast.packedGroup 6 0x2fd43a888e717ee2fe645387b703022b6c1154bf7957a2f5a5fac2030b262af45eb8975114e193436c87b711f206044e7877297e72af45f8c6e500ad2fbe09e820895db2bac4c4870c91cf094c386851391ce23e20ccc5130331002e00589c505022bb40054bc38af2137c15585a50dba19dc34e87ea973b0a04576c243047e2f9a4fec5a9172224c23f4c3e300091bbe57681b68b5f0fcc2d7422d8b660f8c4fe85b0801708b4377800b17561fa2576c0390da1000624584df055623e41ed82530dba2bb433b869d08a615cc22380009003054405280ee8fd30a045e140998fd20da2005c033045a1a2c377400186d2002c04c80008ddf20044ed8754845b2e7411686ef17552b2e1aa839515951bbe500822d973a1f0401987390ea21d542c68b170e86236c3a9848507260e943a582c7045a11c62ce8056845b195423886ef045a1a1c4f74b9d850220045008bc29003200439c4b8187b228125a2c3b912612bfe3dd895182fe1b423e6c79b0f9a2542565c57907b62b2c47c4aed8af20aac26f8aff17012ace3b38b450f5129c62728a0494b704fc5ce4a138ee22d143da48f98af2094c47c4a018d1600ca195c355072a0caa38dc3d30b4d176e288847f0bb5181e576879a83cb19243be817f0d2506ee155889a806722842dc828106be00cc3c987b3017e1d345d780cd0f8206ea0d6c1410bd100ce01988a082432374487876514e216fa019c03302d608ac09088a30f6616e414087d30c0e02fc3a680571566090c0d1876f147e06b412689a31732296c325864f111a227446e85fd12da2bac0598a13109504863d985b9050200cc0b587d30c0e02fc3a682430e321c6c43085790b26280407f8ab50db6013c02b824f16c627cc2d283d109ae043408781d103a6079409040338b720a041af80331146015c12780bf0e9a090c3038a0101fe164c2bc88270e3221843d987d316c627cc2d283d907a62fb412782430346209c38c8861050a29fc55f8ab7170e249426e889b094a23ba5b1c2430dae2d8c46e818b0ec92fb632588dd0c7a2f7e08d896c96c7093c2c982430dae1b8c46e863d121e194c4b6826904d625c412389e90b7e2adc0478a1f89960f1c50f46d58456119e36a877880a313e4252846700a2074c15fc017057d1d8650e8776874f0e9c2c641db83b2076c3b0495b8b2615742af850b09ae256c2df49578b26192c326890f0db216fc2d1850b12ad1b5605586d492b7256c2d14033817e2f7c4508bd30c0e2d8c01981bb8fa603fc3d9817317c61fc42ce88db0162227c0068a550c96237448782330caa062444e84a30375181e13187d280671f4c3d98793013a04f401981ad92822e1a019c28b0c9e17f44c7884b035a26ec01980bd113e286444641ad8c0e212c325864f0c3e2fac05980d3035a064c509889c97d7237411a4be98c36187446e8b79155128ee4f78a3b01bd26ee4dd828a97a72ebc3d9492f813e025c06a80c911ae08c449781ac806701e444e882710c20a2c325864d0c9e237430f89f110962f4c44d848d16f206d40198aa882f305e40034be7819a1dfa393c5fd0e4d2f96055800697c708ac324c17902e619222b1c8cd0ac52f860c087b8979b2f343d049c5847e1f6a2b1c563138901de03b80e097bf02fc3a64bad84c61ce2596c5070b6928063b78a3f04130f6c474415582aa082205fc0bf175a108e115869702fe1efa036cb5f00da1a5a19dc9ef0cae0b2a182c51111c2243c59640bf817e0cec36d412f94022cf4523838d16a204bc211830507ce240e4818370968b02945a24bdd86761b225edc33b0da92ed63dd8173176a08aa500ca010b1d2eae5d58aed04552f663d0817300da1b3a5ebc577047a080c26f8b9680f308f41318078817f228405f858c975f2ad4236cbaf045501e6236807893d727ac2e04bd58b26098c4e185a70a360ab25e6c9410fb1282646e890f046a27ac4f443b38766253a3d1c7bd049e1e8a16ec48b0556282416e40c186aa0d640604bcb814e001a5dec0a714d511b6236898296ff16743b289050b8111b631a86eb0c6e198c0c9848708da19525a3c08f12c9283e1688bc480f3098c28885c30de218ec03c46b58326283a2f3c1930ec913d60b78bbc8777237435a83b3816608d2081c1850d8502fe1d98bcd0fa61e4c405887f0ede22845bf80bf0af215ec451889b09ea2f2a05fc3bb10960ea444687930fa608f4131887f104e218408188a304a60f6c47489f30bce04fc09b86d70142237405f410387261f4c13183bb16fe21fc1d4888d06aa212c3c9823d09ea22745e288f511362e1c15587f10b3a0934142864b0c9a18f4466824706ce040c1b044f58776212c1d4888d047a098c0c984f511362d1c35344f5847a13d456887f089eb13d444f4bd3892e2562474c57904a623a44f94bd197562b8a1d9c3b311412f3e0bf86ce8583005c1604bcd814a2f225e5cbc511392f261158bc78db605fc3d94bc5892a28c25e1c79b1783204c11e87da977f061436d40bf846608d405f88d6977b0acc22b4bbb8f6a0aac3d44bb991ba260a3e0c26304ba1f025d9cbb3110d006e5b3801b06e92ede32f82de975b029c34b49978af6265a526c89111261b9610186e4851b2afc5d68287149a0a325dac0a50eed17ce2f98640964b2c9416f4a3586aa0aac51a89b48b77029c36d446d8ade) (ReplayFast.packedGroup 6 0x2e0c07480cf006619a401980cf05b622a43d58057049a18aa3d5c03315da18ae5bb877085b700cc067862b05b6015c12687aa85b70aac2bd8263006e0e6c0638033019e1684005835f04062b5c02b859d049a20041fb81c90b6e04cc26b828b11ce0b6c325816f0682237453b884090031e9c2f5c7cd0b6617ac2d847cd87e6141c2db462b8066002c3158057034a1eae5bb8774834b098c09e809d15d617e42fd85fd11ba233434d864f0eca28940d282828d072bac4c48a548c570aac13180370736002c101828515ae19343278b790cc20b8c16f829d0c5519a63ec868300ae0934334473b8a0e28f2341caed0cd32ddc3af40e9940203a2275c5b10b662df427583e3129103a606780e90c4b250439b45eb89e60f8c51540e9806603a411c868b0ea61ce403c87508473283c1d2893081d300cc067868b170600cc3a986f30e7e1d143a187390e9e2eb439d8271049a2ddc39940d9920e22d2067c033019e03642ea835506f628043ab887510761cb43ce800b008621541cd803705a21f741318907017a22d424d8a0f115a15ec24782ab15ea025c04f80e90472062423c40e98272050446b822f03f617ac07480d08bd7235c5f481b08bab14642c645d183f2155a273c14102a900f6325803c81b3033c01980d90d16139c021c3b50cb6010a261c6350dd627dc23a407b84c6164c2bc800b0dee1a2434086830ca61b643758285050e0dac4f989e90b7e099403d84c31701139e01987890b26162c25289bf0f2a1e441558acb14dd036606788f501b111be09c8924849323542ea86270492077c546445b83c219a206cc033019e2724067891901b106be26b836a8323194c2f18625156e2a8c2f480bb0321036606c80cf006614dc4df81ae82bf14e40af444d964a28a20d7c1af114e213444789070fa906be43b8bf3035e213c42187c910321c2c06441af889a0e5c1aa85930af2002c01b82ab15d206bc3908869105e1f5c05e845915ea139426e8097013e19ac3f388d5031605b40d886250ae906be2bc82ab006e0e5c1aa8593120e0b1c3e587c517620b7c4f7865d0cce197c487865316f217bc13281ae889b224442e87d10e2a208c06443c58bf6037a0afc0370c96197436b8ab714fe2afc17189f30fe6057a0d7cab70175050e05586c881b3033c48c80cf11ea033c01989c9165600cc4df868b00161d4439c874f0e861d2c163846e81a304e455340cf86be00cc2738143019e16e43e688ac819f050c005879d08b62cac3ee88bb0406033c145864b11ba243c02b859d12da17044de80b3080a14641c58896819f050c45d879d091a15ec005845b16561f74063820310ea20ec396835f026604e40a080d10c6618dc31c8635119a1a6c2ef86eb154a033c0b680570392167453a83d10bd2036c2e88359158a11341b440cf891a080c5528141027215ec49781b5035e033c06c818f11ae17a41ac883d0bd60f1441c40d1891a21d441d805712da21040688be915491bb6246839b05562c444cc861c8c57192c46e83411551116e0a18a010ead0cfe51c8a2d08ed09c62ce820300160a14325864d0ca2237431e890f0d3619bc52f876504d225b412282470b7e17040c58271078e023c19f84e10c550cfe4cd854902de0d0419f8a888287139c0a1879908b62fcc2bc846900161f641318bef0dda1eac26b8be114711eae131886d0e4a164c2d28b6300ad1bb6005826317de20cc43687250b2615e4454845909ca137402b8b630a72169c32583d3157e2adc53f8ab888b3098c2c98579001616941798b970dae1b7409c814103f62374487869d0be22aa42df86b9056605bc28d84c908b1116e3cc875300660ee441985930af211a40058b450b1e2994454847d10a20aac55e805704ba1f6422d84e509ba14e436b88f90eea20044e7800f000d14e62c988dd0c7a243c13482470b7e27a41e3866888b7164c2d282770dae1b7446e869d0eca069422d4143828614e4595800b17de29ba2a2c24502ca066a29cc593040614e4196833314f22f7c376847d091a19bc43285450f56135c47648e7969a2c423e6c93113222e442d441438b26050c3c5874504062f7c23e8491133a210a0a1c4e70a721f3439a41198b261b5c371890f0ca616fc4f48285050e145408c820702851f3601985930f9a2d143ca87850df215e453680010eb514e62738b2b17e6080c2c9857900160a14325864d0c9e237431e890f0db2187c2df88f915620dac2d3850b09ae137c29c83d314c21f5441588e697e7093c02b4a61892a298451c4b2b84ba015a12fc5931562098c2bc897504be0a1c2d38b43040e04e429640c984c6164c2bc800b13622afc1438ab7027203245dc86d706d6169c1ec8925098616fc59586f0819315e41e983570b4e1b5c46e8a9901a2032422a4bdf94f2240454248e797be015a273c4e70f3a22ec45a80790fb9139e2c984e70efe1e643cb82630caa1ba436c88f914dd139e2bc800b11ce21b441988b10fb2098c0c98bf30892015c3b289c30c660f641e9863f0db22af42c9824509ce0daa5f9c00b04c622c45f98bef032620cc43687250b2615e4454844300ae1d944e18b630c6623741ec83d30c7e2b143258abd0b260dac089867097e7064c131886d0e4a15e4005805716fe1d944e188dd07b6192c55e803d957e0a1c08c803c91cf164c0058bf30fae))) (q (ReplayFast.packedGroup 6 0x1f6a051c7a1179e2b62050ca170103020429b819b000200cc3aa877702a20fdc3dd80a308e1023e2ce85450ec9020604080010bb502061c0824d0b3a00043ed88370e521f04005820303ce0a1432588dd0c7a243c3b2896d048a091c2df818b011e132c04080a112c9020600083810b3a14dc3e0824d0016080c142864b0c7a09140df819b01021234138408181fe22ac3dd81810a0611940e881cd01021bd2138c7c107021674126800b04060a14325890f0b8210142df80010fb618f412284cb048e23744b6808f0eca062c32680791166079c43888370e521d54019827110a60edc1dd81c1112a189c1be86b111a90ac646e818f0465026615884e10131176e3cd8bab0ea90e3e120838e8acb15ec2b2453f8b0214fa03cc57d00f114b62c2852c834b15ec0d2438f891e0e3a1ddc581077516de2c38ac285bb15ec16e4565872a28d20f3c27303cd14fe1368b7e825f0e84097453d85421f9a023c12d008d05f60be871e89eb15ec27a452d89061ad218cc3ed063114561268b9880df15f4037450595a62f9a195c583065513c62c186a685832e4432d4261864a0b020f6c1ed033d097e2b983688337000406088be82cb04f404e80dc8183000445c800b01821f045f784c30346000441b872910e20e0412787db0c2e04e40a0825f11ba18f40cd876502ca25c212fc64b0dae097a0cdc59311ba18f4487896d048e25c44f485bf14ea02d450f41678caa110c13040c18986000427880c1176a1d52060c5930af2068c000800b04a60f6c47c88e90dae04fc09b88dd121e29e432a85bf0a2a1ca42ec85f70c2a1f6c1c0896d0eca03040cd816711f913c613180010fb5130e00088bf000222e4000879b04061f0455e800110e220dc2c9857900160a14325864d11ba18f436c88f915620dac4f9838107a61f6c08d823488e3043c02786d088b715e455b852d13e5081e12786e4808715e41ec84e50b4500060218b19000101de23087c70a0a13c400240018002081c03b88a6840f276c0214077800200cc021800b0b7226fc59a888f109a1a2c3a787d516c21c3a000c0330086000410388db00ed0fe61cd813d013a15944cb420793b62cd442740778066010c03b8206860b04f404e89ba80ef0e6c2bd80330086002c4ed89bf10d21c8441788b111220d543eb8263017a015c2ce896d15862904319863911ba18d4223840b119a180432586eb132e29d406d819900ee17a2103c9db0d161d42000c0010086081c46d8033137e15ec021800b00660c141fc835508862cd43e4847104c62b0a1fccb3510910c16021800b00660c141fc80bd0dee1a2431d896d00ad0fe61cd857b0fb22cc404e8a34860b1ec43e685b10b661b2427987e8840f00cc0008043137e081c3a08624840f00cc0218001166a081c26180330086120416383f904c6116c18286990a3316c4273c4d7126d130e345874288b71a2c3a943f997b21ce2103cbdd0e95076e1318593001606b4325864d11ba243c36c83f9046216fc3f983d908b506b6131859312ea0a1c0ed84e68003000446d8042834b0e6c155848b0fd6114c04b809f0fcd066609c81ac82c70e544cb40cb88fe144426f859306d6032c2ed8afd0dae081c0ff832d11c2243c50885bf0042058c13181988003010c0058001034a22ec02b825d17de1dd40e4cbe517c5069600080430016015c12e81a5115a2fbc3898be2834b015c12e859d0086002c019857b0232069445a84a3169e1f745c88519098626f20d2c57b00ae09742ce8043001600cc55e8bef019e1b5c37186dd121e194c33085bf050a0a1c29e853f034a2cd43b38b13062106961cd82ab17860354171411980ae167453386f10dd2194c36c8a55019e1ef4074c1730da9000602181a3001600cc02b859d04ba000445d872510da1d4c55e83b9169e22c43dc8173139e1dd454b83db0dae1b8c474890f0ca604fc09b826502aa0a12000c04300660694000874f114e0ee45a74001834a09742ce80430346002c019857b01d20ee45738b4f109e22d44348721105e2af426f836b00020462074c57b04ba167402181a3001600cc3ab86f30e7e1d140748751157a046453280010e850696021803314ce1ba436c81c9166a06920e4c8ad0e9e2a5c50941a594ce1ba436c859d008615ec07481a510aa2a5c55941a58b3a299c37486d90af603a434d893709be2f6a074c757019f2af43014043808603a406789390ef9010e2c680e90066033c0e48b770eb6069406380430f121e5400583a50f220aac1cd857b027a027441a867d0bc6037405e877e839303a401980cf00ae07241268b770eb5072601980cf01d20694005858d00ae09743cc80c70f2a15ec2d0835f07260ed43c482ab170a1a0c3ad83f7039216dc09984d7050e2abc3274683813a268c46788348c57195448589b4834b03a4500873481d300cc4e880e90066033c00581a505b716e41af84eb123227f416d884f17e22142275c93916ee1e9a16dc35f0b7227f402b868316ee1dd43728772834b03a406782db11a200cc067800b00ae06941268b771001069602b862b09d606945bb89410eb918ae29b8bcc85b700cc06782db0c56015c1268b770ecd18ae4288203109a1c2c40c8b8301d2002c3e4826312f6192c32788dd0c7a243c30f8aa500ae1674135876512da17044de8247031602d41e38a7c85b7) (q (ReplayFast.packedGroup 6 0xbc01981a3019e031c01e83a111920b4c0b6818d04ce227c24d876f0f6602b40328375003613b4362826103da0742133c243027a099c3e9416d87420b040b6828d053727543ba416d848604f40b687d904cf098c2c082871412192a01ec1a305a200f40c6889d06fa227a0c6cbd70fa500f601e8037075a06340b78267051b2f5c4ea875e84cf00dc1218775033a02b41f88133034f0de4130810e831b090c43d88910ee61f5c05683f104c602f41bc8b3f04c22e3201ec037048604f40b6819d031a05bc05d8827111a1c643e980bd10c200f20c6c82f031906763ec889304c602f41cc8b3e831b21ec390886911221f5c05e803c82df0eb43c3416d8aee137c5ca870c805f00cc12185770b26033c06384690afa0b4c464802f10321c2c3e4884904c602f454c863311ba18d436c864b0dd616943f98ab7157e29c44f4402f806600dc2c98483088615f42bb80b702da00bc0c687b10fa21db40b7838f02d61b8c2d286c90702135c027830313510636483875f015a1f4c1d6892082df00dc12187d104c606720b6c03709060a7414d88230f8a0e6422640b786660cc442e8b010f9500be017857d0b2605b448386ff016d05b609e857d04861f441318193050e192c46e8232805f04f401b824302da1f2c3e286ff005e1f420b6c2630cfe2364143403d827a090c2bb8593167e274c07082010bf61b6401e85a4816f0b1c1cc816d02de090c2bb813d031a16943f987e508a21394335829f034e235405b8382831b1b5c37188e10ca6292c27840bb8732223201ec7f30fca1394133402f858e0e6401b84830886090c09e89af03f6080401e83d707ba0a342fc861b005e03840d8818d01750a362be88e1121e11ac28b8a0504ce27a201ec13d073200dc12185770b2600f44f982af0dae1b8c47086530bc613c414680e1031a293a0ffc9db113905c60b980ee819f033c16480cf0233000443f40ef958e08aa068c87f0102227a067c0ef11b603bc067857d01960e942c78b4f110602040b840cf834600cc14080010e2221644448881110a164c2bb84df0f9e2bc41318abd070204640678b9705e61b5c0ff80d081df00cc2dc80ef051200cc077800110b2207c423888911021e3c16087cf04c60ea43c38883071e241c378887d13d210141c443a98f9e1e3c16083a510fa241c441837d893628c2144c8f5137e23da104c17f0d95067633f8bb90c3503be077813f810200042c087d881df2224440878f110a15dc26f824304061f3c13b87ec819716e45d48081174502fe1f08aa08153080c44887d10083164c131849512ea192c46e890f0b7e142c23b8189046500e62218a45130500ce01985b90502082409f88870fb602a42c080bf075e00e448b88be80730824019813f110e16e414087db0b0202fc1d7826301521cac0208b070b720a0405f83af01521cac3cd837307a22af42c988ab007215dc07785a70266217c21a86d70dc6243c32985bf0512142c0fc80cb1172256c2ad847d093e05c426b84431639032e2bb879b019622cc3dd819d02e61bba020c209006604fc44385b905021f6c2c080bf075e1cac0208b371155010609f828117820824019888701522af42dc87db0b0202fc1d78bd70aee164c2c0826310e21ca41b9892107a20f841f687770b4e288436b86e3098218f43298381157e296c5ea811316d500e6020803916cd04fe10488e5027d0c162bb8581050a2e5c32584e509ba14e209fc03304121f3c2dc82810b0204fa104c0330e921d544dc874c83c315dc2be80ca827f1a2c05f403d8aee120c22184570d3e169a019c0330b020c12019c001010222e4019803d045a22fa09bc5bf0b82146c17f84cb099210344b883550be5023e46e863d121e1d944b885bf03c2132c047851b0c321ae201ec38100021f6c3e0803d00021d543948871026e1ddc3dd8951139d04de12785930016020410488f9026e04fc36b86e311ba18f448786530eca25c42df897503b2285201ec381049e00043ed88710e521d5400587c106fa00f45da879a807b064c4c1853f11ba00f21bec593000221c439480810016094c10488f9026e04fc36b86e311ba243c329826512ea260c0aa436789ca114a182c0810b72294c3ed89df13ba1f641d4878681a3034446e863d0c2a023a0a8c3050eed020604087db0b0200cc3c6815082cb08fc5648164860b2874303822a810302042dc80010b02277c4ee877f09462bdc3e9419981b60662040c08100660b262c087d2810302040a885370b720b242c089df13ba1f6c57b84a10cd21f22164c0810486080c0a885a1018e0d7c00087db04c601e44598305112a0d9c3bb83f707022c542ce81330516192c32788dd121e17f430f87650b7e06241644367800201e445982630102090c101813d0516192c32788dd0bfa2bac42983a307650c1600087db04c60204121820302a21684063835f072e02f4182877707ee0e0458a896d0266237a164c50b0592214c4c78a7b13e10b26167847a84e30274246839b05562bac37685fb02da05bc466869b06ce1fac1ab844e834b1c7c3e3419b89be0e6c57283d90349054629b819b0b0216e44ef87db02a2276c3bf41518502020429b819b0b021f6c28285b913be1f7410187c10702093c3d082850c9a1b645bd894309ae0b243ea40a187aa162a040c0a1010216042dc89dd132a) (ReplayFast.packedGroup 6 0xdc51f828b0c9e187c0d980211136209c3b7824d01761f4a060c9bf007902ee121859d03ce080c01b89750c96193c32888dd0c7a187c337896d12e2091c5528aa314be2d1a01ec01b006600f41c080bb0f261e442bf800113721e3a05dc16f1232090c16d89b905a216e40d785a909d61b94441403d8f82006c0198381018224ac06081db007a1e4c48d8037048602ec51f81e10ede093459f80bd0fa507864a087b0807b076c3c981db017603041218037170600f40f0816b170e06d430d888d03ff159c3e941e186be03ba01ec037048628fc5c3803d0fa602f444641db93720302065c76d0ebe241c3b940c1818e076406083bd019504665d08118819716e4065878711ee0462065c0cb023107662dc8ba70002211a0d7c0cb00022212060c5b901820a24000878f10fa00dc1cc8b770f1e090c3b5813d049a2cfc05e87ce8183032c000878f10fa22140608b770ed5030610185150f9d01ee25987d88083236c442401b80361eec0d7807b0fb616041318033047e22fc0208abd0b26030444381d90c96237448789e90b7e10142858235046602cc0c4890916e1030645f80c1095223ba0ecc033050e228409e81da835f010400d87db0f361eec0ec888700f600cc131823f070206bc32589a31142076e3bb839d13a907662c08033117e2af44388729106e032406087e1116506be00d87db04c622fc2c0807b006608fc504839d114101ee00d87db04c600cc11f88bf00822af442988951142076403d88870f76159c3258287026604f43bb83f1015a11c203dc033117e20dc1318abd047e05ec2c087290af2030403d88b30ace26ac36b81ae83b300cc45f87db04c62af411f80bd073216043cd8037120e2cfc459813d0eee1eec0c087e1098603ba0afc0af0da1033e32a826502a9023e1e9835708a9010600d88a1003622ac45f8871106e00cc1c0825d0082023c443815f0fb616040c689bd112a0e7405b80ce831b093c12e85770b2618cc46e86350c7e1b6432586eb048e1fcc1b589f314aa27a41e383de82bf006c09cc9c50065023e0d1801b117e093c12e85770b26214c4388729106e00cc040839b05562bec57487db047e16040c681a7027205040af8b9712ea139426e864b124a243c132808e82bf1604040824f04ba164c0af808f0dae010c3f981550bae0764348840d0a7d069e127825d0aee164c179828709ca2fb20c6c581047e0e6c12782ab15d22bec040825d017a01ec0328a7f03b5057e0408593088612040aa826512161f8a032c3550aee164c325864d0c7a243c46685ef13d216fc49f840b012e027c12440418702097400d88ab117e214c4388729106e00cc3cd82430fb61604020888700ca0e7450480cf93aa192c52a877680cb006c42983810f3600cc3ed82430f7600dc44a8399017a2094368809314d501061278bd70b02123c121825d0aee0e6c15580c908b22ba427284dd02bd006e02088a30082006c0c680cf00ca22220c6c041019e22241d6801b00661e743ee818d0ed222ec03c8931116906363ee879d10aa0b4444b8907178a22d2067c5b9000226fc5cf40418036033c020818d095a25e436d419d815e1b6a0c6c18d0b1902ee05d884a831b0104067801b00660e840b7c2d10f262f14425888d0fa6241c44e40a981521e5c248884e8153121424387888083033c00d804100cb0eb45a84041819e006c0198381173a09741d6859300821dfc0ce879901521e5c24a81210c960192054c25d0caa1bc4329806594aa0192020cb9d049e09741d68593015212540b780410fb204843258a55053504862c0812080832e7410182850c9e194430f866f02da01043e4416d8406125401b8491031a2c42054cb9d049e09741d685b905a6277c0ce816d0fae22c410189750c9623744b689bd01660e34054416d973a093c103816c833b0eb448f416d85a62e743ec88510326241c29f816d149906360d9816b03120cfa020c581008105b62028a46819f033c43f82c90001033e00d80330702093c58c8b9d031a211c3c787cf019e22143b4823902d906362dc8001027e1da44ee416d90fa241c44140cf8406160427780411105006e067892d003502de48788dd0b3a27ac4b6401b8036215445680cf00660a0444b80b70f3a1f742d687c111460eb42c88b4f117622d416389b30c261aba05bc01b0066033c3ee88a310aa225c48388b5017a098c01b824307320eb40b788bb040600f4099813d0ef202b41f881a6807b1c9c070401b8036033c4dc889a80372af400d402d903a2bba00dc0cf125a006c0678033005a00f40ff8792807b00f414080cd075a15dc2c88b4f11621f5c26f82f3027a27543b9403d875a15dc3cb877f02de08fc37d82f3027a0192016c033007a212c0f0803301761e4c0198b5d0502033409e889f096622343e98263017a2cfc3d9802d12a900f60f083ad007a1e242c88850807b0eb40f0803d027a0eb405b8591053502de1d6806593aa1d6a01ec1e10502019406685910886120405b85b913ba15dc0ce88930fb220cc3928031006a0e6405e82c704c60bcc4be828709ca13740ca8197007901962218481016e16e44ee85770df21e143c8877f073202f4163823f04c60bcc4be8b3f050e139426e8195032e00c401a803d8c96191c204402f815e001a00dc0cf005e006c42787c917ae21440b7884a8037))))) (q (q (q (ReplayFast.packedGroup 6 0x18dc3d8863f0d36177c122867f037e05ac02881cd09ce223a08dc11b0af2023c000875f023a161c0aac381003f166400f411d82361db40eb876e8237044408d8168803f0e5c1aa837b017a08d452085b70c6618e419882a10c7e23343438245048e007c08e411b82aa15e404783810b32081c3bf86f90f0a1e2c3cc85670235081e1aa89db0b162c4c25686c30d9e1aac22185b682ab236c3c9853702ce236c04782c11392021c3c4870f0f2d046646d811902aa1e4a0b4c169025e075e4df811082d32d643c84155858205ba0a0c4f7094e155209bca2109da1eea088c111117d04761e3811d099a05a4207868f01b62a0a088c57902220d540478871106e1ca43ed83810b3226f42db863311ba18fc36c864b048a03042d38287050a29fc0eb84cd07b20504492411b8af2023c32586d7050a29fc1034111917e22841c081370fb60a0444a84150b9207dc13e8111025a046c1c9838a82371ddc39581490e5220dc43885990af2023c1248141023607e412984d70b4a1b5c46e863d048a075c3dd81551172080c3cd81750da1055639488710a6e0e140aa89831165046e2cc8579050a09dc325864d11ba18f436c82450182169c26383d9124a046c0ee823084a71054394883710e216642bc808f04a6169c10383d111722a541c28b7084a707e42cc86d70c7a09140df87bb12a20732124c5990af2023c143864b0c9a193c31e86d90bfa03042d285a7062e19c408d809701b908b6193843c842f0fd454e42078192030426c4105827a027408241e1849a0f2a0edc9bf1181023e000808f0fbe095c3fe41d992a6140422f41af8fe2095c3e941958f1a2282047c195011d06b62c684b70779069e5be85b1099e28820cac2550b960e0412b87d314a206520cbc35706c906565be85b1099e28f2047c08f0702095c3ee413f90ba04fa0c8c2c70d0a2ec42fa87d509ee06362528b0282df0e9436f41678fb2236c3bf40cf95aa1eea047c38104ae023c00087de811f0e0412b825b04b209543ed83810fa6258c2e685cb14a2101420c850b0b32093c2bc8b9d0f961f1437f87d106aa0e5c4e0875f02ce1dfc3d0816f0fb2080c0c681e309ae138c26d84df0faa06044c88a390f921f5c01b832b011e033c344418d8efe11f424889c70f9105be38085290a42083c0388a3d009a13fc475416791b62c642c589db0fb21f5425b87d7136e1f2436b86470655033e04f8190811f033c04789248197032c3b3413f90461c544924139847e2e743ed413792c62252097cb5b0f25046644a88db0f21033e5478989156d03062bc80c081930f6418940c18b2e1c6a040c00b0a7a115c414845280f30c9415f40439636118200dc3e3153d002e1e98aba80030004005804300360fbc4504065846608d40cb819512fd006e00088a10086006c00083ab0e5600b2021c00b0002221c0408033917208b4450400b80022284005800100360eac01982b70f7606045394033800222fc45585770036002c1d585930066010c3dd87db04c601e43cd89d50eee04f412982f3050e135c5c4864b069612d410b890f0ab2142c032407980021f6c2c082630086006c00583ab06be22fc438883700660e040c689bd046a260c44a80b3129e22ca032c5b90b7e170c2be8a5d080a27fc4594043800204e2005c001110e002c00d80811172129c47787ba801700044508001110e020445c801b069622ac45f803300160e8c3e087db047e2fbc3bb80430f361eec0b983810ba6019445982cf0e0a25dc5104065849e00043cd808111721eec10b801b096a00cc11f8bef0b0215e42c98871106e110c032864b0c9a255c46e863d0db22b141e983d904d6167a032c24f006608fc2c9800110e21ca44ba828714fe050406781550de2075c3228244808700cc00087db047e2fbc2c085790102164c4388729106e0e041278b630192010c4f987f3060a0f4c0fd820108de069a005c001117e16e40008a5d001600cc3ed8263112a02f404088710e5201940d18381049e25b452088dd0816192c0d6406580021f6c131879b0702093c2dc800114ba002c0198bef112a0d542bc859310e21ca441b80790c96193448786d90bde27a4021836b0fe6101c33580650566112c56288d480f316e40008a5d001622541aa80330b2621c43948837156e2afc53f8119088601e41e983d90182249208cc5b90002297400585790102164c4388729106e00cc55b8abf14fe17c434a86b90232010c3f9845a82331b5c487813681831fcc28b82ac80f315e447e40018036000459e807900360ec4573800080f303044e8801a80eb01d4083400180360e9c00d800107621632000c0c10b72277400087cf003627240d7801b076a00043c780790c42220a060c5b9023102ee2c989b6807b11fc0b3401b807a228400d878d007b02ec01e801b0b7226e409780c081a30db42d940c1807a02ec3e08033070226e414080cd111a1f4c2b3864b13462d7205dc03d163200f405d88db10fe0204000857d13b622c205dc03d0f8216e44df89db03b223dc000887d1102220c1c0859d0c56010201ec03d0176006c0608033018e26fc46482d3092a25643d940c18176246401e89bf027e21fa05dc0bb007a26fc3c940bb807a24b406080bb003621fc29b80010b022f3205dc033007a1f0400d80c107022e0c068884b113e0e841fd82430406) (ReplayFast.packedGroup 6 0x1dec5bb88c3003e0e02019c0011392215c01b839b058220fc3988879011e0e9457b87690f0e11f445788b705560e3c0c986670d461abc3df82e3126e14b419e84d70a16156c0fc820f045e105c590403197d6192a00dc139003600c40648050806302a400d803300a2034c50d89db0061034e0548169006502a6028801b015203262f687d301922232054c01b113a02a400d8051027a023c08281110fa61e4c44f8b87090e064c14180f90c96034c46e8a98822302a400d80510232023c09e809d022100c642587930062227a082c0a9003600cc028809d027a023c59e88050b1604141ea81199446106c089c5b116fa15b2088c105114502a600d80a900a204444a0801b0bda01443d0894101921ec2088c5ed013a04f404781110bda228c0c6888c8153006c05480b592821eca054c0a9003600cc50c880500a2227442580b5013a209c43088a30fa6226c3c983db05560e3c33e8362816b00cc25280a91432006c40280b500a1044608287dc816b0274451879307b62bac2fd87b3119a264c50340a991b600ca00dc033012a006a01ac09d0af2290a018c13d011e044a00dc01b0066014401889db14ca08e401a80b501921f1437f87cb0f921dfc3ec80a90fa9032604780c8816b1c5442e8823112621243c8888f015315ec1384035882a05bc0eb8af68063006c0d3803300a2027409e808f006a0fa401883b513222b9c05481110efe1f643ea82030af60a0c05a864c8153023c3e8889311221e4410182830c96237408d4031834e006c01a83e900a204f40478031015204443e4877f0fb2044e10181ba82230d5404e813d017a2c7c2028a2281531f44449884911221e440548193040600dc07c40318066069c00d803507d2014404e81a3163200c40b287d702ce1f2429d87d480630fa4028809d027a023c3e8885d10462124448888f055616cc1e883630ce600c433e4035882a14c44b1401b834e00cc0288281006a04441f48199139214dc04e811902ca059c3e48aeb006e17ec08988cd1582058c51e801b0fa9059604780bd02c904660b68118834f00cc028809d027a023c2c5810507a905b604787d1112221245758631130504161ed828702da158c3264033938a00cc45040fb87220ba4169403380a200cc04787db112a0e5c064c0bd0b0e059205ac8cd165e27ea019c051006602d420a85c9130e069a05ac13d011e1f6c4388837117e0f6c143816d0c9619342b485950b2e166446e860d0db208d408280c9017202d430480fa8223258c20a85c903ee0e140aa827d022204b45b8419989f616ba018c8dd0bc600c2019c033033106ee141898915d5066645f8051027a023c1c0859902d906461a38525093e2dcc2e78555011208b2018c03101c506361aa80bd0d7d05b6289828680a3014412180c702da035c537416d80a2090c0a84149880a2902028c1490ede05240284155824a09f2028c0510b6616c45be83eb0ad905260288b77023f17ac3ae411d883a1732088c34b082a269201ac2c1010d00c601a803100c90356258858a80a301443bc811101aa228a08dc08f130503e6587828281ab1f7441d88750e5a023c5aa879d018222ec10187fb0196225c4228397017a273452089bd0266101431986370c7223342ef860101b221544e383b513221884567847d115a22d41e8857b135203544fd40d98406023c01b8491045e2a8c06f818f0331032e3ce87dd15ee10540b782c5023a22b40ea81d7116903063ce87dd0baa0b044e4808701b22152028c11b0222023c028837b01821d7c3b780cb0eea272c18540cb8582272404380ca8183014408880c102921f4a060c0510236068c0008111011e03e40a487d90616192c32686470db2030458289b7040e1f52060c0c901821f2c3e285791686175c348839706aa0dec1f487d7160a26dc3ea89910f920b1c1958383023e103a0a4c08f0002015c00fc5870af2007a07cc39706f60a0416089c9010e0fa407c87c9006e044c38085c90b9a148429488cb029201c410b8129147a0f941e741138582021c3eb82c706f60fa4202841316521a140c88bb10bea28f43ea84e9031903e62bc808f00020552028c11b0af20444028876d0ede1d7c0d1816f058204743ba877104060e0426f827680a3046c0888051111a03e43e981a30af2023c4138861113e2e1c089828508d2193432786510db2187c330866f16860324060866b0cb20b340dd839b02d906ee50d884a82db00dc248816d03760b7a089c1a3170e22744d8828481f328641c0884b02d2023c2cc87d30e322184413857911e222744e1823113060f4c1ec820103f618cc46e863f0db2192c08980f90b4a24942628ac4846312240c98037011e269a0b4c787093614941c389e480a3046c0d18111011e01440b487d11126080c142864b0c9a237436c80570b3226dc4c1888f1122081e4c8823882d3044408d8169070107564c18911144d05a60d1816f023a16640158af708fa10541d28579011e00040b48203050a192c326865111ba1b643378b43019203042d389b7150a0f443ea882b141a10e4180813302920cf44c186b703aa14742a34169834605bc08e8af7082a0e942bc87d902d2075e23985c882d3068c25c88b105ce2e4c4e1411d932208e41694051811e0d7c16089c902de021c42487d1112200dc24480570b3226a44c181f90c66)) (q (ReplayFast.packedGroup 6 0x61c04d8293038e03f2014c72b00060a2c1dc86d300be01a403383ad005224d2145c58d0e550a262348a2e804f2d5c013428790de009a07dc46901f5048609080268507283c013428188d221ca139c8f5004d09c64b3802684df11a4511426788d20b52132ca1b004d098e519802684bb276c0134087810e009a12dca31004d0966556802684a724c4013424d859e009a124c527004d08fe2978026847714ac01342398a3e009a11ac495004d08c624f8026845f1264013422d8946009a10bc4690975081e25080268403125c01341ff893a009a0fdc47b004d078623b802683bf11e401341dd88ea009a0edc525004d075e234853483ab11a416941bb8926009a0d7c49b004d06b623484bc834f2454013402b8e561c0401581a3120e2f143914029803600a4384419989d215520c6c31f06a5029e0c082bc806308142a44027916606343fa81a7116a1664053880f049e066400088b711661f5c12b8751006208fc3db889d075a009c44889bd017a18cc31c88dd0c7e18043258245061606fc4588b41109e21ec01b80e101be04cc049835d0632253429084ed09a9069e0ea87b68333220c45980a7101e006c3a8818d8d1622720bdc273056105862ce892680d7018c0358160812303d4048413582762db2081c0b9026a0372053c17b114e040c053889c8207040c0cc40a782f62fe445380a7018e069c12a87d7110602740c68797048222cc4c88adf035a213c05e803701be17e446e87f8834b0694115418d82f6229c58c88b282f71edc0c68883116605ec0ea88b507b6069c0d7857b014e09543eb8869105e1c8c44e89bf03762b7c1f488b7017a0d5401a86730cee1fd446e863d0c8e1b74128823b0dce087412285ab080e111c22281dd038213942ee41d5913a1f342d985b107c613cc4a641bb84f2216c10c418d831a06660cc822a835f16643fa40a78ea21edc0c680a6834f1edc1498723034e216c44e41ad872e2b7a0d3c20d0521066605786c283231a740ba40a78456029c361418d82fe1b0a0bdcadb14d61b0a0bbc24711f61692018c7970ea2035c01841758aee137c245845282e3122c06a881282570f34095416f91ca1a2c43f40eb81d60b0a072c0e5122505b615c82a282d31ab431940b784da02da0b3c59d0c5d04662218193023105961ed85a30dc202742f08362827b110c155857b091e1d1c33f40d59022236c06a858d027a0e94405413d827a200c3c1880f020a1cf440489070f8504f647a8810823f13cc596411b84d60c2208cc3ff0ae9035606a881082270414066873c8223049407e40cd819a2b4c3c14105820a1e94115817f0d99041605386cc81f30d3c2ae40e9920e21f2069c0011116006c3ac40d184de09140ef85be819705ec25481bc804f0e7420a838b004e258c2e488cb025a07dc038404189ee157a018c01b0196023c018878f16fa16c42d984f307ce29a2018c031011e032c02081730b1a034411540418036010429b89db16fa16c42d984f301a6295a020c01b0081023e06c8793006226e404740d98062023c06c89b911450366018808f0196006c4dc8171147e2af42c6801b020a06bc0ff8922811f006c444878f0062006c46d8885157a0e0404787ce817f137c440408f8b32006c12b808f10fa26f431986d9136e2c64440408f86f6006c2c689bf020900ce28389ac8063006c44380cb006227844a340318f36032c019801b117e2af43ed8895017a161c07c813d130a00c414340338f36032c45f87db00362af405f80d911562e242bb808f027a228400d8033082a2d24074408f811e0e040fc827681b3006c55e817301f204f4450837b0036221c01980d9082a2d2408882d3093205dc0744111895e252a07cc17301de1dda05fc0bf1141023e0b98777011e1b4205fc37b110e036405f80f905a5041643f83a1111903e6292872b082a2d2c5608191144102fe20a8605158202fa06cc88701b22252074c2870c96193446e86d916f608d2065c0cb0f7503661ce86de8197032c4dc87b28197006c3d74033910e02cc05e8895073a24f200dc0010066006c3fe824f03c2230a054c0ab0d2d00ce09c8032811f02a404785ca8153013c5b78174811f013c0ba81f1039500ce0658033003616c426b85b316fa02a404783810f4e09344a0893909e6047c3ad87750ee228ac51f8203091a0f2414585430b91034e1e48a22815300cc054801b06be031c06580d3070209342c588010359034e00d85b116fa0e043d3824d128213cc4ed8a2b0836288a065c0330b660fac5bb811281530654019c0a9117e00cc45d872d107621d400d808f0fba1e8c1c0824d01d21e740658897108a0e5c05e89bd148218dc31c84050bbe198c30080d310aa228c4c88a65115a22d4548852c81a700dc06c80e08197023c06588a281930aac57a4033806602a445140c18a1614b2019c01b006602a406088be81532af400d403391b62af445f401b8272006c00080331149014638b877a8067006c0008033117a02a43cf80511132023c185864b0fbe023c2b340a9803600040288899006622f446080a911862ddc58c8b3513b61dec457885706b622da054c01b0002014444c87df0036023c000801f0ff9014600d800103b500ce000801b1182000400d88a50002006c3ef808f13920a2442b88db0f3e00cc44c80bd120e22dc11c88af07f2) (q (ReplayFast.packedGroup 6 0xbe402d805900aa163404a825310ba160c090833e825f0e9c42e858b08fa12c4255820710da21942c1812e8243048443a834510b215e4197832d034a0aac2b58583149209cc26f886c832f0d1442c825d1632065a07dc09501f60caa1a3c2c7046a093400182f0868b21c41a1c23d0b190cce100896a825f048443a8333065e0cb40974067849a019a090c12110e20cc6129858c824321c442e812106571d1416ec19d0b19048616e858305fa0bec17c805b00b201542c68393036608f4421885901f604843c58b190e390696198832f065a069216ec8710656210c17e82fb05f2016c02c80550b660f4412e85b10f16135c12d885904e621b4248809505ba0cfe0d3871c85bb15ec155832f065a0b742b98a48865721c4192c2070b150c7e03880fd04921572040c577010100a62c0802880cb161403241198b0a04620bbc59902ed03462ce80d082f716040bd40d9827203620b3c58102cd05862c0816082830d140a04027887e009a18cc43d004d0c5e21d8026862710e4013430d8882009a0acc159004d05760ae80268297052c013414d829a009a185c411004d0c261f28026860b0f8c013430387c2009a179c433004d056e0ad802685d310bc01342e7873a009a172c3a3004d0b861db802685b710b401342d9886a009a16ac437004d0b4e1a48026859f0d4401342cd8862009a164c34d004d0b1e1a58026858710ac01342c18852009a15fc417004d0af620c80268573104c01342b3882a009a156c347004d0a861f6802685030fd4013426f87e6009a133c343004d09961f8802684b70fbc0134253874a009a11ec3ad004d055e0ab8026846b0eac013422d849a077a0d9c3b5004d06961aa89e2833b0ee4013419782422192097c4df08861a92090c333065e0cb4221848105562c9a07dc331065e0cb401b848905c2197432388e106fe15cc197833308d502e61368120816b19e42b788d302e9026e15583690ae605d2013c0271141011e0dd828680730aac3634027804e0acc3a6402b847a0c2a013c0391136009c11a804704a602d40d1802b01360694172825a805700e454340278072226c05a804710fe006c405802710c21f4c471819301f6227c243858d0b1604bc1c984ab00ae212c0158bbf054100ae01b82410af20f6c04e8251005624740fc80b90366186c30e862311ba233436c860104d20d8c0cb85ab15360aa426d8a8081f700e448c889a80d7090456883808073011c43f801b101602d407d80270072031c3d9819d0ede0f6c5e3822b0fa61b6c0c98013083e227c57c821b00d61e020cec0ff175d04d612085e68073009c023887f0036202c452812f0b1a0e4c05a80fb090615e438c882710c204d412a87d311c6090401c898306aa0d64319888d119a1a6c5bc83a710960aac49b84e5010104d614882930f66083405f85cc81f7009c07d812f8b320e0207dc027025e137c07d8bd2825f09cc44f40fb808e21fc05a802707b615e408d85a3111a1b7413286770d3a212c4028af2816b1e4c05a889b095a2c2c0be86da816b1e4c05a8047162e03ea08dc57907b625bc01a40fb914a21fc01385791096236c097889e816b1e4c023887f00361bf440540478db606740234091845605ac4d0404794d61eca013c8a3016a2284048880b0002228c45285b316fa16c42b683e70792282c43f826f0b9207dc00d825d0e9a009c2dd822b008e09f2048c2b31142163445080fb012212ac2c5409191420af415c874d057e03ec58b8793074e22343b7887f013a0e4c1e8882710c2226c2bd89fb0ce619f433c85e311a608b423e82070502110c27a80570fa6237405e8241012204d408d422d8b16228207dc2b90ede1d3415f887f013a0e4c15e83d11142228c425858b01f612b4116889b05560d8c33c88d30a3104f626b85b081f72284451874d057e0ef42c5847d109621fc1c982bd07a20ae43b7882710c21e4c09e80570fa616c45be80b109ae0ff400483c9055a226c0d3826712be03ea156c241006e02742bd82ab06c61584339867d0cf223742f188d304d22a4c156413d806e0af415c872f10fe2284451822b0fa605ac12085b116fa1b6c22e817f1136142409e8272857f0af41b68bc8857b16cc45142b981fe2f4a159c7b30b7611b2158c1db0b9104760c3811d00e10ab607180df027625fa151c341103504be155848b09be1c6441388610b260b5c402812f08a60a8c2b986dd15ca19dc1e9819a825f0b5c402859309be0aac0b286a10cca1dbc16b88050556122c097803705c60d043b7812f0d32237441388610fa6160412080570052002442042a38aee137c2d183db133605ac150cab5045505b6163858313de109c49b4003800605b2016c00300590a7e001886a8537000c16c428d8006143a10cc00304310a2e00188668467000c151420f80060c32044c0030111061e0018862824f000c10740fd8006171205fc003024d01c60018070813708d42314069817e2212033c39f0711017e368801b0d9626e436d40298b3a09b415288dd121e1d944b68983137a062405981fb0d920e4428584050b8d000e00180290db500ae1208299052204cc12a898f0c6208ca014c72b0e0201a4033805f00060a2c1c983a5075a0ed41dc86c9126a0c4436980bd00360d5436680290d2600ac01b82410d560aac2bd8af501260274360822b02ae) (ReplayFast.packedGroup 6 0x2c243ab420384320a5c4c08299042a0a4c145813101d60cc4106819f04aa015c1e8857905e61664128875913e61b5c487865501db0c9410140eb833a03b407582ef004d0bce2bc833107a2027412087d113f619dc36e82f504320bca17ac3d1011e0bce3ef805704a227ca164c26d12e1090e2ce826d0bce24142e341918556164c26f8ae50b4615cc0c886dc82eb123c1cd82ab119a1a6c5bc8174842300dc247839b05560844171865f119a1a6c5bc824282eb090c1b0400b85560d54466869b02c60d840058175013e025c1ec832e8563086c04842a3806e122c1cd86b305460b8a14dc6eb0dba160413689e90b4610141e88316816b0e541aa82ab06c202d4572429785260a64501812d03d201c2146c2e7071102de17380b68173167405c428586821522141c161078603ba0b9c34f062e0c3415e817284ef0b9c1b9424d846a0d320c3c1870bc9090e2b98359035f0d9c02a416d82ae0a62074c5bd0b7e09d4206409585260a440a680fc81231eec07481a70f7620b411e87af04a61ec41c9809501d2090c3be824d064a1ea401b87b51776123c2bd809081d303a43de85b10f42135c3dd882d047a1ebc0d987a904a61ec41c9824d017a241c0b6877d16321ed2074c82d0f76093412981b30f621ea407481a7035e1df448387a0835f1eec58c80e98f76094c3d8823d0f5e06cc3d4839301d209343da84df035e1df43d080bd02da09720d7c0e90f6a1eec0d987a9091608f43d78bbb0af2094c3d88393012a093401b80918f420d5412080bd15ea024c04e875d02ae0a640fc809081d303a456e87ba81d31ee43dd80e90efa12cc0d7425983460dec16b8907050503a63dc81af01d21e820d7c58b0f7503a612687bb035e12c448387a8812b093406387bb012a0d0c3d7406f8326137c246859300de107c47086a907a21aec37580e8849b1eec16e8736848709743dd42098c0e057c1154207869e0a5a101c2d103f505de22184810ae105664498899146e1fba0a5c159029601c20b9c2c900e105562e485cd03ee055209ec31f063103d62c9859d0ff503be135826d02c2059c4de840d0a1a0bf4348406d84361e040e581ef05210146028888b16be243434b405180a20e4c2c688c080a301444578b19118101460d1805105562304494858a80a301b446180510cf2234c0d185b109ae23042c5825d126e24a2036c7170ef601b43ac8afb0ff90146036875901de027402840ef81de230c1b183db00a103be03687590e2e1dec04e8b2f06c503a62888a630a82101419e831281c70ae415840dd92d2240451b400980121eba06bc2910526053414f40098012221a060c18104b102fe33180c10ab501a612c87ad08c900260b7800909ae037418d8ac7017e2224034818108ca006405840bf827a0022047c14d02ba0a2c0c382908013023c0048807017e1e3c1218356817f00044458887068a035a004c009017e1e3c0b989d9042a036414c40bf86361d2412087ce811f221c3f6808f11160004403816f110a0c6c3a480bf042a1e3c3e78ad10b1616341038393108e00dc06e8093104a02f417a40dd841208aa05fc08f11160004403800905220a6410480d881770bcc2c6408f910e00243f685b11112023c403816f0432162c442847d05361e3c3e780bb171e02fc1ad8290817f16640fc820d017e022414685cf0ed6142c12881e2811f00242d888890f9e037444280e3011e0d5a071c8870fda080c05d8b8f04ed03763f687cf04ae002444385b11112093c2cc88db0f1e03742d28919171d037636b86e311ba194c4c18285035e076c2e840d983a6073403f81250499002600488890a0e13cc52b80d1860a16ca004c88700121f3c05d8b190f1d02ee05d831b0e9102ee0d380e90b1900263f6859911022e3c1a8888501b2201c443831b0e921b2c004817f01de08ac3e7876b012616342c58251072611f405d888b053608643c7813301a217ec36c89b681a3090406e80e3017a00dc43e83a7108d02ee3f682510b321c4440f80bb04da160436b86dd02ee18f4487869d01ea0914068865502ce0974286878f152625921adc15d030d0c6e5de86ca81b30c6c5c787ed049e16641a888850b4a1b8c32985a10f9e095c015878f01b20d5e1a2874886a305bc4434127824e156a1a7c14d02ba01c218dc001111503a60d9825301d105be2c584b1108e12cc3c7827302de1d243e7890705eb0cc443e40e981d2211a126c1ef00e104be0d9825305a10166182826f025d004616381ff05ca093418f8059061a0bd418d8010863f05740a6831e869b0c0c462434783fe0d1a0ccc23903310d2e0ae822305290d26279873a868b0b74443433f86aa0e541b2408184822b4202ac0550101019602a8064833701540cd432f80aa14f2196c05515510cae02a89248603015418042fd80aa175a17dc0550d190be602a85f080bb015402e42f180aa17620d2c05512fd065e156830c827f17d4321412f800216d207dc0ab01f61b32090cad10f8503ee052801b1515025639b801b0f49015602a887080b70b240ae802680b3093417282f080ab02540978843034a065c3c582fd05f60be402d805900aa048419f81a5025e210c17e82fb05f2016c02c80550b1a03ec129813e8243162c23e812f10860bf417d82f900b6016402a8121066204fa0d2c58b08fa04bc42182fd05f6)))) (q (q (ReplayFast.packedGroup 6 0x974288838102ce056c3788145007a037431d807d055e0192037c0d30042205c02c881500da200c08985810aee035438387ff01320d0c2c680090726094c05a880907b2002c1c086330dd20a0a036c0d5162e06cc192806f0f050086069806d102e00840d3838101aa2c643c18113024101b60368ae3045602ec355406d80da01ee0d9858c80db0cc402880ab00f6223c3ca884d05ba0d0c036858c80f702ac02883310252069c5708381036a0d0c2c68087033a01ec01c87430f9202043c4407b8e961e4404087d080730e4c004805101a60d5401c809900b203ec40a876313820e0201cc3930012024c028806d007201ec0558a6d0eb61e540e3877f034e1e7437b88ff006902ae32480d7031e0a641a789d703e606da03dc0090126058c33986790c8e23844698177038e09740c780ab0dee159403d41c7823a16cc182826f14d105de004857b02ee09cc12e808714da1d6c3ce83db032105de00481630cf2234c2b2893702ee021c26b816b01eb0ac40a580d9012900e602881110e6a03d412e8b1900721d3a036c009012601b40888757161a15e439983db067e19dc36e8a97070101b61c98009012600dc114858b0702167406480a30d9e0064009806d0fb207343ea81cf07aa16cc2d88305038d073e26f811a839b04a423287dd09ae046a064c241017a2092028c0510f3e215c1a1858d0662222c1c9819d11321d642118093006e0d543ef8259048202f4457857b0191034e1a1858d033a034a05ac57901aa1f0c12981b31012200c05a8259004101662d9811d00b1072e15582a28393093c5b2411f86460c9c1b84091823e0242047c08f0121071e1a48090824f049c048418383060242036c06d0121036606c809083872ef404840338066024203bc077012106d633d809083630a2c04841ab92760242026c04d0121012e02580908353070c048404f809e02420c7c2150121061e0e88090830b073c0484181839a02420bfc1d3012102862768090810f22ec003c8b9110a001c05088110036021a050c7d90af200bc3cc858d06620e4c0ce81b311261d4c4288355017a090401b825911520aac57a809d0eea055c012c2190121001e3ec88b9004a22140038753070200bc3cc82410662224c05e88bd12da18cc46680350eea055c0b6829303d2280c0508224800f02445de8006812f025c4f34179959a16aa017c02f1171021e16e8752805f00bc3a98bcb17c500be0178b19115100be04386730c8e00bc12e8331162e224c42886f70fb1021e01781c90eea02741988b171126058c428402f810e00bc0bc822a82e7072c048416f8b3619b20adc25712c1047e2d885b3060a047a0acc15b02972be4048405d80ba082a094c939012104462d98111023b2784048411789fa0242088c30504de2e92086c4d715c21192073c1850402262a053c0a70121037e27c809081b702f406d833a8183036c32b409f817a0e5c06f408782de2212012c8bd00020352010c8af0002203200bc01708fa162a00bc0211182064c23e81a9004a22ac24688b9091e214c1c0826d01220004409821b0b0206244a886d1045a077c0f08bbd112a0b1412487550f02011c0098017110e08d41ba404786aa02f44de8397104100ae11c8a20804b009445c849110a611f4048818108c60aec368402588fa03ba010c47d032606240d18087008e078411d809f117212444298021110e08d41268333056e288418e832705ee0684073830c8043027c0108087032611f40c481e1047608fc02388b90922214c06088bf00361d540a58abd004a00ac510402585c2052c15a8267004a0bda015c01b0eaa0b8415c8b49062e00ac18483810c9a2aac3bb40c183b2288412682b9060a221c00d875502960b8418b40218042027e0c9847d031204340ef4073800a0a92010c08700422f443aa4025804e0af401240218312021c2248193008e22e424883350b0e214c409883708fa078411f823b03be0b140d581a90316063c01081a3017a0d3c0888887072e28ec4f7809f012e1a2446a811705e201cc08e818715aa0302088c333046a09340b983271441021e0c9847d031204442468087050e22e2088c0871155041600d874e810f11f40c98105010e04360978588820b064c1928b8281df23bc04840ed836206d40c481f903f6296414840eb8b662df42d88305133e13cc3d840bb82fe0242055c4f116a605da02bc0910b420004401829905260a2c0948057021a0c42054c20d01210266082873c80af02ec1a180eb00120a6410a820d033e0a4c145812904aa015c10c8af907a20cc44ee8111013229b412080a101da02a4055820f054a2b4429981fa81db08ac0e3810881432f94535800681330f444638533013222ec3ba87991126090441880348133015c04c875b0ef6090407640998142015c12885990af2027454b86d70dba237431e890f14ee19dc34e824713f603dc44c879102b209040d3832501de223c5c1809882231f7405187d1160a094404e833681d70a4c14c828b0262085410c8981052e03ac39c829305320a2c09882150432260414b80eb04060c241408b0d02222e94027820e8407086414b898105320854149828b026203ac57c87530eb20cc402b8735041a067c46387330a66080c076cad101d9080e004829305320a2c09882150432260414b8af901fe231c29980eb0406) (q (ReplayFast.packedGroup 6 0x2be0b3819c814302640468372812b098407d408986de07f202fc11100f9008e088828c800b04a400c80050156008c03940058792001403e402380be006445f80cd000a008c05780890012078c2bc879b0fb604a426b83d1079207040cc85930129024616181df069d02260578009058e001404884a70aba088c07e808900e204c401382e5024a074a048c3d109ae00140f18097015e00645d9802300be056415881cd03ca05d445f859302261f6c1c0813504a205a2039c15900e602bc004407381be056c01184d707a2006408988ab10a624dc15586a10bc20d8c04e8136804702841938019144202bc00480eb016a06ec02f815902b60f4400c80cd046211f41e481c100e622fc0488023053a0b14089879b1156214c1c8809d02ae00dc05983c482b7006419c81128123006445f88370e52044c3cd88ab10a6055c1558037176d01ce02f815900e602bc0e7800880e702d41188005064e056c0e4809100e607ea0adc0b50aa602bc193805f061e10040f240eb800a0b1c0ff80ea829700640ad40b5800a02d4075c2b10ab902d616c814a815f02841938303016902561c0825101d5001608284cf064e02540e680050606002400c80af0225025600c81f702da025405540cd83ae152c2a681db0c9206e40fa8019020a073406641d7820a076c00c80cd0442052c1a782d90aba075c0f980d683cb020414c407182ee05d403841e3896a0b1c49940cd819a1d520e6c34f029506f604881cc808b15740de82cf0089077e0b68198800b00142da41db820a006408981d98f36053e12087da824b017c1af812501fa0a640a781ce83af12d45f189d70355049604a81250295074e040814a839f135c00c88bf070209440e74137864e00640e0813683a3018c03081b70695073e45f88950226164c09c415b906e1ca445588530f36056c08941cd80e607720e4c167033a067e0ba819e81bb084c06e40f983fe03e20e3c2e702220e2a026c04d021504b620280b304e1047e08f8902822b0e6c01b8115131d04260c6807d03f6044416840ff825a0e2a029c0ff00a501b6084806c8217042c03641c3850201b20e0c30900d9051e0a3806c809b0134036404f809e01b20a9c15300d90296052806c836f16e413f41b58b72075a0d9c5b9084901f62e4807c834f173403e419d8b9601f20ccc5cf00f9064615e807c831b08ec03e417784f601f20bac27900f905c611f807c82db14a403e416783b601f2010c47f0041036e2c380da82cb166414d4163803618420adc57b0421055e2bb817480170e5400540b78b0202da074c58101d1026e2bc809a82ab15e40b241458afa090a0a1c57b0321011e2c3804682730e5c2104011868e0042087c649021d04be0dd819881b3022406c412980322e6a091c01915fd033609c80cc820b0064082408381060632066c0cd1025048600c8852822f0ae403e411380321d52088c2b300f9043e0c7817281c701f445c80e31735043645c806100fa0b3c093855f042e076a082c1c30da103ee087806c81830b2c22380c081db0b94185802681d716ac4b985e681770064429848f1155003605d8be3001a004c072c1ab031e26340b9408f848a091c0e080f7011d0376124855681ab00642af855b042e0922062c12301ca09dc06240d3869e0b6429140b580322882058c019102502be00d8812801f003c4fc40ad803202ae0008812813302b4036409780321e6a048c0e300f9023e1808628811b0994036408182ae01b203ec019118101be128862c80db00643bb406585f21a5202fc1170b61015634d88cd16f2025c02a4059861a0c6407e82bf077d015e186831906160efa020c2ad0081014647f86e6807b00bc3cc402989522da2012c025005100160028028807315dc22b402980be1b4a012c0af017608aa010c6d90d3615dc22184df166616641288b390b55006601283430b1a00240ce801901761b4c00d86cc803316340ce83430012009400c81110036024200cc021045616340ce8343004a002407d80b10026015c0068019070200f40d9858b005216640e480390b9a172402888cb118e07140b98551044e0a2412e403988fa002416d82bd04fa01c42e5808d0a1607e42a8808700b2137c086803880b315e40f1405780ae172c0f581f102e5015e0f781e902e501462e685c90632232c0fb854f06a60c1c18e81c5030d00f601080250b1a0ba40aa4039820a2032012c021011e0092010c0210b1900a63ab83d508cd008611e819d025e06cc0288059007a0cc42c580290042015c01c80eb112d015e2c5803d0662016402881b3025e0674014802110aa047418885b3060a09bc00240298b1611f4115816b01760e040f2820f0da60c443648241120e00dc01482730c3603b2010c0510b2611f411e8009033a06cc1c9803d06620084032800709be01b401c8743039e1d9c0ab805680db15ec3a58849055605940a1876c80cb01442c9823d001206cc1c9803d06620084158814b012a05b41a782d5070207dc2ad84d700ca21243b682ab07b609442ff4065807a0ac40b6802104e6110c0288593047a00242bd819d03660cc44ee8355007208743a187670ce600d2028c07b00a101662c68331047a06cc0ce87d10f9200e411580bb0d9d00f606987c301a60354010881700b2205426f85770b261ffc04c811300da200c0b8806f0f06) (ReplayFast.packedGroup 6 0x4143aa814f020a00643ed875500420004058800d01020e041368007001600140948011058e0c64076809080230e04003800b02520014008803b0042019c00080b1001a02040ad8057067a0052005c3810022008400080b1019a0ac400582c700e6157c35781ff0c76179a005c021000202c4006808105620a5400881a30076056c00a833d0ab6157c005821703860704015400b80ce008402b8319001604c40d940158eaa214c01b80cd055602ec0d18729106e052c17183d90cce197c2f180548017008400080b105620c6406a82bf036d001e0088729106e1d54010803b0b261684066857b00ce001c5c48ad100160b5c0188895002a005c36b88f28063008413680cd0af60d540628047018216da00bc03b00ce001c0058011019a123401085a1171209b42c088370eaa0004058800d010215ec00a82e50d321aec186816517160cf431a80310659002e01080110076164c0f38ad1019a12340d185810e5220dc3aa8067000202c400680810af6214c25f800b05560e6c1bd814307a6005c0e5826b0c66233434d80f90335005e0108ad101721972008c021000202c400680810f36063c14c400d870200ec12883db001a00842ce80cd0af600640ac8011027216ac04d88950dae214c3ed801591ba05640108135010900460ac809d00321ca441b8021000202c41c0803b04a20f6c2d0800d019a135c26f84dd09ca2e2415881d10fb6160401f85f90c16186c00886410c6a1aa4134896d0eca01cc02e80170316056c5528a9b0349004600c815904a220dc010800101621f6c01f8673006a22541ed809d0c1603cc34c826d056216741648247037e03dc0c0801505fa05ac15686910072156c20680110a16051201fc02104da16042ce88dd0c7a09a43b2818b011d00ee00c8195117d0036006825107b600842ce80cd0af60004058801902b2025c32487db031e01bc2d5809b0dae214c46e863d0eca0b240c481bf0356043c0c0803b007e04da037c021000202c426b806e801b008400080b10032003445f4073858e156c2af850b0a5a07fa00eca9b003a05ec081832a80df19240c780d701b20a62033c021015a0254039802100ce006445c82b1005a0b1c0e88303054200142ad801509a62882033c073019a036c2bb80c70042137c00c81590fb609041c0825104da01bc4ae86d7080a2374033807480e7008406d8593018e068c00c8159012a214c3ed80b711720ac41c081d104a2032444a82e7017e0c0c15080731442005406981a9052a06dc06880fe819309b41208037073202f406489bd0c6618e431f8601048e040407040b78042033426f8159003215dc0638241070209b403786d711ba02dc03ac9bd11290176079805d027601d206dc01901b622fa071c20505090256040809481b7096c2d9402d846a00b2068c02102620b040db81f7024d031e00c8208818b0e5c1aa8021019a26f452080470b6e18cc20382cb088a233432b831505f502fe173811f1206065c156814d069e03f406a4085921e23740b0812d12d901fe324818f01ae0a6403880d900fe021408784d101c9003608e8019012e003436840af831a0782050c0a1043e0a7c038814705250286148829902a601c2010c033004102460a488948067034400c80330b610136095804c8043024401080d70225026e2bb809d07b60e6c15581788123008408980eb00e1017e104888680b7020414a4027831a0672010c0910fb6056404888bf0f36009c06d8113019a090404d802109ae137c5c4805b056216140c9805f046e0b1c05f86368043026c1c0859904a21e6c12080cd0aee008402d84430b0a064c241805f046e08d4319869b0db2114c59d85aa80b7044c45c82b102ce038c057810d00e202840cc402181360e043cd8241019a016c2c2819300be08dc11a80210c65026e05980bd038e225202fc85303aa241c011889480b71e6c0668113070215dc0378241018e016c44a86d711ba26f412a812480b70b9c02d82a1060628840c6805e81230d0c013405b8222071c0628316804f036c00c879b176622fc4438159018e0f6c08980cd0fb609041c0802709ae137c5c482b100b60b1c2af855b03fe142c0b6852d069e1abc14a863b13e9016e08982b10296043419e807101aa081a013c59904a2221c04e80c707b604e42d588950dba044433b869d013622e408c82e5058e016c013831300e2024208cc88710a6056c579409b912a044404d811910a5036e0898081012a036c0abc0190fb50486088811985ca016c03881a681b7006445f815900120e042cc80db0222069c08981770362079206dc79b04822ecc0898081019a225405e83550232036c00588b901c60ac4086815681b71ca441b808105ae036c12a8295036206440d340db84820d5405e8119072e26f42db863902c6111c34380da8017123444a83970e52031c42983bf006e0aac00586810cbe1b9c17184050241044e0588105004a044a00dc01b02b304140894121867a009a01cc0cd0af602ec09082ab04be00e207cc69b119a15dc2b9835909ea06ba057c0f9015d055e038829480cf23744c1806681430a54166855a812b0264050808d06ee08d404a41378652014a092c291052602a41a740eb82ba27b200ac1850302005402940af80e202ba052c0a50455009600d8009018e0092066c019115502d60ee805f05a1))) (q (ReplayFast.packedGroup 5 0x69c57f817104aa05dc03883810186094400f889507220714152804b036205ca007c00500fe005c03b801d03862884007819f004d0076002808100aa001c00e8111077e0c34041812b0215007600280170102004a00bc081022e07040d3831900e2022c0f24013800a01f40d38319031a01c41698a20800b00cc082806f0f36001c44388bf01561f6c3aa803110a6004c00b8123011e001400a83db054e0102002c0ab010200c4429806f0f36004c00b8491000e221c3aa839b006e0e0445f85930fb6048c0478069002a061c15381bf03da00740e18089144201b426980f1000a07ea00ec0810085004e018885300de1e6c3ed8755000e221c45f80ab106e1ca41e08013008e00bc26b801c808f02ac04081c100871d8407d804f0da100be091802e8027004c45c40318fb60e04136806f0f361d541208007110e011c018804300c622542038a40808f019c3ed838104da01bc3cd8755048222fc0558007110e0f0402188b900c60b1c44a8a41137a1014319813d119a00d40e0404385ae1f6c1c0826d00de1e6c3aa8241117e164c2c08007110e20dc0318895137a011c319863505961b643758657156205bc17d4041892202741cd803704820d8c339867d0cf205ec2f185f5022a027c54d8944802f001c45c805d0252010c00b80dd055a0104190834f00b100c645c82c7006201cc510401d89220e6c04e83db0482164c2bc85810b46046c0aa87f70dae0aa42fd86bd0dd205ec032801c80270174009406f80de00fe324803f005501de0338123005601dc11940918246029202ac16700ba0244163805500e606f202dc081062e01360408191009a06c4038805a80cb164c17f84db0a1a05bc07180e904ea0192049c2c7056200442af409182ce02d201fcbe3007e08ca017c007002a0c3c03c817f030e02a40e2400f8212019c057400d801a00ba003c019000d00060078000805300a4000404180820002047c0cf00010216053800080ef039c0004075849a0002034c069000101ce097800080df08bc000406784020002031c263000101860d0800080bb06ec00040578196000202ac1410001010e021800080a701dc00040498e06000201fc17d000100e658c80008063100c000402b88c60002010c4a70001005e22f8000802b1194000401381de0002008c0df000100362548000801712bc000400782be0004368818316ea0c0c0674005858a092c09f82de8003019c0048019007603342bd8021000202c42c980050fb61e6c0c7806f17c61924049800707b60e0412885ab0dae1b8c31e860f059206fc087818100920ca4009810700a604cc0318061036e0a3a003c151000b) (q (ReplayFast.packedGroup 4 0x90401b8907112a008c0888009013a0e6c48e80b30721001e00c8005000e0004050800303aa1d544298907112a008c00581ad0006048c00b8052801700140018853000e0004483889502460044158817f000a000c0ea802300f20052000c03b02ae0014000800b00d60562005c0191172004409180f4800304140038001012e00e41c087db001e1ba436c8a9700bd0006001803d012e192400680290092088402b800b00020112005c01b0009001e0a88039012d000e019807b117e0414009800300120f6c3aa809d070209442cc8007066e2252003c1210eaa001c00581d90fb6002c3cd801d0701002e005803e800f000c0038086803707d40da400380ea000c01682a1010a2882009c019012222fc3aa800502a2028c0c982410b0a006c44385790246001c1c088b9003a0484009889507a2070405e8355072e023c11b80150cea18ca00ecad10009006e11a808d01320182009c081009a016c18c82ed05d600aa007cb230009001e0108092800b00640ca80051026001c00d8886800b041400288bf0fb6001c4438755001e0074013801f002610041938321005d004e00388870fb600140138012805f048c00a4027880a044444a80510069007e0ae834f00e205c40cc401d801e001403f879b0fb61d5412088bf000e221c187811700fa) (ReplayFast.packedGroup 1 0x56401280b1020a055c00c8005000e00042c2800303aa1d544298009000201fa004c0970326))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459867 : (runProg 6 (evenMask 217) (s2459867,get4 s2459867 0) p2459867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h22 h48 h60 h64 h89 h90 h92 h94 h122 h123 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s2459867 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4066,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1199,Z2380,Z3437⟩,⟨⟨(R u71 Z363 71),Z4134,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1606,Z2650,Z3718⟩,⟨Z653,(R u37 (R Z1888 u5 5) 37),Z2796,(R Z3906 u91 91)⟩,⟨(R u90 Z908 90),Z2193,(R u57 Z3012 57),(R Z3983 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1226,Z2430,Z3512⟩,⟨⟨Z458,(R (R Z4150 u48 48) u60 60),Z458,Z458⟩,(R u37 (R u1 Z1678 1) 37),Z2681,Z3782⟩,⟨(R u71 Z733 71),(R u101 Z1936 101),Z2834,Z3929⟩,⟨(R (R Z969 u81 81) u91 91),Z2252,Z3158,(R (R Z4000 u22 22) u91 91)⟩⟩,⟨⟨⟨Z187,Z4102,Z187,Z187⟩,Z1402,(R Z2487 u128 128),Z3593⟩,⟨⟨Z515,(R Z4166 u60 60),Z515,Z515⟩,Z1761,Z2700,Z3829⟩,⟨Z775,Z2030,(R Z2880 u64 64),Z3947⟩,⟨(R (R Z1046 u5 5) u22 22),Z2276,(R Z3234 u64 64),(R (R Z4034 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4118 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1559,(R (R Z2589 u113 113) u122 122),Z3654⟩,⟨Z571,Z1843,Z2765,Z3878⟩,⟨Z806,Z2138,(R u57 Z2914 57),(R Z3964 u93 93)⟩,⟨(R u7 Z1148 7),Z2356,Z3337,(R Z4050 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4071,Z35,Z35⟩,(R Z1205 u22 22),Z2395,Z3449⟩,⟨⟨(R u71 Z368 71),Z4138,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1630 u64 64),Z2657,Z3724⟩,⟨(R Z699 u94 94),(R u101 Z1895 101),Z2802,Z3910⟩,⟨Z917,(R (R Z2217 u105 105) u123 123),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4090 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u90 (R u89 Z1322 89) 90),Z2463,Z3524⟩,⟨⟨(R u90 Z482 90),Z4154,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1723,Z2686,Z3787⟩,⟨(R u71 Z745 71),(R u101 Z1941 101),Z2841,(R Z3933 u60 60)⟩,⟨Z979,Z2259,(R Z3182 u64 64),(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z247,Z4106,Z247,Z247⟩,Z1471,Z2541,Z3613⟩,⟨Z547,Z1787,(R u37 Z2712 37),Z3835⟩,⟨Z788,Z2052,(R Z2885 u64 64),Z3951⟩,⟨Z1121,(R u101 Z2304 101),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4122,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1564,Z2594,Z3663⟩,⟨(R Z593 u92 92),Z1852,Z2780,Z3882⟩,⟨(R u1 Z830 1),Z2142,(R u57 Z2919 57),Z3970⟩,⟨(R u71 Z1163 71),Z2362,Z3384,(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4075,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1213,Z2409,Z3469⟩,⟨⟨(R Z410 u25 25),Z4142,(R Z410 u25 25),(R Z410 u25 25)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2666,Z3754⟩,⟨Z705,(R u101 (R Z1904 u69 69) 101),Z2811,Z3921⟩,⟨Z924,(R (R Z2222 u105 105) u123 123),(R (R (R Z3104 u92 92) u122 122) u128 128),Z3991⟩⟩,⟨⟨⟨Z156,Z4094,Z156,Z156⟩,(R Z1362 u25 25),Z2470,Z3572⟩,⟨⟨(R Z488 u73 73),Z4158,(R Z488 u73 73),(R Z488 u73 73)⟩,Z1729,Z2690,Z3816⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1973 7) 37),Z2855,Z3938⟩,⟨Z994,Z2263,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z293,Z4110,Z293,Z293⟩,Z1510,Z2560,Z3617⟩,⟨Z553,Z1813,(R u101 Z2736 101),Z3861⟩,⟨Z797,Z2057,Z2892,Z3955⟩,⟨(R Z1127 u94 94),Z2329,Z3319,(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4126 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1569,Z2619,Z3670⟩,⟨Z599,Z1865,Z2786,Z3886⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z2164 u105 105) u122 122),(R u57 Z2924 57),Z3974⟩,⟨(R u71 Z1171 71),Z2368,Z3390,(R (R Z4058 u48 48) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4079,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1222,Z2418,Z3506⟩,⟨⟨Z447,Z4146,Z447,Z447⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2677,Z3775⟩,⟨(R u7 Z714 7),(R u101 Z1932 101),Z2824,(R Z3925 u48 48)⟩,⟨Z938,Z2232,(R u57 Z3112 57),Z3995⟩⟩,⟨⟨⟨Z181,(R Z4098 u60 60),Z181,Z181⟩,Z1366,(R Z2482 u128 128),Z3578⟩,⟨⟨Z499,(R Z4162 u60 60),Z499,Z499⟩,Z1753,Z2696,Z3825⟩,⟨Z764,(R u101 (R u71 Z1999 71) 101),Z2860,(R Z3943 u91 91)⟩,⟨(R Z1018 u92 92),Z2268,Z3211,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4114,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1555,Z2566,Z3645⟩,⟨Z564,Z1819,Z2754,Z3874⟩,⟨Z802,(R u57 Z2074 57),Z2908,Z3959⟩,⟨(R u7 Z1135 7),Z2346,Z3325,(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4130,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1588,(R (R Z2644 u113 113) u123 123),Z3712⟩,⟨(R Z621 u5 5),(R u37 Z1873 37),Z2792,Z3899⟩,⟨(R u90 Z904 90),(R Z2169 u122 122),(R u57 Z2952 57),Z3978⟩,⟨Z1182,Z2373,Z3432,(R (R Z4062 u60 60) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1200,Z2381,Z3439⟩,⟨⟨(R u71 Z364 71),Z4135,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1627,Z2651,Z3719⟩,⟨Z659,(R u101 Z1889 101),Z2797,(R Z3907 u93 93)⟩,⟨Z909,Z2194,(R u57 Z3013 57),Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4087,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1228,Z2432,Z3514⟩,⟨⟨Z477,(R Z4151 u48 48),Z477,Z477⟩,(R u101 (R u65 Z1692 65) 101),Z2682,Z3783⟩,⟨(R u71 Z736 71),(R u101 Z1937 101),Z2836,Z3930⟩,⟨Z970,Z2254,(R Z3179 u64 64),(R (R Z4001 u22 22) u93 93)⟩⟩,⟨⟨⟨Z188,Z4103,Z188,Z188⟩,Z1411,(R u57 Z2490 57),Z3594⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4167,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,Z1763,(R u37 Z2703 37),Z3830⟩,⟨(R Z780 u48 48),Z2048,(R Z2881 u64 64),Z3948⟩,⟨Z1053,(R u37 Z2278 37),(R Z3235 u64 64),(R Z4035 u91 91)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4119 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1560,(R (R Z2591 u113 113) u122 122),Z3656⟩,⟨Z572,Z1844,Z2767,Z3879⟩,⟨(R u1 Z814 1),Z2139,(R u57 Z2915 57),Z3965⟩,⟨(R u7 Z1149 7),Z2358,Z3339,(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4072 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1206 u22 22),Z2401,Z3451⟩,⟨⟨(R u71 Z370 71),Z4139,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1631 u64 64),Z2659,Z3746⟩,⟨(R Z702 u94 94),(R u101 Z1896 101),Z2806,Z3915⟩,⟨Z919,(R (R Z2219 u105 105) u123 123),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z2465,Z3525⟩,⟨⟨(R u90 Z483 90),(R Z4155 u60 60),(R u90 Z483 90),(R u90 Z483 90)⟩,Z1726,Z2687,Z3789⟩,⟨(R u71 Z746 71),Z1958,Z2843,(R Z3934 u60 60)⟩,⟨Z980,Z2260,Z3183,(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z285,(R Z4107 u48 48),Z285,Z285⟩,(R Z1473 u25 25),Z2547,Z3614⟩,⟨Z548,Z1788,(R u37 Z2716 37),Z3837⟩,⟨Z791,Z2054,Z2886,Z3952⟩,⟨(R Z1123 u94 94),(R u101 Z2311 101),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4123,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1565,Z2615,Z3665⟩,⟨(R Z595 u92 92),Z1855,Z2781,Z3883⟩,⟨Z864,Z2143,(R u57 Z2920 57),Z3971⟩,⟨(R u71 Z1165 71),Z2365,Z3385,(R Z4055 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z4076 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1217,Z2411,Z3495⟩,⟨⟨Z440,Z4143,Z440,Z440⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2674,Z3756⟩,⟨(R u7 Z707 7),(R u37 Z1907 37),Z2813,Z3922⟩,⟨Z926,Z2223,(R u57 Z3106 57),(R Z3992 u48 48)⟩⟩,⟨⟨⟨Z158,Z4095,Z158,Z158⟩,(R Z1363 u25 25),Z2474,Z3574⟩,⟨⟨Z493,(R Z4159 u60 60),Z493,Z493⟩,Z1732,Z2691,Z3820⟩,⟨Z758,(R u37 (R u7 Z1974 7) 37),Z2856,Z3939⟩,⟨Z995,Z2265,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R (R Z4010 u22 22) u48 48)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4111 u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1516,Z2562,Z3619⟩,⟨Z555,Z1814,(R u101 Z2742 101),Z3866⟩,⟨Z798,Z2060,Z2898,Z3956⟩,⟨(R Z1128 u94 94),Z2335,Z3321,(R (R Z4043 u48 48) u91 91)⟩⟩,⟨⟨⟨Z334,(R Z4127 u60 60),Z334,Z334⟩,Z1571,Z2626,Z3707⟩,⟨Z602,Z1866,Z2788,Z3895⟩,⟨(R u90 Z901 90),(R (R Z2166 u105 105) u122 122),(R u57 Z2926 57),Z3975⟩,⟨(R u71 Z1172 71),Z2369,Z3401,(R Z4059 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1223,Z2420,Z3508⟩,⟨⟨Z451,(R Z4147 u48 48),Z451,Z451⟩,(R u37 (R u1 Z1666 1) 37),Z2678,Z3776⟩,⟨(R u7 Z716 7),(R u101 Z1933 101),Z2829,(R Z3926 u48 48)⟩,⟨Z940,Z2238,(R u57 Z3116 57),(R Z3996 u60 60)⟩⟩,⟨⟨⟨Z183,Z4099,Z183,Z183⟩,(R Z1367 u25 25),(R Z2484 u128 128),Z3579⟩,⟨⟨Z500,Z4163,Z500,Z500⟩,Z1754,Z2697,Z3826⟩,⟨Z769,(R u101 (R u71 Z2000 71) 101),Z2862,(R Z3944 u93 93)⟩,⟨(R Z1020 u92 92),Z2269,Z3225,(R (R Z4014 u22 22) u60 60)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4115,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1556,Z2567,Z3651⟩,⟨Z567,Z1825,Z2755,Z3875⟩,⟨Z803,(R u57 Z2076 57),(R Z2909 u128 128),Z3960⟩,⟨(R u7 Z1139 7),Z2348,Z3327,(R (R Z4047 u60 60) u91 91)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4131,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1589,(R (R Z2646 u113 113) u123 123),Z3713⟩,⟨(R Z625 u5 5),(R u37 Z1879 37),Z2793,Z3900⟩,⟨(R u90 Z905 90),Z2170,(R u57 Z2954 57),Z3979⟩,⟨Z1187,Z2374,Z3433,(R Z4063 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4069,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1201,Z2382,Z3445⟩,⟨⟨(R u71 Z365 71),Z4136,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1628 u64 64),Z2653,Z3721⟩,⟨Z675,(R u101 Z1891 101),Z2798,(R Z3908 u93 93)⟩,⟨(R u90 Z910 90),Z2195,(R u57 Z3014 57),Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1231,Z2434,Z3515⟩,⟨⟨(R u90 Z478 90),(R Z4152 u48 48),(R u90 Z478 90),(R u90 Z478 90)⟩,(R u101 (R u65 Z1698 65) 101),Z2684,Z3784⟩,⟨(R u71 Z739 71),(R u101 Z1938 101),Z2837,Z3931⟩,⟨Z971,Z2255,(R Z3180 u64 64),(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z189,Z4104,Z189,Z189⟩,(R Z1469 u25 25),(R u57 Z2493 57),Z3596⟩,⟨(R Z544 u91 91),Z1765,(R u37 Z2706 37),Z3832⟩,⟨(R Z782 u48 48),Z2049,(R Z2883 u64 64),Z3949⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),(R u37 Z2285 37),(R Z3236 u64 64),(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4120,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1562,(R (R Z2592 u113 113) u122 122),Z3658⟩,⟨Z573,Z1846,Z2770,Z3880⟩,⟨(R u1 Z823 1),Z2140,(R u57 Z2916 57),Z3967⟩,⟨(R u71 Z1158 71),Z2359,Z3341,(R Z4052 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4073,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1210,(R Z2404 u48 48),Z3452⟩,⟨⟨Z386,(R Z4140 u48 48),Z386,Z386⟩,(R Z1632 u64 64),Z2660,Z3750⟩,⟨(R Z703 u94 94),(R u101 Z1899 101),Z2808,Z3916⟩,⟨Z921,(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3989⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,Z1349,Z2466,Z3545⟩,⟨⟨(R u90 Z485 90),Z4156,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1727,Z2688,Z3791⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1962 7) 37),Z2847,Z3935⟩,⟨Z991,Z2261,(R Z3184 u64 64),(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z287,Z4108,Z287,Z287⟩,Z1503,Z2551,Z3615⟩,⟨Z549,Z1791,(R u37 Z2719 37),Z3841⟩,⟨Z794,Z2055,Z2889,(R Z3953 u48 48)⟩,⟨(R Z1124 u94 94),(R u101 Z2317 101),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4124,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1566,Z2616,Z3666⟩,⟨(R Z597 u92 92),Z1861,Z2783,Z3884⟩,⟨Z868,Z2156,(R u57 Z2921 57),Z3972⟩,⟨(R u71 Z1167 71),Z2366,Z3386,(R Z4056 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4077,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1219,Z2414,Z3501⟩,⟨⟨Z441,(R Z4144 u60 60),Z441,Z441⟩,(R (R Z1656 u94 94) u128 128),Z2675,Z3757⟩,⟨(R u7 Z710 7),(R u37 Z1910 37),Z2815,Z3923⟩,⟨Z932,Z2225,(R u57 Z3110 57),Z3993⟩⟩,⟨⟨⟨Z159,Z4096,Z159,Z159⟩,(R Z1364 u25 25),Z2476,Z3575⟩,⟨⟨Z496,Z4160,Z496,Z496⟩,Z1750,Z2692,Z3823⟩,⟨Z759,(R u101 (R u71 Z1988 71) 101),Z2858,Z3940⟩,⟨Z996,Z2266,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4112,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1553,Z2563,Z3620⟩,⟨Z557,Z1817,(R (R Z2748 u113 113) u125 125),Z3868⟩,⟨Z799,(R u57 Z2067 57),(R Z2906 u128 128),(R Z3957 u60 60)⟩,⟨Z1129,Z2336,Z3322,(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4128,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1572,(R (R Z2641 u113 113) u123 123),Z3708⟩,⟨Z605,Z1869,Z2790,Z3896⟩,⟨Z902,(R (R Z2167 u105 105) u122 122),(R u57 (R Z2929 u25 25) 57),Z3976⟩,⟨(R u71 Z1174 71),Z2370,Z3408,(R Z4060 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4082,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1224,Z2424,Z3509⟩,⟨⟨Z453,(R Z4148 u48 48),Z453,Z453⟩,(R u37 (R u1 Z1672 1) 37),Z2679,Z3778⟩,⟨(R u7 Z720 7),(R u101 Z1934 101),Z2832,Z3927⟩,⟨Z950,Z2250,(R u57 Z3118 57),Z3997⟩⟩,⟨⟨⟨Z185,Z4100,Z185,Z185⟩,Z1399,(R Z2485 u128 128),Z3589⟩,⟨⟨Z503,Z4164,Z503,Z503⟩,Z1758,Z2698,Z3827⟩,⟨Z770,Z2011,Z2866,Z3945⟩,⟨(R Z1022 u92 92),Z2271,(R Z3232 u64 64),(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4116,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1557,Z2580,Z3652⟩,⟨Z569,Z1839,Z2758,Z3876⟩,⟨Z804,(R u57 Z2080 57),(R Z2910 u128 128),(R Z3961 u22 22)⟩,⟨(R u7 Z1141 7),Z2349,Z3328,(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4132,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1600 u91 91) u93 93),Z2647,Z3715⟩,⟨(R (R (R Z651 u69 69) u73 73) u93 93),(R u37 Z1880 37),Z2794,(R Z3902 u22 22)⟩,⟨Z906,Z2177,(R u57 Z3010 57),(R Z3980 u22 22)⟩,⟨Z1189,Z2377,Z3434,(R Z4064 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4070,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,Z1202,Z2394,Z3446⟩,⟨⟨(R u71 Z366 71),(R Z4137 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1629 u64 64),Z2654,Z3722⟩,⟨Z678,(R u101 Z1892 101),Z2799,Z3909⟩,⟨(R Z913 u81 81),Z2201,(R u57 Z3015 57),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4089 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1233,Z2462,Z3521⟩,⟨⟨(R u90 Z480 90),Z4153,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1712,Z2685,Z3786⟩,⟨(R u71 Z740 71),(R u101 Z1939 101),Z2839,Z3932⟩,⟨Z973,Z2257,(R Z3181 u64 64),(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z190,Z4105,Z190,Z190⟩,(R Z1470 u25 25),(R u57 Z2497 57),Z3610⟩,⟨Z546,Z1773,(R u37 Z2710 37),Z3833⟩,⟨Z787,Z2051,(R Z2884 u64 64),Z3950⟩,⟨Z1114,(R u37 Z2291 37),Z3237,(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4121,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1563,(R Z2593 u122 122),Z3660⟩,⟨Z583,Z1850,(R Z2776 u22 22),Z3881⟩,⟨(R u1 Z827 1),Z2141,(R u57 Z2917 57),Z3968⟩,⟨(R u71 Z1161 71),Z2361,Z3382,(R Z4053 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1212,(R Z2406 u48 48),Z3458⟩,⟨⟨(R u1 Z398 1),Z4141,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1653 u92 92) u94 94),Z2663,Z3752⟩,⟨(R Z704 u94 94),(R u101 Z1901 101),Z2810,Z3918⟩,⟨Z922,(R Z2221 u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3990⟩⟩,⟨⟨⟨Z155,Z4093,Z155,Z155⟩,Z1358,Z2468,Z3550⟩,⟨⟨(R u90 Z486 90),Z4157,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1728,Z2689,Z3792⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1971 7) 37),Z2850,Z3936⟩,⟨Z992,Z2262,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z290,Z4109,Z290,Z290⟩,Z1504,Z2559,Z3616⟩,⟨Z551,Z1799,(R u101 Z2729 101),Z3854⟩,⟨Z796,Z2056,Z2891,Z3954⟩,⟨(R Z1126 u94 94),(R (R Z2325 u105 105) u125 125),(R (R Z3262 u123 123) u128 128),(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4125,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1568,Z2618,Z3668⟩,⟨(R Z598 u92 92),Z1863,Z2784,Z3885⟩,⟨Z880,Z2161,(R u57 Z2923 57),(R Z3973 u48 48)⟩,⟨(R u71 Z1169 71),Z2367,Z3388,(R Z4057 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1221,Z2415,Z3503⟩,⟨⟨Z444,Z4145,Z444,Z444⟩,(R (R Z1657 u92 92) u128 128),Z2676,Z3763⟩,⟨(R u7 Z713 7),(R u37 Z1913 37),Z2817,Z3924⟩,⟨Z935,Z2227,(R u57 Z3111 57),Z3994⟩⟩,⟨⟨⟨Z161,(R Z4097 u60 60),Z161,Z161⟩,(R Z1365 u25 25),Z2479,Z3577⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,Z1752,Z2693,Z3824⟩,⟨Z761,(R u101 (R u71 Z1997 71) 101),Z2859,(R Z3941 u22 22)⟩,⟨(R Z1017 u92 92),Z2267,(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4113,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1554,Z2565,Z3644⟩,⟨Z560,Z1818,Z2753,Z3873⟩,⟨Z800,(R u57 Z2070 57),(R Z2907 u128 128),Z3958⟩,⟨(R u7 Z1132 7),Z2339,Z3324,(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4129,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1579,(R (R Z2642 u113 113) u123 123),Z3710⟩,⟨Z609,Z1870,Z2791,Z3898⟩,⟨Z903,(R (R Z2168 u105 105) u122 122),(R u57 Z2951 57),(R Z3977 u60 60)⟩,⟨(R u71 Z1175 71),Z2371,Z3425,(R Z4061 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4085,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1225,Z2427,Z3510⟩,⟨⟨Z455,(R Z4149 u48 48),Z455,Z455⟩,(R u37 (R u1 Z1677 1) 37),Z2680,Z3780⟩,⟨(R u7 Z723 7),(R u101 Z1935 101),Z2833,Z3928⟩,⟨(R (R Z964 u81 81) u91 91),Z2251,(R u57 Z3123 57),Z3998⟩⟩,⟨⟨⟨Z186,Z4101,Z186,Z186⟩,Z1400,(R Z2486 u128 128),Z3591⟩,⟨⟨Z509,(R Z4165 u60 60),Z509,Z509⟩,Z1760,Z2699,Z3828⟩,⟨Z772,Z2023,Z2869,Z3946⟩,⟨Z1023,Z2273,(R Z3233 u64 64),(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4117,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1558,(R (R Z2588 u113 113) u122 122),Z3653⟩,⟨Z570,Z1842,Z2764,Z3877⟩,⟨Z805,Z2117,(R Z2911 u128 128),(R Z3963 u91 91)⟩,⟨(R u7 Z1145 7),(R Z2351 u48 48),Z3335,(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4133 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1605 u91 91) u93 93),Z2648,Z3716⟩,⟨Z652,(R u37 Z1885 37),Z2795,(R Z3905 u91 91)⟩,⟨(R u90 Z907 90),Z2191,(R u57 Z3011 57),(R Z3982 u91 91)⟩,⟨Z1191,Z2378,Z3436,Z4065⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459867 ok2459867)
