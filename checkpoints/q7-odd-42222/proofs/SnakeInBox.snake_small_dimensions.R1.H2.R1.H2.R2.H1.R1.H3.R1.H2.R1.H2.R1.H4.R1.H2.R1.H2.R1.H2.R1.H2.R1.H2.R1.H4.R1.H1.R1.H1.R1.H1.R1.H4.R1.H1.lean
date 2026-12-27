import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2374410 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12483166266) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 46734814781461) (lf 3277079)) (node (node (lf 1302663) (lf 136354743648356) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 17114603743) (lf 3375445)) (node (lf 47832447049751) (lf 1116994424628641944) (lf 136904835915977) (lf 12080021511)) (node (lf 10805829783) (lf 55531042054213) (lf 1876149) (lf 100066832859176))) (node (node (node (lf 13221601413) (lf 13422362691) (lf 13221601413) (lf 13221601413)) (lf 26940786663461) (lf 122060287959190) (lf 3309863)) (node (lf 11879587985) (lf 62126769446953) (lf 7181492323) (lf 3342687)) (node (lf 48929945346069) (lf 3959857181) (lf 68727060930667) (lf 15301927012)) (node (lf 88521357631641) (lf 98531217821735768159698950) (lf 8389615723) (lf 102266124582956))) (node (node (node (lf 40133852209157) (lf 17047289928) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034107016) (lf 123709622509769) (lf 3408183)) (node (lf 29139004497941) (lf 3959840787) (lf 108203214755541699262988326) (lf 3244399)) (node (lf 7969822186296669536392) (lf 1564735) (lf 62129856929839) (lf 10201071640)) (node (lf 24741763391523) (lf 114912455614601) (lf 70926889590897) (lf 109963242962996))) (node (node (node (lf 110512261177481) (lf 17047388244) (lf 110512261177481) (lf 110512261177481)) (lf 792728653582860428) (lf 1826971) (lf 3227973)) (node (lf 117108257235077) (lf 105015642742935) (lf 62129454243913) (lf 3473785)) (node (lf 6241361941) (lf 140200551833759) (lf 974899) (lf 102265050841116)) (node (lf 99517145063587) (lf 7315628109) (lf 3547567) (lf 15033876534)))) (node (node (node (node (lf 1204359) (lf 548928) (lf 1204359) (lf 1204359)) (lf 127004935774371) (lf 12544200349672429731860) (lf 3473689)) (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 140202833862815) (lf 3490133)) (node (lf 100615582834835) (lf 8254906427) (lf 128108474212521) (lf 12483354682)) (node (lf 12819095707) (lf 97926090784102505085681668) (lf 8121147447) (lf 109962437656616))) (node (node (node (lf 7231862348606289805445) (lf 917571) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929636) (lf 1777753) (lf 3457321)) (node (lf 1204243) (lf 91882494649641645491191824) (lf 57731139018789) (lf 3424613)) (node (lf 48930482233353) (lf 4362510381) (lf 62129722662989) (lf 16643981319)) (node (lf 123705863938201) (lf 126458200121478) (lf 8389615725) (lf 116559775957036))) (node (node (node (lf 40134926016521) (lf 15301640271) (lf 40134926016521) (lf 40134926016521)) (lf 96218878664867) (lf 119311441666201) (lf 3359035)) (node (lf 46732801155093) (lf 1387137825643986964) (lf 131407143297191) (lf 3375473)) (node (lf 1270031589472165906) (lf 35738356211759) (lf 140203773452463) (lf 117657945423896)) (node (lf 29140078370853) (lf 8560226109437932765320) (lf 3162371) (lf 15033860148))) (node (node (node (lf 95117487743109) (lf 14362214486) (lf 95117487743109) (lf 95117487743109)) (lf 1062946280693858444) (lf 51132995575837) (lf 3375433)) (node (lf 117110136348821) (lf 101167352037526) (lf 57731273269289) (lf 3219847)) (node (lf 8117288054694580748428) (lf 4362592289) (lf 811091) (lf 10469629980)) (node (lf 95119098552453) (lf 909391) (lf 3326217) (lf 136351656640566)))) (node (node (node (node (lf 1089541) (lf 14362001472) (lf 1089541) (lf 1089541)) (lf 100617059360931) (lf 121510330671253) (lf 3277083)) (node (node (lf 3288604689) (lf 16912449648) (lf 3288604689) (lf 3288604689)) (lf 35737416622121) (lf 8302034753247350751392) (lf 3473751)) (node (lf 118209782161559) (lf 12752216218) (lf 1049465172316979368) (lf 13422878792)) (node (lf 14966841503) (lf 125908377182341) (lf 2039929) (lf 15033761832))) (node (node (node (lf 319495) (lf 13422420040) (lf 319495) (lf 319495)) (lf 92919941079177) (lf 66526426882121) (lf 3178801)) (node (lf 10403094675) (lf 97318457376912) (lf 13134550210374361710628) (lf 3359079)) (node (lf 10330573015638421438472) (lf 8389140525) (lf 68726792429645) (lf 2080775)) (node (lf 2617548835) (lf 44535120453641) (lf 14020102025499227553884) (lf 11543642156))) (node (node (node (lf 79791760605864921497911300) (lf 2080847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102266259734699) (lf 123709622493337) (lf 3244351)) (node (lf 99516071190675) (lf 1499191) (lf 1071984270166769830) (lf 3482023)) (node (lf 10537361555) (lf 11732417495893935505438) (lf 111225898279995991999184976) (lf 10201464856)) (node (lf 55528894308389) (lf 647245) (lf 3252619) (lf 136351522422836))) (node (node (node (lf 647185) (lf 15302656100) (lf 647185) (lf 647185)) (lf 7449485359) (lf 15101304989) (lf 3195211)) (node (lf 17044108140563) (lf 101717107974297) (lf 66527500738633) (lf 3383707)) (node (lf 990879889489035404) (lf 8657575969) (lf 2072825) (lf 125354795368476)) (node (lf 99517413499013) (lf 12396576851988690042896) (lf 3260687) (lf 12482797626)))) (node (node (node (node (lf 2483200005) (lf 917568) (lf 2483200005) (lf 2483200005)) (lf 6715398561535624495238) (lf 103367511432038939215151126) (lf 3277089)) (node (node (lf 14026940557) (lf 17047715964) (lf 14026940557) (lf 14026940557)) (lf 26941055115281) (lf 1013430876934635680) (lf 3277149)) (node (lf 7896026205551422750854) (lf 4362559533) (lf 8255299691) (lf 14362402902)) (node (lf 35736342732825) (lf 1630279) (lf 1693419988264484952) (lf 138549740404776))) (node (node (node (lf 1368199) (lf 125357748158536) (lf 1368199) (lf 1368199)) (lf 8560118009301034123428) (lf 66526426865689) (lf 3473717)) (node (lf 29138736029715) (lf 3959873587) (lf 61029808365607) (lf 3539303)) (node (lf 119309428007061) (lf 8389042205) (lf 16913375460) (lf 94568200896536)) (node (lf 11476967587) (lf 99135754527523827993837576) (lf 17114710206) (lf 100067638165556))) (node (node (node (lf 110511187370117) (lf 126458065109076) (lf 110511187370117) (lf 110511187370117)) (lf 97318390292621) (lf 136904298930329) (lf 3522881)) (node (lf 86321931657349) (lf 11437512784544503578662) (lf 66527500755045) (lf 3375481)) (node (lf 12550627475) (lf 140200551866551) (lf 111225898279994892218925104) (lf 92369446043676)) (node (lf 55528894275589) (lf 6241787981) (lf 3350935) (lf 12214337590))) (node (node (node (lf 9961593105864873607174) (lf 16913268860) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 139103322218653) (lf 3178833)) (node (lf 47830836387863) (lf 101716973658265) (lf 66528037642281) (lf 10470088732)) (node (lf 4228128799) (lf 680003) (lf 2072805) (lf 138548935098396)) (node (lf 56627600613411) (lf 5704933395) (lf 3490067) (lf 117660227125306))))) (node (node (node (node (node (lf 1106053) (lf 136351925076026) (lf 1106053) (lf 1106053)) (lf 88859811084653856798556166) (lf 48933972254741) (lf 3375385)) (node (node (lf 1433735) (lf 138553766936676) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 15101321375) (lf 3391829)) (node (lf 84023517438318590189256710) (lf 1116994424494424216) (lf 136904835915945) (lf 12080701492)) (node (lf 12819112095) (lf 46734143692805) (lf 1745077) (lf 102265856147496))) (node (node (node (lf 11074183301) (lf 14227767363) (lf 11074183301) (lf 11074183301)) (lf 22542605918217) (lf 118761685827734) (lf 3326247)) (node (lf 14027071633) (lf 62125695639569) (lf 6913024035) (lf 3514795)) (node (lf 18143619768329) (lf 8389091381) (lf 68726792478821) (lf 15436144742)) (node (lf 123705863954589) (lf 127008023060679) (lf 8389615675) (lf 11543248940))) (node (node (node (lf 40134925950981) (lf 14227767375) (lf 40134925950981) (lf 40134925950981)) (lf 1400875) (lf 136904298930391) (lf 3473719)) (node (lf 46731190542357) (lf 1482805) (lf 108203214782563847118569510) (lf 3285391)) (node (lf 7969822190145161576584) (lf 35738356244535) (lf 62129856897071) (lf 10201096216)) (node (lf 29139809902627) (lf 119310502125705) (lf 70926889590849) (lf 12080242740))) (node (node (node (lf 110512261243017) (lf 15034138710) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693907620) (lf 14899970202) (lf 3211591)) (node (lf 117110136316053) (lf 855785096552431766) (lf 62129454243881) (lf 3506553)) (node (lf 121506572230797) (lf 860289795624386718) (lf 1007715) (lf 10469507100)) (node (lf 125905424130211) (lf 663631) (lf 3178761) (lf 125356540198966)))) (node (node (node (node (lf 1335431) (lf 13422362688) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 12544182333624451366932) (lf 3490073)) (node (node (lf 2214731785) (lf 138553901154406) (lf 2214731785) (lf 2214731785)) (lf 16040583343) (lf 17114587351) (lf 3539285)) (node (lf 118207768879251) (lf 94905178124557991190806554) (lf 136904835670185) (lf 524295)) (node (lf 14966579355) (lf 97926681079912863791333380) (lf 7986798679) (lf 11274936360))) (node (node (node (lf 1105927) (lf 16643981379) (lf 1105927) (lf 1105927)) (lf 10920940888539839889416) (lf 48934106603593) (lf 3522857)) (node (lf 1543675923) (lf 97318524526761) (lf 59930162274341) (lf 3457381)) (node (lf 10330573015638421454868) (lf 4362510365) (lf 62129722662957) (lf 16644104312)) (node (lf 123705863938193) (lf 1646665) (lf 8389615709) (lf 117659287601196))) (node (node (node (lf 40134926082057) (lf 917583) (lf 40134926082057) (lf 40134926082057)) (lf 102816082665643) (lf 136903762043033) (lf 3391803)) (node (lf 46732801187861) (lf 12416622757) (lf 130857454854342) (lf 3408241)) (node (lf 102815008792731) (lf 35738356211743) (lf 16040902830) (lf 15033630744)) (node (lf 24741763391493) (lf 8560262138234951729288) (lf 3187075) (lf 125356405981236))) (node (node (node (lf 95118293082253) (lf 136353804124246) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 68725718556701) (lf 3457353)) (node (lf 7822230218758660702340) (lf 855785096552431766) (lf 66528037642341) (lf 3391869)) (node (lf 990879889489084564) (lf 8657575999) (lf 811059) (lf 116558702215196)) (node (lf 125905692598437) (lf 1712209) (lf 3162383) (lf 138550679928886)))) (node (node (node (node (lf 1409359877) (lf 1835072) (lf 1409359877) (lf 1409359877)) (lf 127005338427555) (lf 990910679573102740) (lf 3178785)) (node (node (lf 5436088337) (lf 2080880) (lf 5436088337) (lf 5436088337)) (lf 62125695688745) (lf 1013431976714764448) (lf 3490135)) (node (lf 118209782210711) (lf 104466155389082) (lf 1117020815994978472) (lf 1105999)) (node (lf 1318945) (lf 125358554284229) (lf 13872528070710259417176) (lf 125355600674856))) (node (node (node (lf 581639) (lf 116561655005256) (lf 581639) (lf 581639)) (lf 128104447402149) (lf 66526426882073) (lf 3309873)) (node (lf 10403111059) (lf 3691421747) (lf 13134568226422339960868) (lf 3408231)) (node (lf 88520954929301) (lf 8389140509) (lf 68726792429613) (lf 2080903)) (node (lf 6644097059) (lf 44535120437257) (lf 16980484317) (lf 136350985551916))) (node (node (node (lf 84122371432581) (lf 117661971955796) (lf 84122371432581) (lf 84122371432581)) (lf 102266259726498) (lf 119311307448473) (lf 3277119)) (node (lf 117108257235091) (lf 30239992635415) (lf 130857387475110) (lf 3359091)) (node (lf 12550643867) (lf 11732412989545260630046) (lf 111225898279995991999184944) (lf 136349643374616)) (node (lf 55528088969221) (lf 876623) (lf 3285391) (lf 138550545711156))) (node (node (node (lf 385055) (lf 15436873830) (lf 385055) (lf 385055)) (lf 3154468903) (lf 14832803997) (lf 3244363)) (node (lf 30238247673875) (lf 101717107875993) (lf 66527500738601) (lf 10200743943)) (node (lf 1302559) (lf 11806492703664705503264) (lf 2040037) (lf 126454307012636)) (node (lf 8412526040113556504708) (lf 123709085524113) (lf 3293455) (lf 109963645616186)))) (node (node (node (node (lf 4630814725) (lf 16643981376) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 103367511405016791359471638) (lf 3359011)) (node (lf 10805715081) (lf 62125695672361) (lf 6913040483) (lf 3211615)) (node (lf 1253401) (lf 4362559517) (lf 109412288176133265261609002) (lf 1835015)) (node (lf 35736342700049) (lf 56630687899719) (lf 1693423836756508760) (lf 17047027752))) (node (node (node (lf 1630343) (lf 13422690376) (lf 1630343) (lf 1630343)) (lf 8560081976655523119240) (lf 66526426767385) (lf 3506485)) (node (lf 46730922074131) (lf 3691405347) (lf 61029808136231) (lf 3359083)) (node (lf 6789122479188201341064) (lf 8388976669) (lf 15906668716) (lf 98966247473176)) (node (lf 11476983971) (lf 99135754527527676485877768) (lf 17114579134) (lf 102266661453876))) (node (node (node (lf 110512261111941) (lf 14227996756) (lf 110512261111941) (lf 110512261111941)) (lf 130304007577771) (lf 136903761928345) (lf 3547567)) (node (lf 99516339658901) (lf 11437512784544503578646) (lf 57731273498697) (lf 3408249)) (node (lf 1286173) (lf 140200551866543) (lf 1007735) (lf 94568469331996)) (node (lf 88253503491431971867082756) (lf 7315529805) (lf 3416479) (lf 109963377180726))) (node (node (node (lf 1187975) (lf 2080992) (lf 1187975) (lf 1187975)) (lf 7449600047) (lf 1826911) (lf 3211601)) (node (lf 47832447000599) (lf 136901614280857) (lf 62129453998121) (lf 11274616839)) (node (lf 4228112407) (lf 811075) (lf 2072789) (lf 17046929436)) (node (lf 30239724216359) (lf 5839151123) (lf 3522835) (lf 15033909306))))) (node (node (node (node (node (lf 1204357) (lf 138550948364346) (lf 1204357) (lf 1204357)) (lf 88859811120685952352403462) (lf 51132995510293) (lf 3408153)) (node (node (lf 1433759) (lf 17047519332) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 140202833862871) (lf 3424597)) (node (lf 84023517546408279781031942) (lf 1531963) (lf 128108608430249) (lf 12214919222)) (node (lf 14966595743) (lf 55531042086981) (lf 8121147495) (lf 11274813480))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (lf 26940786663433) (lf 999917878962077846) (lf 3375401)) (node (lf 14027202705) (lf 62126769446929) (lf 1876069) (lf 3375461)) (node (lf 48929945346057) (lf 8389091373) (lf 59930565189677) (lf 917511)) (node (lf 123705863954585) (lf 117661167575174) (lf 8255266875) (lf 109962706092076))) (node (node (node (lf 22541666230281) (lf 14362001487) (lf 22541666230281) (lf 22541666230281)) (lf 10994736874783114616866) (lf 123709622509721) (lf 3506487)) (node (lf 29138736029701) (lf 3557187621) (lf 131407277777095) (lf 3309935)) (node (lf 7969822190145161560200) (lf 35738356244527) (lf 61030076833839) (lf 109961363914776)) (node (lf 55528088969251) (lf 128107132035209) (lf 70926889525313) (lf 116560312827956))) (node (node (node (lf 7379454313395251101828) (lf 125358687682646) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1062946280693907596) (lf 1810525) (lf 3227975)) (node (lf 99516339626117) (lf 104465954168998) (lf 66527500755017) (lf 3539321)) (node (lf 121506572181645) (lf 1144019321196232862) (lf 1007699) (lf 10469531676)) (node (lf 99517413499043) (lf 647239) (lf 3211529) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 647232) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 12544200349672429617172) (lf 3522841)) (node (node (lf 3288473609) (lf 17047535718) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 17114587295) (lf 3359063)) (node (lf 100615985504407) (lf 105015911211163) (lf 1117020816129425608) (lf 1105984)) (node (lf 12819095703) (lf 117111478853765) (lf 7986798647) (lf 116559507521576))) (node (node (node (lf 73735) (lf 16912449603) (lf 73735) (lf 73735)) (lf 10920940892388331929608) (lf 66526426882133) (lf 3195179)) (node (lf 82814444134824463330082835) (lf 97318390276241) (lf 13134568226422340206660) (lf 3506533)) (node (lf 10330573011789929414664) (lf 8389140533) (lf 68727060930637) (lf 16912449543)) (node (lf 123705863905425) (lf 44535120453701) (lf 8658067565) (lf 15033794604))) (node (node (node (lf 79790579942186610048679940) (lf 16643981391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102815948431523) (lf 123709622493385) (lf 3244349)) (node (lf 46732801122309) (lf 12416622741) (lf 130857454854310) (lf 3441009)) (node (lf 10671595675) (lf 34638576148527) (lf 70926084186161) (lf 125354526933016)) (node (lf 55528357437477) (lf 8560262142083443769480) (lf 3195139) (lf 126455917625396))) (node (node (node (lf 95118293049477) (lf 138552827412566) (lf 95118293049477) (lf 95118293049477)) (lf 3288719399) (lf 1567320846287601692) (lf 3490121)) (node (lf 7822230220957683957892) (lf 104465886920854) (lf 62129454227529) (lf 3416479)) (node (lf 990879889489084556) (lf 35738356162593) (lf 679987) (lf 117658213859356)) (node (lf 99517145063557) (lf 62127843418185) (lf 3211535) (lf 17047142454)))) (node (node (node (node (lf 2483101701) (lf 15301640256) (lf 2483101701) (lf 2483101701)) (lf 127005875298467) (lf 1761367) (lf 3211553)) (node (node (lf 10805715085) (lf 138555109113976) (lf 10805715085) (lf 10805715085)) (lf 62126769446959) (lf 1013431976714698912) (lf 3539287)) (node (lf 6715326495144419672198) (lf 12550750362) (lf 7449976939) (lf 14228185172)) (node (lf 35736342749209) (lf 125357748953220) (lf 1693423836756623464) (lf 11275206696))) (node (node (node (lf 1122439) (lf 117661166649416) (lf 1122439) (lf 1122439)) (lf 101716168335497) (lf 66526426865737) (lf 3375413)) (node (lf 84672462880915) (lf 3959857203) (lf 1062977070777794724) (lf 3457383)) (node (lf 84122774184073) (lf 3557138461) (lf 110016824881924623630434348) (lf 85772107743256)) (node (lf 87650737709102135901454371) (lf 99135754527527676485877828) (lf 16980476124) (lf 138550008840236))) (node (node (node (lf 92918464454789) (lf 15034122324) (lf 92918464454789) (lf 92918464454789)) (lf 1417261) (lf 136904298930377) (lf 3350935)) (node (lf 99516339626131) (lf 34638307581975) (lf 1908841) (lf 3391859)) (node (lf 102815008776339) (lf 105015911309487) (lf 111225344864161882050265136) (lf 138548666662936)) (node (lf 55528894341157) (lf 1486246156383649858) (lf 3293443) (lf 17047126068))) (node (node (node (lf 647199) (lf 1835120) (lf 647199) (lf 647199)) (lf 4228243499) (lf 16980353181) (lf 3260747)) (node (lf 47830433718291) (lf 136901614297257) (lf 57731139051561) (lf 10201653272)) (node (lf 2214846491) (lf 565315) (lf 2040021) (lf 10469900316)) (node (lf 1368103) (lf 14027391120) (lf 3326223) (lf 12482895930)))) (node (node (node (node (lf 10000343173) (lf 16912449600) (lf 10000343173) (lf 10000343173)) (lf 8486322024707362447494) (lf 119311441649815) (lf 3178789)) (node (lf 11879456905) (lf 62126769446957) (lf 7181475939) (lf 3277151)) (node (lf 18143619768341) (lf 8389140539) (lf 1941613) (lf 1835143)) (node (lf 10625473221738958618640) (lf 98530627489893313900199942) (lf 16711884985) (lf 98967589650476))) (node (node (node (lf 1122313) (lf 136352864600136) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 123709622509781) (lf 3522869)) (node (lf 46731190509587) (lf 3691405331) (lf 108203214782563847118798918) (lf 3195245)) (node (lf 7969714099905612644488) (lf 11658630516849915559964) (lf 1957999) (lf 100065759117336)) (node (lf 93469629776035) (lf 99135754527527676485861384) (lf 140203706269886) (lf 12080119860))) (node (node (node (lf 92919001391241) (lf 136353669906516) (lf 92919001391241) (lf 92919001391241)) (lf 95119232770189) (lf 1827037) (lf 3178821)) (node (lf 117108525703317) (lf 11437512780695877238806) (lf 57731273498665) (lf 3424633)) (node (lf 2214830101) (lf 140200551866527) (lf 974947) (lf 98966515908636)) (node (lf 88255274414894044026257412) (lf 6241755205) (lf 3482023) (lf 116560447045686))) (node (node (node (lf 1302673) (lf 126459138850916) (lf 1302673) (lf 1302673)) (lf 11879702699) (lf 192420910841886) (lf 3244369)) (node (lf 30238650327059) (lf 833265998702641304) (lf 66527500509225) (lf 11275395112)) (node (lf 6375596055) (lf 1613893) (lf 2072757) (lf 94569274638376)) (node (lf 56628540153895) (lf 1744981) (lf 3211543) (lf 125356808634426))))) (node (node (node (node (node (lf 1335429) (lf 17047175226) (lf 1335429) (lf 1335429)) (lf 100616656707747) (lf 12544200349672429731908) (lf 3424537)) (node (node (lf 95668115996806) (lf 15435956326) (lf 95668115996806) (lf 95668115996806)) (lf 12819226791) (lf 123710025162911) (lf 3473749)) (node (lf 87421443301523) (lf 4228341811) (lf 136904835899561) (lf 12482723847)) (node (lf 10671579287) (lf 55531042021381) (lf 8121147479) (lf 11274838056))) (node (node (node (lf 13221798021) (lf 1835075) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 122060220711062) (lf 3408169)) (node (lf 7674638256168252833928) (lf 91882494582086001678942224) (lf 55531981545509) (lf 3391845)) (node (lf 18143619751945) (lf 8389091357) (lf 68727060930661) (lf 1106032)) (node (lf 88521223381137) (lf 126457260597382) (lf 2072701) (lf 11543371820))) (node (node (node (lf 40133852274697) (lf 1835087) (lf 40133852274697) (lf 40133852274697)) (lf 10994736881380318609451) (lf 136903762043081) (lf 3522871)) (node (lf 46730922074117) (lf 3557072917) (lf 128108608413863) (lf 3342703)) (node (lf 32437539397651) (lf 35738356244511) (lf 13503516619794991923246) (lf 10201194520)) (node (lf 55528894275619) (lf 7969930299079227113608) (lf 70926621089857) (lf 117659824472116))) (node (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 1062944631225090188) (lf 68725718556749) (lf 3342663)) (node (lf 117108525670533) (lf 104465954168982) (lf 66527500754985) (lf 3187075)) (node (lf 720662262378037388) (lf 4362592305) (lf 1007667) (lf 109961632350236)) (node (lf 99517413531813) (lf 778319) (lf 3227913) (lf 12214730806)))) (node (node (node (node (lf 89070240841860) (lf 14227767360) (lf 89070240841860) (lf 89070240841860)) (lf 127005875314855) (lf 121510599237829) (lf 3244315)) (node (node (lf 5435957257) (lf 16643981424) (lf 5435957257) (lf 5435957257)) (lf 26941189365801) (lf 1013431976714764496) (lf 3408215)) (node (lf 118208171548823) (lf 12752216234) (lf 1117020816129425576) (lf 13422362631)) (node (lf 14966579351) (lf 125907571875973) (lf 7986667575) (lf 117659019165736))) (node (node (node (lf 188423) (lf 2080835) (lf 188423) (lf 188423)) (lf 10920940892388331913224) (lf 48934106603545) (lf 3309867)) (node (lf 10134659219) (lf 97318457409680) (lf 13134568226422340206628) (lf 3539301)) (node (lf 10330573015638421454856) (lf 4362444829) (lf 68727060930605) (lf 16912539772)) (node (lf 1335331) (lf 40136939708425) (lf 8389501021) (lf 125355869110316))) (node (node (node (lf 79791760533807327459983364) (lf 16912449615) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 95669055742114) (lf 136904298930389) (lf 3326269)) (node (lf 86321931657363) (lf 101167217803412) (lf 127558852591782) (lf 3457393)) (node (lf 102814874558611) (lf 34638576148511) (lf 62129722499121) (lf 126454038577176)) (node (lf 29139809902597) (lf 8560262142083443753096) (lf 3227907) (lf 12080513076))) (node (node (node (lf 94567664820356) (lf 17047404630) (lf 94567664820356) (lf 94567664820356)) (lf 4228259887) (lf 16980386013) (lf 3162443)) (node (lf 1237015) (lf 101717107974313) (lf 62129454227497) (lf 3441021)) (node (lf 990878240020267148) (lf 4362477601) (lf 13651140118577370775602) (lf 15033663516)) (node (lf 125905424130181) (lf 62127843385361) (lf 3244303) (lf 12482773050)))) (node (node (node (node (lf 4630585349) (lf 15435874368) (lf 4630585349) (lf 4630585349)) (lf 127005875364007) (lf 103367511432038939215151174) (lf 3244321)) (node (node (lf 11879456909) (lf 17047683192) (lf 11879456909) (lf 11879456909)) (lf 35737416605737) (lf 1013431976446263456) (lf 3244381)) (node (lf 7895918115861830975622) (lf 4362559541) (lf 7449960547) (lf 14362001415)) (node (lf 18143888220177) (lf 125358554259588) (lf 1693423836756623448) (lf 136350717116456))) (node (node (node (lf 1237127) (lf 15034024008) (lf 1237127) (lf 1237127)) (lf 6789194545579406164104) (lf 48933972287513) (lf 3391797)) (node (lf 1220629) (lf 3557187603) (lf 1892455) (lf 3506535)) (node (lf 119307280507029) (lf 8389042221) (lf 139104127590573) (lf 92369177608216)) (node (lf 11208532131) (lf 99135164195684672269221896) (lf 17114710238) (lf 17047060524))) (node (node (node (lf 92919001325701) (lf 125358553464916) (lf 92919001325701) (lf 92919001325701)) (lf 7315267629) (lf 123709622395033) (lf 3440961)) (node (lf 117108525670547) (lf 11437260579116744491030) (lf 62129454243941) (lf 3252619)) (node (lf 12550660251) (lf 105015911309471) (lf 111225898279995991730552880) (lf 17046896664)) (node (lf 55528357404677) (lf 5436448837) (lf 3326211) (lf 102266795671606))) (node (node (node (lf 647215) (lf 16644833400) (lf 647215) (lf 647215)) (lf 4228243495) (lf 123709890928797) (lf 3342667)) (node (lf 30238650343447) (lf 136901614297241) (lf 66528037642313) (lf 10469212167)) (node (lf 2214846487) (lf 581699) (lf 2039989) (lf 136349911810076)) (node (lf 30239321546787) (lf 5839167571) (lf 3391763) (lf 116560715481146)))) (node (node (node (node (lf 11074084997) (lf 2080832) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 122060287959238) (lf 3309861)) (node (lf 14026940553) (lf 35737416572945) (lf 6778806307) (lf 3318163)) (node (lf 13745439023113) (lf 3959857197) (lf 62129722712165) (lf 15301640199)) (node (lf 10625612834976808796176) (lf 98531217785703672605851654) (lf 136904768684216) (lf 100067101294636))) (node (node (node (lf 22541666164741) (lf 138551887888456) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123400) (lf 119311441764553) (lf 3359031)) (node (lf 46732801122323) (lf 3959840803) (lf 108203214782563847118798886) (lf 3211631)) (node (lf 7969822190145161576596) (lf 11658900736126495326236) (lf 62129856929895) (lf 102264782405656)) (node (lf 1351717) (lf 114912455614661) (lf 140203706269886) (lf 12080144436))) (node (node (node (lf 110511187435657) (lf 138552693194836) (lf 110511187435657) (lf 110511187435657)) (lf 130303739125901) (lf 1810587) (lf 3195205)) (node (lf 99516071190661) (lf 11437512784544503480342) (lf 66528037642343) (lf 3449251)) (node (lf 6241394717) (lf 140200551833775) (lf 974931) (lf 100066027552796)) (node (lf 95119098552483) (lf 7315497029) (lf 3514795) (lf 117659958689846))) (node (node (node (lf 1433745) (lf 15301738596) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 15101321431) (lf 3342673)) (node (lf 47832446984211) (lf 1116994424628740248) (lf 128108608659625) (lf 11543830572)) (node (lf 6375858207) (lf 46734412161093) (lf 1876181) (lf 98967321215016)) (node (lf 56628540137507) (lf 51132995625029) (lf 3227927) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226e27584d9110d 0x226c43e84df10fd 0x8042a184be90fb 0x6ac0d180869137) (w 0x17ac3738630913b 0x227e37686368c63 0x1bb436d48a18db6 0x19ca452c6eb1147)) (q (w 0x41ea85cf0dae 0x1f403f8362914f 0x22ae37686829153 0x1aaa456c5e10cb1) (w 0x12bc31c88af8da2 0x173e2e885ce9163 0x1ba42f645d18002 0x22ce00080790b9a))) (q (q (w 0x22d636e86df0cad 0x1ac245bc6f10c7d 0x22ee35288b98de2 0x1baa45ec8b70db1) (w 0x6e412946eb8dda 0x1a220dcc26904ca 0xdf420545df8bbe 0x22fe2f086e48d13)) (q (w 0x176603c85d90be9 0x16c22fac06b04d1 0x15ac16e48c188ca 0x178a461c58d097e) (w 0x1e402885eb0dce 0x1b4e369856e80a3 0x18ea462c1ad010d 0x1bb4302463b8bbe)))) (q (q (q (w 0x23262f0863c918f 0x1b62465c1fd097d 0x1b7c36e48cd9172 0x191e2f08646919f) (w 0x45a468c10905cd 0x234e17282e9031a 0xf542f686e90ce1 0x1bc430148d580f2)) (q (w 0x235e095863f8c7e 0x1892364c6f10d91 0x12142db48d9916e 0xbec17c879691b7) (w 0x15f42c1885e85f7 0x237e17c878491bb 0x1aa2470c709001d 0x1c5404346a98dbe))) (q (q (w 0x2396216859691c7 0xbe43de48e78b8e 0x23ae45586da91d3 0x1ba431648ed8816) (w 0x23be1d184ce8c5b 0x1652478c4650b69 0x171c1b98659117e 0x22d645a83728cb3)) (q (w 0x102a32cc4eb0cb1 0x23ce21688bf87ee 0x1a9a47ac3970795 0x228c35348f78dda) (w 0x23ee2ee863891f3 0x21a47ec20705d1 0x240613f88ff8306 0x240e35586d10d0d))))) (q (q (q (q (w 0x241624d84d90961 0xb22483c2b30591 0xe8c21149099192 0x24362e387ce9217) (w 0x1b82487c6db0b25 0x1aac2ca89118bba 0x244e107823c8d57 0x241a48ac36105cd)) (q (w 0x245e2c485951142 0x21a48cc1e30479 0xcb43da491b8506 0x934131491d8652) (w 0x24861968754923f 0x21a31dc63b0815 0x1b2435849238416 0xca418b87a08d63))) (q (q (w 0x24962e388748d93 0x249e3ae81a90f91 0x204a494c57b0ef1 0x161c431492b8352) (w 0x24be2be8754925b 0xb8e105835505c5 0x2252498c35905cd 0x60c48d49338afa)) (q (w 0xb9a48dc311062a 0x6a409e493586ae 0x24e61268314926f 0x124a49dc5c70e4d) (w 0x77c11b493d890a 0x25060a58086927f 0x207a4a1c4850b75 0xd740434945890a)))) (q (q (q (w 0x2324483494786b6 0x60c2dd887a9293 0x102a0c2c1a5030a 0x1eb24a5c5db0d06) (w 0x20124a6c8790662 0xd54187494f8632 0x19c633883d492a3 0x25424a0c24b1281)) (q (w 0xd5c18849518496 0x254404389538296 0x2556126830e92a3 0x1a1249bc457126d) (w 0x2202342c6ef0dbe 0x166a4abc7d103a2 0x684043495989fa 0xed24aec1a712b7))) (q (q (w 0x10624afc3b9011e 0x22c1b9496187ee 0x11842df4963811a 0x14141d249658622) (w 0x1ba42e649678752 0x8040ff88b292d3 0x25ae16d82d901fe 0x242a4b6c49b095d)) (q (w 0x19bc1ea496f8222 0xe8c20f45cb8b96 0x19be214843b0ece 0x1cd44b8c1110841) (w 0x1d8a337c4290cde 0x19bc2cd89738b8e 0x1dcc3b6875f090a 0x1dec2c285870b12)))))) (q (q (q (q (q (w 0x16544b987748cdf 0x25cc337877492e7 0xe341e5466f8ede 0x83c267497380b2) (w 0x1dcc26f877492eb 0x25e6086808692ef 0x1dd4275857f0ee1 0x107a4bdc42d0ed6)) (q (w 0xf341f98087090e 0x1dac21c873500c6 0x1d64267820d0afe 0x1be427584f90ee2) (w 0x25f61d1842909aa 0x1dd24bfc47f083d 0x25dc4bd876d12fa 0x15e43bc497b8ede))) (q (q (w 0x16244bec5970b82 0x1d64267820f0ebe 0x1dd427584f90ee2 0x19bc4bd866f09aa) (w 0x25f24bbc66f12ee 0x1dcc1d1876d0b0e 0x1dd427584df0ee2 0x25de337897b12ee)) (q (w 0x1dd2087c10f0841 0x19bc4bb876709ee 0x17c436186528cdf 0x25de03c83530ca7) (w 0x8aa346c6f10d19 0x8a24bdc1fd09d2 0xb624bec4dd03fa 0x166a4c0c58d03fa)))) (q (q (q (w 0x44417449838876 0x6960d288c4930b 0xed429e839909a5 0x1a8c30548c58aae) (w 0x166c095860b8dc6 0x260c305812c930f 0xb62305c04b0876 0x19d24c1c1fb069a)) (q (w 0xb922e9c3d50ba6 0x25bc3f64675840e 0x26262c28589111a 0x10d44c5c4e50b31) (w 0x324205498d8b0a 0x26462c2888c931f 0x10dc4c9c04b0261 0x265e08882e6932b))) (q (q (w 0x102a4ccc381117d 0x2676258899b8ad2 0x267e1c084ed0965 0x12b24d0c1110845) (w 0x23dc31349a38936 0x231e4638682934b 0x1a0e34186a71339 0x224a353c5c70b35)) (q (w 0x19cc1ea49a78b8e 0x26a62c487ec8ce7 0x157c25889030815 0x176c36d85990aba) (w 0x23ac20445db8d06 0x1a0e2c383f70b32 0x9424d5c20f05c9 0x22f42cc427d84fa))))) (q (q (q (q (w 0x19e437385ea935b 0x177431449af80f2 0x244648886288bbb 0x18322f6c5ed00f1) (w 0x22842cd45e18bc2 0x1b7c303460d8592 0x18c631880788c0f 0xb6a450c39b0981)) (q (w 0x234a4d8c0fb0b1e 0x7d411649b3840e 0x18a647d8628936b 0x23ee164856d0811) (w 0x241a4d1c3811345 0x3cc45949b783a2 0x159420449b981ee 0x26f61d1897e9377))) (q (q (w 0x229a4dfc4550b3d 0x12b24e0c4a10946 0x32409849c39206 0x271e1a082ec938b) (w 0xba4173828711fd 0x272615982dc91ff 0x272e2cf857705f9 0x27360e884ef045d)) (q (w 0x207a1eac67707a9 0xcac40f4677865a 0x10824e8c77b139f 0x163c3f649d38886) (w 0x23ac20349d590de 0x179e36b85e691d7 0x1b7636e86df0d99 0x1b7e2c384eb0b25)))) (q (q (q (w 0x2330c6d70cc1 0x5c22e4c6e70b92 0x5aa4ebc06b034e 0x9340de49d9829e) (w 0x2776126826093b7 0x20624efc4350bb5 0x1c2404349e18b82 0xdc01d84268e13)) (q (w 0x279627c859493c7 0xfdc20d49e78b82 0x27ae2b2840693d3 0x1b624f6c05d014d) (w 0x4440a149ef8d1a 0xd7c1b0808693e3 0x27d607782ea93e7 0x3b222ec45d083d))) (q (q (w 0x42409d49f78046 0xb94086892293f3 0xfdc20449fb85ce 0x12d60f584b493fb) (w 0x12c2085c10b0841 0x1d8a200c5690802 0x27fe409833908e2 0x18a616486290451)) (q (w 0xfdc21688eb0b2d 0x280e23887609403 0x1f7a502c06b02cd 0x992503c5870b12) (w 0xacc4c04a099282 0x28360e887ae9417 0x1e22f8c6c30be1 0xa4c15183510ca6))))))) (q (q (q (q (q (q (w 0x194e1d1842486a3 0x1b0e1f5853d0aad 0x1e42f586e70c25 0x283e27885988c27) (w 0x164a508c24d001d 0x21fa509c58509be 0x22942d84a1583a2 0x285e0318144914b)) (q (w 0x109250cc9f3103d 0xd6440f4a1b8222 0x1d8a50fc7ef143b 0x17044494a218672) (w 0xdc01c82ec9447 0x44e08982e6944b 0x5aa513c947103d 0xc341304a2982a6))) (q (q (w 0x6fc4834a2b82da 0x1ac4eb8a2b016e 0x1b9432d863d144e 0x162438689ff0b2e) (w 0x25144084a2d9256 0x2516214842d0926 0x28b4517c3230fdd 0x27fc409892b128a)) (q (w 0x173c30749458fb2 0x25122e7c1490002 0x96418a460f93c2 0x25160c1818902da) (w 0x284516c15302d9 0x25164a2808700d6 0x27fc517827f0e1a 0x41c05a460f8c1e)))) (q (q (q (w 0x21c007814b019e 0x98c036824b049a 0x2dc514410784d2 0x9a403581069453) (w 0x3c0df89dc820f 0x2dc06780d9120e 0x9824eec06b13ae 0xc3a4a0c16d1282)) (q (w 0x41c4a0825f84be 0x20540f583f31283 0x13ac3c284991016 0x16544f38429086a) (w 0x228c518c70d0b2e 0x27fc4ee88190c6e 0x18de40985890e1a 0x196c31e8a290591))) (q (q (w 0x6fc40c8a310dca 0x27fc40986371282 0x18de15985890e1a 0x99406780d91421) (w 0x5b2132c06b13ae 0x97418748a39412 0x41e08382651146 0x33c06c8955001d)) (q (w 0x28bc495863684cb 0x9940b8463793c2 0xc3a132c70d13fe 0x24ac132425984b2) (w 0x1b4a132c63704b2 0x99451746378de2 0x289a132c7d90c1e 0x241c0df8a2b00d6))))) (q (q (q (q (w 0x165c372865b0c7a 0x10e42c4870d13fe 0x183e3a089e10192 0x204c44e835b103d) (w 0x2512307c70d0c1e 0x1c344ff860f04fe 0x183e0a7831084ff 0x9a4126806d001e)) (q (w 0x227440946d384c6 0x98451688a38496 0x241c0df86d304be 0x165c372865b0c7a) (w 0x10e42c4870d13fe 0x25064f087410192 0x96c189c1530625 0x96c451826684b7))) (q (q (w 0x196c31e8907037e 0x10e42c485970dca 0x278438682590192 0x9fc4a08259145a) (w 0x994517874113fe 0x166212dca210fb2 0x15ac164426589fa 0x287412d427f895e)) (q (w 0x97e12f8a2c8c7b 0x1c344ff863d020e 0x24ac51041079442 0x3aa083ca2f020e) (w 0x5c40b68023029e 0x21c0358a2b0047 0xb0c517835506ae 0x96c38689ff07fa)))) (q (q (q (w 0x97c3694357820e 0x8c12e831284bf 0x1d8c1ab8a2f04be 0x27fc1fe82c30672) (w 0x2862011c1070e1a 0x96c38688130356 0x8e19c87630046 0x8c083c1530621)) (q (w 0x8e51783390ec6 0x28b212ec63d145d 0x9744ff802304b2 0x1fba12cca21145e) (w 0x96c386832312a2 0x8e01182590142 0x288212cc0a11201 0x1bc432440238046))) (q (q (w 0x1b8445784b284b7 0x97e29e84be84bb 0x8da189c1fd0455 0x94c130435780aa) (w 0x3ac00381e904a7 0x18f60b681710162 0x16fa2e6c5cd0001 0x25a42fe46498a7a)) (q (w 0x17c403c45fd8002 0x1062300c6010be3 0x12fa369c3f701f6 0xfcc04348a38936) (w 0x16f436184949203 0x86601c82189283 0x87210dc0390435 0xdc08a421d8072)))))) (q (q (q (q (q (w 0x46601b8118822b 0x19208bc037022d 0xbc0814065806a 0x41601781048207) (w 0xe721f8c3e307e1 0xcc1cf439d8066 0xe8601983a0873f 0x13a026c02d0099)) (q (w 0xdd41c4404f805a 0x11f61f3847c8713 0xe2a2a3c3e90a8d 0xc4101438b86ea) (w 0x81601882048407 0x25ca4a2c4d912d9 0x13fc25a496988a6 0x226e2c6889a896b))) (q (q (w 0x2712473c58711cd 0x10bc369496d8872 0x14601680508da7 0x2702341c42d0d05) (w 0xbc4dc497386f6 0x270617989fa9373 0x25aa1a8c2a106a1 0x175c000496b8b16)) (q (w 0x62ea80008baf 0x1e22eac5ef00f1 0x17cc03c45eb8bd6 0x17be2fb80ac80f3) (w 0x2b22f9c5f90159 0x186c0da40ad8bf6 0x146e35d851a836b 0x6d22b7c6d50add)))) (q (q (q (w 0x1bc428d41b58de2 0x17de368866a8a37 0x1b3a2fcc6d10d69 0x1a8c33645fb8da2) (w 0x19ae35186928c37 0x192a2f9c6a30be5 0x1bb42f7464b8dda 0x15be376856e8bdf)) (q (w 0x2b2315c65b0c55 0x1b9c2f540ad8cb6 0x196e374865e8bd7 0x173232fc6e90d79) (w 0x1ba433845cd8dd2 0x199636b86648cdb 0x22ffc6d70bfd 0x1a7c03c40018d3e))) (q (q (w 0x17a632a85e880f3 0x193a311c6550c45 0x19542eb464f8caa 0xe761bb839c8baf) (w 0xe821cfc377073d 0xf941ce43a186ee 0xe7e1f2839e873b 0x3a1d0c3e50741)) (q (w 0x1c4400746558076 0x1a4e37f800e8ce3 0x3a34fc6fd001d 0x1c8400746a38e66) (w 0x1aee37c800e8d6b 0x3a35ec719001d 0x1c0c00746cf8e2a 0x1b56386800e8da3))))) (q (q (q (q (w 0x3a36bc72b001d 0x1cbc00746e78dea 0x1bb638e800e8dd3 0x1b4a378c727001d) (w 0x11244c446d38b1e 0x182e27e860a8df3 0xb620acc159001d 0xacc16d46ff8566)) (q (w 0x1e4c29387948e2b 0x1e4e24f86368e4f 0x29a4c4c49d0c6d 0x85435149c580aa) (w 0x10ec42049dd9322 0x227c32049fb8eae 0x1b9c21986bc9413 0x286629c82689423))) (q (q (w 0x21c02e82ad046d 0xba4172810d06aa 0x235250ec1df040e 0x982290c2950a42) (w 0x2cc08c4a2180d6 0x7041154a27830e 0xa6c2ac4a2983ee 0x28be2bb87d29457)) (q (w 0x7dc4dc4a318ae2 0x11ec33586d29467 0x7ec5194a358c8a 0x28de18d88049467) (w 0xe642124a398ef2 0x21b422188789477 0x28fe295899e947b 0x1b5a520c3171009)))) (q (q (q (w 0x1f42521c0e501aa 0xfe42044a458afa 0x292601f822a948f 0x4c409580451371) (w 0x12c27d822e9497 0x9140a4830a89f7 0x1e42f8862f0c22 0x91650482c88293)) (q (w 0x2672308c5791101 0x126c260462f8702 0x16340fe84dd1413 0x1754332839e949b) (w 0x29462b98882949f 0x16ea529c3eb0929 0x154a52ac5b70516 0x16e428e8a578a7a))) (q (q (w 0x1f244a187d494b3 0x2bc08b4a5b8682 0x297617282e9031a 0x16ea52fc1cd095d) (w 0x13742574a618902 0x17e431c4a638936 0x295e52b85b894cb 0x4b2533c04b1399)) (q (w 0x2002534c02f005a 0x7245064a6b862e 0x283607782ec8393 0x10741744a6d83ea) (w 0xb242b6898e94df 0x1abc35688c90bbe 0x14f42dc4a718962 0x12ee25d855294e7)))))))) (q (q (q (q (q (q (q (w 0x29d628f849d095d 0x15f43e883171035 0x207253bc5711006 0x20143e98a79862e) (w 0x29dc44a857714f7 0x29f60f882ce94ef 0x19b253fc37d0051 0x29d42598a81870a)) (q (w 0x18dc253840a9507 0x7140e985cd07f2 0x29d4540899c950b 0xe1c2e64a81950a) (w 0x15b415f82c10816 0x100431b4a819502 0x2a1615f81c5093e 0x412543c613033d))) (q (q (w 0x17f61fb83f90bfa 0x2a2614f819b06e5 0x102a545c5791109 0x1022546c37906ea) (w 0x1a642364a8f82be 0xf742054a918ba6 0x6c1174a938812 0x9e42ab4a95807e)) (q (w 0xafc3c9838a952f 0xf542e585d70cba 0x8a425585528f27 0x2a66149827704f6) (w 0x13e415088b50b35 0x17c42a085d2916b 0x103254dc46d0d32 0x22d21ecc3d907ae)))) (q (q (q (w 0x155a1a3c347032a 0x4ba54ec3e307d2 0x130254fc02f005a 0x12c1154aa18946) (w 0x17b42a086729547 0x1b9a552c5cd0ba2 0x8b2553c0d501ca 0x2a42554c229002a)) (q (w 0x2aae2048a919526 0x2ab6022819b0261 0x2abe06a80e511c1 0x9fa558c1c5095d) (w 0x147429b87fd03a2 0xa6c15087a28a6f 0xad40e882c89567 0x2ade3de8815156b))) (q (q (w 0x221255cc5890f71 0x125255dc7d5156a 0x15643e483eb0902 0x2af628e82a1062e) (w 0x16d42bc8abb156e 0x1b842fd86e51192 0x15f421c84f90b36 0x16d455e87bc956f)) (q (w 0x2adc064857d0faa 0x13e42cd86e10bf6 0x2ad443f4ab78872 0x166c37288c90f9e) (w 0x2ad62bc857d0872 0x15e455a84f310fd 0x25862c38960956b 0x2ad249ec4411279))))) (q (q (q (q (w 0x15f43e74ab5956e 0x2adc55a80c91577 0x1140cb8130956b 0x2ade14c822e832f) (w 0x32429b81c904fd 0x15e42be87fd0f76 0x232447b85b50a3a 0x13e42cd86e50db6)) (q (w 0x29dc55a88010872 0x1cec18b87408393 0x7260e4873f0afa 0x23743e28317101d) (w 0x2a920e4c1c90fee 0x15641ec8a9b148e 0x9e42f6427f8aa6 0x2a5a29bc5531506))) (q (q (w 0x19b433d85ed07e2 0xfc229bc5370a52 0x156413c89af935e 0xb042e84a978aa6) (w 0x161425c81f90c6e 0x1e42ea86c50a8e 0x2ec20541f984f2 0x12ac1ea85d707f2)) (q (w 0x261a25cc5290a3e 0x1b1621c80bb01e2 0x29d454185290cd9 0x2a6e1a782da9507) (w 0x2ec0638a850ba1 0x2a062ea85ed1502 0x2a5a536ca6d0459 0x8bc2598045070a)))) (q (q (q (w 0x14ac0e684fb0452 0x15042a94ab58536 0x16941c283d4957b 0x127c0e28a850962) (w 0x2a162ec85d50ba2 0x271e54489c70601 0x2afe11781b10459 0x8b2560c5811105)) (q (w 0x20fc28a804b03f2 0xfac22085570ab2 0x21e424284950926 0x161c205886d152a) (w 0x20b4396855b0abe 0x22ac31586d9109e 0xd1c37085fb0db6 0x1b942f08aad0542))) (q (q (w 0x7e644c84390b36 0x15942d28a9307a9 0x22ac36c85d91502 0x2ab41a386db11ee) (w 0x10e42cd86e50bc2 0x71425c827e9503 0x14dc114427f8542 0x22ac315827f14ea)) (q (w 0x1b842fd86db11ee 0x2ab4150831b068e 0x10e42cd86e50bc2 0x102c0fd85fc84ff) (w 0x13ec1c0822d038a 0x18ac13f804b0c16 0x166c36d88ab0dca 0x9fe1508439068e)))))) (q (q (q (q (q (w 0x9fc01f81d3045d 0x166c372862b1502 0x7e456082a10872 0x1f4c427882d0e5a) (w 0x1d544028891062e 0x124c22083f483f3 0x1ac43c8485092a 0x213c3968ab50f6a)) (q (w 0x17ec36d88f70c56 0xc6c3bc83470dc2 0x161c43688991122 0x9fe21c859b0dca) (w 0x13ee24481891281 0x7d407789c7059d 0x8bc116812f037e 0x9ac54280450336))) (q (q (w 0x20b439684fb010e 0x2dc150872f109e 0x22643aa80c70176 0x9fc3da806b10f2) (w 0x5c42c08883156a 0x16440fc80b702d6 0x22b436c884f0e5a 0x1b6c47b85e10c56)) (q (w 0xc5c3e986e10bf6 0x1de41a3859b0dca 0x201421c88910636 0x29b409741f98eaa) (w 0xd1e0cd85d484ff 0x29dc0e481f910bd 0xb6451982da83f3 0x7040fb822889f7)))) (q (q (q (w 0x14de54988a68383 0x7e60e481f91039 0x7240fc84f91121 0x14fc25e41c994ee) (w 0xc5c2be877e83f3 0x1dfa2fec7990f0a 0x1e0a4a0c783062e 0x1a222fec1c90bfa)) (q (w 0x15042f54689816e 0x19e42e8866d01e2 0x154c1f8867d0cf6 0x1b143c940f18ab2) (w 0x12cc2ae856911aa 0xa4c11384af14ea 0x4c401f804501e2 0x178436c8995130e))) (q (q (w 0x17ec36d88f70dca 0x3c621c859b0dc2 0x2a1c30a85410cd9 0xfe42f74541833e) (w 0xfc33e85d10582 0x5d4305812d07e2 0x154c049854102ee 0x1b942f086db0ab2)) (q (w 0x10e42cd86e10bf6 0x17ae24f8ab08a83 0x2a7c4558a8d01e1 0x23dc2f586e50bc2) (w 0x3c621c859b0db6 0xdec2f7c49d114d 0x2ec0638405095a 0x1b942f08a9f01e2))))) (q (q (q (q (w 0x166c36d88f70bd6 0xfa42a840f18872 0x119c078899587c6 0x1bac2d185270b62) (w 0x166c37085fb0db6 0x19e41f840f18872 0x15a42f987928cf3 0x29d4259856b0aba)) (q (w 0x4b401f8227095e 0x2a1c0bb81750c16 0x2a342a082930546 0x178437186d914d2) (w 0x23dc2f588ab0dca 0x89e21c859b0db6 0x101a1c5ca950715 0xc2a2a0c37906ea))) (q (q (w 0x16c20bac17902ea 0x3c22f9c4670a5a 0x203440a8527044e 0x166c36d86eb0be6) (w 0x12b2078c5a30872 0x1c2c40a85eb0bde 0x39437642279012 0x20ca2f7c76f01aa)) (q (w 0x160429c47938876 0x29a61468552938f 0x31c2028581044d 0x4c2113c80d0176) (w 0x160443f4a778122 0x2a162c088849503 0x1ef2154c6330551 0x1d32319c31d0646)))) (q (q (q (w 0x74c4ce4aad8b02 0x267647b88ab070e 0x3c2558c2d50459 0x119c11383270b02) (w 0x1bac2d1831d0b62 0x10e42cd86db11ee 0x3c62fe831d1032 0x149c113c5811029)) (q (w 0x1d9446a4ab5863a 0x127c2e84ac38dee 0xc7440c4ac58ce6 0x3c62fe80f1156a) (w 0x1dc255ac2931579 0x15a42604abd8b02 0xae407b8a9a958f 0x260e15c89829537))) (q (q (w 0x8a2564c49d0959 0x15ba565c27904e2 0x15ba160c2c107f2 0x1b3a15fc2bf093e) (w 0x203a566c0e501aa 0x3c42fe8acf863a 0x2b461a0894281e3 0x17f4078831d0e81)) (q (w 0x1ff2078c5fd0c66 0x201a569c5270b02 0x1fec24a87fb0902 0x1fbc150855907d6) (w 0x10e42cd86e10bf6 0x2b4c078873f0fee 0x3c440080f10bfa 0x2b5e24e8a5e95ab))))))) (q (q (q (q (q (q (w 0x1fba56cc3f90815 0x2b543dd8adb865a 0x16f2078c5fd01e2 0x11044de4ad58682) (w 0x13e42798a80937b 0xc8c3e74a8181e2 0x3c42fe8a8109f2 0x3c607884f91002)) (q (w 0xd3e1a7834d0ba9 0x17f63e085010f99 0x27f228bc5170c6d 0x10bc45f49fd885e) (w 0x19163358644917f 0x2a062568569080d 0x231e20588c70259 0x8b256ec5fb0ab1))) (q (q (w 0x121420f4adf83fa 0xaec15e85cc95c3 0x3e407a88b295c7 0x2b9617882e881f3) (w 0x25e2292c52515ad 0x25e617282e7042e 0x124c24c84891201 0x29c60e88a709203)) (q (w 0xb2256bc32b1039 0x29c42b585690c76 0x110c570463b83a2 0x93e0dd824e94e3) (w 0x19164d886450da5 0x93a573c1d90591 0x198c1ce424f8502 0xfe426082818b9a)))) (q (q (q (w 0x16e2574c55f07ee 0x18ca144c2870512 0x1eea575c7ef0aee 0x1ada576c32d063a) (w 0xbbc4d946b78cd6 0x2bbe4a187f89367 0x152a31dc0c90c75 0x12042dd85b70516)) (q (w 0x1ac635884bc95e3 0x13ea579c52b0aa5 0x298a57ac56d0abe 0xa3411b4a6383a2) (w 0x3bc2124af7807a 0x2bee1fb841695f3 0x2bf63dd81d10ff9 0x2bb246bc8d70e29))) (q (q (w 0x22942c94aff8aee 0x94a452c55d0ac6 0x8a2129c1e900da 0xa84580c4ef03a2) (w 0x2c1623284089607 0x16c231dc3810c75 0x25d2583c4ad0ac6 0x17e43434b098a06)) (q (w 0x25ec1d784c09617 0x167a586c58d03fa 0x2ac40974b0f8a06 0x1732558c5e10c56) (w 0xb7a588c0bb018e 0x229a46cc22d11b2 0x272a589c523038a 0x88c09649cb88aa))))) (q (q (q (q (w 0x7ec0fb88b2962b 0x1a6e34d847c962f 0x1486152852d0a41 0x15c44028aff0fdd) (w 0x2c6e46684c29633 0x12fa58ec8f90b31 0x2c7e4c081fd0ad6 0x1652590c14d08c5)) (q (w 0x1562591c58509ce 0x1ff2592c08d011e 0x2c6440184eb0af2 0x171c4004b279002) (w 0x1ff42c08aec9653 0x1fbc58c880309d6 0x2c9c4024b2b9002 0x7442594b279656))) (q (q (w 0x2cb60e385d09657 0x9c6138826d097d 0x2c644018b290b35 0x5140c081409653) (w 0xbcc08681428303 0x2b861d18ae0965f 0x12ba489c2f31225 0x19741c44b3191f2)) (q (w 0xe044ef465d8b92 0x2446488859893bf 0xcac3f74b338452 0x2cde28e88f0966b) (w 0xba2562c49d1589 0x7d411b4b39826e 0x15ac59885989677 0x15a42564b3d8ac2)))) (q (q (q (w 0x2e41644b3f8816 0x16c205cc1d1056e 0x2c5416e42b79376 0x2d060588462962b) (w 0x1af432a8037084d 0xf0c1d24b43801e 0x78c32a84ce8787 0xce456b4b4583de)) (q (w 0x3415681f295af 0x234c11e823f000a 0xec174841d0786 0xba40c680870b3e) (w 0xb94266828b0076 0x83c2bb857312ea 0x27411e41f38a06 0x27dc0a243c38472))) (q (q (w 0xe9411f845b04b2 0x7cc084811100ba 0xa2c0c680870786 0x133417482e50076) (w 0x83c2ba857712ea 0x13d431d41f38a06 0x740a14259886e 0x1940a1401d827e)) (q (w 0x116e10a82e8883b 0x1f1231dc187022d 0x12fa4bac5750aee 0x12ba4fbc49b09ae) (w 0x149c26bc49b09ae 0x1ad406a8770968f 0x2d2e0f782409693 0x2cc31d4b4d80b6)))))) (q (q (q (q (q (w 0x2d3e10782e88c77 0xe3e02d838f0791 0x106a1e4c2ad0be9 0x7a41204ac7958e) (w 0xb925a8c2ad00aa 0xba25a9c20b06be 0x15425aac0370072 0xe417546b18d62)) (q (w 0x152c2dc4b57806e 0x19ae33586ac96b3 0x16e25adc5c51025 0x3945a44b5d86b2) (w 0x29bc1d24b498ee2 0x29be584820f0076 0x2d7e174818d05c9 0x228626d849b1141))) (q (q (w 0x28225b0c14f02dd 0x14ac26b4a0989b6 0xd5417244d783aa 0xec1d24b638416) (w 0x234e5aa88d2874b 0x133a25cc1c70971 0x14144774b6589fe 0xd5e0f4835696cf)) (q (w 0x2d925b4c3810815 0x136c2574b65841e 0x195c1b94b6b8936 0x1a86350847c8caf) (w 0x2dc0a04b6d8bb2 0xee420580ef007a 0x1a3430d85df0836 0xe0425886a50d5a)))) (q (q (q (w 0xe6c1fb849b09b6 0x2c2c205441b8856 0xe6c21583810982 0x27422efc49b07ee) (w 0x91416e46ad8352 0x8a2122c2b30192 0x7e2271c4e30542 0x175c33383d5073a)) (q (w 0x2a2c44c41f987f2 0x53c35149d1865a 0x2a2e0b8816b00da 0xe9a401cb191005) (w 0xec1d443a78076 0x259e01d89668753 0x2b32553c0db154d 0x27744d44acd81d2))) (q (q (w 0x2586216896093bb 0x7ca575caff15d5 0x14245a641f385ea 0xe3e284838e95ff) (w 0xd5a4d1c4db1345 0x16242ca4357855a 0x2c6627f8b449617 0x23fa4b7c44912dd)) (q (w 0xbcc50e48ff96aa 0x72610f81c8943b 0x26ca561c7691585 0x1c12949b3801a) (w 0x19761ba865c84a7 0x2c7a07cc02f01f1 0xde457a4b1f8b1a 0x2c5e0188b1695eb))))) (q (q (q (q (w 0x2a6220dc58b0835 0x13a45864a9989de 0x2a961f48aa4961b 0x2aaa574c56915d1) (w 0x2a7454b4aab87ce 0x28062c38a00952f 0x22d250ec00b1439 0x2c4d948b58b8e)) (q (w 0x2ba61bc8ae89367 0x152a555ca8d1555 0xc454b4b4580fe 0x2d360a98462952f) (w 0x7f44db8a650981 0xbb2532c49b0b1a 0x137453242898512 0x17e458684b094cb))) (q (q (w 0x190432188f70bba 0xacc2c681fd05ba 0x276a586c1d10936 0x7c43744b6f83be) (w 0x18fc16d4b7183ca 0x11dc22684988c7f 0x184e309819c96e7 0x2dd624284450925)) (q (w 0x2c7624d8b1d14bd 0x70e0e781c30ba1 0xb940de828306c9 0x170c2ca436596be) (w 0x2de6125826096ef 0xada5bdc8ab11f5 0x1b9215bc8ab0dd6 0x10d459f49099212)))) (q (q (q (w 0x2dfe2788b7d8702 0x279a5c0c1bf059d 0x1aa446784af0aba 0xadc36d4b8389f2) (w 0x291a5c3c59b170b 0x31c4ce4a478176 0x2e260648408933b 0x32457384b90591)) (q (w 0x2e2e59e82c88973 0x12ca49cc1531271 0x13bc4434b8d8a4e 0xacc4d8488789ba) (w 0x1e441508874971f 0x1f3c150877e9723 0x223c29388949727 0x28543e74b959102))) (q (q (w 0x23e44824a158f2a 0x2dbe1048b6e972f 0x19e25ccc32d0fb1 0x19ec1f846798b96) (w 0x2fc2e64b9b8b9a 0xbdc4c245418a82 0x15ac2ae82d8973b 0x2e8647b8a62973f)) (q (w 0x21725d1c5c5103d 0x2e963c6885709e6 0xb5a5d3c0b7056d 0x2e3216bc2df0ac2) (w 0xb7e27781d3070e 0x2ea616b81230459 0x224a5d5c0db059d 0x5ec0954ba39746))))))))) (q (q (q (q (q (q (q (q (w 0x115422183a4975b 0x2d7c5b18086975f 0xaf407982dc9763 0x136435589449767) (w 0x2ed605582dc8d57 0x16625dbc1d10455 0x97621a838104ba 0x17525dcc1fd05ad)) (q (w 0xba25ddc04f0bce 0x127c0da4bbd8212 0x101c34285b0977f 0x13a342c3810a4e) (w 0x5745474bc18bce 0x2a3e0e88b8a82bb 0x105a5e1c06d02dd 0x13ac5854bc58736))) (q (q (w 0x430f81da978f 0x187e2eb86668003 0x263a5e4c08f0aad 0x15ec44a4bcb8702) (w 0x29bc2cf4bcd865a 0x11cc3bc4a6f85ea 0x8940974bcf90be 0x7d428088ee844b)) (q (w 0x13bc12c8629107e 0x23be064856103a2 0x12c25e8c32b0ed9 0xe641dc49a5934a) (w 0x14ac2778a5e97a7 0x2f5627784ae94bf 0x16d42bc851d1102 0x157452f4bd78aba)))) (q (q (q (w 0x2f662388b4c94bf 0x13bc29388b10591 0x22c62ae856103a2 0x270e5e583811385) (w 0x2f6e04f80a5047d 0x104a4e1c4371385 0x11d43b74bdd86fa 0x19dc44c4bdf88de)) (q (w 0x2f8e196876297c3 0x41a5f2cad70ef2 0x2bac53c4be786b2 0x1e8a53cc5911006) (w 0x2bae48e881d066e 0x2fa63f5858f10d9 0x16ea5f5c0c91161 0x117c0b84bed8916))) (q (q (w 0x250c43c445f82ce 0x1f642c7881097df 0x1faa5f4cbe9065a 0xcb44094b999732) (w 0x29825f9c87917e3 0x162c4454bf58682 0x2fe62c587de97ef 0x219a5fbcbf710d9)) (q (w 0x2fe25fdc7e50b1e 0x162c4314bf98b1a 0x11942094bfd90e6 0x20442c5881697ff) (w 0x2fe65fc8bfa9803 0x21b25fdc48b083d 0x2d144f94bef97de 0xec24289430b6e))))) (q (q (q (q (w 0x2f2e21b8bca9807 0x3016445858d0fd5 0xd64173863b0621 0x2dc1be8bfe980f) (w 0x21ec23c877a97ff 0x203c5f588149813 0x301c53c4beb903a 0x22c44494c0797d2)) (q (w 0x1e6c44288610192 0x15d42b985711132 0x29e45f38be49163 0x2fae5f5881894f3) (w 0x29e2605c35914c1 0xbf44588a798ae2 0x240217ec11b0586 0x2fac3c24901913a))) (q (q (w 0xbf460388b097d7 0x21e217ec11b0ae2 0xbd45f448b18ae2 0x21ea606c2fd0ae2) (w 0x167c4ea8b09175e 0x301c17e8503181a 0xbf660685710236 0x207442f82a111dd)) (q (w 0x15c43cc88911106 0x23be17e85750ae6 0x15d42b9857117d5 0x23be477832d13ab) (w 0x23d2584c57117c1 0x63c08a8235000a 0xe8c48584cf083e 0x250c1e48946822b)))) (q (q (q (w 0x12b40df851d1162 0x1a1c46488af120e 0x2f2c1c088030d16 0xc5c48e80c909da) (w 0x207442f8891107e 0x157c2ae872f1106 0x167408a8b090b22 0x15cc2ba82fd0a06)) (q (w 0xbd45cc8be50236 0x270a0c7c57111de 0x2064405852709da 0x63c196880f102a) (w 0xbd408a855f0aba 0xbf447785030b3a 0x45608d85730aea 0x45608a8b0f11dd))) (q (q (w 0x10545f885711479 0x45608a82fd0886 0x301443c8c0314e1 0x63e08a857117ee) (w 0x6341458b45010d 0x63a11ac9d30b6e 0xbf658489d5065a 0xf2601b803b0845)) (q (w 0x2fe417a89bf17f9 0x167617e850b022a 0x15c460282f50b3d 0x111c17e850b022a) (w 0x8d217ecbf10b3a 0x45417e8943090a 0x16742238b090792 0x63e0c78b08846b)))))) (q (q (q (q (q (w 0xcb460042fd97e2 0x2c240c782fd14e2 0x45608a8235074e 0x15840e884f30c19) (w 0x8d627c859a831f 0x3242e3818f13a1 0x224c08a88970872 0xf2627c889285fb)) (q (w 0x2182223c57b17c1 0x207c3cd844705fa 0x167608a887685fb 0x1e0a306c3170fe5) (w 0x15ec5f948b1862e 0xe361c6841291df 0x183c05b86e9179e 0x63c21f893906b2))) (q (q (w 0x2e64441886d100a 0x2f941968317123a 0x16242c383fd15ae 0x270e1968878937f) (w 0x18ac42d81f51605 0x166c1ac86e505ca 0x215c3ee8ba50fee 0x21c4492818e93a7)) (q (w 0x10e406487910af2 0x167440989c310aa 0x2f5c44748ef91de 0x454195877708f2) (w 0x15841648639115e 0x255c5e6885d0192 0x1e5c47782c30af2 0x234a2b0c1151036)))) (q (q (q (w 0xcb444a48d3842a 0x45440d8561124b 0x255e2bf885e8ac3 0x255a4e1c44115c1) (w 0x26fc42f49578af2 0x15ec42949bf8b8e 0x1dcc1f58b7293ab 0x270c2ab819310b2)) (q (w 0x16dc1a0853d116a 0x26fc4ea84851286 0x161447782fd12ae 0x17ec19582a10b0e) (w 0x171c27c859b0dc2 0x299c41f49bf8ac2 0x15ec4e94a3d9106 0x26fc4ab8a3d062e))) (q (q (w 0x46c08a82c30606 0x18ac150858905fa 0x171c27c859b0dca 0x216a4abc32d0ac2) (w 0xcb44ab88910af6 0x198434b846c92af 0x15e43f146978716 0x3bc0fa82e91732)) (q (w 0x1a5c025860b045a 0x22ac5c4898f1526 0x1b9436d832d0c56 0x13e4195818f0b36) (w 0x16242af82a10b8e 0xd6453546978192 0x21a42c487e71286 0x255c34b82fd0b0e))))) (q (q (q (q (w 0xb0c18188ef0ac2 0xee234bc11b022a 0x1d8c30d847717ba 0x256405b80c10dc6) (w 0x278402584fd0c16 0x3bc405857b103a 0x107c21083990746 0x12142c28817087a)) (q (w 0x20523f1c5871022 0x202c12c88698af2 0x20442c28817137a 0x255e3f1880f0b0e) (w 0x123c2dd83f313e5 0xe8c2208425006e 0x16243ec8585102e 0x27fc2c38811090a))) (q (q (w 0x1fba4acc957103a 0x182c07783231262 0x202c4f085890fb2 0x3244ab881d12b2) (w 0xc0c34b87e3101e 0xbf408d81150586 0x21b234bc56111de 0x21623f1c88b15c2)) (q (w 0x1f8c4ea89c30af6 0x10e421485870b0a 0x20cc2bd883e8fc7 0xcb421d84390fc6) (w 0xbf447785610d2e 0x2044570880a8fc7 0x10a421d87e3102e 0x161447782fd0d2e)))) (q (q (q (w 0x1e6234bc5610b0e 0xd6445847e3865a 0x16243c087851286 0x23bc17e85870f1e) (w 0x1b5a17ec5610d2e 0x18ec17645619272 0xc5c3fc83590622 0x13dc27588388d2f)) (q (w 0x205e1ac82ec8f1f 0x20ea42ccbe70ff5 0x1e3e3c7887f09e2 0x281c433820f0d2d) (w 0x222234bc5870b0a 0x219a477c86b0b16 0x219e47785850b0e 0xc5c3bb8be71005))) (q (q (w 0x1a5c40848ef8656 0xc843b146978b0e 0xc5c3fb49578fde 0xc5c4704959901e) (w 0x203c196885e91c3 0xc5c42c876e937b 0x21663f088130656 0x16762ce858910f6)) (q (w 0x25440d5806b1459 0x1dec60487b7100e 0x207c1958329062e 0x23bc40d49bf8e66) (w 0x26431e853a91df 0x16d42bc8495014a 0x1d8231ec479113a 0x255c4e1c32b062e))))))) (q (q (q (q (q (q (w 0xd6431e89f292af 0xd644ab89e306be 0x1a5c242857b1286 0x46c16189bf11de) (w 0x18f62ce82fd022a 0x2b6a4dfca411039 0x18ce16189bf0c66 0x1a5c31983591285)) (q (w 0x46c31e8be111de 0x18f62ce82fd022a 0x2d32477c9a9112d 0x200c4358479090a) (w 0xcac18b858f0eee 0x454477881b0fd2 0x1f5c23c8b4c937f 0x121419583170ebe))) (q (q (w 0x26fc2c486970fb2 0x23bc2ce82fd0236 0x206a17ec1150c7a 0xbf45cc8589124a) (w 0x225a08ac1150c7a 0x171444742fd9322 0x134c4b384cc8b3b 0x18f621c879289a7)) (q (w 0x254234bc3210eed 0x24843a0479393ae 0x26fe06786d49243 0x131e5ce84c71341) (w 0x225a4d0c2f3169d 0x45449049d39612 0x278e02f808693ab 0x25e65aa89f312f1)))) (q (q (q (w 0x274a029c0530289 0x149c3b84a3d94f2 0x27562b889d49483 0xa24b8c48512e1) (w 0x2462033c1ef00ce 0x27cc4e04919840e 0x27cc0894a6796aa 0x1e4c4014a71810e)) (q (w 0x1cac19483170f66 0x36406785608f27 0xc5c3c987b31006 0xcac3bb84750652) (w 0x206c49281150ea6 0x11142104561947a 0x121460184248f27 0x1b5a492c111088a))) (q (q (w 0x24fe1ab82ad127e 0x299a51ec54909a5 0x33c36b4a6785e6 0x69c09d8a7981b2) (w 0x2b862b88be895b7 0x6a4581c47116e9 0x2b842b88be510f2 0x274c2b0832d13aa)) (q (w 0x204c4958b02961f 0x2754570857117ca 0x24ae58789d30ac2 0x275639e858f0e91) (w 0x2b860f781e30dad 0x15240d2846f16e9 0x2c0e242872b0b6e 0x163c43588db10ed))))) (q (q (q (q (w 0x24ac4e985610fd2 0x11c419c877691b7 0x236c2a481a516ea 0x21dc58188950e56) (w 0x1634444858f10d6 0x4543a985610fd2 0x10822b0c92b13a6 0x43448a48db8916)) (q (w 0x207c25289d0922b 0x4f401e89cc9257 0x63c37280b70c56 0x21bc4d481110b36) (w 0x13e408a87570b0e 0x1be4420418f8ac2 0x63c2bd8861086a 0x21ea0c7c32d1132))) (q (q (w 0x26843cd46f9888a 0x21bc150818e939b 0x171c08a87570b0e 0x24ac4e68561110a) (w 0x161c43789a90222 0x158440f81150eae 0x21bc08a87570df2 0x63e44985610b0e)) (q (w 0x4543ab86ad10f5 0xc5c403418f831e 0x1be649685608d5b 0x1fe2495c3eb0769) (w 0x24b62c38a071816 0x1d7c23a81a50925 0x16dc2a489710e0a 0xcac18b892d090a)))) (q (q (q (w 0x6960c785610b12 0x25c62e185c71121 0x1be42b083171259 0x15840c785871022) (w 0x24b62e188788df3 0x250c1ac83170e7d 0x15842c48858939b 0x257c0264859831e)) (q (w 0x53c05a43b98772 0x1be44e6818e92bf 0x4543a0811510b2 0x27340888792939b) (w 0x21640c786f9090a 0x11140d28b98831f 0x281c08a873d10b2 0x15842c4818f0fb2))) (q (q (w 0x1f944928872831f 0x63c43389910e9e 0x15842c885850b12 0x344694115822a) (w 0x7940f886a2831f 0x6fc11782970f6e 0x33c06c86ce834b 0x33c06c86e88ac3)) (q (w 0x34406f86d68df3 0x1e4e5768a7a8e9f 0x1e723f2c8e10da1 0x1b2636487bb0632) (w 0x1e723f1c7e30efd 0x216648e87d30662 0x1b3a2b0c0dd0ac1 0x7142e848d380da)))))) (q (q (q (q (q (w 0xcc4f4871691c3 0xf94527491d805e 0x2646195875a924b 0x21a4e6c9570f75) (w 0x274e004814f140a 0x59a4f1c03513c5 0x248c17541a18342 0x27bc2cb42eb96ae)) (q (w 0x4ea502c9611247 0x4ea527c05d034e 0x15c06c8a4f12b6 0x36406786ec92b7) (w 0x2bb6105823694f7 0x252a581cbd10f8d 0xab4043494b8702 0x2c3e0ef82370556))) (q (q (w 0x50409f809b11fd 0x27325a2c1110137 0x52c0d049cd8636 0x2dce07086d68343) (w 0x83c27f8b191225 0x2c6607086d49227 0x2dd64c68381172d 0x184a5c4c3870961)) (q (w 0x187c1cf40938126 0x26fe06c89be8c3f 0xb5a1cac0210729 0x22825cbc02f0062) (w 0x3645e14b9d83fa 0x2ebe13c82d8974b 0x2e225e1caa9009d 0x9c1e54b8983a6)))) (q (q (q (w 0x79448f4bcd91ea 0x2f3e0fe88a2923f 0x130c461839915f1 0x29f257cc1fd09ce) (w 0x1640144a7d81be 0x1ed418e87a097a3 0x2c660698b1897af 0x2b625bcc2ab16f1)) (q (w 0x3345734ad9817e 0x2fa60d8820297bb 0x2e960a984751749 0xb3a5f5c1e71755) (w 0x2dc1674bf183ce 0x2fde5f8894c97e7 0xccc5fb80db0edd 0xe7a5fbc2f910f2))) (q (q (w 0x138a5fcc9e90cc6 0x37c35144e383fa 0x2fac3db4bfd81a2 0xbe419983310ef6) (w 0xf741f084b29803 0x208c4c7874287bb 0x26e21bcc37906ea 0x2bdc1b94c038362)) (q (w 0x227c5bd4af78262 0xa9e31882a696f7 0x29ba318c4751459 0xfe431b45038a06) (w 0x29be01f8130945b 0x2d322f4c5e90cfd 0x13941d0467f88ea 0x13ea1d0c3b7077a))))) (q (q (q (q (w 0x39437843b795c6 0xc2e121830a980b 0x195a153c26d054d 0x35460246078c0e) (w 0x2a4654889ba8caf 0x189c45b899d076d 0x39437443b78c4a 0x290e49c8a42980b)) (q (w 0x1e62537c0c714dd 0x1de2603c7eb05de 0x89416b4c05980a 0x257e077895e9813) (w 0x3a605c19b0bd9 0x37c172830f0376 0x2d5e4688b57059e 0x1df40f881e50d3d))) (q (q (w 0x7840f686928d3f 0x130a349c69f03ce 0x10ac1cd89e90d6e 0x177e26d85de8d3f) (w 0x27a235bc1bf17e5 0x10ac5e2477d93de 0xdec25e4c0d87ee 0x10d42c9437786ee)) (q (w 0x1dc45f587ae981f 0xe9c50d88348f5f 0x7860f086e89823 0x304e0f881e50dad) (w 0x246a579c29d15e5 0x305e0b58c1580d6 0x26be022804b135d 0x5aa60cc04b0459)))) (q (q (q (w 0x1b4260dc14f08e2 0x5c40b5806d029e 0xf644d74c1d9272 0x4a60168129024e) (w 0xdd61ba837b0959 0x5c40a7806d0de1 0x35460249af82d6 0x6541a34c058ef2)) (q (w 0x17b41db822a868f 0x23841a343b7962e 0x2c5c46c8291076e 0xfc21a3c1950336) (w 0x26621dbc04f0bd2 0x65460548d98856 0x227c45584b891c3 0x2ec0638ac48973))) (q (q (w 0xe042768b3f095a 0xccc3ba4999886e 0x119c29885b09817 0x307e2c087d08a63) (w 0x30860b8806d0dad 0x1de24d7c939135d 0x10e42cb4c23820e 0x15962b28a90984b)) (q (w 0x23465ab88d10d25 0x1ebe17c85810f5d 0x2d22548c2f917d5 0xbbc16785810cea) (w 0x3bc4f44b4983ce 0x66c152837297d7 0x37c06886e8984f 0x79c17c8b6f059e)))))))) (q (q (q (q (q (q (q (w 0x30c0954c298f6a 0x2b8c16d4c2b8332 0x155c1ed83f0985b 0x13e411643db8aa6) (w 0xc437d82a1185f 0x15e43b8402d805a 0x12b42a783bc8063 0x8da618c49f0702)) (q (w 0x15e43e54c3380ba 0x1bfe08a86fe986b 0x273238ac1150e29 0x162c45049cd82b6) (w 0x249601989249143 0x912606c58b1819 0x162c2ef4245822a 0x2c362748b0c8bbf))) (q (q (w 0x19a355c5850d55 0x2c587406780aa 0x2e762c78b9c961f 0x256a5e7c4dd179d) (w 0xbc45ab495b8006 0x3c610f80f096af 0x2a2a46bc11511ad 0x2d545d84a8b9272)) (q (w 0x112e22584c696ab 0x1a7a1bdc37b1589 0xf8c04944c78b16 0x137626e8b1c8127) (w 0x7e234fcb9712d5 0x171c5e341f98abe 0x2b162c68bce92d7 0x137258ec5271705)))) (q (q (q (w 0x13c412e44dd8b0a 0x1506066854084bb 0x7e257cc58d15f1 0x13ac61a41f987ee) (w 0x2e5e2be89cc9707 0x1d725d8ca791841 0x15f43e5495792ae 0x119c4cc4bc78af2)) (q (w 0x10de29384370d0a 0x4bc02580451249 0xe9a492c42f13d2 0x18fc61549998882) (w 0x194e22086528c7f 0x26aa5a7c2ef169d 0x83c17649ab85de 0x21b4088875485db))) (q (q (w 0x188e31186c6979f 0x14a0f0c1ed03c1 0x3841c6405381c2 0x2dce0698b72871b) (w 0x1ed2303c607025d 0x128425e4b7196e2 0x30d608387769843 0x17843158a6d0259)) (q (w 0x307e1968c1e94db 0x45a61bc2b91361 0x81c36b411792a6 0x8040ff89b892a7) (w 0x265a61cc2d905b6 0xcac3e94c3b85e2 0x1f341d187c6987b 0x13c421885928f9b))))) (q (q (q (q (w 0x1e7e49c879e987f 0x31063cc831d0f05 0x253e5eb8331129d 0x5ba5ebc3331879) (w 0x305460d4c17982e 0x2d8600480d516c2 0xdec2588b130959 0x30560ab80869627)) (q (w 0x30d260dc5770601 0x91c5df4c358aee 0x195e49c8656848f 0x225a502c5871409) (w 0x11842dd4bbf8aee 0x310e083877a987b 0x1c5e412871711a9 0x154a412c5810f1d))) (q (q (w 0x1dd427c85811482 0x311e1a08c34988b 0x3052624c341020d 0xc5028b6d0112) (w 0xd2c1a486bb188e 0x3ec21789550dee 0xc3c12589430eda 0xc44198875b0ede)) (q (w 0x2db61998c490682 0x1a7461a847d1409 0x55404380890be2 0x10bc07d8b6d0012) (w 0x1dbc12589430eda 0xd2c62486f70eb6 0xc4419883330692 0x31120aac341061e)))) (q (q (q (w 0xbbc3ac85b90a7a 0x17ec4a1863b1262 0x1dbc61a866f0dc2 0x46c0aa81070ebe) (w 0xd04188833306ce 0x55619983411886 0xb3a23ec5890b2d 0x30f4188469d9836)) (q (w 0x5545d1834116db 0x161c4918afa82ab 0x41c19987689247 0x200a0aac34102aa) (w 0x30560aa8ba3863a 0x2c9c569cad30aa5 0x165c37085fb06ce 0x55440087d70b12))) (q (q (w 0x11ec32485c30872 0xd043eb87f90da6 0x165c36c868d02aa 0x10e45688a070b86) (w 0x1fea324c31d182a 0x1f82369c64902aa 0x192632486d30686 0x16bc0978a470209)) (q (w 0x14f42ab8553011e 0x41620a84850b7e 0x281404380ef0511 0x1fe42dd847b0912) (w 0x178445585fb020a 0x2ca437286db0dc2 0x17fc40082a5164e 0xd4c044819b0ca2)))))) (q (q (q (q (q (w 0x30542e1843912ee 0x19241a08a2505a2 0x4160aa87f50e0e 0x5ec0bf8a0515dd) (w 0x170c21c81550682 0x2b4c400412f982a 0x2c9c59486e10bf6 0x4bc082827b04de)) (q (w 0x30542e1843902aa 0x41618e81550ff6 0x554082831d100d 0x4be4228716820b) (w 0x28120aac32d0f91 0x2eb20bfc17b02fe 0xc0c498417982f2 0x2fd43e4428985da))) (q (q (w 0xbb6196810505a3 0xbb408286770fa9 0xbb6245867e820b 0xd4e082834117dd) (w 0x17fe27781cd0451 0x29b2324c2850a95 0x1faa328c123023a 0x41451746778686)) (q (w 0xd0c08388048cff 0x308a369c1050682 0x11407c471782b6 0x29bc279892504fe) (w 0x126c44589ab0f32 0xc1c1a282bf0c6e 0x1fac38b88050612 0xd042c088830da6)))) (q (q (q (w 0x20b4427836906ce 0x1a3436d817f07ee 0x1b9431585e10db2 0x10bc1b585870b2e) (w 0x224207cc105112a 0x25dc2c088831532 0x1fac1738c07032e 0x30ac47980ef01f6)) (q (w 0x3e43bc831b0186 0x5fc427872d0682 0x22ac372862b0bc2 0x165c37085fb0db6) (w 0x2254217836b0b0e 0x4143e9867f020a 0xfac56e40f986a6 0x65e3668af282ff))) (q (q (w 0x3e6168857d01f1 0x24b213fc28916b1 0x298443c42d19286 0x1fea183c341020a) (w 0xcac18b876f020e 0xc261a0894301f2 0xc241a08a6110c5 0x205c105827e8613)) (q (w 0x9fe08d89310606 0x141444784bb1111 0x1e5c41e805b047a 0x7d40df84ab0952) (w 0x241c4db88bf11b2 0x22ac2fd82dd13d2 0x182445b868d113e 0x3ec09586030c0a))))) (q (q (q (q (w 0x46c3f482ff0566 0x10bc06481150586 0x16c08b827e80b7 0x24e436b85791102) (w 0x1ddc3d988030c1e 0x16e20a82c30236 0xd043af81070fad 0x45e07c83170656)) (q (w 0x1dcc0188a7313ed 0x205c0fa81070eea 0x16d213fc11b0512 0x9fc593880114b2) (w 0x3bc07d8465022e 0x22ac2fd812b13fa 0x1b6c37088b90bc2 0x16c2cb86d90dca))) (q (q (w 0xd9c1958329062e 0xc1c161834106d6 0x324184842f022a 0x218a02dc36901f2) (w 0x15c418340f985da 0xcac3ea405b80b6 0x166447c8b7c822f 0x41c403427f89e2)) (q (w 0x1f5419583170ef6 0x41444c83410afa 0x12145ec405b80b6 0xa26238816c820b) (w 0x1672181c10510f1 0xd6417243078b86 0x53c2388b608613 0x11c0208c38868b)))) (q (q (q (w 0x11f408a87b8808f 0x12342dd43538b2e 0xdae0c1836286d3 0x12ee24a88a907e9) (w 0x14f444e8a530aa9 0x120453085b706be 0x24f425d455588f2 0x1f5a25dc943090a)) (q (w 0xd8a15ac2b3056a 0x12ec0c185b70516 0x309225dc943090a 0x2c5a1459d8b8e) (w 0x1592301c0090006 0x3bc31f45658b4a 0x181602d856d084e 0x1082023c0470261))) (q (q (w 0x181630286099332 0x1b9445b85e1008d 0x162421c898d0db2 0x18263048426808f) (w 0xf1a31fc653107d 0x166233fc3cf12ce 0x28c43e846d3919a 0x1fa42b887ea8e2f)) (q (w 0x218e5288894908b 0x184643185710c21 0x1c5e38b8a311265 0x3d4332839f13d1) (w 0x21b207ac37b0ce6 0x1f4a339c7c70afa 0x2202431cbc71582 0x152a444c5770b02))))))) (q (q (q (q (q (q (w 0x7a4014454b896e 0x119415b405580aa 0x7a40368a189153 0x59c44e8876917f) (w 0x1ac1568a21061a 0x79c61a835b128e 0xcc43d98a430e56 0xccc3bb831d1006)) (q (w 0x23362bb82c30e2e 0x2496609834510ed 0x1a72499c3591869 0x290c08d88cd124a) (w 0x1ecc18e88031266 0x1c5c19983310eee 0x1f22466c5770586 0x2f5c3ae8793020a))) (q (q (w 0xa22492c8cd065a 0x227445f86d1029e 0x15cc3e489390e06 0xab4035835b0fa2) (w 0x2f5c3ae8107128e 0x21643c9832d0e06 0x17143034289919a 0x31c1a387cf1726)) (q (w 0xe0427a88c70176 0x1c0402d87c10096 0x10bc1fb87bf0f86 0x1f1c3dc80fb0b1e) (w 0x28d45dc4347865a 0xfcc44e85fd092e 0x1c0c08d89cb08aa 0x1f241d587b901f6)))) (q (q (q (w 0xd1c083835b128e 0x1d74381879300b6 0x1f1c2b987cb17ae 0xa245f387e3065a) (w 0xcb43e8875d124a 0xa264668bd70f26 0x1e4c5eb83030ef1 0x2402181c289119a)) (q (w 0x20fc232835b08aa 0x21e45e589fd0b76 0x1914320847b1156 0xc0c43683f71362) (w 0x16c5f388450566 0x184439788950f26 0x3244668bd70ef2 0x1c5a144c2890e2e))) (q (q (w 0x2112181c2890b4e 0x3ec46b434797ce 0x12a4361888e8bfb 0x263c2db8479092a) (w 0x22ac2fd8877120e 0xdc41b7847b113e 0x191432086430326 0x16c1598b8f0bfa)) (q (w 0xcac3bb80c90512 0x21ac1a3842f07ee 0x1ddc401861105da 0x169c181832b062e) (w 0xa2614485710512 0xd6c18782850b7d 0x5bc04a816a850b 0xb64571867a82df))))) (q (q (q (q (w 0xbb654b838707e2 0xc0e23884811699 0x25321a3c4850c11 0x14e42fa44a98606) (w 0xd6c38e8087055a 0x41c0f3858106ba 0x1a722fac4a90606 0x183c2f786ed03e2)) (q (w 0x17f649c815b0236 0xb5c0c9822506e5 0x1e44376895f13a6 0x17bc34e81f11272) (w 0x1b9445b88ad0bc2 0x16c08d847d0db2 0x1f8449c815b0872 0xa242fe835b06ba))) (q (q (w 0xc0c49684a90bea 0x1f22112cbe70512 0x21b2112c2250606 0x1b6445b8b8f020a) (w 0x4144b88c24820b 0x454144805b1732 0x21e45f38225065a 0x13ea082c225065a)) (q (w 0x1b9445b88ad1512 0x89602d8c250db2 0x89437281cf1291 0xacc0648115184a) (w 0xaec0008b3c839f 0x2d9c61887f28953 0x7d408f89b90ffe 0xb6416d8c390ff2)))) (q (q (q (w 0xa5429384a91362 0x1fc4383805b184e 0x162418e8b270fea 0x1b9445686d9116e) (w 0x1b8c30d86db11ee 0xa2421c85c308fa 0x17be06380bb043e 0x1422fac4410841)) (q (w 0x261c098801701ee 0x149c2f7827f167e 0x1ff44008c27052a 0x2c9c3fa82550b02) (w 0x23dc45585e10b12 0x16c1b9821f0db6 0x1f5c23e86e5115a 0xa242e18439063a))) (q (q (w 0x2cfc1ec82ec8bdf 0x1b6445b858904fe 0x156436d88f71156 0xbb623e86e10bf6) (w 0x31c08e84a905b5 0x200429382ed0176 0x1c1c12a85810ffa 0x87c45b85890fe2)) (q (w 0x1f5c21c847d0db2 0x17bc0ca819b06de 0xa2459385c300b6 0x22d440043d9863a) (w 0xb5c08e84088bdf 0x6540788b1708ca 0x22ac1fe811b0326 0x1b6445b8af50db6)))))) (q (q (q (q (q (w 0x11f437288ad1512 0x89415e805b0872 0x1ff44ce85ef0b12 0x1b6c1ec87830b02) (w 0x1fc43fa8b2708fa 0x16c2e1831d0fae 0x12f21ecc2890872 0x137c00b839d1336)) (q (w 0x17441018131008e 0x178445c84391622 0x26c436d88ab0dca 0x22dc16d80f305b2) (w 0x11e33285890db2 0x137c27b863f1115 0x159429f81488bfb 0x10e45888203008e))) (q (q (w 0xb6436d88ab04b6 0x17b415c82db01e6 0x2a6c03c86210baa 0x11e2c486d9116e) (w 0x153c0d981b1095d 0x309c1c083b5008e 0xe644488825107e 0x218c30484270ca6)) (q (w 0x9540ad837304da 0x87c396882d109e 0x1b6c47b86e5115a 0x3bc16c86e30c36) (w 0x21b4242858905b6 0x11f436c88b71362 0x1fac40282b90872 0x253c1ec805b0512)))) (q (q (q (w 0x11e08287930c66 0x218c213838117a5 0x12142fa883e8293 0x48c44885fd0292) (w 0x21b40778485008e 0x22dc30d89b105b6 0x16c23e86d90dc6 0xae414485890872)) (q (w 0x18cc1ec88050fd6 0x25c40828793129e 0x2a5420640478512 0x724448846509f2) (w 0x22ac098819306de 0x31c01f85e10c56 0x11f411286e50db6 0x213c21c83fd0236))) (q (q (w 0xae41448589105a 0x11c3cc88050fd6 0x1e4c319894f07b2 0x22f44d84047820a) (w 0x25c402341238b32 0x1e4c1ec88790512 0x11e082894f0c66 0x2dc557820715ed)) (q (w 0x16c0f382ef059e 0x5242f787828293 0x1e4c023894f00b6 0x166c37285e1115a) (w 0x170c082831d164e 0x4b20a4c2890872 0x2d7c0778b0f007a 0x2dc557820711fa))))) (q (q (q (q (w 0x6ce0f382ef059e 0x5240c98a0301e1 0x1e0c0ad83fd0236 0x166c37285e10366) (w 0x253c02385c3164e 0x41414484390f26 0x41418e87fb063a 0xab429c81b88293)) (q (w 0x30144d98a7100d6 0xbbc2c08b53059e 0x253c0ad811b03ce 0x1cbc0828793008e) (w 0x11c40e440478292 0x1e6444888b50326 0x16c1fe811b008e 0x4140a482890872))) (q (q (w 0xa244b8814910f2 0x4163298766808f 0x52626f84f70ee6 0x1dcc0d9c4ff0475) (w 0xb6461c877103ea 0x10e40288ae304fe 0x22ac36c88b70eca 0x87c2c4866f0db6)) (q (w 0x1bdc3b485ed007a 0x1042fa87668393 0x1dd414a85210392 0x3dc07d876d090a) (w 0x4c4095896301de 0x1da437b87650872 0x16c1b9828d0bc2 0xccc33786e5115a)))) (q (q (q (w 0x4120e4c2890b86 0x26e43b984851862 0x30e43b680ef023e 0x13ac25489b105b6) (w 0x1dd415282950a4e 0x2ec06385810ee2 0x10e402d83730392 0x1da437b87650b86)) (q (w 0x1b9445686d9116e 0x1b8c30d86db11ee 0x87c14485890cde 0x1d74198875b03ce) (w 0x160452041058666 0x7241768abc8393 0x3ec3b684850292 0x170c21c805b01de))) (q (q (w 0x1d7414486f70eca 0xdbc0cd81950666 0x2384139851a8293 0x5c4538c2d154a) (w 0x17cc204840b0b5e 0x15ac2b682bd0576 0xb5c16d812d0ace 0x10e402d87750292)) (q (w 0x1da437b87650b86 0x1b942f086d9116e 0x19bc36d86eb1156 0x66c0ca82890b12) (w 0x526199875f020a 0x1dd429384eb0951 0x4742c082db0ee2 0x4140a480bb018e)))))))))) (q (q (w 0x1d9421c805b043e 0x22dc198875d0dee 0x1d7c2c4866f0db2 0x3022063c2890666) (w 0x2a241b982911372 0xdbc58b8ba8820b 0xaf415d8105032a 0x1dc4279899d044a)) (q (w 0x16c3ac85811512 0x1b6c3b487650872 0x178445686d9116e 0x162433786e50c56) (w 0x1058ebe 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(14,7969822190145161576581),(17,6383136465983084429365),(22,10921229162901490114567),(24,139098690715676),(35,9408974471015336255513),(38,9740061028098951421956),(39,9740205143287027277828),(40,193140408490553001469529890820),(41,65289853400915678338359429),(42,59243748495756043683463301),(45,46733606772761),(50,900812294115631236),(51,69218235057809073017856133),(60,14942214005766452543494),(73,24482445096286304323436550),(77,7969822202789545296020),(86,130869245464505973024653331),(92,11363649242107258019859),(99,42373706358466272246358524008295989273),(120,544757697216916351233681203241),(122,17174873765241182329879011650916816014438493496509321181184004),(124,9408979011455449014358),(129,10256777031044749778962),(130,30243608436240103090672553135943417881),(131,12752216221),(133,999917878961709203),(135,999917878961758361),(137,968378385838825631),(138,974901),(139,139650056855581),(140,963870386419851410),(145,2454463747326441799827081155461145),(148,56493914026245097105397045890795118601),(151,64681442446477639754694672),(170,123157382930497),(172,842262201163104388),(174,12544182333624451080221),(183,990878240020267153),(186,94905178111042243969425439),(188,10330573032681254363156),(191,128456079649600042364108848),(192,7969822189595405746312),(194,10805829785),(199,8523359633541422145688),(203,1039908322795406712847607537709),(208,6899798442230055862412),(210,6004222170930832839357054006403080),(217,69823915484257048105091208),(218,124825206662251983023669283),(220,8707700969090300878988),(224,89464347821974261319671843),(225,119988322805682997972582406),(231,21270102314594078985842324529215774745),(240,9297974257601974780028),(249,1121523313090568348),(252,267897727131297793740453417331652345778334388377927684),(258,10847144912193109418018),(268,819750800968704162),(269,1035923583082487970),(270,1035927981531660455),(275,12147523648),(282,13872528070709923741737),(290,25691703047370651400871958),(291,562195986046418829164042496053483441258531),(295,11544125607),(297,56221544649715656646959237),(300,3726625148993387438105),(301,3383611),(302,36574359961388218787110948),(303,108207678930658481849253926),(306,13872496543861586862121),(312,108203214755541699262816303),(318,102266461061291),(319,6896318882398371636432019523182612),(320,212947450041573385342862540804),(322,140202632241327),(324,1148483881381928985),(339,2271823009066080390728097823064070),(340,122105640140007374858846224),(346,102266795630643),(347,1032480683002407275170045272084),(351,126035018231859363464044579),(352,126035018231857714397929491),(360,77078319127824141648863297),(367,107599010140682712871411717),(369,6899911046515867852950),(373,57430765657765662059315344),(374,6428493989444245217620235662676640090294901419753454140784646),(381,833265447134494760),(382,139654621610103),(385,140202833567901),(387,136348099911745),(388,1148520721666203814),(389,94906986175694842240581658),(393,89464348038150891455676424),(418,8301877105817029943443),(419,1148544363917926550),(423,119686534117683002794442758),(424,279798025256529416402686427142),(425,13872771297526401671256),(427,6789181034780523896965),(434,76773652563087320438571171),(436,17114316959),(437,860289795624386721),(442,1603340847951945795),(443,13208400242012188368963),(444,12544740816812287483957),(445,30529029751918534737313796),(452,11953868503918762827780),(453,53839737680053527868128533549515350041),(454,8117540287063193231493),(455,8449545644995675234437),(458,125357748953229),(462,179226167279687),(463,179227241021511),(464,6653437523476615024646991385231368),(466,14362935495),(467,15436677319),(468,15436792007),(475,24483552076567813023670276),(476,54503702640835042062978554688285376516),(481,8560118005452542083217),(484,139646097760297),(490,1837526927318548546),(493,7464758668540010178839251081625616),(494,13134550210374026240036),(504,1513254010118275088),(512,107598235323379625314517013),(525,4381456082568430915963916080717860),(526,4381495706021261492624337459609732),(539,266421884776789472556273318516335551798043949689675782),(547,17047396405),(549,9187528014428556943513),(557,1040432681274597526),(558,121510532145350),(559,87971467526284),(574,1693423836756377655),(602,8707903660212067082409),(604,4649859199636263373038269758080013868646735878),(605,9408852908468738670774),(611,272378244514514779922241994774),(617,1071983719269867686),(619,13134590743870720876589),(622,36573991003988746660323369),(625,89464680079549716725309476),(637,421969742677092898114105378711087295365124),(641,1121523314231533737),(651,124826092412250233525387314),(658,13134563722822712401961),(664,114852675792889671651598413),(667,3791270978097012573465708502519887170860269572),(672,7971828801270361396126752725704710),(675,1648378493627318318),(677,16040444007),(682,500938018381993820467236397924877689749552),(688,729669461565677652),(695,15385134061506068627506),(718,113643491687327864275345433),(740,14351864145614343290884),(741,1751958534398509122),(742,14499438098204019703812),(743,163418362162067680691423854596),(744,14647012050793696116740),(745,1806001729926955074),(746,14610172612439680614406),(747,15089733908562725355524),(748,15089787958356128956422),(749,299612925305010673274476331028),(750,3481897),(751,31133566489239492302782484),(752,3547417),(755,3252489),(756,2760969),(757,13134568226422339739683),(758,14462598659850004201478),(760,14794640053176776130566),(763,3481929),(764,3481959),(765,3481969),(766,5111724360241215132130148180959337),(767,89464680070533170950643750),(768,10293634499191645536262),(769,14899273814),(770,21011595172673032015115088404689447748221903544345),(773,38690090668519285766406164),(774,900822184887853109),(775,104466155282579),(777,193132549993065123368197554182),(781,3514697),(783,252561531298705554139634515972),(785,3006759),(788,257507548283359593711190442004),(789,3547433),(790,3219755),(791,7221379649562506678158902086107156),(792,1139513520800637068),(793,16912957493),(795,15237560108916392214578),(797,117658147291287),(798,954873080286224409),(803,3547447),(804,16040902827),(805,3416379),(807,3350845),(808,71948319382800755134901420384237854743),(809,8523409194030191943830),(810,109412279795844),(811,6899897530218219479152),(812,299617156988159718045254025248),(813,3219781),(814,207996898847158477818741964804),(815,3219821),(816,3252549),(818,3252551),(821,2924887),(822,1769972932907991106),(823,206718655995932),(824,900808995714924616),(825,117656066375732),(826,855785096552456355),(827,9297978736455878959163),(828,32039522943650171286208528),(831,65289890402512759688601736),(833,4464580490782332067860),(834,21270183535850635891957489159732084809),(836,12544673261168609632338),(838,3383639),(841,815242252061605928),(843,1116978477548396597),(845,26307452958),(846,6715430086732814680212),(847,421967250557172199599835663569579493425156),(848,27381194782),(849,139648849559684),(851,13872496541113881657409),(852,3449189),(853,4722911477805097984036),(854,139650459508789),(856,21270041536699583187071434083579592774),(858,1026909785281298532),(859,101167216762901),(861,729668911339962396),(862,963859390498111574),(866,316949223900406283800890515475),(868,102266662387777),(871,954852191243370580),(872,810737003167514676),(873,1616858794599186520),(874,89070240825408),(875,1116981777828708472),(878,3088753),(879,113643749955255696165109847),(883,729666712316706840),(884,1134996176338190460),(885,3416445),(886,123156175143044),(888,89070240825456),(892,9297888682611179692156),(895,1396149973036736550),(900,837765198806908986),(906,1396149973036736534),(907,8322482228),(915,1026913082406707240),(935,9150400301163202388088),(958,113945612326644796839477270),(967,125357748330601),(969,138550948823105),(975,6899902028320287932460),(983,6678482547139234070556),(998,7416487432919978786868),(1010,6862999532423120715841),(1025,12483231802),(1035,1148520721598955670),(1068,138550546104385),(1073,8322318388),(1075,136354878636151),(1076,16979361856),(1086,126459139006569),(1091,126450884452393),(1092,12147687524),(1101,108203030288100962167349295),(1102,1013405584475791494),(1103,3416373),(1104,13208332683068834390054),(1105,108203214782563847118823462),(1106,316950433453518819314602049624),(1107,262466865186185459019685085188),(1108,1032508790638470349730372821012),(1109,3416405),(1110,3547457),(1111,3481957),(1112,837761894030155816),(1113,1582191371073917402547305542893572),(1114,36574175403855696391118880),(1115,3383607),(1116,3383655),(1117,2941285),(1120,14020520861914041892972),(1121,886458763938104537794700689430),(1122,4103783605379860504537094165820644838823460912),(1124,3547445),(1125,886400735498763035597200613417),(1127,3449209),(1128,470473738999737565748578844712),(1129,64079451742694310860136532),(1130,262466865186185465617560240134),(1131,217896187293811511616619069460),(1132,12544240881519320178708),(1133,140202229817494),(1134,12147720276),(1135,833265447134036008),(1136,118477608307068424572575750),(1137,954858789118541908),(1138,13872528070710259277909),(1139,13872496541112740782145),(1140,833258850064269364),(1141,13909259411126936551492),(1142,13909241395078958186516),(1143,139654621216887),(1144,16980475997),(1145,12544330953511867547668),(1146,574473094970082794893887996036),(1147,3416421),(1148,3088741),(1149,841892317396766186440424194068),(1150,828762948092846230),(1151,828762947555868816),(1153,2924885),(1154,13134626772667739963428),(1155,1387138925356941332),(1156,1697886199932551188),(1157,1040450275608436886),(1158,810718859547385908),(1159,15348267596607023546456),(1160,1337635617702215768),(1161,69823915515782244624121992),(1162,1148519072331456665),(1163,38690090808138572675448852),(1164,70126146975197199200444552),(1165,842261651340263558),(1166,12618536781614682906631),(1167,8707705475438841536675),(1168,138548666081304),(1169,38690090763120720625705030),(1171,810736453880807452),(1172,117108458356764),(1173,99139628415845147576156228),(1175,99516003876888),(1176,1148520721666203798),(1178,842274297670262934),(1179,68009493651589786521206920),(1180,102815948365981),(1181,74225692909633),(1183,5030493195932348730587519055364216),(1184,837768498012233768),(1186,13134626775416653520932),(1187,1148522920890466438),(1189,126034243333491482748854292),(1190,138553498894401),(1191,138550948757569),(1192,6899906537417474179206),(1193,74960153085638142573183096),(1194,104466155413667),(1195,102266662256668),(1196,116560715481141),(1197,55617007930405251917725829),(1198,783714856385847430),(1200,12618117933655130808342),(1201,11806492703664705249289),(1202,140203706007739),(1204,8560248627436069265541),(1205,13872496541113680142391),(1206,84629271867924987473240072),(1207,1040449724912951449),(1208,138547123134529),(1209,31133492661725849324666884),(1210,16710795316),(1212,9408879910273145839760),(1213,89464311009554755215458312),(1214,89464311135655545251635236),(1215,123709555400902),(1216,11437445230550093021225),(1217,11437512782895236112425),(1218,968375087236694169),(1219,316949223900419794599369949204),(1220,124826092412248034099478578),(1221,13872496543862593617993),(1222,1693419987257696329),(1224,774704902177202220),(1225,84628054328766330044620820),(1226,13577380161132188991567),(1227,968378385838825625),(1230,1032473428561955796012945842181),(1231,107598567396306945705582628),(1232,1040432130579177622),(1233,13134568225872584286281),(1234,10957834409676634619940),(1235,139646634762305),(1236,139650191532151),(1237,1040435979809628329),(1238,1400686012485402712),(1239,66497819940298878983766128),(1240,11437373172956055093273),(1242,10921224649951651635208),(1243,11363649243207575085076),(1244,1582191373794443236556237485244420),(1245,12544339963460102823956),(1246,138552692867125),(1247,729669461565677632),(1248,7010586999660439797894),(1249,102265050898485),(1250,62870636635070970534658181),(1251,16913375413),(1252,11437512780696078565398),(1254,102266661511197),(1255,17046085661),(1256,139644688146485),(1257,463042169349179571497212215443),(1258,963870386016935960),(1259,8117346601489669456017),(1260,8117409653533988520083),(1261,842268249215500451),(1262,9371698170855431282807),(1263,36573843421020160629440532),(1264,70926889590848),(1265,905319193217540233),(1266,13872528070710259490857),(1267,13872514559911377379369),(1268,103367511405016791560798230),(1269,12544339963460102824004),(1270,62870636635070971071570060),(1271,3088727),(1272,65289927187904618030112904),(1273,1148522920622030982),(1274,855785096552431639),(1275,108203214796077944535818278),(1276,55617339931263982684496008),(1277,1144024266716422233),(1279,121504424001589),(1280,4722911469007931088964),(1282,38690090763120720625704982),(1283,117659958976631),(1284,108203214751036998446268454),(1285,11437445230550093045801),(1286,104465886920727),(1287,13872496543862459400265),(1288,64683508779089959310008409),(1289,13872528070709923864664),(1290,1026919682362179621),(1291,65289410679062857581273236),(1293,8191327264457341984921),(1294,6899906537418279641241),(1295,105015641899066),(1297,139646634795129),(1299,117659959255191),(1300,89464347821972611783745544),(1301,911162558709718157057434427433),(1302,124826092412243085223149587),(1305,1582191373794258791633498526580740),(1307,1135009369000779805),(1308,1135009371148746817),(1309,999917878961684551),(1310,9408879926765283516582),(1311,107598567364772951415431204),(1314,139104864895028),(1315,12544200349672429264915),(1316,89464347758918368374235141),(1317,3122224120148755144278218918196238449356472324),(1318,13208332683067693391913),(1319,55616823408919120069165201),(1321,1013431976714305617),(1322,17114579119),(1323,911200944945379585827231563824),(1325,118209580097588),(1326,7896035226495579521173),(1327,13134617770966043172905),(1328,17114603710),(1329,13134568225872584024105),(1330,31133566412661804620914708),(1331,1148518521636069520),(1332,111227706128470859347492968),(1333,102262098108469),(1334,71948319382800755134901420383700942856),(1338,13134590746069945851940),(1339,84628054220671142089334792),(1340,9150314730021503279224),(1341,1008895387510186133),(1342,828761848849571973),(1343,6051198665896525602885),(1344,7221379650771543236788617971671108),(1345,7971868421699069449157900547670052),(1346,17047134308),(1347,193137990638882247014594248710),(1348,96718788228421267012919313),(1349,76774906955189633609343124),(1350,1531272257522393108),(1351,6247281772059056059876542721105940),(1352,815246651652546713),(1353,12544182333624451440660),(1355,500916914047733688568053822463071360368656),(1357,11437512782895235981337),(1358,13577380161131920351280),(1359,1261056276323049479),(1360,108203214755541697383677987),(1361,89464347903035205851840537),(1363,815240603533221912),(1364,10920940892388331929605),(1365,6896326306411350215975420320514068),(1366,99516003680280),(1368,71946574860353840919886549875855400968),(1369,94565583691817),(1370,911162558709718158708312498217),(1371,89464347776934416151093256),(1372,819754096349077556),(1373,16979460148),(1374,99516272115740),(1375,10920940892388331905032),(1377,47152018017013026699575312),(1378,13208364209366676987945),(1379,59489889687644719326815724927050891286),(1380,13134568228071808999492),(1381,10920972448372451778596),(1382,815240603533221972),(1383,116556621840443),(1386,140203706269759),(1387,16911867933),(1388,12544182333623511719955),(1389,5030493192607359946244923663122552),(1391,89464348038150891925479432),(1392,9150616477794412150904),(1393,14499438109751106387972),(1394,824258248752439446),(1395,11363649242107861958661),(1396,59485062437015105915108400262820184068),(1397,16912842805),(1398,55617340003333672759754888),(1400,17114644705),(1401,911162558709727164258098618413),(1404,59489240908062784699889769356160589865),(1405,103367511432038939215175750),(1406,8412553066102185599013),(1407,8449514110450958409861),(1408,89464680070535919931039782),(1409,963869286773473345),(1410,12544781314024360525844),(1411,7708197101385844351988185783042116),(1412,17047691317),(1413,1693423836756508727),(1414,31133566426172603503026198),(1415,55616971036922052972101768),(1416,118780098020886115820675078),(1417,3969702803803924050140582934443889667879256068),(1418,421996660355358394052522362193109764456468),(1420,959355791340642368),(1421,113945612425733335698423846),(1422,127244054745455832122859556),(1423,886458763938104537795170590761),(1424,122060555935901),(1425,1693423836756500521),(1426,111225898279994892218408969),(1427,12483108922),(1428,13872789270140784484410),(1429,107598382910851808959569961),(1430,982954919004746136508650536964),(1431,65288746528717261757423752),(1432,13909331477518141374500),(1433,299617156656059768576068075556),(1434,102258474131485),(1435,16979435613),(1436,8006715690937836839061),(1437,6789194545579271716903),(1438,36573991008492346287743012),(1439,7221379650771543236786418746949652),(1440,122060555853971),(1442,7969961814929762885780),(1443,13134644792563942072356),(1444,57430728755272515146514460),(1445,70126146975193350909526149),(1446,122060556165277),(1447,1040432131384615062),(1448,8560118007651766509701),(1449,1148519072331587753),(1450,6899911046515465175184),(1451,7010605021757409886361),(1453,123153960378481),(1454,140203705983159),(1455,101167352037535),(1457,842274297670394025),(1458,1040457421293019305),(1460,102762421305909871135760404),(1461,13134568225872584187940),(1462,17114316987),(1463,1040434329870999715),(1464,9297974255401676275756),(1465,9150544416351278243960),(1466,4464575992130372706340),(1467,13872514559911377305665),(1468,6899870508621260685452),(1469,126033911292098154030465044),(1470,7221379654700699738004498948890644),(1471,881516071130456509336536031252),(1472,101167217672229),(1473,9334863215757997449268),(1474,933445479859576853178115334164),(1475,2596457950851226167821371431362580),(1476,107598235323386772274356229),(1477,6247281772059056059876542721064980),(1478,107599010140684363212816420),(1479,11437373172956055117849),(1480,123156577132593),(1481,810740296265924657),(1482,1135043460841013357),(1483,139100703694877),(1485,1643063366544856558554850835611652),(1486,108202661339699891323461673),(1487,1396170314471628838),(1488,15385071002865149321257),(1489,102262970974273),(1490,9334894769545644548229),(1491,1032487029973717286405496569941),(1493,828761848245624985),(1495,93696104951668803683893295),(1496,5030582327614918996534729945268344),(1497,11437512780695071825939),(1498,93696104699460626340290579),(1499,89464348029142592689324040),(1500,11437445230550092947478),(1501,1582206226354241226135316910358532),(1502,828762947891437715),(1503,17047134328),(1504,14647039066893768007684),(1505,49186790657690541945617043362045624329),(1506,846786653983331405525146026057),(1508,911162558709727164254541455369),(1509,102762421292397422382063641),(1510,574473094970082794893888233608),(1511,9297983254902872915992),(1512,60755754297986471634763909),(1514,107598567396306946577735716),(1515,138550545227805),(1517,8560230603689764896913),(1518,11363649259700249575429),(1519,16980353052),(1520,17047715893),(1521,85770296008732),(1522,16912711733),(1523,140200283398301),(1524,10847144907794660253733),(1525,103368729025234195102474310),(1526,17114521790),(1528,828761848849703060),(1529,101167217803285),(1531,9298167918983289970753),(1532,7951551351285401217082552576704534),(1533,140202229817542),(1534,1144013822027309205),(1535,972894623742074901),(1536,9371761233896007508033),(1537,12961311734124079178390182511727738884),(1541,85770296492097),(1542,12618036868861838139465),(1543,113643749955258445145481289),(1544,569519521424157798756376035400),(1545,9150400307211321622648),(1547,66497819940297229514997894),(1548,89464347903039054343880729),(1550,544750141209241382111973376052),(1551,1117018610058854465),(1552,108203214782565496453390406),(1554,13872528070710259261465),(1555,96718788444595699803430929),(1556,623991602165811931402925473836),(1557,84628054382822719511273494),(1558,7971754532725210340484412470247428),(1559,89464975272481545563455496),(1561,55617081717386495296479377),(1563,11437373172956323569689),(1564,421969743184182849975524084990973204103172),(1565,968378385771700377),(1567,113643749955258444944171081),(1568,1135009371953569832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2374410,get4 s2374410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2374410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170c08280c70edd 0x31e14483330eba 0x136424d825f12c9 0xb943b981f50b0a) (w 0xd6417789ab1692 0x14b41c5840c820b 0x196c2ac85af0a4e 0x65415088e10252)) (q (w 0x156423386788253 0x1dc429382b7156a 0x29b430581290b02 0x18ac3b486f70eca) (w 0x1b842fd86db1156 0x19442e188ad1512 0x1dd445a84f90542 0x22e4082875900b6))) (q (q (w 0xd64198875b0db2 0x10e4199866f0dca 0x9e42a941298512 0x1dc458885270bda) (w 0x49c2c0822d157e 0x13e415081950252 0x1d9421c8775116a 0x17ec31587690dee)) (q (w 0x4143ac8a890dc2 0xcc43ad86d91172 0xccc33786e5115a 0x31c02d82890b86) (w 0x2244063c3330eba 0x222a082c04717ca 0xb6461c81f50366 0x1cb4416884f15c6)))) (q (q (q (w 0x102c3298604824f 0x10e40208017107e 0x220a020c5890186 0x49c16c81b10c5e) (w 0x10457185cd00a2 0x17b443684850bfa 0x3dc07980fb007a 0x4c4146829501de)) (q (w 0x23dc61383731856 0x22dc45685e11156 0x167436c86e50db6 0x10e402d81050b8e) (w 0x664396882d109e 0xa243f585890186 0xcbc3da81e7043e 0x2f9406387d30ef2))) (q (q (w 0x2f940638879008e 0x22d44484041808e 0x16c02081058f32 0x1de40cc82890872) (w 0x1060238be5018e 0x18ec26c82d1130d 0x218c498888b01de 0xc4408d82ef1356)) (q (w 0x10408287d306b2 0x31c3bc81990186 0x2f94144843900b6 0xc743b04041808e) (w 0x10451c80c78666 0x11e2be8041808e 0x11c3e783290f61 0x3dc4b182a6820b))))) (q (q (q (q (w 0x235c4b686ff039e 0x1f9c414884b0192 0x22dc08282550f9e 0x16c45683730db2) (w 0xd4c37285e1153e 0x4161448439008e 0x3cc0d880151165 0x1bfc483837901ee)) (q (w 0x1f2406488d712da 0x16c1fe811b108e 0xc0c093c439153e 0xc0c3f041298512) (w 0x41461382950252 0x23242f088ab06e6 0x1b9436d88b7115a 0x10e402d83530db2))) (q (q (w 0x21d2082c289008e 0xa2408285c70606 0x12e427582ec820b 0x1f245c780f88253) (w 0x1b6445b83030fc2 0x4141b8857d06a6 0x104144843900b6 0xcbc194875c81f3)) (q (w 0x4144c8879c820b 0x6c619587748293 0x6ce07c80470f9e 0x1bfc4838bdd1805) (w 0x1dc438a82b30192 0x1d943b4875f0eba 0x1324262823e8393 0x12141a385b7084e)))) (q (q (q (w 0x3bc07d803d1606 0x30ac09887b90efe 0xa540e480c30656 0x17841b98c27051a) (w 0x1b9445b88ad1192 0x171c45a83530db2 0x10e402d85790366 0x11c17f80f90082)) (q (w 0x72614485910236 0x1b6445b81270ebd 0x1b6c45585e11192 0x22b41b98295184e) (w 0x16c21c83530dca 0xcac3e441cf8b8e 0x11c0e481b3039e 0x1dd20d9c0f90512))) (q (q (w 0x1d7406482b30252 0x15e436d87710afa 0x1bdc3b4866f0ebe 0x66c1b8836f0eca) (w 0x3e40d98199032a 0x104144843900b6 0x1dba0cccbe701f3 0x29843e481b38656)) (q (w 0x11c07c83590332 0x66653587ce81f3 0x1f220e4c04701f2 0x80e3fd81cf862e) (w 0x1f5c3fc82b51361 0x30dc3e342258f76 0x16c11283170f72 0x97e23c84ba844b)))))) (q (q (q (q (q (w 0x1b6445b81270fad 0x1b6c45585e11192 0x22b41b98295184e 0x16c21c83530dca) (w 0x89412f81cf0b8e 0x171c1a986d9116e 0x10414484390392 0x80a093c0f9008e)) (q (w 0x1b6445b822504be 0x11c093837106a6 0x3e402082890872 0x6ac075845e824f) (w 0x544384825300d6 0x118c1af8361051a 0x4542408a610cb2 0x1542075c7bb0ffa))) (q (q (w 0x17ec29e889d14a6 0x298437085b706be 0x2e0c381859b0902 0x16d428e80eb062e) (w 0x1b241fe84790af2 0x3ae45a89410b8e 0x21a0a8c48d1641 0x80a0dcc1b900d6)) (q (w 0x16c08d81c901d6 0x49c02082890872 0x1252075c0f9008e 0x2ca424086e102fe) (w 0xdbc1b88193164e 0x166c36e855482ff 0x5fc18b8b830e06 0x11e40cc85b50a3a)))) (q (q (q (w 0x3ac101836f06e2 0xa2421c8127008e 0x255a020c0f90082 0x3e40208047139a) (w 0x11e0a981668083 0x39434e8b79113a 0xd1435181f100da 0x46c43d89390e66)) (q (w 0x3ae02083310f6e 0x3944a881ab008d 0x1ccc1a286a300da 0xbbc5f840479272) (w 0x3ac023887a81f3 0x11e02083310f6e 0x11c075c57d1131 0xccc07540478082))) (q (q (w 0x104023877b024f 0x201c18e80ea808f 0x1f52023c041008e 0x5fe02080471612) (w 0x17540ccc1d91659 0x171c1528295122e 0x274444984eb0cb2 0x45441788510e62)) (q (w 0x16c46b80f301ee 0x225c21c87d50192 0x11c0bf80410fda 0x1b6c09488928393) (w 0xdc41b7835313a2 0xacc0e481950336 0x2144398805b0fda 0x11c3ea80c9105e))))) (q (q (q (q (w 0x1040bf88970872 0x21ec0d5863080b7 0x16c4a8877b00d6 0xcac3bd8be10e66) (w 0xc5c40383290f6e 0x10602080470faa 0x8e2023c57510bd 0x160c42e405b83c6)) (q (w 0x1f420bfc0410253 0x15ec44a817f065a 0x215a0bfc04110ba 0x1044ba41958a4e) (w 0x1040bf89bd0337 0x1dfa0e4c17f0aea 0x15c40bf41cf865a 0x1394260417f8392))) (q (q (w 0x21ea0e4c5870736 0xc943f741d9835a 0x253c40e87a30407 0x8361068a3c844b) (w 0x1e1211cc513099d 0x94e40a87a3039a 0x17fa12fc207161d 0x3fc30f426d8536)) (q (w 0x10b41fb8961082e 0x9e648188d884e7 0x1aa44678a5f0b29 0x13ac2ca428989de) (w 0x17042ca4291822a 0x10ec507429589d6 0xa9e29586aa854b 0x308215ac4eb1719)))) (q (q (q (w 0x19242dc42b78a7e 0x198433e42d1861e 0x168429185b085af 0xbfe2d187ee85db) (w 0x29944bd83af0961 0x177427a81d10936 0xd164db8639115e 0x16621a3c4e91831)) (q (w 0x168c31b435389e6 0x13d44d2897a86df 0x8b21b8c49b0702 0x88c5f443798546) (w 0xe2e36e85588447 0xebe08a85870f8d 0x1c34381832d0e5d 0x105e219859887b3))) (q (q (w 0xb7416c817b0205 0x109e0a98c168207 0x117e45088bb16d5 0x17c220ec01d0839) (w 0x88a246c2930546 0x14403c839b0c42 0x9dc58a80150116 0xb24096812b02f2)) (q (w 0x17845c782dd13d2 0x1a2c45b868d1192 0x32415981150d02 0x841cb405181f6) (w 0x127424d80f48043 0x21ea07ac42d0b0e 0x88e20f897f0916 0x8f213bc4ed1031))))))) (q (q (q (q (q (q (w 0x1b521cbc0630a0a 0x5c40b5806d029e 0x229425744a99272 0x24e44df84a88973) (w 0x248a254c63315d6 0x2f0436044bb885a 0x149c27684ac898b 0x4245278a668993)) (q (w 0x30cc53344f585e6 0x12ca27fc2f3040e 0x2bc4439451b86fa 0x3444fc4521911a) (w 0x9e613c8a3e8a47 0x16a2aac34105b5 0x15c5a5405b840e 0x167622489f08acb))) (q (q (w 0x103e20784110289 0x9e2208c6230a8d 0x205c399427983aa 0x1ec01c80370e12) (w 0x17be38280830102 0x15ec386872f063a 0x1bd457287e48be3 0xdc2f886cf0082)) (q (w 0x17bc18287050072 0x2c00180090daa 0x108e2118a108bdf 0x2c00480030dd9) (w 0x109424287328be3 0x1b3c21687190e3a 0xdc004857b084b 0x10a401d800b0006)))) (q (q (q (w 0xdc00484248be7 0x10a401d800b0006 0xf662f983d8884b 0x6a435d83330da9) (w 0x10941ec80e3027a 0x2c01a80370852 0x17cc39780030012 0xc01b80090846)) (q (w 0x1bb4214803b0016 0xf6600580030012 0x12b2062c0c515cd 0x155a211c6ab0036) (w 0x12c189442589d6 0x2ccc046822a8627 0x17d62be872e8be7 0x2c01b8aa7126d))) (q (q (w 0x1aea2fec6f5006a 0xc00485fd0666 0x1c8a2fec0410016 0x16043908b9d0472) (w 0x1b6445c803b0072 0x16242cb85fd0e22 0x4ec17c86fd07b2 0xd401b85f10352)) (q (w 0x164419986bb154e 0x1b5402086f50bde 0x17d400580030012 0x1a8c2428602806f) (w 0x1c6400580030012 0x238a01bc0370be2 0x1ec04180810b06 0x243f28037806e))))) (q (q (q (q (w 0xe6386800b0006 0x24005832b0d75 0xdc381870d0006 0xdc1818732806f) (w 0x1c3449d85f10072 0xe62bc853a806f 0x8e601b85770e55 0x1432181c4b7074d)) (q (w 0x12dc28743a7896e 0xea625b83a887b3 0x1482286c4b710f9 0x133c29044cb8996) (w 0x13362668520899f 0x86a268c4d10a41 0x12dc10e421b896e 0x14062808520843b))) (q (q (w 0x1442282c5050a41 0x83c290450f896e 0x14462a48520841f 0x14821d1c3a30a41) (w 0x8242904215842a 0x85e10b85208413 0x1482109c2130a41 0x231429045499216)) (q (w 0x12d625a85208be3 0x14820f9c1f30a41 0x12dc44345f596de 0x140e28185208bfb) (w 0x1482269c4d30a41 0x112c29045ff9342 0xbf625b82fc8897 0x1482301c4b710cd)))) (q (q (q (w 0x25e4290460592de 0x63e0c785208c0f 0x148222dc45b0a41 0x12dc60846099226) (w 0x18465b285208c17 0x148230fcb4f0a41 0xe5c29046219852 0xb4625b82d0872f)) (q (w 0x1922106c20d0a41 0x12dc5784521896e 0xde01b872a896f 0x11bc35d83330dd1) (w 0x1a8c240848f08e2 0x1b541d5807b07ea 0x188e00580090006 0xc00484b70d45))) (q (q (w 0x15d447a462f8016 0x19c42b9862f0a02 0xdc01d80350c46 0xd6001800b0012) (w 0x1445e585730d69 0x1c4c01582390da2 0x1af41fb84290bde 0x238c22a86710886)) (q (w 0x1ec0418081089e 0xc01a84590dce 0x1bb401b800b0012 0xe00480030016) (w 0x10fc20f4009801e 0x1f5c3cf875e8017 0xae0ca885a801f 0x166201ac39d1541)))))) (q (q (q (q (q (w 0x73412e40378872 0x146218898a8077 0x246a03dc003010d 0xc4e040818006) (w 0x21e00189468107 0x5620cac00313e5 0xc60b41598006 0x6e600181b88473)) (q (w 0x109a21fc00312b9 0x1142ec40038006 0x17743338271176e 0x18d431c839d1172) (w 0x299431480fb01ee 0x4540648245120e 0x9160fe849b0566 0x2edc137808d1775))) (q (q (w 0xb74505817b12fa 0x109e0fe82b3022a 0x16a444785711121 0x100420186370b32) (w 0x189c47b8a630962 0x190c37084270c4a 0x285408a884b0e4a 0x126c15982c3094a)) (q (w 0x100e06687950bfa 0x16a42f2865f0a69 0x14541ef856f009e 0x2b1412b808d0c82) (w 0x109c53184b10802 0x22bc2fc897d176e 0x212c39284030bba 0xb0c2528a15022a)))) (q (q (q (w 0x7f42fe849b0566 0x40a027c0cd0f2a 0x25f40bd826f0c02 0x22e43158a0b173a) (w 0x12435286af116e 0x2c341c083710962 0x7f424d82b3022a 0x212c39280bf009e)) (q (w 0x17f416184a5142a 0x2e2421340498f2a 0x18e445b85dd115e 0x12448383450c6a) (w 0x129450a884b0e4a 0x1e542fe849b0586 0x12412c82448093 0x1e5442587250bfa))) (q (q (w 0x12616184a5142a 0x13e34688b9158d 0x162c4f4866b1345 0x3341bd408d8736) (w 0x43403d40cd95b2 0xbcc10783968207 0x1b6c4788b7a848b 0x9662e389e484af)) (q (w 0xa1a2c4750b69 0x6ca001c8790b66 0x6ce40985b508ea 0x1eb449c8a7b0005) (w 0xc5c194876f0ff6 0x204c020874b0656 0xe43c81b310aa 0xe001857b10f1))))) (q (q (q (q (w 0xc3e4857d10f1 0x6ce47685988007 0x1b94456815d06e5 0x10720aec6db1156) (w 0x7d42674371821a 0x169c4a6881287bf 0xae41b744038006 0x107629085be86df)) (q (w 0x164a221c8cf0b29 0x113e2ad85631662 0xf5c1c482d707e1 0xe26199800285af) (w 0x1f221ebc32d0005 0x2154280c3d70b06 0x17453345358082 0x16ce08489308b53))) (q (q (w 0x14d43a585a717ed 0xf5c3e445358006 0xd6416843d78a6a 0x5bc040816a85a3) (w 0xf5e1eb881282df 0x1a1c2b188af0991 0xab4155807a8a6b 0x204c18e80028bcb)) (q (w 0xb7c17688a68bdf 0x149c47b86eb0bd6 0xe261c488128bfb 0x204c001858102a9) (w 0x1bb40368bd08c03 0xe1441b85fd0152 0x12b40df837d0702 0x1bac2d8856317aa)))) (q (q (q (w 0x211c413871b11ee 0x29ec5ad83d70f22 0x100c2f787fb1272 0x215440980410e96) (w 0x17f600188750a4e 0x2c2c29e8b5d0fc1 0x17f436586db0aa6 0x1dbc30088710a4e)) (q (w 0x21ec2f787fb0712 0x13e44098b9116b6 0xc1eb879110ea 0x1ec125830e8713) (w 0x183c376806d0342 0x24e453d89d7010e 0xe24232846b0ede 0x17bc3fd887b0806))) (q (q (w 0x204c020874b0006 0x15dc0aa438990aa 0xc409838910ee 0xd645b640038a02) (w 0xe001881282ab 0x1421c4c4311789 0x21421ebc38913de 0xa201c003096e)) (q (w 0xcb4427445988b2 0xa25bc80d0ae2 0x171c406445588aa 0x17be2ca85019096) (w 0x212c54e82a11019 0x17bc37085fb0a02 0x13f408a84b7109a 0x2122280c4b7109a)))))))) (q (q (q (q (q (q (q (w 0xed41be8381096a 0x12d61f283e3086a 0x2124293857b109d 0x1e9c25a88430afe) (w 0x265454e851d053a 0x1b8c370861b0bf6 0x100c08a85c70b2a 0x212c27b85010f16)) (q (w 0x1b3225ac4b7109a 0x12d440644438886 0x14061d18222896b 0x133a2f7c5c71095) (w 0x11bc00145fd8746 0x1096150842488df 0xa300c57b1085 0x1144001444d889a))) (q (q (w 0x11e623c800288a3 0xa0d5c1ab0005 0x11dc00141a98352 0x1216242800288ef) (w 0xa240c4810005 0x122400144838906 0x121e24380028913 0xa1f9c3f30005)) (q (w 0x1104001445788ae 0x111622280028883 0xa21ec43d0005 0x11fc001447188e2) (w 0x68e0d1800288ff 0xa0d6c1ad0005 0x123c00144998932 0x124e2498002891f)))) (q (q (q (w 0xa24ac4950005 0x125c00144918922 0xe36229838c8007 0x2f12028c58b00a1) (w 0xbc446844978b16 0xc4e27483128c47 0x9ca1ebc58b07ad 0x15f43e142738b1e)) (q (w 0x189e2b8884c89d3 0xf961f383e50975 0x88a1f3c4851435 0x4bc111c3a30892) (w 0x180402083e50e8e 0x1c440686270bde 0xf4c1e8807700ea 0x20c425a84e88893))) (q (q (w 0x15dc3e144498892 0x17be242812e89d3 0x284a224c4030891 0xa2c2a546018b8e) (w 0x124c051848e8c4f 0x123e1d1800a8147 0x4542e084430aa1 0x1f0c426852709d6)) (q (w 0x15fc2c185751092 0x112442783e907c6 0x17bc42844439096 0x149c27585508bdf) (w 0x112442783e907c6 0xfa625b84e887c7 0x213c1f285c11095 0x210c1f4884d0892))))) (q (q (q (q (w 0x11045fd43e58886 0xf441f2812f0746 0xf4c038807700ea 0x16043e143e590a2) (w 0xf961f28831096a 0x12d61d18441083d 0xfa4426842d0bdd 0x1d41e884431086)) (q (w 0x107c1e9807100ee 0x10d409788310746 0x1d40388429085a 0x210c1e983d100ee) (w 0x166c1f4884d0886 0xf8c27586cd119e 0xf94424884b0b82 0xfa44268449109e))) (q (q (w 0xe7415b40718806 0x1ce402087a280eb 0x4be4f3875080ef 0x1b9c49c831d0e7d) (w 0x36c02080e501aa 0x36c03b8041125e 0xb0400d800087a3 0x22ac47b8945167e)) (q (w 0x12ba1e9c49b0b0a 0x204407a82c10002 0xe1c40585050bfa 0x1bac59f8b7d0a62) (w 0x1b6c34688ab11ee 0x202438585930db2 0x1c42d18439043e 0x179429c81b881eb)))) (q (q (q (w 0x16243ec82ef16be 0x8240de824901ea 0x1fbc0f281af0586 0x129440e85c11272) (w 0x15dc40d881909d6 0x284c1e986da81eb 0x1c2c16184eb01ea 0x10e410f81af1012)) (q (w 0x170449c87ef0b46 0x20742bb881b1032 0x1b5405b857d044e 0x1d0403b80d501ca) (w 0x206207ac0db07a2 0x160440e88150a4e 0x3d61e880f50afa 0x166c07888a90db5))) (q (q (w 0xff421c84f90b82 0x173c18581bc8373 0x8b407981f505aa 0x2a1c0488045025a) (w 0x267454d89831496 0x22dc12d85e10c56 0xdc36c86e50db6 0x168c0d782b90b12)) (q (w 0x82603884f30872 0x3bc04889b505d1 0x1784022812d0262 0x6e440c42278c56) (w 0x1ac0d582670a3a 0x17342f6817300f6 0x854108849b0582 0x6bc404870b0376)))))) (q (q (q (q (q (w 0x267449c87ef0b46 0x1c43a0843909e6 0x15b458284908373 0x202c0ba844107e6) (w 0x4b4095804b150e 0x1ec07784850356 0xba41b282430492 0x6e40de8a5d16be)) (q (w 0x1784455864b0b46 0x1f6401b86e5044e 0x202449c87ef0412 0x10e4279815b0e16) (w 0x5d603880b70e82 0x17442488465148d 0x202c30b844107e6 0x4b4095804b033e))) (q (q (w 0x1ec07784850356 0x29745af82e906ca 0x1d04385815b016e 0x14da0dcc1af1012) (w 0x12fc1a3854515d2 0x85424d82c104e2 0x1cc13581b903ea 0x1784315822702ea)) (q (w 0xdc36c86e51172 0x8243ec85a3035e 0x1c2c40489390fde 0x22ac279899d02b6) (w 0x1c405b87410872 0x121425a880a80e7 0x102c40f818f0702 0x22ac039855f0b0a)))) (q (q (q (w 0x1fbc10487d90872 0x1c2c3a088091272 0x166a039c0b702b6 0x13cc03986db13c2) (w 0x20542bb881b0872 0xb342be8581103a 0x1b540f280f50f0a 0x36c03b83d10e82)) (q (w 0x239a039c0d501ca 0x171c21683f702ba 0x3d61f983c680ef 0x56e2b582d30981) (w 0xda0aec4350b31 0x1a7a0bac0c91212 0x1c44dc418f80e2 0x6ee03889728373))) (q (q (w 0x1752104c07106a1 0x1c4519421580e2 0x1e60388078844f 0x1762121c0710bd9) (w 0x1c41ea425b80e2 0xb06038866c84e3 0x172a166c0710ba5 0x1c454142d380e2)) (q (w 0xc2e03888d485ab 0x2a1a1a8c07109f5 0x1c41a7436580e2 0x7e603881f8869f) (w 0xdea1e9c0710c25 0x1c421b437b80e2 0xf8e03888a687ab 0x12321f2c0711625))))) (q (q (q (q (w 0x1c421343e980e2 0x1c603880cc8807 0x3361fb842b0811 0x1ee2045c08b06c9) (w 0xbf42cc43658afa 0x2a17ec59109ce 0x218443783a308fe 0x10cc21c811b13f6)) (q (w 0x10264f388928017 0x2e0058a231645 0x2c4498a230469 0x7406889dc8017) (w 0xbc44c28111168a 0x23bc204401d9352 0x170c2cd42358b22 0x21bc222801c8813))) (q (q (w 0x7608a85870faa 0x23fa1b8c07d06e1 0x21bc0d682f10222 0x4542c3801d0faa) (w 0x745bb881e803b 0xf240058757046a 0x5be0a9816e8017 0x8ea11ac939159a)) (q (w 0xa640dc43c980c2 0xd1c51481cb051e 0x72e0fe804b0626 0x1ea403581ab02cd) (w 0x2d4469428f8662 0x1ec040818d02ce 0x24e418a824b051e 0xc743fb83310f52)))) (q (q (q (w 0xb3c2f28300831b 0x58c36781f104c2 0x6341868189029e 0x1fdc3e28939046a) (w 0xcc418e832d0f52 0x23743e241638b22 0x6363fb8959063a 0x7c60c6835910c1)) (q (w 0x59a0b1c16311b9 0x2184043806b034e 0x63449c8acd02c6 0x11d411c416383e2) (w 0x2060d5808083e3 0x1b3c03d81911681 0x18c4036816500d6 0xc540f8824b0102))) (q (q (w 0x24e40b187c5137a 0x15f43e24081831a 0x58e198885f0652 0x2060a980810f52) (w 0x158c14a88f917a9 0x2c7437785b10ab6 0x120443041658a4e 0x8d62bb885c83e3)) (q (w 0x8e646e8333101d 0x203c11c80810ed5 0x218411a81f10b76 0x7c61d1845c8103) (w 0x1fdc2be8acf10bd 0xecc16b40818102 0x12cc2ac8b25002e 0x14ac0e6829b045e))))))) (q (q (q (q (q (q (w 0x1b6c366862b11ee 0x13ac2ca82890dca 0x51e0a383e2846b 0x28241d381f50785) (w 0x75c16b83ad0756 0x25142568559037e 0x1b8445c88f70bf6 0x164429586d90db6)) (q (w 0x126c2c2808909d6 0x8d62c482348473 0xa3e28584550b3d 0x125214cc1a90289) (w 0x424304429b88ca 0x33c35142d78bfe 0x229426443a381b2 0x6021d6c4f70a4e))) (q (q (w 0x23dc54043b388a2 0x109e36d83c39156 0x9c221bcc01103d 0x2f420385d708d2) (w 0x2b242b4849f0032 0xe042568b7d0966 0x3aa221c43509e2 0x11ac0754437886e)) (q (w 0x11265c084b881d7 0x210222ac1d911fd 0x44422a446988ae 0x36c14c44558b3a) (w 0x13ac2938b3e8533 0x207a246c8f71156 0x10de21b87570082 0x224a25ac31b0ef5)))) (q (q (q (w 0x160c43044b792d6 0x165221bc4370973 0x32448344e99352 0x6a422b849889f7) (w 0xde602283788a6f 0x29222a2c1151391 0xe141f1455b83a6 0x16c42b184ad1712)) (q (w 0x17322afc2ed0bd6 0x30b416c80f303ee 0x199401a40f395c6 0x3ec07b82150372) (w 0x15b616985e2806b 0x4b22cec43908f9 0x2b7a045c12b0116 0x3ec502412b853e))) (q (q (w 0xfec07f8418825b 0x97459b8a00853f 0x115c50b43fb8702 0x172e19688908833) (w 0x5ba2e7ca5500f5 0x69c4e9447388e6 0x183c043835b06ba 0x2e9437845d3819e)) (q (w 0x1043a888930ba6 0x1ec449c857b10b6 0x172c18b88010362 0x172e1f980028363) (w 0xa2c1b545d5835a 0x1ea1b5c195010e 0x14ec2da45d7835a 0x17b619481b08bb3))))) (q (q (q (q (w 0x16dc051836b0925 0x1ea1b5c44517da 0x2fea2f7c1ad030a 0x95429d45fd887a) (w 0x13c36c85928a77 0x10c41cd84e50b0a 0x18c22b81428bff 0x150c12d86a08c13)) (q (w 0x13c24b84c302fa 0xe6c2c5868d1172 0x150e2288144892f 0x1ea207c40f0931) (w 0x6b409d460f8416 0x137c272883a8c27 0x185e179861289bf 0x3840c085d70289))) (q (q (w 0x606214842d1066 0x60441a84850c15 0x60602b82f30852 0x4442ebc9310c19) (w 0x175a305c80b05e6 0xe9a2ebc80b05e6 0x1644179823d0afe 0xc24156827c8c53)) (q (w 0x1e9213ec1bd14ce 0xe9c5a8862f8652 0xa404a85428c6b 0x3842c886350722) (w 0xecc03d40958f82 0x19c40708583012a 0xbcc314820b040e 0x18bc3e040959016)))) (q (q (q (w 0x1e920f6c1ed03d2 0x78c0ef8839054e 0x171c0df81ed0ce2 0x20ec405809503bf) (w 0x29fa04ac8410b52 0x25c3e084ad01be 0x1e9415784d70a56 0x17920f6c49b1076)) (q (w 0x1b6c47b81ed122a 0x90410581810b26 0xbcc1d38839047a 0x171c26f85850b22) (w 0x20ec0ef88410b52 0x107413041ed9016 0x11ec1ab806905c2 0x20d4502807b0bca))) (q (q (w 0x175c30580ef021a 0x77c42082f30302 0x254419880b0b8e 0xaac57640959076) (w 0x16a417980950303 0x202c41d81df1082 0x18bc0f685810f82 0x202c0f685810f82)) (q (w 0x81c13e84fe812b 0x21040ef80950ce2 0x25640582f31076 0x185a0efc5b30c19) (w 0x82c0c4807b00ba 0x3445de82e7016a 0x77a05ac10905e6 0x77e420880b05e6)))))) (q (q (q (q (q (w 0x7b62d984f51385 0x25405a81df0f81 0x2d617981ec812b 0x16cc05a80cf1385) (w 0xcac3bd40b585e6 0x2d40ec813b019e 0x2d602e810905e6 0x201c171893500f5)) (q (w 0x299c08482f3062e 0xfac4e240b5816a 0x10fc03d85e5076a 0xa40c081a106fa) (w 0xe8c02b81e900da 0xc5c4038a1d0d46 0x1b8c30d82f30f6e 0x1dec2c289a70b2a))) (q (q (w 0x68619484310736 0x1a8c4ad8b630d59 0x684437811111fa 0x68619582f30ef6) (w 0xe3a0ecc44507cd 0xf2a052caff014a 0x6b40a141df88ae 0x37c034805483db)) (q (w 0x1db454887aa84fb 0xc5c18d83190f8e 0x188c0838b02854f 0xa9c3fc8359043e) (w 0x19ca153c86f1022 0x204415383290662 0xa9c1798996854f 0xabe02e81ec8557)))) (q (q (q (w 0x18240c883031435 0x83c15788ff00f6 0xbcc22289850416 0xa9e15582a70222) (w 0x13941cd877d181d 0x10541d287c10c22 0x183c11e42ab8b0e 0xea436881ef014a)) (q (w 0x18c28482d71232 0xa9c20a82f30556 0xe3e086810901de 0x1741ab825f0da1) (w 0xe46086810905e6 0x2f6a1d9c1950b7d 0x25a41e686d1040e 0xf9e02e82f308a6))) (q (q (w 0xbcc2b2805b0da1 0x6f41c8825080b7 0x78c5a98a670612 0x1f545de86d111fa) (w 0x125c36c41e385e6 0x1f141fb87cf0c02 0x10a422887c109be 0x2240d682af0c12)) (q (w 0x83c368810914ce 0x1f440f181f5040e 0xa9c17987d50ae6 0x12241d941e38e02) (w 0xb5c03e854b0faa 0x7bc179823d0416 0x218a0f7c1e300ae 0x1f5449887bb064a))))) (q (q (q (q (w 0x16c0f785e50f3a 0x78c00284a505e6 0x7be160869a80b7 0x654175423d9526) (w 0x8f405b813b035a 0x22ac60682b702fa 0x1b6436d868d1172 0xfdc1558c0f0faa)) (q (w 0x162c3df82f30f8a 0x15c16b839b09aa 0x1f04153843103c6 0x141c3e885c70a12) (w 0x5020bec7cf00b6 0x8f20a0c45101c2 0x22ac05b8c0d056e 0x1b6c09d868d1172))) (q (q (w 0x303c0b981850db2 0x5043e2817d07ee 0x1f441cd84310b8e 0x135428485070f82) (w 0x162c3df82f300b6 0xa9c0f1805705ae 0x10b41c7405b8f9e 0xa9c2b987d10b8e)) (q (w 0x1f1202dc05b0f9e 0x1f5202dc05b0afe 0x5140d6814194ce 0x2d4a0bec45105e6) (w 0x4fa0f1c7d505e6 0x78c03d810d030a 0x1144179817d00ba 0x78e02e814082fb)))) (q (q (q (w 0xbcc15788ff0285 0x146a128c1e308a2 0x14141cb83cf037e 0x233c61f87c107e6) (w 0x2bcc36586cd11ee 0x161c275852b0b8e 0x134c3e887cf0a7a 0x1f2c153841503e6)) (q (w 0x81c06e845100b6 0x944086825f0f3a 0x5f407080d30da2 0x7ce0a081e305e6) (w 0x10c42e382390c01 0xf9c14687c10f9e 0x81c1fe87cb047e 0x944086825f0f3a))) (q (q (w 0x5f407080d30da2 0xea40a081e305e6 0x16c153841503e6 0x8e62ba87d081a7) (w 0xf1a11fc3f3074d 0xea422883a7081e 0x8e40698591047e 0x944099814103e6)) (q (w 0x1054179817d03c6 0x19fa069c05b054e 0xe043e0845707e6 0x134a099c05d06fa) (w 0x2bcc24d853d041e 0x1b8447b85fb095a 0x10b42e386df0db6 0x21620bec52b082a))))))))) (q (q (q (q (q (q (q (q (w 0x13ac0be41e38ae2 0x50409981e30fa2 0x16c3e580d30f8a 0x1f3c3ce82a7082a) (w 0x1a411f80a68267 0x1b44107817d96a2 0x17940d681090722 0x174179807d04be)) (q (w 0x1b6c4868c3e83c7 0x4ec05b8b691156 0x1f443e0858703c6 0xbcc214845908ae) (w 0xa9c3e283f70f96 0x6b402e805b01a6 0x1f020f9c1410266 0x7d4107828f0bbe))) (q (q (w 0x5141c881e3016e 0x6b409981f3055e 0x34c3e2814100ba 0xa9c179805b0f96) (w 0xb842a585b880b7 0x1fc338884106ae 0x424179807d04be 0xfcc28583cc81a7)) (q (w 0x177c0df8b3a8267 0x15d407641418836 0x171429e86b081db 0xfac42f85b90056) (w 0xb84053857110b6 0x3841ab806910c2 0x136c0a0856101da 0xab402d81150936)))) (q (q (q (w 0x2dc084807d04be 0xea409980d30736 0xbcc1578145082a 0x14f4263402b854e) (w 0x13540fa82e10b72 0x15d42cf835710ae 0x34c01588850d6a 0x3bc03e825f0266)) (q (w 0xea417982af0212 0x5f2015c2a7082a 0xac00480d3855a 0xabc084807d04be) (w 0xd5c004402b85e6 0x1f412f802b041e 0xae17982af0212 0x6c42e385ff0129))) (q (q (w 0x15b402640e1854e 0x19a434083bb1526 0x14fc053804f07d6 0x44034839b0856) (w 0x20f444783f7098e 0x20ac5b9885d0dae 0x1354284850701c2 0xb5c11b824103ea)) (q (w 0x42405b802b03d6 0x87c157814501de 0x16c08a82a70236 0x97c156808904aa) (w 0x24aa015c2f300fa 0x1a402a80a706fa 0xab408481370dae 0x10a4179807d04be))))) (q (q (q (q (w 0x6ec0a380ac80ab 0x1ddc2058a930706 0x24c456d80b71006 0x15ac25180550276) (w 0x19a434085f90982 0x13c34a86910a7e 0x1f412f89e9098e 0xfdc394882b0852)) (q (w 0x223c27082a70736 0xab40f5823703ea 0x1a5c401405585e6 0x154077893115b6) (w 0xbcc03e825f022a 0x20f444b845110ba 0x177a02ac45708b2 0x2ef409d81f5016e))) (q (q (w 0x34c44086d70212 0x1f412f82a700aa 0x20f4228885d05e6 0x24fa02ac45908ae) (w 0xbcc02a820f177a 0x275c35d405588b2 0x280405b80cb08ca 0x6fc2e383810bb6)) (q (w 0x1e3c35a86710d9e 0x2ef41ab82370de2 0xab4153820f05ae 0x2b6179807d04be) (w 0x2d43678b750d69 0xd5c11b81bf03d6 0xbcc03e825f055a 0x15843b540e1812a)))) (q (q (q (w 0xcb419580ed9556 0x3bc1eb813b016e 0x130402785690942 0x22e445580e103ea) (w 0x16641cd86d90db6 0x15405684df012a 0xac214845108ae 0xa9c179807d04be)) (q (w 0x3b2015c05b022a 0x2dc1d9832d022e 0x14f41eb813b08f6 0x130c2b484a101de) (w 0x7d410384c1009e 0x2541cd845105e6 0x22ac36c88b9054e 0x115c26f85990db6))) (q (q (w 0x156214805b022a 0x2b61798b5512b1 0x6844f4819513e9 0x1a3402a80b5015a) (w 0x2542cc839b0db2 0x45415382f309be 0x1144214805b0056 0x299c356405588ae)) (q (w 0xbcc02a820f16aa 0x2202ac05b0056 0x1ec12f818103d2 0x1540a18b2f0212) (w 0x1a8a02ac02b05e6 0x97c0c081e914ce 0xbcc084810d00f6 0x6541b482ea815b)))))) (q (q (q (q (q (w 0x2b40a18459112e 0xae179802b00aa 0x15603d82e31385 0x7a402a81090011) (w 0x61403d825f0302 0xbcc01581a9035a 0x1f447f402b80b6 0x4fc22b806480ab)) (q (w 0x1406880550276 0x16178810d00fa 0x18ac11682a11125 0x10b427382fd0dca) (w 0x10840a1886f007a 0x128411e405588ae 0x7241cd83f715f6 0x2dc34688b91156))) (q (q (w 0x4ec36c86db10de 0x19421a898d088a 0x1c02a884106e2 0x5cc03e80850436) (w 0x60c3cd882f021a 0x1560fa801d0322 0x2ff409d801f059d 0x43402a845b0d46)) (q (w 0xbc448a8183000a 0x434173810d15ca 0xbc448a84b905e2 0x161788915177e) (w 0x184a00fc2f10135 0x85c115807b007a 0x11b202ac2e903ea 0xf8c34c80bd0b5e)))) (q (q (q (w 0x4240d28043059a 0xf8424f849d00aa 0x22ac47b84070962 0x1b9436d83f70c56) (w 0x1114132825d10de 0x20bc39882f1003a 0x10d42ed80b716ea 0x225c1c081bf09e6)) (q (w 0x2f414c877a80ab 0xf8424f849d07c6 0x101c258803d0086 0x18ac45588f7034a) (w 0x99412e86e50db6 0x21bc084858707ee 0x2dc02a8b45003e 0xbc421a83810bb6))) (q (q (w 0x225c279882f0e62 0xb544494043837e 0x156417839f0cc6 0x7c5fe81b715c9) (w 0x15425283d880cb 0x6941cc803d179a 0x1a3431588f713d2 0x166436c86e50db6)) (q (w 0x424088886f085a 0xff400e806501de 0x6fc44b84f3094a 0x1e6c2bb80431082) (w 0x10c4208457000a 0x10e2bb879b000a 0xfdc4558bf316d1 0x11142cc886f0db6))))) (q (q (q (q (w 0xbc42148469003a 0x23ca02ac89709e6 0x19645582f117e6 0x36c20680eb0ef5) (w 0x1944378b45016e 0xe0413286db1156 0x278a04dc2f1086a 0x30ec4c28455050e)) (q (w 0x278c0f640ad85e2 0x2d6170828700f6 0x3d40a1839917d5 0x38603d89e3035a) (w 0x1a8a075c2990969 0x3ac02c8bbd037a 0x2d41418355100e 0xf641e540eb85e2))) (q (q (w 0x85c10886a300b2 0x4244f4839905ca 0x10b400e82f101de 0x38407582e7112e) (w 0x1b6c346806506fa 0x21bc21685990db2 0x7404d8841015a 0x225c27984a505e2)) (q (w 0x1e6c2bb804300aa 0x7625c8a85000a 0x10e240846f0929 0x34103893f14cd) (w 0x15c05280d280ab 0x7a412283a905e6 0x225c53382a7082a 0x206c02b802a80b3)))) (q (q (q (w 0x9f42c1839280cb 0x225c53380650b02 0x16636b80590dae 0x225c17985a900a9) (w 0x4ec068802a80ab 0x1640848a6700ba 0x15440d889705e6 0x225c0d68a668057)) (q (w 0x512015c7970056 0x299c0d680f5004a 0xbcc12283a908ae 0x15c44b82a7082a) (w 0x37c53c8148804b 0x10a02ac0071036 0xdf444a80290132 0x32c066840b08d6))) (q (q (w 0xfb42b6405987ee 0x19c1be83b50772 0x135c44080590eee 0xe6c00887971056) (w 0x2e54046401189c2 0xa9c2c0857d1102 0x164008805a80b3 0x23dc2fb85f9056e)) (q (w 0x27a434786911156 0x10a422880ef10ba 0x46c02a81450276 0x1ecc40d889705e6) (w 0xe6c20a860300ae 0x9441e84e1054e 0x460d687970056 0x14e42e845100a5))))))) (q (q (q (q (q (q (w 0x1c179874f059d 0x14e179805280ab 0xa402d80b704f1 0x14c1fe839300aa) (w 0x8dc44080a1012e 0xbcc008820f0c22 0x20f402b87b31036 0x10540158025074a)) (q (w 0x225c5338797054e 0x254c18440118f2e 0x9644b82f30b66 0x94029c3191005) (w 0x1e5c00887b31036 0x14c40d40118056 0x20f2029c02b0f66 0xea4295845f03be))) (q (q (w 0x8c411980271102 0x9457081f5041e 0x6fc02985b30612 0xa9c20a82f30022) (w 0xac3d98797112e 0x5fc3a94011911e 0x2d2008c81b0022 0x15f43ce402588ae)) (q (w 0xae24085ba804f 0x14e0fa88a3041d 0x17c07086890289 0x1561fb845700fe) (w 0x28b202bc4fd1545 0x139c4654059857a 0x139c36980658b12 0xaf45da40678b12)))) (q (q (q (w 0x4c00c822a811b 0x26e2d5856e8027 0x12b4564849b0a8d 0xc142be86c8814b) (w 0x1d6a056c31d0f6a 0x2f0c61740b5868a 0x17340cc8246819b 0x5ec12182150c5a)) (q (w 0x22dc15985450dfe 0x37e1a582da81a7 0x226c1008349173d 0x29a2070c8b9116e) (w 0xcac05a40eb8a7a 0x2eba013c039004e 0x146428b40398692 0x3b62408b4c816b))) (q (q (w 0xccc3ad87b708e2 0x9c3da80ad0f42 0x2b62ea8086804f 0x71416e85f30069) (w 0x3cc2e68ae304f6 0x29345d9839d0cc6 0x13cc2c481fd158a 0x4c15180d2806b)) (q (w 0x3ce45b8b01011a 0x1e8a088c4750bb1 0x32413f4027804e 0xa9436d88ab0876) (w 0x14ac0ea84b2822f 0x15e4088413384ee 0x4ee26e877e8223 0x8520a0c3650fd5))))) (q (q (q (q (w 0x2b42dd41478cca 0x200c0a4c481015b 0x164438b87d5063a 0x25d4020873b0f82) (w 0x2942a941738f7a 0x5f61f58498814b 0xe0420385350d09 0xdea0bfc42b07ee)) (q (w 0xef426484b3002a 0x1a342fb88af053e 0x149c27686810d0e 0x307442c40158b1e) (w 0xfac00a88d9016e 0x10ac1c087010932 0x11ac3ae846708ca 0x1d740d485c502fe))) (q (q (w 0x562e2817f08d6 0xdac19984710eb9 0x124a0c0c7d5090a 0x1194235847b124e) (w 0x6043e3817f002a 0x1c5c2b887cf0b8a 0x1e4c0b9859112ea 0x119424c40158ae2)) (q (w 0x1ee400a87bc8303 0x2dc4a540158f96 0x27c2ac81450d96 0x5fc232849907d6) (w 0x149c2e283f70856 0x1f3c5c987c7035a 0x1c5c0b9844b0c0e 0xbdc2cf84d512ea)))) (q (q (q (w 0x143c2c887d500b6 0x167c3e581730756 0x543de805b05ee 0x66c3de401588b2) (w 0x230c25181b8813f 0x163445b88b91196 0x119c1bd417383fa 0x5439d417f8176)) (q (w 0x124200ac573013e 0x16fa04fc1ab07e6 0x27c3c98183810e 0x1b6445c84bd0a7a) (w 0x1f2c26c849b0b2a 0x1f4c2e184770afe 0x1614242841f0732 0x1d7204fc0150fa2))) (q (q (w 0x1f343e0809f17ae 0x1f042148485083e 0x1f1421987c70876 0x1f5400a87d10872) (w 0x10e43e2857b0f7a 0x22a04fc0150fa2 0x11ac1f180bb02f2 0x22e375899d0a62)) (q (w 0x154a05dc6d91615 0x214a0bcc5c10a5e 0x1d320c2c7490082 0x276c36b41918082) (w 0x3ec5888bf8832b 0x66e2c087ce8333 0xdaa0d0c05b0f71 0x24342cd41a5890a)))))) (q (q (q (q (q (w 0x6c600a87d1035b 0x543e8890d0b2d 0x1f4427b87ce836f 0x122c24741bb802a) (w 0x16141d781bb0f82 0x543e887d5036e 0x181439d41b18362 0x1f140dd80410f82)) (q (w 0x16241d781b10f72 0x543e881b70b0a 0x6b600a87d1035a 0x22ac1c289eb0a61) (w 0xa240cb41b18dd6 0x13dc0ae41978b8e 0x1cd423c80ec82bb 0xc5c3ab873f0656))) (q (q (w 0x3b62be873b0e82 0x4ba0dbc52b1455 0x162456288b90db2 0x4be55680ed0eaa) (w 0x1cea0ddc0ed0ea9 0x4be076812f1242 0x1b6445c8ac51029 0xcb427385890b2a)) (q (w 0x22e4562887e8393 0x1a94531887e83bf 0x7242e085ad03be 0x2ac413781b88393) (w 0x18ac08f811d0026 0xd1c5548280823b 0x714092822a823f 0x198c57185cd05ba)))) (q (q (q (w 0x156c5d98033073a 0x77e2c18080824b 0x126c0338439013e 0x7260e4887f025e) (w 0x67c2a7815f1149 0x10ec4c9801b077a 0xfc009839d0456 0x8540dc86190cca)) (q (w 0x47c1b3829307d2 0x128c38f80fb01ee 0x2c7c46184c306f2 0x2ecc1bb8065158a) (w 0x22e42f0862b0c36 0x1b6437286e3116e 0x16240e485c113ce 0x57e09781fd09ce))) (q (q (w 0x22e436c8589082d 0x6e62bd8856833f 0x72621c857b101d 0x205424d8067103a) (w 0xde4554817280cf 0x22e4070862b06ee 0xa840fe86d90dca 0x25ac0dc888283c7)) (q (w 0x1624033804103c6 0x16242cc406789ce 0x19c43f41b989ce 0x4bc0af88b9158a) (w 0x19c2bd889083c7 0x29920f5c15f025e 0x1f1409285450242 0x191c0f580811046))))) (q (q (q (q (w 0x10cc43f8ac50d72 0x1b6401b81b90876 0x57c03381e30c4a 0x4bc0fe84e70b12) (w 0x10e42bf885a80cf 0x139c2c489108243 0x57e2bc8066824b 0xa4c0a341b99122)) (q (w 0xcc08f839d01ee 0x19426188c30946 0x22dc45c8bb306ee 0x139c0fe83790b12) (w 0x78e1f6830a828f 0x5cc332801b0742 0x128407b8293042a 0x230c02583470626))) (q (q (w 0x22e40a3861b00ca 0xde436c86e3116e 0x139c09781fd024a 0x57c416872d0b32) (w 0x4960dc84e70b12 0x16242bf8259101d 0x49421c81b900ce 0x18ac0a3415f825e)) (q (w 0x10ec0af86d90dca 0x49609781b9024a 0x5cc00d81e30779 0x12c1a383130526) (w 0xbc07b84a10876 0xddc0328379028e 0x22e4315861b1186 0x1b6437286e3116e)))) (q (q (q (w 0x7f4273858913ce 0x1e603c82a88097 0x172430e82c703b9 0x24604889930026) (w 0x47403c836d1325 0x139c18981cb0122 0xbc31585e103fa 0x29da03cc26f01ee)) (q (w 0x173412d803f0026 0x1e41ce86630cce 0x47c13780f70bc2 0x139c0fe862b005e) (w 0x130c58f84a30242 0x2ecc461837700ca 0x1b6437288b71172 0x12940fe84e70b12))) (q (q (w 0x4bc092804b00ce 0xbc5bb8818805f 0x139c2c481250096 0x26b4461402f825e) (w 0x162407d8433033e 0x4bc01781fd09ce 0x22dc36c8594805f 0x85201fc4e70b12)) (q (w 0x22e405d404b8bce 0xfc2738b1f00cf 0x246009840280f3 0x142040c0810f89) (w 0x214a028c39b1636 0x15e443f40bb96ea 0x87c2bd885b0092 0x19c56240499576)))))))) (q (q (q (q (q (q (w 0x2444db406789ce 0x1ae446486470c56 0x2460fe8ac503a2 0x2062024c0491121) (w 0x3de0cd8049065a 0x21fc40c85c300cd 0x332024c04901ee 0x8b404783b10096)) (q (w 0xcc1a482a10aae 0x23cc2bf880e81ef 0x1744009801701f7 0x18ac1518209069e) (w 0x279c36d88ab0dca 0x23c5cd40178b12 0x154c2ab8aa90a5a 0x1b9431585c1002e))) (q (q (w 0x16244f386e10bf6 0x4c00d80fa802f 0xa8c104834f0ba2 0x3fc00b822b045a) (w 0x19c408881500a2 0x128c1bb86db1156 0x5ec07b803300ca 0x22e4261803f1186)) (q (w 0x18ac37085fb0db2 0x1e42c489e70dca 0xbc08d80490b82 0x2f22009c4e703fa) (w 0x15e443240178546 0x21a440e401b90da 0x4c02482a100cb 0x1b842ca408f80ce)))) (q (q (q (w 0x3ee27385890bba 0xf6a08ec4e71615 0x155c1d880cd0bd2 0x22e42fd84c3002e) (w 0x23c08e86d90dc2 0x46c0fe84e70b12 0x5e07d8049005e 0x3fc10a81c310c5)) (q (w 0x130c461803302f6 0x162436c88b906ee 0xa8c1158079007e 0x5c116801b0526) (w 0x12407d84e703fa 0x16242ca801300ce 0x244434401789ce 0x1c2c40e857d0f7a))) (q (q (w 0x4c017811b09ce 0xce02480170b8e 0x6c2bd81d10175 0x1ef200dc4e700a2) (w 0x6e00d808f8afa 0xcc00d805110d9 0x4c0fe84e70b12 0x4e02480170b8e)) (q (w 0x5e0a180af0289 0x22dc45c847f15f1 0xbc00984450c4a 0xce2e080648037) (w 0x2c04359854d1741 0x6c0fe8033158a 0x2be4242881e8037 0xfc58586d91172))))) (q (q (q (q (w 0x4c22284e70036 0x3dc261401b805e 0x1b841a588b90bf6 0x96403c80fb0db2) (w 0x139c2c4801b0b8e 0x6e017811b03fa 0x17e4261839908b9 0x6c40c40338c86)) (q (w 0x1e200dc01b0bda 0x6c009890d14b6 0x207a00dc01b0f7a 0x160400d403f8686) (w 0x22144d380668037 0x236a00dc81f0036 0x16240198bb901de 0x124c1a081fd09ce))) (q (q (w 0x2fb42db828b0bde 0x4c222801b090a 0x16e401f4013805e 0x2604009853d0682) (w 0x6e15c86d9116e 0x1652017c09f0e75 0x6e27385890036 0x592019c261004d)) (q (w 0x92c013403f8b82 0x1462be88908093 0x1f3c5488331004d 0x1443e740658bda) (w 0x14640c85ed00ca 0x1963e785ed1031 0x1d44020858310b5 0x20642f687cf00a2)))) (q (q (q (w 0x216c020881880a3 0x24623781a480f3 0x124a057c5ed1575 0x2bc40c40bb888a) (w 0x3de48f8026815f 0x2bc44880511815 0x195c4d740519032 0x3ee0228ab6815f)) (q (w 0x112207fc47502dd 0x2ba08ec8f7174e 0xccc3ba81a908e2 0xcc4013831d1002) (w 0x2be44887511032 0x2ba08fc4850159 0x56a03cc0790afa 0x26045dc80ef1476))) (q (q (w 0x4860f38026815f 0x9a092c2ad004d 0x7a4013412f83ca 0x56e1348026828f) (w 0x9a0afc263004d 0x954037417384ce 0x5ee126802680df 0x9a036c06d004d)) (q (w 0x1a4013419b8492 0x1ae035802680d3 0x9a0cfc9d7004d 0x95455940238046) (w 0x6e612a824e834b 0x9a0e1c955004d 0x24e401341cb9516 0x78e12a8aea83bb)))))) (q (q (q (q (q (w 0x9a0f2c25510b1 0x2ec401341e79826 0x3e607c802683d3 0x8920f5c25504a5) (w 0x97c01341ed84aa 0x8062fa802683e7 0x9a104c5e5004d 0x174c013421194fa)) (q (w 0x44612a81108437 0x1d8a013c195004d 0x2052039c32700e6 0x25c0b941918322) (w 0x64442b419581ee 0x1f74020873c8323 0xe041f242258fb2 0x1624091422b89e6))) (q (q (w 0x1d1402088328247 0x1d54020885e8463 0x8de15387de8467 0x37a11cc5770029) (w 0x7f42ad40df8202 0x7a201ac4f3006a 0x7a60ee8a7913b2 0xb245958bff0b61)) (q (w 0x8fe44f88f70dd6 0x17ba120c5710ef1 0x169c5f242458516 0x13211cc2410472) (w 0xfd41bf83bd0112 0x178c02183e307d6 0xaec31b40438b92 0x108c01a83ff0002)))) (q (q (q (w 0x1aac4d184ad00b2 0x10e42c284d90936 0x18ac36c88b9116e 0x167436d88f70dca) (w 0xcf43278270806b 0x9062938774809b 0xc440e1821102b1 0x91e1ac875d05e2)) (q (w 0xcb43ae82411579 0x944c242418ec6 0xbc415380051876 0x3bc2aa81c2804b) (w 0xbe410886090d76 0x1ddc33786d9116e 0x14f456a42498472 0x9243ac8af91302))) (q (q (w 0x1214142810b0bde 0x11142c285670ef6 0x19bc36c88b9116e 0x1dea124c2390eee) (w 0x2bc125c3410b7e 0x1b6445c88b70b0a 0x4c29e84e70cde 0x1dea057c2390eee)) (q (w 0x6bc000424d890a 0x1aac21186bb00b2 0x42c28682110936 0x1d642c082f90f5e) (w 0xcc4124824d015e 0x1b6c47b831d0ec2 0x943af866f0db2 0x170c2c287650dee))))) (w 0x1d7412082390eee 0x10439a8445082a 0x1af8ec6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(1,122060287901856),(2,6752323574879898247233),(4,10872832132),(5,1693493106257633321),(7,6715348961458999623708),(8,136351723749416),(9,544996034964021289),(10,16711581748),(11,7969822190145161552008),(13,4722911475053365747753),(14,9371770247693338878017),(15,7969817698090406297748),(16,125358554259597),(17,4612231000715839316012),(18,64987179219662197259681857),(19,614074782892673303347551207468),(21,2089150),(22,10921229162901490114567),(23,98966247776308),(24,139098690715676),(25,792727003912568876),(26,784729019215419845768148886785834596396015981968627015686),(27,13872496543862660702233),(28,93696104951670452951334959),(29,299617156803692288304012959785),(31,37783396483985288825479204),(32,5704785945),(33,134944180538914244025606361474236510164016331467064002077456908292),(35,138555176222804),(36,102816082649132),(37,1193479192034017286),(38,262466260354331776228073504796),(39,8376927351593282970459234346778646),(40,1384560),(41,886420382720331309042683936869),(42,3813890246368334787164572014708374904375009365),(43,89464975092333711976595481),(44,124826092412243085223190547),(45,6752319071829623316532),(50,1474672),(51,38690090835186561940119593),(52,79724056453164),(53,86321394720812),(54,86321126219820),(55,79174300631085),(56,56494238589367620699950238495420882950),(57,54709391030292622562779180),(58,7261909810680393204446910848090184),(59,299615644871582450331851030557),(60,14228562032),(61,11678236816),(64,14227767348),(65,855784545856987280),(67,140200551866512),(69,94314959316930022226207688407702866314273112290720920280478733703073058963462),(70,11437512780695071793171),(71,16979066932),(72,140204712845465),(73,24482445096286304323436550),(74,60453043250254894217355336),(77,126035128912322157192298546),(79,98962019614745),(81,122060556402833),(82,500956463509283343825463868851252862779438),(86,9408839395469893787801),(87,549710667369770601896162435100),(90,15237542090670196015154),(92,11363649242107258019859),(93,999920077985022105),(98,11363649242107861999621),(99,102265051390017),(102,402938189412703410889899835394244791697424),(105,309052973798068201412193709005168546330895164849045508),(111,93696104843584061894443039),(112,124825760307802111104966703),(117,111229993745420627611582568),(118,16979787800),(120,544757697216916351233681203241),(121,169913210443746381123586412665374953641251481775825170452336254982),(122,7969898772232433442952),(123,8707705475438841454636),(124,824258248953724972),(125,89464347776934416151158801),(127,139100771557524),(129,824254399589310608),(130,98966516015149),(131,12752216221),(133,999917878961709203),(135,999917878961758361),(136,16979828781),(137,968378385838825631),(138,974901),(139,299617156803692288304013025305),(140,963870386419851410),(142,4649955851792068598303879154174714213745492053),(143,9408812373322373750937),(144,99517145063468),(145,299612924825390811113144598553),(146,97318121644076),(147,139650123964445),(148,136351589531732),(149,732891939128577146498091982856),(150,316949223531484943365775482905),(151,99516876611628),(153,881447463852165972052180115501),(157,3651249713084491568071617997602861),(160,100063880069172),(163,92919806599212),(164,1148536665725690009),(168,140202497794205),(170,17114292407),(172,102815210102916),(173,1062946280089681964),(174,13872496543863264682057),(175,1062946280492531756),(177,116553870221357),(178,316950433453541335663001280548),(183,120958829699220),(185,1062942981554798636),(186,299617156656046260526568996889),(188,911161652310523872563188596781),(189,102815814148140),(190,120960775880785),(191,2535551294268739962488431715598340),(192,118761215754333),(193,1148548761762881680),(194,963886878691082305),(198,116560715481153),(199,51509674140276182596399989975869947908),(200,125358553890916),(202,584364222503253530456708227116),(203,299615645720218265906821046313),(204,31240913380764592159845748161821230036170324484102),(205,96218744381484),(207,8117274541696272703532),(208,6641589058989466239028),(209,10805829789),(210,62125695672361),(212,10805813401),(213,10805813393),(214,1693452421843918900),(215,532374971171096310904007327772),(216,1032480683002375749972653678669),(217,299617156656059788919784898580),(218,124825206662251983023669283),(219,911162558709700141009657503785),(220,11476983853),(221,10201563160),(224,89464347821974261319671843),(225,104466155331628),(228,1139477232151429145),(229,76774906955182486582362156),(231,810740300292562984),(236,1148536115768516761),(238,102815277228076),(239,1482836),(240,9297974257601974780028),(241,16911867949),(242,138550545227821),(243,9150400302811999830060),(244,614084757305430366784257458220),(245,1026913078312542245),(246,16912957485),(247,477433792404406302),(248,995414279334731878),(249,55617339971801877559967788),(252,32702359268957250212457692545293912996525304233988),(256,842266049990410284),(257,102262970515501),(258,10847144912193109418018),(260,97318121750572),(262,1148535564469084262),(263,100616656707686),(264,828761847507230764),(265,96218475946086),(266,1783450743219552262),(267,100617059360870),(268,819750800968704162),(269,9408681737044121247788),(270,819750800968704103),(273,118210990121062),(274,116560447602742),(275,163424709428498565612926271492),(277,3969702806628533558514689898827244256658243588),(280,954873082366459969),(281,1135023664531472449),(282,316949224232519763310613471273),(283,963863239258193974),(284,16711385116),(286,6896281737245131670415812564598804),(287,38092795193359945413158241805882141703160268660772),(288,85770296467484),(289,1765436344710070278),(290,131404458631321),(291,631405944069821900748166103068),(293,1071978767574360092),(294,122609976180764),(299,933483262886526918860158042132),(300,13872496543863264518185),(301,1841997538375368710),(302,36574359961388218787110948),(310,10920981453922304860198),(312,224307486228546),(313,3813592142563889999606603900427650984375795716),(319,6896318882398371636432019523182612),(322,140202632241327),(327,136902688047273),(328,13872528070709923848245),(330,13872514559911377379429),(333,122059750637661),(335,103367511432038939214929939),(338,13872496543862459277337),(339,100616656592982),(346,107599010176718108034105380),(351,126035018231859363464044579),(352,216061149020226),(360,140200283398247),(361,213862125764674),(362,973128469445687188617907683364),(367,107599010140682712871411717),(374,14020102025498220863580),(381,833265447134494760),(383,102262970998848),(385,13423403111),(387,136348099911745),(389,32039338422149743168847878),(424,51509978324425546537373823031492870148),(425,13872496543862459400233),(439,124826203092707527279206455),(442,1603340847951945795),(445,3726688201035088969732),(452,846787561231138974403494821961),(453,113945981374127807862014000),(454,990909029500002437),(458,125357748953229),(465,1144003376331301013),(466,14362935495),(467,1117020815994978407),(470,59153242270379607754841165492120002628),(471,117659824758903),(475,24483552076567813023670276),(481,1032474637598514425730978979908),(484,70125113921492577663877265),(488,6678428501743675908140),(489,13903864545800483934175238),(490,32522202731541683661654457826701117160097912659974),(494,13134550210374026240036),(495,127556637212711),(497,32039338422143145293692932),(504,1513254010118275088),(505,14027399313),(509,5131766578948289604464353565286436),(512,107598235323379625314517013),(516,13872514559910437650497),(520,1328622920084013102),(524,7416419872882147139732),(529,7220854768124042736769042305794053),(530,7464243683368047276317643259781161),(531,933439434455684003739049041988),(539,17047134377),(542,14564384981),(544,14564384969),(545,59157542131308132142980326755477463046),(546,14564384921),(547,17047396405),(550,14564368585),(551,316949828990609012000148881444),(552,14564368537),(555,14564270233),(557,828762947690086502),(567,2072797),(568,1810589),(569,117110539002004),(571,14832803997),(574,1693423836756377655),(575,1827031),(576,2089183),(577,1826975),(578,17114587351),(579,14967038111),(582,8458074326306743374269866041704468),(584,999920078052524192),(585,122060556402848),(586,122060556337312),(588,120960776274080),(596,76170443923776332519440437),(603,13873095524262166929463),(604,17047134292),(605,4722911470107442716742),(610,13540234422471194910724),(612,107599010140682713744089156),(613,130857454583910),(614,130857454321766),(615,127556637737062),(616,1071984267951915110),(625,89464680079549716725309476),(628,13873095557799083974760),(637,11363577185613537116185),(640,118761685852262),(641,1121506270660337766),(642,128106594902118),(648,140203772993638),(656,16040419431),(657,55617340025843423485517960),(658,13134563722822712401961),(667,990906280720965785),(669,15906668589),(672,7971828801270361396126752725704710),(675,1648378493627318318),(676,972895730502123622),(677,16040444007),(682,11437841578103627202582),(687,34714633593499625999969099989949468020245004435462),(729,9408681751889541537939),(741,999917878022242449),(742,14499438098204019703812),(743,140202632003728),(744,14647012050793696116740),(746,999917878022185105),(749,299612925305010673274476331028),(752,3547417),(757,13134568226422339739683),(759,11678261401),(760,4103783594579112270078792599558585021041770544),(765,3481969),(766,140202162692294),(781,3514697),(783,824258248953741414),(784,623978303760381189603921281068),(787,16040583271),(789,3547433),(792,1139513520800637068),(793,16912957493),(795,15237560108916392214578),(798,954873080286224409),(807,3350845),(810,109412279795844),(812,299617156988159718045254025248),(814,207996898847158477818741964804),(818,3252551),(823,206718655995932),(825,117656066375732),(826,855785096552456355),(827,9297978736455878959163),(833,4464580490782332067860),(838,3383639),(841,815242252061605928),(849,139648849559684),(851,13872496541113881657409),(853,4722911477805097984036),(859,101167216762901),(861,729668911339962396),(866,316949223900406283800890515475),(872,810737003167514676),(874,89070240825408),(875,1116981777828708472),(879,113643749955255696165109847),(884,1134996176338190460),(885,3416445),(892,9297888682611179692156),(895,1396149973036736550),(906,1396149973036736534),(907,8322482228),(915,1026913082406707240),(935,9150400301163202388088),(969,138550948823105),(983,6678482547139234070556),(1010,6862999532423120715841),(1025,12483231802),(1073,8322318388),(1092,12147687524),(1101,108203030288100962167349295),(1109,3416405),(1110,3547457),(1112,837761894030155816),(1115,3383607),(1116,3383655),(1120,14020520861914041892972),(1124,3547445),(1127,3449209),(1132,12544240881519320178708),(1134,12147720276),(1135,833265447134036008),(1138,13872528070710259277909),(1139,13872496541112740782145),(1140,833258850064269364),(1141,13909259411126936551492),(1147,3416421),(1148,3088741),(1149,841892317396766186440424194068),(1154,13134626772667739963428),(1159,15348267596607023546456),(1163,38690090808138572675448852),(1166,12618536781614682906631),(1172,117108458356764),(1176,1148520721666203798),(1195,102266662256668),(1200,12618117933655130808342),(1201,11806492703664705249289),(1205,13872496541113680142391),(1208,138547123134529),(1214,89464311135655545251635236),(1216,11437445230550093021225),(1217,11437512782895236112425),(1220,124826092412248034099478578),(1230,1032473428561955796012945842181),(1231,107598567396306945705582628),(1233,13134568225872584286281),(1235,139646634762305),(1243,11363649243207575085076),(1245,12544339963460102823956),(1251,16913375413),(1255,17046085661),(1258,963870386016935960),(1263,36573843421020160629440532),(1265,905319193217540233),(1270,62870636635070971071570060),(1275,108203214796077944535818278),(1279,121504424001589),(1280,4722911469007931088964),(1283,117659958976631),(1285,11437445230550093045801),(1286,104465886920727),(1295,105015641899066),(1299,117659959255191),(1307,1135009369000779805),(1314,139104864895028),(1323,911200944945379585827231563824),(1338,13134590746069945851940),(1350,1531272257522393108),(1351,6247281772059056059876542721105940),(1355,500916914047733688568053822463071360368656),(1357,11437512782895235981337),(1364,10920940892388331929605),(1372,819754096349077556),(1373,16979460148),(1374,99516272115740),(1377,47152018017013026699575312),(1380,13134568228071808999492),(1381,10920972448372451778596),(1387,16911867933),(1388,12544182333623511719955),(1393,14499438109751106387972),(1401,911162558709727164258098618413),(1406,8412553066102185599013),(1411,7708197101385844351988185783042116),(1413,1693423836756508727),(1420,959355791340642368),(1422,127244054745455832122859556),(1426,111225898279994892218408969),(1434,102258474131485),(1435,16979435613),(1436,8006715690937836839061),(1438,36573991008492346287743012),(1439,7221379650771543236786418746949652),(1443,13134644792563942072356),(1451,7010605021757409886361),(1464,9297974255401676275756),(1466,4464575992130372706340),(1469,126033911292098154030465044),(1470,7221379654700699738004498948890644),(1471,881516071130456509336536031252),(1474,933445479859576853178115334164),(1475,2596457950851226167821371431362580),(1477,6247281772059056059876542721064980),(1481,810740296265924657),(1482,1135043460841013357),(1483,139100703694877),(1489,102262970974273),(1493,828761848245624985),(1500,11437445230550092947478),(1502,828762947891437715),(1503,17047134328),(1511,9297983254902872915992),(1512,60755754297986471634763909),(1515,138550545227805),(1518,11363649259700249575429),(1519,16980353052),(1520,17047715893),(1521,85770296008732),(1522,16912711733),(1551,1117018610058854465),(1554,13872528070710259261465),(1568,1135009371953569832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2374410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc3ac83310f5d 0x10439a8445049a 0x164c36d88f71346 0x1d9c21a858509ca) (w 0x1ddc3b185c30482 0x7643bd40af8472 0x6bc18180af0ebe 0x1d743b180410e6a)) (q (w 0x31c123877a815f 0x1d8c02087350662 0x6f41ad821c818f 0x40bd81c3043e) (w 0x16406882bb0d76 0x6fc2d582cf0c6e 0x126c355811d0846 0x8442c0877109b2))) (q (q (w 0xfdc2c287650dee 0x1d843ae88f70db2 0x10b423e86db063a 0x1d7c3bd85c30482) (w 0x1cd4057876d018e 0xcc411c87770082 0x14fc3ba40018ec6 0x1d9437b805907c6)) (q (w 0x6be11c87770b0a 0x16ac4dd808d07c5 0x17ac1c281af0b42 0x1bdc24d84ad0846) (w 0x22dc12085850eca 0x1b6c47b88ab0db2 0x139c3b185c308fa 0x7f411c87770026)))) (q (q (q (w 0x417c8759157a 0x31c3af842d0eba 0x10439a80af0eda 0xcb411c87770ec6) (w 0x15403d40018ec6 0x1b6c45586d90d1a 0x2be178852280ab 0x1dea063c57d0ef1)) (q (w 0x4c29e83410b72 0x672009c2390eee 0x1041b9896302ee 0x260457186151772) (w 0x7f42738aa9045a 0x282c063875c833b 0x1b6445b80010026 0x8e43bb87590cde))) (q (q (w 0x6be2be89568027 0x6bc0ecc2d10ef5 0x4c3af80010ef2 0x8ec0fa80d28027) (w 0xe9c0df851f15b2 0xeac5ba89a30702 0x126c26c88b91136 0x6cc29481f8843b)) (q (w 0x126c26c8585167e 0x14fc1a5830a8367 0x7e644d84bf0dfe 0x171c1b3834b152d) (w 0x63c3328074845b 0x1d9437b82151586 0x1b6445c88b70b0a 0x63e11c87770cde))))) (q (q (q (q (w 0x17341f1866300e9 0x1c540c7810101fa 0xe1425581f9045a 0x1bdc16381c70366) (w 0x22ac45b85850eca 0x1b842fd86db11ee 0x1b9446482b317ba 0x19bc36c88b91136)) (q (w 0x8e43bb84d90ec6 0x12142e540758936 0x37c3b685ef088a 0x34c0ff85410486) (w 0x29d44828405017e 0x8743b38075122e 0x22dc2c287650dee 0x1dec36d88f71156))) (q (q (w 0x1b9446482b317ba 0x22e43ba889b0b8e 0x13643ae866f0db2 0x1dc424d82390eee) (w 0x2240ec875f0af2 0x414092805d00fe 0x43bc83050afa 0x4c3b180410e6a)) (q (w 0x1db408f87668027 0x1ddc214842d086a 0x1043bd87350472 0x62c0c140758ec6) (w 0xc44024852100f6 0x1d40098087061e 0x1de42be81050ef6 0x1de40d787630002)))) (q (q (q (w 0x16944c440018002 0x10404887348027 0x17bc02140758ef6 0x14740e3820d1592) (w 0x280423285b507f6 0xeac46c8381017e 0x23dc45587650dee 0x19bc371861b0db6)) (q (w 0x1d6439a857d0eba 0x1ddc27585c70082 0x1dd403a876d0472 0x522021c0010ef6) (w 0x1d9c3bd81af08ae 0x1d741598bdd0086 0x19bc37288c90afa 0x1cd411c87770b12))) (q (q (w 0x1d9a021c7630082 0x10b421a876d0446 0x8e43bb80010086 0xc43b180410e6a) (w 0x1d619487628087 0x101a048c5a7018d 0x10d41c0825d166e 0x22ac00082230ece)) (q (w 0x23dc27984010b12 0x32439a81d10db6 0x23240218031136e 0x8e43bb866f0dca) (w 0x3ca063c0910eba 0x7dc37f81b504ea 0x74415988b7093e 0x115c23d80ac81a7)))))) (q (q (q (q (q (w 0x171c1fd876704e6 0x34c2e8864d067e 0x31c3b6877b00ea 0x169c00087650dee) (w 0x1b6434681af060a 0xacc5ee85890c56 0x13cc0e88a75017e 0x32439a86db11ee)) (q (w 0x23240218031136e 0x8e43bb866f0dca 0xc63ba80910eba 0xc43af81550ef5) (w 0x16bc47d4031835e 0x10e21c80c9151e 0x1d635d80d1059d 0x1d8c018832d0ef1))) (q (q (w 0x267c35b8b7c8123 0x2b627588f71156 0xc43bc83310ec5 0x2442c0875c817f) (w 0xc418e8778818f 0x9cc3b640d38ec6 0x1d9437b847b049a 0x3ce00082390eee)) (q (w 0x50c00b81f10231 0x17bc1ae805f0932 0x3cc14285bf0306 0x154c2ac853d07d6) (w 0x170415085eb05be 0x17ec47b86d90d1a 0x13ac3af80010dc2 0x149c056876708ae)))) (q (q (q (w 0x1d7436d80310ef2 0x8e43bb87750122 0x1d200bc0410e6a 0x5c3ac81210402) (w 0x42c082110ee2 0x1d7411c87770cde 0x1cd40698761048e 0x24405f87630082)) (q (w 0x3cc0448182802f 0x119c33e822b07e2 0x1d9437b855f0ba2 0x17ac37586d90d1a) (w 0x156436d88f705be 0x17ec29385530a7a 0x170415084f90dc2 0xc43bc82390eee))) (q (q (w 0x5dc12d405f8eea 0x92c044837305b6 0x1b6445b86f70306 0x162433786e5115a) (w 0xa7a03ac2390eee 0x934079876d086a 0x151c363807508f6 0xaf41fc8039016a)) (q (w 0xb7c2a9853d00be 0x1de42e085270bd6 0x1b6434688b70062 0x1b842fd86db11ee) (w 0x1d7c2c480010cde 0x2fc0698761048e 0xa8411c877709f2 0x1d7400b82f90eb2))))) (q (q (q (q (w 0x1dd402087350122 0x31c3b8877b0ec6 0x1b6c47b80a48003 0x2ce200bc6e10bf6) (w 0x2f8c494403185e6 0x17e3ae80010ed6 0x17c00085830ed5 0x149c235855e8003)) (q (w 0x17ac208820480bf 0x23dc1368acb0a4a 0x73437286db0c56 0x171c11a40758a56) (w 0x151c1c384c48123 0x14ac0cb84b3164a 0x13cc29281cd0082 0x25f411781fb1126))) (q (q (w 0x18ac47b85fb0452 0x13a437286db0dc2 0x1fb45df83ab09e6 0x21840208757003a) (w 0x1e6c14b81cd0b06 0x2efc44289a7086e 0x1fb425b8bbe814b 0x10dc0208757003a)) (q (w 0x10429b8756803b 0x1b45e840b587d6 0x6fc1be80a90d46 0x11940b28b070abe) (w 0x156440381dd016a 0x15f444c8527063a 0x171c093800107a2 0x1bac2fd88930542)))) (q (q (q (w 0x7436d86e111ee 0x21840208757014a 0x13cc41787310b06 0x2efc21b879b110a) (w 0xeb4449401d903e 0x10d440f85c311ee 0x1b6c00e88410702 0x22145df88990016)) (q (w 0x72a005c4370f36 0x11ac00080db0352 0x1043ab800b08ca 0x207c18e88070662) (w 0x16042be84b91132 0x2c4e787d48017 0x2c19487d4803b 0xe8c07f40a5903e))) (q (q (w 0x2f8418b880703ba 0x29400587d50002 0x1f5200ec81f003a 0x104430800b088e) (w 0x2e40f801d0eae 0x51409f805d0205 0x11dc000401d8bde 0x6ac035863080bb)) (q (w 0xcd40888000814b 0x2fe0ee8000816b 0x2063c32b0001 0x15c402340d381ba) (w 0x3760d48000808f 0x2a079c11506a5 0xe6c02740fd9262 0x3a60748000809f))))))) (q (q (q (q (q (q (w 0xca07fc1151571 0x2062019c209028e 0x2a080c297034a 0x1204005402b8056) (w 0x41622284908207 0x2072088c5bb0015 0x1ef208cc7bd13fe 0x543e8411f866e)) (q (w 0x1e14020878c802b 0x1114243810e824f 0x1f2c017813a821f 0x2ee23f80ba805f) (w 0x207209dc1a903d1 0x17f4005413f8466 0x51619980008287 0x1920a3c4710001))) (q (q (w 0x5c4000407980f2 0x79c2d98ba28293 0x206c00582f1059e 0x5561618a45112a) (w 0x40b2c3331035 0x60e1ac800a82e3 0x22540aa80db02e1 0x20aac2c3148a)) (q (w 0x65403d41718436 0x84c18a81570a72 0x342c0817b004e 0x1e097857d000e) (w 0x400383271005 0x15f409788951756 0x2c1998170800f 0xb3c0f3800d9036)))) (q (q (q (w 0x200c18e881a804f 0x1e003874f004e 0x2eac00081651129 0x206a013c57d03ce) (w 0x1e5c357862b09c6 0x22240df8121168e 0x1fa401380d1059e 0x2254003888f02aa)) (q (w 0xc7444a40078afa 0x9e40d88030afa 0x5cc04bc097010d 0x5560bd81c301ee) (w 0xc3c0b9809702bd 0x1a400686d6812f 0x5620afc00b010e 0x55c03d416580d2))) (q (q (w 0x1c5c0af831102ca 0x25c02482c302aa 0x4ec00041578016 0x1b5a09dc46508d6) (w 0x2c1c006837d0052 0x512006c8f70dd6 0x223a014c30d02ce 0x34365800b14ae)) (q (w 0x220440d80290276 0x1d3c38b828d0b02 0x2e5405083070586 0xac404e888f09de) (w 0x25c024815702b6 0x9c0aa857d0e2e 0x206c17c82fb0586 0x160444080070016))))) (q (q (q (q (w 0x15f44e380070596 0xcc444140078252 0x169c1948862801b 0xcb4040400d801a) (w 0x20408380c6804f 0xcac05280008053 0x6340408029010e 0x58c013885f0016)) (q (w 0x5640348032804f 0xd0c16c4029861a 0x39c06b86e88067 0xca40ee823308e6) (w 0xcac0008633065a 0x5bc195814680d3 0x1a419481dd0df2 0xcb4319832b0002))) (q (q (w 0x54424085ce80d3 0x1a4195800108ea 0x116c1b140818016 0x16ec09c81370a96) (w 0x1f9400584930b6e 0x5b406c80cf08c2 0x1f403f8475033e 0x69c31881a700d6)) (q (w 0xca4161808100d6 0x1f6034832b0002 0x15ec013804101d9 0x1ef2034c06900fa) (w 0x9c407407d816a 0x20604c83f4804f 0x1752003c577000d 0x15f4310408788ae)))) (q (q (q (w 0x2762c38388812f 0x92050c4ef036d 0x161c4724025882a 0x76179801c814b) (w 0xca05ac58f01bd 0x12a45f240338572 0xee2c4803a818f 0x4b206bc5c70849)) (q (w 0x45408b40df885e 0x45e23381b0820f 0x48a027c58b009d 0x10d413f41238866) (w 0xbe01780148253 0x332096ca8d0479 0x163c0cc40cd89f2 0x1562f78054826f))) (q (q (w 0x2a09cc1d1047d 0xd84005413b8a22 0x5461af800a828b 0x2a0aac35d0015) (w 0x16f4005415786b6 0x57e2dc800a82b3 0x2005c5b70015 0x52c000414f829e)) (q (w 0x5360a680008297 0x20a9c1530001 0x35400040db81b6 0x33e067800081ab) (w 0x20b1c1a70001 0x39c00040e581ca 0x36606c800081cf 0x2036c06d0001)))))) (q (q (q (q (q (w 0x6ac000406b80d6 0x5be0d1800082cb 0x20b5c16b0001 0x5b4000416982d2) (w 0x60b3800082db 0x124c051816f00f5 0x20c0a8807a8147 0x36406786d48107)) (q (w 0x2c313811082cf 0x39406a86d482e3 0x51c081846281ab 0x2b5c3de417382a6) (w 0x18ca0bdc5710aee 0x15dc3de817b02e6 0x1ac053417b8ae2 0x104a030c06107e6))) (q (q (w 0x57a0c5c0d300ba 0x1ac0a4418d8306 0x1ac0b6418f81aa 0x118c100802882db) (w 0x11bc2da853b02e2 0x5540ab807b0206 0xd3411080168053 0x7ac16d808d067a)) (q (w 0xbc447488df0fb2 0x2ac3de8741015a 0x1c432786bf07aa 0x15742b1856906f6) (w 0x6413882c10ad6 0x12cc56484ad0886 0x22ac47b848d022e 0x166c36c86db116e)))) (q (q (q (w 0x170427888090e16 0x5ec40d84350a4e 0x7ca00bc8150702 0x287a046c10d026a) (w 0x19d407187bd063e 0xba2071cb1905e6 0x2c6410380e3011a 0x474487408d85e6)) (q (w 0x10e45c28c2481c7 0x220c01d883e821b 0x1d1201dc8950f32 0x2a08ec63d086a) (w 0x23ac2cc413588fe 0x5220cac58707ee 0x20720ccc18b072a 0x124187419f80d2))) (q (q (w 0x68e1a0802a8093 0xb3a0d2c6771009 0x78419781a781b6 0x34617c80d10353) (w 0x161c2c482a70fd5 0x346068881c8357 0x1ea0d7c34102bd 0x52c18841b180d6)) (q (w 0x36c07481908297 0x6ce161886281d3 0x6d603581530001 0x52a024c1570091) (w 0x58c0da414b82aa 0x124074814b00f6 0x3a60d983330322 0x6cc074831d0ff9))))) (q (q (q (q (w 0x58e0c18b5681d3 0x36006858301d1 0x2ef4057821713c5 0x6e417240af85e2) (w 0xb92074c183061e 0x3440a419182a2 0x3403487ca801b 0x14ec2da400d902a)) (q (w 0x34c0cc41b397be 0x12420ccc05d08a2 0x7d402741b5877e 0x60c07e82e501de) (w 0x3f60a38492809f 0xa2c0dbc15500f5 0x70e034817a8373 0x70e0e180691035))) (q (q (w 0x1c2bb83311035 0x31a0e1c1c3002a 0x7442d3803f08ca 0x70c06e800d1032) (w 0x168c02640c78f0a 0x2c1c2d882ed070a 0x1b52026c6eb11ee 0x8441678109025e)) (q (w 0x1ea00fc2f1003e 0x5642688189050e 0xf141e085510a7a 0x4f423d849107d6) (w 0x1c2c4088a2704e6 0x1f6440584571012 0x202c22b801f0a02 0x16429f83e28213)))) (q (q (q (w 0x1ac084849b00ce 0x119c2d5814902d6 0x1c2c06e804d08ca 0x1b6434685891012) (w 0x17ac16f86e10bf6 0x1f6458586db11ee 0x36c4058457003e 0x13cc29385c10f7a)) (q (w 0x160c013800d002e 0x70c06388190f7a 0x5f4050401f8f0a 0x202c23286cd08ae) (w 0x170400b803f163a 0x16600680dd1032 0xcdc033c5830f79 0x7ac02c80270143))) (q (q (w 0x7e0e18785003e 0x52c02481b10291 0xc7405b846515fa 0x23dc24683c3133e) (w 0xe0421a84090db6 0x149c03484f30f82 0x23e42044059801a 0x149c2798435133e)) (q (w 0x1240a5807a816f 0x1ac05b87f3018f 0xfc2328149063a 0x7d416e800e816f) (w 0x132c266806d0caa 0x52405480ab0a7a 0x8ac2a9856b0aba 0xdd44d1831d08ca)))))))) (q (q (q (q (q (q (q (w 0x45c2fd802d0992 0x18ac47b848d0786 0x1b9436d86e1116e 0xe0421a84090db2) (w 0x149c15084f30b86 0x3341a5804a801f 0x13340fe80e1033a 0x86403d853d0112)) (q (w 0x1240a580bf0aa6 0x22dc456862b0bf6 0x1b6437286e10fe6 0x20843ed896b063a) (w 0xb3c178800f0e1e 0x36c05b81bf03a6 0x164408d851300b2 0x149c15084f30b86))) (q (q (w 0x53c368400f801a 0x1b43c9802d817e 0x3740a3814902d6 0x12e00f80690b4e) (w 0x33c36880bf0f25 0x1a42d3804b01b2 0x5f42ac4059803e 0xfc58e84650d9a)) (q (w 0x149c15084f30b86 0x159c2aa81588113 0x119451385b108fe 0x1ac07781490002) (w 0x52c4f1807b027a 0xbc422b80dd0092 0x4aa000c0db059e 0x1afc1f88547164a)))) (q (q (q (w 0x159c01c82c10cf6 0x2c1c17685b1070a 0x149c2ac855306ea 0x15641f581810542) (w 0x18ac47b86eb0bf6 0x1b9436d86e1116e 0x170c4b585890db2 0xeac29382a109e6)) (q (w 0x1f5a054c0dd08ae 0x52403580c7063a 0xb3c17880a9028e 0x16406d8089037e) (w 0x37403c800f08ae 0x70c00683fd003e 0xb4c30e81da801f 0x2b2400c849f00e2))) (q (q (w 0x267c264848d0033 0x1e1c1fe80790e4e 0x22ac47b84f10df6 0x16621a800d0702) (w 0x2dfc25980190959 0x6621a838109e2 0x166c36d811700b1 0x343c484f1086a)) (q (w 0x3c0e1801f0b86 0x158c460814880b3 0x1bac06384af00d6 0x25ac62086db11ee) (w 0x1c627585c30b4e 0x1416780af0d25 0x1aac038878105e2 0x29a002c0db0b86))))) (q (q (q (q (w 0x1ac1f9800101d6 0x1bac2fd814b13c6 0x1b8402480c7116e 0x162462086d90db6) (w 0xb3c178878112d6 0x73c06d8005037e 0x170c2d380dd09d6 0x3c02c80790e4e)) (q (w 0x7c0e1800d07fa 0x160c069804a8003 0x7c1988001004e 0x160bd881a8003) (w 0x1c007c0690029 0x40348716800f 0x115c4054015800a 0x4540e8849304ba))) (q (q (w 0x147401387bd0206 0x2f7c2da857b0afa 0x1a400fc0dd103a 0x12e0068001002a) (w 0xe941f5847f0209 0x101c26785f108ca 0x176c114840103ea 0x10d41c084f316ea)) (q (w 0x5dc04985f080b3 0x6c32c82db03ea 0x69415c89830066 0x52403580c7100a) (w 0xbc43f58589028e 0x17ec02c81bf059e 0x18ac45588f70c36 0x1b6c37186e1116e)))) (q (q (q (w 0x10d435386d90dca 0x46c289883f0702 0x34279859101ba 0x36c39682a10b8e) (w 0x1fac5e7813c8067 0x8bc4b580a5007a 0x1abc47b862b0db6 0xa842e384f30236)) (q (w 0x156459283b680b3 0x1b8431585fb045e 0xe1c2ae82590dca 0x13cc25984af070a) (w 0x21b2038c2a10b8e 0x25ac05287eb004a 0x66c0de40258b8e 0x61c5b886e900f6))) (q (q (w 0x4f4035806d0166 0xf40fa814902d6 0x3741178229028e 0x18ac06d82a109e6) (w 0xfac29e80d6807b 0xe23f8003026a 0x9cc28a852903dd 0x24c43680d70ab2)) (q (w 0xb6c07781770a92 0xae44c1801b0cb2 0x1ac0638805034a 0x1fac2c481470292) (w 0x74c0e282cf05e2 0x1a342fd803d037e 0x1b6437286e1116e 0xcc1d58457004a)))))) (q (q (q (q (q (w 0x1f4c396882d01b6 0x3427980dd0236 0x96200dc2a10b8e 0x12541d783eb0716) (w 0x14742be81030176 0xa8400d8bdf0b6a 0x3741fe80790b8e 0x400a801f09e6)) (q (w 0x1f4a00dc04b001a 0x9a00fc5830af6 0x4025801f0036 0x118c0a988b08037) (w 0x2f7c2be877f0206 0x400d87850f32 0x10d403a86a68037 0x14ac2c8883f0076))) (q (q (w 0x7e00684f3032e 0xeac22b805900e1 0x14ac0e6811b003e 0x1aac06d81df001a) (w 0x25c4194852b0fa6 0x406e881d1122 0x3400d81cd002a 0x7e2bd8026802b)) (q (w 0x5600d81b30029 0x1e642be83290efd 0x400d80150f0a 0x1d4c2bb800e8003) (w 0x77c00280158082 0x3a00dc005001e 0x400d40258afa 0x144c1ef80568037)))) (q (q (q (w 0x10f4226865d074a 0x9c2b58139018a 0xad42f584af07ba 0x22ac47b80b90086) (w 0x1b9436d88c90c56 0xa4401f86ab0b56 0x1704279859103a2 0x90a019c00d0a4e)) (q (w 0x1b1403d804504d6 0x64c0b781650262 0x193c19e830501e2 0xb54202827107c6) (w 0x17841fe82b514ea 0x17ac08b899d0dca 0x1b6c026846511ee 0x170429384390b36))) (q (q (w 0x63c063403b89e6 0x27da01ec0f1017e 0x4ec2a985850442 0x5440af84f30a7a) (w 0x1fbc03982cf0602 0x5bc0b2807b0092 0x119401d81bf007a 0x1b8445c85fb009a)) (q (w 0x10e42cd86d90db6 0x1c2c279859107fa 0x149c2e087411012 0xcc3de81df0f7a) (w 0x1c2c006801b1032 0x2dea019c0010e82 0x5d436d8b3d0b5e 0x4540648439006e))))) (q (q (q (q (w 0xce019881c8077 0x4540e88b3d02e9 0x15ec3de851d004e 0x2f7c0e4857d0b6a) (w 0x13cc00087410066 0x2200dc00d0036 0x5b40a480b101ca 0x1ac0b28147017e)) (q (w 0x1cec18e873f018e 0x104076813f00d2 0x39c016400987fa 0x1ac0b2816d0292) (w 0x1eec024814b00f6 0x160c034805d063a 0x6c0048027005b 0x23743e940338002))) (q (q (w 0x9c2bd803300d2 0x26000801b0012 0x11a00dc0050662 0x6c119889507fa) (w 0x6e0008005004a 0x14941a882270115 0x3ec0e082291596 0x18ac47b899d0b12)) (q (w 0x1b6c03a88b70bc2 0x113c59e86d90dca 0x1aac01f84390b36 0x1b340bc85330b82) (w 0x77c27981cd163a 0x40440c83370f7a 0x6c00488090e16 0xce0008741001a)))) (q (q (q (w 0x207401ec57d00f9 0x1d2019c0090066 0x14ac0cb8091005e 0x13cc032809f035a) (w 0x160c0208069001a 0xcc40dd8041004e 0xcc00080090036 0x1dfc2c181268013)) (q (w 0x1e14000873700d2 0xce43de40018012 0x124c12281108013 0x2a3a00dc47f026a) (w 0x1b9412b88c90a3a 0xbe0e884f301e6 0x115c216801b1021 0x32c4ef880b005e))) (q (q (w 0x11bc0e8800509e6 0x2440e87bd003e 0x7c21c802e8067 0x207401980ed0182) (w 0x7e00287bd0012 0x21c02481b70221 0xc9c0f5880b0fde 0x1440c803f002e)) (q (w 0x9c000846b001a 0x170402f402f88fe 0x23dc375881909e6 0x10b405e85990db6) (w 0xbc40885870d06 0x1427988090e16 0x4013846b001a 0x34000801f0b06))))))) (q (q (q (q (q (q (w 0x17042938b86805f 0x30c21c88190067 0x77c00284f308d6 0x400f802f0e82) (w 0x11bc00d402f801a 0x2072021c445007f 0x400f802f0afa 0x149c071401f801a)) (q (w 0xbe21685870b82 0xa2c2f7846f0925 0xba022c00b0222 0x3c00f402f88d6) (w 0x11e0d18076801f 0x1f4c3e38abb1726 0x4199800f0656 0x1f4a007c01f004e))) (q (q (w 0x1114199832b007e 0x3e00f8001001e 0x7c025c3330001 0x3c161871680af) (w 0x15f441f405980ae 0x15f4023886c80bf 0x233c4b540478542 0x60c00187eb0d9a)) (q (w 0x201402481110bde 0xc6c01f844508fe 0x340238445065e 0x23640b081948007) (w 0x166436d88ab0702 0x1e201fc42d0b0e 0x402b80590006 0xe0078027003e)))) (q (q (q (w 0x3e02083330375 0x7c00080270006 0x42bd8bd68007 0xc2c1801f0006) (w 0xc02587848007 0x15f4195877e803f 0x1e14000801f0f32 0x59c0b540018006)) (q (w 0xb1404d400381ba 0x2cfc25383ff022a 0x10e4064803b021a 0x2fc0a980030e82) (w 0x22ac47b83230fde 0x46408a82950db6 0x149c01385a70f7a 0xe00285c109d6))) (q (q (w 0x37406d88df0831 0x4dc096401f843e 0xafc54d80130936 0x1a3445b82b906de) (w 0x28a009c3f71156 0x11fc22081350276 0x20243858811006a 0x37a01ac465000a)) (q (w 0x5cc3f780350026 0x10e416188090e16 0x1624405801f0e82 0x202c00f8225000a) (w 0x2fc3f74013804e 0x4a01ac0d500e6 0xd407c817305fe 0x166c36c86db009a))))) (q (q (q (q (w 0xb0c00f87410872 0x13ac2e0880b0006 0x400680170a4e 0xe01380051012) (w 0x23dc1e184670031 0x4e1c084f11156 0xce4001c0031031 0x43c024807a8033)) (q (w 0x11fc04383270fde 0x87c46f802f1022 0xbe405800509d6 0x1d0406184390065) (w 0x3400b84eb005e 0xc23580050002 0x206400c87bd004e 0x662e086de8007))) (q (q (w 0x1ef419181730fdd 0xce1058190805f 0xa004c009005d 0xc2001c0090b06) (w 0x2041b18149041e 0x54c0c4813b08ae 0x2c0888493092a 0x374081846302e2)) (q (w 0xa4015400997be 0x1ef40008321166a 0xa6001881d0afa 0xc40e80010012) (w 0xf2402983628013 0x4ec29e820900f6 0x4440a981890a0a 0x5c440581bf0016)))) (q (q (q (w 0x41c5c5810308c6 0x13ac5ef85b50a3a 0x1421c811500a2 0xa42be87bd0192) (w 0x1b6437288b91192 0x243a084390b32 0x402884eb004e 0x1ef408a8005001a)) (q (w 0x15ec001881d0afa 0x2062001c003103a 0x7c08f4009802e 0xc19d80091016) (w 0x6cc00140098002 0x22ac47b8442802f 0x23a00fc15d0db6 0x2440e8017066a))) (q (q (w 0x442004c0270006 0x5e23f81350372 0x662014c5830011 0xa43de402b81ba) (w 0xc0158029866a 0x6d40c5402b8012 0xa4228805d01ba 0xc408847f0286)) (q (w 0x1262014c02b0012 0x289c0b4806f0132 0x374069838d027a 0xbe031845100ba) (w 0x1054017833500cd 0x4001802b0052 0x21404140298012 0xa4046801d00fe)))))) (q (q (q (q (q (w 0x26000800908a2 0xf0c25681d702fd 0x10e4299825d0252 0x23dc455838109e2) (w 0x1ef200ec2a50db6 0x20742be80510266 0xa9436d88f7003a 0x76002870b0702)) (q (w 0x80a014c1650b95 0x11fc2208029002e 0xfcc14d85b08053 0x48c03d856702ca) (w 0x4441a0815702aa 0x1b6c3f7847b0dd6 0x170414a832501be 0x14cc002858909d6))) (q (q (w 0x207401488111032 0x1624013801d1016 0x243a080050fb2 0x15f400680010006) (w 0x207419d8003023e 0x75427d401d8006 0xdc37288c9011e 0x9c00e805109d6)) (q (w 0x1d040018001001a 0x143ec85890012 0xc40e80a1000b 0x7b2002c0050af6) (w 0xcdc3de82ef01d2 0x207400280030002 0x260a28112800b 0xe001803d0009)))) (q (q (q (w 0x1ec03583f313d9 0x3740a580490412 0x10b400987c1000b 0x1a438087c70f76) (w 0x1b6c47b8375063a 0x13ac503821f052a 0xbe40d3401d8a4e 0x7402840298242)) (q (w 0x1f4a00ec3330052 0x5c2015c02900d2 0x25c02480550906 0xc6c01f880500be) (w 0xcac3e982f9085a 0x14401584eb11ce 0x1c503801d10da 0xae034805a803b))) (q (q (w 0xc6199802f8052 0xc6c09081631009 0x74018802f17ae 0x494030401d804e) (w 0x8c4017c0c702ca 0x149c18e80130e7e 0x1b6c3798743043e 0x1040dd85c30b2e)) (q (w 0x10b4009c33300a2 0x1040dd89d5002a 0x200a018c185004e 0x268c18e86a5009e) (w 0x8c428184ed0856 0x1d4417a8527051e 0x1040dd821f0022 0x14c50689608023))))) (q (q (q (q (w 0x634088853d08f6 0x22e418e873f0306 0x13ac00c86d90d1a 0x14421685870082) (w 0x6ec0c280310022 0x460138041003a 0x4e02080130375 0xc743e080050f75)) (q (w 0x16199802900d2 0x3fc23284270b31 0xccc06e80290926 0x149c0028381086a) (w 0x111423f802709d6 0x1c0288415054e 0x37407e40058022 0x1ba410480f68033))) (q (q (w 0xc6c1088805021e 0x6ac00f851d05f2 0x1cb4416832b0fa6 0x21c00b8a36803b) (w 0x42c00c801d107e 0x14028847f088a 0xc0088027000e 0x9a002c00d0002)) (q (w 0xbc39f4015802a 0x4c199831d023a 0x10439e85890376 0x1cea009c027002a) (w 0x56a00ac04100d2 0x1ec007806b0a72 0xbbc00480330412 0x4400980150242)))) (q (q (q (w 0xc013800d0002 0xcc40014005800a 0x22542bb81e48013 0x2b2007c0030012) (w 0x13c42cc86db0a56 0x464368051085a 0x20fc20c832f01b9 0x79417c80d10022)) (q (w 0x400780090356 0x1062007c00d0006 0x6a2008c0dd01b6 0x42c00481e505f2) (w 0x4007847f088a 0x2600280270006 0x1402083310375 0x160018009004e))) (q (q (w 0x4440b8813b06c5 0x118c0a9814d0016 0x3b2004cbdf0206 0x19ca003c041000e) (w 0x17c3e0400f8b4e 0x13ac01f40138b4e 0x3d401089ec802b 0x115c2f7807b07e6)) (q (w 0x1245cb401780c6 0x12ec1048399002e 0x54009847b0906 0x104076800f0b8e) (w 0x9c0008051000e 0x114002800d0006 0x3c00a801308ae 0x340008051000e))))))))) (q (q (q (q (w 0x9c020800501da 0x1403480090006 0x10407680430006 0x1e0028003004e) (w 0x3b4003857d0055 0x1400180270082 0x9400140078002 0xf4c32c4009800a)) (q (w 0x57c05a80390682 0x541f784ad0ad6 0x22dc2c480410702 0x156436d88f70db2) (w 0x2bcc29e829d0a56 0x171c4b586e10bf6 0x10b448e801309d6 0x1a342c48329001e))) (q (q (w 0x4e028896b0db2 0x14f414e81af00ed 0x25ac37085fb15e6 0x126200ac4eb0b8e) (w 0x3c00a80dd17be 0x15641f5801308ae 0x3b44b586e10bf6 0x171c14e852b0082)) (q (w 0x3e02884eb0652 0x3bc30f809d0129 0x504005847b12c2 0xcbc008400b87ee) (w 0x14f40d082f90016 0x1b8434685fb15e6 0x8dc21686df0db2 0x10407685a7001e)))) (q (q (q (w 0xc19485c7004e 0x3400484eb000e 0x6000800500a2 0x111400d832f17bd) (w 0x1407680070002 0x600180270082 0xccc01640058b06 0x1e00180010662)) (q (w 0x1a400380050fa5 0x6000857b0006 0x160400040038afe 0x1e2b98000800b) (w 0x2004c5790001 0x5cc3dd4001983e 0x2e3de87d3063a 0x1a40018023004d))) (q (q (w 0x78c005819f0016 0xccc3de40038016 0xc56b80030fa6 0x2252001c009000a) (w 0x24001881b0002 0xe 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h28 h30 h48 h58 h63 h96 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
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
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2374410 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4061 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z935,Z2126,Z3427⟩,⟨⟨(R u71 Z327 71),Z4155,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1167 71),(R u109 Z2411 109),Z3707⟩,⟨Z512,(R Z1445 u96 96),Z2681,Z3903⟩,⟨(R u71 Z736 71),Z1726,(R u122 (R u121 Z2981 121) 122),Z3982⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4079,(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,(R (R Z2219 u105 105) u123 123),Z3505⟩,⟨(R u71 Z368 71),Z1200,(R u57 Z2499 57),Z3757⟩,⟨Z550,(R u30 Z1506 30),Z2755,Z3928⟩,⟨Z785,Z1791,(R u57 Z3110 57),Z4001⟩⟩,⟨⟨⟨Z156,(R Z4113 u63 63),Z156,Z156⟩,Z1022,Z2254,Z3574⟩,⟨Z452,(R u57 Z1254 57),Z2618,Z3821⟩,⟨Z596,Z1553,Z2810,(R Z3945 u96 96)⟩,⟨Z865,Z1851,Z3275,Z4022⟩⟩,⟨⟨⟨Z186,(R Z4139 u63 63),Z186,Z186⟩,(R Z1123 u94 94),(R u109 (R u101 Z2317 101) 109),Z3635⟩,⟨Z481,Z1384,Z2653,Z3862⟩,⟨(R u30 Z671 30),Z1598,(R u57 Z2922 57),Z3964⟩,⟨Z892,(R u37 Z1913 37),Z3339,(R Z4043 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4065 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z947,(R Z2140 u58 58),Z3436⟩,⟨⟨Z334,Z4159,Z334,Z334⟩,(R u71 Z1174 71),Z2418,Z3713⟩,⟨Z522,(R u30 Z1451 30),Z2689,Z3908⟩,⟨(R u71 Z745 71),Z1734,(R u57 Z3003 57),Z3987⟩⟩,⟨⟨⟨Z87,(R Z4095 u120 120),Z87,Z87⟩,(R Z992 u28 28),Z2223,Z3512⟩,⟨Z387,Z1206,Z2557,Z3778⟩,⟨Z564,(R u30 Z1511 30),Z2765,Z3933⟩,⟨Z797,(R (R Z1817 u97 97) u103 103),(R u30 Z3167 30),Z4008⟩⟩,⟨⟨⟨Z160,Z4120,Z160,Z160⟩,Z1050,Z2258,Z3589⟩,⟨Z456,(R (R Z1312 u28 28) u58 58),Z2639,Z3826⟩,⟨(R (R Z621 u5 5) u45 45),Z1558,Z2850,Z3952⟩,⟨Z875,Z1867,Z3317,(R Z4027 u48 48)⟩⟩,⟨⟨⟨Z285,(R Z4143 u120 120),Z285,Z285⟩,(R Z1128 u94 94),Z2347,Z3652⟩,⟨Z485,(R (R Z1391 u89 89) u123 123),Z2657,Z3868⟩,⟨Z700,(R u30 Z1609 30),(R u57 Z2926 57),Z3969⟩,⟨Z902,(R u37 (R u7 Z1974 7) 37),Z3359,Z4047⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4071 u96 96),Z35,Z35⟩,Z954,Z2161,Z3446⟩,⟨⟨(R u7 Z342 7),(R Z4163 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1187,Z2483,Z3721⟩,⟨Z529,(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2696 u120 120),Z3916⟩,⟨(R u71 Z751 71),Z1758,Z3052,(R Z3992 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4103,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z999,Z2231,Z3545⟩,⟨(R u65 Z418 65),(R (R Z1233 u96 96) u120 120),(R Z2565 u58 58),Z3784⟩,⟨(R Z572 u28 28),(R u30 Z1515 30),Z2770,(R Z3937 u63 63)⟩,⟨(R u1 Z814 1),Z1825,(R Z3179 u58 58),(R Z4013 u120 120)⟩⟩,⟨⟨⟨Z164,(R Z4130 u63 63),Z164,Z164⟩,(R (R Z1073 u69 69) u117 117),Z2262,Z3609⟩,⟨Z469,Z1341,(R Z2645 u123 123),Z3830⟩,⟨(R u109 Z632 109),(R Z1577 u63 63),Z2880,(R Z3956 u120 120)⟩,⟨Z879,(R u37 Z1873 37),Z3322,Z4031⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4147 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1139 7),(R u109 Z2359 109),Z3663⟩,⟨Z494,Z1423,Z2661,Z3881⟩,⟨(R Z704 u94 94),(R u30 Z1622 30),(R u122 (R u121 Z2973 121) 122),Z3974⟩,⟨Z907,(R Z2033 u48 48),Z3386,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4075 u96 96) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z964,Z2193,Z3472⟩,⟨⟨(R u71 Z364 71),(R Z4167 u63 63),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1194,(R Z2487 u128 128),Z3746⟩,⟨Z545,(R u30 Z1502 30),(R u37 Z2714 37),Z3924⟩,⟨Z770,Z1765,(R (R Z3076 u28 28) u58 58),Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4108,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1018,Z2239,Z3568⟩,⟨Z443,(R u57 Z1248 57),Z2607,Z3792⟩,⟨Z588,(R u30 Z1519 30),(R (R (R Z2800 u102 102) u117 117) u120 120),Z3941⟩,⟨(R u65 Z843 65),Z1842,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4017⟩⟩,⟨⟨⟨Z182,Z4135,Z182,Z182⟩,Z1105,Z2268,Z3619⟩,⟨Z477,(R Z1363 u28 28),Z2649,Z3858⟩,⟨(R u109 Z644 109),Z1592,Z2885,Z3960⟩,⟨Z884,(R u37 Z1907 37),Z3328,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4151 u48 48),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1148 7),Z2371,Z3689⟩,⟨Z500,Z1434,Z2665,Z3898⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1677 1) 37),(R u122 (R u121 Z2977 121) 122),Z3978⟩,⟨Z921,(R u57 Z2074 57),Z3408,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4062,(R u65 Z19 65),(R u65 Z19 65)⟩,Z940,Z2132,Z3432⟩,⟨⟨(R u71 Z328 71),Z4156,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1169 71),(R u109 Z2412 109),Z3708⟩,⟨Z515,(R Z1446 u96 96),Z2682,Z3904⟩,⟨(R u71 Z739 71),Z1727,(R u122 (R u121 Z2982 121) 122),Z3983⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4085,(R u65 Z69 65),(R u65 Z69 65)⟩,Z973,(R (R Z2220 u105 105) u123 123),Z3506⟩,⟨(R u71 Z369 71),Z1201,(R u57 Z2503 57),Z3763⟩,⟨Z551,(R u30 Z1507 30),Z2758,Z3930⟩,⟨Z788,Z1799,(R u57 Z3112 57),(R Z4002 u96 96)⟩⟩,⟨⟨⟨Z157,Z4114,Z157,Z157⟩,Z1023,Z2255,Z3577⟩,⟨Z453,Z1288,Z2619,Z3823⟩,⟨Z597,Z1554,Z2813,Z3946⟩,⟨Z866,Z1853,Z3277,Z4023⟩⟩,⟨⟨⟨Z187,(R Z4140 u48 48),Z187,Z187⟩,(R Z1124 u94 94),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3644⟩,⟨Z482,(R Z1388 u89 89),Z2654,Z3863⟩,⟨Z687,(R Z1600 u96 96),(R u57 Z2923 57),(R Z3965 u96 96)⟩,⟨Z894,(R u37 (R u7 Z1962 7) 37),Z3351,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4067 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,(R Z2141 u58 58),Z3437⟩,⟨⟨(R u7 Z339 7),Z4160,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1175 71),(R u109 Z2420 109),Z3715⟩,⟨Z523,Z1473,Z2693,(R Z3909 u96 96)⟩,⟨(R u71 Z746 71),Z1735,(R u57 Z3013 57),Z3988⟩⟩,⟨⟨⟨Z88,Z4097,Z88,Z88⟩,(R Z994 u28 28),Z2225,Z3515⟩,⟨(R u1 Z389 1),Z1209,Z2560,Z3780⟩,⟨(R Z569 u28 28),(R u30 Z1512 30),Z2766,Z3934⟩,⟨Z799,Z1818,(R u30 Z3168 30),Z4009⟩⟩,⟨⟨⟨Z161,(R Z4124 u120 120),Z161,Z161⟩,Z1051,Z2259,Z3591⟩,⟨Z459,(R u122 Z1329 122),(R (R Z2641 u113 113) u123 123),Z3827⟩,⟨Z628,Z1559,(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z3953 u48 48)⟩,⟨Z876,Z1868,Z3318,Z4028⟩⟩,⟨⟨⟨Z287,Z4144,Z287,Z287⟩,Z1129,Z2348,Z3656⟩,⟨Z490,(R Z1392 u123 123),Z2658,Z3874⟩,⟨(R Z701 u94 94),(R u30 Z1610 30),(R u57 Z2927 57),Z3971⟩,⟨Z903,Z2011,Z3382,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4072 u48 48) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,Z956,(R Z2165 u105 105),Z3469⟩,⟨⟨(R u7 Z343 7),(R (R Z4164 u63 63) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1189,(R Z2484 u128 128),Z3722⟩,⟨Z538,(R (R Z1497 u94 94) u125 125),(R Z2699 u120 120),Z3919⟩,⟨Z758,(R (R Z1759 u97 97) u102 102),(R Z3073 u58 58),Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4105,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1000,Z2233,Z3550⟩,⟨(R u65 Z424 65),(R u57 Z1239 57),(R Z2567 u58 58),Z3786⟩,⟨Z573,(R u30 Z1516 30),Z2771,(R Z3938 u63 63)⟩,⟨(R u1 Z827 1),Z1831,(R u122 Z3201 122),Z4014⟩⟩,⟨⟨⟨Z178,Z4132,Z178,Z178⟩,(R (R Z1075 u69 69) u117 117),Z2264,Z3610⟩,⟨Z470,Z1355,(R (R Z2646 u113 113) u123 123),Z3833⟩,⟨(R u109 Z635 109),(R Z1579 u63 63),Z2881,Z3957⟩,⟨Z880,(R u37 Z1880 37),Z3324,Z4032⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4148 u48 48),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1141 7),(R u109 Z2362 109),Z3665⟩,⟨Z496,Z1428,Z2662,Z3895⟩,⟨Z705,(R Z1631 u28 28),(R u122 (R u121 Z2974 121) 122),Z3975⟩,⟨Z915,Z2055,Z3388,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4076 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,Z966,Z2194,Z3477⟩,⟨(R u71 Z365 71),Z1195,(R u57 Z2490 57),Z3752⟩,⟨Z546,(R u30 Z1503 30),Z2722,(R Z3925 u48 48)⟩,⟨Z775,Z1773,(R (R Z3078 u28 28) u58 58),(R Z3998 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4110 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1019,Z2243,Z3569⟩,⟨Z444,(R u57 Z1250 57),Z2613,Z3801⟩,⟨Z593,(R u30 Z1520 30),(R (R (R Z2802 u102 102) u117 117) u120 120),Z3942⟩,⟨(R u65 Z849 65),Z1843,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4018⟩⟩,⟨⟨⟨Z183,(R Z4136 u120 120),Z183,Z183⟩,Z1106,Z2269,Z3620⟩,⟨Z478,(R Z1364 u28 28),Z2650,Z3859⟩,⟨Z652,Z1594,(R u57 Z2919 57),Z3961⟩,⟨Z885,(R u37 Z1908 37),Z3331,Z4038⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4152 u48 48) u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1149 7),Z2382,Z3690⟩,⟨Z503,Z1436,Z2666,Z3899⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1678 1) 37),(R u122 (R u121 Z2978 121) 122),(R Z3979 u63 63)⟩,⟨Z922,(R u57 Z2080 57),Z3410,(R Z4058 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4063,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,Z2135,Z3433⟩,⟨⟨(R u71 Z330 71),(R Z4157 u63 63),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1171 71),Z2414,Z3710⟩,⟨Z519,Z1447,Z2683,Z3906⟩,⟨(R u71 Z740 71),Z1729,(R u57 Z3001 57),(R Z3984 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4087,(R u65 Z70 65),(R u65 Z70 65)⟩,Z976,(R Z2221 u123 123),Z3508⟩,⟨(R u71 Z370 71),Z1202,Z2541,Z3775⟩,⟨Z555,(R u30 Z1509 30),Z2760,(R Z3931 u120 120)⟩,⟨Z791,(R (R Z1813 u97 97) u103 103),(R u57 Z3123 57),Z4005⟩⟩,⟨⟨⟨Z158,Z4116,Z158,Z158⟩,(R Z1046 u5 5),Z2256,Z3578⟩,⟨Z454,(R u30 Z1293 30),Z2626,Z3824⟩,⟨Z598,Z1555,Z2819,Z3948⟩,⟨Z868,Z1863,Z3279,Z4025⟩⟩,⟨⟨⟨Z190,Z4141,Z190,Z190⟩,(R Z1126 u94 94),Z2329,Z3645⟩,⟨Z483,(R (R Z1389 u89 89) u123 123),Z2655,Z3864⟩,⟨Z696,(R Z1603 u96 96),(R u57 Z2924 57),Z3966⟩,⟨Z895,(R u37 (R u7 Z1971 7) 37),Z3352,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4068 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,(R Z2143 u58 58),Z3439⟩,⟨⟨(R u7 Z340 7),(R Z4161 u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1182,(R u109 Z2424 109),Z3716⟩,⟨Z525,Z1487,(R Z2694 u120 120),(R Z3910 u96 96)⟩,⟨(R u71 Z748 71),Z1753,(R u57 Z3014 57),Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4099,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z995 u28 28),Z2226,Z3519⟩,⟨Z410,Z1220,(R Z2562 u58 58),Z3782⟩,⟨(R Z570 u28 28),(R u30 Z1513 30),Z2767,Z3935⟩,⟨Z802,Z1819,(R u30 Z3173 30),(R Z4010 u48 48)⟩⟩,⟨⟨⟨Z162,Z4126,Z162,Z162⟩,Z1054,Z2260,Z3601⟩,⟨Z460,(R u122 Z1330 122),(R (R Z2642 u113 113) u123 123),Z3828⟩,⟨(R u109 Z629 109),Z1564,Z2874,Z3954⟩,⟨Z877,Z1869,Z3319,Z4029⟩⟩,⟨⟨⟨Z290,Z4145,Z290,Z290⟩,(R u7 Z1135 7),(R (R Z2353 u45 45) u48 48),Z3658⟩,⟨Z491,(R (R Z1393 u89 89) u123 123),Z2659,Z3875⟩,⟨(R Z702 u94 94),Z1614,(R u57 Z2928 57),Z3972⟩,⟨Z904,Z2023,Z3384,(R Z4049 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4073 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,Z958,Z2170,Z3470⟩,⟨⟨(R u71 Z362 71),Z4165,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1191,(R Z2485 u128 128),Z3724⟩,⟨Z540,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u37 Z2703 37),Z3922⟩,⟨Z764,(R (R Z1761 u97 97) u102 102),(R (R Z3074 u28 28) u58 58),(R Z3995 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4106,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1004,Z2237,Z3563⟩,⟨(R (R Z436 u89 89) u105 105),(R u57 Z1242 57),(R Z2590 u113 113),Z3789⟩,⟨Z574,(R u30 Z1517 30),Z2777,Z3939⟩,⟨Z833,Z1839,(R (R (R Z3208 u94 94) u125 125) u128 128),Z4015⟩⟩,⟨⟨⟨Z179,(R Z4133 u48 48),Z179,Z179⟩,Z1076,Z2266,Z3613⟩,⟨Z472,Z1358,Z2647,Z3835⟩,⟨Z637,Z1590,Z2882,Z3958⟩,⟨Z882,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3325,(R Z4033 u63 63)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4149 u48 48) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1143 7),(R u109 Z2365 109),Z3666⟩,⟨Z497,Z1429,Z2663,Z3896⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1666 1) 37),(R u122 (R u121 Z2975 121) 122),(R Z3976 u120 120)⟩,⟨Z917,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3390,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4077 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,Z2205,Z3488⟩,⟨(R u71 Z366 71),Z1197,(R u57 Z2493 57),Z3754⟩,⟨Z547,(R u30 Z1504 30),Z2753,(R Z3926 u48 48)⟩,⟨(R Z780 u48 48),Z1787,(R u122 Z3094 122),Z3999⟩⟩,⟨⟨⟨Z141,Z4111,Z141,Z141⟩,Z1020,Z2250,Z3570⟩,⟨Z447,(R u57 Z1251 57),Z2615,Z3811⟩,⟨Z594,(R u30 Z1521 30),Z2806,Z3943⟩,⟨(R (R Z859 u89 89) u113 113),Z1844,(R (R Z3262 u123 123) u128 128),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z184,Z4137,Z184,Z184⟩,Z1108,(R u109 (R u101 Z2304 101) 109),Z3632⟩,⟨Z479,(R Z1365 u28 28),Z2651,Z3860⟩,⟨(R u30 Z664 30),Z1595,(R u57 Z2920 57),Z3962⟩,⟨Z889,(R u37 Z1910 37),Z3335,Z4041⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4153,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1158 71),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3691⟩,⟨Z505,(R Z1441 u96 96),Z2667,Z3900⟩,⟨(R u7 Z723 7),Z1712,(R u122 (R u121 Z2979 121) 122),Z3980⟩,⟨Z926,Z2117,Z3424,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4064 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,Z945,(R Z2138 u58 58),Z3434⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z4158 u120 120),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,(R u71 Z1172 71),Z2415,Z3712⟩,⟨Z520,(R u30 Z1448 30),Z2688,Z3907⟩,⟨(R u71 Z742 71),Z1732,(R u57 Z3002 57),Z3985⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4089 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,(R (R Z2222 u105 105) u123 123),Z3509⟩,⟨Z386,Z1205,Z2551,Z3776⟩,⟨Z557,(R u30 Z1510 30),Z2764,(R Z3932 u120 120)⟩,⟨Z795,(R (R Z1814 u97 97) u103 103),Z3158,Z4006⟩⟩,⟨⟨⟨Z159,(R Z4118 u48 48),Z159,Z159⟩,(R Z1047 u5 5),Z2257,Z3579⟩,⟨Z455,(R u30 Z1305 30),Z2630,Z3825⟩,⟨Z605,Z1556,(R Z2832 u63 63),Z3949⟩,⟨Z873,Z1866,Z3282,Z4026⟩⟩,⟨⟨⟨Z284,Z4142,Z284,Z284⟩,(R Z1127 u94 94),Z2346,Z3651⟩,⟨Z484,(R (R Z1390 u89 89) u123 123),Z2656,Z3866⟩,⟨(R Z699 u94 94),(R u30 Z1608 30),(R u57 Z2925 57),Z3968⟩,⟨Z901,(R u37 (R u7 Z1973 7) 37),Z3353,(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4070 u96 96),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z952,Z2154,Z3445⟩,⟨⟨(R u7 Z341 7),(R Z4162 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1183,(R Z2482 u128 128),Z3718⟩,⟨Z526,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2695 u120 120),Z3915⟩,⟨(R u71 Z749 71),Z1754,(R u57 Z3015 57),Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4101 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z996 u28 28),Z2227,Z3524⟩,⟨(R u65 Z415 65),(R (R Z1232 u96 96) u120 120),(R Z2563 u58 58),Z3783⟩,⟨(R Z571 u28 28),(R u30 Z1514 30),Z2768,Z3936⟩,⟨Z811,Z1822,(R u30 Z3178 30),Z4011⟩⟩,⟨⟨⟨Z163,Z4128,Z163,Z163⟩,(R (R Z1072 u69 69) u117 117),Z2261,Z3604⟩,⟨Z467,(R (R Z1335 u89 89) u94 94),(R (R Z2644 u113 113) u123 123),Z3829⟩,⟨Z631,Z1565,Z2875,Z3955⟩,⟨Z878,Z1870,Z3321,(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z4146 u63 63),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u7 Z1137 7),(R u109 Z2358 109),Z3661⟩,⟨Z493,Z1422,Z2660,Z3876⟩,⟨(R Z703 u94 94),(R u30 Z1620 30),(R (R u57 Z2929 57) u58 58),(R Z3973 u48 48)⟩,⟨Z906,Z2030,Z3385,(R Z4050 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4074 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,Z961,Z2191,Z3471⟩,⟨⟨(R u71 Z363 71),(R Z4166 u63 63),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1193,(R Z2486 u128 128),Z3745⟩,⟨Z541,(R u30 Z1501 30),(R u37 Z2712 37),Z3923⟩,⟨Z769,(R (R Z1763 u97 97) u102 102),(R (R Z3075 u28 28) u58 58),Z3996⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4107 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1017,Z2238,Z3564⟩,⟨Z440,(R u57 Z1245 57),Z2594,Z3791⟩,⟨Z576,(R u30 Z1518 30),Z2797,Z3940⟩,⟨(R u65 Z840 65),Z1840,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4016 u63 63)⟩⟩,⟨⟨⟨Z181,Z4134,Z181,Z181⟩,(R u30 Z1091 30),Z2267,Z3616⟩,⟨Z473,(R Z1362 u28 28),Z2648,Z3854⟩,⟨(R u109 Z641 109),Z1591,Z2884,(R Z3959 u63 63)⟩,⟨Z883,(R u37 Z1906 37),Z3327,Z4034⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4150 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1146 7),Z2368,Z3670⟩,⟨Z499,Z1430,Z2664,Z3897⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1672 1) 37),(R u122 (R u121 Z2976 121) 122),Z3977⟩,⟨Z919,(R u57 Z2067 57),Z3403,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4078 u63 63) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R (R Z2217 u105 105) u123 123),Z3495⟩,⟨(R u71 Z367 71),Z1199,(R u57 Z2497 57),Z3756⟩,⟨Z548,(R u30 Z1505 30),Z2754,Z3927⟩,⟨(R Z782 u48 48),Z1788,(R (R Z3103 u123 123) u128 128),Z4000⟩⟩,⟨⟨⟨Z155,Z4112,Z155,Z155⟩,Z1021,Z2251,Z3572⟩,⟨Z450,(R u57 Z1253 57),Z2616,Z3820⟩,⟨Z595,(R u30 Z1524 30),Z2807,Z3944⟩,⟨Z864,Z1845,(R (R Z3263 u123 123) u125 125),Z4020⟩⟩,⟨⟨⟨Z185,Z4138,Z185,Z185⟩,Z1112,(R u109 (R u101 Z2311 101) 109),Z3633⟩,⟨Z480,(R Z1366 u28 28),Z2652,Z3861⟩,⟨(R u30 Z668 30),Z1597,(R u57 Z2921 57),Z3963⟩,⟨Z891,(R u37 Z1911 37),Z3337,Z4042⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4154 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),(R u109 Z2409 109),Z3696⟩,⟨Z509,(R Z1443 u96 96),Z2677,Z3902⟩,⟨(R u7 Z725 7),Z1723,(R u122 (R u121 Z2980 121) 122),Z3981⟩,⟨Z932,Z2122,Z3425,Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
