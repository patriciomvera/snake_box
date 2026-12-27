import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3506533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 1613893) (lf 7047258185)) (node (node (lf 2214731785) (lf 15301640199) (lf 2214731785) (lf 2214731785)) (lf 7449485359) (lf 14832738445) (lf 974899)) (node (node (lf 84628054252200188107210772) (lf 109962706092076) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104703966975552176150) (lf 53332287332425) (lf 3326211)) (node (node (lf 12819095703) (lf 14227767363) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 105785658228184424664121374) (lf 3506485))) (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (lf 88859811120685952352403462) (lf 125358017413317) (lf 16040960235)) (node (node (lf 82814444134824463330082835) (lf 10201096216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 123709085556881) (lf 13872496543862660726840)) (node (node (lf 972865490711117960) (lf 12080242740) (lf 972865490711117960) (lf 972865490711117960)) (lf 66524816023607) (lf 119311441666201) (lf 3162383)) (node (node (lf 106113677910173) (lf 14228774996) (lf 106113677910173) (lf 106113677910173)) (lf 139100905906333) (lf 123710025212065) (lf 3473729))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (lf 792726454291169416) (lf 99135754527523827993837576) (lf 68726792429613)) (node (node (lf 46732801187861) (lf 105563585773596) (lf 46732801187861) (lf 46732801187861)) (lf 797232803100295312) (lf 12544200349672429617172) (lf 8523735103)) (node (node (lf 15944730714125) (lf 117659958689846) (lf 15944730714125) (lf 15944730714125)) (lf 94905178124558541550665770) (lf 53332555817045) (lf 3522841)) (node (node (lf 8264866511433774596240) (lf 139652204838996) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405495) (lf 1892515) (lf 3244363))) (node (node (node (lf 647185) (lf 11543830572) (lf 647185) (lf 647185)) (lf 1053937981860438178) (lf 1794253) (lf 7449927727)) (node (node (lf 30238650327059) (lf 105564391079976) (lf 30238650327059) (lf 30238650327059)) (lf 11363464596172608782356) (lf 999917878962077846) (lf 8389599329)) (node (node (lf 1302559) (lf 126456320278586) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 139103053766813) (lf 3408169)) (node (node (lf 55528894275619) (lf 15436021862) (lf 55528894275619) (lf 55528894275619)) (lf 1581121) (lf 13208400238713586106406) (lf 3490135)))) (node (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (lf 1026919682631049378) (lf 46734143692805) (lf 57731139051561)) (node (node (lf 9731940489) (lf 1106040) (lf 9731940489) (lf 9731940489)) (lf 91277957943850287122169894) (lf 647239) (lf 1666398940255895602)) (node (node (lf 88520954929301) (lf 117659287601196) (lf 88520954929301) (lf 88520954929301)) (lf 104465886920854) (lf 48933972287513) (lf 3482023)) (node (node (lf 18144022470681) (lf 16912449603) (lf 18144022470681) (lf 18144022470681)) (lf 103916399599773) (lf 123710025162911) (lf 3424567))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 98530627489893313900199942) (lf 16040943787)) (node (node (lf 46730922074131) (lf 117657945423896) (lf 46730922074131) (lf 46730922074131)) (lf 3288703017) (lf 6107603027) (lf 8255135803)) (node (node (lf 50031738724379) (lf 123157382692916) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542185) (lf 123709622395033) (lf 3293455)) (node (node (lf 123708011454623) (lf 983119) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 123709890961617) (lf 3227973))) (node (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (lf 1044931881915957384) (lf 114912455598217) (lf 130307900350637)) (node (node (lf 117110136316053) (lf 116558702215196) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 990910679573102740) (lf 17114710206)) (node (node (lf 51129505521685) (lf 12214796342) (lf 51129505521685) (lf 51129505521685)) (lf 105016045559963) (lf 53332555767885) (lf 3490077)) (node (node (lf 10699336765825203077155) (lf 14362280022) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 106115691372719) (lf 59930162274341) (lf 3211601))) (node (node (node (lf 9961593105864873607174) (lf 12482723847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238057828838834188) (lf 1679437) (lf 140203773452463)) (node (node (lf 118208171548823) (lf 117659019165736) (lf 118208171548823) (lf 118208171548823)) (lf 103915996881045) (lf 122060220711062) (lf 8389402689)) (node (node (lf 6375596059) (lf 12885450816) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 139103322218701) (lf 3195179)) (node (node (lf 55528894308389) (lf 17046683768) (lf 55528894308389) (lf 55528894308389)) (lf 106115691421873) (lf 1908841) (lf 3473755)))) (node (node (node (node (lf 2483200005) (lf 3359083) (lf 2483200005) (lf 2483200005)) (lf 30239724216359) (lf 55531042021381) (lf 66527500509225)) (node (node (lf 10805715081) (lf 17046757502) (lf 10805715081) (lf 10805715081)) (lf 16040468655) (lf 1695943) (lf 8121147447)) (node (node (lf 119307280507017) (lf 11543707692) (lf 119307280507017) (lf 119307280507017)) (lf 104465886920854) (lf 66526963769369) (lf 3547567)) (node (node (lf 35736342732825) (lf 117661166649416) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138589) (lf 140202699579551) (lf 3391803))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (lf 127005875364007) (lf 1035945575865442438) (lf 68726792478821)) (node (node (lf 15944596496389) (lf 10201530392) (lf 15944596496389) (lf 15944596496389)) (lf 97318524526761) (lf 1744981) (lf 14020088513050138345532)) (node (node (lf 102815008792731) (lf 138550545711156) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119913) (lf 6241869851) (lf 3391763)) (node (node (lf 106113677893777) (lf 17046683727) (lf 106113677893777) (lf 106113677893777)) (lf 35738356211743) (lf 1013431976714764448) (lf 3260743))) (node (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (lf 32438613270563) (lf 8560262138234951729288) (lf 130307497500845)) (node (node (lf 116560313417877) (lf 126454307012636) (lf 116560313417877) (lf 116560313417877)) (lf 3691405331) (lf 990910679573102740) (lf 1040509)) (node (node (lf 85837127663781805736230924) (lf 12482797626) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103366643761306) (lf 51132995575837) (lf 3277089)) (node (node (lf 11476983971) (lf 126458870415456) (lf 11476983971) (lf 11476983971)) (lf 140200686117023) (lf 1603338648727093284) (lf 3424597))) (node (node (node (lf 1302663) (lf 13422878792) (lf 1302663) (lf 1302663)) (lf 6936768500368374268044) (lf 6241755149) (lf 7449976913)) (node (node (lf 963857191877664902) (lf 11275272232) (lf 963857191877664902) (lf 963857191877664902)) (lf 12148048020) (lf 66526426882133) (lf 794689)) (node (node (lf 86441664369572614550798358) (lf 116561118134336) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221912093) (lf 139103053717661) (lf 3440941)) (node (lf 55528357404677) (lf 106115624304816) (lf 57731273498665) (lf 3244383)))) (node (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (lf 56628540137507) (lf 117111747322053) (lf 128108541542568)) (node (node (lf 14027071633) (lf 98966247473176) (lf 14027071633) (lf 14027071633)) (lf 12819226791) (lf 5436448841) (lf 7986798679)) (node (node (lf 7969714099905612644488) (lf 102266661453876) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813337) (lf 119311441764553) (lf 3227913)) (node (node (lf 53330676293657) (lf 13422755912) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472861) (lf 53332690051105) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 89464347790445215167578120) (lf 48933703852103) (lf 7315693645)) (node (node (lf 46730922074117) (lf 94568469331996) (lf 46730922074117) (lf 46730922074117)) (lf 97318390276241) (lf 12544200349672429731908) (lf 16980345020)) (node (node (lf 119857371906203) (lf 109963377180726) (lf 119857371906203) (lf 119857371906203)) (lf 66524816023577) (lf 14832853147) (lf 3408153)) (node (node (lf 123705863905425) (lf 125358553464916) (lf 123705863905425) (lf 123705863905425)) (lf 69823216705567) (lf 1892581) (lf 3457353))) (node (node (node (lf 112160656195725) (lf 10469212167) (lf 112160656195725) (lf 112160656195725)) (lf 96218878664867) (lf 745551) (lf 1135037413527748780)) (node (node (lf 47830433718291) (lf 94569274638376) (lf 47830433718291) (lf 47830433718291)) (lf 31339638579221) (lf 103367511432038939215151126) (lf 1040481)) (node (node (lf 8117288054694580748428) (lf 116560715481146) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026797) (lf 123709890978005) (lf 3227943)) (node (node (lf 24741763391523) (lf 126459138850916) (lf 24741763391523) (lf 24741763391523)) (lf 140200551866527) (lf 130307766132901) (lf 3359063))) (node (node (node (lf 927837191354318982) (lf 14362001415) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488437388) (lf 14832738501) (lf 892977)) (node (node (lf 13745439023113) (lf 100067101294636) (lf 13745439023113) (lf 13745439023113)) (lf 34638307581975) (lf 53332287348761) (lf 3227907)) (node (node (lf 14966595743) (lf 126456722931776) (lf 14966595743) (lf 14966595743)) (lf 68723570745373) (lf 1826911) (lf 3375413)) (node (lf 125905424130211) (lf 106115489988768) (lf 66527500755017) (lf 3375461))))) (node (node (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 46734412161093) (lf 7047258153)) (node (node (lf 3288473609) (lf 15301927012) (lf 3288473609) (lf 3288473609)) (lf 3154468903) (lf 15906480269) (lf 1007699)) (node (node (lf 84628054252196339615170568) (lf 11543371820) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93696104730989123407757334) (lf 66526963769429) (lf 3350935)) (node (node (lf 14966579351) (lf 15033172035) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 123710025195735) (lf 3522869))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (lf 96218610196643) (lf 125358554316997) (lf 1941739)) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 123709085524113) (lf 8389615675)) (node (node (lf 1269787) (lf 13893009460) (lf 1269787) (lf 1269787)) (lf 31339772715033) (lf 123709622493385) (lf 3211535)) (node (node (lf 123705863954589) (lf 14362001487) (lf 123705863954589) (lf 123705863954589)) (lf 7084401006900703232156) (lf 123710025179345) (lf 3522881))) (node (node (node (lf 900803498022609030) (lf 3416479) (lf 900803498022609030) (lf 900803498022609030)) (lf 1044931881915957412) (lf 99135754527527676485877768) (lf 59930162339885)) (node (node (lf 46732801122309) (lf 10469531676) (lf 46732801122309) (lf 46732801122309)) (lf 864788446912544912) (lf 121510599237829) (lf 115457101795695841518534718)) (node (node (lf 51129237069845) (lf 123157516910646) (lf 51129237069845) (lf 51129237069845)) (lf 94905178124558541550665754) (lf 68725718605909) (lf 3244315)) (node (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 1925283) (lf 3260747))) (node (node (node (lf 385055) (lf 12080021511) (lf 385055) (lf 385055)) (lf 1053944579064422562) (lf 1925325) (lf 110621361574202983892762670)) (node (node (lf 47832446984211) (lf 109962437656616) (lf 47832446984211) (lf 47832446984211)) (lf 11363446580124630417428) (lf 122060287959190) (lf 8389599297)) (node (node (lf 2214846487) (lf 12483231802) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 123709890928845) (lf 3424553)) (node (node (lf 29140078370853) (lf 138553901154406) (lf 29140078370853) (lf 29140078370853)) (lf 4362592317) (lf 108203214782563847118569510) (lf 3539287)))) (node (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 55530236715013) (lf 8121032777)) (node (node (lf 10805715085) (lf 16912449543) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 778319) (lf 8523817079)) (node (node (lf 84122774184073) (lf 123156845821996) (lf 84122774184073) (lf 84122774184073)) (lf 12752183462) (lf 66526426865689) (lf 3490053)) (node (node (lf 35736342749213) (lf 17046683715) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021037) (lf 140202833862815) (lf 3473719))) (node (node (node (lf 22541666164741) (lf 3375481) (lf 22541666164741) (lf 22541666164741)) (lf 127005338443943) (lf 98531217785703672605851654) (lf 1941613)) (node (node (lf 29139004465171) (lf 123155503644696) (lf 29139004465171) (lf 29139004465171)) (lf 4362477613) (lf 5704933395) (lf 114248139091603012690067514)) (node (node (lf 50029859659795) (lf 125356405981236) (lf 50029859659795) (lf 50029859659795)) (lf 35737953542169) (lf 977398781112287384) (lf 3326223)) (node (node (lf 88521223381137) (lf 1695864) (lf 88521223381137) (lf 88521223381137)) (lf 35738356244535) (lf 123709890896033) (lf 3342661))) (node (node (node (lf 24740957888517) (lf 3539325) (lf 24740957888517) (lf 24740957888517)) (lf 1044931881915941000) (lf 128106595131529) (lf 139104127639725)) (node (node (lf 117110136348821) (lf 117658213859356) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 120960776315028) (lf 17114579134)) (node (node (lf 51129505521677) (lf 138550679928886) (lf 51129505521677) (lf 51129505521677)) (lf 855787295844155546) (lf 68725987057749) (lf 3522845)) (node (node (lf 11208532131) (lf 138552827412566) (lf 11208532131) (lf 11208532131)) (lf 106115691372703) (lf 1603340847951945796) (lf 3244369))) (node (node (node (lf 1187975) (lf 12483354682) (lf 1187975) (lf 1187975)) (lf 90673421238059478307602444) (lf 5436448837) (lf 1144045712696983758)) (node (node (lf 118209782161559) (lf 123156577386536) (lf 118209782161559) (lf 118209782161559)) (lf 103366241058964) (lf 1777753) (lf 991329)) (node (node (lf 4228112407) (lf 109964048269376) (lf 4228112407) (lf 4228112407)) (lf 35738221977645) (lf 123709890863261) (lf 3244331)) (node (node (lf 55528088969221) (lf 139654889193596) (lf 55528088969221) (lf 55528088969221)) (lf 106115691421857) (lf 7047274597) (lf 3539291)))) (node (node (node (node (lf 4630683653) (lf 3441003) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 97926090784102505085681668) (lf 128108608430249)) (node (node (lf 11879456905) (lf 85772107743256) (lf 11879456905) (lf 11879456905)) (lf 11745452199) (lf 1827023) (lf 8523800679)) (node (node (lf 88520954912905) (lf 138550008840236) (lf 88520954912905) (lf 88520954912905)) (lf 104465886920854) (lf 66526426767385) (lf 3383707)) (node (node (lf 53328528777241) (lf 123158724870216) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472885) (lf 8265145767599913156766) (lf 3440955))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 1646665) (lf 59930565189677)) (node (node (lf 29139004497941) (lf 138548666662936) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783085) (lf 51132995624981) (lf 139104127525053)) (node (node (lf 120407194837147) (lf 139650057355316) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119897) (lf 8255168603) (lf 3490067)) (node (node (lf 123705863938193) (lf 17047347326) (lf 123705863938193) (lf 123705863938193)) (lf 34638576148527) (lf 1013431976714698912) (lf 3342663))) (node (node (node (lf 112710479126669) (lf 3473791) (lf 112710479126669) (lf 112710479126669)) (lf 58827831877675) (lf 8560262142083443769480) (lf 139104127393965)) (node (node (lf 1237015) (lf 10469965852) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 1761367) (lf 8523849793)) (node (node (lf 103914654638229) (lf 109963645616186) (lf 103914654638229) (lf 103914654638229)) (lf 104466155389082) (lf 68725718556701) (lf 3359011)) (node (node (lf 1368227) (lf 15033368672) (lf 1368227) (lf 1368227)) (lf 105015911309487) (lf 1603340847750348836) (lf 3473749))) (node (node (node (lf 1433735) (lf 1695879) (lf 1433735) (lf 1433735)) (lf 8707655931444491223180) (lf 14027432133) (lf 7449976881)) (node (node (lf 7896026205551489900678) (lf 138549740404776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103366241058964) (lf 48934106603545) (lf 3162371)) (node (node (lf 10805829787) (lf 117660629778496) (lf 10805829787) (lf 10805829787)) (lf 33538661785629) (lf 139103053652125) (lf 3457325)) (node (lf 55528894275589) (lf 106115624304800) (lf 8121032807) (lf 3277151)))) (node (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (lf 56628540203047) (lf 125907840344261) (lf 1925227)) (node (node (lf 14027202705) (lf 100065759117336) (lf 14027202705) (lf 14027202705)) (lf 16040452263) (lf 6510223433) (lf 7986798647)) (node (node (lf 972865490711134356) (lf 105565196386356) (lf 972865490711134356) (lf 972865490711134356)) (lf 66524279136309) (lf 119311441764505) (lf 3293449)) (node (node (lf 87046200935750735069642768) (lf 138551887888456) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103915996946589) (lf 6510288977) (lf 3375425))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826474012186542088) (lf 44535120453641) (lf 7315693613)) (node (node (lf 46732801155093) (lf 98966515908636) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 12544200349672429731860) (lf 139104060407996)) (node (node (lf 119859250970779) (lf 12214460470) (lf 119859250970779) (lf 119859250970779)) (lf 66524279021593) (lf 14967070875) (lf 3424537)) (node (node (lf 123708011454617) (lf 126458065109076) (lf 123708011454617) (lf 123708011454617)) (lf 69823216672815) (lf 1925349) (lf 3490121))) (node (node (node (lf 112161729937549) (lf 10470088732) (lf 112161729937549) (lf 112161729937549)) (lf 102816082665643) (lf 876623) (lf 1957999)) (node (node (lf 30238650343447) (lf 98967321215016) (lf 30238650343447) (lf 30238650343447)) (lf 33538661720085) (lf 103367511405016791359471638) (lf 1040449)) (node (node (lf 8117414157133615939732) (lf 117660227125306) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026781) (lf 139103322218715) (lf 3309863)) (node (node (lf 55528088969251) (lf 15301804132) (lf 55528088969251) (lf 55528088969251)) (lf 140200551833775) (lf 1892455) (lf 3408215))) (node (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 15906480325) (lf 13577299093589848621104)) (node (node (lf 31337759301641) (lf 102266124582956) (lf 31337759301641) (lf 31337759301641)) (lf 93694038668630720082395158) (lf 66526426882121) (lf 3252619)) (node (node (lf 10671579287) (lf 12885884992) (lf 10671579287) (lf 10671579287)) (lf 95509714830349899919622172) (lf 69825364451415) (lf 3391797)) (node (lf 99517413499043) (lf 565315) (lf 66527500754985) (lf 3391845))))) (node (node (node (node (node (lf 1327238) (lf 3359079) (lf 1327238) (lf 1327238)) (lf 125906229469349) (lf 55530505183301) (lf 66527500738633)) (node (node (lf 5435957257) (lf 15436144742) (lf 5435957257) (lf 5435957257)) (lf 4228243495) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 84628054252200188107210760) (lf 13892943916) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730988573316399126) (lf 53332287332377) (lf 3416479)) (node (node (lf 14966841503) (lf 15301640259) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 140202833862875) (lf 3359031))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (lf 100616656707747) (lf 1630279) (lf 15906726059)) (node (node (lf 15944596496403) (lf 10201194520) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605737) (lf 941365585509941392) (lf 8523833403)) (node (node (lf 32437673631771) (lf 116560312827956) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136297) (lf 123709622493337) (lf 3244303)) (node (node (lf 106113677910169) (lf 15033172047) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401632412) (lf 123710025179297) (lf 3547567))) (node (node (node (lf 900812294115631238) (lf 3441021) (lf 900812294115631238) (lf 900812294115631238)) (lf 8560081976655523119240) (lf 99135754527527676485861384) (lf 68726792233005)) (node (node (lf 99516339658901) (lf 109961632350236) (lf 99516339658901) (lf 99516339658901)) (lf 864788446778294416) (lf 121510330671253) (lf 140203773386943)) (node (node (lf 51129237069837) (lf 125356540198966) (lf 51129237069837) (lf 51129237069837)) (lf 94905178124558541550600218) (lf 51133398294557) (lf 3277083)) (node (node (lf 2617548835) (lf 125358687682646) (lf 2617548835) (lf 2617548835)) (lf 106115691405471) (lf 128658297356450) (lf 3293515))) (node (node (node (lf 647199) (lf 12080701492) (lf 647199) (lf 647199)) (lf 1417261) (lf 1925339) (lf 140203773485287)) (node (node (lf 47832447049751) (lf 11274936360) (lf 47832447049751) (lf 47832447049751)) (lf 11363464594523139899412) (lf 118761685827734) (lf 1024097)) (node (node (lf 4228128799) (lf 138550948364346) (lf 4228128799) (lf 4228128799)) (lf 33539064438813) (lf 139103322218709) (lf 3457321)) (node (node (lf 24741763391493) (lf 139653412798566) (lf 24741763391493) (lf 24741763391493)) (lf 4362592289) (lf 16040927463) (lf 3342681)))) (node (node (node (node (lf 4630585349) (lf 3506535) (lf 4630585349) (lf 4630585349)) (lf 30239321546787) (lf 55531042086981) (lf 8121032745)) (node (node (lf 11879456909) (lf 16912539772) (lf 11879456909) (lf 11879456909)) (lf 11879702695) (lf 909391) (lf 8121147495)) (node (node (lf 119307280507029) (lf 125355869110316) (lf 119307280507029) (lf 119307280507029)) (lf 12752183446) (lf 66526963769417) (lf 3514795)) (node (node (lf 35736342749209) (lf 13422420040) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021021) (lf 140202699612375) (lf 3522871))) (node (node (node (lf 40133852209157) (lf 3408249) (lf 40133852209157) (lf 40133852209157)) (lf 127005875314855) (lf 127008023060679) (lf 7315742821)) (node (node (lf 46731190509587) (lf 125354526933016) (lf 46731190509587) (lf 46731190509587)) (lf 3288702993) (lf 6107619411) (lf 2072701)) (node (node (lf 50031738740763) (lf 126455917625396) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023605) (lf 1794139) (lf 3440913)) (node (node (lf 106113677893785) (lf 16912449615) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244511) (lf 1013431976714764496) (lf 3211591))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (lf 1400875) (lf 8560262142083443769540) (lf 139104127590605)) (node (node (lf 98966516727957) (lf 123155772080156) (lf 98966516727957) (lf 98966516727957)) (lf 3557187603) (lf 118761551593620) (lf 140203706269886)) (node (node (lf 51129237020685) (lf 139650191573046) (lf 51129237020685) (lf 51129237020685)) (lf 104466222637226) (lf 53332555767837) (lf 3440927)) (node (node (lf 11476967587) (lf 139652339056726) (lf 11476967587) (lf 11476967587)) (lf 140200686117047) (lf 1603340847951945764) (lf 3375445))) (node (node (node (lf 1302673) (lf 12885426183) (lf 1302673) (lf 1302673)) (lf 130304007577765) (lf 6241755205) (lf 1076488969238724782)) (node (node (lf 118209782210711) (lf 125355600674856) (lf 118209782210711) (lf 118209782210711)) (lf 12617949348) (lf 53332287348821) (lf 991297)) (node (node (lf 6375596055) (lf 12885549120) (lf 6375596055) (lf 6375596055)) (lf 35738221977629) (lf 139103322218653) (lf 3309867)) (node (lf 29140078338053) (lf 106115557105825) (lf 66527500755045) (lf 3277149)))) (node (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (lf 56628540153895) (lf 97926681079912863791333380) (lf 128108474212521)) (node (node (lf 14026940553) (lf 92369177608216) (lf 14026940553) (lf 14026940553)) (lf 12819226795) (lf 1958095) (lf 8523800663)) (node (node (lf 119307280490633) (lf 139649520484396) (lf 119307280490633) (lf 119307280490633)) (lf 35737953558581) (lf 103972048137830297584074776) (lf 3178761)) (node (node (lf 35736342732817) (lf 125357748158536) (lf 35736342732817) (lf 35736342732817)) (lf 106115557073053) (lf 9371950412022486253726) (lf 3309885))) (node (node (node (lf 79790579942186610048679940) (lf 3506553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 22542605918217) (lf 44535120453701) (lf 68726792478765)) (node (node (lf 46731190542357) (lf 139648178307096) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 46734814781461) (lf 16980476124)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (lf 35737953443865) (lf 104576584825608357357961242) (lf 3522835)) (node (node (lf 123708011454621) (lf 117661971955796) (lf 123708011454621) (lf 123708011454621)) (lf 34638576148511) (lf 1013431976446263456) (lf 3375433))) (node (node (node (lf 112711552966797) (lf 10200743943) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 8560262142083443753096) (lf 1135037413930598572)) (node (node (lf 17044108140563) (lf 138548935098396) (lf 17044108140563) (lf 17044108140563)) (lf 3959840787) (lf 48934106488855) (lf 1040505)) (node (node (lf 121508719730837) (lf 12482895930) (lf 121508719730837) (lf 121508719730837)) (lf 1548349) (lf 68725718491165) (lf 3391779)) (node (node (lf 1400995) (lf 138553498501216) (lf 1400995) (lf 1400995)) (lf 140200551866551) (lf 13134568226422339960868) (lf 3490133))) (node (node (node (lf 1433759) (lf 14227767303) (lf 1433759) (lf 1433759)) (lf 8707709976289488486540) (lf 14832771277) (lf 909393)) (node (node (lf 963870386419851398) (lf 139649252048936) (lf 963870386419851398) (lf 963870386419851398)) (lf 1499191) (lf 53332287348809) (lf 3187075)) (node (node (lf 10805829783) (lf 123158187999296) (lf 10805829783) (lf 10805829783)) (lf 68723570810925) (lf 8265136760400524181660) (lf 3522861)) (node (lf 95119098552483) (lf 869299194305052832) (lf 7047274569) (lf 3318163)))) (node (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (lf 88858040197222780681601030) (lf 125908377215173) (lf 7315742763)) (node (node (lf 7674638256168252833928) (lf 102264782405656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 101553310987325458780586000) (lf 7986667575)) (node (node (lf 972861642219094152) (lf 12080144436) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737953558569) (lf 123709622509769) (lf 3178765)) (node (node (lf 87046201075363972919820304) (lf 139651399532616) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100905971885) (lf 123710025212121) (lf 3408193))) (node (node (node (lf 110511187435657) (lf 3277179) (lf 110511187435657) (lf 110511187435657)) (lf 89464347826477860678582280) (lf 57729259986953) (lf 7315497005)) (node (node (lf 29139004465157) (lf 100066027552796) (lf 29139004465157) (lf 29139004465157)) (lf 106114751733905) (lf 12544182333624451366932) (lf 139104060407996)) (node (node (lf 1286173) (lf 13893025846) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 122060556427418) (lf 3473689)) (node (node (lf 123708011454609) (lf 14228062292) (lf 123708011454609) (lf 123708011454609)) (lf 69823216672799) (lf 1876131) (lf 3162443))) (node (node (node (lf 112161730035853) (lf 11275395112) (lf 112161730035853) (lf 112161730035853)) (lf 102815948431523) (lf 876635) (lf 7449960551)) (node (node (lf 47830836387863) (lf 100066832859176) (lf 47830836387863) (lf 47830836387863)) (lf 93089501971846011145191444) (lf 103367511432038939215052822) (lf 8523620417)) (node (node (lf 8117414157133615939724) (lf 123157785346106) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723839311931) (lf 123709890977949) (lf 3326247)) (node (node (lf 29140078338083) (lf 138553766936676) (lf 29140078338083) (lf 29140078338083)) (lf 140200551833759) (lf 13208400242012188368966) (lf 3424599))) (node (node (node (lf 1140957193) (lf 15033171975) (lf 1140957193) (lf 1140957193)) (lf 3288719399) (lf 13758931085) (lf 1007735)) (node (node (lf 48930482233353) (lf 105564659515436) (lf 48930482233353) (lf 48930482233353)) (lf 93696104730989123407855654) (lf 48934106505241) (lf 3285391)) (node (node (lf 12819095707) (lf 138551351017536) (lf 12819095707) (lf 12819095707)) (lf 106115557187765) (lf 69825364418591) (lf 3424565)) (node (lf 125905692565667) (lf 581699) (lf 57731273269289) (lf 3424613))))) (node (node (node (node (node (lf 872488965) (lf 3408231) (lf 872488965) (lf 872488965)) (lf 1026919682362613922) (lf 55531042054213) (lf 66527500738601)) (node (node (lf 82209907429036952849055752) (lf 983047) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449468967) (lf 663631) (lf 679987)) (node (node (lf 84628054252200188107194376) (lf 116559775957036) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015642742935) (lf 66526426865737) (lf 3449251)) (node (node (lf 1318945) (lf 983107) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 140202833862871) (lf 3408183))) (node (node (node (lf 1630343) (lf 3539315) (lf 1630343) (lf 1630343)) (lf 127004935774371) (lf 56630687899719) (lf 1958123)) (node (node (lf 29138736029715) (lf 116558433779736) (lf 29138736029715) (lf 29138736029715)) (lf 26941055115281) (lf 5839167571) (lf 8255266875)) (node (node (lf 32437539397651) (lf 117659824472116) (lf 32437539397651) (lf 32437539397651)) (lf 66524279136281) (lf 119311307448473) (lf 3260687)) (node (node (lf 123705863954585) (lf 15301640271) (lf 123705863954585) (lf 123705863954585)) (lf 9298010295745849426076) (lf 123710025113761) (lf 3178821))) (node (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (lf 1044928033423917192) (lf 114912455614661) (lf 139104127639781)) (node (node (lf 117108525703317) (lf 13892812828) (lf 117108525703317) (lf 117108525703317)) (lf 3691421747) (lf 120960776315076) (lf 17114710238)) (node (node (lf 33537319477269) (lf 126456051843126) (lf 33537319477269) (lf 33537319477269)) (lf 94905178115550791936065562) (lf 68725718605853) (lf 3391773)) (node (node (lf 2886000675) (lf 126458199326806) (lf 2886000675) (lf 2886000675)) (lf 140200686117051) (lf 1876069) (lf 3342667))) (node (node (node (lf 647215) (lf 12214919222) (lf 647215) (lf 647215)) (lf 90673421238059478307651620) (lf 128657491869900) (lf 140203773485231)) (node (node (lf 100615985504407) (lf 116559507521576) (lf 100615985504407) (lf 100615985504407)) (lf 11363464596172608667668) (lf 999917878962077846) (lf 1024065)) (node (node (lf 4228112411) (lf 139650460008506) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 123709890928797) (lf 3522857)) (node (node (lf 55528357437477) (lf 16912449656) (lf 55528357437477) (lf 55528357437477)) (lf 96716463925156082222497824) (lf 128108608413863) (lf 3359067)))) (node (node (node (node (lf 4630618117) (lf 3539303) (lf 4630618117) (lf 4630618117)) (lf 56627600613411) (lf 55530505150469) (lf 7047028777)) (node (node (lf 14026940557) (lf 17046683655) (lf 14026940557) (lf 14026940557)) (lf 12819243183) (lf 1712335) (lf 8121147479)) (node (node (lf 88520954929289) (lf 126455380754476) (lf 88520954929289) (lf 88520954929289)) (lf 12282282134) (lf 53332287234073) (lf 3522821)) (node (node (lf 18143888220177) (lf 116561655005256) (lf 18143888220177) (lf 18143888220177)) (lf 106115557138605) (lf 140202699612319) (lf 3359035))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 22541666230281) (lf 22541666230281)) (lf 127005875298467) (lf 1035941177416278150) (lf 7315742765)) (node (node (lf 46732801122323) (lf 126454038577176) (lf 46732801122323) (lf 46732801122323)) (lf 4362477609) (lf 5839151123) (lf 8389615709)) (node (node (lf 10404368998033204142098) (lf 12080578612) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638497305) (lf 6376104027) (lf 3358995)) (node (node (lf 123705863938201) (lf 16913129596) (lf 123705863938201) (lf 123705863938201)) (lf 35738356211759) (lf 8302034753247350751392) (lf 3227975))) (node (node (node (lf 9887797112474236461060) (lf 3383707) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 32438747504683) (lf 7969930299079227113608) (lf 139104127590573)) (node (node (lf 116558702772373) (lf 125354795368476) (lf 116558702772373) (lf 116558702772373)) (lf 3959873587) (lf 120960574849172) (lf 8523849849)) (node (node (lf 85837127663781805736280084) (lf 105565599039546) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104466222637210) (lf 68725718556749) (lf 3178785)) (node (node (lf 1351843) (lf 125359358771296) (lf 1351843) (lf 1351843)) (lf 140200686117039) (lf 13134568226422339960868) (lf 3391829))) (node (node (node (lf 1433745) (lf 12886007872) (lf 1433745) (lf 1433745)) (lf 130304812884133) (lf 5167947789) (lf 909421)) (node (node (lf 819742003801809030) (lf 126455112319016) (lf 819742003801809030) (lf 819742003801809030)) (lf 12617949332) (lf 48934106603593) (lf 8120967233)) (node (node (lf 6375858207) (lf 13893107776) (lf 6375858207) (lf 6375858207)) (lf 68723839311925) (lf 139103053717709) (lf 3391789)) (node (lf 55528894341157) (lf 869299194305052832) (lf 57731273498697) (lf 3211615)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3285391) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628003266595) (lf 97926681115943859833552900) (lf 128108541542600)) (node (node (lf 11879587985) (lf 94568200896536) (lf 11879587985) (lf 11879587985)) (lf 16040452267) (lf 1712209) (lf 8523800631)) (node (node (lf 720660063086346376) (lf 100067638165556) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772813353) (lf 123709622509781) (lf 3211529)) (node (node (lf 35736342700049) (lf 126457259802696) (lf 35736342700049) (lf 35736342700049)) (lf 139101174472877) (lf 1843297) (lf 3277119))) (node (node (node (lf 79791760533807327459983364) (lf 3539321) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 89464347826477860678582308) (lf 40136939708425) (lf 8389501029)) (node (node (lf 29138736029701) (lf 92369446043676) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766697) (lf 48933972254741) (lf 16980476092)) (node (node (lf 102265185861787) (lf 105565330604086) (lf 102265185861787) (lf 102265185861787)) (lf 66524816023593) (lf 14967087323) (lf 3375385)) (node (node (lf 106113677861009) (lf 123159530176596) (lf 106113677861009) (lf 106113677861009)) (lf 69823216705591) (lf 1013430876934635680) (lf 3408201))) (node (node (node (lf 94568470151309) (lf 10201653272) (lf 94568470151309) (lf 94568470151309)) (lf 10994736881380318601250) (lf 647245) (lf 1067481769849749676)) (node (node (lf 30238247673875) (lf 139648446742556) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 103367511432038939215151174) (lf 8523817057)) (node (node (lf 6936696433977169445004) (lf 13893058618) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026805) (lf 105181121531399715726917660) (lf 3211559)) (node (node (lf 1351717) (lf 139653010145376) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 15906676933) (lf 3539285))) (node (node (node (lf 1695903) (lf 14228185172) (lf 1695903) (lf 1695903)) (lf 8707709974640019669132) (lf 15906513101) (lf 909361)) (node (node (lf 1253401) (lf 98967589650476) (lf 1253401) (lf 1253401)) (lf 31339772698647) (lf 66526963769431) (lf 3195139)) (node (node (lf 12819112095) (lf 125357211287616) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 9298154428528259072156) (lf 3457327)) (node (lf 99517145063587) (lf 106115624206496) (lf 7047274537) (lf 3514795)))) (node (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (lf 88859811084653856798556166) (lf 125908377247941) (lf 13355992209000642732074)) (node (node (lf 1543675923) (lf 105563317338136) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 123709085556937) (lf 8121147481)) (node (node (lf 972865490711134344) (lf 109963242962996) (lf 972865490711134344) (lf 972865490711134344)) (lf 35737953558553) (lf 123709622509721) (lf 3244301)) (node (node (lf 87046201075363972919787536) (lf 14227767375) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 139100905971869) (lf 123710025212113) (lf 3440961))) (node (node (node (lf 110512261177481) (lf 3375485) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826477860678565896) (lf 99135754527527676485877828) (lf 68726792429645)) (node (node (lf 46731190509573) (lf 102265050841116) (lf 46731190509573) (lf 46731190509573)) (lf 864788446912544936) (lf 12544200348022960848916) (lf 2089087)) (node (node (lf 18143888236557) (lf 116560447045686) (lf 18143888236557) (lf 18143888236557)) (lf 94902964506261946789871642) (lf 1810525) (lf 3490073)) (node (node (lf 7084274890716363292816) (lf 138552693194836) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 96114251527134608856825886) (lf 1925351) (lf 3195211))) (node (node (node (lf 385041) (lf 11543085063) (lf 385041) (lf 385041)) (lf 129205167038635) (lf 12175328519692063703106) (lf 8523735143)) (node (node (lf 47832447000599) (lf 102265856147496) (lf 47832447000599) (lf 47832447000599)) (lf 11363464596172608782372) (lf 122060287959238) (lf 1024121)) (node (node (lf 8117414157133615890572) (lf 125356808634426) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 33539064504365) (lf 139103053766869) (lf 3375401)) (node (node (lf 55528357404707) (lf 139653278580836) (lf 55528357404707) (lf 55528357404707)) (lf 7084410014100092207262) (lf 13208400242012188368934) (lf 3473751))) (node (node (node (lf 2214731789) (lf 15033491552) (lf 2214731789) (lf 2214731789)) (lf 4228259887) (lf 15906611405) (lf 974931)) (node (node (lf 84626873552489231146975240) (lf 11543273516) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 93696104730989123407855638) (lf 66526426882073) (lf 3293443)) (node (node (lf 14966579355) (lf 139650862661696) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 105784551419033653416149022) (lf 3473717)) (node (lf 125906229436579) (lf 680003) (lf 8121032805) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e9e2948b228f87089418541e583ca08fa37ec45f0dfa1f0a5d2c05504f12e8e10883b305f92e860bd813a8e7f1fdc39f4b9f86be0b245244a51834e29425cec0eb061d2e6e34d821505f92e66348831b0a1a1a825cbc01b003a0c025cac7fb0b992e4e2f88215046d2e4610a85fd04752e3e50382de971b157c2674b8b81760b9a3ecc84f0fb12e261e0834e970f0dd416f4b85836e0af41fb4b8386fa0bb23cbc727102e1e5a0bcc1791703025c03c4b7d83fa00125bdc58309bd2c76073807889ef13dc42d8b1d10b62dde2e08004963b23442f68a27119d13de58e8b7709ee2dce36a88d689ef1a842758b73119613dc27f84f1119a224c4648b7b16fa15945bfc6df11a92df62d881bb0dda23025bdc6a116e6232c27b88cd0b16161427888c909f6231427f889309d6231c42d86ed0dbe230446a81bb0aca16dc35a849f0946119c03c862116f30f3c3644b73963a13ac463885b0b0e1bb436f88c111aa1b1c365829d07a201e40de85b50b62128c2b28b7296ef1b5446b868f0d22232c45e85870dda295c4604b7581d6138a5b9c8c90a0e23125b8c42d09bd1ef604b829100f11bd637a87bd08bd2dbe164835705bd2db60be813696d7129c26c4b698882021421f4b67817614241708b658d0e12f25b1c6a506812d862e88b5f943a0b7a5aec92f03d2276a5adc1ad035e25d25acc29b052209225abc8450fa320c43e84b55856e2cfa5a9c697076e0bfa5a8c1bb07f12d3e12e834c969b1bac4754b4b8dda23825a4c6ef11d52d1612d8b44968f033c17747bf8f7e117a5a2c3d306991d2631586b48e1b1c343a44b4386ae2bc25a0c5870d952cfe0fa8240967b04c41a84b3b84ba0d4259cc0c716192b56377894287870f0c56a4b0982e60d3c1a8817716112cde1588078966b15c4599c38d0d710f5e1eb834c9663149c0638118965f15b435c4b2d8ada2cae1cf86b896531b8446a4b2795f6108a592c6e913cd2c8e24f85b6964315c458fc3990d712c7637588cc96371b644f44b1987e62c5e1e783d100f12c5612481cb04952c4e52a84bc96230e341a74b0f86d60dbc4894b0d8ae2132a585c5c308cd2c2614a8078960f07e41234b05872e1ae2581c5ff0be623b42dc88ee960311e42114a8f83f62a3a3a3c8430e8d2bfe315853f0d692bf61ee830c95f711ec23c86b495f308045474af7827a03423d8c8170f612bd62de85c10c2d2bce384883295e30eac1f34aef885a1392576c83314362b7a518ca310bc12bae37889d295d31b5445a4ae78dbe22ca423c81f108d2b96375897495c7296c1714ae1858e0c6c1714adf8bda174256ec3cd0d912b6e112800495b30b8c56bca1d0ba12b561e2807895a71ffc40f87d295a31b944f34ac584522b12567c22506112b361478acb82ee01e2564c86f144d2b1e112830e958b0f241844ac381a2045a560c7090efd1d2e388874a957f1bac43f4773903e1dca504ca090ff52af615a80789577210c3fd4209849609240e58208957307dc1764ab7878e0d3a55ac37906ca2592559c39305d92ac6229845108e6108a557c64f15492ab60dd8118955713c4554c4a709792a9e2c384e2954b0e5c35b4a9f86ee154c358476f90861dba3beca9f0ef92a8e43789fe954322240024a9f90621dc254ec53f098d2a5632786b685bb0db454a82dd153728143ce4a9990c2001254bc1f500092a561b683e68ed320ec3b44a93897a2a46509882c951f0e741764a8d8c9e1af2545c52713792a2643b89a100f12a1e43780048ffb20c43fe4a8590d60012541c3930d71134606484d0950314a40dd811e94ff06ec2db4a7d939e277c4e285870d8d29863238a60945b0eac5164a7b94521d7a53cc17f027129de23c842094eb072c00247858f0a213c39b4a7380d2117c391883b0f7d29c6185830f030203c2537c5710d7129b62b284ca901320c44044a6b819229a61c982ee8f1b1c443c64a6782460d0a426c84f109920be418882e94cb28bc4154a63826a14f23c4c8310f111f7641887dc94c319342334a5f89fe264252ec2e114b71c443c14a5982061dee3bd88430e71295e1e686ca94ab1f543c04a5389e22642528c1b900f120864108688949f01a401c872110721c52526c69b0bbd292e10585de8e57014413c470380d21c0c3954a4983c60b7a523c375148b07bc16f4a43835206f403c4a418f061a843888836947f028c1774a3d83d20b7a51dc2c90d620b8438388448fab1c343ea4a3985920b82420c843108128de514882a946b04dc29e4a338d36079c10a85cd0bbe28c63fc8a2f909e2012516c69b063a0a9410a83e705fa28ae3cd8a29909e1e12513c5bd000928960a8814f0096049c0928a23800201a437b883b0e451bee00086f98df61be2510c2df143f173450ec77f1437207c3ff4a19858e0b823d1c7110f45285e2af856f08cd28561e683d50745284e42187ce942301b403783de941f000422f86f910521f02506c5650d69282e1c986b68e0f1c1c3be470180021c0c3804a09908620b2389c71301ca1e1417f4a07905a2816421877a940706cc0d1807894030e540da83f493ff07dc00249fd839a00124fdc2150bbd198610d86610bbd27e626c868705fd27de4fb84f70a1a26424fbc9c309f6264a4fac4f70a2222a24f9c9b509ee26da4f8c41d098d27be2ff85f313b127b618a8321125d) (ReplayFast.packedGroup 6 0x1e9641d87be8def20ec37b470f90721c3a050c7a50141005e3d280168ecf1e943b347758f4a1dd23a6c8310e991cd642187348e5b210c396472190861c823c8c8430f211c963fb87248dff1fdc37f47bb8fee1f823dcc7f70f750a2640f82888eef207c40e4755903e202a3a9c81f0f711cce42787328e63213c39841c9909e0722394c84f0e511aae41e86aa8d13209c344474d904a1a2239ac8230d11187e409861e8e67204430f45358fd214d2398c7e70a691cbe3f5853488bf1f1422f42898eee0a220e4c75303911cb63aa81c882e31d340b840a18e6a0282394c72f01411c9639980a08e431cc405040878e5a021a034c72900d11c3e39080688e171c9403440178e1e005a37fc70b002d000637f8000944b0d945124c4d89263132606c02318bd2f7618c8c0c9613006c5ee4a9189e22a4203bc077161128b61ac8a2c946717c45194a4f8032293a647c4f3197d2fa62858be8890715cc2414b43862a2d0a330c69b0cc12d4e2f685cc8f7b0b3c5a94221803a088210ec01d0439087e00e821e882b0fec20a4663891a198a2bfc48b0afd16062458580882f0fec20b441387f6104a01cc019007100de00c8036806b006401a442b803e10aa214c01f08511276243849c894b12543de4179892605e2022c0210089010e0108042891f123c25240f1804603c207ac02301e903be01180ee81e7008c079466d892a19b24f9cc8f13e519ae24a866a8b2b124c2ca45938926164a60ec2971839044e0108112998b128c03c4cc3879a0fda660c5870b6132fe25380df09b11c9e39380688def1bdc0004cbd9066286c2ea4cbb86861de43c7c84f0f1d2b3604b8acc997316143654cb78c221a8265ac0d304160c02259c4b31043213c4104cb390de073c00247438ca2192423346f9825e000437c8742958313c428588a881db03b418647cf8a6e1b2a3c1c837105a1e9442187830f9e2b041704ac3804600845614805909e20142ee4cb186660cc444a4caf81d61382656c023004a0c22655c041024132a631086c6952f2a5c1394ca78c421b22652c6050d41328e367891499430f1c1a64c9f896a12e23a7c74f00d13276283850313251d3e39088390e9d326e1e38b40993319943644c978926123c2da4c95804600845404c3d90d630f44ad48178cbe177a273c42d09cd1e5e48785b912190efe1df879700d11c9e40b8726992707a44864c91858e2e6a647c50309e2270a646c539069d322e34786911281322618d83331135321e1bf83c707e932160c383f48aef04f42bb4c3d8a3a30f2641c2c706361a4430381e9171d320658b807905660fd263fc25f069931f6370897498f7287c1714c7985c61d9411b44b5896a174263bc4a7097531d6051811a98e716e44a34c71910a0012637c331149131b601f8c5d061531ae310846698d317cc305899698cf060403c4c658a6e137a5d8c68b1761318e06984d898c316e44bb447988f211d42264c5f87e60fe40c08abc98bb0f2c1e48078987b161c61e85b498b70c6c19888dc98b32f9c5104c5783de078c4764c55858e2922629c58709bd31463488946989f313c30885f911dd313e47185fb132d31362d0858b07ee312e15e8abc9893147c6214c4787b60f7403c4c45894616d2621c58716e93106075811e987b128c61e4c3f8076027261ecb170d9530ee1ee8c2e983f1a3460f4c39894e136a61bc023000929d6186830b004629d261ac5b9128930ce2dc89d098630c2c1148079185f039c1864c2d845a0c42615c9d10b72273a614c0eb184f08b41874c258d0219fc6024c2381a6138a610c5b9138d307e2dc8978983b18a41304c1b83ea09741384c19807e092260bc0510356057a379c8390de600023d4c8290f51305636583a905f9304e18d89369823037c0814c0f81a6136a38cc8290e31303616380b317fd302e4f2869b1299302615b83f0822702440898042980f28bc3af4c0585c2295425d4c0386de25fa600c0b317ed1f1e3e3845e97ff0b843bd80fe97fb07a4301823e97f717c45c98bf9978217325fbc1070ef60b825fac2c906ae0b825f9c2c706012fc647a86070bf6277c2dc89e497df0d841704bed8abe14f2565c30f061a0a645654beb84520c2a5f4c3330176041a5f3c6850d621ffc2e64be5894e13bc20384bd15a6172a5f1c54b097528ae18f83ab059e0f9c5158bb497c31a0c25d4bdf858e2e1a5eec0db01ae288a5edc1e917b30b1c1714a3986c628e25ebc20b061d2f5619582e697a7101c2e54bd185c62b0634384ba8ecb2b043b24b578d622d5c25d4a71844a29c25dac0df0d3a0bfa1a5c1310695211e15d82b300f11ffe42387fe8e83143c5da473b90621cea388c7110e811c8e3918068979f1dec0834bcd884e17725e5c0c905dd2f2650e82e4971f2e3c350417f82fe04ea579caf30ec91c263848764974b194c5d24bc7845a0c2a5cac63b0e0b1c145ca4bc594121732548c68f094e1a8454884ba97870ea41f9476390621d8a3fdc7fb0e0a20b4350867f0ba22b4c25e47c18f82117a3fdc7fb0ba12f0655d8760977f03ac27245998b3204025dec4070c0217525dcc63b0b9914062808bb89777101c5544bb9880e13025dbc0eb06192ed60c98033020d2ece1cb86ba97631a344f24baf817612f25d6c68d0a0e2eae2fc86a089070e640d686bb0906057a5d4c10f0481)) (q (ReplayFast.packedGroup 6 0x37fe20285ca9bfb157c2654dfb884a17726fcc39d0d6d37de40287f88e8302cc3a04d0d83d234326fac2c70176166466e4df386aa363a6f8c7010f5528f61638a3c9bdf157c35c4ded9576331a6f5c6571bd311fc35c4de79b1e365a6f2c3cf0cd9363e29f86b8957b378c6c78c5d03422af41f84de38362378615e83f89bbf0e4c51f4ddb894e12ec6ed84d69bbb12ec6edca130fb537662c286cb0d8e0a743364dd78176216a6eac5cb15a612e26e9c76519dd37460f782e69b9f10042634dcd8c96119a6e5c6230cad3726401876719dd346605d8d18942f1adc35c864b142d371e26c87370201285e4ab8a169b8b1e7c1f34dc38c421ad26e0c6270d9129de53b84ca9b7f2bec2104dbd92ae29826ddca2f0bc136e652a82e0852719fc25384ab0bc21bdc3d6842883a30a4c0e84db583e60b8a3e9c00b001a36d2130cb4f0fed07460e882608ea7101c2848699084e2f9455487cd0fa628bc3a985dd0ce319c421f4b67940a284c5b34db7830603c268cc32f1a3136d658982e29a3307a468c4db382ea03ba6d8c0c7099536be3aa878a9b5b10842634da381d6368c5404cc58b6216dc2c58cc49b5715642c285b09b5300ac058810697df02cc5f74b1d98ba0c2c18682311639369e3198cc69b4b12b42578a0e81bb037406c8a229b4706ec01e8c5d07ed36860f382a90c762fea6cfc52518a5367633386c89b3719046634d83871e360a6ccc8bb072a23da554c4f31551365e2798c769b2b04940c4814e9b27162c6404d9185760fe26c7cc5d07e52f8e2828be29b1b0ed41d9870a9b1721143e884b89b13264c21689c29b0f16e42de8c708e570aec3954d85895612f26c1c3f307f20aec58b4287850e0a0411b4ba3859e2e8a6acc2cf01b635626b2c5871ac9360655d8d7f882207ac2e8435d86ba0d8c48d4d7d859e2e6a6bdcd75139d35e64b785c3150d35de2de87be9aeb16f44054d738a26263a6b8c391071e22e26b7c5b9176107fe0ff8a988fdb0ffc1fd84b8882b1fb420a4d6d83ae17326b5cd131a6629ca6b4c9a7130a22045394d67879a2d026b2c51d0b61079601581e49ac70bf466582fe9ac3065c3854d5f8b0e16ca6aec4290bc1356e01581eb047d35661da82fe9aaf0f341854d558c7218b42e487c70e0212ac05484bc935f26bc23349a19342119a153c2a7047d354e017818f020d35463478b6a9a9f034c1864d4d859233726a5c691122d352615482af11f90ef61de83bb0e45351e315864f12be35160f485cc9a87076c2e64d41805e065c0834d3f827a033a69ec46d0aad34ee16788209a7300cc11d4d3787260e7c460479580021e523f6c02b002a08fa236c4bb08da12f22abc6fd0fda155a69ac6f70ead1cc625481290a8a14bc3984d3387fe0fec25e452f895214bc25d4bf581762fd20cec74f033934c61ff88209a5b349469685d09a5f12ac4104d2d881a1e92695c6390f8134a61cb8d1697832f0411c4d2793ba16f43fb4d258c5a17322a0c4a90a8212ea691c603198d34860e78aa099d72a842f88cea9a3f17045504d1d8c8e1af268dc5bd154134662e888031002296c3ea82e30d0e2eba06ac1e3065e2e2c3bf87730f02338c1358267009a012c06a46f584d6099c02782530dea1c7268bc3f907e60f2c42347258c062ee206ac0bb0592094412782530f821f1c37d87030956049c06a87249a2b10543d4871e92df25bc2334c9383c6324a689c01b0032040a688c3a11519343e3aa877e9a1b17c42e64d0b95761eda684c7d314361742683c8030ba1248e49184669a0b18843364d0386160c3c0c080f0833306640c888cc927b24f423347378fb21cda5cac1e71729340628280b50a9a12ea67fcabb0ba133f61aa86bc88a3114420085d099f71d242e64cf98e161ebc1fe4273811e09ca2ccc0df094e14143bc87810fb21cfc3ea88110b3212ea67bc60919eb101c2e84cf38b72276a678cb05122133be019860f047d33b62dc89e099d717044f04ce98646041c080802f1611339e30185cc839309440e44ce5805608ea394c4ab01ae1ca2671c2a7009209aa670c3550d71337e25584ba99bb02ec1704cdb8c762ef266cc5b913b9335e0fd82ec99ab1d4c39e47f58b821fd2669c0d30f793346000876d04a9333e5478aa0999708446654ccd849e288a665c20d1611332632f8a338c7628ca663c1e70b9932fe0f38bfa991f079c5dc4c5f80da0b0261ec1e7047d30be34b82fc94bf273c30388ea945b05ec07a49f58b0a14f243bc3c106fe0fbc617884690e71fd427f87e690bb27d44e184ff1155216e163882305c2213e5028786908722d4289899c907b20f452f88a2907b13ec28988a8907720ec4558513132520ee288850d114520e616582cd0df520c623f847b099d20a61ea834c86970dfc15982bb07860d2c03c48278242045c28d80f4904b22dc0f488ce90470b1c17f481f858e0bf240ec957187901de038807690270b3c51648118d3a323a405c87f00091fde44680048feb215c00247eb90ce00123f4c87700091f9e43d80048fc3216c00247c5910600123dfc89100091e6642e8004892321cc2334431804e0012217c491086110ae248842e87fb12241fe4429891210a21fec3fd085510a61fe84288ebb1e643ae445f8fea117a034c7f500d100063fa80008e371fd438d475990521d623d7c8290f5d) (ReplayFast.packedGroup 6 0xfc272bc5eb0b9938563498e149cab284c6cb4e4f8bd6177a3a2c4230899092e01f824a825f1c9c3a28a73025e1a9c1a14e4b82f603c2724c0b7005a041a536c51714d9390e117830e9c77011408f45e78bce10aa716c7fd0b9938961948317126d346628486091a31386e1218093048d36f606080b3114d368e1bb836d12f9231e46384669b3f1bac5c0c6d513ad29864d58a6082e705cc5c04d9386ca0d0a6aac0050fce10c401184e89a13078c46e4495858e1a445c74493892a124c3634c6b81822a425a8ce2d0601292e0f482cd014e0b8a2e4c5c91aaa12a425e4a178d022f1240ec963103a39624abc69106360b1c1b98e4292ab082c1204953857a0ad462e80790623039c188486b81d6146c27248698c7607bc2e6481d9c96391c4a78963103a0ccc44e81bb063624d4525813d05ae171c4ab886b1a5223ec4348529142e18144a948698376255c435886907ee255462e4a1783de258c40e8333113a147c294852512b6254c4ac84071a1239024aac03b024203442b285b7094612846d6486992ae21ac15e82b518ba01e40738e54903b292c723894f12c6255c43588691c96367c4aa86a116a20af415a8a4300f21b544b3881d142e2c5c2c585690ab631ac3664b519c8e253c7258d9f10d2258c4aa86a109d6292c4ab886b1b2622740dd895116a20fdc47d8355075207bc6de89590182141c278895312b601046d1811f126a034c42d4dbd89d6393a6c9ce47129e392c6cf886912c6255435084eb0a1625642b28e57160a3894727481d92c6259c50689590a0e13c440e8952942f21ac4ab8a4309d6258c6628cc112a613ec4ad49558bfe258a434ce4b12c617fc723894f106e296c4b18955113a02cc434850b12b2159472b8b051c4a0b9a4aace47129e20b455d883714b6292c4a888fb06e607bc17380c10b9a25643158a0c92a30e5c15b8b5090d3391c4a7882d142602cc6c981ef03c207cc47d8397142e2564582895710d225444aa853f0ad2156c25d84c108ce12ac254840d1c35364e4168abb142620dc52d82e705c60d5472b868712b2173425d8d478c563922525ce47129e258c46f8607066207a4525889d016638ec4b28d9312ba367c6de86a1106e20b452d8a1315760b9c171835506e6395c34388fb12b2351c25d8e498a7e1aea6dec96311be181c19881e9149622746c9895d1c762594275850b1c9225626cfc9630d1e1a44345895b126a359c4b34d938dd6258a525c96311be364c4a98d9f12b207a419886071c8e253c52589611cb6259c73089351c76259472b8c8309d613ec286895b12ba06ec6de4e61879a258c4ab886b163a0c2c18681b7041603ac1fb895b05421a3c27d8e5f846e397657986a09cb71b544b14a4b92c6237c6c989531b3e25640f483310c0e292c4b386d70d9e25744b285251c93395c7274d9f83d20cc430380c11723101c28387fa9497364c43585db0856258c346895303d20cc43038e47129e292c4ae8d9f105620dc4168a2f0ece2aec7248adf12b62e4421389350bba196c56e4a4b92c61a346c9895303d20cc43038e47129e1434350882b106e20b4517876715762b7c5c88a4b1269364e4b18d931cb31bac4ae4e5786aa0dcc50b88fa8f4f1bcc3d384129b2714a4723894f0376258c198860712ae21ac72c835506e60ddc47d8965142e25640608e570b6e16c42518d930daa259a72bca1712b206ec4b1853f1522395a72cce5912c238ec4b285291c8e253c0dd81e912c6181c36a89671cb61dfc50d8e5d0b992de63348b789cbb258c19886071c8e253c315863b141a23ec4ac839701821aec29f8a911039396e0dd81e912c60cc44ab886b05ce28f40518935163a330c04981209cb338ec4b2852903d2258c19886071cb2393c4ac4e5992c61a34723894f037607a4198860701820b9c502882d0d4213c472bc6d5103a259a629c42d18a539565678a849ca7039c08f4e51824205d408e4e4f8aca393626584c70146100456b82e69c9738ec4b247598eb21c2a724c51f18a5367e4b1868d0d422eb427d89591b3e256a723c6ed12c539160f086fa9c8707bc5c74e418182101c55545d583d217520d0c1b1034201e271fc51909bd38f60d683f89c430f341f983f11c4212926f2c5370f9e37943634e3b8dbe258a5e2cbc50d4138e65a98e3794121a8271ac427175a299653285e29c672aec6cd4e318d061ac2717c20b048d296615e82b5162e0fcc0bc86ca8fdf13cc06f82c70176296466e45818fde1602511c211041a288a716c23502052f5634d80df09fa109c5ea84db0d0e0c046d785e097ab1a6c5ea87de9c572aec2e54e29820602e605480b90ded389e06384c89c4b07bc47d4d0b8b96342c21f4e23942612e25c8c69b042a2e4421b85e097ab1d542f04bcf865602cc0c88bcf17a92fe631b81e917f22ff26a2c6371a8938860ba830c9a33101c68c4a4b879a2b74185865b1495387e30181e9046d387658982e69c37186c507426384e218941314e198c06351270bc5eb0d261c7270ac5eb102d2f3634a865f1799384e05184ca9c23034c0c3811e9c1f03241784e0d8802172a705c5f113f536f62b285b1098e160c35a8afb1b7a1082703c4e51c0e137a704c6530d79381e0c180ee8e3b197c2ee470f8e1e1c740274e05894e135a701c43f0bba28bc3da4d2b8c5a34aa700c0d3023d))) (q (q (ReplayFast.packedGroup 6 0x109c4024ebf884e3afa78ac4eb097133fe67f882c9e270c9c5da4f1186e628623d9c7010f653c3e05380b70e013c360208a769e17037c5fa4043808609024d9c42709ad26ae5118300892726ac24986d513653c260f48ee29e0f04f409c47598eb20882782c39f14dd3c0e38c80369803064c6004f0183c60b9a746c56d1d193bde01b87190e150bee10a82fa985f0b3c6174ee787061ada67ec2e70a7e33f213ec27d04752d1e1c98b469dcb03141774ee187820fca65ec507080e32f43504ed381462f92730c31717f538960f48317047528c62138a311d2d328618b8c90813f027c1804c559dc21dfa515c19114552d3e15281e304cd2cee18b8c54966f07a45af8d0c96170dac16383150cd73a240f78b5e86970c2c4a542778702378c1e18e8484e30b1c18a82de84bb170402a41fd82d604020d8c9b9017622b202ac38904ba06c44148b0b08c609b43358ed3078201520d8cb0b08c60e24001825d03fa0d2c650866b00aa0f0c0d883f880ab09741c4805500060d2c13881cb1cc107f658583890006097402a8ee516762b340fe81f5166e09dc0988ef683fb09b40fe86e711c12cee12e8ee68e87085463c41fd8712335c1c48b3b04ba01540fe826d169e0ea43738e250e852c2e59d8b0a860727640f4892c85f70c0c34082fa9dff38ac3b04efd943e28f277dc22f06153be662d831712913bae20885d28ef71dec0804e259c4a246c18e89169da71b9c368897e84db0e2412e805504da3b9a59ecabb1a1909b61c480031676097402a81fd1dd637341a5826d1da62cf277bc47f02b93b4e4be82a113ba0e2476982ed12613b4e12e81e9065217044f18ed310520d344a583a914f53bd605d88b094f72e4c53d8c909dd7097402a83891dd51f263e4849c967b23cc59e8b369de70cdc198891a98370dbc49b4b378006306c15c8b369de31b7c4794eef8dbe2772776c9db0c6e279a767c9e917371b444f3474392f2246c4bb893717363b3a0fec1fd0e8609da775c1cf04ed3ba61638bb49dcf073c1384055967601526e6c6531b99015602a8b0a9cef39dc30185f713b139de47685eb11dd2e6e1638e7717353b961c48b4e8c1f180c30789949bd337a435b4c2f876e30ba59dc389026a2cea771ca1705c5172605d8db50b920b8a66fc0bb097502a60548cde9db73b6c1764ee194362d4a76fc60517a52b8e57188369ce30b247384edd805e04125e8ca1317a13b6e0e787ea9db304d41a74ed78c4a0d3276ac5610d71319e01083f907e60a3c0498c669c6f38dc663474f8b0e147c2d8419b8e9e066a769c6db13d51e163c282fe9b8b1d8c6e24ed183220d6c1f34c3d8c1230f273bc78d100537d62a680c1094e13b46024dd78abe1ad21ffc03b022d0a4e1ff829297f3180c5fc4bf58632375a5f7c3191be928f618b8a3c8e530ccc5f7465986562fd232ac0a90e510b1632a84630cb10afe15f806f058903561b980d496a30c8c5a84d638646358a685c5f51a15379669b8e76880b0fec2024cc588ca37924fcc69d13f1288e00e8a2293f71a6c4fd40dd803603723e9c0c30fa5325e64b8cc48e631aa43984ec3862a3b0a402c69910093b3e2fb8d448f4f0fec3d34bcf86da2f3a130c38904c136961ff8da48ea717d43a94acb9cda2b2a525c32f149529c60018a70892b0c6c24a4bcd8bd62f323f7c3190fdd2f6e18b8bda97df0b245f74d41866a350274cc2d303911ca616887289d2f17bc5e9472b872a1caa6a8c4f11aa127d62ac89f480ef01b403b4d999d323a5a6b8cd711b31241648284669d9b26ac23345e7804a179a217c027085d10ae013842a9d970abc11b4689976a1e343444ec98a6e1652763c76505bd388e41087f88f6f388c3db4cd5888633540824ec59ca203d2761c3570756216a760c64b0d6d3afe24d85f5087d1ffe3ff86b09d7b07ec3df4ebb870e1ae275cc06d00763ade07a811e9d6b26cc2334eb38e220402758cab90f7d3abe239848e9d5b17bc2e64eab8742192c35d4ea98f862a82753c1f91541092e15e824a9d4b193c13c4ea39a3e2782750c40709793a7e1a6825d15413a763158e0c87df0fbc15e82b51d253a6e1128aa087df08b430983ee9d1718dc31d8e8b12613a6619d832f125d3a5e478833311b53a5632386b689cb008c01384e48b9307842e44e9398ba03b403c4e9183f231c2747c3c106150f4e11483d306153a361c686bc9d170e5c47b4e8983de18ec72b4abd87322af2604c39718113a1e743831906662522743c92f064e245a742c3f107e60ad40d04e839d02245c19188da9d030c6419788dc9cff17bc2f0473384a61cca73ece6d00091016202840b141d39ee187818106151cb6167869b043209440ef85e10e5a201a30fc65d04a6187a73cc4a70aa602d45ab4e7786aa246c46082e503de0e8447e4e7595b60c3a6dbc30d1b6e1b2a739c7bb10012f2631d81ef1792395a738c37503de0b92737c55d0a79342e2038bd30ff2342c51786750bb929de53b84cc9cdb008c012830e9c37090c70d82c29cd708a41ed830a9cb7189c3364c6d98da24c41af891298db0d8c1b388f695b7009456d43ef9cb631b20bdc3c107020c34185822907de0af403c817b171139a655182ec9ccf0bb4732c1f71531398e1c3834e87df0e040d083ee98db31b41244e6187de0a7c0d04e5b804200941244e598782) (ReplayFast.packedGroup 6 0x2f8c6808cdf1e5e279a2a5c50501763c944f4867f0d0230044f3854b180a0d541ba891106c6258c1e38e9e9803174c612853f0a9a1ae41cc88d28ba70d5435c86b7152a2984488856106e6234a287c9d3029626f42e98cbb133200cc2878ad119e629bc35b819911a6192c6008373122133ce1aa83991802234a65dc9bd02962b4428c82d70d023dec79e89db16ba0b8c3bf8a1b18fb180c79685cd1eaa24422e9c9c90ba62b444e945d39e4a27a40a5869d12921a644f0868115ba19940cc8355072e2444524877f14363cb467941998d7237a42af8ecc8297052c5a5814b0d1a06647b785d312f231f44b88f310d1e25cc2c3868d16e225e263ec68f12e603dc16b81530dbe25f25b8c51d16e1307e347868d138e1f9e2e087e682a7161c28b856514da1ae42d881530199174e376814a85bb1474629414b92f6052c12fc6e713cd052e4bd88f103323dbc16b814b13b62d7412f89bd0176174c27989c916820ea416e4bcf8ad2156c76642dd8d020b8c383879f0efe1c241578bfd01fa0b741f388d30ada33822e9c8f112f6066416b814b16ba1a044ed825f137a02ec171877f143619fc3c087d519be14fc67d425f8d02159478c8a0d05be18ac3bf8a1b0b9a174c30484011332148c263414b83323dbc4bd88f10d02097c54689bd19ba1c1c3cf814b09d613cc28489c90b0e2d0436383a9053a2c944f0869b12920f544b182af0cda3b4432388d30ada1ad2592c99918a627220a5c68104be2a344de8cdd0e0e1e7c3bf87730f021f5439f80bb130e26a433f8c250a7e1ae435a8d41175e11b43158a610c9e0abc2968cb912220ea40f1826b07ce003c0a588d30dea0e344b14a8d8cfa1a042b28a0d0d7229843278cb90b0a2fb448883a902460d245248cbb12c506667b8819910531bb44ba41999ee20664288882912e22384546897d1ed2368c1b183751e96253a546c0bb0a2219fc3408c1f12ee07a430382e30f021dfc3ea8a1b1eb2337a414c6ef1ee1097e1aa836d06d60d5c54688d31222258c2b985611d9a097c41485bf12921a6c4f0469f91e21a3447785c10f3106660cc869f164a31f44be4b258d3e066437787498dc62752272c5c109ca001234fc19912f62c944e941999e6e06647be8d110d3e1ab425882d70d0225ec4e9899913c2276c5ae80330a1e2f3c78e8f190e9134467be81990962344434fc68d0d3d3446356897b13a626644f08f790066143c2fe8c011d8e234c78e8d1112213df60cc80f71efa20ec2dc8f7f139e25d44c98a5f03d200cc5e788cd14de3d3c1aa8ec712153dfe0cc86eb1efb0b5c4bd89d3133200cc28785b913b62d743048bcf11a63c647a78ec712213de6356836d1e3a2a320ccc1991e6f23845a488f083333dc434681990d3f25e437789d083333dc47b78f790a3203dc16b8681085a2bbc26f80d30b1a3df43068f370dde273c0f48ad90ae2066446680b305c61e0439f869f02013cde4bb81e915b215bc79b4f7d8a32107479984cd0ae203327bdcf330ade157c2dd8ecc9ef33dc47bbc68f1eeb25cc7b9c6ef13853dc6575897a9edf3c944bf8f251edb1bb44f44f3f8cfe1a044ee89bf1e7e266a7b5ca03192d3da64be89710176152c6124c018d0230027b3c6e511e5388656e8e6d1c413d9652a8f169ec726dc2b688c89ec3275c2b688d69e973d2c47e426187aa0982630c96b1e2e31827afc56108cd1d263a48b3699f7180c67d4ec783c60a947634f5d93c61a6c4a54f5b8c8e19342334f178a123c5a7acc53f19f53d5e4ea8aa512153d563158aa49ea7157c6df4f518d361a644a04f4f874229ba649cc5719262362249c5bb1d69097612e87be84ef124c13b425d8926097202ac49300a9319e2498c6687df124c1f74c4b8926312a6e6c4931b9909b6249826c82e7124c0b949538926254a742c4931d092af62498abc82f7124c0bd4e9389263a4a52cc49314b1068624981a09a2f124c68b4d838926360a58ec493163934a62498d28908f124c42344678926119a43bc49310ed31762498c5c959b124c5664c478926311a640c49319012c5e2498b16981b124c6064c31892630c2565c493159529462498a509487124c5214b1989262c621e1c493078501e624980789407124c5014f4d892609740024f4b892609745434c1b9836252a7a4c9370d3625e27a3c6f1119914e62e087be8277055c0af853902753d1646e8945127e3d0e05d8c7a961f2c3c4be837511f9368e6d188d506de2302601cc0313d53cfe2848f3f19b93d061af8f2b9e562442531c96306aa0dac1b6891111a615b435e864b0ca63b342c18a629e7f295478b4f3d814602cc58688d29e77157c2b78ecc9b7f36fc2634f398cfe142466f47eb8b821faa794c37706c6234c794896295b31a042638ad9099530de2588c369e6f16fc4b74ad98146100456c4f35921217345d9c62b17653cce28c89f098f71a040f486030c6e31ea798c96b1a323182797c8d30a7e2c7a796c63b1a453cae35c85690ab63b047664f29892609745504a5d81662972793c5c110153c96349868b1d453c8e3498cec951b0d541b58a8d12213c862df8ecc9d8f1a04763823e986f27844e489bd186e266278fc9c50c9e242278ec9bd11a615c44f34f1b8ae2157c2b788c6986f170428c8c3715dd3c661aa836f06da279c53788d29e2f101c5d748058bea)) (q (ReplayFast.packedGroup 6 0x266428e84a30b6a16b40c38a030a7e15a42ad83e711a612fc766827b1b2a04a4206861b14e53186373897a98a313944f0869b1292143c7928c0318a6161c3638b4107b616ec3364b718dbe252a272c54b0a1e19fc3408c5115ca33c434784e51a0225c44b98cdd0b0e1e045b887d518c134062878d010b0e2dc42dc86e31e7d34462858d7289cb33c4628850f1a221a3c27289729a23340428784e58a2e1392680c68f0dc6272a67dc0a3099133c66288ced84be25ea66fc6651d9931462a5850f0cfe1a045728d1f18a2306c2c38b7118fa33743c087d50dda318263ec6ed12e1306e3478c1a98a31a3c28780f705ae054c60dc6ed12e52c963258ecc95cb3c9429c454b8a1e152c5728f4906de3d74592868d18a12b96792854b1806314c2878ae50d1a25e41ab8c7d12c1300e5d889e88a97152c6018c1b0d2225ec1b789e69807152c1aa850f164a1a4449b836d165e22f2592c35512f60db459788d28a97143c0a58f2501ee2c946018ae50a960d7463ec3d516810d7616b8c7d06ba0dbc4a74c7d98fa25f22a5c68f12e60dbc2a54ae592f60dbc5724b2586aa143c0a58f2501ee1ab429c8ae50a962d041ea8b2f164a33561b68357117d2b96572897a8a1f143c3468cd51e4e274266ac6eb0a1d31f61ab8964964b253c1b088c08a971a3c2a5897295cb0db41b5835711a624444b1826d154105ee2b085731d9900960bd80251d1d143e2878ae5164a052c4f0869b129231ee1e68ea898a7314c346868f138d314e4e4869913c12c9668f869115ca143c3f58b2502952ece5928c8a975f052c5c3c9c90d3a2524592c22d1aad2c8e2dd8cf295cb2c8c5728f708a971a3c3468c8b138e272c116854a96471bb47b84b118ade119a523c3d506251a7e30585ff1329194620c84668a970db41ab88cb12b60f542a58b108ba708a403c454b9c960c4a287cf2513d214e45d8441b8ade06662af8eb482971a7c0a5850f0332106c2e986510dbe14fc35682d70cfa1a044ed8b5d0a960f1c4b1836305be1c1c4228eed0d6119460a5850f0ba6106c0cc8651079a0f3c52386911916219c2c38a430b62145c7a24a4793b622244a48a430d3a27246608d650a2e266468c89bc8ca3066436f850f0ba6052c20d819905ae276c5ae854b8a962d044e4454b99721a6434e89e1129231ec05988d3036a152c76686510176266456c89bc8ca3182432888031a8919463408a5b148e0b7c79489108ba7106c0cc850f02963c944ef86510ba6159c46b80b318f51946792841b13be06647a189c08ba73c944f4868f139a181c5d880f70a2e174c328858316f6138c212842d01a6267442180330b6216b40c3849719a9194679289e90d1e273428b8eb518f6028c05984c911ae11cc0da85b68ba73c944f485bf1761106e0cc86df0296143c2e9841b033114ae2758c048837222459180bb0cfe19f4340841b07520f341e383cf162e25244b18a430d361a741b18a3913c227243bc87810b0e1e3c3ea86c706861994091852b0a7e301479c84eb18a62662295c5871abe128429e8ecc8837222459180bb0962171c07b867f0d022d0465c86cb0d9227242c5869909e6278452e8b790cca234c52180791d9a15ac03d8053094211a42db852b0866106c242862b0ca224441ba81e3170e0aa43c0877f0faa1dcc5d7826b001e34540274b2381ee26f459189c901df145c2c384e316820f341e880ee96471a646764ad98ac6148c5914a5d8cfe1a0468045d39e4a35bc4f441998a1e052c2e98ad903321a3c3488b250d2203dc16b8a5d0b0e054c5a083cd07a20f3c4a2893f10ce346452180791272128c28e85b494bb1a3c34089c519f607a4303856914ba26d405d82e30efe286c7968f3494bb1a045908a0d0d72232c31583550166173450e82e08333174c07b82d713ce276c5ae81991392054c5a089bd079a34644a489990d36147462989e083331a0434c869d13c225241e68add197219947668569033226f405d82e30efe286c7968cf083331a644f0869d12922b7433286811642066463e88d306aa29744014ad98296143c2e98f250cfe1a044f489eb13be1a3c0f48607139a2a344e080bb0a160b8c3c0877f0faa286c66f8f2d0b9a14fc5d98914951b159428b8ad88ba7174c54686910d1e2c94639c6910d1a2f8c67d8b41079a31ca67dc68f0d1a322c4e383cd15ba32e4612c66508cd2f8e2b48be2964b252c6b389ca951b35bc2e9cf2513d2279c2e98a8d137a30cc4698c2509d613cc2848b25139232ee4f08b410d360f344a44c258176174c44389871352309429f85450d6a1ae4315864f070624444b182a901a930ce1cc8b2e8a1f19fc340850f197602ec2858cfb18661b844668d018aa60ddc6024c338a1e32ec28580bb029619fc3408c331a0227544e78a5f03d20b8c3c0877f0faa286c66f8f2d0b9a14fc5d9890a99f7143c36f8d011866143c65d850b0176052c33f868113aa273c52f839903d233ea680c6eb0a1d33ee17187810efe1f5450d8cdf1a8e173265dc50f19761bac4db4cbb99761b7c2874cf3883e119a65dc50f186632ec37589d49977143c0a5868116421bac46689cf14be02cc0f482e30efe286c79685cd0c563d5a619c50f0d1a1bac6194c018ade2f8e32686b48a97199456e450f93a6143c28280bb02960b5c33f86810a962d7417187810faa) (ReplayFast.packedGroup 6 0xbc401189fe9853367c4e9426d81d62b1c136417b871a1ae435b8ed702f530863428a20980f301c2f14c1f819229da02ac90f00aa31c260dc5f11b352efe1c382ec9597047408d809115952ec60fa824105620ae403c471d8bea1c7210ec6f70eae0872500c9db0c2a280455045d3995a174c1844b8581d639d25b8c38705de0bb4086830f039639f25b4c6a5059220825b0c5bb12dd2d3e2b98eb4969b109c4624b4986d62d3a287c0210a1d2c3e2b0815a827704ec0be81568a9b15340608c7695ab20744af4a5f98c60c3a0cac6a31041062e0c581950e1529462448cf88037006c00f8c3910f1291e2af8c3690d70cb419b88da8feb07a467a47eb880e2aec5098c9f0a011d2616e82f08d0301b40bb8045022d14e60f484071c390dbe1b682e685bb07dc550414b95722a82077c14b05ba1a341b789d1176203bc4578c530d2231244a3414b85ba1a4407785390d02052c645889b0a3e1d240dd8cc10dbe2d844a5474985ba1a440a586ed126d052e0a5822d0e922e7429c86810e92161c52b82dd01de1a523a4c14b0a720b7434780ef11521d243f3c3cd170a29723a4cc1b05b9052e340814b0a720b7434780ef112a3124474468185ba1a4434087ea8ddf11045b480348da730a436546818a72052c16e80ef0da61a0437783cd01d630b45a6468185ba052c3478f7501d6309c5a488e0886307bc485426d886221aa0a5c53905ba1a3c0a5826d0d021d241e68b410eb31b7c4e547498d020b743488b708d03052c29c826d05ba1a4407786811916226c2c3851f03761b1c2da85b10cca11d42ad893c8d03052c13682dd0a7231cc198868f01de1a041e68b41115227140dd8e2103d232b4694835505be30d448446e992260e5446a426d85ba1a4407786d30dde09b437446ef8d1e1bac4e146e98dd6250a369c6eb115509b629c8c25029509866f4846682970b74077814b04c209b428f86958dda227a136c26d12ea0dbe37582dc84db1bb416e426182960b7429c868f0d1a03bc4b988a904da149429489b5132209841b78c2113890dbe16e861106621b4a130c2dd0d1e0dbc1b6836b06ae09844e5426d9eee0b720a5c2dd0a721a4434787f5029609b44b98c43126d09b60a587f505ba1a4413686950dc6252a34ac53918860b7434787e684db052c3fa853905ba1a4413685870d8e19943348aa7004603ac528874f0ab615a449e426d983e0b72130c68f1916232c484895b0ada3aac1ea8e8d1972194c233414b82960b74348826d04c2250c374894a84c309b43a487590b721fd416e8331046614e4347869506de0982136c7490eb216e43fa82dd0d222b5416e833104661a3c13686958dde297c4e781e90d2a101c6c48bbe84db03ac29c86ad05ba0dac1ab8a470dde242c4ae826d1015291e1b683310466335427b88cf104a291c41b860704161d9c7654749961e0b743778748961f1d642dc87f505ba1a445878ad50a720b74198823301d61bbc52f89cf136e07a42718e4d0b1a30de2b78b398b7e119a587c7f506da1bbc4db8b3911991bbe37782dc8eb30b743478f7286bb00743ac426186ba368c1308b0e8a730b74345853892a708b44a94c35943a3cb2614c59100f118f631e804d04d50b7607788b105ba347c62989e10d261a6c4f48949184b0f345db4c0b9df62a82531c1b7034a01e216ec2dd01de22c453189490d36278434e89c91816274c676858711121b1c332866914a22f3c3a74c0b8de225ea601c51b16711fd607787f49767046c09080e9007601e25d7c64712092e1e1c586b696c3161c363855b0ad2309259fcde9160f3d7c35c4ae59d360c3a54dc2b9167e2a82546c5711c4d298e4bd82dd14c6347c07788b101d6222437889d30b0e147c5a084e107b6311c2158a511889298e68f8c5294bb39b46238c309403089458346dd95360f9a369c1e9080e1a563408b608cfb1bc437389d4835700f40d5450f807a01e20d5c1ab0241139637388b285bb0b742728c0b0d261a5c4a344e58a721a5c3f542dd81de0b744f488b10d261a544f08c2913910b764f4897b11e20b7427286d313cd139607788b113d21a544e4851f01d61a4c4f0832905ae1a042728f2313b62d7416f877f1436143c4de8cf715de2662287c9e90d2a27243498a8d0c1230da272c35714c50b764f4897b0dba274a13dc9790297170454340ef81de0ccc16b8e871b323c944f4832b18f625ea077c50f04f6139434686910cfa03bc6298d67128d03be13d850f0cfa1394348814b0cfe1a045d9858714ae0b7449c8a0101de24fc66e87810faa3c5c61a40ef89ca052c13d867d0a1e03dc0778bb29403161c52b8a5d12960d8c1ba8377126a23e445e83c7056e280252ec58714ae0d545a083c7126a2cbc1b088bc8cfb13945728bb089cb09ec2878f2513d2139465d8c5289cb09ec2878f2513d2052c33f868109ca26f405d8b8705ba266428485b913b63c5c3eb8a5b19ba2ebc4f3867d14ba06d44694baf86aa27a45a083c71e82258a33ec36306ea258c48882b7190d139613d850f1e4a27a407b80ef175d09ee272827b0d1a152e376897884f733b462889db09ca278434d894912f6222444389871352143c7928c0318a6161c2a580f705ae19fc33e868102a62d044de83a907aa0f6c62380bb19ba258c03d87790f021c1c3c7870d0faa1e7c1a183411e2e)))) (q (q (q (ReplayFast.packedGroup 6 0x3e5616b817b07c215b473286b502ee1bb47a34f9397c63e226a0c1ef177915262a48d409acb22f44698eab140e13da0bbcb410b0e35940bb86c7053a0f7a7c2c2c7059224d27a3cf85139135965a085871aca3d1a7c8c4271a152cb65968db69e8f16cc5088477091d2cb65968f471ace0e7c59586b71bd215847c7c62308cd3e360bb83de9f171adc7c4c64708cd2cb66b38b2d17a71bb44694aff8c0a101c5e98aff0981163e2c786ca9f0f24bc75589489f0b24bc51589489f0700c40168b08991f17dc647403980f600e27c0c8030b9d3dfe1ea830a8d131a8c253868898f731ec4f14689859e1a227bec4eb09c53dee1648c04829f064405a814e941318143508a0917a505ee0bd83e58db63db21f1c5690ca61ad20bdc3e507c61bb40bd4f7983de323650b8b8e82f705ec1958c8d1eee02ec27980ef094e0ea44a48d4f8d9615e46a78dc68a0b142c2828f7193922d044e94c8d991a19f2795c6a71041398e37689d29acf1b9c37689e682f705ec19a8f5f06720ea46b341fd8092293a0eac35511a6274c1b88f2a82f707f40ea817b1b6f1bb449747cf8d921ae43e78de90d6e188423342978c520a5c336417b8dda05ec07b83a909a636da53cc81b0cf50e166f486b70c423b320bdc3a90d960ea44a483ab12c605ec53c8e6283ab1b9c49881fd09a6075407b86e707521bc41868f7113a90756373894b0dce0eac4b280df111a13cc1d486cb0af220443f18711195a23541c28f4d03a907f60fe83ab075203dc6468db712813a6625484ba991b0ea43768b4115d51cde30181e7046d07660ec820f1d3115ae46a856b13a907f61d481fd124e2d04378892883fb07f4723467d8dda27220fec6e7075207f44e58387069a1b246f486b90c52323423341fd875207f433e86e707522d044e583871bd21adc35c834d0c4a39f20fec387069a1b2c3648de90b1a18a4233401b89e6134c00d87371a2505960b281fc9eef02ec75584f31eeb037c3bd4f738ef21f644084f718d96162c0784f6f869e3da63658a798a7629e20eac6c9069a075460e4f658c5207427afc339063e25227aec2d304a22d8a7acc5c308cd3d5e06181ed05cd3d56496842d124d0dbe060836e96130bf417f821b04322c227a5c6b91d823cea796cabb1e593d2615782ab1e8b23c457c89109e8713ac28e878501be2722638c1cf18e13d0632884c69847308c08046458066191279fc4a71eca196279ec39f191519161ac86449e73191c4d04dc583d22dba3e3c2cf176919161528dc5187918d632286350f8d38ae07b8e2a9e6f3c642674f358166216a605cc0b13c13cc60608a549e5f28f44278ca09e533c640ac45e18ffa339a00fc01f003a17823aec75d10313c9e4e580eb11651e1618f878519593c961cf814a9d7b18dc75e4f0b81820db450c4e0b91e2052c4974ab995721f8200bc0b1002d32f63028cbc94631a3478540078032001a317c6991461187e317861e8a9b1a6c70544ed89da153261bc69d186d1a2634e8688802f102c00b4c63862e318a785c5f11c6d001e03e80068d0306043404a318bde28c230fc6a70c3d216e077885a971f03bc5c74351859a0d425d8c003176128ae34e8f0a86b70d6c5154e6183d23982761c0ef1d852fd60778bf4988b06e46224a51803e294276dc3911db50ffe0db83fe904703bc411481f81de207a77cc2331df13c8e1c98ab89e3311f42104f178b76231a581c60d16053b4601d8240815f02bc66cc2cd05c132b60c880b5020131ee2ff8cd89863034c61c4c0f995a30c23a4c6830e91015602a896097770bb463d88b894ab13bc50c8a551775171631185c497af129c5dd87cd084e1f646078bd69d97281450985c89d8f2f4c48f4ebd880e18042e54eab858e337274fc4ef177505f632b862502f93a3632689049b9b37344804e7f8ad2382273ec55b08cd39d62038d009ccb15b4599405580aa23426b0c18d1ac1392e3ce8e4995762f4a683c3fb0b95301e00f8019003a301c11e4017809607c401680171a0d38ae5388aa09c4f053425c4e1d8ad2156c7904db9807604825ebca2f17ae39fa622c529188915462a8840d0971368e715882c90d7366c43588f09b370ca419b892e9b130b744784799894e13c425d42018f32080473247998f3223626c2c2cf12c535ce459833913cd35be19a833711611e660fd87989acf3aa44784d478ae6351a69ec1cf10151d2669e8be0819f23c40678748800f001c3874d5f8ca625ba6a3c64d0d7935162758e489a8310342604bd1940a2f4268fc6f70e2e00e268acebd05d9097612e891486a302bc6dc83509a032b5c1384cf98eda095a67bcc390f5a0ff2678c1f5044e091266ac5bb139d33061c586b8997717b42ee47eb8a0618143f541c5838a087a589c0c308222c4c6484c9f818610446488a55098132460618db499172ae43f44351815e361209ac38d026905f61a6817d06a11ede30084070f6e10fa0bec17d027131ee0fd87e085f7308c17d4c7781d21382639c2150bf62932631c5f119221e1c5028abb17b612dc2e84b118abe2c42628c0c11431310e67984ce961f2c3c49b832512f52c3e18e833712911ece3d983fc826b04d45874c3785fa0bfc0718a22986b10442e84c2d921a101c4804aed8e32104401b49ff975a101c576420593fe010406482f1040a29da4ffc0c9023a) (ReplayFast.packedGroup 6 0x357a1fec0df094e20ac3ec84db102220dc3888a2906022ed41068215042205bc52883fd005e38a43d6479b8d22181c5208bda8f0b181c350477b859e35644d5474981de17c46fb8d0c8e8f074c543473b8f521f2a39bc2c903de0d7c16f472185aa1c82387c5110d4119ce2898ca48cb319cc5c9462988c2119432b45e595a63a7a26bc4f1094e354426b80e30f6516e6154873689f318141998513171d102e1128bb0823b3b1408e43e39cda001406581cf05e10ce619c88e10676227a19cc339066e22520bbc85d139205dc458416d82da208a1d7c1e9047d0e1670684ce86b714fc023815083fb194c59241978b1a2fb20c6c77b1431022e045825f001e26f45758f4b07163d3c1f18a0d0c963b342c28cb916da2fb20bbc4f913a5022e0bb88f11c56097c00789bd01ee022c0a98aea811705dc00789bd04be0f8457588f11cd6161c506808b155105de12f818d1222234c57582ab03220dc400789bd129226a407b8385141a159431586b902ee0e1c4978153058e02cc4e481fd13b609c40f787810efe2ffc42d873f0ee60ebc1d88197020107f62b286b9141a29844fa8349197105de00789bd0aca25241f0896302ee0d6c4e4419784d613f402581fc831b16e4478891104be3c944978d1b13b62bac0f7836b001e26f42b889a91112221c09e86bf141a1d24315896316de1e043bf87070e7e1dcc50d87770f3e0aac72b826b04ce2784129824f0bca061c0c681970e062064331840b1332148c56c8dab1ed63b341ed8c98881718042e7867b08d6102c38745e5801e26f44d48889110e04f41f383a9075a1b243658cb9193219a42c58ecd140601e4234847715b201ec38785b71a8a26622dcc25f0b722442138c1ef04e116e6575800f137a04f43568f1d12920f845378b35165605dc1aa8963125e27241d58ee90f0e28a450287910f360b3c1d5800f137a28341c289871352221c7618271016e029c0ee81ef0df6276c53085850a7a0aac09183e7067e093c6b045318c8207bc75645058dce26fa274cf7514310e164de80d301be272428b8aa6851307cc722421b8be631ea10bc6a1146e3c4a0eac4e910f5003e376825f001e085c37881d4842f097c0078355165e2baa0bdcabb1d96172a0a7cabb19cd0366077850b0c0a101c3508b671059003e376800e819f1814350882d14262aec57f400f801e1b6c4f4400f8a6204f425880f7001e0cd41958339019e24ba045c8f1045a2be473585870d8e36242f28e1a801f1bb457586ed001e359c444808b01b213ac28484f30a0a26644e48c47085a128c2c38b7b0b5a1b1c2b48cde81b3022c6b38e1d02f614c409e8191001e359c04580d913921ae435a82170d961b1c1ea866512c6053c10d83e70f3a281432c892f073a1e1210dc963016a064409e83e105423d24157892f074623c41648bf704de16e4116802913b6091479f86131331053e6b38be3029d085e6b386b5011616145308f21029f276c298800f1ace1ad4315817b0322022c1f1891105560f9c3ce879f15761cec65680d3184e348c47840d98b0e1b1c3328bcf0b0e1b1c33288891682311c1ea83dd01b228d476640d98d6a18ac2c38be307c612844ed89110b5a0aac28e83e713321e743008e488117261c4d48889110e14c40078d67016a064409e817b13c20364275850909e614144cc89c907b60f5462384a30b0e258c03d86c70b6a16b432d866d0c4218a4566808b0a7e186c35b821b07ce1e743d08747140a36540a781510cb2049c094892f073a2444026804b14e6283c12782170511086e44483e11e920abc1d18a9711e10366298800f1ace02d40c8817b070a272425387cf07aa258c06c853f1ef624bc7a4821a81b3003c3e783db1ace1ad431580d914ce2aa668286c694cf16143118ecc81b3003c44487cf188e01ec1ed83851392129c62989e1130e221c2988d67016a06440bd846317c60f8c33689db12221b1c3a982ab0af20f9c6e3879d0f3e03645098abb0e762aa46478e57020e10440ef8d1e8f9f0e144e484a718a614c400780b50322353a1c2c385001d1e162dc86568dbb01e462386690d910e165a083db0b0e396c363421b87ce39543ce400f8a62359c00786ed016a05ec4a48f47139213cc06f869d0f0a32b4167873912c6284c1c38de6801f1bb42988d671682161c363829d03220f844a486dd12c605dc1ef853f0ad2156c0b081811d9a0e1433289e10d3625242c38d671efa27841678987135202d40c8817b0f9e3014497839d1222204c15583e70f361e743cf8a290e8e284c39d82fd02a21304083821b00fa003c7c18a4e8dbb05ec533838507160e1c4888f8705561b720bbc1770d69299e2ad853d06921ae24fdc6a1105628bc4fd47cf93c21a6c2c3817b0d0e1f3c3c2842b01a63d0c27147cf82f61a1c27480d30f0914c6298833906560cd407b86e71ae624bc4788f2511a514c62988f968e930e341ea87ce8a632f4c6b28b2d0176359c597856d1cca0e8435a8e470cb20b243bc87810e0e1e3c39f87d50f3e1bb42cb86ad02f624444d4898705560f9c0c3818d032e299c4e484a709e6365c236874906820d0c129824f0a6235aa533c987135222242b685970d5a2d042c38c470d8e16c42d9862109d61284766874914ce39ba3a4c6a70d521d227cac0031aa935965968d671aca3e547cbc6ed15d5)) (q (ReplayFast.packedGroup 6 0x7bc1328c7113a2054c5b68979037622144f786d513ca17944cb824b0a7e15b4548831b0662251c4778b7b14ae2854626424b98e227440a985290daa27945b68979037622145d38ad904960f3c6ce84668e9f2cb449689d903de31c44e8815316da25e40dd8525176215942db8ce113de1b544f280cd0d6a265c23b84fb091e125404d8cc3128d114e22989bb1762054c63889d116da25e40dd85650e9e2c92229c05513b2054c63889d10a3e2cb449681ef16da25e4077863b0daa27946248a97128e265c18d8cbc80ab01544e389e10dbe278c6b286d508a51d762838cb688a7054c63889d10a3e2db44bc81bb165a24b444289e50b0e31245a085b5128e0ea458b831b10b60254700405580aa26ec1e283d3979e278a1e2c9e102a631c44e8852516da25e40dd8565141a16c4326864708ce1b542c289e480ab2784596892d09a610bc2588055132e0f1447781e318e2274419883d3173e0b9c4b0837506e6346c4f1856d11a10f4e596892d066213c40778a05105a0f4a1e2cc7113a2054c2948b6d12f206ec59680410c2a278454084530242128c36f80d1181a0e644f1405584ca2db44bc8b2d125a22144f08055078a0c6c4a38bb1157a1d7459243c5965a24b44f088af12c20b241e284ef01de0b845028b2f905a290e30586a0915f054c5b6897918e227440dd88850a962ec202ac4ef08662cb449680ef11de313c19881e3196e2a4441b853f14b60154173475d82a62db44bc8c7113a206ec596888516f6295c50a8cc3189a2cba1e2c15316da25e41aa8c7113a206ec596892d110a0fe41f98c4b056e0f14487835f12c1152e1c18af907e60af41e143038eba198a125c4651bb1054e596892d13c2358445780ef049623bc0a989bb0a160c0c1e9c60d0d410c0e4f08bb1106e296c41688af02a626ec4f0850b165a24b405d824b11de358468f830317a237cc5c54153849623bc4f08c7113a22f3c4f1856502a620dc52d854b165a24b46b08869121e2e7c521424b96a227845d883d312c2092c596892d13c222bc63889d10aca1ae41cc88d10e5228144168153965a24b44f08d6118e2274407786d513ca03340a9883d18d21a82597cc7113a2221462582b507d21b544f286b50b16341436643d38496278463889d10dbe278c2b28cd8849726ec1e98e9107a622bc4f0850b165a24b46b080ef179e278c68f86a118d22f3c4f189e107a61b544f28d65115e003c4bc850b165a24b405d8d6118e22744442861504962c5c5a089c7094e2cbc29f8c45189a30141c18a571f092cbe63889d113c21b544f28be3165d347e6b288af001e25e44f0850b165a24b405d8d61106e1e0c52d853f1a9a290e66c896090d331c44e88397083a39fc6b943d393b222bc007897913c2142c596892d017635840778bcf13c60f4c1aa89ef0d4220dc52d871110d20adc487863b1a3d21a6457800f12f22cb449680bb13c2358463889d1110a21a41fc83f105c6061c52181d717d20a64652c029048121a6596892d058e0b24652894687a72764457800f12f227842858b2d125a358407789ef0d4220dc4168a5b15760f4c43482b7121d0f4e457800f12f2358463889d1165a24b44428eab1a9a251c4b083c107a6290c1fb4d739cfa1ae26b6cf890d69359663889d106aa31146704d61915e2cb4496833313c1357e02080eb18822b145314d4f898613140904ca7878e329c35b4d45878e329a691c093022d347e0f78ee2883b0e5c7604417883a133a00ac417002600541724d1b965a24b41b9837511a22ccc4f14c418a42310266fc3f907e60aec1e1405586aa015435c89e299b30e0c35c4ccd87820d32369cb170da532b61cc8e3c994b32944b044f9859207bc27c4ca58706396202acb2d00aa24b264bc51b099531ee1648346965b2cb45a841e5855207920e0c06f00ea0702638c6eb13c1311e303870e988b15a42ad8f8a8cab049c32a4bff831e3b725fbc0db031204025e7c6df13c12cb64f08b2d07262ec636f89e2952f161c44281bb188a1d3c2da8b17198a11d454b84668bcb179466d4b8380da024c75b41c9841a07224fec9fd17052dee1fc83f30796312a5b6c6ed13c12da6593844e96a3152c4f04b2f8d6a191c6ec8466965b31c4176472b844a3b4452e4263908e01e402882630e5501561ba837706c60152592c6d513c929463bf8a1b19cd14ee2bc8a5109b90bae6b682ea88470ea441140a7814e33620e2c0410c26091a0bfc53b02fd059623e84228017037c05d82c701de1f343eb8a290fb2296c3888ee9060230e41718103020205941428b51001602045278069084e1d6c0e24aff81de2da23bec1e305520b943be826a8fff1ffc60d4af987f20fc40db83c295d71a941a18b63024a049c66647ff8c821ffa56cca43192d2aa641b80df1d652a9e27f86a0952f1b2c6ce859f192d04260848db294cf3e1416f4a359d0e037c79a40cd8a46159406684ca90bb03bc3478926819b033442e4a03943a34324fac7a111f926ae2ff8f7890bb15945068523098e10647c74819898e10647ac40cd8aca148c4f8846508c2283435c8657073a0e2c7a78397103216146d58bed019a069c09b48199eda25fa237c64304d611bc2e747cf811627a23e5c737046b1dfc50d8e88838b08d40e247b386aa0b7c17382c90166253c1c688c08f5b078c11b47a18c96) (ReplayFast.packedGroup 6 0x61c66e8781140a1cfc4168101111a034c2f9822d0611060e4f78d9f14ae060c57e417385922574099c38307820d345c480031cb20a2c0b9410f93a62754455813311d6043c4f781a51286039c57e8d9e834b043c15b890b13de06942a5895d06be0ad415e89d3136e03bc18d8c29125a1b4c1cc89f3119a3144502882d15b31a84561c5f31585043e4e989b7195a291c466895d01822b64164810f12860c6c62887790efe28145148a1b105a30a45758c0907ee242c50a86191d122eb44e78993008218545ac86c895d70c6c07783a910b60bf4069820b079e251c50a803b023e092412084eb0bd2075c5c7410f948e25741648cad119a2b644db80c113a62bac08783f7079a367a087c0ef142a2b1411480d301d6043c12089c303ae129c17287790fb213642bc8a571b3d291e1c18a4695f325e41fb4aeb93e6298c64e4ad986aa0d84523895c959b0dcc6e844b781a6170209ac411010504ce56c89d30c1a0cc445589b701de275457589d7026620dc35089f3184a26dc30683311156250c09a88cd01822f643bf8709096e273c557890b12a72b343d644b7866218344db813301de20dc35088cd01822f643bf870913e63274275880f05ae12dc30c8a150da600f40688120896f2e4c33b854c826b03bc3068331136e22ac09988370d420f841cc8b5b026a12dc74a89ce896f250c19884b70efe1c2457783a918c60baa25bc9430266200c57084b715be0baa09dcd47160d04d61cc8b3e82670cc41f08a5b0ece04d44ae82c9173e0b8c16f890b014603041aa8aad119a38844e78b5b0906250c09d84670ac2056c60b813312a504ee577894700a204ea577c3f50cda0a845c9413587c20e0c710894315c2028c06088cd16b6120c09a8ca708cd2bae36a89d295b307a46bd4acd842a361a3d6c2a90f592b0e2ff8c2a957f08b40e24abd81ce01e2005c00b1bcd2ade1b082e4955b0d541af8a9512152a5e1548c3c95130c5c6d04a85855208fa540c3c707063dba53fc0c9192d09fe2138699187239cc74b416b87e60a340ba809700f1020e10a8317058e03bc1808ca102d62e4c712827f01063bda536c2bd187d0b1613282c48007000c5bd454b8006152a531c0031abd29660018cde8da7000c36949fd800627f2131c00304c5291e0018af88dbb000c36e4a2780063d32437c00310dd21960018864942b000c5314a0d80062eca13bc00304ed0fbe00183ee93df000c6254173800605ca4f2c0031d09278e0018abc93c3000c74949d9800629620d0c003034127460018d16938f000c5be49bb8006360a309c0030c25265e0018d28908f000c4234877800621da4bcc00318b925860018acc92a7000c640494780062c5a252c003094905e60018178925b000c58c43c380060f0a487c003144d01e6001807891df13ec5d548d186ca2baa457c32503ce32f2448c3171431223628586a091130dcc78044f986be13e2442c0b306ee2862002c0030009176e2a980c106ee176c17287810e0e1f544228be10d61176e342868716ad000e0018888852f176c14b4055967201520e2c1c500a9220e2ed8d048dbb1b7402a45c58bb6171243fcc2700a921ee678805490e3291c02a486f96ee0152433ce4300a921964a9805490c3176c6294857978e0152336cc9900a919a677d805489cf139c02a46658bb639da1f7c3ef00a918665bc80548c2f176c6624613963a01522e0caef00a908c61188054845708ac02a4227844e0152117c22f00a910b621680548b7f19a402a452b8cca0152248c5c100a908b61168054885f184c02a442b8bb619b21e9c5db13dd0bae2df80548497176c21741d58bb618620a9c5db0c2d01ce2ed842a80e311ec23f84c680470f1c3644003800601ca010c2c7063629140f78c548007000c43387e102a601c401086ed10de2a0c43282c7063616fc02a80230c96191c4308883004f0dcc33540238d6a0086001824b00061bac43f85650fd214fc03888670fc2054c01380230daa1efc2df80550be60bac43282c706360084635887b1936161c54281d509c20d8429542eb80e2000c36a85bf00aa17cc375887f0aca1fa429f81530d220e4c50583d30c56191c278888305d60c9c42b8c951f2221c2175c4f105d501c60388abf0ab615a424842eb82a61a443508a91105a028c55d82ea90e70c6c635407180e21b5444840718dda21bc54186eb10fe219c03886b906aa0e0c09b887307520fac44288650006219c3f0815305ea16146aa8bed146a2b0c42b48858dda21bc35c887307d60e5c43086b50c560d540a98a8310ca0c6c375887f09223e4c23b88830b6e13ac4d548738dda21bc54188650dd621fc001815306361ae41aa839710c21ad43158b41197212447c98477110626ac2758a7f10e5219e55f88670ada01ca434c1e3171d219e43386df0d722232433c07300060e6412540738dbe2232035c5431d310086051807300e201ac0108023018202cc54488570a4a2ab23a7c36118a1114e1e38f69156d0f4e43d80030f7e161c7ca41d5804e008c25381d4878b0be42ef40b7816e36d2125c6ed150d054e736886680ab2db44bc8055121e2f3c43489e280ab0f4c596892d00aa054c4dd80c111a231c44e88b6d186625e20a9c055014631c44e889e1179e278c1e28a6d0e9e271a02ac9e11762114c4e380550e9e26ec596892d13b2))) (q (q (ReplayFast.packedGroup 6 0x1574005455b8ab6002a2acc559001506ee0dd800a8b4b169400545178a2e002a28fc51f0015147628e800a8a5314a400545a38b46002a2d5c5ab001516a62d4800a8943128400545a78b4e002a251c4a3001516862d0800a8b3f167c00545898b12002a2c5c58b001516162c2800a8b0f161c00545638ac6002a2b4c5690015127e24f800a8acf159c00541af835e002a0d9c1b3001515b62b6800a8b3b167400545258a4a002a2b2c565001506d60da800a8a47148c0054625966a258a066c0cd1351184e51e8d0f0a9912362468489090e17bc2038e028c131d943d645fd86e62912066c0ef121e269c2f6858d145e20ac4038abb101e1d9c24684891d12033448188a50dbe1b5437686eb135a26c44b6800b072e254471088e518b624ec0f487490cf22e4a066c5f301de0ccc2f4870f111a1b7c36a898d0016267c06689ac8bd3144c5d5458f945e1636244848d0bb914e64ee89651b8a23ca261c22d1a0506666f486b90c96066224ec5c300090cb6199832d113d04d651e877f0e121de451481e9093a17c409a8d00893b07a42fe8e748573129c29c423597ce08d2158c2b9056201e223eca1504522ea4562447b856e0e3c1f8446b884e361a230c03b14b910c60fb82f087df11ac209873b0939089e0ea8490838b089c0e24195859e065214fc1b71b7109b60db89468017002c36f89d284c7039c71d4235943e0b92104c4070c12173c40087fd0faa211471884be83a338cc3b0400b8016274a0c2c1e719b505ee0c283f282ef37245de41738726188c35b400b93aa002c49486ed12ea0e4c69e82ec80432a4c350400b93aa002c13180210abe1ad423284611aea195a01cc9470b1e01e2012cc8d0b9e13ac6e7402184c6242c731800b13aa00840128038827317cc6c3411583de17fc5dc40399286274c01c897481db10b4703403991560ccc0778b21119a0dcc0598a190efe281450d882d15b213ac41d81a502f60baa012c9d311560ccc485897501de00e4475802502ee278c46680ed140a20b40b940ed915602cc485837312ea0ccc39482e712ba07bc1c183c1199a273c18585bb03a100964558333022a20dc52d80ed119a15c41cc802512ba0b241af873705c2273c0518d1d188503b609e872912ba0e0c1e08b8901da04e208ac8ab066603bc08a81738d42367c2f983cd10ad0456455833309d620ec0d283ef1b3e05cc4f18e21119a0d5405985bb05c208d44e7403993a625d401c81e311560ccc077860d055204543bf8a050e1220b467786d50d42264c4eb84eb1b8206965888f4080730f345c0402184c6398c4ea800b007225d44e9802111d60cc4485860d022a1dfc38487ad0416355c6cf4115973e25741c183c11dce1ae476b8b108073098c48589d50016398c01088eb13a60cc44a182c7007227540058e6304c60084475811501de274c4758331140a20b430686a109d606941758b1108ce11ec2634115858e098c48589d30662275400585fb042a1eb41988761140a00e65cf8a4912ba0dcc01c4021921625d44e980ef022a1004010846719e6194423e8473139e07bc1368209128509b64c9860508020a7c56f826d0ff220044e189f7145e1ee421385dd0cea10fa14fc8650c2606dc61f402180420baa104c2c7063607bc2ff863b0b9e200c52d8a4506aa0dcc53788cc8043045448589d30412250c010835506e623342b880c718062d6c0af815b1a3a3c645168041166108264ba8209098a130c14f86b70b76130c2628f0d1a9e28541f58d9d17010a7e32386210c4a1acc78680031ca228544f783c904520a7a104c9750d6a188456e8b8082f73a2466a40219216274c01086b513a60824485411582f60452010c62b0c8e00844e742098ae223341b98b110b76273c31d802083073d74468417b83062c4208ac9751216274c16b84c7099e13ac293810d022a031c00288cd06e616f434f89cf02f607bc104849513de250c1e58ace82f717a44e989cf02a607bc433817a84c7002c4ea8e6304c62c445828974851730bc3de821f01ae34d2131c41d12e90706164836105bd069643886b48307170c405417b892a250a087c605191900e659a88cc8017002c41489d2801700e44a1800b11d6274c0878333136e02ec077860d02f622345038bd88073002c47589d3021e0ccc4db850b017603bc4ea860d111a20dc52d817b007204ea0bdc00b11d627540f481e3139e2abc485413b906e296c4168cfd17a100e63158f09139e193c323864d1216119c0f18b9f11120b9c4ae88cd06aa0f0476c400b93a6043c19989b701de27540c189431852002c1d483d1128e0f3c1e38039034a3aaa01cc95d00f627bc16383330a1602ec077887d130626941aa835f06c22ab448588cd139e17fc446882b106e20b45148a5b02f62b84648840703ae2c244c98263085e00fc43d400b8666142c05d80ef10fa26940d28a1906aa00e400589c280730ccc05d80ef034a28641aa8ae103ae08cc07b86c90d9616442c689ef00720fd433381c108ce04ec5d28431139d0696502882d1586223201cc2c70666142c05d80ef10fa260c4d2835507ea061c0d088cd06e6242c55789cf0bfe223441b882d14b61c4455d8ecb15c232445f481011dbe078406f80d713861bdc36987170071060e4e9810f136e27540b98c29079a060c199850b017603bc1f883f706aa) (ReplayFast.packedGroup 6 0x12d65098abb0972130425484ab017e12d4527c1df12a128ee36f89e8946b0d5472644938ad2156c2494a258aca1ad2511c565141f1ad43158024935b07bc24a41b3836601e2282c64d0a0901364d6804c9343156c2b489a0939f16c44aac475001514162b486b4809b26f4026895912aa141203bc3f107e601dc4f749a7925213624aac6df0dd61bb44df89711dce0e1c1e38ed7134d250e4f783f68e270ea41f583e9023e048406982e912aa0c12026c04d18fa0e4c4e7404d809a322c473466d92f206f4001404d93721bac63e866d009a0c9449f83cd0a0b1b544e0404d8a0a241c15481e70cda0ea42ff863b10ea260436a89c1079a251c49f807b059e1a4436f89bf1416269c2cb861b0c421b1c2c389b5009a1d8c3c487fd047e0bfc2e7800d01ca250a026c365059e079c3c9877104d6099c026804b04a2093c0938d930d52331c48187130ff1049e093812912a119b64f988e7141e1b7c3364a0f86760fcc0dd88a68cdb26fc36a89c11416269c336862115ba24fa4f9c3f107e606a44f7466d8a0a241c4d3866d1b4205e447347e98cae11942ba45058fd214144b8838f13e627046fc89bb137e1b944fbc1a9037a211c4a383f093e71b4435b89be8a0b1fa46fc85048fd31fa44df86530c9626841ce86b90ab61bac4de47e98dce25c41c78cd70fd1275e2168c6493ab14742d649d38ab61ae24e7c6df137d270e0d481bd00f1269e35c8de9134d26de2c384de936706d41fa4531943a14c21d6c6a3147509162c586ca825b161c365407d807e0912003c1e90652308433a82c90ef21dfc3c787090ee6286c1d7826704d61754237800d049e001c03e83ad0dea04b41a149b186ee0cd21e1c37f14b20fc40de83c2935b16f43f449ab89fe26d22cbc5970d7126a62b48466934f156c4d0426380da098a4d2c0eb0376047c01e8979176d268e064811a8fe715644f8448b8166122a3d8c7b10fe5267e04482409327104c3d487c0931b325c08e49838d6a1bc42b249758df61c2a2ccc0ef05920b843bc8a291ab216645da87650fde0ecc0cec081033925b62b48b60826b129c27784ba80c3018409a418380c2060a041c06101050d76030835c92bb0184695477b80c21dea468c06111a1155e03085568c6b018431a495180c2283a34dc0610d35001e03080069287018461b418b80c2062a0cdc0610335172603085c8880b0184202412f80c204ba49dc061144524a60308da4877f01841df40dd80c20372490c0611b190676030819c921701846b143bd80c20ef206ac06101a9240e0308a7291df018469646f580c21bd2472c0611ad5117e030845e8dfb018437e47a580c21e92381c0610e051c9e03087268e470184391406980c201a2452c06119951f0603087c08e170184385480d80c233a23efc061149d1eee0308a248f6b02ec571888c8ca33bd44de45938a0e1a822c7c327152116364648cdd1125123603a8c5e89170cbc15481e31ba62222244cc5b171d121e251844e82f30e4c50583f107e60ad40bc88830d99116e0d4807880c301844d444598a3a01040dd811f07ee03a44f74457894606f400541f783ee08943e18e7b12f227bc01f824088870f442c586cc851f194422a417b8ac616da04cc55908cd018603086df1359019e2168e3e80cb16c404c85ac80c321bc030806500ce25b436d89b10b0e1b2c363829d0c4e10aa07dc5691199019e03386d5135103362b486ba80cf019443780cd12420e4c03089b11416161c65488e480cb1bac4d4406193521bac43789a30d32122c24480fb02f625b44d48061114a13fc032899f1c0a1f7c3aa886f0be61632032c86f019a240c490406182f625b4437869908b6116422b806700ca018414784eb0a5214944c6899f091a110c6b4428f90de0334490817b12da0e4c0dd83f307f20a3c34c848b09122a0c005853f0aca026c4cf807909e2060463a8dda82f71bb44d440fb81f626c443780cd12421b6c4b683930d72156c2d0817b0b2903ee4d489a301f626342c7848710de033449084eb09e213fc4cf88ef1149121e4378699091612242438807101a2aec3dd8e05133e148c2b289f10d6a131c74e89a68b1f17cc43744878b1a21ba221c86f019a110c49040fb8b1621bc4d186990bf203ec3ef87550b19110e1c98a0b0c8e239207dc48710de17e44d184fb0912163c3da843f0802110c4158699091613742c988a501f620a22c9c86f13461a64066892109161224702899f0192164a2c7c6990b1d164e5c6859311d7149447549038aca2a0a477c0c911d7159426548e58d7237a4466c55b08cd01562b4855b00a922ae2c386c690fb159435c487b8a5206ec2db418386ca060a1fec32307f91dee191877a89af1a7426b469b8d362c22322c69917ad13a616b8a34866b0c64274418d8632063210ec3350c8907260ef81c8803b007410e48718c7626aa3cdc3170f35219e0f48c62834b148c0d24865862a3c2a41dc69913651d06197874090531a64477480b8c7635023b2c3191eed1c76349871c8e9306dc536473b86323ba2138c36b04e119d61948dc48b6b0c6475545978aca3d8a2bac5970ae9164e2cb8592801716d400545af8b5e002a2d9c5b3001516c62d8800a8b5b16b400545b78b6e002a0dcc1b9001506f60de800a8347068c00541a7834e002a0d4c1a90015160e2c1800a8abb)) (q (ReplayFast.packedGroup 6 0x73e0e78a9888c31bb4488445b8a520a62204c30b03a62a621f1cf2315310ac63238e8c84070e6435c8de90d6e15845d741f78b8e324c04141ab8abe131a0cbc1af0a4a159c2d8414b8096012404bc2cf0fcd02260a588f0803b23c474d801c80c7145c26f402d8bb2116c1fb401d83563a8c04b88f103ee24bc158865106160f341e0896307c620644ed801d13321854230401d91e2065c0d580971d4607dc15889bd125e1944185897911620f8c1d483cd0782258c40c89db00c6244403d801d0059018e101899f10a500b649782c913d2221c4c3835f16360b941df87790f020e643c788d30306012c204802d0dfd00764788ea3032e06ac0fb892f056226f404b865106160f8c2fa83a9079a0f044b1881913b627a432f86a5059225e403d80ef05ea221c4c381d704820224429891103da077458d83bf0732234c0c187930f22214436188090e9a177c25384a909561bec00e87f100c615fa429c3971d49206649781f512220e5c58d83be87c70f3476742b183ee23c40d581971d46025c45882b107c60c2a2ecc1bd07ed0f8e4f3892f07c60f3458d43e38782258c1e689e90d4a25e41d483bf037a0e641cb88d3122202cc1f18241049207d44ed85d914490f8e2b289e901de025401f85b70b66266428b85791392109c32f86c310a61d5438e42b183560c2c1e686d113d107de6c481f683f313cc3208e7883ef2a840d588f1032e3a8c12181f703f106ae0cb8ea311e20f8c15881ab154216f42e1c153048506ae4bd8097116206ac6c4892e87c72b6c47842b191e2025c458897b035624bc36d89e91cd6065c73d8079007e36241204197812e22c44788857133228044bd86db001e06ac4f489bd125e3a6c1f1814b1cf63dfc15883a51efe39ec1f18d03000a04dc28c81970b863cec40c4a01940223c242bc8f110ae28064f78e9b1cf5215e4788e9b11e239ec158890f12f61b6c4f48097116206ac49788f11d4639ac21981531b12386a395c22d1cf627ba37ac22d085e215c230c3cb12f227bc60c43598efe286c2e541ab8db60cac3e74111892e29e204bcd2108c223c475180971541043635c86b70ab6298204bc0970b7a276a04bc4ed09a6092c4308911022225ec37a896306b2025c25384b10db627a452e803b0556171c54d81ab125e2a84563872b01360bc4086844f0dce2c9c4f346f5822225ec36d89e91d363dfa0d5c63b03de3a24401877504d620043ea87f900f6261c16481f51042028c06180c10d521bd4469840d08e23c540d54097822225ec36d89e914ba00ec48889bd1d3609047bf80971542258c2488ae515161edc5008205014607d46db4ae5822225ec36d89e914ba00ec55bcaf5048d2a6e4cc89db02a618ec717862e88c323c4550811112f61b6c4f48461044a2a6c52e46858b0a156c2d9467d824202542db430780f2143c0dc8487023e10946184299860e0a6403c850f0cf90f9661d83e48b0317c464781e7178114be236852f0f4a16021a2c129024a240a19fc33f0d0a0d12276cb8509d9298e01d867d8372047a276c0030cfa25ca0fcc5bd02a5000e00281cf000507d61648ba8839b06ec59c41cb837614940904111822226640e581ad039a031c3db41cd8466000c6c4892f1d4e276c43781111332298c4e489bd094e2a840fa89111d121fe475483cd078227a457f8962839708cc0018d89125e04444cc8a63139201040eb88d30396258c0fc89bd094e03040db87790f022bfc3ea89e909da0f340e641f98466000c6c4892f05923a9c4ed886f03f2028c55081f5175224420fcc1111332149c5d8829f0792303a0e5c1cb154107360dd85291765072e1e08003039a072c1a68f7f07063b3a0dbc2c9156d0446219800310de2b9407389ef036e04440fc4af98bde33d20dbcbad15f206dc5d541f9954207e458a4af995ca039c4f78bb3060e0924001843310de07e655081f902a5234636c89c08fcf3d7446840038006089455087e70006089436a87be88fb109c34c8dba86230104294811e800711f40018af913de0fa4188447d965a11f25d9c3f71ca627ba5d8ca15053e2af408d4bad80762eae4bc8c0e97530d7c5e44ba7818217925d2cecf17271b545394b8993b62e0636a89de96371bac58d4af9848211f401d8af896fb0c6c42d4b7b89923abc04a81209647160c5914b798a2e26da5bbc5250ace36c25b6c1b9034e01e21d1c26507452d86251807896b70a747c64b598372128c0054b51894616da5a7c1e30c222e3a592c525164a123c2d64b418ada1ae2040c0810fbd2cfe45b87e19e461f8259cc529195510c606484310fc11b3e36788d4966312bc07184d8965b0ad450a4b258a4e27c258ec3870726253a3dbc0410a4e0482336cf2300090efe001866d035227bc1f8419d8202067408142f9922e3b6c45e4285894e109c3db418d85f20a140598a190f021cfc5fb8103031a02041df46638cc619ea58cc2c918dd2c5e50a81208333066435b4b1183d63392584cd1512292c1e0778bf295fb1ae42b08b4e95d70ea46504ae181762b824fec37d13fa3332571c51709952b66375855a959f0e4c35b8a831bd2191c562c55b1d692b0e29f8a828ce3109c203882b105a20d45178abb0f7217743388e96955b1bb44bf4a93947627aa527c6430c66293a536c9e91eda25fc5368a738dbe27aa536c3931d61) (ReplayFast.packedGroup 6 0xf8c05180a91212118447e840911f2244446c8325150614fc4bc8b031522241a076cac3152102a630a8913015223dc0b980ed0a32185448980a911ee1474008835508c223f45058a8302fa37a42e387e8815303b428e801106aa118447e8911015222e41b088fb0dae114c48a40a981da14644838521112e14742758615122600441aa80a90ae61ae2054c46111fa18544898203121a102447c82c712220c9c34888ff10be073c29f8561120a186c05485ed05d502a664f80bb111a1ed441681e114263a64054854912a1073e30a81a1122503b6076885282fb00441aa891105622432076c0ed117200440be88fb06c2073c47b438585d637ac35b417d81da00441aa891102fa0ac637582ec82fb00441aa86b71bd218a40be4201965a152a0d0cce1002103b600883551daa102447c891101da05cc47b831b058e118447e8203121a241c3488201112e068415880d305fe28a441585ff1119068620488f91222118447e8203121a03b40b988f7120e02ec285879b11b200441aa83a9034215b40da85b107ea16244f741a1922211541d4840911f2244423088fd04062434076817311ee241c05d850b0f36236418d801106aa1a443a686cb0d921c3c2c8865b105620dc4f78a2f0e220fd40c381a102020f1430c42b19222118447e82b10dd606d2158c201112e00441aa8b41081223e4488846111fa080c48680ed02e623dc48380bb0a161e6c46c831b058e00441aa869111fe1b5c48a874d0e1e1ed441581f31452170434d807b128e1b4c15a83f4840303b40b988f7120e118447e81ad04020ac41c28a7906210e1623088fd035a102447c89110636080c486801106aa1a4446c8c930f2e181c2418119120a00f402d815f0ada140c36c86a1122a20dc4a3876715dd0ac623088fd035a00441aa8bc2840303a423088fd035a00441aa83f918ce0fcc4f7812107521e5a076c0ed08c2219c47e40ed9172080407688f6840300441aa837712261ae41c286b681db03b423088fd0bae267a076c01106aa03b445c41c38402070a06cc4b70f79004642b840911f224441d888f706360b1c008890708c223f4348891501b2242427884a70c2a244c2fc890110a222e40608c511bea3014502853f105a1a843a6890d0d6a17cc1588619007216144e189b3894616ca428c46111fa004448380d91212185448983b111ee102447c839910a232b444b8a2b17de0ea44d94851876223dc4888011120e036448484f1081223e430a891308c223f448a8203121a320c46c8399056a0af40d0892c8bf3118447e80d91212185448989d30bf222e41cc8b408bf30044483891109e2102447c83b111ee0c6c34885f881b3245420488f912220ec447b831b0022241c23088fd0d22185448988511202141c51f88d913a604b41e889ef01b222e42fccc51140a20b42fc86a081b3102447c8911076223dc18d8011120e118447e8203195a243406c8896947f244400889070a0e102447c83b111ee0c6c23088fd0d2232dc6418837121a296c1018c511171214623088fd1222203637585d78a3a161c0968457128d0ec60e7885282e70ec42b08573120a11840b988fc876311842eb42ed87621ada0e7c1cf03850a0629481bb024107fe23088fd0726070c0ff890d1222102447c8201064a075c48085070c2230b451f87fa8387118455988fc81db2f2c44b81931222144420488f9064e1a4447f82ef05da2a640ff8201014603b40eb81c3121a17ec10a8c471cbe27ec41b82810e2236a44064011802223dc488897910a12b6e064803d162d25e623088fd07262a0c50583859bd2157c4bc401188c223f44888857122a00441c288530dd6148c2b28a250c522a6c1e78d9d03492a6e4e185b10b6e162c5b043859222214448886eb144a1fcc158401190a62404168840911f2244418d846111fa1a4459088b900221a8441b8a5b143202cc44b83850aca274e37589108fe7148c3f949798c4624121d8c9d30561041e1d882fe8027104c009800d020d1fc62b68b2a883f107c06387f10995219e4888b2110a1107e2938901083e1fc648885710fe2159a3cbc0c511ee2a6406380a311b21e5c20488f912220c6c4838bdb0f361de4275850309e2141c4338a2912122404411842d01a613842c3897894f30e640d689110dae24546f1892c8d7b399c46c45d7950623f220fc91110a20e16488860b05a20e1435c835514f2133a1c2c385121a107c2eb86bc883f0b44488860b06aa107c53cc911081223e434880a3019223dc18d8a411431107e48884cb0dd614921c2c9110c160b4420488f90d221ae41aa846111fa2a0c35a88f70c560c6c3508837105a296c55d8a1901460e12168c433122213ac27d85130a1a242444b82d10c2a244c6df84c7083e2894158858300ca2c92168c9110a1a159442940118bf22442004c009002208ea04fc2d1013d185636f8910848f18540208311196a091a4fdc6910bf627ea52ec2d11a5d2806308833b1a71115636b891482cb059422a45df8a1e3102204c5df140210224bcc6d512290f2e0dd8529134a0fcc1fc83cd079625e404d8b591d9216da0b5c16b07e11e5e2de890c8bf318142fc879694030f344cfc91510af1b5448848539222214636f8912903318dc0a7480993de00b23f8c6e1122515be2b786b48fcf145c263474d8bfe24422efc46111f9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34649785290bae21740dd86a109be0a4454d85650ada1434036892d072e12340688b388a1b143c068828089bf0fdc1e689470d8a3a1c22b85291131136e4e1852b12461a142518038862700b418986ca898f0b3c1db8b62856b13ac497851109fe249c28589250a26247c15a84df0aca1ad431589270a0224cc799892b09b6131c20084251eaa172c3fc8a2f1c2d137e26f8583093b12740d245018aca131c2c384df096b111c2d642b5925e144c48f84ff124e144415a891b096a175c49944db8bfe24ba266c38310f912de1078816896b1b4449844ad932e0042255cd911259120e6be891888d72c14008437f86fe0042189c58b13dd0ad6373893081e303c418940a9815228541e782b507e111a61c981bb07e501f603e88d288c30d541cb866b00211176315863b0d6e11561cb801084db276405483f1037a251a03ec07d16fd02de199831b1126000c45e407d919e0f841198455117a118427b883714b601f469b839711761cdc008407d919e01f422e40a987e60fe41e889ee80fb08cc22a88bd08c213dc41b8a5b10561b5446b826d112620b45098a29059e1a442ff88c310b21cdc05b8011056e11ac46487b503ae11a40548187118a0fd41d4894705fa01ec105869b085e01f2234c4610d2202ec27b88370a161c4423488c50202037c40688ca88d71ae420e8f1a88d313dc4168a13106e296c46188590152040c464426d84662cfc45d873700220adc604826d07f1118618d8b3f1175115622a845d8fc222ea22ac00311260ccc27b883714b61cdc00883971c420efc36b88d688a71ca456a443f877e08cc375801c883f02cc566440986fe0e5c4b243e38fb212b4410853310750f161c3887c876312ac254895085b7190c3198a130c0a101c3f684b485a312a42a284b88407193c35a855b12d906ce0d181b283870cc4077875c802b004400a81c304060b441cc896b0dd60e6451282db12ee1fcc7ad42db8dd62894315852307320e7c48d838d129e0b241aa85710762132420080b11006296c63782db11c206bc59c43b187320e7c48d81ef0dd62894315838d129e0b241aa8571027a028c0638de5065a1dfc50d82ed8bfe009216dc32d0e6e105c4bb42d194de070a058c5ff01610ac60be8e871131080e0e18b2112f507fe58d887c839f1b6443e41c392e207fc4de8399039e070c47341ff92e200544c78011040626f436a839903fe26e42ff80110c76270430c86eb073207fc4dc8011009a24940f780ef0ada2a6c2758bc484ef1c143ed420392e20e640ff89b9009a2494744880314b61d9c39b89590406239c2dc8da104163a3c49f420392e20134492839903fe26e4744880314b61cdc13b895883432e54416414f829e1d8200ac0150022080c0d0897111ce013449289bd0c2203bc1cc82b10d421ae4286856c856320dc52d8b9f12b22ccc375856c840725c44de839913ca378c4a389c10dae2d020ffc6b91a8e1adc2b08f38834325c41cc81a1009a24940ff88e7077e24fc18d89bc83ff073c4de41a192e20e640d088e7009a249418b893f1c4223420e7c39906620cec4928ee5114d070e0e188a70666322c49241c380063cf449f831b124906864b8839913ca378c4a388d0802b2c8400a419785ae366465888b082fb0b5c7438c891161005600a8f051235005600a8a8702fa0cb44bd417d92f616f421986eb166a031c2b88197035e14940bf8f29151900560088a6f071a0e7c1cc894f123605f400a889f0a4a15c406384c91bfa300c4b981a10e6e25dc6798647144906860778a05105a25ec27d8a42814f180431d80b0802b0044537817d07320e7c48d80ef071a253c164896910da0d5409e897b0a2613e44bb860b0d422e3c4158837106a07740f6878f0fb2296c3dc82e1014e028c78787ab034225cc00a816708d6070a0b3c2c908ba094c3538c7b0682059c37c401592ee100400a85bb171a11a44b741c3887e110424c80f91252136a0d0c517161905f61cc81738dd625ea0a3c01d129102c60f785ce8153144c2e4817c802305cc44b80a910a6051c058846111fa107c48381ff11ee2444480850700220d5420488f90d22080c4868c2d0c0a1a844168a13034218ac35d853f0ada140416d87ea8343141c3028da30d4105f62898a0882e702a448089110a26214c0a380b100220d5423088fd081223e4348820314de2434483817311ee02ec0674147881223e4488831b064a23dc0e18852816302a405889070c2a244c0a381ff11ed051e05889071172030448886eb0152240430a89131222141c20488f90d2205f4067890c816322e4488801106aa02c448981038dd621f2058c01106aa0ddc47b86bd00220ddc47b83551796225c48880a912020b4420488f90d2232dc41b87110dc202c46a98bff0146034c06f89090a2e138c2668b2314ed02c647f8911081223e4008835501522404168837711ee2f2c44b86e10d2232dc41b87670e2200cc058810301a6037c484851709c6161c65140b180660d5405180b1028e0bcc08281d7114a2802054c0a910a505f6008835505d902a6008835513a602a43a682ed121902a64e98911015224240e78907081223e40be88f70636068429f856d18d622e20e7c17d11ee00441aa846111fa244443e86d7122a1adc59086b91bd222e42af8361120a351447d417d80220d54177846111fa) (ReplayFast.packedGroup 6 0x24192823d0daa24ca11ec12d07520f1c24142038dda15cc10a83250406153470f88070cf22cf2101c6df0daa085419285fb0ae61eb400882c700121bac2c4823d040625f211ec51f037608f44f589dd0b0e16c4005861708ea26bc32489c7025a1b1c4a38297013609ca11ec0ed152a12ac4ef40ed872e172430480108013171c35e86ed0dd6162410a85fb064a0bd400481bb0ae608f401480ed12e2149443e811d06aa2b2406489770c26246a076c6ed0b121bac00481bb0c8625ca004c6d50d7a1bb43758589042a17ec192869105ea15c42b9823d005200244bf80ed023e149429489711c6a25aa076c0f503020912004c6bd0bf6085419285710ae608f401485c70b1208cc17a80ed0012047c07a818107ee0fcc1cb848c80131b543758589042a17ec19286910a4a14a4004804d1c6a2672076c6bd0bf6085419285710ae608f401485c70dd6162411982f50d2a03d408f81170a4a002405180ed009915c62e386bd0daa1bb43758589042a17ec192823305ea25cc4e68573047a00a434a80f50ae2047a34ac06d0dba0e5c49640098ae6171c2fd83250d221af460386ed0dd6162407b82150a521a6c34a87ad001225ac0088aaf132915ce10a85fb0ae61d7a2e3c6d50dda1b7c375823305ea25f44f586d30dba03d434883250bf608542c486eb0dbe272c37086ed12fa1b4c00886c5126206ec35e811b023e032401489bf047a13c42e346e18a4a14a44df8e3513351b7603a83d1091a00b2362c2150bf60c9434887ad0ebe1b142e346d38b121bac37686df12fa1b544f589cb0bf60c94348821504ca1a5436e81bb09551af637686df0dd6162410a85fb064a1a4415082a90dc21af434a89ca8d7b004435e86d3073a246a369c1bb072e0fe235ec0110bf61a544b986d3072e21f40f486bc8dc30aa400886ed0dbe1bac2c480f70bf60c94370886d12fa0e7448d80090407080c4bb439d873a37e435c855b0f411b8615482a10dd616240dd83f90dbb004436f858901ee17ec1928397071e222c49880091a4d1b4e00889cb12e63c7c552457189d615c2362ca29145e2c1c26a85e2801308542a681e9101e296c3c6876700122f6a35ec9ff13691a6e493891f0d2b109c53288288c8713c42b846158a7e15b463588ce8bf3013449240838f161d5463940098012020a2eccb4d119517261aa8397149200422c4c90f0b11171e2fd83250d2239722ddc563135d16262c486df0dd61bb42fd83250b8e15346d085710b76004428986d50a02266c4e5897d0bae2e4a280c50b0a2613ac2e4897312fe25ac28089708b93142c1cb887d136a27042eb8d108b8f17ec192869113ba25dc639880f145e296c415888d137215942dd89c515c6028c541892b19c222422ddca2f10561a44553458984fa2b9a2b9ca2f149915c619289fa84fb09f4458453d8c76001a26bc6f10071105e1ce801084fb1bac01c426d8e2e00dc391827d17f900e601c826d07261722136c4170022185445a88b10b121adc35c887d168222b4315853f01f6229c44986210d2a135c136889489af2b7444d86910bfe215445081e7064a0aa44578da11146175c36388a9158215e454886a11cbe02fc415820d0fb2135a20bc5bb007300e444c41ed8b0616c201cc8b10b9215c401c8c890d6a07b4456864d0c8e119c574833f8b0a295a10fc5830a7a16c40d4813683db22c42e385710d6a172401c8573072e087c6e585c9116200e42b886b5196232244f181ed1125087e2e488b1007215cc1cb801119623224099889d03ea1cac36a88b514ae0f342c585d90db907b605188311b7900e62b886b50ae2172445880ef10aa22842fc835507320e0c1cb8893113a00441648615116a1a6c456864d0c8e190c233882b106e20d42c280391452296c3dc8a5703820b8458c889b03da07740518dbd01562b8c20b8b8d17da1bdc45488a3107a100409187170eae1bbc19f8427043e305234dc39700220d5423088710c3213ac4e18a9b0b62161c41e46438ae217e42e48615116a22c4077864d0c8e119c2c280390d4213ac2d885ad00ca0fac247812d13e22b0445340398b0a17cc30586191146270c4d980388c2b1b5445845f98d7215c62e488b10a7e15b42b280fb1126229c20e8dbd00220dcc2b886b30c4215cc2fc86d5113a008c45a45718ada224c2e480fb083a00441b985651b7a229c29f88b11dce227416485f90c2a22a43cc87d714b615c230ac8b119121844574457185ca07bc2b846118b0e295a2fcc2c9116203bc1708781140a1f544168799115217e445185938c16164a2fcc8b10bae2ba22e4c695116116ee6fc839d0b751706008838b170e16ee35c864b01f516464058a1d0e6d162635c8e9501f515ce64483bf196115c62dd88ac8ad72a3c008433f876628a43c7881f05060cfa2aec9c5124e27244a08c8311d1152e3468cba833f1c9c3a8819e8a93147c60f40b981be02e467b44db8aba136a299c51d0015148651380108a33156c2b48ecc8a1b085443744df801e22b2022c0930089136e26d85690ad5136e4d7856d118d0346294892f0bae249c2868291153615942b4892509b613c42f980d1105a284c26f450d8376143414e83f68a1b14a454d85690ab6189c49144df8a52175c493892f05222a6c29f85650ada24943cc80a30a5206ec2868b390502046c246839718cd)) (q (ReplayFast.packedGroup 6 0x25fc1c981fe81a33db44bf828701a225344f48a3b13d60e4c35b8de90206163a068c4b105263db44bf89e914e60e4c58d80d0852727a45398b1b0fe10a1e4bf8247871e2c220dac1b5004507062b486dc822b18ec0f38837105a1d9c55d85b9050e369c6a183030441040e35b85c71d2a277c53688f5064a368417540b79166272c3e38964815f20740f481c08047234c0118b7e80fb19241fa40238046232403e88bb11a602bc1f08d37020501f6469890f119e02dc27b882d15760454469807d11aa1bac057845500461ef203ec90f00fa209445b88d3119e02dc27b88191059076e151822080fb02bc487807d117e234c36a86df11ae2a0446a40b7815e008c46488d3016e22ec0ed8247116e0cec44980c914d22ca2123c1db11a602bc05b88bb07c22ae469b8b2883b702bc05b88bb0046232446981db11ae091c45b843111260c9c18988bc848f02bc0ed88d7048e02dc45d80231192234c119833b064a224c45e80c903760f346ab81cb07ee0a3404982c083b7234c0ed86ce848f02bc05b88bb1ae22eea0eec06f15b5076e01180af016e22ec1c9859682f308bc00241678376190a068c3cb168d008e4378023015f2f4c460409f893e16da01ac3e5176e116c5ce402391a62dfc06888bf013e22ec05b8023015e00d445e40238cae008a05bc8d3066202dc45b40af86be0b2446984b109ee20dc52d858d1632000c45b40358962034445f809f11760b24469831b0046195c1af87a1106e296c2c68b19116e2164415878f1eae0b7c0ee88c3015e059c0eb8cdd106a1ee4514868d0be61b5446b86eb0376141412388c50a0e3c5c37987150a5a1a144a88497091e100c222807b0069027e01183e111a634dc04f86b881a3234c011838319b2027e74a8de915b2231a011c8cf11a6027c45b807d117e05bc0998893117a0c9c27b882d157603440eb8023177e07bc45d40d191a611745a94023916e22fc09988bd11a605bc449832709ee20ac517868d0046393c10c8b73056e234c45f8133117a05bc449832709ee20dc3888a5b0a161ab41f088c310b20f1c30b8179030e22ec05d85b503e604041bd80d70f29008e32d865f0046235a04fc8cf11a617b434688c310b2034445e8215064a00246d084f70cba20ac41b882d145228bc3b38a13157635fc2ec81e903b622ec3708a830c5616242e3853f1d2e172c4638293081a14b42ad89510a06027c25d45d980120c9432c8b5281a3233c46980d1118a17641e488931a320cec45d89ff03ae2aca2ecc8d3118a141c346863b0daa1bac68588d70c221762068c8d3119e1f5c44983c9191e1b5455d88d7105a2b7471084f707260cc437580d0879311542568a1507920acc1f847d791a6233c2f6868d0a160cec350882d1576323c22a8e2116e51f4e14e8b6c8f7b21f446447a1863613da2b5c56b150d1e5e167890a8f1b3dcc2da45e98bd2267231ac7030c69166605d83190b3107e61bc81f88f17143440f410781ca041a2edc6410bb51d7e276894084f322cc00789be82cb059404e41e181820782103c20704f11d7605989b0898b1314580467192f61b7c4be855b0ad235e22d5c53f09a6092c27884a715221a84051882d0ce2284c4b584b90a52010459c84010b56113a10bc691064e085a26fc4df13711d56372894a8da71b4c00247518ac6119a3a6c841157618dc70686a306d22a743584727880e3bfa26fc4df12ed193e393864e8e571ae407d85c70d6d18a620b887c83f707ec00244ab863a2bc2008c4ab00210e761ce80108a031404008426584ca18a200ac26500290e16132838483ef09940fb440988120042393c9f700211bbe1328c6c8dc337e400846dd9c1200421e1c3c3002106660cc8010891b0994246447b88f60042369ccd70021107620e80108d8b330400846bd94b20042205c40b002107f60fe80108d3709947b24679999e004215fc265057d195e55780108ca72744008464f93760042325c2651a91192642380108c8721dc0084617990e0042309c2651839182663f80108bc72d1400845c996aa0042028c0510021096612c801085670acc008405d84ca01722e3c64b0021163e132865687430e8400842b7856e004202bc26500ad016e132805a8583099416042c384ca0b0a13ac27500211626329801084f309e400843a584ca0e921d3c265074d15ce327801084df09bc008438b871600420fdc1fb00210aee15d8010872b0e540084389871200421cdc39b00210e3e1c78010854f00bc1534571891e002a2a6c51f0b6110ae14e842a8907129c05a82cf05ea0d8419a84e90fde063c0c483b30fa61f7a23ac0b50b1d0ec607783b086270f34735831287630ccc3948397940e22320f0c55309821f5c52d81e1036d0bee059831910b5096e00585b108ea123a0f0c7d1108a1f340f081f301de1a8c1648a9f104218c431f83b08403096c008416f8402291a0a9c241048601040a9416d82de05b215ac93709da238214bc65f001109ce15a8898847b21f44dc42039bfa27d2041cf61163d002637580090406161c2c4851f064a04b41d4808305f5080e36a8aad04061bac11e8ba50daa2b3c5c442459bd22b1211ec325042a080c2a6880f0ece16e45d286d500220e4c68a42038406162437580090a3e08542fd8691047a1e2c3aa85e3084a1b544db8932847b080c376891b0dd6) (ReplayFast.packedGroup 6 0x912298c1ef0a622f7a2c1c559099515362c1854c8a9f153c31f86b08bd3344420d86a1106e20b452d8abb0bd2249444488e68bd317a41b98c57171517a6763892a8973142c4d5441b816a02cc4924397872e2e2a0baca170f69005e41085cd002e12bc20d41098ab61ad205fc4a7080e141c2e7880310021dd43ea8aab0aa212e405f80ad029a09a4128825312a103ce0ba810915c603ca16dc50715760b6a2edc1f1149d165e5b6851f141916362f685fb11d9159e52084528a83079c4ff452d922e24fc49c88dd1f0a141c5a7450591ba08cc48b893f12820cc47c28d0909e22e3a281c1bb07f113de31985cc89eb02d439844db8aca26821a2c3411b26093c1a244bb83de1a3c27f8333191a285c3da821e8927238400788e688bb17b43468e3888b7156c2b4896e889b04f426d44318862252a222c0ef1a9510c673088f28197032c01144238c46163a20dc1df0df5100e593844c86f70dec1e0c6ed11e10dee47083931de223c21acc6a30f2621141a083430d62093c09481250c690b6e16d8ede862713c4322430786e60b5c18388e110d621c2183c373060e32c44384307862623cc1b980c103de03bc2ff887118b61b5437580130376388434a83cd15ba18441fb8383052223a446f85e5036e238c3bc83590a521f642008306862707bc2ed430381de0cc43c242df81822b32151c3830709097652d81b6848b117c3b641f78d72156c4fa86b683db07a40c2880314b60b7c2fe835503832d0401141af8c3a33420ccc1af0045046e633811a82cf1624233413988aa10740e088cd0d71034615b845507f1004e00989e8818f031c011402583d23bf200ac3950045004e00a80d11266004c18d82c702ce22d42ff80ef004a1ed40f78a73001e25fc22a8b1b083a091435c4025804a06644e040259726005431d80d1126607bc4e085ff1636004c18d82c70aca087c522877f1436009200acb1b02ce22d400980d112660c6c07789df174a1bb44bf86570272270410f8015144a008c323864d01663ad450c87f3140a26744218b2e8273059c45a8ba513be034449986ed12fe07b466c86b912ce0e640118139076107b65d289df1636124a0b3c1670dbe27ac0fb89df03da107455641f782ce1b7c4f58657155907b60fb89c101a224cc15180230182059c36f89eb04ba23d4009879b09d6140c27886ed139a25fc22a81bb03da070475a41ed8ab607b2151c1670dbe27ac1d08afc82cf034449982a306be259c1b986df13d61bac0b342a386260c0c15189de862709745f8430381a224cc12e88f503c6004c163831b05be1dfc384895285db08543d642a381a224cc12e88f503c6004c163831b05be1dfc50d872483ef1b7c4f5825d11ea03dc00980d112660c6c44784b1121e277c0f486070332087c51e87790efe28145148709143620b41518b99141e106c17581f7042a2b7c0068e248547034449980130636097447a890f13be181c36f89eb0962066410f8a3d0efe286c0f48a2283331b7c4f586ed033211544bf421f86d6087a12ec25d14e50a4e30289ac84bb1bb414989c11aee277c2ff86eb00260344499831b01de25fc0dd825d0ef22814514882d0b261a844ce84f106222734069842308b10a4e6bb89df0dd6004c068893306360b1c376897f10fa11844374287966a008a12ec01301a224cc18d816f12ce1cdc15b8cad0e9e008a10fc373002a008a009cb1b0025059e0118f61166504ce2b3802281072db4090811b00762af2009c013129a020c4f586df0039020e0998967002623d44a680d11266020c4bf89e3077e000c011835508aa22d44f483330e521dfc5028a1b105a059c4e08565144a18ac10f89df03de0bb210fc0d112660ccc07786470c9a3ad43f985e91b0d059e4a6801311ea000c45a80d112660ccc077888d0c1617cc37a899c8107004c041894c8267004c47a894d174a04cc4bf80838dda0072009c94d01062c6c4f486ed12fe087c4b38167002622d427f85011525087e068893313d21bb44bf8b1b01060b2453980d112660cc407784550792195c43e88b513be27040f486070f69004e068893313d21bb44bf83311636020c077825d02ce0f041bf8023116a18245d2860d0cae21f435089df138220dc4168a5b0e22284c55d8d810025020e58d821f1eda25fc5d280830045087e7b6897f050e22d45d28b1b01a224cc1b9813d13d20a8c30682931382149410f429381a224cc19880ef01820a4c5208888843f034449989e9066215945128cd90c9a191c3df896708ce2c643f9821f140a12444ce89cd105a20a2151c0d1126627a4198837303c6277c301863b10e20a4c4e0887d0706287c057429389d6141c278899d134a2732143cba501a224cc19780b311122814416877f1436122c4ce837303c603bc4f48b1b0c1a1a8444684ff138227342b28a251e6618ac01289de84db1bdc136424796ee008a11ac3770aa6030411a419389ea3afa009c0d1126602cc30683311316223c0f48a4b05c60b2c41c85cd0ba21c04315895d0c721eac2968eb5019a091c3a085110326004a123c503018215020ffc2a903c618f2081c0c911d503466bb8f6d12fe091c53688f513be079c549810301a226744f48507080e3db44bf83930c0e1ae435b853f0c56173c40087d51bbe1302081c9c102062a4a068c9e914e603444e081039eda))) (q (q (ReplayFast.packedGroup 6 0x6d41c883f88e830f441e780788e671bb460945858242045c28f80f48643161444f889b064222c2392c31b12451c564a5831b12611c0631080128ba7298c2e946f5879a1a1230ec61d13cd1bce4b1835f125d1ba662d88db064a245a370cd3f14d11b764788ef9125d1b3e00189448d9b24bc1c98e0a8d9706b41fc45bd87321aea1d2c38d0d71042e543822502161b2c187410b950e042c4b583a50f85042e2198a87044a32cc563810b156d0e96064891b150e32cc051897b0b7a2afc4bb81f50daa0e92365c0e70216102a271c5170b0e138a171ca0514262d9417146c992f613ac27885b10b0e25ca363c1e916be175235fc3a308551af61ea86788993031c09984c88d4f13f4608407180e236b234cc3a10d711a561d0838d0e6e253a346c2eb12dd17d66fd84e0888315e4342442b802610ac34240f98c763a5c40087b9080e17d428484270ea61a3407c84408d1b18ec13f457587b601e20d1c5b100ca068c03c43a587aa253a09ec13d07490e9e09e8574837f04f40df4157827a0e9a02ec13d00b9016609e805880af04f402b4137827a04da011c157004505760ae802282b30564011439b8736008a1d0c3a10045068e0d180228adb15b4011405180a2008a0aac155004506b60d68022871b0e3401143818702008a1cfc39f00450e661cc802287230e4401140c5818a008a029c053004504c609880228b2b1afc2ca40138d8e004a342c6cb002519e636480128ceb1b34009458b8b16004a295c52b0025199e333801287b30f6400943d187a2004a1e7c3cf00250f6e1ed801287bb0f7400945bf8b7e004a1e3c3c700250f361e6801287ab0f54009434586ca0d121acc36706b119762f5874c81731a7405c448389e6120a04bc365012d14be699852e833b344c0ce43fd8d3a0ff2067c507019d052e1b2814a8b33003c2cc450189fe140201ec03d15610f8e34c83e28cb30cc47844061801e018232bc0070f6513a617a84e88c9f141c50445f3866217ca10bc4ff042d16061548580875b0d8c1d6428589de0a1231ec691115d18ce2798e7886330c6444243d7859e0f5a25bc6a70c65041e34e810683ff0dcc0ff43fb87f6264a17dc693096d0b4e1bb82fa816318ec058427f89de09fa0e4c2d30391189636d87ce8c3311ac2eb45738dda15ca0d9c32f0365185e1988b9e86fb1a74598407786fa01da30ac529134918462948b588c1b0dfc35e45f788aa1ba22c2cf5f0b09144e28986168baf175c4b84585926e0c9c4bd457392363bcc18d82b48adf17fc31d80390dda157e48d84bb12e514864d486b489a303bc1e9845309fe0ccc520436b8a4a1342195c92b01661a845038f10811717dc4a489bd125e03043064007921e1bb436d80131ace003c2eb86f1144a18ac195808b06d60a940b5898713b6180c2908023000e1892290c6ed06561b6c009808b13b6180c3788d67001e175c512836b0c56078c50f81b289af189401143a38b0a004a1b5c00f0bae03dc1abc6ed06ae375c1ab855f06d61b144b1436b8c56135c19586db0026022c1b5867506db07a4528436b8ae6276a1abc35708ce16242b743578b8e260a19fc94913b629ec478416b86ae391c1b6802306d6148209ac30b02d60c32086c0c1027a00740f182d712c606dc3bf8a1b026a25ec1d1825f101604344ed4135818200740f18963036e1e043ea80130c2a184419f89c90bca04d44ed853f14c21ad230ac3cd018200740f18963036e1e043ea89e70aa604d47b8460d858e3be40f182a90e850f5e1d582fc8403080400943898712008a100c20107ad17b606980a310b5175e37689bc8b0f161c00944df87a621ba054c0a90d7e2e22054c0a9002511a679187c4836702cc444412d825a1bb44bb412d8dbe27745c083c70c322a044e185ec80232e044dc892b058e18341928469004600444e284f10be60e845a04011864a18344dc84690046175c49582c7025a22ac2c3829d036616c4275851f0be6137c1d0801088d324ac3488c51140a20b437686a10b2611a44bb45d792561834192856d0aca15a42ad80231372119c62886150ef227145148b89025a2bac31e44438dda25dc1c985d70ada110c01145d78dda2a0c4bb4469932a13c42eb89c4888721f44dc860d064a0bd409c86b90d6e37a429f858f0c42193c00988ab0886271423a8a9118d622b4051892b08d206ec4a383f901ea348a327c1390d6e37a42c7829705d514f615783570c0614f2326c5250b05191e33c89e70dce25ec1c786ad0dca193c5d241b98a5206e20afc15f004506e601e81b90241191677c88f08c8733ac4ed46338c661cca1cacc2f109e1d3a0adc023072a056a20fc92f1b32107a31ac37d1dad18761b389628ac31584011444d889a008a30bc6170dda25aa30bc6170daa004a30bc51109d6185c2c386351a222de4039863d0c3a01942d88947138616fc366463d8a5622aa31ac5110bae185a311c5ad093e119a30bc6170a221afc1f084ff09d603dc25c883d12b6188c1398333059218d454d86df139621f4280861906aa19ac4e28c010fe635b231ac4ff0972144431a462389fe12e428886230c6b15943ac462389fe2a0c3ac461d8ab21d4230bc51109fe0f1c09684b9078e04b426687588bf708044e183f284f309e44be45f38c1a21a22f6c38107e509561be83f2848b0d041a182550252) (ReplayFast.packedGroup 6 0x7a4231840702620e241d08ad70a7104c60cc8647125e05ac231823d0c5607a4028877f14362be4175844d0d76279a028c1e902d60b9c51e8b6f0146258c100813100a1118e22c899a847b180c0f48407177a1b1c40182c9058e296c4b182e70712080409880a300a301e4028815f0ada113411e894a88b315b434c44478dbe318220ac397069d0f4e2c586f4872f0f345f589c28503115c140434f879a0cd61fb827584ea27ba199c1b5078e0e041f9432b878e0e041a642e3888e16ba008c01113b50a5e3a08678847b0f5430441a5802a06b409cc3f907e60f4432441378266149406387448023004477741178d0a0fd42c58648821315b41d2401180220d3c4bb40a98b62069c09b401193b61bac4ed86d5021202a41c1839908aa0d544ed8011022e24ac09c88ad047a26e40d289450dea11f41e685870b1627144f784d10b7e00b20d2c95f04ca045c495829708660b8c4e287530c420692171c33301de114c3bc8a291ab21f6405982c909fe134406f8bb5066a0ea41d9818f0a761a1214bc11712560ccc077869f0a260caa11ec139115a02a41c1895f0732276c008811712560ec41e9823d128a1bd423e83cd0b1616fc404423d93b602a41cc838312be042422a826506aa11a47c74139821202a43598011000606ec09c89b90a4a06c62d885870b163ae44f7874107ed04e60088003128a06ec4ed8483022e24ac054839906aa03bc2588c51140a20b42c98995025b2bdc59c40a9825a04e408b892b13b6004405483bf1912251445680ef10fa26e42da8a05105a22341e98384825b04e408b892b06e60702076c3c70cf1004608b892b01de23b409681b118ae0b8c456832f13b6163407689b9002214443878b8f106e0b2452d895f03660a1a008c11713b623b449582e3115a06c40968011128a08f41c1895f059217cc36a84ff0dea161c4e2423d822e24ac09681b118ae0b8c45688ed065e276c2c6823d01db03bc1cb401191da276c2c6811712560b8c456832f0362315c09682c70022125414b851309fe03b44e282150daa0f26216806285db19ec32d847c85c7276c37581b113b623b408b892b05c60e0c4af83310b1a315c09682c9171e13ac08486b3037616dc13284771f1d0b8e47689db025a0a5c4a282e30dd606ea171c3f30daa0f3214bc6eb022e21f400841b1825a23b40848117125603bc22a85c70b12119c6f789b9052e22b40d8832f13b61634285888d1b1e1e0a14bc11708aa04242e3858908ce37bc09688ed079225144ed86eb002104b64768117125603bc4c2888113b60cc42c68459043e315c09680bb0a1622343da8837105a1a1c16582cd0ece284c171846d055233bc0f28df1082904b608b892b08b20d7c4af837311da276c1aa88ad035a3b844a282ed0dd615b428f812d0b620a5c2c342ed822e276c49580ef11da16341988459043e271427886a1106e1d9c1af895f18ae0d5417686d7078e0fd4150850d1cbd0bb608b892b06620bb4096445993b61bac09c43a78ab606ec2a642818e821a12084c10905022892170c56d0b7904264dc89db02121194231811712563b9c20e86b70d6a257c1af83990a7e0e9c16480c105c222b419983b10a160f4c60286d5094e14ac53e42e19372045c49580ef090606ec1708781140a1f544168799138a164c4ca8615128a0044476845907522df406983108907045c495833106361b3c47644698ad2045c49584b101de0c6c6288011140a20b423483b10d4222b427585070376027c4ca4469822e24ac18d869f0c16127c43d88ad090627142c389d48213042423386b5050215a2084c9db0dd60422221c3a30de9045e08b846911d9045e08b89450fc22774140844313b5045e1a789770fc227741c989db0daa04d2011c1ad02be045c0118561174111a63f089dd069e11a44bb42818dd6276a08dc1bb0a52046c14041dd8a4e07723f0c6df13b51f7e2df86788faf0c9c34884ff01be1a8451b8300826b0f3409a42b387e20fcc15989c28f9f06f46f047c7857a1d020bfc265074d05762d9817f02b9108e6f484228f8b0ea434247bf819229d417841b9837201e23dec3db06151a6e34d830a8a97147c2a5413187b204c21a7c6ed13b504c61c48131069d15ce2b9832c84eb162c342405980b209d23d9c51f0b1631da3d6c5870d0916ee2ac85ba8c031a7c4ed860113311a2e019833b0ce62bcc61e4669879a19a43fb42c18cf20fdc2df82c088fb0f3433c421b879a0fda0f1c00311e6086c154847d126203bc19881c303c620dc72f8a5b0416185c747896488fb000c479868b08fa20b455d81851a4d11f6119821b1312222c37686a112fa0cec19286d50dd622cc4a581bb079a27f41858135061a0fdc4b2828d06aa0e3c1c880d31e4e0b0404d87ab133611f469382d18c76079c20382d1017d11f623e87cc8f57129c29481b90c2216dc05185790a7e37746a8447d879a2edc18589cb041611f411787f68d171a2c34783cd176e272a3a2c74509911e8628b80708f2b13ac53b411d8a460324020811c8b1b163443747459e32057a2a5c587001511e632d854a881f11e43a24097876e025c20783448f0b0f6c33c475983de3162031c58700c51d4e2c380128c6b0f1c31a4751859e085a3a6c9e713ba193c4cd463d93ce23cc4ee863d1335078620381e08e4b3b34392893c8e87)) (q (ReplayFast.packedGroup 6 0x45624f858e810b18ec0f386790752053c31d82a503ce003c2dc823f042202144018ce6810b0dc415287a30eea0f9c671826b0316012c78140618c76079c0c2880310021ff43ba87d5103609ac03089c90b0e147c3a986850cb60a7433d8b6d092e002a030c407094e17942778e2680ab1b9c02f401980be366c2eb805f010a1b9c376805f0002004449782cd00320184157805480c3147c2c38b7480ab161c308801103d2147c3a9868507520a7403c80e9067e139a00cc51f0b0e2dd449781150efe1c2415783af0032286c28f81b9133601841bd8e8900a906e608a877f14361fd2042c05f0bae1b9c3768084822b07a41b7408580be0004008892f02d6045427585290109045602f8001125e00440f4836f0f021f5406082cd0efe1c2450d89c91d3e1dcc0b5800f022a0a941d7823703720bd4744863b1692338c6a185d505060884208875b0e3600da0dcc1e906de1dfc38482a5075e006411b87810faa030474f87730ef228a40b5800f129218ec163810704221b1c6718aed0e15045602f8001125e00440f4836f0f021f5406082cd0efe1c2450d89c91d3e04544cc89e7055e0ebc01481b90496075422841b9827a05de00986850c2216fc1ee8078827b0e8c0fe80550d6904ee1ed848700f1045649781e906de1dfc38480c10e0e1e7c0b582af075e00a44f389490b8220747618e1109550186497816b133624e403082eb022a156c1d186c500261a145ad85b0822b37342904085925e27244cc80c10571017e02f8b0f0022000409d897b0672021429280c91796160c1788acb01ce3c1c0fd8103027a15941b587bf15f60f6c0dc842082071af41ea869b06a5021600880010276017c587897b067202144b9860712d221b42eb82f309e225f42b581e702062dc4294894f12d60d940c28ad305a1040e2b5863b0bae02144b9810300261a1414e83dd16da01e42d8800b0c2214fc22d849712d60a14295410392f6175c042897309e21a3c2bc85cd0ff21f645b580d30e8e0c3a042c5870a3e09ea02fc011000204ec179897d073a017c2eb8a250aca021401c81030b0e018c28b87e7096a01c2081c0110c7625ec30389730d1e13fc71b408580be040c2eb405f873a18ec32581e712f625a4436805f0072142c0bb8a3112d602144b985870ea610b428e86850a56138422d8181037d021628581e70c0e02d43fd840d0c76285c51881770d1e2a444468545106e20b441983fd0e222aec3bb81151aa623bc3e4867a80bf0e7431d864b03ce25ec4b4886d01ee00344b985870a3e1d4c1bd868508b60a742958b6d0a822fec4b5893707ba177a006c63b03ce181c34784f10d4232f45188837105a20cc3b38a1315761ddc11f8da70b9e350c006805f11de1bdc2a280ad1d31017e38b8815006e017c0428662837f16c403281be8607092c2274299906e1c44611427b973a2edc6578a8707ba08bc14c8072827725ec48d8ef303d20bcc4be8303007202cc09d85d7144a21f43158657140609ea09dc50b02750c0e179897d123607a44bd8ef30c0e0d2c18185d70a4a28d443e4303869607a44bd860701822e444b5813b0a5213c41bd8972827707a43038303106e04ec52d862b0cb10dee2c387530b621f4c342434b83d225ec303853f0aca116c2eb8c6b12e6161c28f87530d0a196c2958667001227fc5b6893712d6002c1ee8b6085e71b7c4bd400180020b2e1e088e0800300041658ef30dda0bcc11e897c85e71b7c165c00112f60ca4630824680030b2c4708001112a001c46d849301960dec17742cb85961bb417942cb80220bcc30382cb0002227c1a5897d0ada04c4325891b0c7603bc2af868b0b0e1d4c4b586850a3a0a740d1434b8dbe0bce000897b05e633b2165c2cb0dda0d2a1c6c03911650d2e00882cb0c0e000444f834b0ada0e8428081310d7621f448d862b0bae03bc0f48174869725f436f82cb800225ec16582f38ada00e40988007125d0b2e4bd82cb125e001c27242cb802209e42eb813312f6032c1cd84cb05e6133c4588eed0a46075c2008603055e173c6e4899884f325ec25886e704f100060008b4b00220b2c0f380010c0e0d2c2b68131071a175c31d8525099221f420085cf0dda200c48d8a5b0d290e3637683898ada04c448d81990ada1b24008887106be04244a7434b8002111c376897c86930e8443e42cb888e000437682ca838707a4303840719fe070a165c97d00a30e840fb400191e225ec2238247002201440cc82cd0002175c29284c90802079c165863b1f010b3630180108003004412380010a52091c0cc8011059618ec4018e1885970a940f3816b14b61d9c173823f014600a40904247925e279c11ec56d02630e7c35c4001833200040b582a503ce18ec716877104d6011c09888031016341c4cd853d074a258a098c16b03ce296c3b3827105ce2dbc2dc80a312c6082c0af8159071a0d241a5400182d6079c2b6844d111626244cd861b0a7a18ec40584071c5a200c363877114b61d9c16582cd16923d5c2dc8001050633e2028c44700a211644794051888e25ec02882470bad01460088647125e0664028877f14361de451481310a523864315823d0b6e16c424f84a30b160e8c03c838907421aea1c4c9af0cce19e43c283a912963284175423d8ada279a028c1e916de01441c48962826300443018647125e) (ReplayFast.packedGroup 6 0x161c28e87530d0a0a740418ebb1f1a16c2041c587016a25ec28586910bfe223441b871117ee20b4509882b145e14fc22d8e990532186c295818f0cc22392037c23d00ab0bcc4be405192f6101c339882d157601444be8055014e246a02ac0cf016a08f2028c6410c9d001e00080070a4a0144085808300de0f6c6074051800e0004010801100aa0144269808f01ba047448d40dd86e624dc4bd831b058e2a1c3358cb30389023e02085250266066406384c902321064516815900b6023c2db405180aa24dc0038021002225cc2c3806300a21494099819905c6132202ac937000e00844bd8001002225ac302805509f603a44ab80dd123503a64b5852512f600440cc813706aa0814149891a80ab004449b8007004225cc02a805180a2037600380011546383a028c97309c6034c2c3897b123615cc163805080ab001c27180e90a4a161c00081330332031c26485af104e00ec75740518bfa1de451487c51045001e00082f312fa062c2948041000e13b4269805112362a8c5438b27157e08943e1824b1cf604ea028c97b0bae000400384ed09e2129c0c580110bfe008431d823300aa07bc02880c104ee03740bb868503ea0f5440e40dd89da14a42bc858b09b2034c18885d307b62db2028c001031614a4179897d004200442b6819902122ce42d885b7129e028c1d1849f03ea1a32003c18b0a5225ec008800105e625f401080510bae08cc02a896910da24dc18d891b000e39a41c38b1d015225cc278886f0ce21ad413281bf01ba16b424f870112dd06fe27884a7059e17fc31d87e30fb61f745098abb0e6a187c2a885cb16a61aa420881df12a2049c05680e30141062e4bd80110002008431d85d7046601544b5818b09da06e643781ab8a0e3e420c8c1ef174d062e4b5897b00220004179897d004218ec02885d7126e0c6c48d8e69070e03c44b98111810a21ba078c5870a3e0dec3a986850ad20a747c68a110ae1021613f82f70c5d01462eb800104660154010801112f6014427684f105e625f431d85ff0c9e1a844b5882b0fb203740bb80f10026370c21540518bae00041198055004200444bd82f312fa18ec2ff80510c9e25ac2948085123639a41c380a912e613c4350882b0fb2037407886b50b5a11dc380858e81e325ec2ff823300aa116c2d5852b0025037625380410a5215e470284d9084a034c18885a716d102a62c387530d0a0a747c683df014b0604188408583de287c16f405180420e244bd402192f60004179897d073a246c0108733065a01442eb8a2502161494101405185e625f41ce891b12f60084399832d0ae60004008808512d60144342861107ba15d2028c2f312fa0e7448d897b00420cb400880010e6615cc042896b00a2030427880ef074627d435a8579008214a429f85a10b3e376c59c8425098a113a042c39d12360144060897b1c820c4c3e6822d0fb2021400986850b7e0f7403c803b08162a1a042c97b09e2129c1ce891b01de15e452f402185e625f41ce891b01de25ec00885ff00420d24512803513ea0e8c5f68075113e14042b340758aca1494054402185e625f41ce891b01de25ec00885ff0bae008444f850b0d4220dc52d805108a60e2c0fb402185e625f41ce891b01de25ec00880010bfe08cc02880c100ea24dc15a84a709e231ac010853f080e25ac39586b504de27d42e386bf157d01d6179897d073a246c02880c101de25ec00885ff00ea25cc2c3851f0ea61a141bd865b053a116c29580cf12d6184403c87b307b2109440e85dd1a1e1d3a03ac2f312fa0e7448d80ef12f600442ff84f10d4220dc52d8c5106aa07da030ca71150d017e11487bc80ab25ec34786910569006620384a701de2f946ea85cb05b21abc71140078332031459c400185960214000805f00c2015400c80070222053c1c689e7078a258c5128d6f0962004443780a50c42220c215807505360a742c380f0814b221c4c38753139218ec3018371054a079c0c887850cf20ea41ee83e7043a01e43ce879f00f61dbc55d876304ce11bc2e781e504a2093c12987a7024e24a406e80a50e41053e31489e68223017c00c80610002001c02a838d022206444f38949078a258c409886e82231b4c20b89e6800f1b9c1c680071b6d018603080858dda017a030c0550032149402f806106520c746db89e7129203242b283e50f7e0f6c5b6867d00f1018600c80550a4a017c00080110c060abc03080c90c8e279c32681e706e218ec2b28a2506d6100457d85cf08ce200c31087a30ece19e411f83a900520f9c0c3812080c3017c008860300320154000892f02d6279c03088eb01462b343bf8a1b1d1221ba030ca250c56149401a85c70b12207423382c9035610043634035871621f200cc05f0bae0064007838d00721b8c13c401980be000400c8085066e191c1b882a5161e175c0088603057e1b9c4f38061133200d4088408580be1bb402a80190022175c02f80010c8e279c1528371057e0b3403089990a52021401a837b0ea6252428c8da10a5502160088647054a0dc40308999022202144a441118a52191c008863b054a0f940a7865b02ca323c0ea824b0ffa044420141658a5216fc2958b6d00f214645a8414f8a521e145b6850f00f2128c0b282271541021600882a506e201844cc8529110e368404285bf0a562db428c86b50b6e)))) (q (q (q (ReplayFast.packedGroup 6 0x23c44f389bd005e00d40008011007a258c776801a809b270c1fa401b8d460da44de85530c661ac442287fd1392161c75e801b133100f61c783c70402270c08b40358aa6221c4c3800107c2004432388b103ce19041bc81bb0c862f9c01a89630d461ac43ff883f109621143c7874b0eea1ff46718d7f09ee173c2068345075200f46058948807b07241da89210766067c37d80ad0f7500d61e38254805f23c4008892f005707a430186370469005e00081b5006a005c099802b0722032c0af8f370a4616dc251849f00b500ae00b84b1006a0004008892f11e2261c44389e7007a22c40cb864106ea07bc30182a90eb238b45fc8771005e00cc015826b08e2013c38f87a91072104c363403d826606d429280c7099216dc0e584730892108200bc001002e00f416b8391026a0be201ec017006a004449781ef11e2279c4de894906ea190401e88b1032e019a01ec001079a26f447881b5043601340108529061a0c2c073828d181601e40ea824b00790136000833312c60044026899880cf0db45c5404d8d460b24320837501de06143fc88030ffa296c4228e7109661ac200bc0350002004417a8017009a23c402f88b100ce10cc010804d139213cc25380df0646279c32081e7110e261c1f086031b4201c44b1861d0d461a241d983b500ea13dc2e78d43081a01fc5ab819d0a861cf44818709054d01fe2798277017101d616784f3094e1a743fc88010fb2072479587d5017214bc4084071865603b4248861280cf0c8c00889e70c82079c4cc860f00661c9c542405f872206d4062874302360fcc34080450b09005e01a8011125e23c44f383750c82005a00cc0190b2100d600081b5002a04e2012c3d30c9100862c3801b8a3a0a0200bc6030049003e07780bb00361662003c1a50003001c37680010466051c0038017000208cc0078039063e1892007c2f5001e005c2b280010a4a00840648a7f023a29da010c017001e001c0108011125e2c2c7514021944a1ab41a4814f006a171c2c4892f06ae119c1d1807517d9005e12f8006801f003c3768006801f005c0008021000e175c00780390466004400e894900be147c3a9837b0a3214ac585892f1c160e1c05480f080bf000401080070bae003c01c8233003a252400b89c90d3a017c4978e0b070e258c16783ab00ce2c9c038806f00fe001c2eb800f004200e43088017000200445b6807905862ce418882e901a606040a986750416196c1828daf1c9d01fe009829d0d0901c60208529046600742c580510b4e0c0c5b68041085e01841158961049101be030801302ca069c05240678002008400385d7046600744a480171392017c705892f070e258c1d586ad048e0dc415580110c76266430080670222392c1f340678042000400385d70c0226641198017003a25244e4805f0d5a091c008863b09de101c2538dd502922f9202fc69d110e261c15580110c76003c01c816b03de0c545858271058e1de43bf8a290ee6286c083826704d6202c4cc805f0096012403083a905fa0bfc14181c701c625d2030c6850cf2162c0b2405f802209c4383879f0212258c5a1824f00fe066a00bc0010042001c2eb80110dda003c01c8647002e24bc077816b08b203044a489ed10ca1de4517805f0b0e147c3a9868506f6196c1d4851910b614ac06985eb0be9017e0078039002e1164323892f129221943bc89ed110e261c060816b0d5a27242538a551332017c030840d0822019c2e0896280cf03bc163882114523b0c79583d70d52038c10c895080c321943bc80ef058e129c41085eb0efe286c3c087d5145e030425e85cb097e18b431c866f0a8a177437e84d51d861aaa02fc529027a004c0b2852b034e14642d840559b161ac2028c0f50621008600386ed19d9005e119801c800f005c00380210002014402a8565144a099403085870a2e1d4c033807080a3014400b8007113e00844bd80010022175c179897d0bfe017c2c387530d0a0a741ea83dd129e01e41d8891b00de1ad431088830b1e08b423b85b3154602444b0824080df0bcc4be805f0ea6189c22d405f802200040108007002e01442eb82f312fa227c05a805f0d6a29c42e284c280bf25ec4b9889f0a7e116c3cc87cd0fb2017c313801280bf14fc02f84a712f61a3c2ff863b0a1615e42c5859d1aa2381403c80d3084a21fc07c8dd512d6100401f848680a301440998007113e00844bd801100aa289414381310c56253c48d85ff065a13e43e5855f079225aa028c007113e00844bd80110bae142c02a856d026218ec2ff891b01de07bc1968174802f01440108055144a099424e801680cf1884311401792f6004402a85ff00a22894315887d0aca019c49b8691000e0c8444f802112d221b44b585130f4219cc2af8973105620b44178b1d15760b3c10b83a908820b3c3ec80df09b2137434180170b96248421b843500920ab40c7808680cf01440998007064200844bd801100aa28941438131129e246c2b787cb0b0e145c033807080a325ec49b8691000e0c8444f80210022175c02a85ff111a20dc52d808312360144037408383de2b82028c011000e227c05a897b0bfe0c8449b8691111a20b450980210c76142c55d85cb081a20dc3888bf710561f64028896b010625cc06f84a710222a4408085790a5e14fc0c3861b0d6a04542d94083926e) (ReplayFast.packedGroup 6 0x1e1c502879110821cdc1a086b1125e094c3a18555068901d62c389c8802f00043a08053000e005c3e7838f1d0d005e0008741037a0f1c4b183a900a6161c0038233002227240a38083059e1e1c00b892f071e022200bc637002d014e2c580070002027c00880070002162c05080750c820e8c2c383c70e82258c1b386a3003602943e788b1037a27bc008823300a23ae429285a3137a051c4e48999187e129c203808500aa154c1c8805305d61c92052c001000e161c2c580a10e82006c1e389630d4601d41b383a3116206f4008864113de08cc28180511d7214942d189bd028e27244cc8c3f094e101c02a85530722014c4978ecd0a620baa050c3cd072e250a03ac0110002162c03a809f928606ec45840758c8e24bc2c589ef0786258c2c38741037a1f3c00a801b116201160288eb90a4a26f44c3888703c2266200dc1bd09d63ae4458401786c61a8c5028791108228e41a186b10146048c0a1853f02b5001e0008011002e001c00d80450dea23cc04f894a808b006c0088045002e001c4798587139601363478607067613fc3508f2d10590116000804d0dea006c000804d00ea24c407783cd000e005c479833b0022181c2c585870c92272c01e84ff0d4220dc52d872908a61024022404d800e005c00d88f30022181c000894b009a027e34286910676181c4c483a9078e1d044b2807b004a0b3c3508217105620b44e58a291576242c17f81eb186a034c27189be809b252c34888f3067626242bc858b0b0e19244e584ff01be1a84415883714521f6438889f906fa0ea401e83f7009a2ffc0c389651b521dea03fc51d08ad01361fb89c306fe0802022c5e30099009627584570a25001e00b80010022001c012801b071a252c1e681bb07ee23cc31d848d008a24c41858bb7061a0a344e580d300f2026c049809f001615e403f409f89d6149429489bf03c6266a03fc607024203244df8d511bda1f6a022c8f305ae0cc403f866906661f2c4b24025800e000400d838d129606ec012403d836a00541fa40078142001c00d838d007a00040dd8017002223cc303832505ea368404880450a4a027c4ab893100da013a022c0010142005c00d88f3064a00440038da1012218ec154838d007a06ec4c4888b137e18f40068529008a272c4eb85770b0e2552050c01b00020f1c4b282cf0e8201ec003838d007a2ad41d48017002223cc30383251312222c17a80871262028403689be8143001c008863b003623cc154838d007a005c1928989111618f400686110b0e272a043c63b03ce38b461087930ee20d040ff805f84a60d1201ec0110002005c47982f500be00f40dd8607064a1a446d0863b01221134022863d133626fc0d08cb70a4a027a022c1bb0a5221ec2d8849f074626ba01ec931078e1d044b286170dde1dfc6418a1b09d600f44df84c9080202c201ac58b0b0e03d2003c0170002004400d88f3071a06ec01a8931000e011404389bf0a4a02841fa86490b1619d42d8865b0ac615640048091135d02860f48355190628f43bf87091436027c2ec8090813f027c2dd85b0813f161c1d189cb09f6266c4d78563013d02462958678810f03043cd84f100e31eb44e54045871a00d449881e90376181c192898911161a441f083a9078e0f443a083cf12ca02bc324807b06c21de43c0877f190628a438687091746207c411820d01a600f44df84e3139613ec07280e3133609b40cf84a30a1e02f443d835b013900f627581c309e2266c4e5858708ad00d61c781bb027100ce251887a80371b7c00bc0010022005c00d88f1130e221c4f3803d03ce19041bc8035008a25241e6807113fa0c2c18689630416034c3518087183617c43ff87f910061ff42a38555145e07643b387750552187c13582390f82012c0a6814500661ebc37d82d5014219fc4948d5c810f00041e68179061501c600b801b13ce00f401a80450022190447884b1125e107c3bf8a1b00e1011600888f1064636840008011008a03dc17a802f1392180c043808f8a4619e434285bf0a56162c1d189c300f23b34251817a810f0c8c0418e330f0d020e1d483c71b0a2ed2022c32300222664307803303a22a5a01ac03d13ce006c00b8001116206ec292803512920f341fb807f0616268c064828d01ce0484287804480ff06ec1e683f707e6055c246810308863c1a01ac8b10a4a00040dd801111e2079c17a8035125e03243218121005238cc3b082a9047201b410a804e80db06ec29289a300da07742a480f4809f1d0416040358022190447881e7006900f64f3801b0962005c027803d1dda23c4000894900ea2d7449783771b3202cc173877f14360044038cd0d00e101d61c7813480e323c40088603130e24bc5ae8d9906ee02cc62c82e70a8e15543bf8709143617546a18d250f4a1d5c03883fb1622076c6ad4071806633bc0ed823a80cf034c06f84e3139100be28b802f0ac61564766852b0ea5016e28b802e809f000445881bb007a2524012c025043500f600b89e71dda23c4323892f16ba00d6478801106ee294451e402f8b0e138c07985b08037005c000801111e2279c4de8553005e00d405a803d03ce19041bc82091332006c4a483cd13fa0c2c4b186a303f21ffc4e482310b0e147422b89e0803719040f389bd0036258c1e386850c0615e42c3870513921f6c408403d802e)) (q (ReplayFast.packedGroup 6 0x11c29f815102c6067a002c001000e10540088001000e00144a5802f0076005c01e88b300e227cc4f383270d2213fc06f803f0cea00640c389c307da16fc14d85ff0d4218ec41b845d0e22075c022cca5020900664f38691064e037c01f86750cb613fc1fb82a10bfe18ec350882b10661ddc33d8497001616cc29f8475137e148c2b18559133600644d7403f93ce13fc2bc858b13de0fdc2ff81870b421694350882b106e1f643888b6b0202384c4df403d83760cd200bc9e7036a0fdc1f982bd13de0e442c5871500a60154275838d002e096a01dc02f00220004003800513ce252c34882b708f600f41e183f70bfe1c544988965037622cc22983b10ef228144df8a2f105a19cc350899b09fe015a017c0110002001c00289e712961a441d483c70e8225943e782cf0bfe00fc022838f005e161c01d88b3064e0094350882b105a28a450982ff01a6035c27189bf09ea01fc45989bf016a2624445801113361d342ed8b9080770e3c0de894b0d22222c008803b0a3e184438985b100da266c3c3853f05b626fa017c7410f9e279c1e885ff12960f1c4b282cf037a0ea434889cb042e0e34028802f00be266a02ec1bd0e9216cc240805c80bf272c4df838f13ce18ec0dc4045802200040038005007e1d043e7835513ce0f442ff83cf078e0ea44a586910e2a24c4022858700be22cc012856680bf147c2cb85ed14c501160de894b139613a41c68051005e266c79889be807f1d043e7835513ce0f444f785ff037a0f3c1e383a912961d0c2fb8715126226b402284eb1d72161c01f40579396018c2c38425085a11e433a405593ce014c27f807080a724c44f3827500a606d41fa835510e1014e15b803c808b2594459873709f21de44cd8a29094602dc2c385328087207448c403f8a3e165c0aa81a2805f06f42928eb8804313ac5a88512803706f4454875f124e014475c831b03de2644275810e800b1b7c0024019900a0242007c3f307e206a42524005801e00143424017967214a40aa85b0801f001c11980110002001400e8147110e261c1d483c707a21d044b189ef00f606f435182cf001e005c4e480df0d3a1f3c1aa801b00320e3c32081f9137a0084182820b005e14fc2b183590d6202643fe883f0c361e3c1a2803f0a46115a01fc99905d617bc6ff402f8b66025416e824080431a8c3c387890f220d641a0855500bd006e00a8743125e3a1c39d884f0e6d005e07b807b12c608cc00e8147110e261c3e78355002e00641c7801b137a145c031845700e600ba00dc641059e1a8c05a855306b21ac43e8883f109621243c786550e960d041a18d9504a2094c12787bb068a1c8c09f840d0dee13040f880fd0dfd00661aa8963059e1a8c4c3892f1d0e055c07782d30632019c3bc8707137a28a43c7884505fa0d0454f854f0031005e3a1892f1d0e005a00cc1c7050618c4122401780f600844cc80170a2e04cc032401786c603bc07b82cf0d46221c4c389bd0ca214242038d4d17ea2d9c1a887790f021c1c06d87870f1e1f5442282fd068201ac2a78283025d003e00083c712c61a8c3a081bd000e0f444f782330022001400e88b10a0618441aa8999001e272400d8eb90a4a26f42538407002e01142a9892f00aa19041c740178022266400083c712c60f444f780150e86190449786010031003e0088001000e00143a0861113320f444f7850306aa00ec1e389630d460f3c28f859700ca3bb429f81550d6221143fe8ebd154226f458a80c900c6055c2f385c8800b001c000858b13de00141cb821a800b014c00380010b1627bc1d18017001e0fdc0da89c3037a16842d38e8708f60b7401f82c50086088c00240438482090c2258057000a12147ac403f81ee00141118042801f005c029858b0b0e001c00089ef0af2004411981471392037c34e803f0c8201dc35182cf06ce003c0fc89bd0106148c03a83f705ba061c2d0886f0cba1e1c39c8301041609041218029089633ec07f40758a460cf42c589ef074624bc0ab81ef0e6e0fd43bf81870b4e286c5ee80291cae01d2041c0110002001c02980170af2161c2c589ef007e01dc35189c9001e07e44de833d0466051c4cc84fd01060fdc16e85a510de17bc5ea820b0482044c53b4083925e055c642875c801f004400080070af2161c2c589ef00a601dc1b38233028e19044e481b507ea0e44497800f03de1cdc4de877f1436020c72b808e810700440f786410c02173203bc9c90466051c34e80df110e0f844b18077125e0dd43c682c7137a29143bc877f1452286c5da83010106063427e89991d12023a041c1b507020fd201fc587002200040038053002e272411981470d3a037c44389870b1627bc2bc847b007a24bc1bb80b30f1a13a41638319137a1de43c0877f14521f6439f8a1b060200fc4b180311332023c10c8195095e3bb42f58e57075a172c0f985550f4d01d6048842f051d00c634e80df09fa1a9c1be84dd006210f421b89210512174201fc37f0bf60d3200bc0530b16161c003800113de004411983a9078e1d044b186a3002e01d44e481471d0e037c34e82cf0e8607e44de82dd0106148c01f886f0482197410587870609020e000858b13de0b74550849103a6170a03ac001078e258c00b836700221904351874100f60ea402980070b1627bc1198075130e221c0a38083059e) (ReplayFast.packedGroup 6 0x161c3a9859100d6266428e85b0801b3a1c030400b800e00140008039000606ec0058525144a15942db84770b62162c2c380511d72123a005c001000e001401c81bb066a00140008007007200241cc8393079e002c57b8596801700040088005000e002c26f800d0bf200241c9874107a200e40018445073206ec068863b06aa014400d891f0356003c00b805d00261284295858f0d69005e00885f90c76247c72487db0af235440698ed307fd003e00181bb1d7216a42ce805c801b0f3c3a083d1001600e40b7800907260e6402181bb01a20d5400683a70b0e147c2cb8753139e028c0328466801b18ec0dd80031d72014400d84eb12ae24fc0c88938801700e40b7800907260e6402181bb01a2000c11986cd001626f429285650361002e0f780c1036e07d43bf8a1b101626640378035062100263e78741001d001e0028001002201b41c9845507320e0c02180070f5a002437a847d0b16002c26f885d001a00e41858d99053600ec4e1807900421a8441b8a5b0e520132006c001000a002437a858b08fa06ec10d829100f2026c0068009000206ec10d80050dea162c23e829100f2024c04d800b09be15e422180070f5a0044036838307260e64021845506aa005c46d891d10c63a2c49385f903ce129c00c8033123e061405f8a1b0a8a1aa4094853480331eb449384f110ba15a42ce8923023e024406981ab0f56247a00bc00b0002001400387ad00da0e6422a8011002e0cc447388e90c7613c4183401780220014000806d07060e4c1cc8043059211540f7800904361bd42c5847d052201e404d800b09be001c1aa8b8f09d616dc07d84610121002e0008005001211f4003801100da0e0c1c983990086115449781ef0592002c01c80b30616082c14d802d054223c40cb82cd18f1002e37a858b08fa06ec10d829100f2026c005800d8a4a15942db400b925e11f402189bd00a60304035887a801300040028007002201b41c183930732010c22a835500121ba40068a250aca0994005807113861f2c3ef400b800a0004005806d0726002400387ad08aa0134008400d80160004002806d072600243748011000e1eb41c183990086015c22a400b8002001400387ad00da115401c81bb07ee12340058525170601e41488678801700040038005007206ec1fb82a100da0e4c00486e909be00443d683830732115403b802f009e002c46d8e8b197d002e1c183930732010c16784608013001c0088005000201b41c183930732010c22a8355001200e47418031000200140368393001200e400880070f5a0e0c1cc804300aa1152004c001000a01b41c9892f000e191401e400780220014000806d07060e4c1cc804308aa0d541d483cd07a21d041e783eb07d201ec03984df088a1ba400380090b0e0094350882b106e28a452d87670e52236c48e891703ca1e5a004c4df002201f451285650c5600842ae87510976245a003c3930dd20e0c22a83550072001c1d385870a3e1d4c308800b139e0dec32d80950aca047c090852d08ce034c051852b16fa002446d40078072001c29285650b6e03d404a811e800f0e4c374845506aa001c46d88e711d213c4438400787060e4c1cc804308aa00bc16780390dd211141aa83e103ce001c0198019001a3a2c327891e801b2e3c0e18a52800f00bc01c86e9088a010c29f8017000e21cc48e886305520032039c0010e8201ec1e683a9000a01b41c1839908aa0e4c49788f11df201d2036c001000a003c0368741037a0fe415d84231415003e007867880db00041e6806d0dd21b72036c001000a0f1c3a081bd07f2026c046807305760044021836500f60f341d4887d00ea137c03b806d00fb12e401787510ab901de04d8001037a001401c854b000a00e426f8001057600440218365054206f401782cf170613ac29489570aba006446d891d10c6003203ac01100860d944788987110e24bc1668f85010d01ce2b6815c80e31f2c438809109d6119c23b85b680631eb44c38887139224bc4a4806701661cdc3e5885b0ef21e043bf808f0fb21cfc50d8685133215e4018406180c227244978949137a1bcc51540618c7617fc22284b90d4220dc52d807100c22462038c7370976256a036c03f0ea501ae28c892f00cb07d4295406390e2018648b8751124d017e478892f0916266202bc01100aa137c42e84b90d4220dc52d8737009b236c026892680ab23c44c38887139224bc4de841f055218ec27987790f0203543ea84f4807700142b28001000a0f3401d809101f500ee00086f50b3e167401d83cd0f5a004433281d510c2092c20780530c7617a2029c92f137a04344cc403f807e1ada01dc001000a0f3423e84430dea115401d805313861aec3338166807f37a401f40538b16168403e403f8c42163a01ec0010376001401d801111e2252449782a90c760b1c730806101221a1433c89990a32162c1d185bf1d9a01e425085b70a4a07b44de403b800a000422a8116805f141449a835f122d006647385f9136a263c0f4836109f6122200bc2cf01ee01ec47385f9136a21d44c080af06c21de43c08c8314521c3427584fb05fe0bf45d1898f01c603940cf850f094624ec04e85b7017a0d6a003c043059e111407b807b11d221e449380af03d20d8406087790f0212245c88b7d14521c3427589911746143c251809d0b6e))) (q (q (ReplayFast.packedGroup 6 0x206c3bf804b0092060c50d85d50d820fbc33d4005801224bc1b9801f055200440f389e7110e261c21980010db625ec31d89bd018217843b88267049a00640118005129200842198009130e221c0608005002218ec0f38373055217843b8826b0096099c67181ff0f26000435282c9036e093c129825103061de43c0877f14b6049c1dc87d50e120d7448187031c3e12a42a287310e5e1f94197857b0a290016008863b03ce0dcc15485e10ee209ac025826719c607fc3c9860300020c5c59d82c718f2308436387790efe08441068a290e12286c5fe8da7000a095c3b5876d0ed21c6437d806908be0ef401b80e1025606240b6817080470aa400881e70c7624bc1b985e10ee2099c1268887130e000436d897b0116000c010c9630706333200fc9e700021b6c4bd800d003e00740a388f113ce002400086db12f600444978373058e0064266896310de19ac0fa82b10146073200fc0010db625ec00f801b85ae006a009c0110002197c16786a50d2e1e3c517884d00260d0c70b86c30952049421487b10afd007e4de801d028e23c44f3800900021b6c4bd8011125e07bc1b982c701820b943bc877f1452286c7448019003e0ac40dd812c803f000436d897b11e200241b981470866008400f88b080431b6c4bd81bb02de0c446698962803f007c4e4851d01b20a8c4b1401f858e000400884a70f1a28ac3f7876509e62c4c2be83bb0101002600086d100021b6c4bd80190012279c1cc887c801300644f3856d001204c400086db12f60b84132856d073206d4497801f07320e1200fc0110c060aa40f38233110e261c00086db12f618ec32f8d0d15121fe440187fd129228bc52d876710360f2c17d8e150cf622c40cb8213092e292c1538d5b0b6e16cc37b851d0b2a0584391400980021b6c4bd89e7003215b41cc81b5002223c4004801d125e07bc00f80070efe286c7448384803f25ec0198c0d0621006e36689e680331b6400040138d4a34ea004c3910111001600080970021000e00881ef1a1a000c12e8802800702ac05e82c900021a941b9801103de34343fc88030f1e07643ba80090df6338c127818307721c2a000c0030dca0002001c0030032279a001c0030026001200bc3170f15004e43784550d6e171c35c82610a6e10aa007c015056e1b2a005c6ad1e3a1ae2001c86f00021bac0008ad100021bac002800b072604d4505862b0006004413e800f055225241918cbe801f0014005800d8cda23c2005c019000600140008011125e002c0068e891512200c3b3800f065e1f2c2dc896304163a3c3aa400f8dca22ca006c00b125e000c008800d1d12200c52d81b304f90036002800b046624bc001801107321adc01f862b08fa03b433c8f850de6003c59b8e831135002e000800b1ece24bc008800b1d12200c52d8005000622540f78013007e0e641c1800c802724bc23e80ed1d021bcc533400b8022000c005892f03de3a244018a5b125e051c4f3801d05622f7a005c003000a002c008400d816607d4021400b925e051c163800b003a0ac4013400b925e3a244018a5b03de0e6421f82b1000e1f2c26b4007925e051c158865117b1000e00c800115a2001400182d7000200445058a83072604d423f858f0c6a002c006800705f2005c1928da0801b29ac002400b8006001416b80010dd61b32001c0190022000c2f8892f001a001400089990c763a241548a8909361ff44a4881b05d9000e00086e513ce23c4002892f0016004474487fd10021ee43fc80ef000605bc0218f8503ea187c05180c10156051c00885eb145e007c4de800d133200442f58001002629dc28d89c9084e064c1f1872d0809004e3ca89bc801700045688005001623c2006c0010dd60004568800d000a004c47880010022282c1c98de9007e163c31a8017000e077414b4017872604d44a48215035a03141f983f90b021d0404680290045004e00680050002004400986eb002d00663758000802f24bc07781ef06e618ec2f58e890ff2200c3fe87d9145e1dd440d801f11e20aa454481ff04d6012c4a483cd08fa1bd432d85791c9e19ec105820f0b363a3c184804301a603ac30f89a71391004e00680050002004437581ad002e0f340098ad0802f24bc31d80171ece0aa43728430802f25240d68013001e23c2009c39907e5003e49783a9078e1bcc797400d80021bac00882330002001400686cd15a100360018949001a01040f783731d120b1c4018a5b05ca1b9405180c113ce26f454587b7053e263450a87411e76199c33c400d8dd62b44005c1ad07320fcc3e386ca801309a40a08346800f37a435b817f0d71001600286f1000100160b9800180220004002800700120d541c98399001611541c1804301ee18ec006818713860e5c1f583ed0f5a1f7c7a885eb001e3a1c01887cb122e09cc49382cf0d42117406f87d7106e075c10587110089003e00885eb1ea203dc20d81f5125e245c13989271d0e2aa4350400d800e000419a8001000a003400580f70aca001c1a7805b00120e4c743801107060e64021845506aa0ea43a0800f09be0084031400f9d0e24bc4a480671e6900360008005000e0d3c0058011066a002422a863b07060e4c1aa83a90e82003c222800d1d0e161c01288710bf2193c03f891e801f00241d483930732106c1c1804308aa24bc0068e87137a) (ReplayFast.packedGroup 5 0x107449e402380021b6c002897b0006061c0d489c3037a05443248059008e0964103402181de0b2400086a51a621e3c514836100060e545cb86551746131c10681ae803f00144f3401d925e0e3c4f3841d0a321ae2009c011000a004c2a9801d125e030431b83ac803b001400186468027000435280110db600144bd8003071a02d400e80ef06c20b246a687790f021dfc514878f1a621f5450d801f13ce008c29f8d97004a0e542638b970506071c01380130041009e00886390c5a0032012c4550ca6034446e400d85920d8400086a500060edc1ca84c705060032011c00300021b6c002846b12f5008614581f31dd5007e001800500021b6c4bd81a9138606f432489e708aa007c2ad8569004207f402c402180021b6c002897b0006115414a82b2803f001400086db12f6000c23589e6802700041db80111d2e004a00ec92f1e8a279a00dc0150381002e22a83be800f0004003800a801b071c12240078012000c00280068017001436d897a800f279c22a887c8007000c002c6d50001000e00086d1000e000436d897b13ce00642b28a8300021b6c4bd800713ce00640058565001a08cc2588887130e0014008863b125e017c10f838d0376149443e85b11ea60e0c2bc89630006006c4a482630b2a2a841178b9c803700440f3863b0002006c51e400d800e279c25880050c02221c4c380010db625ec008863b11e2051c00e800d125e00640f7821f058e002c00f82b11441007e2b286db12f60b1c258821f037614940b785b70b62258c2bc801b05ca028c5bd401b876e1a9434b87790efe1e3c426877302961b0c33b826a801712c41cc800a800f001c004c6d10001001e43789e7002200144cc89bd080e18044c380010db625ec31d865f1d2e1fe440087fd145e1f5440d871d1c2a2f3436c820b1392001c1548a330cf6252424c84391d1e258c25b800907260bbc0518b9d1d42130437084a90aad00260028999002226f431d8e9710061d9c15480010ff228bc38e86010ffa206c32f867b087630f4519894904662f344e48e15041624bc5ce8196800f000436d897b13ce006c0088001137a18ec00289991d2e1fe45178e15028e086400e88f10db625ec4018a5b109a1e3c349865f110e261c49781ef058e001c0b789630de61a940fa83b715fe0d0c52e80c101861b0c25481690df1001600086d100021b6c4bd89e7000a0e4c0e789e700021b6c4bd8019000a0e4c00f8009004225241c2800119920042010c39307961b82002c01f13ce221c4c380090866000436d897b125e001425880190a4613342b289631c260b241b980110c060aa40f3863b000217840db877d0f26)) (q (ReplayFast.packedGroup 3 0x144bd801b000a000c009864712c6003449780010db625ec0dd8011015e1de4514800f129212b401589e6801f003400280030c8e24bc00083b7002d003600289870006004c323892f00021b6c4bd81bb028e23c406889e7001e0044060874f0aa61de41d6878f0c6218fc00640138012000c00280010db625ec00980150382279a009c003000a000436d897b00260dfc1e182b312c21832009c009000a258c009800100221b6c4bd8003071a00740f480af0ef21e043bf870d1436007c16685cc803f000c00280010db625ec00e801106c20b5c05a82330c56007c22a86bb019a0b3429f855b1afe008401184550ca6) (ReplayFast.packedGroup 2 0x243c00c80030002001c36d800512f6002c00489bf0c32107426d400b801a000436d800512f6000c0078009003a279c0cb800b02f9003e00680010db600144bd80030376191c497800913ce12b40688644801b0014001801300021b6c4bd800d03761832006c001000a2e6c00180010db6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h64 h66 h73 h92 h113 h120 h124
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3782,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z901,Z1712,(R u56 Z2659 56)⟩,⟨⟨(R u7 Z339 7),Z3927,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1139 7),(R u101 Z1940 101),(R u57 Z2922 57)⟩,⟨⟨Z569,Z4005,Z569,Z569⟩,Z1365,Z2234,Z3327⟩,⟨⟨(R u71 Z748 71),Z4085,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1529,Z2406,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z943,(R (R Z1761 u66 66) u97 97),(R u101 Z2729 101)⟩,⟨⟨Z410,Z3946,Z410,Z410⟩,Z1182,Z2052,(R Z3076 u58 58)⟩,⟨⟨(R Z598 u92 92),Z4023,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1401,Z2258,Z3382⟩,⟨⟨Z787,Z4115,Z787,Z787⟩,Z1546,Z2465,Z3617⟩⟩,⟨⟨⟨Z187,Z3874,Z187,Z187⟩,(R Z1017 u92 92),Z1842,Z2771⟩,⟨⟨Z459,Z3965,Z459,Z459⟩,(R Z1231 u120 120),(R Z2143 u58 58),(R u64 Z3220 64)⟩,⟨⟨Z657,Z4042,Z657,Z657⟩,Z1469,Z2330,Z3439⟩,⟨⟨Z806,Z4139,Z806,Z806⟩,Z1580,(R u121 (R u113 Z2529 113) 121),Z3665⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3902,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1072 u69 69),(R u101 Z1891 101),(R u56 Z2813 56)⟩,⟨⟨Z505,Z3984,Z505,Z505⟩,(R Z1311 u58 58),(R Z2218 u105 105),(R u64 Z3276 64)⟩,⟨⟨Z705,Z4060,Z705,Z705⟩,Z1506,Z2365,Z3509⟩,⟨⟨Z873,(R Z4159 u124 124),Z873,Z873⟩,Z1606,(R Z2618 u49 49),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z915 u66 66),Z1727,Z2663⟩,⟨⟨(R u71 Z361 71),(R Z3934 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1151,(R u37 (R u7 Z1971 7) 37),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨Z573,Z4009,Z573,Z573⟩,(R (R Z1388 u89 89) u92 92),Z2238,Z3335⟩,⟨⟨Z759,Z4099,Z759,Z759⟩,Z1534,Z2415,Z3575⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,Z948,Z1787,(R u101 Z2742 101)⟩,⟨⟨Z444,Z3952,Z444,Z444⟩,(R u56 Z1195 56),(R u57 Z2070 57),(R u57 Z3124 57)⟩,⟨⟨Z609,Z4027,Z609,Z609⟩,Z1405,Z2267,Z3388⟩,⟨⟨Z794,(R Z4126 u124 124),Z794,Z794⟩,Z1553,Z2472,Z3635⟩⟩,⟨⟨⟨Z261,Z3878,Z261,Z261⟩,(R Z1021 u92 92),Z1857,Z2786⟩,⟨⟨Z482,Z3971,Z482,Z482⟩,(R u57 Z1242 57),(R Z2165 u105 105),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z665,(R Z4047 u124 124),Z665,Z665⟩,Z1476,Z2340,Z3456⟩,⟨⟨(R Z833 u49 49),(R Z4144 u124 124),(R Z833 u49 49),(R Z833 u49 49)⟩,Z1584,Z2560,Z3690⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3907,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1101,Z1905,Z2850⟩,⟨⟨Z526,Z3991,Z526,Z526⟩,Z1331,(R (R Z2222 u105 105) u123 123),(R u64 Z3280 64)⟩,⟨⟨(R u7 Z720 7),Z4065,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1510,Z2369,Z3519⟩,⟨⟨Z879,(R Z4166 u124 124),Z879,Z879⟩,Z1634,Z2647,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3801,(R u1 Z43 1),(R u1 Z43 1)⟩,Z922,Z1732,Z2667⟩,⟨⟨(R u71 Z365 71),Z3938,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1165 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z3003 57)⟩,⟨⟨Z581,(R Z4014 u124 124),Z581,Z581⟩,(R (R Z1392 u92 92) u123 123),Z2242,Z3339⟩,⟨⟨Z770,Z4106,Z770,Z770⟩,Z1538,Z2427,Z3591⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,Z961,(R Z1817 u97 97),Z2758⟩,⟨⟨Z451,(R Z3957 u124 124),Z451,Z451⟩,Z1209,Z2117,(R Z3183 u58 58)⟩,⟨⟨Z628,Z4032,Z628,Z628⟩,Z1409,(R u37 Z2285 37),Z3403⟩,⟨⟨Z798,Z4130,Z798,Z798⟩,Z1559,(R Z2484 u128 128),Z3647⟩⟩,⟨⟨⟨Z287,Z3882,Z287,Z287⟩,Z1028,Z1868,Z2798⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3975,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u57 Z1251 57),(R Z2169 u122 122),(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z678,Z4051,Z678,Z678⟩,(R (R Z1498 u89 89) u125 125),Z2347,Z3472⟩,⟨⟨(R u65 Z849 65),Z4148,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1589,(R (R Z2565 u49 49) u58 58),Z3710⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3916,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1123,(R u37 Z1914 37),(R u56 Z2862 56)⟩,⟨⟨(R Z541 u73 73),(R Z3996 u124 124),(R Z541 u73 73),(R Z541 u73 73)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2226,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z728,Z4070,Z728,Z728⟩,Z1514,Z2374,Z3530⟩,⟨Z883,(R (R Z1654 u92 92) u128 128),Z2651,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z932,Z1749,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u71 Z369 71),Z3942,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1172 71),(R u56 Z2023 56),(R u57 Z3013 57)⟩,⟨⟨Z594,Z4018,Z594,Z594⟩,Z1397,Z2251,Z3353⟩,⟨⟨Z777,(R Z4111 u124 124),Z777,Z777⟩,Z1542,Z2439,Z3613⟩⟩,⟨⟨⟨Z164,Z3866,Z164,Z164⟩,Z993,Z1823,(R u56 Z2765 56)⟩,⟨⟨Z455,Z3961,Z455,Z455⟩,Z1220,(R Z2138 u58 58),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4038,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1413,(R u101 Z2311 101),Z3433⟩,⟨⟨Z802,Z4134,Z802,Z802⟩,Z1569,(R u121 (R u113 Z2516 113) 121),Z3656⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3897,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1050,(R u37 Z1879 37),(R Z2805 u120 120)⟩,⟨⟨Z497,Z3980,Z497,Z497⟩,Z1291,Z2193,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z700,Z4056,Z700,Z700⟩,Z1502,Z2356,Z3501⟩,⟨⟨Z865,Z4153,Z865,Z865⟩,Z1595,Z2580,Z3716⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3923,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1128,(R u101 Z1936 101),(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨Z548,Z4000,Z548,Z548⟩,Z1358,Z2230,Z3321⟩,⟨⟨(R u71 Z740 71),Z4074,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1520,Z2382,Z3563⟩,⟨Z894,(R (R Z1658 u92 92) u128 128),Z2655,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,Z903,Z1723,(R u56 Z2660 56)⟩,⟨⟨(R u7 Z340 7),Z3928,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1141 7),(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨⟨Z570,Z4006,Z570,Z570⟩,Z1366,Z2235,Z3328⟩,⟨⟨(R u71 Z749 71),Z4089,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1530,Z2409,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z944,(R (R Z1763 u66 66) u97 97),(R u113 (R u101 Z2732 101) 113)⟩,⟨⟨Z440,Z3948,Z440,Z440⟩,(R u56 Z1189 56),Z2055,(R u57 Z3112 57)⟩,⟨⟨Z599,Z4024,Z599,Z599⟩,Z1402,Z2260,Z3384⟩,⟨⟨Z788,Z4116,Z788,Z788⟩,Z1547,Z2466,Z3619⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3875,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1018 u92 92),Z1843,Z2772⟩,⟨⟨Z460,Z3966,Z460,Z460⟩,(R Z1232 u120 120),Z2154,Z3237⟩,⟨⟨Z659,Z4043,Z659,Z659⟩,Z1470,Z2335,Z3445⟩,⟨⟨Z811,Z4140,Z811,Z811⟩,Z1581,(R u121 (R u113 Z2532 113) 121),Z3666⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3903,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1075 u69 69),(R u101 Z1892 101),Z2832⟩,⟨⟨Z509,Z3987,Z509,Z509⟩,(R Z1312 u58 58),(R (R Z2219 u105 105) u123 123),(R u64 Z3277 64)⟩,⟨⟨(R u7 Z710 7),(R Z4062 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1507,Z2366,Z3510⟩,⟨⟨Z875,Z4160,Z875,Z875⟩,(R u64 Z1610 64),Z2619,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,Z917,Z1728,(R u56 Z2664 56)⟩,⟨⟨(R u71 Z362 71),Z3935,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z3000 57)⟩,⟨⟨Z574,Z4010,Z574,Z574⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2239,Z3336⟩,⟨⟨Z761,Z4101,Z761,Z761⟩,Z1535,Z2418,Z3577⟩⟩,⟨⟨⟨Z155,Z3858,Z155,Z155⟩,Z950,Z1788,Z2753⟩,⟨⟨Z446,Z3953,Z446,Z446⟩,(R u56 Z1197 56),(R u57 Z2074 57),Z3129⟩,⟨⟨Z612,Z4028,Z612,Z612⟩,Z1406,(R Z2273 u124 124),Z3390⟩,⟨⟨Z795,(R Z4127 u124 124),Z795,Z795⟩,Z1554,Z2476,Z3641⟩⟩,⟨⟨⟨Z264,Z3879,Z264,Z264⟩,(R Z1022 u92 92),Z1860,Z2788⟩,⟨⟨Z485,Z3972,Z485,Z485⟩,(R u57 Z1244 57),(R (R Z2166 u105 105) u122 122),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z667,Z4048,Z667,Z667⟩,(R Z1494 u89 89),Z2341,Z3458⟩,⟨⟨(R u65 Z840 65),Z4145,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1585,(R (R Z2562 u49 49) u58 58),Z3691⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3908,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1102,(R u37 Z1906 37),(R Z2853 u120 120)⟩,⟨⟨Z529,Z3992,Z529,Z529⟩,(R (R Z1335 u89 89) u92 92),Z2223,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R u7 Z722 7),Z4067,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1511,Z2370,Z3521⟩,⟨⟨Z880,Z4167,Z880,Z880⟩,Z1635,(R u56 Z2648 56),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3805,(R u1 Z44 1),(R u1 Z44 1)⟩,Z924,Z1734,Z2683⟩,⟨⟨(R u71 Z366 71),Z3939,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1167 71),(R u101 (R u71 Z1999 71) 101),(R u57 Z3010 57)⟩,⟨⟨Z583,Z4015,Z583,Z583⟩,(R (R Z1393 u89 89) u123 123),Z2243,Z3341⟩,⟨⟨Z771,Z4107,Z771,Z771⟩,Z1539,Z2430,Z3593⟩⟩,⟨⟨⟨Z161,Z3862,Z161,Z161⟩,Z970,Z1818,Z2760⟩,⟨⟨Z452,Z3958,Z452,Z452⟩,Z1210,Z2124,Z3204⟩,⟨⟨Z629,Z4033,Z629,Z629⟩,Z1410,(R u37 Z2290 37),Z3408⟩,⟨⟨Z799,Z4131,Z799,Z799⟩,Z1564,(R Z2485 u128 128),Z3651⟩⟩,⟨⟨⟨Z288,Z3884,Z288,Z288⟩,Z1032,Z1869,Z2799⟩,⟨⟨Z493,(R Z3977 u124 124),Z493,Z493⟩,(R u57 Z1253 57),Z2170,(R u64 Z3268 64)⟩,⟨⟨Z690,Z4053,Z690,Z690⟩,(R (R Z1499 u89 89) u125 125),Z2348,Z3477⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4150 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z1590,(R (R Z2566 u49 49) u58 58),Z3712⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3920,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1125,(R u101 Z1932 101),(R u56 Z2863 56)⟩,⟨⟨Z544,Z3997,Z544,Z544⟩,(R (R Z1339 u89 89) u122 122),Z2227,Z3317⟩,⟨⟨(R u71 Z733 71),Z4071,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1517,Z2375,Z3531⟩,⟨Z884,(R (R Z1655 u92 92) u128 128),(R u56 Z2652 56),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z935,Z1750,Z2700⟩,⟨⟨(R u71 Z370 71),Z3943,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1174 71),(R u56 Z2028 56),(R u57 Z3014 57)⟩,⟨⟨(R Z595 u92 92),Z4019,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1398,Z2253,Z3357⟩,⟨⟨Z780,Z4112,Z780,Z780⟩,Z1543,(R u64 Z2452 64),Z3614⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,Z994,Z1825,(R u56 Z2766 56)⟩,⟨⟨Z456,Z3962,Z456,Z456⟩,Z1222,(R Z2140 u58 58),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4039,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1414,(R u101 Z2317 101),Z3434⟩,⟨⟨Z803,Z4135,Z803,Z803⟩,Z1571,(R u121 (R u113 Z2519 113) 121),Z3658⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3898,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1051,(R u37 Z1880 37),Z2806⟩,⟨⟨Z499,Z3981,Z499,Z499⟩,Z1305,Z2194,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z701,Z4057,Z701,Z701⟩,Z1503,Z2358,Z3505⟩,⟨⟨Z868,(R Z4155 u124 124),Z868,Z868⟩,Z1597,Z2594,Z3718⟩⟩,⟨⟨⟨Z334,Z3924,Z334,Z334⟩,(R u7 Z1132 7),(R u101 Z1937 101),(R u56 Z2882 56)⟩,⟨⟨Z554,Z4001,Z554,Z554⟩,Z1362,Z2231,Z3322⟩,⟨⟨(R u71 Z742 71),(R Z4076 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1524,Z2394,Z3564⟩,⟨Z895,(R u37 (R u1 Z1666 1) 37),Z2656,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3784,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z905,Z1724,Z2661⟩,⟨⟨(R u7 Z341 7),Z3930,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1146 7),Z1957,(R u57 Z2925 57)⟩,⟨⟨Z571,Z4007,Z571,Z571⟩,Z1367,Z2236,Z3331⟩,⟨⟨(R u71 Z751 71),Z4091,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1532,Z2411,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z945,Z1765,(R u101 Z2736 101)⟩,⟨⟨Z441,Z3949,Z441,Z441⟩,Z1193,(R Z2060 u120 120),(R u57 Z3118 57)⟩,⟨⟨Z602,Z4025,Z602,Z602⟩,Z1403,Z2262,Z3385⟩,⟨⟨Z790,Z4118,Z790,Z790⟩,Z1550,Z2468,Z3620⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3876,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1019,Z1844,Z2773⟩,⟨⟨Z478,Z3968,Z478,Z478⟩,(R Z1234 u120 120),Z2161,Z3257⟩,⟨⟨Z661,Z4044,Z661,Z661⟩,Z1471,Z2336,Z3446⟩,⟨⟨(R u1 Z814 1),Z4141,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1582,(R u113 (R Z2537 u97 97) 113),Z3668⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3904,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1076,(R u101 Z1901 101),Z2843⟩,⟨⟨Z512,Z3988,Z512,Z512⟩,(R Z1313 u58 58),(R (R Z2220 u105 105) u123 123),(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R u7 Z713 7),Z4063,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1508,Z2367,Z3512⟩,⟨⟨Z876,Z4161,Z876,Z876⟩,(R u64 Z1616 64),(R u113 Z2621 113),Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3791,(R u1 Z39 1),(R u1 Z39 1)⟩,Z919,Z1729,(R u56 Z2665 56)⟩,⟨⟨(R u71 Z363 71),Z3936,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1161 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z3001 57)⟩,⟨⟨Z576,Z4011,Z576,Z576⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2240,Z3337⟩,⟨⟨Z764,Z4103,Z764,Z764⟩,Z1536,Z2420,Z3579⟩⟩,⟨⟨⟨Z156,Z3859,Z156,Z156⟩,Z952,Z1799,(R u56 Z2754 56)⟩,⟨⟨Z447,Z3954,Z447,Z447⟩,(R u56 Z1198 56),(R u57 Z2076 57),Z3158⟩,⟨⟨Z615,Z4029,Z615,Z615⟩,Z1407,Z2276,Z3394⟩,⟨⟨Z796,Z4128,Z796,Z796⟩,Z1556,(R Z2482 u128 128),Z3644⟩⟩,⟨⟨⟨Z267,Z3880,Z267,Z267⟩,Z1023,Z1865,Z2796⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3973,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u57 Z1245 57),(R (R Z2167 u105 105) u122 122),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z670,Z4049,Z670,Z670⟩,(R (R Z1495 u89 89) u125 125),Z2342,Z3463⟩,⟨⟨(R u65 Z843 65),Z4146,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1586,(R (R Z2563 u49 49) u58 58),Z3707⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3909,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1115,(R u37 Z1910 37),(R Z2855 u120 120)⟩,⟨⟨Z538,Z3993,Z538,Z538⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2224,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R u7 Z723 7),Z4068,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1512,Z2371,Z3524⟩,⟨Z881,Z1646,Z2649,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,Z1735,Z2689⟩,⟨⟨(R u71 Z367 71),Z3940,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1169 71),(R u101 (R u71 Z2000 71) 101),(R u57 Z3011 57)⟩,⟨⟨Z587,Z4016,Z587,Z587⟩,Z1395,Z2248,Z3351⟩,⟨⟨Z772,Z4108,Z772,Z772⟩,Z1540,Z2434,Z3603⟩⟩,⟨⟨⟨Z162,Z3863,Z162,Z162⟩,Z973,Z1819,Z2762⟩,⟨⟨Z453,Z3959,Z453,Z453⟩,Z1213,Z2126,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z635,Z4034,Z635,Z635⟩,Z1411,Z2299,Z3410⟩,⟨⟨Z800,Z4132,Z800,Z800⟩,Z1565,(R Z2486 u128 128),Z3652⟩⟩,⟨⟨⟨Z293,Z3895,Z293,Z293⟩,(R Z1046 u5 5),Z1870,(R Z2801 u120 120)⟩,⟨⟨Z494,Z3978,Z494,Z494⟩,(R u57 Z1254 57),Z2179,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨Z697,Z4054,Z697,Z697⟩,Z1500,Z2349,Z3479⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4151,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z1592,(R Z2567 u58 58),Z3713⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3921,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1126,(R u101 Z1933 101),(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨(R Z545 u73 73),Z3998,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1341,Z2228,Z3318⟩,⟨⟨(R u71 Z736 71),Z4072,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1518,Z2377,Z3534⟩,⟨Z891,(R Z1656 u128 128),(R u56 Z2653 56),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z938,Z1752,(R u37 Z2710 37)⟩,⟨⟨Z386,Z3944,Z386,Z386⟩,(R u71 Z1175 71),Z2033,(R u57 Z3015 57)⟩,⟨⟨(R Z596 u92 92),Z4020,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1399,Z2254,Z3372⟩,⟨⟨Z782,Z4113,Z782,Z782⟩,Z1544,Z2462,Z3615⟩⟩,⟨⟨⟨Z185,Z3870,Z185,Z185⟩,Z995,Z1828,(R u56 Z2769 56)⟩,⟨⟨Z457,Z3963,Z457,Z457⟩,Z1225,(R Z2141 u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z652,Z4040,Z652,Z652⟩,Z1447,(R (R Z2325 u105 105) u125 125),Z3436⟩,⟨⟨Z804,(R Z4137 u124 124),Z804,Z804⟩,Z1572,(R u121 (R u113 Z2523 113) 121),Z3661⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3900,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1054,(R u37 Z1885 37),(R u56 Z2807 56)⟩,⟨⟨Z500,Z3982,Z500,Z500⟩,Z1309,Z2195,(R u64 Z3274 64)⟩,⟨⟨Z702,Z4058,Z702,Z702⟩,Z1504,Z2359,Z3506⟩,⟨⟨Z869,Z4156,Z869,Z869⟩,Z1598,(R Z2615 u49 49),Z3719⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3925,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1135 7),(R u101 Z1938 101),(R u57 Z2919 57)⟩,⟨⟨Z564,Z4002,Z564,Z564⟩,Z1363,Z2232,Z3324⟩,⟨⟨(R u71 Z745 71),Z4077,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1527,Z2401,Z3566⟩,⟨Z897,(R u37 (R u1 Z1672 1) 37),Z2657,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3786,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z914 u66 66),Z1726,Z2662⟩,⟨⟨Z360,(R Z3933 u124 124),Z360,Z360⟩,(R u7 Z1148 7),(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57)⟩,⟨⟨Z572,Z4008,Z572,Z572⟩,Z1384,Z2237,Z3333⟩,⟨⟨Z758,(R Z4097 u124 124),Z758,Z758⟩,Z1533,Z2414,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3841,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z947,Z1773,(R u113 (R u101 Z2738 101) 113)⟩,⟨⟨Z443,Z3951,Z443,Z443⟩,Z1194,(R u57 Z2067 57),(R u57 Z3123 57)⟩,⟨⟨Z605,Z4026,Z605,Z605⟩,Z1404,Z2264,Z3386⟩,⟨⟨Z791,Z4120,Z791,Z791⟩,Z1551,Z2470,Z3632⟩⟩,⟨⟨⟨Z247,Z3877,Z247,Z247⟩,(R Z1020 u92 92),Z1845,Z2784⟩,⟨⟨Z479,Z3970,Z479,Z479⟩,(R u57 Z1239 57),(R (R Z2164 u105 105) u122 122),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z664,Z4045,Z664,Z664⟩,Z1472,Z2339,Z3452⟩,⟨⟨(R u1 Z823 1),Z4142,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1583,Z2541,Z3670⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3906,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1098,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2847⟩,⟨⟨Z525,Z3990,Z525,Z525⟩,(R Z1314 u58 58),(R Z2221 u123 123),(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨(R u7 Z719 7),Z4064,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1509,Z2368,Z3515⟩,⟨⟨Z877,(R Z4165 u124 124),Z877,Z877⟩,Z1627,Z2630,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3792,(R u1 Z42 1),(R u1 Z42 1)⟩,Z921,Z1731,(R u56 Z2666 56)⟩,⟨⟨(R u71 Z364 71),Z3937,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1163 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z3002 57)⟩,⟨⟨Z577,Z4012,Z577,Z577⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2241,Z3338⟩,⟨⟨Z769,Z4105,Z769,Z769⟩,Z1537,Z2424,Z3589⟩⟩,⟨⟨⟨Z158,Z3860,Z158,Z158⟩,Z958,(R Z1814 u97 97),(R u56 Z2757 56)⟩,⟨⟨Z450,Z3955,Z450,Z450⟩,(R u56 Z1200 56),(R u57 Z2080 57),(R u64 Z3161 64)⟩,⟨⟨(R Z621 u5 5),(R Z4031 u124 124),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1408,(R u37 Z2278 37),Z3401⟩,⟨⟨Z797,Z4129,Z797,Z797⟩,Z1558,Z2483,Z3645⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3881,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1025,Z1866,Z2797⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3974,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u57 Z1248 57),(R (R Z2168 u105 105) u122 122),(R u64 Z3265 64)⟩,⟨⟨Z675,Z4050,Z675,Z675⟩,(R (R Z1496 u89 89) u125 125),Z2346,Z3469⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4147,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z1588,(R Z2564 u49 49),Z3708⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3910,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1120,(R u37 Z1912 37),(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨(R Z540 u73 73),Z3994,(R Z540 u73 73),(R Z540 u73 73)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2225,(R u64 Z3283 64)⟩,⟨⟨(R u7 Z725 7),Z4069,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1513,Z2372,Z3528⟩,⟨Z882,(R Z1653 u92 92),Z2650,Z3752⟩⟩⟩,⟨⟨⟨⟨Z61,Z3823,Z61,Z61⟩,Z930,Z1737,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u71 Z368 71),Z3941,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1171 71),Z2011,(R u57 Z3012 57)⟩,⟨⟨(R Z593 u92 92),Z4017,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1396,Z2250,Z3352⟩,⟨⟨Z775,Z4109,Z775,Z775⟩,Z1541,Z2435,Z3610⟩⟩,⟨⟨⟨Z163,Z3864,Z163,Z163⟩,Z992,Z1822,(R u56 Z2764 56)⟩,⟨⟨Z454,Z3960,Z454,Z454⟩,Z1219,Z2132,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4035,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1412,(R u101 Z2304 101),Z3432⟩,⟨⟨Z801,Z4133,Z801,Z801⟩,Z1566,(R Z2487 u128 128),Z3653⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3896,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R Z1049 u5 5),(R u37 Z1873 37),(R Z2802 u120 120)⟩,⟨⟨Z496,Z3979,Z496,Z496⟩,Z1288,Z2191,(R u64 Z3270 64)⟩,⟨⟨Z699,Z4055,Z699,Z699⟩,Z1501,Z2353,Z3500⟩,⟨⟨Z864,Z4152,Z864,Z864⟩,Z1594,(R u113 Z2573 113),Z3715⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3922,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1127,(R u101 Z1934 101),(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨Z546,Z3999,Z546,Z546⟩,Z1349,Z2229,Z3319⟩,⟨⟨(R u71 Z739 71),Z4073,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1519,Z2380,Z3540⟩,⟨Z892,(R (R Z1657 u92 92) u128 128),(R u56 Z2654 56),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z940,Z1755,(R Z2722 u49 49)⟩,⟨⟨(R u1 Z389 1),Z3945,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1177,Z2048,(R u64 Z3058 64)⟩,⟨⟨(R Z597 u92 92),Z4022,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1400,Z2256,Z3375⟩,⟨⟨Z783,Z4114,Z783,Z783⟩,Z1545,Z2463,Z3616⟩⟩,⟨⟨⟨Z186,Z3873,Z186,Z186⟩,Z996,Z1839,Z2770⟩,⟨⟨Z458,Z3964,Z458,Z458⟩,(R Z1230 u120 120),(R Z2142 u58 58),Z3211⟩,⟨⟨Z654,Z4041,Z654,Z654⟩,Z1468,Z2329,Z3437⟩,⟨⟨Z805,Z4138,Z805,Z805⟩,Z1577,(R u121 (R u113 Z2525 113) 121),Z3663⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3901,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1058,(R u37 (R Z1888 u5 5) 37),(R u56 Z2811 56)⟩,⟨⟨Z503,Z3983,Z503,Z503⟩,(R Z1310 u58 58),(R (R Z2217 u105 105) u123 123),(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨Z704,Z4059,Z704,Z704⟩,Z1505,Z2361,Z3508⟩,⟨⟨Z871,Z4157,Z871,Z871⟩,Z1600,(R Z2616 u49 49),Z3721⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3926,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1137 7),(R u101 Z1939 101),(R u57 Z2921 57)⟩,⟨⟨Z567,Z4003,Z567,Z567⟩,Z1364,Z2233,Z3325⟩,⟨⟨(R u71 Z746 71),Z4078,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1528,Z2404,Z3568⟩,⟨Z899,(R u37 (R u1 Z1677 1) 37),(R u56 Z2658 56),Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
