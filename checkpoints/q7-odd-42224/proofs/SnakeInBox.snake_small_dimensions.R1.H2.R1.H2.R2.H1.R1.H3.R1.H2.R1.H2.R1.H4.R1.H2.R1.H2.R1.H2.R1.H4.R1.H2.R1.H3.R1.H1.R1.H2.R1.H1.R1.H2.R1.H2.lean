import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94569274638376) (lf 155653) (lf 155653)) (lf 97318524526761) (lf 6510288969) (lf 974903)) (node (node (lf 5435957257) (lf 109964048269376) (lf 5435957257) (lf 5435957257)) (lf 106115691405487) (lf 140202833862871) (lf 3219847)) (node (node (lf 10805813403) (lf 125358687682646) (lf 10805813403) (lf 10805813403)) (lf 8486466157489704943750) (lf 1071984270166769830) (lf 3195211)) (node (lf 127005875298467) (lf 101553901350691461298487312) (lf 9298240007368016167116) (lf 12482723847))) (node (node (node (lf 13221568645) (lf 139649252048936) (lf 13221568645) (lf 13221568645)) (lf 8855301943827497287824) (lf 6241869907) (lf 16980598971)) (node (node (lf 14161240211) (lf 14228676692) (lf 14161240211) (lf 14161240211)) (lf 1581121) (lf 123710025179297) (lf 3260687)) (node (node (lf 12819112095) (lf 139653412798566) (lf 12819112095) (lf 12819112095)) (lf 128107668906121) (lf 7584161833) (lf 3277149)) (node (lf 96218878664867) (lf 102157552558725185994768402) (lf 140203773485287) (lf 15033491552))) (node (node (node (lf 40134926082057) (lf 139649520484396) (lf 40134926082057) (lf 40134926082057)) (lf 104465886920854) (lf 68725718605909) (lf 69826438225983)) (node (node (lf 30238650343447) (lf 116561655005256) (lf 30238650343447) (lf 30238650343447)) (lf 1630403) (lf 6913024035) (lf 3375401)) (node (lf 123708011454623) (lf 1925327) (lf 16040960235) (lf 3539303)) (node (lf 97318390292621) (lf 14832804051) (lf 1085498367919390896) (lf 105563317338136))) (node (node (node (lf 647185) (lf 105565599039546) (lf 647185) (lf 647185)) (lf 137451705688234) (lf 139103322218653) (lf 1040449)) (node (node (lf 1261056275853262856) (lf 15435874383) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 125907571875973) (lf 1062977070778040516) (lf 3440955)) (node (lf 55528088969251) (lf 15906611405) (lf 132507057873125) (lf 3219847)) (node (lf 16040468655) (lf 999917878962077846) (lf 811059) (lf 12215091254)))) (node (node (node (node (lf 1335429) (lf 11274838056) (lf 1335429) (lf 1335429)) (lf 132504104607919) (lf 119311441764553) (lf 7986798647)) (node (node (lf 11879456909) (lf 117660629778496) (lf 11879456909) (lf 11879456909)) (lf 140200686117039) (lf 122610245099679) (lf 3293443)) (node (node (lf 121506572230797) (lf 139652339056726) (lf 121506572230797) (lf 121506572230797)) (lf 57729259970569) (lf 57731273498697) (lf 3178833)) (node (lf 1384489) (lf 132505178579089) (lf 9298226494919463764140) (lf 1597447))) (node (node (node (lf 73735) (lf 11543273516) (lf 73735) (lf 73735)) (lf 3959840787) (lf 14967087323) (lf 16846250171)) (node (node (lf 1286297) (lf 15033983072) (lf 1286297) (lf 1286297)) (lf 4362575905) (lf 123709890896033) (lf 3211543)) (node (lf 12819095703) (lf 8560262138234951729288) (lf 132506789404873) (lf 3318163)) (node (lf 129204227498147) (lf 14698602707) (lf 9372026984762365821102) (lf 15436144742))) (node (node (node (lf 110512261177481) (lf 13087719478) (lf 110512261177481) (lf 110512261177481)) (lf 12953510057) (lf 12839492374438441861196) (lf 140204578693311)) (node (node (lf 47832447049751) (lf 126457259802696) (lf 47832447049751) (lf 47832447049751)) (lf 46734412161093) (lf 15772475619) (lf 3522857)) (node (lf 123708011454621) (lf 1053962173398220994) (lf 16040943843) (lf 3482023)) (node (lf 1062946280693907596) (lf 1761367) (lf 1007733) (lf 10201194520))) (node (node (node (lf 1187975) (lf 12482895930) (lf 1187975) (lf 1187975)) (lf 68723839311931) (lf 139103053652125) (lf 1024097)) (node (node (lf 1777817) (lf 16912449615) (lf 1777817) (lf 1777817)) (lf 7822338331541218279556) (lf 129757943210180) (lf 3522881)) (node (lf 10773096719422698307588) (lf 663631) (lf 130307900350637) (lf 3473789)) (node (lf 12819226791) (lf 5973401685) (lf 2056403) (lf 1597596)))) (node (node (node (node (lf 1335443) (lf 13892911144) (lf 1335443) (lf 1335443)) (lf 106114751766673) (lf 119311441666201) (lf 8523849851)) (node (node (lf 11879587985) (lf 131954281152576) (lf 11879587985) (lf 11879587985)) (lf 140200551866551) (lf 8265145767599913156766) (lf 3482023)) (node (node (lf 990879889489084556) (lf 138553498501216) (lf 990879889489084556) (lf 990879889489084556)) (lf 99135754527527676485877768) (lf 7047274537) (lf 3391829)) (node (lf 10920940892388331929636) (lf 132506252353681) (lf 69826438324327) (lf 1695751))) (node (node (node (lf 1122439) (lf 13892943916) (lf 1122439) (lf 1122439)) (lf 34638307581975) (lf 14967070931) (lf 139105067180253)) (node (node (lf 1286277) (lf 16107044931) (lf 1286277) (lf 1286277)) (lf 106115691323553) (lf 1013431976714698912) (lf 3490073)) (node (lf 1318945) (lf 745551) (lf 128108474212521) (lf 3391845)) (node (lf 1053944579064430763) (lf 1744981) (lf 132507192107241) (lf 16912539772))) (node (node (node (lf 1207006482650996740) (lf 116560447045686) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1384601) (lf 139103053766869) (lf 140204511576254)) (node (node (lf 118208171548823) (lf 14227767375) (lf 118208171548823) (lf 118208171548823)) (lf 55530236715013) (lf 1876069) (lf 3359031)) (node (lf 7084274890716363292816) (lf 7315496973) (lf 1941613) (lf 3252619)) (node (lf 3288719399) (lf 103367511432038939215151126) (lf 1007735) (lf 123155503644696))) (node (node (node (lf 1302663) (lf 123157785346106) (lf 1302663) (lf 1302663)) (lf 1564735) (lf 9298154428528259072156) (lf 8389402689)) (node (node (lf 102815008792731) (lf 117661971955796) (lf 102815008792731) (lf 102815008792731)) (lf 1630279) (lf 108203214782563847118798886) (lf 3211591)) (node (lf 30239724216359) (lf 1712335) (lf 132507057823917) (lf 10201653272)) (node (lf 26941189365801) (lf 48934106505241) (lf 958565) (lf 14228357204)))) (node (node (node (node (lf 1089541) (lf 125355600674856) (lf 1089541) (lf 1089541)) (lf 132503030800529) (lf 977398781112287384) (lf 8255135803)) (node (node (lf 5570224147) (lf 13423370312) (lf 5570224147) (lf 5570224147)) (lf 140200551833759) (lf 123710025212121) (lf 3244301)) (node (node (lf 6375596059) (lf 138553766936676) (lf 6375596059) (lf 6375596059)) (lf 119311039013063) (lf 7047258185) (lf 3408215)) (node (lf 15637815465) (lf 6107603027) (lf 132507192090799) (lf 14228185172))) (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (lf 11437512780695877238806) (lf 16846119067) (lf 139105000063196)) (node (node (lf 954848893111255172) (lf 17046683715) (lf 954848893111255172) (lf 954848893111255172)) (lf 581699) (lf 6913040483) (lf 3178785)) (node (lf 10625756967207516225552) (lf 1679555) (lf 1080992018976014504) (lf 3359079)) (node (lf 59926403964965) (lf 12544308438262711230546) (lf 132507192074417) (lf 92369177608216))) (node (node (node (lf 95118293049477) (lf 126456051843126) (lf 95118293049477) (lf 95118293049477)) (lf 94905178124558541550665770) (lf 139103322218709) (lf 8523849841)) (node (node (lf 1253401) (lf 15033172047) (lf 1253401) (lf 1253401)) (lf 117111747322053) (lf 107598678076773038304280612) (lf 3506487)) (node (lf 15235080355) (lf 14027432077) (lf 62129722662957) (lf 3473785)) (node (lf 7449600047) (lf 122610110881991) (lf 1007715) (lf 138548666662936))) (node (node (node (lf 1695919) (lf 138550948364346) (lf 1695919) (lf 1695919)) (lf 69823216705591) (lf 105785658228184424664121374) (lf 7584096321)) (node (node (lf 120409073868947) (lf 131955623329876) (lf 120409073868947) (lf 120409073868947)) (lf 98531217821735768159698950) (lf 131407143297191) (lf 3408201)) (node (lf 56628540203047) (lf 1712209) (lf 139104127590605) (lf 11543085063)) (node (lf 62125695672361) (lf 53332287332377) (lf 7852564565) (lf 15436316774))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100066832859176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751783085) (lf 6510288921) (lf 8523800679)) (node (node (lf 3288604689) (lf 12885549120) (lf 3288604689) (lf 3288604689)) (lf 106115691405471) (lf 123710025162911) (lf 3227907)) (node (node (lf 88521223397517) (lf 126458199326806) (lf 88521223397517) (lf 88521223397517)) (lf 1646665) (lf 1071983720075411622) (lf 3244363)) (node (lf 127005875364007) (lf 123709085556937) (lf 9298240007368016167084) (lf 12483354682))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (lf 3959873587) (lf 6241869851) (lf 17114816747)) (node (node (lf 1253523) (lf 14362001475) (lf 1253523) (lf 1253523)) (lf 35738356260913) (lf 123710025113761) (lf 3293455)) (node (node (lf 14966595743) (lf 138554572243056) (lf 14966595743) (lf 14966595743)) (lf 8560262142083443769540) (lf 7047028777) (lf 3162463)) (node (lf 102816082665643) (lf 14430150867) (lf 140203773485231) (lf 15301640199))) (node (node (node (lf 79791760533807327459983364) (lf 102266795671606) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1581239) (lf 53332555767885) (lf 115457101795695841518534718)) (node (node (lf 47830836387863) (lf 117661166649416) (lf 47830836387863) (lf 47830836387863)) (lf 1728707) (lf 15504023779) (lf 3408169)) (node (lf 123705863938201) (lf 1794243) (lf 15906726115) (lf 3285391)) (node (lf 130304007577771) (lf 14832836821) (lf 1085498367650955440) (lf 10201096216))) (node (node (node (lf 647199) (lf 12482797626) (lf 647199) (lf 647199)) (lf 137451705688218) (lf 139103053717709) (lf 8523751521)) (node (node (lf 10330573015638421454856) (lf 15436734566) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 125908377247941) (lf 129757943210210) (lf 3244349)) (node (lf 24741763391493) (lf 14832738445) (lf 139104396091627) (lf 3391869)) (node (lf 11745452199) (lf 999917328870719638) (lf 679987) (lf 12483526714)))) (node (node (node (node (lf 1597573) (lf 13087604776) (lf 1597573) (lf 1597573)) (lf 106114751766697) (lf 119311441764505) (lf 7986667575)) (node (node (lf 14026940557) (lf 123158187999296) (lf 14026940557) (lf 14026940557)) (lf 140200686117023) (lf 140202699612319) (lf 3326211)) (node (node (lf 10805813389) (lf 125359358771296) (lf 10805813389) (lf 10805813389)) (lf 99135754527527676485877828) (lf 57731273498665) (lf 3244369)) (node (lf 22542605918217) (lf 132506252353737) (lf 9298240007367613317292) (lf 1105987))) (node (node (node (lf 188423) (lf 13087637548) (lf 188423) (lf 188423)) (lf 1499191) (lf 14832853203) (lf 16846119099)) (node (node (lf 14295474329) (lf 15301640259) (lf 14295474329) (lf 14295474329)) (lf 11806208975238779502624) (lf 1013431976714764496) (lf 3277079)) (node (lf 14966579351) (lf 8560262142083443769480) (lf 132506789404841) (lf 3342687)) (node (lf 102816082649251) (lf 14430134419) (lf 1974385) (lf 16107044871))) (node (node (node (lf 110512261243017) (lf 109963377180726) (lf 110512261243017) (lf 110512261243017)) (lf 12953510041) (lf 123709890978005) (lf 140203773386943)) (node (node (lf 84023517438318590189256710) (lf 131954818023496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 55530505183301) (lf 15504007331) (lf 3244331)) (node (lf 123705863905425) (lf 1679437) (lf 16040943787) (lf 3359091)) (node (lf 129753983303820) (lf 48934106488855) (lf 958563) (lf 13892780056))) (node (node (node (lf 1302673) (lf 13893058618) (lf 1302673) (lf 1302673)) (lf 68723570860077) (lf 9298167940976811344076) (lf 1024065)) (node (node (lf 1269787) (lf 16913129596) (lf 1269787) (lf 1269787)) (lf 8412634141899923931268) (lf 1892455) (lf 3547567)) (node (lf 10773348923200854310916) (lf 647239) (lf 139104127639725) (lf 3359103)) (node (lf 16040452263) (lf 48934106603545) (lf 1859795) (lf 13423050824)))) (node (node (node (node (lf 1597587) (lf 116559507521576) (lf 1597587) (lf 1597587)) (lf 132504104607917) (lf 123709622493385) (lf 8389615675)) (node (node (lf 14027071633) (lf 138551351017536) (lf 14027071633) (lf 14027071633)) (lf 140200551866543) (lf 9371950412022486253726) (lf 3547567)) (node (node (lf 1302559) (lf 139653010145376) (lf 1302559) (lf 1302559)) (lf 99135754527527676485861384) (lf 57731273269289) (lf 3424597)) (node (lf 10920940888539839889416) (lf 8265082710607389065360) (lf 110621361578709332567638062) (lf 1105999))) (node (node (node (lf 1237127) (lf 116559775957036) (lf 1237127) (lf 1237127)) (lf 11437260579116744491030) (lf 16846151899) (lf 139105000063196)) (node (node (lf 14295474309) (lf 16107724912) (lf 14295474309) (lf 14295474309)) (lf 106115624206496) (lf 1013431976446263456) (lf 3522841)) (node (lf 35736342700049) (lf 876623) (lf 132506789159081) (lf 3457381)) (node (lf 1053944579064422562) (lf 51132995625029) (lf 132507192107217) (lf 17046683655))) (node (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 12953395353) (lf 121510733455517) (lf 140203706269886)) (node (node (lf 118209782161559) (lf 14228774996) (lf 118209782161559) (lf 118209782161559)) (lf 46734412128261) (lf 59930162520133) (lf 3408183)) (node (lf 1335331) (lf 14027432133) (lf 68726792478821) (lf 3375481)) (node (lf 4228259887) (lf 103367511405016791359471638) (lf 974947) (lf 125354526933016))) (node (node (node (lf 1433735) (lf 125356808634426) (lf 1433735) (lf 1433735)) (lf 35738356244535) (lf 1826911) (lf 925793)) (node (node (lf 120407194837147) (lf 123159530176596) (lf 120407194837147) (lf 120407194837147)) (lf 56630687899719) (lf 108203214755541699262988326) (lf 3227975)) (node (lf 56628003282983) (lf 1695943) (lf 139104396091597) (lf 1277959)) (node (lf 62125695688745) (lf 5973401625) (lf 958549) (lf 14362574934)))) (node (node (node (node (lf 2483101701) (lf 126455112319016) (lf 2483101701) (lf 2483101701)) (lf 132504104607889) (lf 1008925627771322520) (lf 17114833147)) (node (node (lf 10109185075051814371347) (lf 1695811) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 7084410014100092207262) (lf 123710025212113) (lf 3162383)) (node (node (lf 4228112407) (lf 139653278580836) (lf 4228112407) (lf 4228112407)) (lf 128107132035271) (lf 7047258153) (lf 3473751)) (node (lf 1044931881915957384) (lf 5704933395) (lf 140203907735783) (lf 14362001415))) (node (node (node (lf 22541666164741) (lf 126455380754476) (lf 22541666164741) (lf 22541666164741)) (lf 11437512784544503480342) (lf 9224371956933029675162) (lf 16980476124)) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (lf 680003) (lf 7181475939) (lf 3178789)) (node (lf 106113677910173) (lf 1794253) (lf 1925227) (lf 3408231)) (node (lf 90671650296583557193433100) (lf 12544308436063486623812) (lf 132507191877809) (lf 94568200896536))) (node (node (node (lf 112711552966797) (lf 131953610063926) (lf 112711552966797) (lf 112711552966797)) (lf 94905178124558541550665754) (lf 123709890928797) (lf 8523849793)) (node (node (lf 18143619768329) (lf 15034081376) (lf 18143619768329) (lf 18143619768329)) (lf 125907840344261) (lf 107598382910851810972958756) (lf 3522871)) (node (lf 15235113123) (lf 14832738501) (lf 68726792429645) (lf 3506553)) (node (lf 11879702699) (lf 999917878962176198) (lf 1007699) (lf 139648178307096))) (node (node (node (lf 927837191354318982) (lf 139650460008506) (lf 927837191354318982) (lf 927837191354318982)) (lf 69823216672799) (lf 123710025195735) (lf 3162371)) (node (node (lf 837756402579759250) (lf 138552693194836) (lf 837756402579759250) (lf 837756402579759250)) (lf 127008023060679) (lf 1071984270166999238) (lf 3457353)) (node (lf 88858040197222780681601030) (lf 62127843418185) (lf 139104127590573) (lf 11543830572)) (node (lf 62126769446957) (lf 5973385289) (lf 1040503) (lf 16107405424))))) (node (node (node (node (node (lf 1106053) (lf 102265856147496) (lf 1106053) (lf 1106053)) (lf 132503030849709) (lf 5973286937) (lf 8523800631)) (node (node (lf 5436088337) (lf 13893107776) (lf 5436088337) (lf 5436088337)) (lf 140200686117051) (lf 140202833862815) (lf 3252619)) (node (node (lf 10537361549) (lf 131955757547606) (lf 10537361549) (lf 10537361549)) (lf 40136939708425) (lf 1908841) (lf 3260747)) (node (lf 6715398561535624495238) (lf 132505178579145) (lf 8855504637150434525356) (lf 12885426183))) (node (node (node (lf 1613957) (lf 102266124582956) (lf 1613957) (lf 1613957)) (lf 3691405347) (lf 6376087635) (lf 17114816731)) (node (node (lf 1286291) (lf 14362894422) (lf 1286291) (lf 1286291)) (lf 35738356162593) (lf 123709890961617) (lf 3326223)) (node (node (lf 12819095707) (lf 139654083887216) (lf 12819095707) (lf 12819095707)) (lf 7969930299079227113608) (lf 132506789404901) (lf 3211615)) (node (lf 129204361732267) (lf 14698586323) (lf 140203773452463) (lf 15301927012))) (node (node (node (lf 79791760605864921497911300) (lf 105565330604086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1499305) (lf 68725987057749) (lf 140204578824415)) (node (node (lf 47832447000599) (lf 123158724870216) (lf 47832447000599) (lf 47832447000599)) (lf 1859779) (lf 15772459235) (lf 3424553)) (node (lf 106113677893777) (lf 1925315) (lf 16846266603) (lf 3309935)) (node (lf 96768634470540) (lf 14832804037) (lf 1085497268139327664) (lf 13087473688))) (node (node (node (lf 647215) (lf 13087752250) (lf 647215) (lf 647215)) (lf 137451504222362) (lf 121510330736797) (lf 8523620417)) (node (node (lf 1261056276323049480) (lf 16107044943) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 125908377182341) (lf 127558718603460) (lf 3211583)) (node (lf 55528357437477) (lf 15906480269) (lf 132507057873069) (lf 3416479)) (node (lf 12819226795) (lf 1777753) (lf 111830139851395718072385586) (lf 12886179904)))) (node (node (node (node (lf 1204359) (lf 109962437656616) (lf 1204359) (lf 1204359)) (lf 97318390276241) (lf 123709622509769) (lf 1693418338862825560)) (node (node (lf 11879456905) (lf 125357211287616) (lf 11879456905) (lf 11879456905)) (lf 105015911309487) (lf 140202699579551) (lf 3350935)) (node (node (lf 14832378013) (lf 126458870415456) (lf 14832378013) (lf 14832378013)) (lf 99135164195684672269221896) (lf 7584161895) (lf 3227987)) (node (lf 57727112241161) (lf 123709085524113) (lf 1957999) (lf 1597575))) (node (node (node (lf 319495) (lf 109962706092076) (lf 319495) (lf 319495)) (lf 34638307680279) (lf 16846135515) (lf 2072701)) (node (node (lf 1253509) (lf 15302418532) (lf 1253509) (lf 1253509)) (lf 12953575601) (lf 8302034753247350751392) (lf 3375385)) (node (lf 14966841503) (lf 8560262142083443753096) (lf 132506789388489) (lf 3514795)) (node (lf 129205167055019) (lf 14698569875) (lf 62129856946225) (lf 16107233392))) (node (node (node (lf 6198790635083801870468) (lf 12214460470) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1581225) (lf 139103322218715) (lf 140204511707358)) (node (node (lf 84023517546408279781031942) (lf 138551887888456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 55531042054213) (lf 15772442787) (lf 3522861)) (node (lf 123708011454617) (lf 6241755205) (lf 15772442795) (lf 3391859)) (node (lf 129754184654988) (lf 52232641470535) (lf 958547) (lf 116558433779736))) (node (node (node (lf 1433745) (lf 116560715481146) (lf 1433745) (lf 1433745)) (lf 68723839311917) (lf 8265136760400524181660) (lf 8389533793)) (node (node (lf 50031738707987) (lf 17046683727) (lf 50031738707987) (lf 50031738707987)) (lf 8412670170696942895236) (lf 57731273482311) (lf 3178821)) (node (lf 1368103) (lf 778319) (lf 139104396091621) (lf 3383707)) (node (lf 16040583343) (lf 6510288983) (lf 16779067602) (lf 1278031)))) (node (node (node (node (lf 1597603) (lf 117659019165736) (lf 1597603) (lf 1597603)) (lf 132503030833297) (lf 123709622493337) (lf 8523833403)) (node (node (lf 14027202705) (lf 139650862661696) (lf 14027202705) (lf 14027202705)) (lf 140200551866527) (lf 1843297) (lf 3383707)) (node (node (lf 4228128799) (lf 126459138850916) (lf 4228128799) (lf 4228128799)) (lf 114912455614661) (lf 7584161893) (lf 3473749)) (node (lf 10920940892388331929608) (lf 1728595) (lf 132507192090855) (lf 1695879))) (node (node (node (lf 1368199) (lf 117659287601196) (lf 1368199) (lf 1368199)) (lf 11437512784544503578662) (lf 14967070875) (lf 16980590828)) (node (node (lf 1745053) (lf 16912449603) (lf 1745053) (lf 1745053)) (lf 1597507) (lf 1013430876934635680) (lf 3162395)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 1049465172316979368) (lf 3506533)) (node (lf 1417261) (lf 102762974726248130400632900) (lf 132507192107185) (lf 17046757502))) (node (node (node (lf 112710479126669) (lf 123157516910646) (lf 112710479126669) (lf 112710479126669)) (lf 105565331456152) (lf 139103053766813) (lf 1148555359906676926)) (node (node (lf 118209782210711) (lf 14362001487) (lf 118209782210711) (lf 118209782210711)) (lf 55531042021381) (lf 59930430971973) (lf 3424567)) (node (lf 2617548835) (lf 14832771277) (lf 59930565189677) (lf 3408249)) (node (lf 7449485359) (lf 103367511432038939215052822) (lf 974931) (lf 126454038577176))) (node (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 34638576148527) (lf 69825498701915) (lf 925761)) (node (node (lf 102814874558611) (lf 125358553464916) (lf 102814874558611) (lf 102814874558611)) (lf 98530627489893313900199942) (lf 108203214782563847118569510) (lf 3342663)) (node (lf 56628540153895) (lf 1827023) (lf 139104396091565) (lf 1278087)) (node (lf 35737416605737) (lf 53332287332425) (lf 8389566565) (lf 15033663584)))) (node (node (node (node (lf 4630585349) (lf 131952670539816) (lf 4630585349) (lf 4630585349)) (lf 7084346957107568115856) (lf 1794139) (lf 16980599019)) (node (node (lf 1237139) (lf 1597519) (lf 1237139) (lf 1237139)) (lf 9371810785588483047582) (lf 123710025212065) (lf 3211535)) (node (node (lf 6375858207) (lf 131956831289446) (lf 6375858207) (lf 6375858207)) (lf 128107668906181) (lf 57731139051561) (lf 3490135)) (node (lf 32438747504683) (lf 6107619411) (lf 132507192058031) (lf 14362402902))) (node (node (node (lf 40133852209157) (lf 131952938975276) (lf 40133852209157) (lf 40133852209157)) (lf 12819292327) (lf 1810525) (lf 2089087)) (node (node (lf 30238247673875) (lf 13422420040) (lf 30238247673875) (lf 30238247673875)) (lf 811075) (lf 6778806307) (lf 3309861)) (node (lf 123705863954589) (lf 1925325) (lf 7315742763) (lf 3457383)) (node (lf 90673421238059478307651620) (lf 12544308438262711230532) (lf 1085498367919587536) (lf 100065759117336))) (node (node (node (lf 918828891648401540) (lf 138550679928886) (lf 918828891648401540) (lf 918828891648401540)) (lf 105015911211163) (lf 139103322218701) (lf 1040497)) (node (node (lf 48929945346057) (lf 15301640271) (lf 48929945346057) (lf 48929945346057)) (lf 125908377215173) (lf 107598678058756990325784612) (lf 3359035)) (node (lf 124256223805603) (lf 15906480325) (lf 68726792429613) (lf 3539321)) (node (lf 11879702695) (lf 999917878962176150) (lf 1007667) (lf 11275567144))) (node (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 96114251527134608856825886) (lf 140202833862875) (lf 3187075)) (node (node (lf 981871590655615122) (lf 139652204838996) (lf 981871590655615122) (lf 981871590655615122)) (lf 7896134315035445444742) (lf 1071984270166999206) (lf 3490121)) (node (lf 127004935774371) (lf 53331750363153) (lf 130307497500845) (lf 12214255623)) (node (lf 62125695639569) (lf 48933972287513) (lf 974951) (lf 16912711804))))) (node (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 132503030849705) (lf 123709622509781) (lf 7986798679)) (node (node (lf 10805715085) (lf 116561118134336) (lf 10805715085) (lf 10805715085)) (lf 140200686117047) (lf 140202699612375) (lf 3285391)) (node (node (lf 14832345243) (lf 138552827412566) (lf 14832345243) (lf 14832345243)) (lf 48933166948361) (lf 7047274597) (lf 3342667)) (node (lf 8486285992611741450374) (lf 132506252353741) (lf 9298240007368015970476) (lf 12886007872))) (node (node (node (lf 1105927) (lf 105564659515436) (lf 1105927) (lf 1105927)) (lf 3691405331) (lf 6376087579) (lf 17114816699)) (node (node (lf 1745043) (lf 15033172035) (lf 1745043) (lf 1745043)) (lf 4362592289) (lf 123709890961569) (lf 3358995)) (node (node (lf 14966579355) (lf 139654889193596) (lf 14966579355) (lf 14966579355)) (lf 8560226109437932765320) (lf 128108608659657) (lf 3277151)) (node (lf 102815948431523) (lf 14295916691) (lf 8855513644349823500462) (lf 15435874311))) (node (node (node (lf 110511187435657) (lf 12214362166) (lf 110511187435657) (lf 110511187435657)) (lf 1499289) (lf 68725718556749) (lf 140204578824383)) (node (node (lf 47832446984211) (lf 125357748158536) (lf 47832446984211) (lf 47832446984211)) (lf 1613893) (lf 15369789603) (lf 3457321)) (node (lf 123705863938193) (lf 1925339) (lf 15906726059) (lf 3457393)) (node (lf 129754184655018) (lf 990910679573217476) (lf 974965) (lf 109961363914776))) (node (node (node (lf 9961593105864873607174) (lf 109963645616186) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35738222026797) (lf 139103053717661) (lf 1024113)) (node (node (lf 10805780631) (lf 16107823216) (lf 10805780631) (lf 10805780631)) (lf 8412670172896167502018) (lf 129757741859012) (lf 3440961)) (node (lf 55528088969221) (lf 8707854109071898083468) (lf 139104127639781) (lf 3441021)) (node (lf 16040452267) (lf 48934106603593) (lf 2056419) (lf 1278019)))) (node (node (node (node (lf 1335431) (lf 11274936360) (lf 1335431) (lf 1335431)) (lf 132503030833321) (lf 123709622509721) (lf 2056315)) (node (node (lf 14026940553) (lf 126456722931776) (lf 14026940553) (lf 14026940553)) (lf 105015911309471) (lf 9371954918371161194702) (lf 3416479)) (node (node (lf 14832345229) (lf 131956428636256) (lf 14832345229) (lf 14832345229)) (lf 99135754527523827993837576) (lf 7047274569) (lf 3375445)) (node (lf 26940786647049) (lf 132505178546321) (lf 69826572574823) (lf 13422878792))) (node (node (node (lf 581639) (lf 11543371820) (lf 581639) (lf 581639)) (lf 30239992635415) (lf 14832853147) (lf 114852565098911132447113276)) (node (node (lf 1745049) (lf 15436636262) (lf 1745049) (lf 1745049)) (lf 12953575585) (lf 1013431976714764448) (lf 3408153)) (node (lf 8191210140627843104918) (lf 647245) (lf 132506789388457) (lf 3375461)) (node (lf 1053937981860438178) (lf 8043744303020015894674) (lf 111225344864161882050265136) (lf 16912449543))) (node (node (node (lf 7379454317793297612932) (lf 13893025846) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1581209) (lf 123709890977949) (lf 140204511707326)) (node (node (lf 118207768879251) (lf 139651399532616) (lf 118207768879251) (lf 118207768879251)) (lf 46734143692805) (lf 8634112179769926238370) (lf 3309873)) (node (lf 123708011454609) (lf 7315628109) (lf 9224444023324234498218) (lf 3539315)) (node (lf 1433647) (lf 103367511432038939215151174) (lf 958515) (lf 117657945423896))) (node (node (node (lf 1695889) (lf 117660227125306) (lf 1695889) (lf 1695889)) (lf 1423205656265465914) (lf 9298167940976811278492) (lf 8389533761)) (node (node (lf 1270064574955216914) (lf 17047347326) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 8412670172895966150788) (lf 108203214782563847118798918) (lf 3195205)) (node (lf 30239321546787) (lf 909391) (lf 132507057823949) (lf 10200743943)) (node (lf 1450033) (lf 5973401673) (lf 1024117) (lf 1695900)))) (node (node (node (node (lf 873787397950718084) (lf 123156577386536) (lf 873787397950718084) (lf 873787397950718084)) (lf 132504104607913) (lf 123709622395033) (lf 8255266875)) (node (node (lf 7674638256168252833928) (lf 13422362691) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 140200551833775) (lf 53332690051105) (lf 3211529)) (node (node (lf 6375612447) (lf 131956697071716) (lf 6375612447) (lf 6375612447)) (lf 119310502125765) (lf 62129454227529) (lf 3359063)) (node (lf 10920940892388331913224) (lf 5839167571) (lf 140203907735787) (lf 14227767303))) (node (node (node (lf 1630343) (lf 123156845821996) (lf 1630343) (lf 1630343)) (lf 11437512784544503578646) (lf 14698569883) (lf 16980590812)) (node (node (lf 1745029) (lf 16913031292) (lf 1745029) (lf 1745029)) (lf 565315) (lf 1859683) (lf 3277083)) (node (lf 53330676293657) (lf 1695949) (lf 1080992019110232232) (lf 3539301)) (node (lf 59926672416811) (lf 12544200349672429731908) (lf 132507192074449) (lf 10470227992))) (node (node (node (lf 112711552868493) (lf 125356540198966) (lf 112711552868493) (lf 112711552868493)) (lf 1531963) (lf 123709890928845) (lf 1040509)) (node (node (lf 6715326495144419672198) (lf 14362992726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97926090784102505085681668) (lf 107598678076773038304280644) (lf 3473719)) (node (lf 11476983971) (lf 15906513101) (lf 68727060930661) (lf 3449251)) (node (lf 7449468967) (lf 103367511432038389123694614) (lf 974899) (lf 131951596797976))) (node (node (node (lf 1695903) (lf 131953878499386) (lf 1695903) (lf 1695903)) (lf 34638576148511) (lf 69825498701855) (lf 794689)) (node (node (lf 120409073885339) (lf 126458065109076) (lf 120409073885339) (lf 120409073885339)) (lf 98531217785703672605851654) (lf 108203214782563297027211302) (lf 3375433)) (node (lf 56628540137507) (lf 1958095) (lf 132507057627309) (lf 11275395112)) (node (lf 26941055115281) (lf 6510288981) (lf 8389566549) (lf 15302099044)))) (node (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 8855234388183685070992) (lf 6376104027) (lf 16980599003)) (node (node (lf 1269907) (lf 14227767363) (lf 1269907) (lf 1269907)) (lf 9371806279240076607646) (lf 123710025179345) (lf 3244303)) (node (node (lf 10805829783) (lf 138553901154406) (lf 10805829783) (lf 10805829783)) (lf 128107668971721) (lf 7584161865) (lf 3539287)) (node (lf 10994736881380318601250) (lf 5839151123) (lf 140203907735727) (lf 15033171975))) (node (node (node (lf 22541666230281) (lf 138550008840236) (lf 22541666230281) (lf 22541666230281)) (lf 105015642742935) (lf 53332555817045) (lf 8523735103)) (node (node (lf 47830433718291) (lf 13893173320) (lf 47830433718291) (lf 47830433718291)) (lf 1614019) (lf 7181492323) (lf 3211559)) (node (lf 123705863954585) (lf 1794255) (lf 7181459499) (lf 3506535)) (node (lf 90673421238059478307602444) (lf 121510330785989) (lf 1085498367919587504) (lf 102264782405656))) (node (node (node (lf 918828892453707908) (lf 139650191573046) (lf 918828892453707908) (lf 918828892453707908)) (lf 104466155389082) (lf 123709890863261) (lf 1040481)) (node (node (lf 1261056276323049494) (lf 15302516836) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 117111478853765) (lf 107598678076773038304034852) (lf 3391803)) (node (lf 24741763391523) (lf 13758931085) (lf 59930162339885) (lf 3187075)) (node (lf 12819243183) (lf 972895731106496662) (lf 811091) (lf 11544002604))) (node (node (node (lf 3288473609) (lf 13087801408) (lf 3288473609) (lf 3288473609)) (lf 106115691405495) (lf 123710025195679) (lf 3195139)) (node (node (lf 981886983952621714) (lf 123159664394326) (lf 981886983952621714) (lf 981886983952621714)) (lf 8486430125394151096454) (lf 1044962122311188646) (lf 3162443)) (node (lf 127005338427555) (lf 62127843385361) (lf 139104127393965) (lf 12214919222)) (node (lf 91882494649641645491191824) (lf 5973385241) (lf 974935) (lf 17046929534))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170c2b682170dfd16a650380cf13b21fd428287ef0fd216a41c58323065600844b085bd0b860d741a489fb0ffe24d44ff49fb811a1fbc3f487750cae19843fe87e51292085c4fd804c92c31fbc3f487750b3a166c3ff86570cc21ff43f28949095612d409189608b5327643fa80cf0a0a1fbc3f487fb0a2a1fdc26184fb09fe07ac2d486670ffa2524504c61b0c6d281e06789d90fea1414504838b0ff6145428687f70ff2130c5034a09819e141450487f90a1a144428387fb0fba1fdc2b085c50b7a085c2cb853d0fc9282606785050992281e50184fa940b158c2de4a038b2a16843fd8a018cba1ffa4ffc47d0c9927f605787f093f7053425a49f9874a0f1a4fbc20700f527c62b084c509c1276633987fb13b219dc3f249d993b219a43fe49ed8bce193a4ecc9d90c3627b24dcc94f1371276606789d913db197c3ff49d993b2166c3fc850712821fda4ecc64f0a0a1fbc3ba8289051601ec09085bf0b8615b41c787f70a321faa067c0cf0bf617f430087ff0ff21f844ec87f50cee19a433987e50ffa1fec14389b38c3626ca4ecc0cf0c021f842ff87f30bfa1fe42fd87ff13b212043fd859b0c9a194c30d82870dff1ff407dc66b0fc9033e3f787e90c1a0f9406787ff0cc2197c32e86570fca1fd43fd87fd0dfe27c43f589f70f6e0ffc1f987f10fe611641d1847b078e03ec16c89ec93ef27c43f5838b07ca1fbc3f4814d096a25244fac61d13e7158c31a49f18dfe0f943f787e907f60fbc20287f10fe61edc22c83a308f605341e380fb096a0d4c4f6c61d06911bfe1f286ff0fe2116425784ab029a0e2c3db84050fd51bfe1f283ff07f61edc4f987ea819f18341f287ef0fd2033c3f983ed07e60fbc1f487f50f6e1fac3f889ed0dfe27c422c87fd0cce19ac3fd87e513e70e2c0a684b293e312bc255814d07161f944f7c6750ff527b62f4893508ae26e616c83c68dff183406787f307da1fd41f487f107e61edc37f87fb0cce1ff422c86368dff11f43f787e901f61ff4335824f0fc9048610d820900f503ee22c86330ac61bfa067c3e50fde1fa409087f507ee19cc33b866908061fc43fd87e50ffa1edc1d1861b019e121c07d893f8ac625f249dc38f00f503ee4a7834913720f1a067c61b07461fbc3f483dd0c9a19440678597050a03ec4a7843b0c661bfe2b9834882430f943f78775090204843fd86750cce1f943fe861b0c9a19440f6828b00f6053c25984af071a116437f412187ca1fbc3f48775127e1f9433587fd0c361934328859f0b2e252425784ab024224ea49fc3e50fde1fa43ba89ed126a1934328859f051624fc03d49ed87ca0e1c25984ab029a115c3db83ff0fe1276632e87ff0bfe18043f987e1090219d433387e50ffa0a1c4ec46ff8fe20fec3f541e18122078403d467d8cfa1bfc19a43b38bca0ecc26b49eb8be212e426c40fb824a03ea4e3c63b0c6e158c2b989c693d30e5c1e847678b3e081c2e147138ece1d5c38949e78c0a09e411b428d851a01ec078828f04c50a360d1828c93cb0b7427049e385f60f8a4f0c0b50f6d277e26384e293bb1c0419a428d851a09824edc26710f1276630d865093af0a4c14a807a93ab22342b6889093a7120432849d184f222524e7c5e907b927360d38264939718843138926934f0a044d3453d8cc21ffa100c20100f506fe3ee80a90f7106ee0dd81bf0a7a067a4e4c61d138f187c1a449c58716105c25a49c38cee19d448749c185120a2c03d49bf898613824dec551087a18ca4ddc20f0aea17120a8c4ab096a048c0a849b986ba0d6c31949b78b3e01ea4dac61b0c6526ce2cd864e93631a443ac47698e921da24d7c2dd09c926b61f2860c935712e428384dc93530a1c32749a7850601ea38ac7330e921c524d2c1df024201ea4d1c37106e60caa49bc9370e6126863b28730933f0a14131499d8aea18d24cdc3e913330e5c1dd49978ae2084c1c585c48417265c105820f1121265e4138217107926562bd863493270eec4c8c94b0ea922864508016931f1e64469807a931b21943c180169317093c12888069313085c2e1498789ce0d6c31d4985824e03f24c1c6d10eda1ab24c0c067066a1a743b0870092ff119c31b497d8c3618d24bdc3a307bd1b6e34986da8ed71db43b549798c4217b24bbc7390ea525d626380a7016e005a36ac7570da9171e2e585c712e705d4278497188be113c1a4496f87e6230a4b6c3a307b51abe3b286ae92d71d2c2f249698b7216d427149678c1213c42f0823892cb093440646a58dea1a36033868d0d49258e0a08961829e01ea4afc44f096125762b884e28ec71d943b1495b872212c24acc9550ea5255e30484b902ca05d426c84f10e5e1ce63b6873892ab1db436846858006019c33f87610d391a0e00186850d05254e3a4873292a30ea41f146e98d261ba24a7c45108c60d224a6c3e3017608da4a5c7650e212526226845d0691251e21e83b8928b000c19a86830ea21c0a4a1c3970c1a1d543478711077125062b68634927f0e440a784b2927b0e4410c85c28d17000c346868a92770e4403d49398cd6220249bc7650ea9097612e81c8926b188c31283489267051c09e807a9263219c439886d059a0ed21a2c345002d0ef60ba84f10bc208d21dbc3b70b9a0ef2497c45508d20d22496c3d10bc608da495c3ed08061f3a494c2dd078d) (q (ReplayFast.packedGroup 6 0x126c24281210b81293e2f4864c9497292c291850f1035293615f82c10645292e40685111191017e4e0805e94930a5c14c807a948f27043284a458e2e1d4a521c37706e2170a520c39707a528fe29684e0947b130c5164a3b8c4e219449a4a398a9606ba51bc1a7038919ee3af867b000528d61388234945f02f4070499193220ed2516c59b09f528a626585ec8e0f1ce436043358e0e0cd2513c4b90a1625d451584d8944317d42ee85e10c5e1ccc26c4a13897e13044a24445888a0ee2501c5db0771272606080bd0d09271e1668a288e2717dc3178713077126e6062860b046d26c617984f292870844101807a8ed316342e047338ed21cca359c61b0136250c47e46938d261aca4a1c3e5080a26e4467469d8d3a019a497c4b909dd1d5e0a685e9082a12d41a983c68e97186c04d870191fa02d43ff46d1824e03fa363c05b03951a9e4d886c68d231a44363469592b21832340c7530c1903b60ed81b08137186c04d8895117623bc4e480ed124a15cc50181fb8cee244a076c61b013619d444a409b8c36026c12688208137186c0fd891b0a3622ec47789c90696188443d861d0c1e03b404d816510821ffc2bf8a208137093c3ed83ff0bf2090c42f86010c1a1d6434886c7032e026c0c840ed8c3622ec47789c90c3a1ffc47788bb125e28844e3857f124a07e4420409b8bf222e43d988ed0486093c42f87db044618040b8816f007e00ec1ff860d0ea61a5435386d10e96284c11b827700ce1a74340867f0e02000c1cd809b01da179425d83348e630d5c1aa863a8e2317fc4a141fb8c3607ec46788bb11de27242f3857905b6139a362c7570d891a3e29284e283f7186c45d88ef139207ec48d85790c3a289a0fdc51903f50ece2fc8a2d0d1e1d5430685d30baa137438a83ba83f7186c388885f0766208416685f9117623bc4e48243048e22540fd87da8e23186c1d9882107f60b342fc88bb11de2724300860d0eaa1a3c3888731146a2494517884102ca156426f4a2f8afe28ba51ac2cd07f6186c30085f90c1a1d543478711117623bc4e48573145d0ece1fd82cd0bf2186c310887b048a217c11186010c1a1d4c3aa86950d1e1d2c39887110bf2183c1dd83b70bbe10f41d98a338aa218ea518c60110bd1c0e3818334945f0edc21e863a945b17e4388873114490fd605487fe83f701040fd804107fa23bc45d8a030c76244c21e813707ea0394357c6af0e2107ee2a885730afe249442081fb02ca065c26f8a2b93421b0a514c4b909ad289e31d892f0ffd125e24b80de944b1374511c5df07750fd61fa82cd076d2886497863a943f0b1c1db4a1d8082039250dc5fd124128662fe83fb142f143c30649b98c3622ec47789c90c3a17a44dc470582c6065a343c3350d0e1c1250ac05b0399284e11180bd01821804001867f0d021a740338a1182e209d411a4a0f8bd20b6420483c6941b078c0ab81b28d631cb435849498bce13144a4863294170b842724a078c5e176426c4a038c7618d430e894893f7130c17d852709fd27663048175046926ee015802d047125d62858175032125860ba85130325253e4e3863506b6272238bc76d0e2d09fe13f8262878b027c21780fc8097012c2f987f10be21fdc2f787fd0fde1fa44a782e3139218dc02585f30fe20f144a7c04b0be61fc42f887f70fd21dd44a7897509cd253e02585f30fe217c43fb85ef0ffa1fbc3f485670af20d244a784f98c3e18da067c4c305ba149c272404b8eea1fa43f780cf0a0a27643fa804b0fd6147c3fd850f0ff214643fb84c309f20e1c4b087ff0a461f7433087e50cae085c3fe856d0b7e16544a48349136f187c31949618b3624d427d864d09020bf227cc0cf00961fac28787f90a321fdc261851f0ff627643fa85050fde1fa43ba84f90fca19843ff859b0b7a13ec2b782fd126a16a6240864c89f3033c02587eb0a1e1fe428c87f70a3e1fec29187dd13b21fd428287ef0eea085c0a885c50ffe15b418cc6570ff9012e4ec87f5019e14143f7877500961ff433386570cd61fec3ff87e5071605443fc8511062f09343ee41518b36170c090828b00bf1214329404b819e27643fa804b081a14143f787e90eea017c5038319062e0c042648a03140a1fec28a87f70ace138202fc0cf13b21fd402585050fde1fa44a48a090ffe197433087fb0fca017c3fb856d0c66179c30f84e105b60d2202fc38b0fd21fbc4a485050eea146c28387dd0ff226ec10b85c30b8a16742b9834900be258c258405f8fde1dd423f84a100f6012404b805f00460c9c27c819a8097033c4ec87f50a0a1fbc3f4804b0ff6145428687f70ff2199c32e87fd0ffe186c0a889490c6d0546261856709c5012e02580cf13b21fd428287ef0fd21dd41c581510b521f9433586610ffa1ffc4b08949095612d4242847d03c20d242b985bc92c3165c50245a98a0a1fbc3f48775042e04843ee81410a2212cc25a87f9090a1ffc32b87fd1292158c2ca85bc82a314143f787e90eea170c2e2854112c21fe418085070fee15bc2b683490ffa11ec32b866b09661ffc3f28141029e26da025c0cf13b21fd428287ef0fd21dd450385a90ff2143428885070ff61f743fb838b06460cac16d804b00920d244fd8151042e17142b687fd0cae1ffc2cf847d00f6050425941518fde1fa43f281510cd625243fe49fb8b7a) (ReplayFast.packedGroup 6 0x2c3d04ad1910a2b42576c50311c52ae60058ab895d700ac01480e095d30c3c26e8ae793421be2572c16509b1169e2a085a6826f04dc3fa46eb909e005400580130f111ab638b86ac8887252c1db441f8022002405c4335887e110c19a4117818a0e5c1f586d30db2252c358871d0772038406f8799083e00fc08b813908f21bac35c4ae38d121bcc17b4ae18c1205d428584b909e52b7e28e82cd14492aee0058aba95bb026c31b4adb8e9618da23bc5750c7511d623a8477130104d601f813501c92b6601d819295af20c441e8573158f002c5634ad580261d3a569c39b07712b4600a801300161d92567c79910dd2af64358abc959701040704abd95962af2566c0a50ee92a9628e8aa4959718dc31d861d0c3e15fc0054ac98222029407f4ac7802600543a34ac585f613ec2f583da958701341924ac184f2181411189e7155608d255fc01500261dc255ec6370c76187430f857f15770054009898c9573005400987508f4300543d04aab82e22aaa55bc71713721e6413884730ca1067613a819c955705bc4e4498381c2260c4f34a51859e0eda4eec16f02be064a352c36b0d4a0be24cfc7df04ce1f8a4b7c4e509c60d7417448bb82ca065a2e8c605046906761118171033a08d42e88258916f242c28d88169167229c46c879f0d0922be1c884b4915b0e442e248a9834e2a4400a48a584260aca450c8bf0802236a44ec77107e61d8244cc79508061dc243fc62b087521263ed8405119d20ae415896f0f8d20ae1f784050f9d202e26285ec8fd3011c1c78096851f03c4147825e8f8b0a443d2c62704c10846313899e8407080c10889a700f603c412f40f981f20d0a3d0c0130ee91d0e43587428e2317cc38847998c162aaa00bc7ad002d1e563d0880a8f1b1ec43f447718ee21f123c4c77f0f111d963c387648eeb1e6445047618f3a1d823afc7a90ebd1d463ba87508e9f1e943a7474d8f6a1d323a4c7770e911d1e3bd87468e7b1e3c39e43498f2a0d22396c7930e591ca60138728858300dc16042b58f160ad2180c37306010bf61b982fc85ff0dcc17f42f986d60be217bc36b05ed0bd61b582f485f30ae417c42f785720bda17ac2b905e90d263c68348802b00541a4400b80160d22009c0130691005e4598016901722a400b47e9916e005a3e2c7c5002d1e2642480168ecb21fc00b4761914a005a3afc8af002d1d463f480168e9f22b400b474d9176005a3a4c80b002d1d1e41580168e7b226400b472d913a005a394c789002d0d0e1a1801685830b0400b42b5856a005a161c2c3002d0ce619c8016857f0afc00b42c5858a005a033c72900cd000e394800287431d441d046f38ea21bca391c76113b919fe3b0867e8ddf1d84377469b8ebe1a6a35ac75f0d691bae3af87228d931bac36446cd8dd61b3234fc7650d3d1b7e3b286de8e3b1cb438e46fd8e5a1bf2386c7490e8d1bee3a4873c8d471d2437d45e58e9e179234fc74d0bc90e8638683a080cf1a8c033469b8d36019a344c69f00cd000e3448002949b0dd45284a43948629324e4c02b139128962fc8a2494270af4509471187d21c424a7c2bf129d255e285895695570fac555475788ae1d5a4a4c2c512912ad61098a68938b05344e2497190d625c24f5c50713d528662f98a18933717cc4cd49e78446279a4cbc52d132d26ae2f889aa82f700b40bd43a185760e822c9c36f0b2511e61b6847885af0adc16b404580520112021c02900850be601782f885ef00bc17b42f5805e0bd21c0c3690701033601580cc819700ac0654aa985222aa20f0c37703c10ba615f82e8809b00c4026439386e20e4a06bc03301ad061e01a81868b4f0ddc2d34185806a06121d7c2c3075d0b9e15f82e685d70afc17542ed857e0bb2267c2c5099d124e1ba849289230dd4248448f86ea123a180c2c106010bf616082fc85ff0b0417f404f8062013a51cc1e714710f1608383c4956712e42784ab190ea143c4334aaf890212ba556c2fb09f52aae1cb80c507a11a8635080669553189c32a4aa7818a08e233fc67f00052a96166830e954705d40c94aa18a36148448b49538352071a3b6c75912a6137a36ec76d0db9269604889a4953f179c27e4a9d8a46183254dc48115330e2c20684aa952f12142588a958b76194a4b5c76d12d5081610a820500f52a4e0d38260952318a41304a8f83520572546c3e907fe1f3a545c42d08521942544c033006a0902543c6670cae2492542c5410c992a0e1aa83610b812a0652886531382086c1c885c094ff14643064a7994f229a253ec2850ca529ee2a885c094f3189c142812101e2098a53bc59b0b7d29d6033869b0ebe1ae249ac5a10c9d21961ba837109651d0e3c18865126a21ba350c7430d4129ce2cd89ed145928c62fd8a3094e30fdc1ff87d094df10b4217826294db17fc300885294b715dc2e04a4d949a296a177c2bf05dd29ae13882b294d30a14159497190ca25c43f14a678a52166c2e14a6582620aca531c5970aca170249ac40d1269298624e814f12c627042cf865294bf270403d82030565273e240840d139e194252ec0bb047128d60b68a348e270e5c3894a5b8b8617141b0854106912966215842907b5286e2fd8a1a948f0d6c1aa8322926b12042598355071a24d45234a57858e0c8a52ac37706ea213c40888e30ca6294e13889d894a3))) (q (ReplayFast.packedGroup 6 0x165c2cf8baf157601ec412835d0ade0c9c43980490a0e12e45df880497871204437839707d217fc242847310d61e0c4338bc302a221d417983cf0e2e2f163a98a18978721ac3c18391070e270403d8a3b1783167c3274b2b8e86195c43d866b10c2199c43b866910e221ac3c18b2b07220e1c4e08b7194761942595c65710f619ac430866710ee19a4438886b0f06170c2cb859f12c625c64b884b0959f25dc27a47438cae21ec33588610cce21dc3348871171621ac3c1850500be2b3c43385330716299c296880510ea21cc2fe84b9165609c414382891382210c4b1817516e2256c259874307ca105c30687bf0ea603144aa823a96e3195c43d866710ee19a44388b8b08fa1204325886f0b820fa45e04b2b8cce21dc3c1886b0cd221c433588610cae21ec02f8acf10ce14b4439838b14ce21d425c85fd0a6620142828b8b165611cc242847d090221bc1f48b710b822f065d78825177f2db45dec9a10eaa18325d7c86b14c62eba5b8c3e9097217f43c1886b0a0a2e2c3c0886310d216342cf807b00fa093c30687bf0ea61d5438b873913422c3c2788b0313d605cc0b380be965721ac3c186530b2e167c4b189711619017e10d81210b72017a567c66b10c22b3c12787be959f0fec282865710f619ac430866710ee2e2c121824d10862014300860d0ea61d544aa87170e72252c4d08763165621cc2928875159e18bc2ee860f0bb22dc2567c65710f619ac430866710ee19a4438843d0fc605245674b2b87f6195c43d866b10c2199c43b866910e22e2c4358783059a2da426f843d02ca1f8c412814916552eee4ad843d0c5d2ee614489628d0b05c40b78684976f062c0704bb5858e0f1a5d9c609018a0fc41798bb307a6178c2ef823916ee13ca5d9c6090e3e1c6c36d86fb0472178427943ab89020f6c1f085e90756035c094865087af03144dc85e307ad1a76377869c9763178c1e945538aa605844a24baf8aee2aea573c4d715ce0c2a5d6c94b07692eae22b8a3a97530e541dc49ed8b3627b4281412b87be0f6c095809d01ad2e9e16384e0974b0e5c1e74ba387460f1a192c4dd00720c925d0c0bb07c12e7e2ef84ee973b1ce4277418f831e03925cdc7bf01561f8a5ccc61f08a218da55ecabd10492e5e2c6864c972b187431a4b93872e0ee41e78b9192961c62553c175154d1c5626b8715076924c61cb83b11716219c1f38930971f029c05b898c971b0f4435680de971717cc43680b50fc52e262b68635129e179c2704b878e3a1cfa373c6e705552e163a58b1c9707210c309885c970317541cb839b09e62dfe33f86f105e927de0f189f696fb2dec549878c96f703d41314b6593722d943cc49f782ae06ba10cc21913ed0c961638324823f047c06b4b7982ea276427a8b778df61b5a5aac3c705d7009417540c38aaa2d5205fc0c3017e1a122acc16503f2156451346ef844a089c33f4307860e007420183f700860b5c377869696eb03141f9823b0db2255438e875307a217343064a5b842a0e2452d4b738bd20f6a2d1c5a30c9d2dc6304817509e21634582823487b328f42cd83d896df0104289860902ea25844ee8239032a058c0fb89c896db15745724b6b89fe13ec357c1eb03090eee1dd86af01c10f661ec865296d30b3428e8b6789ae177c1da495d898e25725b2c71d0db12d5e3fc80b116ad2d8e3f080b10f1126661f589989447288c26b4b6184ee09d43444b5f8ade158455d43ad875a17b25aec0a50e992d6e18a85bc96b3244c46789090716103425a4b578ff202943af4b4f89862572567c86b0f062b3c5a78a9696ab12ec5724acf88e6090c2408acf10852d4e01d80e0959b02c4566422984520e6c34f4b5183ae07540c84b2b914a0a244e08b2b12b528461118a10969f256c4e04b21844603045904b4d8bbe13ca597c1970cf719ec59747038b2e188c32644bd8e0612f43414b4b8ee61f9c4c04b499342252c16a816714491b3e11189d883ff1b3c0ff4b47810603921ccc39907692d1620288c096871fd405280b10f292d0601f80e09377279c420477d93761df2581c4bd16052cfe261852709c52cf65758af913012cee46e88ab0f46260259cc3a90bd92cde31b863b0ae6158c30f8af2966b2ccc341870580761c1254bc2b3152e0482599c15f02de0642598c235155608da597c6bb02d52cb624084b086a3131c273405186a20142595c48508fa01ec0298ac8965300ec0b38196964f02c43c64b25832e05540ca4b2380b60d9a590c277046d2c7e47580150016004c3c647a191a61e8255fc61f0c3a1f2c0058abe963b15b43194b1b8c3a187c56acb1315a92c660fb8196962f0e1c2584b158aea15fc5884b138ada15e4588c8e7002a002c009801695ab245c46f8573002a002c56a4afd8aea2bf2587c5ff13d12c361c584b0961720f42b6883896131fec2b687f6960f07bc1594b0584e2193a581c16109b12afe3e5861d0c3e2afa343ca150029112634384488037064400d819496030294058877095eb01040c9484795ea088c4234aff898213ca57ec57b122d2bee16182c50bd91c86391868787720d341dd44498d0e1c842244af985760adc1dd4af78af618e253aca7502712bd615d82bd12d52bce408800b002a004c3a4443f873210fc1dc4a3f85b628fa578c4d9032212dc0b684fc95df01d403582208f43) (q (ReplayFast.packedGroup 6 0x158c37540cd8d421aac0664bcb8082038a280c50109f6179c26589a90d5e06125dfc56f0ac22c7a5dcc5f1177d1b9e2be84e68d8b1b1437348bb8a3a22ea5c0c5770aca2c7a43fc0f710fd0aee15d8b80973f189c3118625149d162e1b983770a01160e2c1833d0b152e062ef8b808d3b00a434e4b79856e2ee2511c5f9144524b6305892c8d0b00b434243bd8c120ef25bac60b16e902fe01580be96db18245bc4b698bf22da223ac36d08e92d2e3038b9e897b173c25e43d98a4a0f62595c7ed1695075e2bb81d68317149c0c54b158bea2db24a9c56912a5271e28489c696272cac4d1468f89861a3a51fc56f147d2c3e1f48b0e8d4b00bc3524ad796162b5a1ebc52907ad2b3605a8acc960302a45804b0b8ad62c5257ec56716252b1e57e8b0a957720c45634a4f90d62aea180c629149d0bfe01b8300802700dc17f400b91de002c009469d807e00ec34e45e593721b6c2f24bc98ad618d2399c7330c5d2ece0ba85131765004e477801500261d325e3c56b0c752e7e38b8739173e0f4a5e1c5670c690bf601b82fc978311a431d49b18a1212e44d8437d86fa0c4a5dcc2cb05a225125dbc3af0bd92ed6227843a938f17e44e34baf816a1fea2a4c5490bd92d365a683d2975702d43a84ba78c42098a5cdc3c7014e0afa5b8c765014a1f925aac2891781198e33187da969f0ddc1ba864c967302d43f24b2b866e0dc41b9802106451ade35086b7130203bc30b825a929f15b44a786350bce139a55cc47d0c4a1942010c02105dd1fbe3f78ab895630e8c203845916a9293e310862b163d28f60f281e902b928ee3128b3894430dcc1ba8377149e0f8a4e2c3430ec20b04019895092e30d24009801505860b043b0848107c60f6c20780d6927715944a946bf976e08e225ec5d70bc21afc30644bb897612f2205c0d3081625ea434c1910f071a9c30647578b2e26a23a1c61b02a226cc090828902f51afe49b84d88d5f1694144864e8bbb14945a745d988d215cc31c449f839a07142b281b28277051409d43d78b2a132455642318b2a132427e41d7841e285209dc13b00f5062e26189fb0d5e2ab20bdca6702a224ea0aac525147905462cd864d025a193a02fc66b0cd221c433388770cae21ec02f815110c221ac3c1815502420504242865302f6165c4b8415582a21544430878310d60554159417b90d60e1c5b8415592c6167c2e084a30ca505462a88861171621ac3c18271050e0a2c14489c1108604844b18391115a18042e085050b1a166c325887509660f94306875312aa1ce41de824d1009017e32b887b0cd6218433388770cd221c443587830e8621b40aa88750b3605ec138828705160a244e088430242258c03e839102a2288402f85c114ce14142958873175e219c402882502ca062c4ad8bab0c99062e3008b8b0f02218c4348473090221bc1f7860d0ea61d544aa8717134224b426c84df018e03242f082d10d0a08d20bdc59b171621ac3c186530c9e121423e848114761d5c090886f070e1efc2ff815100be170453383f30a0a14ac4398baf10ce0bf4402882513da01040b2816d0c1a1a9c0c941558f0621ac33488710cce21dc33588610cae21ec3a1886d09d62cac43789c510ce0bcc1f78ab10bfa2e2c30687530eaa1d6c4aa87170ec61bf40c585d90bba11cc1e783950bb618bc21e815506f2127c5da830a82ab1e0c43584eb165621bc1f78b8b0bfa18343a9873905e61c5c1e785df09de13cc0eb839f07aa1d544d089550f02218c02f887309ae27ac16881550cfe1afc0bd823107ae2e6a2eec74310da195c43d866b10c2199c43b866910e22e2c43587830ca609c414382891382210c4b1839112b612cc21e84150c5e1efc2ee89b88bb31d0c43689c5031620143ad86fd0ea61ce438b878310d619a4438866710ee19ac430865710f613ac595886f10ce0bcc1f78ab10bfa2e2c2c6859f09de17644b184b70bbe12e421e83cf10e611cc29784b106f216cc5d3830a83171d4c39c87170f0621ac33488710cce21dc33588610cae21ec2758b2b10de219c17983ef156217f40c5858d09de13d42ef816d02ea0f4c42180bb050e09020c5c78310d619a4438866710ee19ac430865710f613ac595886f10ce0bcc1f7818b10e6017c1c88387138228ec327405f90d61e0c5108b5f0b7a017c2e04b5f90d62d7a510c47d0896194c5dc84b0831706243ad86fd0eaa26843a9873909d62ac443385fd0cd6218433388771716134425c89eb0a6a2db4279818b104a0c4410983790b8527163c1886b0cd221c433388770cd6218432b887b0e8621b42758b2b10de17f45c58413071628844e284ab096a1efc242847d12c60fcc090859f0b86170428285330a5a2ebc4028873104a2efe0b28a4d977a27aa510c66710ee19a4438838b0e8621b4209878310d619ac430865710f62e2c21e84570896298451d8abb0966165c2428a4d024215845d78a4310e620942828533097220140b28b6d14421cbc4aa864f135209c44ec884296571204203896d05fe0e2c2598a6109551d0e32b887b0cd6218433388770cd221c443587830e86086c09089c10282121432985970b7625c22ecc7530eaa1ce43b184ef0bb218ba3a1c7430cae21ec33588610cce21dc3348871171621ac3c18b2b090a11f4240886f0bfe0fa45e1838b14ce170c2e288750602) (ReplayFast.packedGroup 6 0x12ac5548459146d0a7646f81650a0a213c300828f11de162c14e88bf0a52238c0ba89eb12ae2ee439787370c7e0f944aa86c9155208cc0c980dd0f950a7630088df066e0c0c32c88d315620a7446b86b107de1d6c306465987f60b343b6860c8b17197c46d429d88b20a721e2c06f0a0a06c41b988eb13ee213c30083c50c1a195c33483e511de236c55487cb07e60eac46b43c580ee23ac4fb884f0c020dcc1ba83770ea625541e2865711de1f14329886b04e22d3c11182350bce05b4281429d86e20dd425584b1080e10541f2813111ae0a743e543c58ea625540c483cd04ff213c3e28a55044621aa03cc37506ee0f12037c1b100ee239c13f806f11be146c2a8834106e20cdc1bb85c303de084c418858902ca162c47185fd13d61cdc4d086c90eaa18340cb83e500f200e44d188a08b17237c28d818906e60ddc280858b11de05b42fd865f11b621a403cc37106ea0f9432c8459095501be03b818911ce0cfc03c806f06e20ddc442866b0b8623ac585821c84ff06c403b88e7067e2bf447588a904fe06241b9837106ea0ddc32b88ef02aa1f1447185c30ca621ac28882b1050e213c1118a550cd2255446d8753135a2192554c14d10c928f64d089c693ef0dd41bb866b0cae221447783c5850e194a03bc077102109fe1b985fb0bfa23bc0aa88e283630cfc1a085ef0be22b54475407780ee23ac12688a880ef06c413f824d048a01dc427428f8c362d3a03bc88500f201dc1ba837704560a6c554427f8c42099403b83c50c6d06c62a8833f00f20d041478b0b15ae2b540d881af13ee00440ad827f147a2042554c65314fb19844774a3d8c42093444282038cc2080a13fc37306ee2bb40b2827f110a07d41ba83770cc217c44778a271552213a13fc50b097205943108373067e01dc1b8837506ee29f4477860313d6197c39788db12aa1ce411d80fd04c609fc138884f02ea2ee411984f307ca02ec1e583e111ad28de46983ff0f9522a633588848f8b0dd41bb8a7c8cdf089c05e82388cb7090c442465991a60f941fd8b13117d0a3e473828f11d6195c4778627169d0a3e475837300f20d041bb886b036606c4008815702b619ac442828f15d90f3632b88ee851f23ac2b888df0bea12e412688110a16184c03b824f04861f2c06b884f0446195c4778811109e05d42fe84eb06ea0ddc3298a55144209c436986d711ae1a7c37d8b75079a13ca12fc46908aa005211dc14908c212c2106c4610c6d080e1bb83750c9a23ba100c00f034e08341018201051e097c11d428d8cb2249432d889084bf08142bb81c88477069c10087c5150e0a32100c00f034e08344548203001e069c106825f146e269411d8201039603c45ee423b841a069c1468203047619bc2bb81ca8cdf201c337881c84bf08ec146800f034e0834549825f0c4e03c410081c5040a28f2315cbb3119508ee0c48be08407069c10681cb041a069c00781c50406069c3158015041a2f5c078820104760a345ef8be1815209525efc7c50cb108ee11d800f0c5600542b2820d034e22a4448423b8cd60a32119c23b0bae08ca110c1c502ba077411046598cde196444a4bdb87d62f6a5eec36102212f6e1cb80c507a52f662f085d304690a3610681a7001e18ac5ec8bdb051a19cc33a8bcf0c760724230820311152f6e4918b0b0c7607242308203138622425ecc20d034e18ac0e58bcf170122a610181c4851b19d432e88930f4a249a106c62b00b60a344544201801e28dc1068200979724dc4d54a3d903a196441049cd8ad2273214ec0c517950a360d3800f0c56016c0298015134e275c2668bd70c5204941468a3d05392f3e2bf856b002927362be8014936f18d41b086368ba309e42e8457b8af626da315c0f70c562732298c53105d11e9614287a485030a0412f4bcd88c22b72421c05b039103b65e6885d01da05244214b838c4e2d5252fc5c306ae16fa079c01307c503b607980ed1149097608281cc81db297c079821301da1dfc42789a700a6044412e80f70aee15943754a5f81e603b423b885d0efe213c5e78a5f0222014c5c14bcf81e603b423b8bce94bf03cc076847710ba1dfc427812517b6297c5ec4bdb80a62b2421a895b108503ce5e6885d01e6086c03580ed0efe213c05a80a50cae217c53c82b30cd221544ad83910902192423e864b075e2b242e085ed00aa150c3754bcd81da2f325e9c2cd07f6288a079c0ed01e621745e6c63b150215cc375861f179903ce427877f01e62e0e4e08bd881e703b43bf884f056604845c1800901e62f3e42e80ed0efe213c32b866910aa2a5c42f40f38c762a042b986eb00ba03cc0884b83814a2d8a540c5630c751d162cb86528e27019c3a241ad8c520a040d6826083cb179c32840ed8e262f4c086877f109e02d45e7885d17b229e4076833d068e151c2a58a8108d503b60d880ed03ca0aca389cbd31046041c05880b5015202943de8789179e21745c1871308be210a389c7130dd52e0e5e7885d089e210e33488548e272174428843d068e13345eb846b10862e0c1358bdb07fe2f642cb854f0b521544389885297b7188c5ecc65710bd2f3e22a8469179d2f5e314826497ab15842714bd397a60d842b286eb089e21542ba866910b92f4e109810f03992f4631580f704c52a462a38a90979f1bac30e8bcd8c6e18d42ec84550d57)))) (q (q (ReplayFast.packedGroup 6 0x1fea611c4b90a162b92610c39707d20ee2037c10f08aa01bc41881a90395307e42e8245103d008e01182e896c7208c3f080a504022d8a066c02b01992c9e0528b2694070104291819686c70d8c0e644498892280a5a1c7f504022d0a00bc0a50162005a186c30d0626143c17c4abd8c6e188455e4a038b92280a60ec1f51175110e221875494af295c1da4c1b88d230662b9863a982f15fc5684c1588d211545684c138c4218da608c03b01c92ea62f6843d17511cae26284e28d1711a42bf8638808b1a5c022434f8d161caa1a6c34d069e136a607c40314e21f32606c00b08aa1ffa605c6f105ed30260be819a935b13144d642eb85d62e8a603c0a90fbd24be283892e89bf0b1c4cd44db89b6172c26f4c0184c230041324c0586ba1612601c83f04d22092600c12501f92ffe06883e097fb158c3d04ba182ea144427a896705e22e82559c17515652fee0ba820297ef059c5fb40438036010a4d4c45113512fe6015802d04651cf62b58157053a1cf25fbc2d509b92fd641c82cd10592f2e50c82cd17952fce18786a38d461d625f8c5f30be223d25f7c9e907aa0bcc46047078e0e13d25f6c437075d2fae25c850b16292fa616e852d06452f9e2f785f112312f9605487e497c702a43fa4be181521fc24fec0a913f92f7e05487fc97bb18d431b89b7121e158c22a8962946f158c51b4bd78c4218d2056c2f30fd5011e01880468147028c056876495c70dac5714bcf805600bc520879a971315b43474181899606025a7c0a7016e2bea54bca970ca12d162318a60962700942724a61853a00545304aed8cd619dc4884ab18c46189400a4aaf8cd619d44914aa98ad2139a54fc38f14cd24d63118934952f123403d4a7d8436171232ac625090e195253cc625090e1932530c1570ee1295614e8157002a1d3a3e2c29d0f89025604a85be8303060427f4a4984e216342398652808f011c03d4a3788aa002a1e2c637136e18d43ff83c510812886203814908b62aba4ebc59b13ad27de1ff8b4493af14ac54f85a8939b168426485029383115423486ea935b159c27349a988c6258a07bc0f712c50cde1d88169066d269e22a863691df188c47749a582ae005a4d1c40d096525c614e8157002a1d824b1c157053a00543ca42e58a46146c46342e385ca0b8c4a7c3491293055c00a82be9287055c00a829d0ebd24ce2318579136923be2d089a891d7131c2f6450185f6166c294850091cf086c1c78a4291c70e2c46fc59b0a5216f246dc0150e79235e29185211195234e32d86510c9e123445fc59f00f522a63a5897e914323cc23087f09137244c23087fe910b18dc2b584550f4121fe08d80e290d7121c4a848658b3613f2427c60910050dc63118b1e84bf0e8c1b8406f80de097a100c06f040120c60378bce902301bc4e647cb80de253a3e2c06f12e105ee037817a827701bc09d474380de1d0a3c8c06f1711086603782188d0f01bc343478380de2a5a3b6c06f1285005603780148d7b01bc4d2465b80de2922318c06f13ad174603789c08b1701bc530447580de29e2102c06f04090486037812088cb01bc4a4445380de258a205c06f134d01ee037807a879b01bc49943c588aa15ac005437790ba182c4834375804a0f1a1b9c4330bd90dc620489288683113c1d4887e867f2b1c41f857112450cde47d87fd08ca114c58f416988ce114423187ee8007000c35e8168859704140e542b185e60f3a14ec0b10fdd08ee01c819480df01bc333823a851f1a1411c423b80de08ec33988da84770a3c44288eb067e0d041b88375066e08ea147c67500dd09fe21e8710847f088c11a4157814a1fba03bc157030901be03b85ef11d617cc469806f047e18ec47784590b1506c62f483e280ef0ddc1b8806f11ce16f403b81b111d60a3c53e41b18cd601da03cc175046501de03788e706e20ddc44280771022085c2e04077910a01bc473833f06820dc41ba833706ee196c03c88db0b8201dc42786010a0a0dd419b837704fe0a7432b88ef0ca62e7c13882b10446219411a83e512aa06c214ec5e706e60ddc0b6817515d909fe5a783cc83631d4c0d840798cd223ac03c823f80de25f2101c2230ba106c611f860c80f3197c4774077847623aa037c8e7067e154403b8189036201bc28280790ae22bf4292883111d619ac442823f06e20dd432b866913ee23bc46d87c504fe21ac36989550c2609ac3b187530c5e183421e83e5095501e603781b100ee239c46f8079110a0a74418816504050a7603c888511ce0cfc585866b170108fe1b9837506ee17ec2fe86010bfe23bc471884f11ae194c5a78a210bce08fc281420391be0d0419b81b50b12080c33b88da84070b2c0fa85050aa20dc41ba829d0f96080c45f865911a6116420a84aa84070dc41ba8417095618c4101429d8596141414e88d307fe2ee432c88e30a5222fa165c5fb051e23ba14ec37106ea116425583e50826101c45f88d7008217fc3c188ba80f3237c473806f0a0a06c403b8551067e0d041b88375066e0f1456b829d00f223bc3b688e30a520b2c11dc23b0fdd0b2e0b288bf0bf61964469889b0f220dcc1bb88db114218343a9875d0eaa1c5c36489a101862b9426f84b70bbe0b2c281816d0322064c0f881f700820c1423a87cb079e102c46b476d80f223bc2fd837106ea2ee432f83e511b6) (q (ReplayFast.packedGroup 6 0x19ac3d887fd10ba241c1ff85f30c02088c5768aaf090224dc092860f0c4a188c3238b1f08be152c1c387c5153204c41e686bd0b8615dc2b788cd03d2141441f89190c1a151c3aa881f1742275c48f4125926e12043d8864d03da165c14d83cd024a152c1e28b1e926f274c55c803306e11f162a583870d7a17021e2c3a9176905660ac862700be2ac20acc15900be21e20acc15905260a543358aed155e1ec43fe89070b5218c424083c48cf319342cb8aeb0a97117c58b43c5879a256c22789cf054f165c3e2415982b219ac48342678cf224920fdc267078904de330813703f604dc330866b124e09065e687fe83d717cc28c860d126e2f4a0c3c5730fdd05664e98aec826f287c4f4854b151219d42ff866101360fac1cb83c904e20ec40c381370ca2193c23987fb1366167c0ac80bb17190566120824502b1061e13886610bfe026c1f58397076219442398187054e2e320c3c2711572193c1e480bb048209140f58c59030e26cc3fd49c1936e270431a4a898a9609c43308a8901362f345e789c293831504575454b96fa198404d82710ca2193c2a589c104e619dc43849c18cc2026c4e04b7d8cc22f3404d82710ca2193c2a587e104e61f8a2a5cba704c210d44db854b15d70d245dc49c18fc218dc31a8541138105660c3801102b217b421883ae93d3287c33a866b0ffa2df43358aeb07d609c406c8aed1087188c3128b1f0c4e179c49185ff0be61ec41e483b1070e31a42398645090a210c05d89e90e2e1d4c306850514be16f410c8a0d83c6207c28d8918908708ac3d88241183e09140b68a0d18d6210c51f883f123207d40b2851b10d12df633587fd0cd62bac1f5827101b22bb402ac9230bfe17cc3d883c9076222fc036806b028e0e44328864f157211cc2cb859b163e247c22f8055115e1064024881f0a2218343a98717161e02ec632824095d719ac42e866b04e621e455883c904e20ec43fe8b7b01622df250fcaeb04e609c46378a1f10a631c433a890498e31984544809b179e1fca50fcc6f0cea09c4330809b0cee287a5e7c5d91412193c54585971773055c5dc4a1f93a62f3c48749ad943e26b2637c66b120e31bc33a866b0c4a188c58f8271124631c45764c738ffa117c4884c7180661ff2637c6770cd6241c13889d312212bae33a82710cd62bac4e182710cd631bc558890710de28244db863514de158c4b84c6f84e219ac5758ab10cd609c433b8911179f194432789b7090e165c4b14aeb9562274c4838905136e18d45048563089a25c2558c61b0c4e21e2356c3eb07922f3c3568aea9147235445149a58c46189414e8ab1134931b62428645040a1702019c4810ca631a42cd803301e531a61c3845f18d1210e2bb8205108531ae22f8387083212d41e681dd0306297c2e0856f0a6931a632984b10b3e0f324e7c3cd08be256a079c4810bd2273c0794c6786d62e9446a48bf8ca2193c24288be98cb061c62cc01102b22eda024c21900912b2622f80551591261621a898496bb08040588b5c980702c460787609147228c3cd898096f7189c5e88b7b0c9e09841d78a3902b617b25abc0b115f526fe4df89df16ad276e31389d2929f00c401a819a8aa7188431a8637136e30bc4a740498092025a25dc5630fdd0996314826487330e6425d84dd0aa6135a1afcc0304da276a011c35f0045308616d8c58873311041cc4b9d984218ea4a7c56318611b1629985c286eb0034002877082f32e743a94177846a08dc0bc817713910ca61ba83c705b2253a047c2dd06520c8c04780b70099151e02086c484cb151c1324c63885a18743d084690fe11b1613386c498c30d7431d4c018ad63002627cc4f102530ae2f4861d0c3e30aa62fc223137131763f987e117661fe2362c1f50d8a22ea62dc61d0c3e18ec2b987a098b315bc2744709883a0b8a34dc69b0e120e0262bcc5311f52ec60628bb098ab02d43ef4bb192aa1c5c5d84c53816a1ff25d8cbb1137131461ba8b9a989f02d43ee4c4d816a1fe2625c0b50fe90b46168830e989321b4623c7f104022b325eac4c517a930d62ba8c3498570b8c1e346ab8ae61aaa610c573157d2fb605788fa8ab7143c28388c68a9b156c26b44cf8a9a056c26740a181422fb25dcc29d002a2bea589cb1312dd0b4e16983b6974317e45dc4ab38c122e8232cc5190cb1142e2fe850a8b93182455944498b9211225dcc5091855179630585e48cb317c432c450b8a162ee25f7c60717dd12ee15e84ba97ef17e45fb4ab38a162aca607c5f318410f9e30383e695c700bc57149b18c0e26c22bdc4550af52efe24a8c0e935311644d4433f89a20cfa5c0c5751701078e2b68bbe80ef078c03b4c458a420652621c03301aa01ea2edc6ef046d11262ed844897bf2f7c3ec4c4189c625bc2be85690539005e00b87fa8d7315d45eb46b58aa216f2077c0ef0d6a1ae261fcc290fa530062c2854704ca027c6004c3d8af22aea46dc157053a236a39ec82d10621cf2619c99f187230ec31b8c330c6930ee30e861f0fdd30e622e857f0c7530de2a88634986b118431d4c338ad630c622687ee985f11846094b27814a080405887608e0f2c9c3fe402d80820652014c02f005200b43838194985b30943eb4c2b859a12e436f89a104b2271c0dc84dc985302a43fb4c2785720af427743e7872e0f9c1584c258152) (ReplayFast.packedGroup 6 0x195c490475f84861d7a3e2cc4d11ed1d7e44787f9016a02a447b80310fa91d3e3a780a90fa91d3e4478031016a23da3a3c6250c46250a3a2c5610ade0a72399c81106a11ac62fe850f05e61ac2368c9a10ec6281a2a4c669112503363528175019910d60af816312890b7e21a86d0823f17d45f5855d0e6502ae47c80ab0ff5032e11c82350236032a073c6230a92193a04ec0e7013a047a16cc2df05b225222d1c6230b451cf61a48015053a055c15f82c3078d1cae0fe81948e4b184c4b547218ad6305a38ec0c5072e1d4c38b83d30f321d743498955047226e40ba8171023a2d04571428f84462c8414747139342252c56f46e9811a0c9a016c51300591b663f2856318291ac6062871705922d2c52483d48d5b0e3c2e1469b976623c2314c6290bd901ae03584850e8a087a345c451168919e631289fe8c8f102c54842818276068c140461997ca1f0230bc4030c1917962028a7e8bb314ac43245b78cae224a2d6c5ad12e9164e31d86370c3e20c22a9c33b068e16122a5c459078d13de446882702ca201a23cc2730d9d119651584da86bf0d7c449882704d621821e6c75f0a0e1d3a1bbc5ff05e6143c2794115822a21fa1a7c3ef0bfa17c427689b086830dbc3898592857b0aa43358c52855300c433588fa853315bc2e242698fe21a2c442863484cf15a43954241818a1fca10ac2db15d508362628aea83f70d842c341d78c121c7c38d86db0df608e42f084f6826f0f4c1ea842508f1012605a88f8806300c40248661026e21ec1348927013607ea09bc0310cc21ffc3308031026e026c106891304ce066e2ec8637146e18d209bc0310cc20124493826d026500c6024819b026e267c33080310136267461989c283570734029807a8337066c09b8464833700c409b86750aa61fea09bc6610062026c5e686770cea2f72018c0490062189c312862306be19ac58f87fd026e18943118b1f0f6219d44918577142a081414c8aed035631a209bc7fd0542036412a81d7155d04660cc89de806300c433587fc80630124018835f023219ac3d88aed155e0af40358147042a0e441bb8a63163e11f44af411982322bb2092c60d12b226e208cc03100920a84335887910ba088c1ff81370cea0aa412081251245041e22f844f069100c65768031020e01242f283b10542036405880a515f604640cd829104a9066e1308bd102b62eda08cc0490bca274c1488119155d041e100866b0e0d00c60188aae808b0d3c23c403180920ec406c8341008a00c420c8533020e0804052820f129e2d5a083c34116f6179431881070c96152a022c45f089e2bac3818597090a126c02285c10432083c2f240458a86099405085ec806301241a085f307620f340da8201048a2c9c052820f16c629b45ab8045006200d4239819b0c9a16dc25543cd96f60a4c2f283cd115e18c22f2c00d000a003c3d8826d0e8d0d062408341020e1c0c0068005001e1ec41a4826d03ae1d1a184cb0b15ae158c41e41198c620a4c24089cf02310aae1d4848707b9090648380c513721b6435880de80931984024866b124e19dc1208912831b17cc28c860d0eaa252c4d082aa82672d7442040458d5a03141cb83ff026e0f445c68b650e3e1c6438b8133044e089434986db12961d4c070823313362be4306801d0cfe0c240c680448a7f0b5426b44ed92ee1832245c82d0afe1cf215ec65b117d012615e804908cb19dc3fa4049857a0124330809b0c6e115433a8661013626dc31a86770893258c2b1890e86e32bf456a8563122d0b263058bb0857b19840248bcd13de19840248bcd00961d542d589a1129617cc1ff8661179a026c15e82ab0fd60b243f98c0f087a18da164c48115361c0c22e8c30857b2c243fb863308ca2ea2155c519059a2f4c4de83b6854f122c3284173861e0c44164869a82b30e2c24089a2823312041e486270682274c2d48295054d036e30585f701b5041e313864d0ca2167c31883cd0c8d036e309805587d60e5c0628223046e2d942f286d306da0af408c404f8ade14b42de4049809219ac3fe8aed0456307c0ac890707fe1ec406c8aaf0cea015414c82970522196c1e68377009e036c312837081b71ec414b83cd0cb6056448385ff0be60ffc09b84490c1a1d7432386e9055617cc2ff83ff0c1a1d544a5875d0d921d4c38b87b10cb601f41cb88b511d211cc23e8107079e2c7c06d82f1032a2c940cb8999047a007c4e680bf02e6247a224c5230a22146c466891f1232238c2cd89ff03c5013e1c8818903de07d441f80b100a6298c04b8b1f009e113c23e8b0c80ab210c02a415995da1ec42408aaf126e0a5c32d83cd139e256c2278159163d0dde19d8ac883570e1c2bb8c6c82b3188c33c4049826e198415080d902b20f241cb83eb0cd623a445a885d06ee17cc0628aed0cee2abc0248879044626e436986d912aa252c38e8753148218340d585e5084f185c30c84488357141417884b709da28b448f40498be60f241bb87fd0f620e5c1d889cb00920a4c31883cd0c8e041e1c8847308fa192c1e887170ea61834282893d141a16f2024c7fd0f62098c13080f104aa1c1c0838101020a06ac03d8391115e012420c41198dbe252c12d8259084e046429f84790e421c92323c95b089e19e22a5c5331279151e5868419095d0f16313865082b3056412b81370542))) (q (q (ReplayFast.packedGroup 6 0x13ae2cf82890ca5133e27584ce8067176401946d590ca00ca2d3c4eb0b4d1abe2758c5c8d1f2b140194679981200ca2eecb89006516a654f80328b4b13ac50d45a1926a00ca2cec8ef0065166e46f80328a0314040194181830200ca2cac9e30065151e35780328a6f1774019417b82f600ca29acaad006514ae53980328317062c01943d787ae00ca118c231006514a6347803282a3054401945278e8600ca1ecc3d9006505560aa80328a4b2dac0194503967e00ca27fca77006513f6578803289f7299c01944cb945200ca264ca2d0065033e0678032898727ec019417f82fe00ca0c1c183006505f60be803285f70bec01944358b3a00ca1e6c5a500650f162d0803286eb16540194349899600ca19ec52b00650bfe275853484ef149c01942758a5200ca09bc5030065041e27e803281ff13fc01940eb89f600ca074c59b0065036e264803280e3130c019406989d60bfa009c4eb002500de2928032806b13ac29b4027850a0f12007c2850c4e193a006c2710d9d0016002800d001e1d440078005001a009c3ca865f0e9a19a43d8874b0ce61eb431b893f08aa11a41a4402784ee180401b8035001e00140068027020e118422d87b10eea17bc32b86670e9a1eb40548623139a165c1ba80330b520ffc3ce80690f1e0e2c038860d0a0a0f34039c5610b7901c60138005020e11843d8800f001a195c3a686670f5a116c3ba86230b2e16a421e87551296300a034c3ff0d622f12013c00f000a0034013806900e21d3431280730f5a199c31b87b080e700340348005001e009c038874d08fa27141e4875f095e0f943a7878704ee180423b88a50cf22c343d88271050a00cc3c785ef131a03a428782230c1a0dd42a382750ea501c632e86570f5a30d43d8406980d2009c3a787870ebe01c40078005001a0d2461c805b0f62044432b866701fe1d3455a87ac80d3009c3a787870ebe09dc3008037006a003c002800d178e1ec42f786570cce1d343d68623139a2294109856514c6165c0198285071616a409b898d0f1e1e7411183ef0c1a1d4c4aa8746804f1d7c0388069000a0034013807301fe036c088833d00b901ce03987b10cce1eb40078005001a195c3a6866b0f0e1dec013898d04d6184c3af8069067611f402e84b1138a0444075843504e22a54159443584ee088c12d86e10daa26e439340db80e61ec433387ad001e001400686570e9a1dec013898d04d609dc3af849506920e1c596879d086a09c406d44358ebe12d41f280730f6219ac3c3800f000a003432b874d165a1e7433387ad0bde09dc013898d0446180401b8035056627b4074821700660dd43bb8bb30a222b3438e860c80e718ec03987ad150215cc27c834880e7197456d4027804e304c3d840278ef61d7c24a82770c0201cc01b80350f161e4c013800f000a00342f7866b0cae199c3c3874d0f5a162c142879d056627b40f7821700661ddc0ba851101522b343d28b01113a045c38881af10d21d1c22384410a76089c21a475f80e601c4034800f000a00340a1814906ea1d9401886610cd6263c45487b08e9f19d433587ad08ee1ec233cc59b0cf11d1e13b800f049e09341ba8aa70eed1c9e0078b008d4321a403f81928c57010455141d18082280c4b081d10325125e2628aa887571e64062849684ef1dfc039807100d2003c002800d048e0dd4121876500622eac4c7427592aa26e43ce8a210cae1ed20e4c015036505ce3eb881d120a18ac42d40db959a036c580409f813e0b7a008c6270c9e19440088a3904c10046008898504c504de28285bf0b7a083c1c58a4a8207174454b40f382760a040d181030391033629689e480671fe4019874e80ab07e4382403380aa247c019866912190156019890d00aa18dc31a89b70ff2115445f894280d717c428d861680ab00cc471890c806700cc48f87f9029230bc230888f0c6e18ec49b83650222029416f40338cae199c48e87a9124200cc43a87f9029211d2019c9210ebe216412787d50066240c06282ff0f8a199c48e85ef092a1804126881b11c21e9c02a827504ee03cc30687530eba1c5c349806b159604da035c75f10b2093412787d50cce24743e2803312060334062881b007e038c3fc8131114a01aa09bc6a115c61c9c09b40f38cce2474126881b0a36292c48a89970ff201ae3af8859049a093c3ea8667123a1f140198903019a1ea40a482b30f060824090844f08be01ac4a140558c26088c2f784950c02206c4dc89550ea6183428d8a4b122a0e2c4cb883b04d6015447b841317d103362f7860110361ea413882ad055e221432b8921050a174443a8391044626e436989550ec61d4c30685050a36292c45685c3122a15444cb883b04d6192c5dd40338066162c42140338cce24743af885910ea033413882791242274c3a380330ff103363af885910ea088c1e487c50cce24742f784950c02093440d824f0faa23843d487a70cae24840ac80131192292c1d58041153a23dc3a9875b12aa1bf45908a11046e08d405d80bd01e6174403e80cd02e51f1612787d507fe1f12079c48101e6194249ec11d07a1162e14289da8757101c1d5415982b2162c54d41d183a21a9249bc61f0c3a250a471c65f0e9522fe2b18673123922be2ef83b8911f18dc258861f0c3a1cc44a148858c26184443a8285124121fe2f885e49087) (ReplayFast.packedGroup 6 0x142227c44f00a1113622680508897112c02844a7894e01420a6c14d00a112862508050880f101c028440f881e0142206c40d00a1105e20b8050894b12a402844a3894a01421c8c39100a112762518050871b0e34028438b8716014224dc49d00a1126624d80508907120c0284485890a014223fc47f00a111f623e8050890312040284387870e014222bc45700a1117e22f805088bb117402843838706014222dc45b00a1050e0a18050828f051c028446188c2014222cc49900a1105620a8050882711640284149829201420f0c41300a104ee0f08b83027513262b9841a88a70dd4502441b802a055c14e872c863f19dc441865f0ce623b422988e4863b17a430e861f06510c46291840500820c44351860c83af0db41b7836b018a075c1ea42a789ea2ddc11c42818972142405c427b8e2e1ce41e7826f8bbe02e20cfc0b9170e0f3a079c0f3148a1d420acc3f714320fa402888bd02b223520bec65711d105ee2028a1681e70fbc15840b986d60dbc2774051989601442648be301e623cc3e8803111161fd4028817b027609ec05c80311116084c14485470b4618944b18577142905ee4798a7102f621c407980b90fa200c4445821300a217dc3b6881711b2229c0be8913056609c414381e710aa01f42d48601044614dc462890b116e2a743a9875512aa2d2459840f381e605f4489417b968602e2079c8f30fa21db440b85110bfa1d1c3aa894b0eba1a4c3a9895514e202e4018888b00a223643cf819f10aa09bc0ba80f3114a17840bd81310472111c2208c11017a284a0cfc0310486222a079c8f30fa200c4445876d102e14442fe87470ea61ce438b89550172084c3fa80510bee09bc0ba88a509e613c409d80f305e21634275887108e6184c111879912d608e447f8395017619541ef85a3033e258c20d831f063a15dc5418b2282f701442fb80b9096e177c25c83b512160b1c2b884e681ef189415340f3817203cc14085770aca03da05ccbe30fa202e43b0888a8173090c02880b9049a05ec13d40b9849a205c028824310aa02e413dc657122502e613d860117c61f4462588f307fe01442f785110c1a1d7436486930ea61b744aa81750a7620dc46c88a70f3e09bc008887104d6088c5088239017a06ec0f781f7056604c460888b302be02e43a141bb966a065401f868880232e0c0dd801084f718045f187d1189623cc1ff80510bde144430687530e7225540ba8b21018221c403c896704f61634007891282fb195c028417b90aa18045f187d1102e312c47983ff0a7601442f7883702f6242c45b855d02ca12f43a4860d118a1c7428088fe80670d240be80328a770144264c667121d1126111872482f700dc0bd426f84e20a144ec822310e105ee03880e9099206f42b0817b0ade258c53c82fc82f701c451f896302a318945aa8151024205ea0dec07109c506ee09d81e0833f168c2cf8a5f12c5067601b80710da905c6074864e8173088c0ce8b6e80a3244402880b90fea11a422a896308922e5205cc91100a21dfc31b863b0c3e1122028c7f50eea222c028824310a901463c1891108d211544b1853b0eda205c05c81f917c61f4462588f314e210f429085f30eea1e7c45388d90c021d1c3a9875d0eaa255436686c912962ccc3828ad30d061a6436586e300a205944d6890a80a31c14599860110d2065c0b8803f15560a3c137819f037601440de40b98fea029441b8be30f06312c48887870f2a01bc05c478781621fd23c1c65d189623cc56e89108eff3064487477b8be6264c30647758eea1fd23bbc0e90c991dd605487748edb09443b647758fa200c405a88f28edb093444587d10ec300c462588f2854f079c153807a865326a4194475f835e098a3a6c56713691af61bf86a48cb71c5c39c8b4c8c8f0bc417d8bdb1209160e0da858288c70e8c2f6442f86c210bc588410388c61144588400790ee2ebc0034005800a040a079c00501e5056600281588c6300143234281800a0a0216cc00505b106ae00281aa8ba30014628458b800a234a293c005169d11d60028b9a82f700140bd413b800a04ea229c0050a4d0866002821881f3001407c440b800a1db215fc005057d0b1600282c4868700141a14345800a0d12161c00505850ce6002833886af001435e4205800a196a0fdc0050c61079e00285d083c3001423a41db800a08120e1c00503c104860028120835f0014205407b800a01ea036c1dd0309001e44882850e9e189c54880070c6e0d845378b10800f0a1454887a5042223e442d86270ebe162c48280a1038607ec2c3824d06ae0d7440e81af00da076c0f385470566194c034824f029226142508173000e2b0a0d7c00507d217cc3008453035e12c4265824f08e614443eb860d148a1e620e1c1c303461d323afc90f0cd2248a3a8c3ef142d1d3e12188908e9b00142298a688e93059432c47478be60ffc30647438c1214442f9860d0ea61ce40ba8869032607c434e868904721c7437989c90e4f0bd457f446788ce25fc58d863a8dc32114076c7e101da216a204c40907b51a0633087650bf6090c3c4824d049e1d243b8854b0c2a1a02321c7510ee200c405a87748c2b001430a827904460b0c16282c112aa1dac10189e713b226e40b680bb026e1d841f185d98b1a11cc321454b800a1dc415f82c307ca0ffc44c854b0ee9)) (q (ReplayFast.packedGroup 6 0x23441b688d50bfe319a176c48114f21c0c20d42e7840a02e435888e8840b081427d42098cd6220a102c20505da03dc46e853b11a202e4474836b06d21464166830b0dfa19ac32b875b110623b417380e91312203a102c2ed041203dc46e80b911d214ec46885f706d60da42e985fb040a23b445e80e90a320b3435a8ae685db03dc46e80b911d214ec46885f706d60da42828275067a22f440782cd0616151c37c86fd12961d6c17385d30baa17ec1e78ae7076a23b42a8843d01d212c42e083570ca50b9e05c88e90a7623442fb8a9c841303dc29d8547041209d401282ec84130b1c07b88dd017223a429d88d10bee0db41b5859b05ce008410485510caa170c0f78699082e10343e488d5006217fc5d288830e3e1c6410b82130d922684407882f0a36059427e4699817223a429d88d10bee0db41b5832b05f623542ff8397174a1c644a583b502fa10f447684ab095211f41ab85a10835195605c865511d1082605c820911d1166e05c88e906ba1a62104c59b04111ac6334838a89f713ec45e420584ea0ccc198832f00ca018c03085fb0bfe180447688a3109a03a417d83d714f214ac20d8205070a1ba452f443384ea14ec468833306620cbc032806300c20fa41fb8433114513ee2a3838b017223a40be866b11da220c07484fb02420a2c351c4850ca518ae17d840d064510ce17d840d07160c8a07bc07101ee10cc47280370c551a662de865581d20822315c53b1625082632b88ec81ef14ec468862b0f9200c444180b911d2151c333865711ca23b41c580e90b3613ec02785610436082407b841a8c5702e4474866902fa105c476866b0cce220c472814d071613ec02884850241173633388e488231044241807b008e0e341954547817219a4474453b816a1fb2264c38b03c211ec17d83d705b20c8a219c0b90cce23a21f6c0b902f90f3e1998331065e019403180610bf617fc35888ec86530e1c22b84aa863f194c1c881e6812712bc04984aa8503120438141d786520c742b18632833f18dc31d85930c3a30ac60240b9817219540cf81d70c3a1a6213dc45d0c75075e0cf89f30c5502e60cf80b911da1d2c4be8481150a18aa0cfc19f0cee0934441419f901e0c7c2a3867311ca197c476874b133a25f44a0882f0aa2142c46e40b9817223440cf865f11da1d2c4be8a09136e1a8a05cc19f09920dac1b6831f11aa181c0cf83ed174a1c6c37d833306620cbc032806300c2075c05c865f09721d2c4a08b3a83af0c7c1998331065e01940318061079d067e18f88d50c0e0ccc198832f00ca018c030836d06d6067c0eb87c907e609ec4688ba50e361c5c37d8753050223943a383cf8a0a141c3c88b3a85030c7c1998331065e019403180610a1a197405c88ed09720a0459d427b882618dc31d861d0c3e1d2c20d865d0ae623920ebc31f06da075c20b8415117a23442f9839701e5075e18f81d711060534303836d06d610cc21e841311a217cc1f48b9283af0c7c303836d06d6075c46885f300620e5c1f487c9079e1c6c38b86fb0ea619d447286cb117a0e2c306841709560144226813f0d99075e0eb827a84df104c13784aa84f7104c25586610cea23b43a588e5136a09be2d9864c83af104c18f833306620cbc032806300c20f940f088bd0a1e09ec3a986610cea12cc47688e50be226d42b68b3a833f067c47681d70cc2220a0ebc31f11aa181c127824d04861f24407884d07e605d40eb419f88fa121418f88d50c0e0db41b5826f117a1b3429d827b0ea61b442e585cd033d09ee303836d06d609ea29dc3e907e614ea368c31f0c0e1832366c31f0a0a14442868507101e23941b8821905630e2c2e242818c360ac2137c61b063e2354303833306620cbc032806300c209bc38d86fb05022cec158c97d0ace18aa137c31f0a1e23541f7826f0ea60db415885cd09651b2e18f850f07de09bc3a986070172172c259426f8c0e0db438b873904de0ac2358c4811145132633988e4863f1324476861b063e22f41b58369136e18d431b8551087a1a8c46883fb0be61ac446e8519059a0c2c57386f90bbe2eb2358c4c911da186c31a85dd0ace2394339862a8d47104c22886730836158c47244c98d460c7c45e836b06d217ec2f885190cba2394330865f11061ac4306875b0dfa0c2c16688d108262a0431b863b0c3e1322358c3e5080a0fec3e488d1029a104c21946a386660184032832f0662018c59d85dd0cab1974472431f863e17d446886550cba239413a838b08a618ac34cc61f0836117460c465586660cc4197806500c6018404d863708c22caa315c637136e113420d461589021932219c637095212bc219861d0e62106a2fac31d0b47104c31b454788060fdc29dc7c9015e2342284c4ab0952048c0a7843580f6048421a85c28a03105c0a684a8873317d41cc44f18c0a18520bbc60902ed109e309842687e30fc435840f38c0e03ca277c5130c5512d62fa86d080230a14008432983c20ca2158c607056112ce3038750869f14241a7404f870a013a18ec1e10639125620988a088df1254237446d892a11b2235c49508d50e4e24a839289231254248448f892a123a028c4b300a112b62568050896312c402844af895e0142255c4ab00a112a625a80508297052c028414f829e014209ec13d00a104fe09f805082830504028447b88f6) (ReplayFast.packedGroup 6 0xb44ee816303e207dc08043af918217f40bd83a5849e1f321ccc14905650dce38187a086df1fc40a4844f09610db60f3836911490dae2bb85650f410da6109814100f6167c275847d093a298c2e085770f41015e1c883e500a212a4240847d11e211c41f983ef00ae1f343f488c086b716cc1c8865303ce0cee3358886866b14cc158432f89021942171c2190b8509762b0856f0f41095624a86368307113422e809081a711343d040338066105c06984c305f60f840c18410808f08a433587db049e2252019c275082e0e2c1eb82fb0c56130c0c5832b05b605fc00a804714b204fc01942298cd208a4543832f0cae17bc3358895066a0974171860d153a141428d88cf123607841c5807104aa12a219ac25d05c6183454e8505119e0e2c19842298cae23f401888950452246c28d825d0e8d0cce1c58275081a0bec198862b09520cac5238020845319a42f7832f150e195c47e8031112a08a44678a9d04bb090c51842298bde0cbc171827700e2195c47e8031112a0e2c039833104ba12c4114827700e601c4199425d80e20974199ca3f00150cc60a7814108690cbe1ff82e9061702d402542ed874a112c49442e98cae23f2173c3a305f6102413a84c885c714442d2860c85971f2c492428f816a23f2146c925013618dc31a89b70ac6303212ec7ff0cd2113a039c37500e5095622b89e508961584005422f829e086c15942218c46202a104ca31050229b2102c0bf1266104c0ddc74d15d5018603081ba8403018414741cf80c20e620e5c061128905de03081768393018434e41c380c22de20e0c061066906a603086b683430184342419980c22d820aec06114e9056e0308b3082b301844c0412f80c22cf208cc0610cf9043e0308722821b0184346406780c2019a085c0610d1104160308ac0820301844e440e787f6183206fc5fb0d2a2fea06ac65d112102fe05f85790bce261a05fc0bf0e96187c30e86210bce1e840ab8015053a293c2f982bf09ca141434040bf8e96187c30e85e709a20b8c273865d15a902463308ad080eb178411784f280df0acc09085b50d4500ce23f84ac800702a407b815900060294058876500660ec40378893017e054c05480a501621d94037889304aa152403a85770aca2b4203ac0a501621d9404880df03b601d406a805b03820ebc568815d0cae08f4073889481bf24ec34340d5812203542418075020a016c0978ad1047a2a3a03ac0750402072c0d481c9021e0462019c0bf014a02c43b2810b01be00cc2a488310332072a019c89100661c84336889281bf042c05f80a501621d9409e814700f606840e581c50e42076c1ab81c31126037c2f3864f051902fe05280b10eca02fc44483a9039e0434085810102b611ec09e8147087601ec2f381a101be076c0e2415b821a056a0e7c0bf014a02c43b281cf00de15220e7c889014a02c43b280a9089e11ec2c98893039e095432b84b1112a0e44312858a839f222423d844f07520d1c19d80a501621d940e785e7098e0d24267843b0b020b2a0e7c891111228ec32e8894817f0cec05280b101521f041cb83eb017e15ec10288930ae2054e333889081bf042c09e814700f6068411040bf80c202a43e083eb072e201c05280b10eca054c43e888d0412224c2ff85490a361d1c3bd844f0eba0b54166869311020974098813d028e037c072807b007e073c05f425d8cce195c4488895071611f4258422988620dca105c437087217b2019c10b039a00cc0e542058eca0ec44ef83510a0a0b1c17485030bfa1dea0ccc201034206a40e4868700b6076c087811902b7164c2a44119870e04f408882df0961043e234854908bd02462638349099e1334363801480672bbc04882048007056405480f7014a02c43b283b10006154408c8033111a043c2ab806f1125043e05280b10eca082c448893b0d0e09740e681c70752014c08781a102b601ec51d8489112a10ec30f85b68233056444483970006154405481590f8203dc05280b10eca0ffc2f9820110c221f41d88245108a0314019888d0232141426a85150a0e0eec10580390cf1046603082230bfe0e5c1ff85f30e221dec3a384d30ea61d743aa869f0e2e1a4c4a583ab084d00ce01989df06a20cec2984003815205643e080f7014a02c43b282e71126199c0014033902200cc4ef819912a500ce40881190d0d000e44988910006195c44a40038616223410088610c260ffc0c4815310fa1e1401985fd05da000c3aa8746800712e42fe85f3129626844f58a230452007c001430b8a5e2572176c5050a0e257444642e78152056407b8209814a02c43b2806f80de164a0acc0a901ee029405880310cc21dc43ed866b02b108160d0807a82b31f6430d806f0c6d03de3dd8031104d02e60a0807a80c302e4474820901ee2134030824d101d018603085fd017223a429d88d10bee0dbc1b5851102ea0fb427a88ed0e721d4c306866702b223920bec38d029e014207bc0f70486220a07bc0b90cd623a2032c7530e8d018e04e84ae80c302e447485cd01ee14ec468833306620cbc032806300c205f41f283e907ee0fec45188bd05f609d41c58433065600841ad835d095612a42de85c50906070a0bec0b9040a05f4476420586d203dc46e82e7117a146429d88d1059a0dac18586f70e2e0db41028547070e03a4176436d8a76))))) (q (q (q (ReplayFast.packedGroup 6 0x143c25982f302f102e6007825480ff051c03d406f89c20d4c2de40398f960012007c00f110e0014335836c801f00e4002889f0f9623ec2fe85ef04862144126824f10261f34288817500de04c400788f107e6031430687530eba255438b87390d2608e4119896701c6178c0ec893d0391003e01c824310a20934409824f0f9a003c00287cb11f601fc0a888fc80df001401c824310a20934409824f0f9a003c29687cb11f617bc03f88fd00de02e447881518cd20076206801c817314442fe83f3018a18343a9895514d601e2007c8c1001e1a6a037c2ad000a1f2c47d807f11fa19a4090848500de0794271407f800a1f2c1a74063817e18d202bc47d0eed00e600280390bba23ea01cc0050cd6221c174815501d200e417e8a7904ba14a201cc00500e228fc01c856102a21e8201cc0e902aa00dc5ad89be800b018c19d806305d2093c031800504aa015c074803902420a2c3298669090900e607487cd0c5a23d4419866900fe02e42408a790e06194c3d0803907122a0c0a784b080ff01fc27f40b991e20fcc2ff80e90be2141419e82750c1a204c46082fd0eba1d540b280410d9226840c98b1502da12dc09b407f81d2297c2e185890722079c2d0406391f6018c30f835b0c6d018e12a88fb013218d430e87a117821fc2002c005110e19dc02b883300fe001444381f517c21f3447a816500c6230428384b90bfa17c412a838b0cc223f405c88f100d20fcc285860d0aa215740cb88fb136a1164226845d06e502e61c5840d090212ac381866b11f6113422e87a0800b2f843e680631182095415483e507e62efc478838b003a23f404381210cae0012043c1410906014200ec38b090205f427580b900a1001612a806311822f841548bbf07161f341f988f100fe16ac47a88fb0486214404380050c3e007404c85c0855301fc47a85070be2015c419850b0aa2157447d897d17ae23f443680df0486214203fc07f0562221a03fc677059218f45f087cd05521d2c03f82548593204c47e8661049a221a15ec5330ecd065e3ae87550d9226841928196848f14cc10b8a4280c7091c4288063110e095418182c911e2003c158c24d1025027603e817680c709542d580630f9a0af447d82b106d219dc0434063859223c433088fd048e0c0c009809d0cee103c240806307c1027633088fd04aa19dc207848114b21c0c1f087a1013a0dba1f6c4af06df0d54028436985421d2c30e866503050af631682bc848f17f447a85f100ae20cc1218245048e221c40987cd008217943538c1c85930b241b48243110d0da616488f500ae20cc2f88245048e12cc40987cd0eba01043648c1c869f195c47d42c991ea21441a7881306de23f41b482f307de0c0c28385fd0be203142f287530e2e0b245a5864117dd0dbe47a8851069e204c2f884b30ea60fc41b4c2510f990d3e0ba834e86b711543f8425591f20d6c32e866711f61d2c12a435b8ce623e2117c2fd01d506ae24083da80af0d6c47d833b06b623ec2f78269188e21b41b788f90426093440986690cae23f411782870512079c1458851029e0e441118601079e17144aa81ab0a0a1d4c02b860c845f084c159822f06d10f3e13881e713b20e4407485c086df0d6c33388fa86b709a431a8c630c7509a61ad88fb0afe15ac13487a086d70bec29c435b86b6199c47c435b8cae23f4334836b08fa0d6c335836f110d0ebe17d8a58874b103425542698c3e09a20edc1db0b810c1e0a0814f00f50ac647d82b10c6d0b5e23d84aa8563316c47d40d3817e2c7204cc57317f9021e47c807f8c6a18dc4db856301a500e60f382e8803b23d42f881750a2217f444f858d0b6217243a0873b0e721b244d087530c1a00e4419816512ae030c0c981911356157c03f801d060e0b5c37681190c6a09ec20e861d0f4100e623b8039089a09ec3d0861d179100e632f897d11f900162f8800f007216342e4873b13420e940438833042617141c7838b0cbe23f43a5859f0009021e2f885110bfa172439c87530c1a1cec4d087410d9205d40b28957032606444d5855f00fe07bc18382b0807317c400781750a22021c2a885730aea158c1d288330f421cbc39b81650a1629e439c86c903260f9447e8ae10072197c178838b0655021e2f8800f02ea14442fe85bf0b7a07bc1098121071620cc0b2819110d21b041f28bbf0e72034457082f10cbe0f8424688fc801f05d428881890bfa2304009800f11ea0bfc2f8808701322a743a9875d0eaa1ce436489a10b9216341d285bf03de084c0c8816510650e962a88575184620ca04cc8c107ca10044fb87cd029a0e94241847b0242026425485c508ba2ff204cc387072202621d2c14d07c2014425780d1070e0e442268121013301ec3d085990ac616fa043c00f11ea17c428885fd11f6021c00788f5097217c40c482ff118205d428885fd0f2e1d4c3aa89550e7226842e48b150b1a20cc10985bf0aa20dac58184d7083a29e447e86110b22070c113896b013208e2007c5110bfa003c3a987cb11f617bc043c60d13ee0e92007c73912aa05d428885fd010e08e44b3807904461634436800f0c7e23f2043c955010e17bc1b6c7cb11f5021e46081750a22227c1d7875d0d92093c3e6802d077607bc41987cb0ae223ec0e68c4917f6088c47e89d904e20acc043866906d90eee0ba804109de) (q (ReplayFast.packedGroup 6 0x177c3b787c30196072c3e340cb8c0214442f7860d0eaa252c1dc82f30c0214442f7860d0ea625544ec81750472046c3ae86c90882111c08781190d521aec06580010ef60c144b0819502d6074c0fb8158839718042f7860d0ea625542f082390eba1b243b787c306061ad42208447021e1edc378814905ea031c0e58b0700351ad630085ef0c1a1d544a588ae888b1a7c3ec86010a2217bc344860d09da1d544a585df13c211143e646898d3e1f64334869f0fb21a24351c6670fad1a2624e87d30d3e1f6435186890d63195c3ed46a3951a20ac06787cc8d1300743e3801307f61a2224ec69f0fb217bc28884b90b9213b43a0873b0db626845f586670cae021433487d70fb612743e68a8d07f600743e3449d84260f94358849d056629a435183ce893b0c1c5aa84eb093a134a358c5510aee159426b8a61058e112c4fc46a384461efa34fc69f0cc618dc22a87b68d3f198c4db8a610c6a158c3eb86730cf1198e3db8abf0cc6306c3eb44778afe084c1b184768cc719e430d86628d3b19cc3eb469b8d32090c3e046998cee19e6342874b0cf11a16342865d0fad1a3633087c08d0b1a143464331871609d4198468d973a18da342c45d0d0a2afc4f94685889a1a12344c14b0f991a1e01b806f8ade01ba342c45d14c11a0652d80848cfb12043bb46798b161eda336c277141515c62b18573012110fe23b808485a707bc0fa85c5038315c4042412f838210fc169812e8ccb17f449742d787160b5a1a9c35312310dae06d85630a8204dc1b581068cab195c48c464588ba114c2268a548a6f14dc042462b889e17da0cdc19b0ffd18a632b88cc87d703141f580e08a030e2c28042c1802a0a740ab82c08c2300c43e9460986920b121e1c0bf13290ce605b83c3067117de2fb845d18e517de58f84610fdd17961c584aa85af04fc02841d787160b5c0eb451d88262e8c240896d062a12aa1dac457141d04ee28e83fd059a252c4d08b4902760ed22edc379096117360ba860912aa1ce44b98967098204022c8c2130109145e020851707fa2a9435e83128b0315445eb4411882219422bdc6f30215157e4ab80848a8f199c3fe446791ea246423387f689fb17c42c04489880e25b2238c5550abe043a06fc51101bd01fe09e807e812b02541c9446f8d92268427e44698c3a2f0a07bc40d09020cbc0be81e6810b03dc41f8c55106602141ff846e81ef315423787df01ee11c422a84691576187431a8673061111c62bd80f790660ffc23888230be6180424488390bb6154407b882d0bca1d544a581ea81ef03dc4138489107211c441188330606151c2c880bb018a20d4206833305f60f8441e84810cba21022c8c48910721734400851b08e2208c30087470ea625542c88471104628244dd8abc8b9b03dc12688268a8f03dc41385cd0a8d176e13d863b0c6a113430e8aba8913122403145cd88e2208c30085110e8e1d7436487530e721c5c4aa875507fe20a43bc8b490b9216942c680c50f3201e423982710c82194c42045b18826187431b422d96ea255438b822d0471169628d85f10c0205d42e48ae10cde0bd437882b10cfe1bbc0ec816104721a84164459b8ce6168a20dc307095e12a4242841a88130e3420442ed83c20bb2208c41103f51226244844d0a61010e0218c448b270e2c02840f781ee1f7a2c8c4610fbd03de05a82a1106602a407b458b88c218da2c0c507177a26aa2bdc65f14122102175c4c9080e3184175454d87e21d4a295c07109ca139c01b858687b3168c31d85e90c3a30141e3439b88e603ca0aec0e9067a194c295848105f904ee2ef839b0a9a073a042c0850cd6209a042c24d0fbe195c420866b104e19a4333883d08e2208c40085ef0c02052409d88250446093c3dd8085087a117c2278abb050220d406281170e2208e4282851102da08c2042c4711046088c41386010ef215ec416852300822a743a9875d0eb6255434986c90dfa284459080e1143a03140ae8083010a20d403e8195062612040f38175095e0f645fa457b88e2208c1c5801d09aa20d4239848516ca0484535457983de0652276c6010a2213b42abc6010a2225ca2a3c24d100111c612184708a7704841594531817e18da27dc52315e9135627583070961134e322848502421702267c6230ead133623089b48993101c5d144c38c4e05c2152c2a51439033e1c581e1019e01a45f444ad81b618a2244c567187911c623780d901ee3154419446f980e1eea21dc65d008e249a21cc40712f50d1636a80e904ea0bf409b434397220f4219cc34506860ce4237873c886f19743fd44358cba233a219c65d08632a1c49344278cba246a0d5c6730cbe24920a5c407074606aa09fc14b027e01ea1d3c3a705851076330809a88370e3403d441182960e34028440983f60cba10ac505017e2bf40de84e309d2143c26282151195100625884af071610621b9c1e106df0e2c254436d866212c21b4c38b0b790d6e1cf80c707a10d4e6098bd714de0dc21a7c98b0f8209343dc422d8bc608b41e8433b903a1f2c40c4325814e02dc19c42e98cae1ffa164c0c50182042c08086f30e4d0ac637785db046a02f40b7867e8553059c56c425d807e1caa0cdc74b0335095601887008393072438041e58c2609ac31741c987ea1f6c018824d112905e64a589a116cd0546209863281c7) (ReplayFast.packedGroup 6 0x43401d8b4680cf074c060802b0d921a4c28883bb00720a94017403981062872017c06703fd007e0658039003e101407e87530eba1b2401740fd8196007c1ff803900be03f405c80bf08260564415865d05da242449981ba82b3104c12f80130296197442440fd8196007c1ff84050072017c48388cd11f60bb412f83a308ae2c7c110843a803f00e42d580cb02ea144430080fd116a1ebc483801f0c1a04ac21985cf0b8e0e8c20384810e820f7436d8a5c803f1444065817502d609742d5805f03121d4c3ad89550e7200bc37e855712ce0c0c020802d09de12dc25f80c1077600d40f9810b010a17343798019003e0c341bd896f09ca099c384815881fb1444065817502d609742d5805f0312180407e812b0ea61ce40178c270aae0c0c01684b7006a07cc4b780190b9904ae3a380b8805f14440ba825d0c02255439c866f184e155c27a8967098200bc08d82f5018207cc2bd40fd882603f409582ed04be197410289088257004c461814b086903f605f8175005a07e457b80848073017c11581d701fa0c0c0098039082602fc58e89050746101c095403980be075c07e8303002614440ba80cb0072180448383a3080e084c2e785c70e821b6c106823884270c0c0098407074605d428886010c1a1d4c4aa873912ce083605d83de83af14440ba80cb00be00e40b5860103ae22d43d788fb00621d1c2f988930ea613b44aa8739098219bc1de84f504e2046c0f783990ff9075e065805f0072075c10680d3042617cc05c4213887a1444300860d09da1d542ef894b077202e2106c16b00be032c0ba85110312180447c88cb116200d43a385f30ea613b44aa8739096e259c27183bb067d075e02f80bf09a2032c2888601039623e448280310e8e17cc20688910ea6255439c80f715660b2c23d80df06e22f5c43b41cb817e15b4069852d071616f422e844d0b8a08344b4416b8a22180436086910e721d642e3860c807310141ff80fd11f200e447d40fd82d6104c05f8b1d01f905ae4668907124614b416e82ed04be27c4097c457163d03f6482825f1195017e06585110c0205ac3a9874701721444300816b0ea6017c06580fd025e1d1c0e583e5080a0fcc0eb85f10e5e084c4158905120e0c740a885510aea157a109c5110972084c49182a308b61ff2151c405119a0e2c2f883e506e612ac240848308f6249c3308893060e04845d182c705b2135c2cc8a7a842712e42f88511082613241638a3309ad075e48b891911ea231c48084130746075a0b5c0cb00be04bc0ba85110c02255439c89670b9213d405d80c505e224040b58031087223d20b5c0cb00be04bc39c85c901fa05d42888955077a09c42ab85c702d6080c108c35310e5072e0ba85110c021d1c30685cf17ce17c42e388f50e82043c20986db1202304c4ec8407171609e4175851d123504be07e85110c0204bc30b874700d62f9c47a865f033f246c504897d08a20dc2097c40301fa05d428881890c021d4c3ae875512aa1ce434986c9129619bc1de8967184e155c2e484f50056031406084c1097e245c48c811b03de074c0cf82f506060eec09782ff158e01f42e287310725067e37a8135021904be39c817512aa259c060802b0b92171c34985cd021a04bc23340fd8ce619d40ba85110c0203f42f884b90b9213b43a08739021e0f9420283ff0db61b243a9866f0552097432e819f116a233447d8907112610ec1d180f709022ac41ee80bb0401067e1ff840507ca067c444889511021474443419f8d660ffc2d188f111fa03dc4fb40fd8b5605d428886011232223407e85570e721d4c3a388f50826043c48083a3080e13240cf85d0821f1ce43a987410db6180406283f30472173c30640fd82ea144430085e101fa197427a8b6d12361d2c3a082710db60cbc11c80c5120103f62e585110c020bc407e89550ea61d1c30688f5084e0fcc0a5890081fb0bc426085e10f4622ac0ba85110c0219bc11c80c5120203f408d86910eb21d1c47a814b084d03f60ba81cb17b1017e33380cb00be05d4288860101fa22ac3d1810f0ea61d744aa87390d9219bc2ab83bd12ce13d426080c502360a8c334888d0c02043c3a989550a221ce41de81750eba1b2433788ab0aae13043d18967018a13d408d81cb83de09c415981490fed043e2f785110452185c335810e81fb17bc06584b90b9213b439c83ff0ea60c2c05c40f988ae00744d280f680bf17bc28886010cce195c335866902d613b42ab83e5080a0fcc1ff87410e761ce405c86db0ea608a4087805f016f2224448888109020a042f2832908962b4202fc22907fe02e41f984050cd2199c02f8905119603dc1da89a480bf26845f58085042608a41ff80b90cd2072c11180b500be02dc0538285114a189c1088141152603e407e41cb93b209c41598149009506c606e8192821f245c087888c82d705d428886010bc212e448b891b111a043c3a989550e722f6411c84f504e202ec06282f112020cbc24081b0823700b400d8b7e821f18340bd83f3118e0074480408f8a5a023a065c0cb0f82043c08cc6990fb1043e065866b0f81032e0ba85110312180434f87d90bde12743e986890c1a13b43a9873909ea0bc422280cb0f9a043c3e382f30f9e052c358410f83c2023c29686a28197180428885ef0c1a1d4c4aa85e113b205d413884bf0982))) (q (ReplayFast.packedGroup 6 0xc3f2402b8ca61204242840b0732007e12087b68033006400f800f081e1444300802b0902011c04085c90e821b6c033822315620cbc326827103da01e409f80bb00a20f8400980ab01ee10244304067890205d403389d90bd209c41974081803e003c01584810032103c0ba85110c02020411180670bd20cbc05b8a528103011c00f800f0056120400c840f15620cbc326827103da04fc02884af015602dc03c8081017616ac1ee83e10b4e17ac009831b062a03dc270888c816f007c00c800f081e00ac240832f0c9a07b409f84af00a20d540ba85110312180436b89550df61d4c2e3855709ea183425b82f102960f8452c80b901a22bac1fd807b050215041c6803509c6231a055c01f0032003c207802b0902011c558832f0c9a07b409f84af00a20d5413881750a22180411582a10cea020436b89550df61d4c27a82f102960f8452c80b901a22bac14d82810822232c2e380e681030d54240807901760aac1f08aeb00260a042048876808f007c007802b0032144430080810cd6011a040c481081e05d411582570446093c03385e9065e193413881ed16da0a6c1788bfe80cf0f741ed80bb05e20a9a031c26b0c26088c0ba89d90da61b5c36f87630d22096431781b9036e0642023c01f001e00ac2408019081e011c0a68051095e0d545cf832f03ce0a141c8866710ed011e00f800f0056120400c840f10c2189c197829303f604fc333805107222242015c01f00ce00ac023865d0cc2195c44888611126304c31089f30305011e0158067112a21ec023891b0be219d43358925124e272c07e8634808f019c44a86750cd624943e589268057019c111806313b21b5c37d855700ce006425c80470cba198432b888d0056224a023c4b90446019c03189d912aa1d4c00f891b112a011c33a8927124a226c069406384e62742021c2710d9e21e2014ca871245003e00c800f0cea02ac00c824f02ea1444065810d00360654007865d00c61d2c30080290cea007c00c80d910fa225405b808516662ce444385f307d20374276860d0bc21d4c3ac89550e1a08e4063867f0d2e010c0408c370b5d04360ba85110c021b040b589550e7213d41e5896680c70064007867500c60432065c00f0cba19d4031801f003207e4065810d849e224a065c0850e96093c44a80b792fa18dc226872080c7199c007c063016e019c00780190cd6223405780ca801f00646128067016e018c00f8019021a105c007410d8c0214440ba85ef01ba24e2007c0b700d2007c1c5852d019e0c8c163800f0a2218041f483970ef502de05b806281f319ac44440b7803219ac055c24f1111029e1c5852d0b89028e2b4857d1621018e0318923120e00640518be7123212e427683e90155028e00f80a311260064483806902ea144430080a7015702bc00740a78be60fa41cb80dd0c1a23343aa841707161404296894b087a295a051c90700d2007c00c81750a22180405188fb0be60fa406e816b09da233425c84170716246429682d304760caa031c019014e241403388910156144430085f307d2183427687530bc212e44aa891713b211e41388877174e304c0318469085d029e053817501f2043425c85c909da1d0436d82030032043c05b8bd710dd043e1f489fc821b00643e58661049e223207cc01f02ea14442e785f30be2171c05c874108261b6c06989d9040609c410840a7803e029c48480f9003e1d2c0ba85110c02037446780fd02a2032c0e5891a81fb15442b685750abe246a07cc74b0be617c405c891b0ada0542053c019014e25f407c85f313f903e62ba80850ada154400f801902ea144430080dd12ae231c1b88417089a11f42f240dd85e62b3c25940cb8be212e427683e90171029e00c801f0e96029c47885f3016e13343f940b78aa215b42ba855f1201029e20a815104de158c2b9847d12e1007e00f83f713fa0062051c0af0031017e3998084803f19dc02f801f0ea61ce42e48755129600643348067112602fc0538639087a028c1a882c7015e0edc44340a78ce62752033c24f0031017e00f87530e7217246148018803f006428886010cd218342f985f10cee19cc32f801f1232067c47a401f803e00ae3e5824f1121007e2f98bec803305d428886010456032c02f801f0032100c0b5802b0c2e19a409585cf0b8e19dc339865f0e821cfc34986db0dfa1df44ec823904e2019c05b89071246249c466825f0a5a2a2c05380b503c6277c19c40b78f962414465825f08d2040a047c8b10f9622d2033c0c102ea010401681d300ce0eec15c82b7061d019e09a802e80571d4c39c81750a2225544b380cb0c02309c00f8019080613d43ae866f0aae13041de867300cd007e0ba85110c0203141f9810f12ce171c34a401980be032c28881890c02007c2f78667003208a43a3866b0c1a05ec01589f711f223c400e888680570f9405b802b002601a407c825e80570f940a5882b011e241200cc0cb003e199c02f81750a22062430087530eba255439c86c90cde259c613855709ea0ef401580bb018212dc26082f10236074c03383e5080a037417a81930de21bd433f810d0032058c03e8085009a03f40dd82dd0dce05620ddc4391055056616e82ed011e125c58840fd87fe0f944fb88f9071614b419540678a2205d4364802b0236074c060869300ce0bd437886f50cfe) (q (ReplayFast.packedGroup 6 0x2c144ec41318fc617cc06f80cb84861f8200bc3170fee12e428385f30ee6090c3f081750102156402587ff0ea61d743aa87390d92252c4d08bf7002e05844be8a090aa2020c087843d138e1fbc15d844d07ee0ee200bc0190b5a27aa002c01b087e18d4065861d0262001420e8091002e093c34f4017802e006c31a80cb0262001420e861d0c3e1d2c21f8091037a293c52a8015053a055c2fd85f307fe146c306875309e2090c3754091982a1f9200bc01b0c6a032c0988005083a187430f874b087e04cc4038091002e06da099c1bd01b904c600d86350c3a05a421f40dd849a2bca006c03709fd002e0cd89270cd21ffc0cd8927001a07244108255112a08a43ae86930eaa246c28d85ef11721ecc1218a3110be02d447e800b06060b3409d8041088e27dc4d0894b169228bc0e7400d8e0200c444a87ff02661ffc181800c804b12a4258847b0831003601888950762066c06e81310392090c410885f001a14dc01b80710a5215bc2b0896f004a06e2099c1c91042090c518800b10bd047628d85a502ea0aa206ec0dd0cd207ea06ec7ff016a072441085ab11fa00c41ff828d112a249c114875d0d261ffc1218a3110be2874005c031112a052400685ab051a249c11483ff11721ecc46780dd16b2242422f844f07ae002a006c5ab051a249c114875312aa00c444a88b90f66009c099811d001a21ea0ffc387053107ee0cd892683e71f6401888fa83e31f1c01888c083db012440e41d9802a0762092c6010249076e16a8a2483b3055c14e8642839b21740e687d883af1fac35787b683a700c405c41cd920e2ecc46641cb8c2222320cfc61d033d071e0628982838b0b3428b414d829a138a042c35d06c20f1a015c02b0109028e0518084837b11dc04241b5836a0f620ddc1b50aa506e60da852a836f0d8c04241a783b602120d2c2690109068e35c8084802306d4008419f979202120cac1b506bd05ae0da84f682c7099c042415f988202120accb81010905364088084827f2a4c0424135893e021208ec8a50109046e205808480a7014c0424117834a021208ac1b50b0d043e2b58084821b15a4042410b836a162207ec1b50b09016602c808481ef069c042405d836a0172073c1b5043903460da821e80b7016c04240c78afa0212041c57f010901e60e380848077073404240398aca0212017c5770109006e2ba8084802f083c0424007985a23e40038923002e012440e88b10f56006c42d80270071005e00389230092207447c83ff11621eac00d885b0c02005c48b8aa10e8e1d4c3aa875b12aa1c5c3b58b490dfa00bc2f385e90c1e188404d887704460414101827913ce00fc0b682b1137202ec378890505f22a9446586470b2a176409b402f800e248c31a8049103a23e400389230036216c300801715421d1c48b83ff0eaa26843ae86930ea61c5c4aa85f30aa200bc1ca85e30bbe0e5c26c84d715ca2414166830911961afc32380bb10d60f7c0d5840c8073031c3fd402f8092207447c80071246005c550801b10b618043a387550be60ffc4a589470c6d005e47c80071246006c42d80bf00e2036400b85ed083e162c01789a7042900be1ca84d10c020ffc2f987470ef61d4c3ae8755058e1c5c349894b09ce0ee41b883ab07522412014c03f1631001e003885b11f2006e018874e800f23e40188049103a0ffc45887ab0c02001c288817500321d1c3a9875d12aa1a4c36480270036010401681d5007200bc060811500f1006e3d588b100922074013860102ea14443a3875312aa19bc3ae86c90d261ce400c83ff005227645ec8233044a13cc06280c105ea046c37881d5003619fa014c7ab1162012440e80270c0205d428887470ea625543ae86c90d261ce438b801907fe076401480c100360b2401f8b470329006e0188c110036020c017402982ea19bc11c822500522d4c33f40278c0205d428887470ea62554337875d0d921a4c39c871700320ffc2f9802701a2064c3508b5100760b2403c82390dde00a2068c1750cde058c0af867f0de203445ec823309e6031417a40d182be05d433781630cfe07640148239018204040fb80608053076437286f10062178411184f305ea1e64320811d04f9009e0ba804109de0eec01689dd02c601e40fb81f10d06045408540078c5a00a447c8049103a001c3ae869301a2232c020802707d62412013c8f907fe012440e80070eba1a4c3fd80d11196010451788d70eb61bf43aa89a112961b243a989550062224433481490902009c1678a51062610f42ed402780622244240802700922074020860107fe22c43d580e700fa079c329832f05660f344d281ef043e0d2c5018b25036a19ec16681ce81cf056c1388115056606842bc40278446009c43b40d1806222443008049103a0ffc45887ab06060374482866901a103763ae86930ea61c5c062871d1482089411382f70de20fac01d867e800f18f401888910c02012440e83ff0be62a743a3866911961414550807101a224140de84e501ba001c1ae870f0446269408b8ab681bb137c27240d18902103417d8b7301ed01263fd824d0091031e0688309018d034e2a684b28093224405487d700620122068c61f134d032e1e18084818f2f0431a861d0c3e2c4205bc1a3010902ae0e280848103163c00c406783f207dc1a040478746101c24083dc8007) (ReplayFast.packedGroup 6 0x4c628385111031006e4fa801a81f705945e540d3871609d42294099842e0cd200dc01b01a618ea00dc57301ba032c00585fb049e1a142b9829d002a055c2a580fb04861aac2d58ad50be2183400d856d0aa2059425e81310132196438e88db066625c2098c157002a0a74161841308ea07842038c1311b625c45c78041038d03ee2b9829d002a055c127854b0b562b5400d85510a160372065c61b0c6e032c22680d38c5a17da067c5070bfa17c4526407f80fe0032066c1f11101032e2b189b5016311840064085810a201a056c669103d0296058800c81370294006405f85ba0bb402f40858062313a02bc9a70019012e02b800a808f050c006402f810609ea00fc45b0019002e00887db001610c41fa801e80570784198836e803f1f6c006828f0016026c0d5858a803b052400640058346001200bc0b500190046054800c801f1f644838c5f10f1003600687fb0a8e003c3ff80110fe200343fd861b0b35003e21b800d801a1ff400887f1001e18d431b8563066d003e3fe80110fe2187461d833718310036174800d0cd200443f887fd127e0cdc504400d80961d4c4aa80fb00221fc406587e10c02003c3ee800d04e20a143f18223046e02ec1298047003d003607d800f0fba032c3f0860100961d4c38b80110fe2094c3db800d08e611f424087f3003e0fcc1ea8017015a057200bc1e107160af4123841a801b03ec00687f700961d4c39c80110fe213ac32983070b1a03a4332801d0fe602b40f08592801f03ec00687f700961d544d080cd0ffa003c2c8821b02422fac0f3848501d2194a007c0fb00221fc400b87e3001e17a431286230fde0e1c22b84d509a6192404284a10565005e06687fd01f600343fb804b0eaa268414284c305662fac18380b70f49003e06587e10c0203ec025875312aa004411180cf002e0cbc0b8800f02ea16344fe802b0471005e06780cb0fc203ec025875312aa09c41e789d9005e00e400b40cf819a1ff400687f70a36032c3f0860100961d544d0875312aa2c545f584b702e219f451a8344819b004409940cb848603ea006c0cd02621ff433387fb0cae1ffc334804b0ea603ec00887f101961f7410b833504a6092400687eb0f6e1f8400e83f10fe5033606681310ffa199c3fd86570ffe19a407d80110fe215bc3f7844b08fa13542d9831e819703ec06581310ffa199c3fd86570ffe19a400887f101f608ac29480d3003a033c0eb401d8296007400940d3849e03ea066c1310ffa199c3fd86570ffe03ec26787e10cd20a043f985ef0ac200443f884c5019a1fac17e815501a627f43db4133892a282207dc7e50a7a1f9433b81330fee17c407d84b90bfa1f9400887f10cd619d43fe87fb092a186c4da816902a21fcc23e826f03c21fac5cb80e282d3052c203851d002505464da8563030d04ce3f280110cd619dc33a86610ffa1fec24a8b8481f71f9433a87fb00221fc433587fd0cee19843a581510ffe15cc2b1801782661dda008c0fb0ffa199c0cd80170ff600443ee833d01f61ff410b81690ffe03a452f85c3036e079c334839082d303ec18c40118ff6066c0b487f7002e14dc038804b0ea6255407d87fd0cae1ffc0ce80e9002205b434387e3036e09c414387e10c0208fa0dbc1710b4218943f741698336012c3aa89a10ff603ec3fe80170a3619a432b87ff01d206dc0b481710b42194c58a81650aba189424285d30cb21fbc09087eb04ea297a0dbc01701d2146c02587551342252c14581e7024216a41c887eb0b820fec16685511445066e07d86fe82d303a40b885a10ca618943f78485005e0e1c0d340fb81f6073c3f040fb836e066c300804b0eaa26844a5875312aa03ec310862d002e17cc1d88c130b0226dc0b4843d08da0fdc5b4842b085229bc3f58271181e0ee43f985e305f625320dbc0fb002e1fdc03889790c42304c23489b708561fba0cdc7dd03360c5c3f240fb802e06e43f281c90ff61f8c07d87ff036e073c3f085dd0fee17ec3f3804b0ea61d743aa89550d92279c1018317037a059428d83ff164202f40148b49034106de21f8591003606dc61d8634839f06e412187e4839306e43f287e3140203ee00b861b01f625f431b87fb002e186c31685f30ce611342fb84690a8216742d087f70c2a1f8413885150fe6088c1f48125037b093c3db41b9802e107433087ff13de03ee3bb8a090c6a26dc21484ba802f005c3f2867701f5066e01882510f6d03ee00b87e513de066c2a880170fca012c3aa89a10cc21ffc07d87fd00621edc2d585630ae62c243f789c7089a11f43f584170bc9066e07d87fd002e1f9420e863482d31ff46098635136e11342fb856308d2300209dc383095103ee07d8017802e1ff432b80170ffa1ffc33480170ffa199c3fd813b049e164402587530e2e05a41598243060e1f84275859f08e612040158b0f0fe505a6025875312aa09c414282870fc61f8411189d9062d04ee3f38773049e1edc12187e1004e0c5a099c47d0fdd005e00b8131817e1f2c2988469136e1fec3f786730899005e0988621002e1fec3fb8c1317ae26dc0d185510ac61fbc22683f7049a142c3ee4131862e005c3fd862d02620f941fb83ff07d20fec3db87f30fd61404125838b089a1f8404385f7003204842b1876882631f8c09887ff0136090c3f080190446012c2c6875312aa)))) (q (q (ReplayFast.packedGroup 6 0x255436481b1046505fe32b881e80db088c09240618022018400f80b880c316ac0308657009a0572030c04b0ab60ec45f882c90096180c2a8801b0c1a195c3aa82b11231012e1508551003616ac00f80b902fe01b401b833d0096018401c824305750186134804b82fe01b419e82a906c207a41218061041210b40254209853a0b0400a8157058a04da0f4c17f00da0cf415485450512096411e806082ff007c154836100360e2c13782750b8616440bf81e30216090c04b8209046105fe13a82aa80db09341548361048605fc2b0807101d6041c160842d0856132c036417f849e090c126801f05520d8400d8bf1057a170c1bc84a50722128c0bf803905660a0c04b81e90c0a195c3ec881f119a0c4458f82f114b10b264fb83fb0f8d05fe15482bd048609341b0801b021615142a1817f020d0af6154836100361644156810b0a8a096400d8551003e02e4126859104860a842d582bb8dc2195c0f3c81f1232079c46642ab86c20aa403885610452158402686570bed01b6036817e85530aec155824d048615042c68361009a1bac1548af2857715041b0801b009a2c7a155c01105550ac651e88cc855715041b0822e8553006432b80e88547207c00c885c8507090411f807a84df14cc1c5898884cb0cf40058259093204b41714229854e012c114422f809a06b20ecc21f04a906b60ec8ad08213084c1088a5481970e2c13a832c812f02e40658269068e06b45488631060e0a0c1c88267012e0142065c24f049a090c1508361003616ac02686e1045e158430286570caa1f6440f8879120e146c06589590e8d025e12784190946129c1348541152218c413282ad0212170c190809684d30d8400d804d045f195c58f41e98cae21720bfc5c300c205fc214842b04d20e2c252839109460acc0d781e904de0614094834907ba08ba134c65f00c105fe0bf818503d20a7c2e1801708d61294159417f8b8616fc030829f0b560a841a4817f002a03ac2b0826905460e2c252839109460bf403d846301721b84159812907ba0e5430286550c5214641fd82cd0ef50a8e00b846a84d30d2424c846b08c609a2030c29f01d201841048a830b860a9c12c800b047e10a424c8185054611aa153c5e704260844114c2c101d50826074812100da09041a4825904aa03ac109821104520b0417e838506c216f2030c0e902da0a7c282803704122a0c2c881210226090412c82550c1e083c129822900c1064625a86c3032101860f78be714da093c49580ad0c1a21a43a9875d02ca1b243d188570fa621cc4aa866f108e2844030420981d20a7c10482130422005458f818500da08fc12a866909360aca104c275006e1414074843d02da0a7c2d582a104b2002c1388225047e10a40c2801505462fc405c846b016a1b841278209151a18343a9875512aa252c11a8223126221ba151c3c109950a7e14f874b01d209640058241047e0884090807b054618dc31a84290ac60a741608157002a18240758137067a0612152c2cd02ca0eca151c57307121702010c32300420caa14fc65f0035022e0458392853709d435642998062050a14bc8910036224a14ac3a3080e02d41ee429380a60032148c891003616da147c27506d102ce05983a6851b092410a81848517163412a40a18bda0284131428981b6092c0058137016a0bf20ddc63503762702143c0a516e10a1623980b507ce2222140c27315a105560a3815484fb0864362427b8072069a13cc21f04b1044610f807a801b0444006413d827a00320a3c147001909ce22f800c80a7014c006405980b200320a2c1450019016e02d800c8213042400640f181e2003207ac0f5001909be31e829e84d318f424742678c7a124a005c64d0015097e328800a84b3193c00542558ca6002a129c4850015092e1e2800a84930a4c0054247852a002a120c28b001508fe144800a84770a5c005422d890e002a114c48d0015089e1e6800a844b0a140054221850e002a10fc59f001508762cb800a81d303a400542178c96002a10ac2910015084e312800a8423188c005420f8c4e002a0e8c52303a10836305871c831b0fec0c642058a260eea101cbf90561068e30581a283f717e438a41b58a6206d20f9c3f90e2507ae1fd81ea824b0fcc09241d58ace0daa033c1d500cd07c6303865a81c7181c07141e78c021d220f1c2e70665075e0388686839f105c16b40758bae01d20bdc5fd02f505ce0248172839701c433641c98c160d6a039c03700e506f62978bd483730ff452841b7889a13e20aec4d102b906ae2968c208147070405141a387e60314116419d8036001a0cdc47d0015061e2328190816b120400540a98542003405a80a90395060e1b88634816b02d447a4095812a16f20b8c40d08f601420b4c38f14f901de03b854e82bb0dc40f1892282ab12c4026c44f001900ce1c5833105f61034019832b095201341d788e682a31154006414b8c560032059c0b30019052600b89f68287005c05c413383e6224a08bc1170a9d034e23d83a4819709e462f40578716170a00dc01b0c3e015a00dc0cb0016006c2b880cb0016006c06981830c75034e30e80b10c65006e00d85ab049a034c28385110675034e3e5824d003604cc22e81430a36146457980d31019050e282864510320e2c17241338b5604cc1b8863a8267093400d851b166d) (q (ReplayFast.packedGroup 6 0x12c2031c38b04ea0a3c0318508827f094c08d412f9732060a07ec5430a8214d2054c22504b100be141825e800b02a40978919000a06dc0cf802f14a902a6097891901522234002801b035e18dc609863b0c3a03f4398813e835f04bc48c8005016105de3a58157816218da002c0050ce6245a002c15710ae04bc48c80a9111a00142d58467053e22ac3d180110fa60934013881882af02a4121888c812f025c254412f987e19a4054888d049a055c40c812f0cae05da097caa1055a195c09741578cae19a4054888d02ae0abc1568271049a206412188570bde089414188730446049448080b50cce245c0ca839102b312c403185c082af02a444681570486215c12688190cd2195c0ca801d04aa056415941a5816a09520cbc01d056506562c6801901d103c6078801d0a750516107825e825302dc094811b00f60514159419384ba07f40b78b2e832318041f980c50c1a256411c418781d2170c52f8391021105e613883d5169611cc145415981522234129815882ef2a84288812f01d200e20b5c14500f5056609081578cce245a09fc365026b007404d84b105be0032097c1890a0a0b94098838b01d2170a094c20f048e04a205bc20f049202da094c0f104c5042e2828124821303a414182a70195030629182a4817b010405e80c1018a064c0e882d1034103ee025858281f302d412f40f5889604ba079c0eb02fe0bf206bc04110fe1a9c45d40cb81d2096205bc0b704c1026628f88cd0a42207c28a89190a1a01c42828251135e0934099405980a601640d7813f0f1a03d43af4097809601442e0842904ce085a010c0210036025c40f88cd01f60262010c01b0042026600f88fa8043006c04b88b50f5e012c1d88021082e04cc3ec8099010f207c034c027008f090c42e40218762052c1c5809709a2012c065802100d2011c04c8086808f006c02340cb87620e2c00d8533019601a40438047912604cc3308047016a0142065c01b0a66207c1c584b90a0e17f40658893010f006c40f81650a0e17f42f880d70486170442e81ef024205d4043886907d2241a065c165071617c433081f50196065c30640d78036163410e82a30cc2090c4494021948e0082065c38b00360ffc1f487d9120e02d40e7821f0b82077c12a4097812e0dd40a540978036007c47d85f1009610f404b85fb051e233428c83fb059a110c30640978036007c47d85f1009610f414788cd0a320fec16681d9120e05fc10982110bed012e00d801500c6012c046c6611125012e00d806317be018c00d801f11f601340ac85ab02ba24641b08b1f0a820234137881f0aa20ffc285804a811b006c02680630b5605742a8843d003e07a2031c657002b0aa41b0801502fe17a4109821101ad0056026801b002a241c07c806100c6025c01cc25504a6048200ac0f300c20e2c00a810b0b8600e410d81210506094c12a40398a8a04a401c8511021100e6030838b0b8607bc2a185450036041c005816d03ba1164129807b011a032c16380390a362464335888c807300e42a8801b026a24640b28186826b06242a180390a8a006c03083610aa210f40ab81350329055e0c4866b111a05ac0c8412980c2006c1c5812904fa094c0054129903e19ac403410b8a0a042621e801f0e2202e204bc06100c6025c1594015803603cc030836102160054282843d003e1c440d24015802a055c14e82bf05820e2c2e183230b22105c0d640f380c20e2c1b085610a5a1d14160801502ae170c15f8323064e116420b808d04aa0a0c0d6406186c204242b082a9009a1d1400a8157058a0b0c06b897100c205e206bc157058202d41ed83e3081e095409481ad0442035a030c1090ac20d8402688db00362c7c11885f3055207041cb806101e609b4135847315a205dc5af423186c204242b0804d003e1e820bcc037045101862f781090ac20d842a8843d09661d54335876315a218bc0308613044a2d7a084c2a906c205e4084801f11ea08c421e817f0e222402118c17906c214142ad82e5054e099440c417986c205e4282855b0a320b9407482a704ca20320bcc01f02f20d8410482a902fe230c13f88c08413084c10888da82f3006c00f8be702f20fec05c41798aa210f40fd860d0eaa05e416680b882f3154421e8179017107ee2e985d501720b340fd41e997ce233448c88fb0a320fec16681790eaa18342e985d503f507662ff8397132218320bfc0b5001505de112825482e302d42444135871609d42e1800b04b2041c0ee8459051a039c004808d01960bbc1df84ac812f126c0ec830680c30aa404b806104aa126c096c2530a75025e02582a90ac207041b0826f003e02e4026829d002a055c57982430f121ca415a824f004e2982031c01f07160aa4031852d0b86086c0908357050604b4028840d012d018e154826f009604c403140df8fb2217443c83ff01bd018e00f8bf104e202e4154826f00961544121824f055a0abc0b88225050608fc03e8063109e1ee44048803100a20643a3822309721d4c3aa8955134214fc0bb4063849e090c025801b00c601340d84063849e090c00f80b900960a841b080630072013400a80530269018e5f8843d0b561b8403188630f7e1e040134171849e090c00f82a904de0e2c025801b012e05fc0b88657036315443ec891902b221745f3850b02ca308c0ba872f0e6e) (ReplayFast.packedGroup 6 0xc4121881f10ba180402982550b1a06541518923027a089c0fc825f060e035c10988cd163e0e0c0a584b0817700c401c8015103e001445a87af005211cc05a8907012f011c049c51b0be217fc1f9860d0eaa268406187530e2e059406281c903460f541e8816f02ea177c1ce8ae509ba11c40e18c0a806300a41218039002a207c002851b0be200a442e860100a2014c12a858d054604f4113825f060e179c1078213056621e458f81ef0236088c08980930c1a1d4c3ae89550d92284459483ed032a00142f88601002a207c28d80390c1a1d6c37e87530e2e22d43d78923012e03140c8816d02de00c417880ff0a720c0c0f0820d11f5025e483840d080e23340e288fa81270f941ff80f511f5014e300851b116a17c41388225050621e403e80c90446183409287530eaa241c4aa894b1342056c11b816703b602ec14a88fa80a32174300847304a602d408d890707e60314306875312aa1c5c4968271032d005601c8029002a014c028824310050146002855d0be200a43008097019603c412a821f01d20c1c09882b30b7612c4028843d07ca18343aa87630126079440240f18052090409081348197199c0f640978c0215742f8847304a602d440a83f3018a199c0f6812100c6025c30680930ea61d54402871713421d8c13586130f320f443178813072a177c21e84d7058e0acc25083c6812f141428381868127199c02b81ec80c7094c09080b5102a09c41128283042e20141c885c30446042a029c039002a00a412180050052014c333855d00c609540788307012603a428583e50b260522049c029000a199c029806304aa03c4183858d0a3615742f8885b12ae04a2031c0050052014c33381650a3615742f8847304a602d453680930242025c031885307e6142c30680e9035e1d7412c82fd10961b242f3813702da13ea031c05302ca146c2ae85f1032a018c28584bd0c1a06bc3ae825905fa1b242f3813702da13ec0c888c280c705942ae85f107ca0fcc1ff814910de1e6c031822304d6184c25c8beb02ea289c08f872f03ee255422489d90cde10841d08198812f0014014866708e602d404980530aba083c04b885307e6142c0654097841e00a40028053032a0962049ca6d0a3617c442d890507e6031430687530eaa1c5c4d083d10bbe2c52029c6670aba09c411082410506053c02980c90a16024c1c880e902420562049c1650a36157425e85f110b604944828007080e007c04940538482088411282710cce146c2f880b500a6048443b885b00da2412029c221016a29b410b8283029e0904138866702ca146c2ae85f100a6142c30684bd0ea61d743aa89550d92268458a84b7012e06bc17e813702da13ec5ec884a812f216c4dc8904802b00e401480150cce07b42c88097032e04d600285f1005209c4112822105062014401814f0722088c258805102b2012c07485c502620bfc092840d1029025e014866703da16440cb819b04a60a0c10b83910d0209ec5794015807200a43338243000a146c2f88029002a025c12a858d01e20c1c159859110b60064094c25f0bce083c43b8223000e04a40f084070a720bf448280ff02da0642078c58d043e089c00c885a812f094c08d8196802b00a41128241002a0a0a029c3e507e60524482838b012d005601482a1002e014c3708007032a0e440d38015026903261f2817d029100e601c80290022090c3de4039810a06fc07880290192004400e82b30cce1f5c0ca8038819300a400e800502ca146c2ae86010be209c41128241050601f400887c30ede1efc333822304d6184c3eb8195072204840ac8473016a1f3c04b83e50c1a1d4c3aa89550dba1c5c4d084b5142208dc12d81c9069a032421181a881e300a4078824f03e903d609d80f5095d04ee05a819b120e0fbc4668b1f08ae04ea09ec21104960962094c255095e163422b844b0032092c5884111816a1f3a078c0290542005c1a7801d01e20acc2c880fb8cce001a078c01d04820a0c08d824f0cce001c0ca83910d0209ec0ac819b14c102de11280b7060e0acc09f814480af083c11280f104c50116112812880630f4c1ea8425073e0112014c0170052004405c80310cd607d2014c057048a00a202bc01702ee001401481d900221f04422860101720634440889303d6222433388910a660e2c02b80fb080204f40a3811104f903ee0ec804d04e603ec5688065843a16f202bc60108e6094c3cc82190e2e015c03241eb816a103433388910a660e2c02884ab027a013410c8a42831b07ac449874b031907ae43f8755129615740f540578a0a141c28c80e900ae22020fec0030171043e0878af283f702d4107817f04be163407482150545077610f81dc83d3084410e817e810b00440fa4029802200a404287b8805300a4008866b053207d2014c02902ee224a014c011000a00a40f4415383de07ea014c7c102a6005c2d5855d0a3617c40b280b907fe142c074802911020e2c13a85c303de07ec3a385ff1112103405a868e83f71d742378754805315741ff850b0a3617c40b28041059a196426d85d30bfe07ec39b873515d2111c36486fd05f200a418986f30e160e020fac6790fb107a600881d902860ec401886790cd604ca0efc0a50c85077611d825483b3000c0a141d184220a220e7c20f049209e20d7c2750536297c084418384a6))) (q (q (ReplayFast.packedGroup 6 0x5c1268251026501ce057828680d7005c04a8009006f01bc07d402f81b20074038803701fe082c109819b009a0a4c017403781b601ac06c80710126030407b80eb057e0b0410983ac8013025400b80730cae00c4008801700ee17ec01b801700e202c401b807101260b1c067804b003a005c47d81f507fe2174004890708020e5c06284730686266a03bc65d000d01ce32b824d011901be03880e9006e01bc1c5804f00e608a2004c0d9001100ce038824b0422025c0194029803a12bc00e82530052046c1418196806701dc05d400981ae002401940f38716164401f85c480df03cc03880e900de0a9a079c07101d203ca04ac6770cbe0254085867300a5042e04a86770a91041600b86690265025600b8095053e042204ac65f020a19cc3348094820b005c08281098ce6001a07ec0d900e201a404982c706ba04544cd80fd120d041606c80e9035e013c10d81088123038c0484101804600ea05dc1d101b202ea075c0710a49012615b82b9112e0524024409580e2248c074803702020a9c04a800b01d6041411682fc80932a74291804117e500e601c8048802b00540c94107802a04ba001c1ab000500ce0198002820b0574001410383fe000a02fc05f0005023e0478002814f029c001410183ae000a051c0a3000503fe0a6800281ef072c00140f191d6000a071c469000502fe05f800280df01bc00140e18f96000a039c0730005037e0de800280e301c400140db8a06000a06cc2770005035e0c58002806f00dc00140cf8a52000a064c7450005013e0278002818f0d4400140c182c6000a05ec15f000502c65898002815b277c00140ab867e000a04fc5610005025e086800281271394001408b8a5a000a042c2e10005020e2b7800280d7031c001406989c6000a02dc4e7000501662748002808f131c0014045898a000a01fc1c1000500e6297800280570b6c001402185ba000a00ac4d10005003e1ac808a800b09344014003802a197c00b80b9000a000c00a40058056093c01c8021002e067449180050b22011405580f70e0d001600280470a3607d41ff8017002a17ec095875b0dfa1d545a4875312aa00e401085f10cc222d443c89230b22065c12182710dc2037c0078203020a01b419986f1007e0be45528058808b016c0224047802a011c001c0210cc2000a023c0150cae00840238067849a207a023c0b1008d01664668059036e11740cf88da80b323340db848b0c75011e0db863b049a020a022c30100b1008601080398cba0052010c0210057195c00a402180720054002802103da01240038923082616c40db81b50c6e304c588863b0bea0f9420384150cc621dc2a88325119614e448282fd0a1601040c081c710b5008600a80050072198414b801b008a019c010881f00d202e4035802b0292233402380050a3617c400a85fb0c1a1d6c37e875d0d921a4c06b81f70082059445a80bd01c101ae01c801500d202e4002801b00ce207c0b28045004217ec2f884b900d6052446682ff019e13f406b8551058e07bc2df84c90b1a038c483406b80720054330829700d202e402280670036207c0028021071607841b984ab028204840238473000a146c06c801b116a1ebc00a822b0032024c2c689070b8211ec31f81b080d3001401c801b00ce207c02283ff00d20304466406980d2011400280390036019c40f80150cc20a5c01088b50f5e0e2c0f1827506da241c239809680d300e400d8067103e011400a88b50f5e1984034829680cf00e400a8661049a0a5a022c0850073197c00ac0150cd2019c01c8015000a027c06480db008e08ac061804510f221740a182230c0201ac3ad86fd0eba1b2434987530e7225543aa84030a3622d43d780f1119a083408e80ac81e32d2450882cd03e601040b08a2f06fa040410040db813e2f7a064c09f01e2207a04fc067002a1d2c339809e8177036c1258106813b09c404e8282815b03a42c881ae80cf005433980150cd202b40c480670072005405d8923000e1d2c31a8637173206ec081824304b2002c120823f09220e8c0ea84cb030902ee0338039053e315c056806700720a7c05d87d9000a059400a80c90aa203fc46681f30eaa090c035860110b903260338039053e032402340ff81d209d40b485bd070a0422064c0ad0c02019c0748039053e001428d85f102ca062400a83f703ce183413a8153035d02b600a80f1019202b2078c24d007103260338039002a0a7c07840a9841e02a2033c039002a001400880c901fe019c33480c38ce6248a033c2a10b56090c370866902ea00640b285fd0a0e17c43d787d9080601ac28588690ea615540f7895500ce030c590887881ff005401c80c901eb093405640c9802200e400a80050e9618d42a885f10bfa032407a8c2313421d54035869c81eb00e4002801500220324078c67303d903262fe85f10e9618d42a886370ac6032461189a10eaa01ac3458bbf0a1503263a586350ac626dc31b815101b9030e1078225039e0acc12f812302d502ee12780388107020c08740398072005405d86730532014a05dc6190cee0052057c09b03bd027e31a863702a20c22029c74b112218dc36c8634807300e414c8052807300e44f080af0071014e2a48014807300542a4867100630044099401582ee0052014c09f05250056014824d005200e400a80bb000a) (ReplayFast.packedGroup 5 0x140f68037001a00cc12688090f7205ec3a9875d0eaa1a4c4a58041008e20540048005002605c405c89551642184c12b86dd004609ac0008121048202d407c82550bce16e42da80688003002411182a1003a0acc1388283013a096c03e8001007a06e4211802f01c9008e01f859100f2008c01d404780121c5c28785fd05e601b4062817880470024002801302e207a401180c700b606cc2f3823f01f1010602b88048063197412786570062216c070885c8063195c02080310cbe011c024c923000e02fc08340478012195c0fa80e10f5e22d4022c0270285010e00288cd01c2232a020c1ed01c2019a019c00512c900c60188005002e001c01f8591006500de31680f48067040402d401b920e006c4824029801205d400c858d04aa066c05a8253014600a44658021120900a60d38391070e01ec014802112e2011410881168053082446d8045022d0086004850f0bfa12cc17983ef0ea607c44aa873900ea08d41bb82710bbe0e6c12a400d8012004c41581710019007e00485fd00921f0a006c14905921f32002c005002a00140708109000a02fc3398106800b00440148017000a00343ec88fb0486002428885fd0e8e1d4c4aa85f3116a1ebc0c4885d0546009c2c680211246020402880b700860952006c243000a005c00f80fb0012007415085ab0716022c37080190b1a013c2de85c30096048410d84b1024e11fc00680c900b90016121824d103e032c00285ef003a09341c5808b0f72195c01984b104e6012c026806515e500ce031812c803f007c01080fa805700ac1b34021811603ca00fc02103c2007c02f80b3078d00a60088143001219a43d788b50fb200a412680868053026c01480c28063026c02380a5058900a601f808b015a016401482be805f03bc09c40098022005c004802f04861a6c0e980bf012218da017c011002e00240178243006200dc09940318012090c082402f8022002400b82430cae04ca014c08500b1002604a800902ee025400480170cba067200ac0bf02ad002604a8017001201ac00a803117be005c0378007013201dc40f885d11f618043a3875d0d920154349875312aa0ffc0fc85f3116a01c400e8029119a01045178c4502da00bc43c8b21034201f41bf828306220acc17880d1044e04da017c01700e2083c11280f9014100a600b88fb10ba180400380990e8e1d544a580fc802b005c035803100d6217404a800900ee207c30080b710f2005c47d806f000e026412781f50e8e1d4c4aa8a1116421d6c37e875d0d921a4c2f9805107fe00cc45a87af003a052c01784b1005223341bc841900820c441e48a2f06261a94167801480ef)) (q (ReplayFast.packedGroup 4 0x84c005800700c2087c2d9807f004900160008004800700040078003045d003e00080070716003c2e281030b86027c0d6821f0336034c03f84008033001c00080530a91003e103821900fe060a006c0170019001e000868d000e0a6400080d4801b00040fe4007800216ac330865f0521001605680728003090c0088001000a217405f863701c626dc0a886ea800b001c00a8009000a00340c480310002001c0fa800f0b5600d400c858d00261ebc45a81cd02e205fc05c85e70426009c05e400f8012062400280130086023c0248bb301c2006c3d7817103f6008a006c007001a02fc07189b7036e0372006c00100cd001e00080070ce6012407087d90012023c00c858d01c21ebc02280050156164401d800f0b81001e33981ed01c203d2000c66701da199c00485ef0bfa00c40028001003214440ba858d003e19a4006860d0ea61d744aa86930d9200bc01080070446276411c8271005209541028110800f00240028031001a00642c68007003a00240ba8005002613bc01680330f0221bc0b880238172009c011403383de0894532818e805f00242fe8511000a0034306875312aa00642c681750f8e232c02b8867044627640c88271034a230a00ec0a90f7d001e0048031000a05cc00388770746083c0788526800300242f785fd0062) (ReplayFast.packedGroup 3 0x11002e000c00081d30231000e33580018002001400180150cce224a002c673000700240008891000e006400b80b90be61f041ff800d0bfa1e1443e8003100e1444013860d108a1d4c38b8005019a004c14281dd00fe002c00784b108020e441c38c4312a206b2007c001009a0a02005c21d0422002a002c001000e0e2c002804b0106027c0d682130336002c258821f00fd0016000838b0116029c2de821d043e039c044800515a209cc015400583360552001c001001222440038019002e02e401c80df0006033450c87530e2e0a140028083035a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h60 h64 h74 h90 h92 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u94 := (R u92 (R u90 (R u74 Z1326 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3980,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1209,(R u60 Z2240 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z341 7),Z4067,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1581,Z2414,Z3320⟩,⟨⟨(R u74 Z679 74),Z4141,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1817,(R Z2645 u123 123),Z3663⟩,⟨Z958,Z2035,Z2800,Z3907⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3998,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1233,(R u37 Z2281 37),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z431 65),Z4086,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1606,Z2468,Z3386⟩,⟨⟨(R u71 Z739 71),Z4161,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1864,(R u60 Z2665 60),Z3746⟩,⟨Z1050,Z2086,Z2843,Z3926⟩⟩,⟨⟨⟨Z161,Z4016,Z161,Z161⟩,(R (R Z1393 u89 89) u123 123),Z2335,Z3231⟩,⟨⟨Z499,Z4105,Z499,Z499⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2503 57),Z3508⟩,⟨Z794,(R u101 Z1896 101),(R u101 Z2729 101),Z3792⟩,⟨Z1105,(R u74 Z2150 74),(R Z2909 u128 128),Z3945⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4050,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1495 u89 89) u94 94),Z2371,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4122,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,Z1754,(R Z2588 u122 122),Z3593⟩,⟨Z868,(R u101 Z1939 101),Z2780,Z3868⟩,⟨(R u71 Z1165 71),(R Z2221 u123 123),(R u57 Z2927 57),(R Z3963 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3985,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1217,Z2251,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z363 71),Z4071,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1588,Z2421,Z3325⟩,⟨⟨Z687,Z4146,Z687,Z687⟩,Z1834,Z2650,Z3689⟩,⟨Z970,Z2053,Z2804,Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4003,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1254 57),(R u101 Z2304 101),(R u121 Z3149 121)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4090,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R u64 Z1622 64),Z2476,Z3424⟩,⟨(R u71 Z748 71),Z1868,Z2679,Z3756⟩,⟨Z1056,(R u121 Z2102 121),Z2856,Z3930⟩⟩,⟨⟨⟨Z186,Z4037,Z186,Z186⟩,(R u92 Z1425 92),(R Z2353 u14 14),Z3253⟩,⟨⟨Z512,Z4109,Z512,Z512⟩,Z1723,(R u121 Z2525 121),Z3515⟩,⟨Z800,(R u101 (R Z1904 u69 69) 101),(R u101 Z2738 101),Z3830⟩,⟨(R Z1126 u94 94),Z2170,(R u57 Z2915 57),Z3949⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4054,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1504,Z2375,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R u92 (R u74 Z588 74) 92),Z4128,(R u92 (R u74 Z588 74) 92),(R u92 (R u74 Z588 74) 92)⟩,Z1760,(R (R Z2593 u82 82) u122 122),Z3619⟩,⟨(R Z885 u26 26),(R u37 (R u7 Z1962 7) 37),Z2786,Z3877⟩,⟨(R u71 Z1172 71),(R u60 Z2226 60),(R u121 Z2940 121),(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3989,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1222,Z2258,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z368 71),Z4075,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1592,Z2430,Z3335⟩,⟨⟨(R Z702 u94 94),Z4151,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1843,(R u60 Z2656 60),Z3708⟩,⟨(R Z992 u28 28),Z2057,Z2817,Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4007,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1358,(R u101 Z2313 101),Z3192⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4095,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1640,(R Z2485 u128 128),Z3437⟩,⟨Z758,(R u37 Z1879 37),Z2689,Z3776⟩,⟨(R Z1073 u69 69),Z2117,Z2886,Z3936⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4041,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u92 (R u90 Z1434 90) 92),Z2361,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z526,Z4114,Z526,Z526⟩,Z1728,Z2541,Z3572⟩,⟨Z805,(R u37 Z1915 37),Z2753,Z3854⟩,⟨(R u7 Z1135 7),Z2193,(R u57 Z2919 57),Z3953⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4058,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1553,Z2380,(R u64 Z3280 64)⟩,⟨⟨Z628,Z4132,Z628,Z628⟩,Z1765,Z2616,Z3644⟩,⟨Z922,(R u101 (R u71 Z1988 71) 101),Z2792,Z3896⟩,⟨Z1183,Z2232,(R u60 (R u57 Z2948 57) 60),(R Z3971 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3993,Z35,Z35⟩,Z1227,(R Z2273 u124 124),(R u57 Z3124 57)⟩,⟨⟨(R u1 Z402 1),Z4080,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1598,Z2462,Z3375⟩,⟨⟨(R u7 Z720 7),Z4156,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1849,(R u60 Z2661 60),Z3718⟩,⟨(R u92 Z1014 92),(R u57 Z2070 57),Z2836,Z3922⟩⟩,⟨⟨⟨Z141,Z4011,Z141,Z141⟩,(R Z1365 u28 28),(R u101 Z2322 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u74 Z488 74),Z4101,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3469⟩,⟨(R Z782 u14 14),(R u101 Z1890 101),(R Z2699 u124 124),Z3784⟩,⟨Z1083,(R Z2140 u10 10),Z2892,Z3940⟩⟩,⟨⟨⟨Z290,Z4045,Z290,Z290⟩,Z1469,Z2367,(R u64 Z3266 64)⟩,⟨⟨Z546,Z4118,Z546,Z546⟩,Z1749,Z2563,Z3578⟩,⟨(R u65 Z853 65),(R u101 Z1935 101),Z2766,Z3862⟩,⟨(R u7 Z1149 7),Z2201,(R u57 Z2923 57),Z3958⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4063,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1566,Z2406,(R u64 Z3284 64)⟩,⟨⟨Z644,Z4136,Z644,Z644⟩,Z1791,Z2639,Z3653⟩,⟨Z935,Z2011,Z2796,Z3901⟩,⟨Z1195,Z2236,(R u57 Z2954 57),(R Z3975 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1210,(R u60 Z2242 60),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z342 7),Z4068,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1582,Z2415,Z3321⟩,⟨⟨Z680,Z4142,Z680,Z680⟩,Z1818,(R Z2646 u123 123),Z3665⟩,⟨Z961,Z2048,Z2801,Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4000,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1248 57),(R u37 Z2285 37),(R u121 Z3142 121)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4087,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1608,Z2470,Z3388⟩,⟨⟨(R u71 Z740 71),Z4163,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1865,(R u60 Z2667 60),Z3750⟩,⟨Z1051,(R u121 Z2093 121),Z2847,Z3927⟩⟩,⟨⟨⟨Z163,Z4034,Z163,Z163⟩,(R u92 (R u90 Z1421 90) 92),Z2340,Z3237⟩,⟨⟨Z500,Z4106,Z500,Z500⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3509⟩,⟨Z797,(R u101 Z1898 101),(R u101 Z2732 101),Z3823⟩,⟨Z1106,(R u74 Z2156 74),(R Z2910 u128 128),Z3946⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4051,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1496 u89 89) u94 94),Z2372,(R u64 Z3272 64)⟩,⟨⟨(R Z571 u28 28),Z4123,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1755,(R (R Z2589 u82 82) u122 122),Z3601⟩,⟨Z876,(R u101 Z1940 101),Z2781,Z3874⟩,⟨(R u71 Z1167 71),(R Z2222 u123 123),(R u57 Z2928 57),(R Z3964 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3986,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1219,Z2253,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z364 71),Z4072,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1589,Z2424,Z3327⟩,⟨⟨(R u74 Z689 74),Z4147,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1839,Z2651,Z3691⟩,⟨Z973,Z2054,Z2805,Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1341,(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨⟨(R u74 Z479 74),Z4091,(R u74 Z479 74),(R u74 Z479 74)⟩,(R Z1627 u28 28),(R Z2482 u128 128),Z3427⟩,⟨(R u71 Z749 71),Z1869,Z2680,Z3757⟩,⟨Z1060,(R u121 Z2106 121),Z2859,Z3931⟩⟩,⟨⟨⟨Z187,Z4038,Z187,Z187⟩,(R u92 Z1426 92),Z2356,Z3257⟩,⟨⟨Z515,Z4110,Z515,Z515⟩,Z1724,(R u121 Z2529 121),Z3521⟩,⟨Z802,Z1905,(R u101 Z2742 101),Z3833⟩,⟨(R (R Z1127 u82 82) u94 94),Z2179,(R u57 Z2916 57),Z3950⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4055,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1509,Z2376,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z599,Z4129,Z599,Z599⟩,Z1761,Z2594,Z3620⟩,⟨(R Z889 u26 26),(R u37 (R u7 Z1971 7) 37),Z2788,Z3880⟩,⟨(R u71 Z1174 71),Z2227,(R u121 Z2942 121),(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1223,Z2260,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z369 71),Z4077,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1594,Z2434,Z3339⟩,⟨⟨Z705,Z4152,Z705,Z705⟩,Z1844,Z2657,Z3710⟩,⟨(R Z994 u28 28),Z2059,Z2830,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4008,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1362 u28 28),(R u101 Z2316 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u74 Z484 74),Z4096,(R u74 Z484 74),(R u74 Z484 74)⟩,(R (R Z1656 u94 94) u128 128),(R Z2486 u128 128),Z3439⟩,⟨Z775,(R u37 Z1880 37),Z2692,Z3780⟩,⟨(R Z1075 u69 69),Z2122,Z2888,Z3937⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,(R u92 Z1437 92),Z2362,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z529,Z4115,Z529,Z529⟩,Z1730,Z2547,Z3574⟩,⟨Z811,(R u101 Z1932 101),Z2758,Z3858⟩,⟨(R u7 Z1137 7),Z2194,(R u57 Z2920 57),Z3954⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4059,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1554,Z2382,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z629,Z4133,Z629,Z629⟩,Z1773,Z2618,Z3645⟩,⟨Z924,(R u101 (R u71 Z1997 71) 101),Z2793,(R Z3897 u14 14)⟩,⟨Z1189,(R u60 Z2233 60),(R u60 (R u57 Z2949 57) 60),(R Z3972 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3994,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1228,(R Z2275 u124 124),(R u121 Z3132 121)⟩,⟨⟨(R Z410 u10 10),Z4082,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1600,Z2463,Z3382⟩,⟨⟨(R u7 Z722 7),Z4157,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1850,(R u60 Z2662 60),Z3721⟩,⟨(R Z1019 u82 82),(R u57 Z2074 57),Z2837,Z3923⟩⟩,⟨⟨⟨Z155,Z4012,Z155,Z155⟩,(R Z1366 u28 28),Z2325,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z493,Z4102,Z493,Z493⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2493 57),Z3488⟩,⟨Z787,(R u101 Z1891 101),Z2700,Z3786⟩,⟨Z1097,(R Z2141 u10 10),Z2895,Z3941⟩⟩,⟨⟨⟨Z293,Z4046,Z293,Z293⟩,Z1470,Z2368,(R u64 Z3268 64)⟩,⟨⟨Z551,Z4119,Z551,Z551⟩,Z1750,Z2564,Z3579⟩,⟨(R u65 Z856 65),(R u101 Z1936 101),Z2770,Z3863⟩,⟨(R u71 Z1158 71),(R Z2217 u123 123),(R u57 Z2924 57),Z3959⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4064,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1572,Z2409,Z3317⟩,⟨⟨(R Z646 u69 69),Z4138,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1799,(R Z2641 u123 123),Z3656⟩,⟨Z938,Z2023,Z2797,Z3902⟩,⟨Z1197,(R u60 Z2237 60),(R u60 (R u57 Z3000 57) 60),(R Z3976 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1212,(R u60 Z2243 60),(R u57 Z3012 57)⟩,⟨⟨(R u7 Z343 7),Z4069,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1583,Z2418,Z3322⟩,⟨⟨(R u74 Z683 74),Z4143,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1822,Z2647,Z3666⟩,⟨Z964,Z2049,Z2802,Z3909⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4001,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u57 Z1250 57),(R u37 Z2287 37),(R u121 Z3143 121)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4088,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1614,Z2472,Z3390⟩,⟨⟨(R u71 Z745 71),Z4164,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1866,Z2674,Z3752⟩,⟨Z1053,(R u121 Z2096 121),Z2850,Z3928⟩⟩,⟨⟨⟨Z164,Z4035,Z164,Z164⟩,(R u92 (R u90 Z1422 90) 92),Z2341,Z3251⟩,⟨⟨Z503,Z4107,Z503,Z503⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2519 121),Z3510⟩,⟨Z798,(R u101 Z1899 101),(R u101 Z2734 101),Z3824⟩,⟨(R (R Z1123 u82 82) u94 94),(R u74 Z2161 74),(R Z2911 u128 128),Z3947⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4052,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1498 u89 89) u94 94),Z2373,(R u64 Z3274 64)⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4124,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,Z1758,(R (R Z2591 u82 82) u122 122),Z3608⟩,⟨Z877,(R u101 Z1941 101),Z2783,Z3875⟩,⟨(R u71 Z1169 71),Z2223,(R u57 Z2929 57),(R Z3965 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3987,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1220,Z2254,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨(R u71 Z366 71),Z4073,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1590,Z2427,Z3328⟩,⟨⟨(R u74 Z691 74),Z4148,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1840,(R u60 Z2652 60),Z3701⟩,⟨Z980,Z2055,Z2806,Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1353,(R u101 Z2310 101),Z3158⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4092,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R u92 Z1637 92),Z2483,Z3432⟩,⟨(R u71 Z751 71),Z1870,Z2685,Z3763⟩,⟨Z1064,(R u121 Z2109 121),Z2863,Z3932⟩⟩,⟨⟨⟨Z188,Z4039,Z188,Z188⟩,(R u92 (R u90 Z1431 90) 92),Z2358,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z519,Z4112,Z519,Z519⟩,Z1726,(R u121 Z2532 121),Z3534⟩,⟨Z803,(R u37 Z1910 37),(R u101 Z2745 101),Z3835⟩,⟨(R (R Z1128 u82 82) u94 94),Z2181,(R u57 Z2917 57),Z3951⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4056,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1515,Z2377,(R u64 Z3278 64)⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,Z1762,Z2597,Z3632⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z2790,Z3881⟩,⟨(R u71 Z1175 71),(R u60 Z2229 60),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3991,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1224,Z2262,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z370 71),Z4078,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1595,Z2435,Z3341⟩,⟨⟨(R u7 Z713 7),Z4153,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1845,(R u60 Z2658 60),Z3712⟩,⟨(R Z995 u28 28),Z2064,Z2833,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4009,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1363 u28 28),(R u101 Z2317 101),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4099,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1659,(R Z2487 u128 128),Z3441⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),(R Z2697 u124 124),Z3782⟩,⟨Z1076,Z2138,Z2889,Z3938⟩⟩,⟨⟨⟨Z288,Z4043,Z288,Z288⟩,(R (R u92 Z1445 92) u124 124),Z2365,(R Z3263 u123 123)⟩,⟨⟨Z538,Z4116,Z538,Z538⟩,Z1732,Z2553,Z3575⟩,⟨(R u1 Z814 1),(R u101 Z1933 101),Z2760,Z3859⟩,⟨(R u7 Z1139 7),Z2195,(R u57 Z2921 57),Z3955⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4060,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1564,Z2385,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z631,Z4134,Z631,Z631⟩,Z1787,Z2619,Z3651⟩,⟨Z926,(R u101 (R u71 Z1999 71) 101),Z2794,(R Z3898 u14 14)⟩,⟨Z1193,Z2234,(R u57 Z2951 57),(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3995,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1229,Z2276,(R u121 Z3136 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4083,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1604,Z2465,Z3384⟩,⟨⟨(R u7 Z725 7),Z4158,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1858,Z2663,Z3722⟩,⟨Z1025,(R u57 Z2076 57),Z2839,Z3924⟩⟩,⟨⟨⟨Z156,Z4013,Z156,Z156⟩,(R u92 Z1372 92),Z2329,Z3211⟩,⟨⟨Z496,Z4103,Z496,Z496⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2497 57),Z3495⟩,⟨Z788,(R u101 Z1892 101),(R u37 Z2710 37),Z3789⟩,⟨Z1098,(R Z2143 u10 10),(R Z2906 u128 128),Z3943⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4048,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1487,Z2369,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z555,Z4120,Z555,Z555⟩,Z1752,Z2565,Z3589⟩,⟨(R (R Z859 u82 82) u89 89),(R u101 Z1937 101),Z2771,Z3864⟩,⟨(R u71 Z1161 71),(R Z2219 u123 123),(R u57 Z2925 57),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z334,Z4065,Z334,Z334⟩,Z1577,Z2411,Z3318⟩,⟨⟨(R Z647 u69 69),Z4139,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1813,(R Z2642 u123 123),Z3658⟩,⟨Z947,Z2029,Z2798,Z3905⟩,⟨Z1201,Z2238,(R u60 (R u57 Z3001 57) 60),(R Z3978 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1215,Z2250,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z362 71),Z4070,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1586,Z2420,Z3324⟩,⟨⟨(R u74 Z685 74),Z4145,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1833,(R u60 Z2649 60),Z3670⟩,⟨Z966,Z2051,Z2803,Z3910⟩⟩,⟨⟨⟨Z88,Z4002,Z88,Z88⟩,(R u57 Z1251 57),(R u37 Z2291 37),(R u121 Z3144 121)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4089,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u64 Z1616 64),Z2474,Z3401⟩,⟨⟨(R u71 Z746 71),Z4167,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1867,Z2676,Z3754⟩,⟨Z1054,(R u121 Z2100 121),Z2855,Z3929⟩⟩,⟨⟨⟨Z185,Z4036,Z185,Z185⟩,(R u92 (R u90 Z1423 90) 92),Z2346,Z3252⟩,⟨⟨Z509,Z4108,Z509,Z509⟩,Z1712,(R u121 Z2523 121),Z3512⟩,⟨Z799,(R u101 Z1901 101),(R u101 Z2736 101),Z3829⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z2164 u122 122),(R u57 Z2914 57),Z3948⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4053,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1502,Z2374,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨(R u74 Z573 74),Z4125,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1759,(R (R Z2592 u82 82) u122 122),Z3616⟩,⟨Z880,Z1957,Z2784,Z3876⟩,⟨(R u71 Z1171 71),Z2225,(R u121 Z2939 121),(R Z3966 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3988,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1221,Z2256,Z3105⟩,⟨⟨(R u71 Z367 71),Z4074,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1591,Z2429,Z3331⟩,⟨⟨(R u74 Z696 74),Z4149,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1842,(R u60 Z2655 60),Z3707⟩,⟨Z982,Z2056,Z2811,Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1355,(R u101 Z2311 101),Z3183⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4094,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R u92 Z1638 92),(R Z2484 u128 128),Z3433⟩,⟨Z754,(R u37 Z1873 37),Z2686,Z3775⟩,⟨(R Z1072 u69 69),Z2112,Z2882,Z3935⟩⟩,⟨⟨⟨Z191,Z4040,Z191,Z191⟩,(R u92 (R u90 Z1432 90) 92),Z2359,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z523,Z4113,Z523,Z523⟩,Z1727,Z2537,Z3550⟩,⟨Z804,(R u37 Z1913 37),Z2748,Z3841⟩,⟨Z1129,Z2191,(R u57 Z2918 57),Z3952⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4057,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1523 u14 14) u26 26),Z2379,(R u64 Z3279 64)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4131,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1763,Z2615,Z3633⟩,⟨Z919,(R u37 (R u7 Z1974 7) 37),Z2791,Z3895⟩,⟨Z1182,(R u60 Z2231 60),(R u60 (R u57 Z2947 57) 60),(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3992,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1226,Z2267,(R u57 Z3123 57)⟩,⟨⟨Z386,Z4079,Z386,Z386⟩,Z1597,Z2439,Z3352⟩,⟨⟨(R u7 Z714 7),Z4154,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1846,Z2659,Z3716⟩,⟨(R Z996 u28 28),(R u57 Z2067 57),Z2834,Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1364 u28 28),(R u101 Z2320 101),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4100,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R u37 (R u1 Z1666 1) 37),Z2488,Z3446⟩,⟨Z777,(R u101 Z1889 101),(R Z2698 u124 124),Z3783⟩,⟨Z1080,(R Z2139 u10 10),Z2891,(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z289,Z4044,Z289,Z289⟩,Z1447,Z2366,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z540,Z4117,Z540,Z540⟩,Z1734,Z2562,Z3577⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),Z2764,Z3861⟩,⟨(R u7 Z1148 7),Z2196,(R u57 Z2922 57),Z3956⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4061,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1565,Z2392,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z635,Z4135,Z635,Z635⟩,Z1788,Z2620,Z3652⟩,⟨Z932,(R u101 (R u71 Z2000 71) 101),Z2795,Z3900⟩,⟨Z1194,(R u60 Z2235 60),(R u57 Z2952 57),(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3997,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1231,(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4085,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1605,Z2466,Z3385⟩,⟨⟨(R u71 Z736 71),Z4160,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1861,(R u60 Z2664 60),Z3724⟩,⟨(R Z1049 u5 5),(R u57 Z2080 57),Z2841,Z3925⟩⟩,⟨⟨⟨Z158,Z4015,Z158,Z158⟩,Z1384,Z2330,(R u64 Z3220 64)⟩,⟨⟨Z497,Z4104,Z497,Z497⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2499 57),Z3500⟩,⟨Z791,(R u101 Z1895 101),(R u37 Z2719 37),Z3791⟩,⟨Z1102,Z2148,(R Z2907 u128 128),Z3944⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4049,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1494 u89 89) u94 94),Z2370,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4121,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,Z1753,Z2567,Z3591⟩,⟨Z865,(R u101 Z1938 101),Z2772,Z3866⟩,⟨(R u71 Z1163 71),(R Z2220 u123 123),(R u57 Z2926 57),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4066,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1580,Z2412,Z3319⟩,⟨⟨(R Z651 u69 69),Z4140,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1814,(R Z2644 u123 123),Z3661⟩,⟨Z956,Z2030,Z2799,Z3906⟩,⟨Z1206,(R u60 Z2239 60),(R u60 (R u57 Z3002 57) 60),(R Z3979 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
