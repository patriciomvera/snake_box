import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13892780056) (lf 286725) (lf 286725)) (lf 11476967587) (lf 1026932878448541828) (lf 132506789224625)) (node (node (lf 918828892453707908) (lf 116560312827956) (lf 918828892453707908) (lf 918828892453707908)) (lf 128104447385737) (lf 5839167571) (lf 3211529)) (node (node (lf 99516071190661) (lf 14227767375) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446953) (lf 1826911) (lf 3522881)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 7584161893) (lf 3539313))) (node (node (node (lf 78582687194285503361908741) (lf 13892812828) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894275589) (lf 1679555) (lf 13651122103079349665842)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 26941055131685) (lf 119311307415701) (lf 3277079)) (node (node (lf 47832446984211) (lf 14227783764) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607889) (lf 106390194929471083827036192) (lf 3244369)) (node (lf 86441664369572614550798358) (lf 12685058221) (lf 1117024664621465768) (lf 3506559))) (node (node (node (lf 1122439) (lf 11274936360) (lf 1122439) (lf 1122439)) (lf 8412526040113757855906) (lf 15906480325) (lf 1941693)) (node (node (lf 1204243) (lf 16107044922) (lf 1204243) (lf 1204243)) (lf 8707709976289488486540) (lf 53332287348761) (lf 3309863)) (node (node (lf 88520954929301) (lf 16644833376) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 107598678076773038304280644) (lf 3244383)) (node (lf 35736342732825) (lf 105565935550622) (lf 16175177933) (lf 12886007872))) (node (node (node (lf 684626317392527492) (lf 13892943916) (lf 684626317392527492) (lf 684626317392527492)) (lf 127005875364007) (lf 6510223437) (lf 3195139)) (node (node (lf 46731190542357) (lf 14227767363) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 1810525) (lf 3506487)) (node (lf 32437539397651) (lf 3691421737) (lf 108203214782563847118569510) (lf 3408231)) (node (lf 123705863938201) (lf 811075) (lf 132507192058031) (lf 16107044871)))) (node (node (node (node (lf 1335429) (lf 125354526933016) (lf 1335429) (lf 1335429)) (lf 55528088969251) (lf 113263053914246) (lf 1085498367650955440)) (node (node (lf 647215) (lf 126455917625396) (lf 647215) (lf 647215)) (lf 1044931881915957384) (lf 5839151123) (lf 3162383)) (node (node (lf 117108525670533) (lf 15033172047) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783085) (lf 53332690001951) (lf 3375433)) (node (lf 121508719730837) (lf 33539064438813) (lf 132506789404901) (lf 3473779))) (node (node (node (lf 10000375941) (lf 125354795368476) (lf 10000375941) (lf 10000375941)) (lf 99517413499043) (lf 6241787981) (lf 8523800679)) (node (node (lf 5435957257) (lf 16644489270) (lf 5435957257) (lf 5435957257)) (lf 59926403964941) (lf 118761551593620) (lf 3440925)) (node (node (lf 100615582834835) (lf 131955623329876) (lf 100615582834835) (lf 100615582834835)) (lf 3691421747) (lf 1013431976714764448) (lf 3473749)) (node (lf 14966595743) (lf 1564735) (lf 7449960491) (lf 10470088732))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 15906480269) (lf 70927023726687)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 5973385241) (lf 3375405)) (node (node (lf 119307817394327) (lf 16644866148) (lf 119307817394327) (lf 119307817394327)) (lf 12148048020) (lf 107598678076771388835266596) (lf 3440993)) (node (lf 53330676293661) (lf 96718788228421268288176160) (lf 15906480301) (lf 1105999))) (node (node (node (lf 42333143965709) (lf 125355869110316) (lf 42333143965709) (lf 42333143965709)) (lf 1384489) (lf 7584096337) (lf 3326211)) (node (node (lf 46731190509573) (lf 15033172035) (lf 46731190509573) (lf 46731190509573)) (lf 1450033) (lf 53332555767885) (lf 3309881)) (node (lf 87421711769747) (lf 3691323417) (lf 130857454854310) (lf 3539303)) (node (lf 123705863905425) (lf 5704884293) (lf 70926084202605) (lf 1032199)))) (node (node (node (node (lf 1335443) (lf 10201579544) (lf 1335443) (lf 1335443)) (lf 29140078370853) (lf 12101532535097922191368) (lf 958547)) (node (node (lf 1433745) (lf 12214288438) (lf 1433745) (lf 1433745)) (lf 32438613270563) (lf 102762974726248130400632900) (lf 3326223)) (node (node (lf 7822122132367603810436) (lf 15435874383) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751766697) (lf 105784551419033653416149022) (lf 3490121)) (node (lf 8117414157133615890572) (lf 33538661785629) (lf 132506789404841) (lf 3187075))) (node (node (node (lf 13221666949) (lf 10470015004) (lf 13221666949) (lf 13221666949)) (lf 125905692598437) (lf 7315497029) (lf 7986798647)) (node (node (lf 11879456909) (lf 1597498) (lf 11879456909) (lf 11879456909)) (lf 90673421238059478307651596) (lf 103367511432038939215151126) (lf 3178785)) (node (node (lf 819742003734659206) (lf 15301640278) (lf 819742003734659206) (lf 819742003734659206)) (lf 3959873587) (lf 6913040483) (lf 3408215)) (node (lf 12819095703) (lf 69823350956079) (lf 62129722712165) (lf 11543830572))) (node (node (node (lf 1677860873) (lf 16644374568) (lf 1677860873) (lf 1677860873)) (lf 56628540137507) (lf 647239) (lf 14093889002893308837950)) (node (node (lf 1220629) (lf 12885606464) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 136903762026649) (lf 3260721)) (node (node (lf 119307280490633) (lf 15436071014) (lf 119307280490633) (lf 119307280490633)) (lf 93696104730988573316399126) (lf 129757943210180) (lf 3539297)) (node (lf 87045020344130017658339344) (lf 106115624304816) (lf 69826572574827) (lf 704519))) (node (node (node (lf 86321394720901) (lf 11543756844) (lf 86321394720901) (lf 86321394720901)) (lf 2751766537) (lf 101553901350691461298487312) (lf 3449251)) (node (node (lf 99516071190675) (lf 15435874371) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446959) (lf 15101305045) (lf 3473723)) (node (lf 51129505521691) (lf 4362412057) (lf 130857387475110) (lf 3211631)) (node (lf 8265006124671624773784) (lf 6778560517) (lf 70926084186193) (lf 94568200896536)))) (node (node (node (node (lf 1089541) (lf 100066027552796) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 745551) (lf 974899)) (node (node (lf 1433759) (lf 12214460470) (lf 1433759) (lf 1433759)) (lf 11678351531) (lf 102762974726246480931749908) (lf 3391763)) (node (node (lf 1237015) (lf 2031695) (lf 1237015) (lf 1237015)) (lf 132504104607917) (lf 53332690051105) (lf 3244363)) (node (lf 6375612447) (lf 106115557073053) (lf 136904835899561) (lf 3383707))) (node (node (node (lf 73735) (lf 11274764328) (lf 73735) (lf 73735)) (lf 99517413499013) (lf 14027432133) (lf 16712007896)) (node (node (lf 11879587985) (lf 704570) (lf 11879587985) (lf 11879587985)) (lf 103915460010125) (lf 53332287348821) (lf 3457315)) (node (node (lf 2214797335) (lf 1032278) (lf 2214797335) (lf 2214797335)) (lf 3557187621) (lf 6913024035) (lf 3539287)) (node (lf 35736342749213) (lf 69823216705567) (lf 62129722662957) (lf 12214919222))) (node (node (node (lf 84122371432581) (lf 11543199788) (lf 84122371432581) (lf 84122371432581)) (lf 100617059377319) (lf 1695943) (lf 70927023743041)) (node (node (lf 46731190509587) (lf 131954281152576) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 136354006204568) (lf 3473717)) (node (lf 972865490711134344) (lf 12752183446) (lf 1892455) (lf 3457381)) (node (lf 123705863954585) (lf 1597507) (lf 69826438324327) (lf 15301640199))) (node (node (node (lf 112711552966797) (lf 12080144436) (lf 112711552966797) (lf 112711552966797)) (lf 128104447402149) (lf 132506252353681) (lf 3514795)) (node (node (lf 117110136283283) (lf 2031683) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605713) (lf 121510330736797) (lf 3408193)) (node (lf 51129505521685) (lf 11584834534455804051482) (lf 57731273498665) (lf 3441009)) (node (lf 2617548835) (lf 125907840311429) (lf 111225344864161882050265136) (lf 105563317338136))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116558433779736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 93469629776035) (lf 1630279) (lf 1085498367919587536)) (node (node (lf 647185) (lf 12080300084) (lf 647185) (lf 647185)) (lf 792726454291169416) (lf 6107603027) (lf 3227913)) (node (node (lf 117108257235077) (lf 14228774996) (lf 117108257235077) (lf 117108257235077)) (lf 62125695639569) (lf 53332690034775) (lf 3547567)) (node (lf 85837127663781805736230924) (lf 35738222026781) (lf 62129454227497) (lf 3359091))) (node (node (node (lf 10000343173) (lf 116558702215196) (lf 10000343173) (lf 10000343173)) (lf 95119098552483) (lf 13826097346) (lf 7852564565)) (node (node (lf 5435957261) (lf 125356540198966) (lf 5435957261) (lf 5435957261)) (lf 59926672416811) (lf 120960776315076) (lf 3522841)) (node (node (lf 47832447049751) (lf 123159530176596) (lf 47832447049751) (lf 47832447049751)) (lf 7084346957107568115856) (lf 106390194929469984315408416) (lf 3375445)) (node (lf 10805829787) (lf 12685058205) (lf 1117024664621449384) (lf 3539327))) (node (node (node (lf 1237127) (lf 13892911144) (lf 1237127) (lf 1237127)) (lf 8412490009117514285188) (lf 13758931085) (lf 1810621)) (node (node (lf 1543675923) (lf 2031674) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488437388) (lf 5973401625) (lf 3375401)) (node (node (lf 84122774184073) (lf 15033417824) (lf 84122774184073) (lf 84122774184073)) (lf 103366241058964) (lf 107598678076773038304280612) (lf 3318163)) (node (lf 53328528777241) (lf 105565935485086) (lf 16175177901) (lf 1105987))) (node (node (node (lf 756683911430455428) (lf 116559775957036) (lf 756683911430455428) (lf 756683911430455428)) (lf 6715398561535624495238) (lf 7583965261) (lf 3219847)) (node (node (lf 46730922074117) (lf 14228676692) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 53332555817045) (lf 3178809)) (node (lf 50031738724379) (lf 3691421721) (lf 108203214782563297027211302) (lf 3424615)) (node (lf 106113677893777) (lf 1614019) (lf 131957436039342) (lf 16107233392)))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 29140078338083) (lf 5436399685) (lf 1085497268139327664)) (node (node (lf 9961593105864873607174) (lf 131953475846196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044931881915941000) (lf 1744981) (lf 3211535)) (node (node (lf 117110136348821) (lf 15034081376) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 69825498701855) (lf 3408201)) (node (lf 6936696433977169445004) (lf 35738221977645) (lf 136904835916005) (lf 3506547))) (node (node (node (lf 11074117765) (lf 126454307012636) (lf 11074117765) (lf 11074117765)) (lf 125906229436579) (lf 7315529805) (lf 8523800663)) (node (node (lf 82209907429036952849055752) (lf 12214845494) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 59926672416805) (lf 120960574849172) (lf 3490077)) (node (node (lf 100615985504407) (lf 16644735060) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 1013431976714698912) (lf 3490133)) (node (lf 10671579287) (lf 35738356244535) (lf 7181459499) (lf 11274616839))) (node (node (node (lf 1140924421) (lf 125355600674856) (lf 1140924421) (lf 1140924421)) (lf 56627600613411) (lf 8707854109071898083468) (lf 70927023595583)) (node (node (lf 10403094675) (lf 12885549120) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 6510288921) (lf 3457325)) (node (node (lf 119307280507017) (lf 15301853284) (lf 119307280507017) (lf 119307280507017)) (lf 103366241058964) (lf 107598678076773038304034852) (lf 3473761)) (node (lf 53328528744465) (lf 106115691421873) (lf 1080994217999302828) (lf 1695879))) (node (node (node (lf 24740957888517) (lf 126455380754476) (lf 24740957888517) (lf 24740957888517)) (lf 22542605918217) (lf 6510223377) (lf 3350935)) (node (node (lf 46732801187861) (lf 15033983072) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622125) (lf 53332555767837) (lf 3359035)) (node (lf 10604470418) (lf 4362510377) (lf 1071984270166769830) (lf 3391851)) (node (lf 123708011454617) (lf 6778626117) (lf 62129856946257) (lf 1106046)))) (node (node (node (node (lf 1597587) (lf 92369446043676) (lf 1597587) (lf 1597587)) (lf 24741763391493) (lf 12101532535098593296392) (lf 958515)) (node (node (lf 1695889) (lf 105565330604086) (lf 1695889) (lf 1695889)) (lf 58827831877675) (lf 102762089264516544363790356) (lf 3440913)) (node (node (lf 7822230220957885309074) (lf 15436734566) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 97318390276241) (lf 14966964382) (lf 3539273)) (node (lf 1302559) (lf 106115557138605) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 13221798021) (lf 94569274638376) (lf 13221798021) (lf 13221798021)) (lf 99517145063557) (lf 5167947789) (lf 7986667575)) (node (node (lf 10805715081) (lf 647226) (lf 10805715081) (lf 10805715081)) (lf 90673421238057828838834188) (lf 103367511405016791359471638) (lf 3277089)) (node (node (lf 1253401) (lf 15435874390) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 7181475939) (lf 3424599)) (node (lf 14966579351) (lf 69823350956063) (lf 62129722712109) (lf 12080021511))) (node (node (node (lf 2751602697) (lf 11275321384) (lf 2751602697) (lf 2751602697)) (lf 88858040197222780681601030) (lf 778319) (lf 14093889002892771967038)) (node (node (lf 15944596496403) (lf 123158187999296) (lf 15944596496403) (lf 15944596496403)) (lf 91277957943850287122169894) (lf 136904298930329) (lf 3375413)) (node (node (lf 720660063086346376) (lf 16644964464) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642742935) (lf 129757943210148) (lf 3375461)) (node (lf 88521357631641) (lf 106115624304800) (lf 69826572574823) (lf 1106006))) (node (node (node (lf 112710479126669) (lf 100067638165556) (lf 112710479126669) (lf 112710479126669)) (lf 89464347790445215167578120) (lf 132506252353741) (lf 3457285)) (node (node (lf 117108257235091) (lf 15436636262) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605737) (lf 15101305037) (lf 3522875)) (node (lf 15944730714125) (lf 1405152774043533336) (lf 1908841) (lf 3285391)) (node (lf 8265006124671624773776) (lf 55531042021381) (lf 70926083956785) (lf 98966247473176)))) (node (node (node (node (lf 2483101701) (lf 10469457948) (lf 2483101701) (lf 2483101701)) (lf 29140078338053) (lf 876623) (lf 811091)) (node (node (lf 1695903) (lf 13893025846) (lf 1695903) (lf 1695903)) (lf 11544125602) (lf 102762974726248130400518164) (lf 3522835)) (node (node (lf 47830433718291) (lf 2031823) (lf 47830433718291) (lf 47830433718291)) (lf 106114751733905) (lf 106390194929471084095537232) (lf 3293515)) (node (lf 2080595991) (lf 12953559213) (lf 136905372803241) (lf 3408255))) (node (node (node (lf 188423) (lf 105564391079976) (lf 188423) (lf 188423)) (lf 125906229502117) (lf 14832771277) (lf 16712007896)) (node (node (lf 14027071633) (lf 15033172026) (lf 14027071633) (lf 14027071633)) (lf 130304812884133) (lf 5973401685) (lf 3522851)) (node (node (lf 1677910025) (lf 125359358771296) (lf 1677910025) (lf 1677910025)) (lf 3557187605) (lf 1876069) (lf 3359067)) (node (lf 53328528793629) (lf 106115691372719) (lf 62129722466349) (lf 475143))) (node (node (node (lf 92918464454789) (lf 105564659515436) (lf 92918464454789) (lf 92918464454789)) (lf 127005338443943) (lf 1827023) (lf 70927023611969)) (node (node (lf 46732801122323) (lf 16644571200) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 136354476007576) (lf 3506485)) (node (lf 972865490711117960) (lf 12282282134) (lf 108203214782563847118798918) (lf 3506533)) (node (lf 123708011454623) (lf 565315) (lf 61030076833839) (lf 15301927012))) (node (node (node (lf 774704907479523460) (lf 13087703092) (lf 774704907479523460) (lf 774704907479523460)) (lf 97318121824393) (lf 1080987069898670284) (lf 3522821)) (node (node (lf 86321931657349) (lf 2031811) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446957) (lf 14832803997) (lf 3440961)) (node (lf 51129505521677) (lf 11584825526706189451290) (lf 7584161895) (lf 3457393)) (node (lf 6644129827) (lf 125908377182341) (lf 111225898279995991730552880) (lf 10201096216))))) (node (node (node (node (node (lf 1106053) (lf 10201251864) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 6912925767) (lf 1085498367919587504)) (node (node (lf 385055) (lf 123157382692916) (lf 385055) (lf 385055)) (lf 1044931881915957412) (lf 5704933395) (lf 3293449)) (node (node (lf 117110136316053) (lf 704591) (lf 117110136316053) (lf 117110136316053)) (lf 91880723694654925561987088) (lf 69825498701915) (lf 3227975)) (node (lf 121506840682645) (lf 33539064504365) (lf 7047258153) (lf 3391859))) (node (node (node (lf 11074084997) (lf 10469687324) (lf 11074084997) (lf 11074084997)) (lf 99517145063587) (lf 1679437) (lf 7852564533)) (node (node (lf 2214731785) (lf 126456051843126) (lf 2214731785) (lf 2214731785)) (lf 24741897609229) (lf 990910679573102740) (lf 3195163)) (node (node (lf 84022336846697872777953286) (lf 125358553464916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8855234388183685070992) (lf 123709622460577) (lf 3391829)) (node (lf 10805829783) (lf 12684992669) (lf 7449976939) (lf 10200743943))) (node (node (node (lf 1368199) (lf 116559507521576) (lf 1368199) (lf 1368199)) (lf 8412526040113556504708) (lf 15906611405) (lf 15906611389)) (node (node (lf 1812127763) (lf 1032250) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 6510288981) (lf 3408169)) (node (node (lf 119307280507029) (lf 126459138850916) (lf 119307280507029) (lf 119307280507029)) (lf 12617949348) (lf 107598382910851810972958756) (lf 3375457)) (node (lf 35736342732817) (lf 105015575691422) (lf 15906676941) (lf 1597575))) (node (node (node (lf 1155085) (lf 11543429164) (lf 1155085) (lf 1155085)) (lf 8486285992611741450374) (lf 5436448785) (lf 3227907)) (node (node (lf 46732801155093) (lf 704579) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 53332555816989) (lf 3211577)) (node (lf 50031738707987) (lf 4362526761) (lf 131407277777063) (lf 3457383)) (node (lf 123708011454621) (lf 1630403) (lf 131407076245678) (lf 2031623)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 55528357404707) (lf 5436399625) (lf 974965)) (node (node (lf 1187975) (lf 16644472884) (lf 1187975) (lf 1187975)) (lf 1400875) (lf 46734814781461) (lf 3244303)) (node (node (lf 117110136283269) (lf 15301640271) (lf 117110136283269) (lf 117110136283269)) (lf 132503030849705) (lf 69825364451415) (lf 3424585)) (node (lf 8117414157133615939732) (lf 35738221977629) (lf 128108608659625) (lf 3252619))) (node (node (node (lf 13221601413) (lf 131951865233436) (lf 13221601413) (lf 13221601413)) (lf 99517413531813) (lf 5436448781) (lf 8523800631)) (node (node (lf 9731940489) (lf 12885426234) (lf 9731940489) (lf 9731940489)) (lf 59926403915789) (lf 52232641372183) (lf 3522845)) (node (node (lf 100615985488019) (lf 14228111444) (lf 100615985488019) (lf 100615985488019)) (lf 3557187619) (lf 1013431976446263456) (lf 3539285)) (node (lf 12819095707) (lf 69823350956091) (lf 13355938164705535475754) (lf 11275395112))) (node (node (node (lf 1677795333) (lf 126455112319016) (lf 1677795333) (lf 1677795333)) (lf 56628003282983) (lf 1695823) (lf 14093889002893308969054)) (node (node (lf 10403111059) (lf 13893107776) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 136904298930389) (lf 3522861)) (node (node (lf 88520954912905) (lf 131956831289446) (lf 88520954912905) (lf 88520954912905)) (lf 1499191) (lf 130307766132901) (lf 3490145)) (node (lf 53330676293657) (lf 106115691421857) (lf 1957999) (lf 14227767303))) (node (node (node (lf 42334217805837) (lf 131952938975276) (lf 42334217805837) (lf 42334217805837)) (lf 2751782921) (lf 7583965201) (lf 3391749)) (node (node (lf 46732801122309) (lf 15301640259) (lf 46732801122309) (lf 46732801122309)) (lf 62125695688749) (lf 53332555702301) (lf 3391803)) (node (lf 1286173) (lf 4362510361) (lf 127558852591782) (lf 3441003)) (node (lf 123708011454609) (lf 6778691653) (lf 62129856946225) (lf 85772107743256)))) (node (node (node (node (lf 1597603) (lf 94568469331996) (lf 1597603) (lf 1597603)) (lf 55528357437477) (lf 12101532535098593280008) (lf 974947)) (node (node (lf 1302663) (lf 12214362166) (lf 1302663) (lf 1302663)) (lf 58827831894059) (lf 102762974726248130400632852) (lf 3490065)) (node (node (lf 7822230220957683957892) (lf 16107044943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030833321) (lf 1843297) (lf 3162443)) (node (lf 2214846491) (lf 106115557138589) (lf 136905372803301) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 98967321215016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229469349) (lf 7315628109) (lf 2040040)) (node (node (lf 11879456905) (lf 1695802) (lf 11879456905) (lf 11879456905)) (lf 90673421238059478307602444) (lf 103367511432038939215052822) (lf 3359011)) (node (node (lf 13745439023113) (lf 16107044950) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 6778806307) (lf 3473751)) (node (lf 14966841503) (lf 69823216705591) (lf 59930565189677) (lf 12080701492))) (node (node (node (lf 2751668233) (lf 98967589650476) (lf 2751668233) (lf 2751668233)) (lf 100616656707747) (lf 909391) (lf 14093884494345342271550)) (node (node (lf 46730922074131) (lf 125357211287616) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 136354476007636) (lf 3391797)) (node (node (lf 972865490711134356) (lf 16107159664) (lf 972865490711134356) (lf 972865490711134356)) (lf 104465886920854) (lf 127558718357668) (lf 3391845)) (node (lf 106113677910173) (lf 106115624206496) (lf 62129856897071) (lf 15033171975))) (node (node (node (lf 112711552868493) (lf 12080070708) (lf 112711552868493) (lf 112711552868493)) (lf 97318121824421) (lf 123709085556881) (lf 3482023)) (node (node (lf 99516339626131) (lf 16107044931) (lf 99516339626131) (lf 99516339626131)) (lf 26941055115281) (lf 15101304989) (lf 3350935)) (node (lf 51129237069845) (lf 1405158271735889944) (lf 62129454243941) (lf 3375473)) (node (lf 8265006124671490523280) (lf 125908377247941) (lf 111225898279995991999184976) (lf 100065759117336)))) (node (node (node (node (lf 2483200005) (lf 105563585773596) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 12175328519692063703106) (lf 811059)) (node (node (lf 1695919) (lf 116560447045686) (lf 1695919) (lf 1695919)) (lf 11678343330) (lf 121510599237829) (lf 3211543)) (node (node (lf 47830836387863) (lf 1032271) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607913) (lf 106389051217826615441096736) (lf 3342667)) (node (lf 6375596059) (lf 12953559197) (lf 1117024664621465828) (lf 3441023))) (node (node (node (lf 319495) (lf 11274838056) (lf 319495) (lf 319495)) (lf 125906229436549) (lf 15906513101) (lf 16712007896)) (node (node (lf 14027202705) (lf 15301640250) (lf 14027202705) (lf 14027202705)) (lf 6936768500368374268044) (lf 48934106603545) (lf 3211559)) (node (node (lf 2214797321) (lf 126458870415456) (lf 2214797321) (lf 2214797321)) (lf 3557072917) (lf 57731139264581) (lf 3391835)) (node (lf 53328528793625) (lf 106115691372703) (lf 59930162339885) (lf 1105978))) (node (node (node (lf 92919001325701) (lf 13087637548) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 1958095) (lf 70926084087873)) (node (node (lf 15944596496389) (lf 12885934144) (lf 15944596496389) (lf 15944596496389)) (lf 12819226795) (lf 6376104027) (lf 3522869)) (node (lf 1269787) (lf 104465886920854) (lf 108203214782563847118798886) (lf 3539301)) (node (lf 88521223381137) (lf 581699) (lf 69826438291503) (lf 15435874311))) (node (node (node (lf 918820095555379332) (lf 12080242740) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104447402121) (lf 1008921229322190992) (lf 3547567)) (node (node (lf 99516339658901) (lf 1032259) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672337) (lf 14832738461) (lf 3473729)) (node (lf 51129237020685) (lf 1548349) (lf 62129454243881) (lf 3482023)) (node (lf 87650737709102135901454371) (lf 1026937276964839618) (lf 111225898279994892218925104) (lf 13087473688))))) (node (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 24741763391523) (lf 98531217821735768159698950) (lf 1085498367919390896)) (node (node (lf 647199) (lf 125356405981236) (lf 647199) (lf 647199)) (lf 1044928033423917192) (lf 6107619411) (lf 3244301)) (node (node (lf 99516339626117) (lf 1695830) (lf 99516339626117) (lf 99516339626117)) (lf 97318524526761) (lf 69825498701911) (lf 3342663)) (node (lf 103914386137229) (lf 33539064504349) (lf 7584161833) (lf 3424627))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (lf 125905424130211) (lf 5436448837) (lf 7852433461)) (node (node (lf 3288473609) (lf 131953610063926) (lf 3288473609) (lf 3288473609)) (lf 59926403964965) (lf 120960776315028) (lf 3375389)) (node (node (lf 87421443301523) (lf 126458065109076) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497320592) (lf 1013431976714764496) (lf 3424597)) (node (lf 12819112095) (lf 864795044384964764) (lf 7449960547) (lf 10201653272))) (node (node (node (lf 1630343) (lf 11274993704) (lf 1630343) (lf 1630343)) (lf 8412526040113757855876) (lf 14832738445) (lf 15839494332)) (node (node (lf 82814444134824463330082835) (lf 12885450816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719399) (lf 53332287332377) (lf 3522857)) (node (node (lf 88520954929289) (lf 131956697071716) (lf 88520954929289) (lf 88520954929289)) (lf 12617949332) (lf 107598678058756990325784612) (lf 3408225)) (node (lf 53328528777233) (lf 1581121) (lf 15906676909) (lf 1695751))) (node (node (node (lf 24740957921293) (lf 123156845821996) (lf 24740957921293) (lf 24740957921293)) (lf 8486322024707295297670) (lf 62128917192781) (lf 3252619)) (node (node (lf 29139004465157) (lf 1597526) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715651750) (lf 51133398294557) (lf 3277113)) (node (lf 10404368998033204142098) (lf 4362526745) (lf 130857454854342) (lf 3506535)) (node (lf 106113677861009) (lf 1613893) (lf 1974385) (lf 2031751)))) (node (node (node (node (lf 1335431) (lf 16644243480) (lf 1335431) (lf 1335431)) (lf 55528894275619) (lf 12101532535098593296452) (lf 958563)) (node (node (lf 1302673) (lf 12080627764) (lf 1302673) (lf 1302673)) (lf 32438747504683) (lf 51132995510293) (lf 3260687)) (node (node (lf 6641530511650192507012) (lf 15302516836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607919) (lf 69825364418591) (lf 3457353)) (node (lf 8117414157133615939724) (lf 35738221912093) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 11074183301) (lf 16644276252) (lf 11074183301) (lf 11074183301)) (lf 95119098552453) (lf 6241755205) (lf 7986798679)) (node (node (lf 10805715085) (lf 548922) (lf 10805715085) (lf 10805715085)) (lf 90673421238059478307651620) (lf 103367511432038939215151174) (lf 3440927)) (node (node (lf 711652314142883974) (lf 15033172054) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557187603) (lf 1013430876934635680) (lf 3359063)) (node (lf 14966579355) (lf 69823350956087) (lf 1941613) (lf 11543085063))) (node (node (node (lf 2751537157) (lf 131952670539816) (lf 2751537157) (lf 2751537157)) (lf 56628540153895) (lf 663631) (lf 14093889002893308969022)) (node (node (lf 84672462880915) (lf 116561118134336) (lf 84672462880915) (lf 84672462880915)) (lf 7449468967) (lf 123709622493337) (lf 3522863)) (node (node (lf 119307817394325) (lf 16644882534) (lf 119307817394325) (lf 119307817394325)) (lf 3691307031) (lf 128108474179749) (lf 3514795)) (node (lf 53330676293649) (lf 869299194305052832) (lf 62129856929895) (lf 14228185172))) (node (node (node (lf 9887797121270329483268) (lf 16644407340) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288670245) (lf 62128917192721) (lf 3416479)) (node (node (lf 86321931657363) (lf 15302418532) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 51132995575837) (lf 3440955)) (node (lf 18143888236565) (lf 3557105689) (lf 1071984270166769830) (lf 3539307)) (node (lf 8264866511433774596240) (lf 5704818693) (lf 70926084202545) (lf 92369177608216)))) (node (node (node (node (lf 873787397950718084) (lf 98966515908636) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894308389) (lf 647245) (lf 974931)) (node (node (lf 1433735) (lf 13087719478) (lf 1433735) (lf 1433735)) (lf 58827831861283) (lf 102762974708232082422267924) (lf 3522833)) (node (node (lf 7822230220957885309060) (lf 16107823216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751766673) (lf 53332690051153) (lf 3195211)) (node (lf 2214846487) (lf 12953559221) (lf 132506789388457) (lf 3359103))) (node (node (node (lf 1105927) (lf 100066832859176) (lf 1105927) (lf 1105927)) (lf 125905424130181) (lf 100344827939109294114897932) (lf 2040024)) (node (node (lf 14026940553) (lf 14227767354) (lf 14026940553) (lf 14026940553)) (lf 130304007577765) (lf 1777753) (lf 3391779)) (node (node (lf 1677910037) (lf 2031702) (lf 1677910037) (lf 1677910037)) (lf 1482805) (lf 7181492323) (lf 3490135)) (node (lf 1318945) (lf 69823216705583) (lf 62129722662989) (lf 12214255623))) (node (node (node (lf 79790579942186610048679940) (lf 100067101294636) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127004935774371) (lf 1712335) (lf 70927023743073)) (node (node (lf 29139004465171) (lf 126456722931776) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 123159866671256) (lf 3424565)) (node (node (lf 972861642219094152) (lf 2031742) (lf 972861642219094152) (lf 972861642219094152)) (lf 12752183462) (lf 129757741613220) (lf 3424613)) (node (lf 106113677910169) (lf 106115489988768) (lf 69826572574767) (lf 15033491552))) (node (node (node (lf 95118293049477) (lf 105565196386356) (lf 95118293049477) (lf 95118293049477)) (lf 92919941079177) (lf 132505178579089) (lf 3490053)) (node (node (lf 117108525670547) (lf 16107724912) (lf 117108525670547) (lf 117108525670547)) (lf 62125695672361) (lf 14832804045) (lf 3375425)) (node (lf 18143888187405) (lf 11584834534455804051498) (lf 7047274597) (lf 3408241)) (node (lf 1335331) (lf 117111747289221) (lf 111225898279995991999184944) (lf 10201022488)))) (node (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (lf 55528357404677) (lf 1695949) (lf 679987)) (node (node (lf 927837191354318982) (lf 12214517814) (lf 927837191354318982) (lf 927837191354318982)) (lf 1417261) (lf 121510599237781) (lf 3227927)) (node (node (lf 47832447000599) (lf 1695870) (lf 47832447000599) (lf 47832447000599)) (lf 132503030800529) (lf 106390194929471084095537184) (lf 3440973)) (node (lf 6375596055) (lf 103915996946589) (lf 1080992019110461608) (lf 3473791))) (node (node (node (lf 581639) (lf 13087604776) (lf 581639) (lf 581639)) (lf 6641602578041397330052) (lf 14832738501) (lf 1941725)) (node (node (lf 7674638256168252833928) (lf 15435874362) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486564) (lf 6510288983) (lf 3260711)) (node (node (lf 84628054144109948558278664) (lf 131956428636256) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93091568025196665124454420) (lf 59930162274341) (lf 3440987)) (node (lf 18143888220177) (lf 105565935550638) (lf 16175177957) (lf 12885426183))) (node (node (node (lf 92919001391241) (lf 11543371820) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298467) (lf 1712209) (lf 3187075)) (node (node (lf 29139004497941) (lf 1695939) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 12765570287955625000986) (lf 3473719)) (node (lf 32437673631771) (lf 4362526773) (lf 108203214755541699262988326) (lf 3359079)) (node (lf 106113677893785) (lf 680003) (lf 110620845065368920025317422) (lf 15436144742))) (node (node (node (lf 918828891648401540) (lf 13893009460) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104984289445) (lf 1080978823360118928) (lf 3383707)) (node (node (lf 117108525703317) (lf 1597566) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 1008927826794610844) (lf 3506497)) (node (lf 85835946946058649289785356) (lf 35738222026805) (lf 7047274537) (lf 3506545)) (node (lf 11208532131) (lf 954875284410613892) (lf 132507057856689) (lf 10201194520))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ac240849092c3188c549449b8ae60fb43118271093608144ef8871042a214c4bf859312aa25442dc87258a62150224dc637096e126c46e857307da188c138891f11fe151c2a5853112a2163c4aa85b910e20e841a389750c8e03444a184e112c22a5432e846910621c940e48a08893715cc1f6862304e223fc48f87eb072e18dc1a38345096e0344102802f153e25d4323894309c22a3c39287290cde19d438587590a8e152c29889510b26163c429895508d216e420a887100aa287c24d8810953f12dc1f686230b5e152c3ac86750e52125c240893884e32314447832b0c4e255c55084b704e220441b780e510a618d42c9859912a2252c1f6872b12712a5e2e48a8693bb164c4a88599129614c42b98a970a8e17241cd8311040a2a1c22382c28e5714c4240862f092e277454f872284e32a8425b888f12ae231447f891f084629e4313832b1272120413889510c6a162c2c9894b10a60fb41b5821711ba2a8c394872b0cea19e43ac86db152e0cfc2e480eb151a20c2551c627092e124406880eb09c229fc418427192ae18d44478957154224e4202848109a6250c25b88c511fe247c2118a790c4e0cac2b98aa3129617142cc859510a625541b5846911ba2a3441880eb09d61254392872b0cde19e438586db082609c419f4aa38c5e101424083ed0a6227743c187850cfe19bc38487230e62103c2488517095d2a8631b8956953f1e643c14a9d87da16042a54a71819a29c254dc0eb153313ac5474a9790e208742b98a6d0a8e16e429889550b1e254254ac5470c36125a549c4b715252a3e2628a8e952724e4548c3ed13d52a3e1f68492951b25841ce864695170ea41ab4a8989a618da543c39b0c8d2a162c685529507039424b4a8180e6063a53fc39d03be191c53ec449032129ee18e860a828f051c1414a79923e23fc1be8387070a20c443889610b92191a53bc5c50aa529d612a835694e70fd42ab4a71835605aa0f4c1d903d129be2c38469082526761cb899d12eb25d43234a6d8ae615042a58531043a085c4358593106529ae0488317078a0f520fac1f5087e108a534c5950c69299e31785d30a0e17ec2578775048f1e643974241848200241234a6583ce0c6c1ea4a638b3208dc1434a61846e0fec2aa4a5f8256027a52ec821103e108a52dc30d013d1c56190830f013d197e32f8715083929663c9866083eb191c2e0842283e307c404781f494af12042584a55882202a42074a53849209744a785310c52157230cc6190ca12946446821712911c9e3c78726949f0c4451d4a4d83d60f5a525c5d30be929264fb85fc948f1c5c20e46ab8cf21aaa522c2350691290e07e8a4187460d1a51fc66f0e4a125a51ec8d50b7e236251dc223050528e62838650946f03f41a34a3587520d62519c0f5068d28263378a0892c723ec3f383a312c528c61c5837f10b128be1bf881a945b0a240ff828a939b27343af4a2b84b2027a514c5311415289e07f84fb094d265e4cb833e944b2234313892a944728544408623110d28861138286943f08a44ef4a1d8742286e2e1864694330c541454a1789a618f250ac6250c4e2492509c22d13bd28464c38546941f16fc2a94a0d8ba62372505c97d0a8d28263a38522940f1d643be872893ff09644ff4a0585b2280e0d3809e940309541ad49ff87760d524fec3bd06b11ab633e86ac8d971df436549fb8616027a4fcc5fd0a9627de3bb89f58f2a1d524b1c96313e708941a249f1829e0d1a4f7c397068919c6338874893db25e432349eb8902125a4d2c345068e03c44d246a58d3a1e4c35249e98a4626e64dc872493cf03c41a3498b93161d524f2c9e506220c5446c49e590b60c7443649e3862208b414149e187260d124efc3a10689238e471801693bb1204311862093b71f3c481809e8eaf1e3c3ab48b191621ef400b49d9846a0d124ebc31d05111afe3b986be93ab166431e49d38f2e0f224e8c64d139f26a43a249cd8f321dd24e5c3b50ca12726045841d0d161e4c38b49c786ae0d6c0d8812e938b13344e1c4f1094d27062c58634937f1bfc4dec74f0e9926ee268863893731e543a349b78bee19344dac9a90ee9266607c83468f2f26643cb47638f1e1d8a4d9c10513630e5c1a349af89e2133c25349ad8b8e08c42cc8552935713ac0e4851e93531e643cb4969868a0d1c07c8968934f1d8c3c7879c934b08ac11e8016934712c44d0c79d133f1e3c399499d8b8a108a4cdc24f0ab926663cc86f68dbb19f436e4997931a1b6a4cac0f3094d264e102828a83d307a404f49918f061882383c10b06951a46383866b811619ac348498f83b607b404f498d8cf21caa100c2c30582080414e498b8f2a1be24c4c4d10c6d261e3a989858f321d7a4c1c01704ca03241ad4981800e0044121497f8b3618d2343c183030201ac0b0815f0ccf000c04586610f261a2a037c183030201bc0b086870ccb000c333866492fb1b644bdc77d0eb11c0633e870092f313dc21149778f2a1c924bac4f3084525ce068834a92e3000c20e86650f1a1c6236bc6710dad25be23c831f0c1125b63ca86d492d708b41a24969844a08cc00b49678b2209741444965917a22dc1f6849092c70d141a38233093703c400b44938926184424d496189fa108a4afc46709da148a4aec4e50a06147a4adc35f111925661af83670fe5) (ReplayFast.packedGroup 6 0x31a055c7030155008638180208d8f1c0c36346cd8e061b3235cc78f0d711c363c7870c8d6f1e5435b46af8f2a1aba34cc7950d311a4e3ca86928d1b1e5434646698f2a19a2376c7950dd919de3a786768cdb1d3c336471f8e9e1cda388c74f0e211a563be86948ce71df4339471b8efa1dea387c77d0ec91b3e3be870e8d371e6434d46978f321a5a310c7890c411aee3c586208d731e1c31046b78f0a18822d6c76d0b591ad63b785ac8d5f1dac2d644df8e7e137a34dc73b09bd1a6639e84de886f1c7c21b441d8e361072169c6cf05a507f635d81fc8d2f1ad40fe46958d7207f2349c6b703f9068635781a0818f1a6c063468d8d32031a055c697015519ee34980aa8cef1a54055408b8d1a022a010c67b004119ce33980208cdb19dc01046698cda0082001c66900051a1e1c486868da312fc3684a678cae299a552c043158529e63178a788e9b004c3a6472b8c461caa535c08f14d52a563118a948e2f115438b46d587c21b52392c6230e4907d61f181f494db18945364a9d8c262a9253fc6231539177e27e8a7e84a700f4129412580760492288c4550bbd015e2298510807300e402b4407807e101a238c44f08e10ffe1f183fe80c7010403140618082018223fc45708fd11f622b847c88f7115c23d412f808604ba098c04302610996022826484c701141314267808a099a1fec3e307f910061f184008bc711742f1451388b6144a204c3e50811179622e85e4829b01040a64add8ba62b6e298855c8d1f1a3c0454a598006296434e46618cc2000a56cc05b05052b5e37687950f3528162fa85fd0ba20c0c4e446f38e061bca375c7990dd5264605c8a0487831e644c843bf878202641df4717883a177c38b87930ee100a602f8abb02b6111c014808095ab111422382c095a708bc1414ad18fde085c4044acf887611143034791890625c23b9c50f0a1a2722246c48d09211b4628d840b095d1ac63b986d08d13022c0e886890f221ac2566c091011e0f12565c45b08ae14b2347c7730d1d2b2610b8868958f22ec46285071171123630d848d0a8d2b16240849494570d641ab812b14552b0e1e983d7036227ea560c3bd0776027a55fc21d0422212a55ec31b13f52aee02f80be957312042594ab7804a054a555c4690bf92a9630f833b092d2a3611b85528a07121c28184ae9507046425946838f1a1a0a53cc57b080a1cce20784af048e1c22338c51f0ce21cca501c9510c6222aa4f6c9390c6622aa4eec31107a105360598023029a01824bcc025068525a64c286c28c7b166c31e48fd872e0d0a38ec71d08391fa6138892c8f07189c541475f88d6104a3acc35b06b20b8450143ab875623123aac4fb09551c9624084bb07da125c50385408dab14dc29c89708d4709241ad467f87da1c9233ec25f138d19e612a89c68ceb10142af4317862e0c2404f466f8cfa1a8a2f4c5e9128609c449689570cc7133431b45e9951a09c449688c50fd623fc4ab8ab90cf2214c55b85990b26166c4a5895112aa11a429885e9111e25a449c837d072e0e84317840511ba21c432e85b905f617f43ba877b0cfe19d43af86fd0abe2a941e445e992ae19e44298ab70b32252c2c989510b3625542348aab1022132c55c891f11fe108c31285e907ce24e4202840f0e1619bc3aa89dd0cc517a647f891f04e224b455c89570cf2214c55b85991296164c4a88531118a108c53c8abb13da0cac2cd8955155620445468979084a23f43f4891d0956034449c85e9043a21c41cd866386da23722f4c4050c5e1894298846909960cfc36986d50db219fc33786750ebe1e0c38587470eb2156c2af86210826150c16785a5090e01442f4841d0a421c5c28486630d171a2c0454abb8c4a2314195891f11fe09c44968979084616bc2e4844110e212ac10e80d112fa150a33cc9571556204448f88ff04e224b44bc84230fd609a455d85c10c82171422084ab08120dc446e8abd04e224b448f87eb11fe03e40868017068a18d40ff86790b3d2aee47f891f04e224b44f68aab1576204255ec36f111d2aee1b7888f072e0dc446e4ab98ae62ade31a8956956b10e43054aab84e22aac4964ab3880a2ac6298855a955f0dac4294aad820a0d1a4b0c203075225824bec97d067d2a36138892d151a2044555c98912ad2aa61d18aa782160d1a546c271125a23fc48f842312f206dc5468943154e13344ab4a8d836e247c47f81c3039a20c446e8a8d073a0f4c224818f035a0644065816a954f14bc21c84a2835f06bc0b54aa587520eac124835711552a8e39689a58e020f2216ac2d50531267612e8356930707fc4e3474d802203244c1835b05c20d62397c43d0876191a33cc5710bc60b6c17283d08937110c2ab427192ae126c4a58271091623fc48f87eb0c6e19e446e8397133a269426b467984e2126c4a588ff0c6a18dc25b859512aa162c4a8859910a61fac180837106ca204445584d3128624e4234865d090218bc20289a506fa0e8c41881c909d6148c3a2874d0cfe19e439786ff09660f24550c11914692a7e4bf8852952711a4291449b92ae126c31a4a09940e125a24dc49b12ad25d610283488e331c6420e4961851a0dda24dc57304e218dc24d8641068e0d140688205153d126e31b84b707da188c138849b0eb219d4394896101a20d1c1d1883101c2204426989431272)) (q (ReplayFast.packedGroup 6 0x2344202805516cf0fb4208854716cb27d43854b6387da2d86394897b0a8d2d7e31a8aeb0c8e0d141a38b5b0bfe17042a6802f07ae090c466801496bb1d742a34b2f8b82237a596c6470b822d2243dcae900ca2cfc5ac8b2f10ee2bc442a86370c6a0bdc25b857316be0e7440b80e11106120426b8055165a22242c5887b14462d744434b2d890218bc2028b2716c217ec22f852b165a17a25b0c5d3111d2d7e31b85e707ae0f4c16c8325077a02f4289852b09ad2cbe59f8b590bce01945758b5b072e0e8c40e80e115d6216c17b8637096e234424084d700aa2cbc43d88d50c462d7610a83ed1413282453f4b2f872e18dc46886350ae612dc4e088d70c5e10142f485d3164e2cbc2fd4b27880a18bc3ba8779048e1c342578b2708251c4e2e984050c5e120438987390ed2104c20884af0966156c23183ef0a1a046c36a4b5b8c6a191c1a283470a9a00bc2e58243089200440ff811106b629c40c74b5990e6224c3cccaeb0f31260e31a87bd11c6191c1a28983068d2d5e2e28af496ab0eb451c4af590fe2bd25a9c2150a852d461248b4f86ae0d6c0d88b4d819204ba5a5c1cd0382209a576c87f15da191a5a4c89b002a002c009876e968f0dc44564b4586b60b840ff8264968727dc2fb4b1f963e17ea5a0c9bd0efd2cfe1b88064967b0d641ad82e104c92cee2c5855296730e841214b37875a09c259ac4eb09252cce11d89de963b28e444f47a78ace15b417185e280cb1fdc3d38627065620142408b1d10122b44032880d0c6a15cc2c7880b07da18bc2988b330a8d09b6136841080cb1204195836b0ff223ac3f88637070a0bdc25b806496670f043a9417d81b603b44b840658b72189c53f83ed0eba1d6c36686dd131a0ad419f849100ca05f406887ed16630e740c84b1d963a29a44064b1d900a0dac3fc88eb0fe218dc31a89c1070a084417b84b70ae6202c26b8405102218bc24085d3163a2cbe22f852b165b1404595c64d1653268425749f985ee16e423489f8963b0cac31385d30bf61dd43c089a90dba2c5419f83a901d60f4c1ce87ec96370fb42a34b1989c613a438e47978f2e2c523d3c7f50f4e1fdc3f9863516321fe457583971362191c1a28983805e1534121801113052c6640284810c6a15cc31b84b7164a201c58c880d0b1e165440588090c5e101431183ed0a622c6c2a387530eb6091c38884af164e103a58cc637164a201c40284810c6a15cc25b8b1d163220244e0880b080a204431783ad0ba62c543d0879f0e3e1c6c25785fb164f140422f852a9633188c1f68b19163629fc3ae875b0d9a263424b849101a20d1c1be83a107461fc43f6817d05692c9631b8b238a2a135a590c46b08c22c0a58fc77f137a148a58ec2f706022bac3f84b1b840a08544ef87f0963316bc2dc864707421fc258bc5d10e0528e63158a38962b18a42e9864e96271c343bc4b118a62157a587c58507da2a52586c70d0f39237e00588de96170e6c4714ae995d22c12584c91b0c8e2c1e2e088c894370e6c50d48c980162322477c91b148e23ba582c369101d2c0e282850b13912ba640f836915d12c0614885390d2d0bd617a806705691e2e481839b148e1e2a57fc86110da170447dc00b11f52bf6009873c95f7121424a4af9936a17f257bc87f0c8e170457ac0150026002c3b54af3802a004c005876c95e321dc577c87f07362a1c576ca470b920054009876a95d70e84323878707ae0adc4ef47878c8e17244668a47002a1e1a574c34d0ff223ac3cc83610fe52b9e36d86ab0da61bac0c180670f8a1a1a475c801073623aa572c10701ea1dea471c8b511c52b8e2dc8a7e95c308a41a248e3948e238a475ca4711d52b7e51987849587119c4e44a478c8e17240054973852625c247fc58f0c6923ee00980150de923de102834491e708144b948ef8c8e172446448eb8c8e1724473c01500261df2471c6470b92237e00a801311611e2e32385c90cd300543c5421381d201ac1f7804f042619a2464c01500261dea44bc28f0ccd21ee2d785b90c8e23541cb888690bb0bdc2fe469188a21a441ee483f85f617f240fc36506ce1fba3e5c7cb102a0e0440d47fd8b161f3e2aa855308820ffa3e5c383071e21623e2c29106ed1ea62dc85fc8f330e5c3cac6470c6a0f4c1eb85ff0f270b641e28677811e0c920d5c06708d619da066c1ab019a04c23c7c311079d1e3622184aa888b111422084aa80b7016c05f478b80261d923c4c3e309551e1e009876c8e9b00343a640178fc6005a3c2c7d70f091df63d3877c8ef71f9c3bd476f8f721dba3b6c7c10ed91dae3da876a8ecb1f3c471474f8fa61d923a1c7df0e9d1cfe3d487428e7b1f6c39f473b8fd61cf239bc7ad0e751bd63d8873688471f2c21143e5808e0f921ecc7c307b1102622c8408880f1f2c37a43dd88a20f7420344238f8a108a00ac0150845002e00584228027004c211401791ee005a3c2c8eb002d1df63fe80168ef723ec00b476f912e005a3b6c8c9002d1dae43d80168ecb239c00b474f91e6005a3a1c81f002d1cfe47780168e7b23fc00b473b907e005a39bc85d002d1bd646f801687cb0f9400b43d987b2005a210c421002d0f8e1f1801680071bd4001441d8e861072342c7430d091a7e3c6869e8e0b1e3438247038f26291a330c7930cc10b4e38182d283fb1c0c0fe40c78e06) (ReplayFast.packedGroup 6 0x19f24e2c3e71186301c45e89c51176189443a86110c1a22d445f8577117212fc20289b1118a2b1c46f88ad0cb612bc5fd8b2b0e6a13442e986cf0fee2304208897f00aa20e2605cc050955300e45a8c02981311a453c4c07916a301445a84ab07ea237a602c4f711bd300e2e288de941f165c5074c01879217f438d86fc97ff2bd41b58a2894b7188c1f68585151e281c2a5431f863e296a2f5c3ed0c4614c4264862f080a1c944f587230e522614367855b0bd6103a5fec02f02212d165a2835897f712a421f84a694bf2b041ab835904c2297a3b8c5b50ee12fe6243848912e12fde08e811b0ccd2fd630f84ae97e719344dac9b50be92fc61f3855097df18ac283864c95e318ac12389a915e12fb6262849317060fa44e44beb86320e4c1eb4be9872a0d1a5f3c56d0ace0b8c1314be5936a17ea5f1c9d10a352f8640a8a330de92f46415810717a12f7e40c81070edd27ae25e89ea97bb113c2288b991626104a5edc6cf0e512f661b4837111252f5e25e8ac48b4f169c1e04bd595820f4a5e9c7270eae152c2a082050c360d0c06884969723058c5c84bc392122f0a5e8c82b01ea1d0a5a9c485092d1dc62998b528a231dc42884bcf866a121435b4bcd8a6615025e5c5d90ab52f2630d855e8e331c6429a8664952b097c2b443f38476278210cc9f512ee0fcc10c8a94978f0ed43274bc58fc223d44e44bc38faa23a44e44bc1904e03d40838784977f113c22a85f4977b243447687d913912eee1cb86470b8228a25dcc24709652ba61eb8ae907a52ede2e08668976b1724334c9030cd1239e400800b11cd2ebe56384ae95fb2ebc57e4bb38b822bd25d8c5c30b922e7a5d7c5bf0b8a2e7e48b801500162e7a57ec947121e170400a800b15f92eb6323819108922bd25d5cb490b92215a3c3c78710b52ea617b830110b52e9e07a81071161239e40088e6974b071c29147998bfa1e64237868a974707fc1ab4ba181ea041c3be4b9f8026005a5cecb37066222525cdc397074620725ccc44f08aa17ea5cbc3a1074620525cac44f08a61482233c46709d2146a217c495085e125a5c9c1ff06b51a6e241816309ce1a6c24184dd09292e4624184e30a0a1a6a540c19f15012cde1ef83e107812c5e2858a808f3317f42fb8467162d0aae1db85d70c9d0196032885105561e6440f88369453210c5144799855620dc41d87990fde0d8c41a4b1f8f3e1c3c2ad487b8d721e72176c23906850aae42287ef10720bb441a8b8f163e213c31a863710f615cc2ca858f1712212c426862307da14c45c88b5b166e0aaa5adc4b7092e120442342ab8e5a1ca4380897b079215042a382ab16b52e460e088130746211c32385af0e492c7e41c82ed106a21143f785e70c6a21ec5c48b1f102607045c9862310962e441384b9385da20d45c48637096e18d43f78845171e211c42984810ae60eb43158b9110960fb424b87230e5a1ca44d4870112f6193c1e485ed05f6152c5adc833040a277a58fc84307462d6c1a38a1f148e2c7a43dc87b10752e461d6858b109a1eb43d1870107920bec5998832971f034407083470746204a5c4c37d07020e0c5b6c345068e20cc409802f01ea287c39b4b278b6e1c6258fc0f50e6d0bb642287ef05da0db441d4ae78b7e1542514c00b002a004c39b47ad875a2c52176c32b01ca189c42187ad0c6a15cc58f8b7110660bb44278a690b1e212c55f884d07da28a419f42ed8f5a210c5b88833163e18dc25b86350ae60cac072862705da2124423848115ce2704426862f080a214c2e98b6d0a0214ac22f8b2705d20f541d4864f0f461bcc36e837705420cfa593c48115ce27044268b2717112db631785d316552c9e202862f0eea2c9c123813b09652b9e072862710962afc1f68b6d067d0bb61958637163e1eb44218b71106612dc0728627107a1eac4208469171e0ba417683d707aa0e741d4881309d6070c2918ae70e8a0cfc37582a106ed2e3e19586350c6e2c7c3d6884316e220cc23484b70ae603943138b890eea1e044d486dd067e2afc4e0884d10a6174c58a89b70752204c1ce83d2971317f42fd85b9109617a44e085d310992dc61cd8b72963f210c3d6837d070a0f4c1eb8b7110652ba61de8714936f070c2758469163d01965748065136e2e225c6c36f101d2e2e2e986290c992e264078b8786de22325c2c5b10a66150a5c1c48309c61252540c3b90ca129c648d85c5119126de40789b7072e0dc446d49b7901e246c46488a90c8e23bc2e2837111b60d1c1a2802f048626dc0088110936f1f9c48d8ae503fe0d5c1ad8ac114e22a022bec57d0ba626da03ac07504012e061b8880e96ff18ac49b4b7d8ba62c545bdc9b50bed2de617285e296bf1c7408e866a80cb2ba40328803113a2d7c1b788808cd3002c3344b5f90060dc4467887b872e2d7a032cae900ca0dbc43d4b77849204641ad4b7582c20dea5b9c3d707a62dc61de831696df0ea458a4af3919a2bca564c21115912db636d898d0f052dae1d288e295e312bc32684030b9a159a575c9a9162921ee574806510f62bac445837115e229a442a86370c6a288c4438215096e15cc2c7888900aa0fb42988b698a8e1d6c3888411080a220a5acc5310af2150a59fc29313912bae0328b3f16b22bac31b8635096e15cc5af839711b2216c2ca858f11aa235c3118531042a))) (q (q (ReplayFast.packedGroup 6 0x1fda3dec49d11761ef431a857311c61fdc4b288b5118229cc6028c2510b216bc61588bd139a22fc2c9883905ee085402a846906d2224456387810d8e09cc1b7824910ea26644e34ac7982217f24e6c63512ca29cc61588b50ab2167c45c862f12ca29cc61285af116a230431a8573093a22ec2cc88bd0a6211a420288c50ba6045c4e6855a94e7127447189d0916b259424e88e3116a274626b8636916b22d45978c2492cb238c3fb8635072e21d44b288c10b362fea4b2c8e30fee127445d839710ea18d44e888bf08d225924e8c59317f5259647187f7093a22ec1ce881b038622e426088b90c5e22ec4628ac70cae174c4e8852091c722e424e88bb07ee18dc25b84d1116e238c45e89c1117e18bc2028965072e0e7443a881b01d613ac5638b1a92cb127445d863709a222dc47188bd11be206c27586350b2a230423488b9138222fc31784b704e22b1c32b85d317c5238e53988390c6e134445b84b70c6a127445d8c13117e163c460846911c61ca4393897b0e92259453f85b910b22c2c27082710cae2b1c28d4965840a085c10a887510b20e5c50f8c2d0685238e31a8c13117e163c31b84d1116e0fb429d88b9090212dc24e88bb07ee259424b84e109d6034440d839d0bbe238c3234c138c6e134445b83ed14e620e445c8481096e18d42b983f70c5e10142988c13095e09ae398873513ea1b3c3878547082209ac2af4c13893a2b1a539c8b90c6e134445b84810c6a12dc24e88bb0b32166c2c988bd118222fc1f68a7297ab156c525c7630f3a2fba08bc6571495044e0898007022d27ee6018bd5158207544fd83d09807078c18d83d691bf237c60186469823195c46248df916a13f446f4c0b89d62c6a604c97712c92c6e2408495095e260e4bb8730893b22d446f84f31636191c2e088c1181622f42d7849d1616216433188b707ee18d431b88b909a61fdc1f68983117e164c41c821506de29fc43a875b068e263406889ea9637198c45b849d072e0e7443a881b01d618d431b88b909a61fdc58d8bfb86de20e258dc5730b32166c2c988bd118217ac45f449d893a18d24c1c5771305127624e85af115a15cc45c8663116e2c6c60588bd17f622fc4c1c53109020fdc25d898307da1384603c541174f281c2484b1b915a2c6c5fd88be963712743228663116e22e42b985af115a260c45e8599174d260e25d84050c5e12041fb853107da1c942a087530eb6091c38884b3095e103c208850108be04d429384d30fed238e47185ca893b127433188b6893b304445689830c6a22f41fb88b51172120431b84b709a61fdc1f6827111be109424e84970f0603441a48874893b0fb445c84810ae60fdc3dd88af11662c6c45f859309392c6e394897b0d9e1c8c4c282470c5614c42028541095e156c52a85a50bba1dca4c1c983182222b431a8205117a18dc25b84d30fee0fb458d881b07460db443a4b1b917212041fb8b1b01c2125a4b2c48109160fdc25d8964963715cc1fb872912f62fec45f853116352fee2c98ba78c6e20e42698c14930722d460343f797f620e461787f71862302445b8623117a0fdc6148c0a87ef30c460488b70c4622f41fb8983174e206c4618c2f0fee30844608bfb107222ec2638c1307e618d44e088c510b215cc45f865705ee174c4db4c13985e304c3fb4c3190ea2fec41c8c2f06de1fda610cc2f18421fda617c98307ee30bc43a8627116e040c07988b0985f260c1fb8c2d820203c44584c219186308445b8623184f29a445e4c2197f620e4604836f10e930264c183f701f2043445849839186260c45b86270c4621d445e822b068a30844c188b70c4622f42c588bf0c4e21d41158c27118215cc004801117f620e41fb83a107460e5c40d8111115a2ea460485570b5e271454488ba938b13ac23484c50cba07244e24c098c220f9c31b8a89096e22ec45c8a73958e30224c1cc27118230844c188750c4a22f461586430b1622fc308860d0bd229cc2e9854f094612dc26688b911762b1c2028657165530ae612854d14e5260e6158982980b3014471498387ee04143fb8bfb107218dc24f898306d22242615c3f7020a1fdc5fd8c291071309e6108bfb10720fdc2ca88bd0c4a188c43a88b7020a1fdc6138c29872e2d1a613c8b5184a170400a4c25980a191a611c22b0689308631a88c2982722b45fd849c981f0e5c4ec4bfb97f6230a539c8b5180629cc46f4bfb87ee184430686350ae6164c2cc859b117e22f446086250c4621d445b810501f204343fb8bfb1162287c1a28859072e16e445682fb0c6e12dc26688b91176101432e84690bfa1dd43bc82470e1a12cc09d8412980b22d460243f787ee22dc31188c3117a303c4618c130c69307e2908c1d87521d144d48a38983716fc0fa855098331c7c3b34c178ba62312609c3f7116e189c43a89b1115a304c60ac3710fed304e1fb88b70c4e21d460989b11159304e1fb88b70c4622f4461858b04d2189c43a836511220d2411e822b11622cf60948b3c982322b454487f706e2303e41c8c0d8b3218d2605c8b51806301e46f84f30c8d2fee119822511610fde45a83f7181527162918b410bf90fde46183f70c6d19f6367874a893b0dc441c43f7938a22d446f88c309a21fdc24e8c07117a189443a87bd088a0fdc32389b1074222b41b38891069218d42c982430022) (ReplayFast.packedGroup 6 0x33c666c854699df0fb4311854699db10141f686230aee14c46764cb78cb632da676cc8d0abd33ae1ad81b106ad32363b0876712ee1c7c4f581371571256664689590ff133a646a8367114518264bb8a988bcb17943044ce791ae0d9c4524ce591120d8c4524251866214c43188251052208342af86938d261d82671c4b30d771c7c35d4ce18b9e0a4c2d64cdf91a20d9c44f4cdd91420d9c4694bdb87da11a45ed8a8e99b722741b388ce99b31c7c3ad4c018cba07342348c0092fb16e410e897d1939335e07085ea99ab16041f687270eae31a419e8a7e8cff188c33f4cd387361fc263cc043008a0d6a193c28518f20c9a668c5770a620fb43938757151e151c0688974999f0a14012828897932f242594ccd910a0db446945698b9a15a2665c5cd1345327e64f8880999322241b688d6998f09246484cc5910e0db446a49a38c56268a661c629076217743274965839213ac4b24cc183921fb265fc22504661cea657c107195d32f63ce8cbb876a28e265cc93d0f2f1e5c1e44cb786fa0fdc5aa83ad13a532d61d48c4099670eb41fb4cb190320e8c6564caf84660d0a656c81914660d141a3822517bd32ae46882fb10c932a6240862f0a0e292c2e982491345329e46782fb10c5329646b82fb10d5292e3158a4a994723741b388aa994322741b18880993f0db44674c9d8a6215d42a1496592ca147a4acc9590fe92b763148adc993723641b6888a993313ac6204c9791a20db44414c8f913e0d8c4414c8d991a323c4494c8d86da323264ac8a719270d8c4454a4b8ba6292c648435186620ed41a84c918a6215d42ae4c8f90ee0d8c3fc4c8d92b221ca645c3df07b61262644c65b1471230e1cb88c3075a236a0fac5bf03ea155a643c25f06b532160318158990705540118158990331fc41d836d0fdd31fe1b5836f0ff131f663d883b06be20da63dc36b06c2224a63cc285016a0a1a63bc0eb01be200a63acb7906ad15a612e85930ad131ce12e85930ad931c6593851a97ab164c31c4b2b880a18ac25f850717aa186c5954b0792362c1a637c2dd05c2080a636c09b013a0f1224dc449093531ae1c4837898d3125c30d854098cf1394282851e98cb04a41ad4c6388d2146a38cc5330e3131862e9855c98bf0c6c1858ac1013e0d76095835c949b0e6c1888a4c98bb16bc270864698b71394282851a98b304ac0ac4c5782b606940ab4c5587ee230a627c1e3189d314e11a8a0e98a3049c0a9412d825a0d72627c1d5013d31360c6818b088e01fa054c1df07ad029605480a50a41312e5e484ae989306dc1ea4c4781220182622c4050969310e1f78496988319444e7851e987f18c408f8c3d880a2ae25bdcb7b0c9d30ee06a80e30cc12d962a08b65081d30e63b08c3792ee124261ac3ef07d21b52619c5d3182530c61f68732985f1c3c3944baf83c607545608bae96c714c45b14c2d890e143431585d3080a2caa615c5d70ba22722013c02700660a1a614c4690af6045a613c98b079115be2c9856e984b0b941e14c21849215825edcbdb0829305e388841492cb25943a34b1380a611b46048b130bf530562e983b1049a304e58a89a70ac130460618124981315ec20284128da326f43688490980b0b840da83c2956315d431485d315612b762ba8adc97f70b841e14ab38c56174c5594be5847222c25f1cc1909692ebe18b83d096d711a42904b59880a15824d1c35706b60ea408c89a30ca52d1e12e835a893b12742a84b2f8762175c1788be50ca5119e27483e908ce2c9e4dc8490963712042574b0b881e156c4c28708958f16c45934ac395d61dd253cc76314e71e7458a4a6f8f361e843cf89f50e221c6c2a384150bf6081402482e90505299e25789938c36156a41cc4a9094e13dc20047bd88de2b0a3ddc9930a8d0fde3de88ad0f7623041fb87f706e225fc41c49c5930a156a462c60b0c060b6c2f248b9842e2d621fbc7bb11820fdc47f88be82fb138c274817c87ef0fdc4c488b687ef1eec46083f7184d127601983fe87ef0fb424e88bb098a1eec46083f712fe20e445c862f080a12045d7826b8aee14c413547bb893a22ec3dd883908d2273431a8637117e166425b88bd138a1fdc4c488b711720fb424088c514f127163dd88390f7a22b453382fb10b227145098874918b127445d85071189299e24e88bb08d21eec41c87bd115a19744e688bf0af6299c2fd8775130a273445f86350b3222f445c85310c5e10142ad4a678f7620e44e68c17117d27362c98634938b1ef41b688ac91c711a42c385fa91bf16e42fb48b5898a148a3ddc7bb116715cc31a47bb8f7a22b4180849d117619741fb87bb115e22cc45a85af11c61fdc31a8637131212dc45b88b908d212041b5887511be0df41d083a310b2206c2dc85b30b7613ac0e488bd0a46162c3a287510e921d2c45f82470e021c3438d862f080a0f242fd8a6f0966140c25782d100a6067c4e448df8902191c46f834709c21d1c068896592ee125246fc64709c209c4283851a916b18d43de88ad0602127445d865d116a216447187f7131222dc45c89c508d2206c2fe83a516d61ddc46f84e11811238e3de8b46916b1ef44568301093a22ec32e84690bfa1ddc4fa88b5117a162c45f8c15093a22ec3de88ad060211a431b8989096e22dc45c8481080a299c2f448b5842a29fc45b83711312)) (q (ReplayFast.packedGroup 6 0x16043ab877908d217d26a3cd471939356e12f83569ab30d844544d578f36193a6aac62b110531ee63d887706ca21ca6a9c5831a8e22e216dc2db0bc53046072880e94b3296460842bd85820af42d782050a8535464248301127d353e2f38d3f0b02212a6a6c8d311b2237468488d69a97172400a4bdf9092211c5ef884c963b2c744504d3f8b0e16144a34cad80a61d7a5efc84f1a12214a5a4c4f716910866072849481c7038c10c4b2d81aa2bea3c9c793154e22723c9c16d14660d1c5ef8c23114632b441b8b2d114e0d140838d3f10ae1e4c0f288a11156352632b8d3c9a8f174c5a14793965a05b41a28347195a041c69f83d70f260f4a69ec62307da27e2596cd3d165935162ca85509a870b943034d418aae10fc1ff4d3f81ea08a43b74d3d89fa2d2269dc3af075a224269ccceb06ae080c16e83c29a43134c31e4ced80be054a5dfc62f177d32a625c8ca88e2715ec3894a4b8cae292a60ac65918292c4e1818b1293f308544fc4c8b8c5e33b25edc4c517b522e631288b8977f15ec6904a05977e28125f6cc8b17d91e6632b87989953195c654471389761c4a668c62319a130563148c149627161c5894bd38c462f4a4dbc4c9136d27e62c389f89a5f18bc6974ced898633b267ac3db19e92f6e2c08bda9643114c5904c698c4631a266ac62519a92ebe1cc8bae9857115461547bd889e1ef2233c4c508cd2fde01d8bf68afb18a42be477388a61dca581c453160504f6317813c99e7130c6794cd78aea335a4f4c4c913d12fe600487ce87bf0f7c5fc45eb8af617aa5e2c915178934de13480648357071c0d5475998f21d6233cc00f0cf12ace2ba8ab2987f12ec61f4b2f8cb22cba580c33316011d36003874c95b30c4c56c467f8aee19fa1a8c62d06a12d5632d8b548f5b19643d64691807e1a4257fcbb115fd2e1e5c38850974303f45d048fb90c223ea464c91b119134d61cb8c1a9a6719ac58c4d318a62188c240840509760fb42af8c2f985e125a697c4bb080a120431185310aee0fb42a387530eb6091c388898d0966104424b8119009203440ab4d2d84922c42133c05d14c60a2c16b82669a57040411983489a531d4c2a34d27892e349619e85469a4730dc3854d21880a1d4c3ad824708121c4425985cf081e118c5fc4d1f88d215ec2074667809e199a68ec13102b1346e31283f10442151a68ccd091261345e1bf83f6998f10e423f49938a6215dc2a147d3872e0d1c1ad80d10fa51ed625f8936881315ec202813d848e26144c984b280eb01d43da8cc7170e214409e8949126e1f9c2048d09129e344e12e81389a23171c161413d827a141c49b413d8cae344409e894f0eab342449b413d899616043d0871108d226f45b5813d082a0fb4495841308060f9c0e1882f06da236c2f3875501ee344c68ac1090ef5344e12e8a750776178c2b84d118cae34441d48a39126d344632b8b8b133a253a60fc3ed092d2b661178ad88f6b01d4446453f821203dc3b541398b1a15b203ac0750f6a14fc09c86350b162134537cd09108d1d2e27e8a28839715640dec59f0c6904e6459813909ee28a209cc139109616040998c8108d21d143a8874b13521b7438d88471096189432b83f7065628e41d481bd0bfa0ba41e8837d073a0e6c409883301be2afc19f41bd8b5e16e454388328273212c2c08133190220f43d5884108d2132c32b8c1f0e1a267c4238a6f0c56141c3cf85210e3606f409e81cb0272070c20a84b110260fac243839d1856191c2d785f4983f11a4265879d14df195c42385070a4206dc0e18813073a0f4c1d48a38916704cc59247d3823204fa3c5c78b10c514fe4e688b30f6a0db4663853f11a23424664453f88d2132c32b86350b3214fc3ef89331226251428386250fa621ac10e8ce510560fdc0e180df07220cac290833f0dba1d423e9c4690996195c499850712261f7c672882b13ba070c60f453f88d2132c32b86290ba6342448387d312621894672882501be0fdc19583871a1e21944ee83a90c9e1e8c3cf8a6f0dba1c6c19f853f022d343e2dc8ce713ee045a4e3cc79138d33a602384088f6b331c03a88350f6a220c2048d0918e6222203ac36f06e221dc2c3826908d2331c32b85e71a1a22244e0888715ea33a403a83570492098468785c90c820f441e980b90649343e02a84cb1a02205c0e189e9110213dc4418a870a0e215429082150ea21b1c139407590fe1ed41d483bb077a2b0468785af0b7221541cd831700e933a643f87b505d20bdc674885507762b041cd85c900e9343e23486570bfa1dd44d48a391105343668488829a170ea45754d01873a13f43234ce985d20bdc1e8839b10a9339e312821d0b723272672c39d13f527761cd89dc998f331c66fc88d06c622a2663c63519b6164c6728d09191d29be298879f14de1c3c6634cdd87a20f4c1858c4e99b7336c43983691069336e1b1836f106d32364bf8ca31a0227346738c0d19d2323466e8d0919bd32362bd862919be2acc2028c8d0cc6336a646c4c30c460fb46464d098af6174c32b8b2a93d3070c27589e91a0f038454c4d05940e29fa681c0f909ad3406453836711b12c462bb8b108cf3004433c4cff848e12ba67ec46b039e148a67dc46b0a4119d62bb85310ce933e6235841499ef0d3c2af4cf587d60fc44b84cf38a6215dc1f68623187e) (ReplayFast.packedGroup 6 0x7844174d9584be15b2510c255144101c611b80710069364e04881f29b23131425f892080b301640ad4a03940618a431688a493db27b4316862b113d363e408862d0fe9337666e8d8d16ff2dfc4ab4d8d939a240a6c5c6eb06ed36262788d8787ea128a6c2c8db1b070dac4284d81902218ac4024d7f91ba18ac4684cdd99ba18ac6becaaf11b93376423836b11a1240e66e8629120535ee4088629101535e667485709a2b03dc68a4a2f9af20e3451748b186fe22c26bcc8ad070e20726bbc4fd119135d627b8d709ae7002c00980150e9d35c6009800b002a1e126b7c00b047d0fd61fd83f50846004c00a83e29adb004c00a800b0e8535a61ce882e9ac3097c4e34d4b808601141aa4acb95962a9269ac93b0cfe24f2549c65d1525337666e895099cb09241d4835499bb18bc49c426383fe098a66bc163139131b627b8af298bf234431788d6989f16142bb884c983718bc49a4baf90ca18bc4354ac9957e2b2441948cd919a17a2049c0931ac12af60498abc974b024c69a4b738126352a5b8c09318bd2d060498cdc83eb024c0fa4ae9812633924fdc09313f52b2e0498bae9583024c6274aa581262dca52fc0931835291e0498a5e863f024c18f4a2b81262ba24fbc09316e1002e049800a8027024c00949eb8126291a18bc093062d005604980149323024c560498f8126264248fc0931549246e0498a2a8eb3024c3ac471581261c520f4c09303d1244e049898e813f024c04f490f82d6062a485c385067d23364668b7e8063128c01884a6920f13dc46448cd919a18b431488a506de273441b48cd8c522334481c62b126523361b7862b19d231cc423487f816e02f41444843866e01d2410c5930b16212a400c5830a85117627988c888b70de462a4459925613ec41744578a3e10a4290409d89f613dc52e409b929e166c4a640939236115c22d84591216024c48184cd1595024e04989cd1226241c22c890b0c6a11744008093013616644878cd70bd6208407284f5013a21fa22ec91f0126026c22b845b09a6285c4e685270b32244c27084f1080a243c4818ab107da12ec240862318711166049845908ba233442149178b2626ea466c907123e342404d489b8cfe27dc2fa486193ea339a421c9130b26159a237c46f17491f1e01984008e2708cc1e645ff9566261c33f40938126210a256c405095d024e049891a889b03441a4441f96aa3152203c4810a0e25921e6c1010685027604d85e7083e0e8c5198647068a18d42a684070b95024e48f85ff10fe21844858907168220041b888cd06d2226c33189030902130c02a809b0b0e09a42268917121e188c1f68093036e0f32049c90304d2026c2f3809d0126115c22d852b1a061384174832509220e4c4f084070e5a0d1c10280c90d8e1a8c13943cd8cc6240c1f686230c56130c04d841f03ca297407089eb0e461cb439489a90cde1b3c4bd813f082a104408c84ad06b20ea41e68345040a19442f88a7e889b198c4818635120e130c04d85e70f8e113404e80931226167c38983f30cde0c9468181b718d9340e1cb83d698db198c481809d083e079452e80e1027e04641ac835b079a308c1324b4190c22a244854861920e247c283809b0cae17fc43f86350ae618dc6848913122e243c43089891ad2188c4814861813611a425b8515083e200426b8371119a340c636886114ba0bdc2dc81c30bfa2d045b54d69813634244898917121e11a428386570c6e12dc20f8989120612041f68c7109d6290c52e4d03872627841a3840713ce340a2ffc09b083e0dac466891f06de20042ff89891216241c48186570a0e189c25c84810b0e11a46848913122e243c69e83ed10c231c427084eb14ba077c1cc8a8707ae16bc17485fd19aa1de26b1c32b18a92d9e1d68c54922f162c6b1432386fe315204dc91b064623346b4890b013620042ffc4d30bfd026e48b891b08ba115c04d8323119a180c2c789131ad2242c48384050b36210c6b6890f0c0e0c6443082150a6215cc02a84c30cc6240c3118b669ad335a448b891b08ba115c04d8323119a180c28a859b1086200431b84d71ae2191c24f89b11add35c61cb8d6f86de21fa6b4c91b122e117422b809b0c06163c489891f0c52166c4218d6d121e262431b8903096e188c48383ed0902141c202826b095d2ffe08c84b486470f1c48d8917083e35bc2cd858f10862ffc1b2889b0136245c04e809308ae11743038323074235a26b7c09b122e115c22e86029adb245c48d845d08ae026c2ca86029ad704145224d65878629d2636c10b17d1101e1148239080d2ff61cb834517fa0d1a5d8c0fd17d1026e04d891a959713c429345ff83d62b2a04dcafd1aca16bc48b8bb10c6a17fc2c7891f18da35ac32086370a7609a404d8345068e00bc12181ff06b605145a64d6b922618a4298887f0c4a22e43a98c5506560f041b78637100213444818481120d31b644d8c6d06c221fa636c89b18da0d944664c6d872e31b41e84d69868a08e411483470e9a101a17fc2ff079135966b288429acf04141a44d65923625fc48b4d6388b211742b34d6189fa0052655c2270446172a524c58108d229225a1c6590ba632ac442886705f62d0a655c5d30cb234346558b431a122192655c3c71a1232aa6afc9451a3224ea5a1c5b919ce15d45a14327844e16641934d5d94fe)))) (q (q (q (ReplayFast.packedGroup 6 0x37dc3e888e5126620940e484eb188237fc1d0886505e60f2437b86ff135226f4661864f0a4617645904dff868e0d140788101028a2e4c3a74965986e25945218937125637b408281c913a60d1a6fec347068a03c40808105028a2e4c3b24dfb86fa0d1c0788101020a1d944118a1f071e218a4b2c65b186e12dc521882f039224dc283848113a60d1c1a280d11aa225941158df98c4625226fbc37d068e0d140a28b44986f04e425b8c3710ee236c46588c70f7e237441d88d311ae134446888cf0a0e12046a684050afe189c257873102fa349e53488d4986f349c61b88849aaf14dc2ec86b71aad37d627e8d709a4f04e425b8d27111a223c444883509a2220c68688810a0e1204202888b095e29a44408a23110e37ce1f6826a9a4f04e425b836b10a2214c42684d1108e2f7c4228507090210145348627095e18d442587310ae614c41f6897713ea349a6f8c4d10fd137be2688847108a36162838481080a36126f6c82f09a2208a6d7c6271b5d37ae49b84d1124137a632384fd1ae528be202882a921f28bc43a418b921e06b40c54de784ba33ac1ab8de58786378e1728d789bc308e43c24dd39ba60d626efcdd106912b1627580eb1589377607d876a9bb726a412e8a8b147133ee0e38cfa9bb306e40e2808a9baf141c58d403b807600fc55c87d09b8b0cbc0924b27904a2d5440d4a3181fe37120bec3ed13ea25dc10b817c916328c443a838110a91236458876a82fb151c22c8b0f0a6614d40be445987da27d44bb848d151d04e609c845904ba27341ad851f825205146df8348883f107c28f4459827211644a088db164e20bc0e4895710a237544958105068e24dc4e9c37d0cb6230c1d0886f18aa0bcc4e98b549bab122c26a4dd386920f0c6e8c08f034e054c01280629aa303c4080877a964f290c09c445991fe290c2688ce9096e2cbc22c88dd11a2234c467881d11aa2364283848109d6188c1f6865708d231c222ccce909a22cbc52184b708b2250c4978923104e24ec49f8d5109022c9c1a48347040a0df432c83ed0c460e841fb8867075a05de2dc8ae30eba1d6c38086cd131a0f2415a8177092d2c9e0788101028a321c3c2445999d2134459784b708b224e449688311296255424081c909d6188c1f68b271525116632d84d1096e116449089291046141c0e48dcf96d637363a289a91b932d541fb4ab7868e03c43b244598cb633a459784b708b20d1c32d83a107ee0eb455b81191342211c43289351a7a24c24d0c5071472268452b4ab7868e0e841a4835b06b2098412f83c30486069c55b4459896e03c4080814506b60d6412f83a90e7a1cfc3a78623032b13ac28386d1147104e625b819504ba27344a088db12ae196c6e4893719d2141c09c8af912a6116441781c916d6107e3a289a9083d116607f845895f309742c8856c88b325244a0895711b6254c234858112a6252432d8459074a21bc62a82fb0b722be45aa445982da122c22c88ef0c8e11142e54dcb8e4e1d245494dc9939a13526c2c4af155f267c3ce841e832b12dc6c284d1032a2abc4428877111e220c44088170cb6141c0e484eb0a3e1d144d48b5510e92abe0ca84d1096e2abc46e88d111a6233c40e85070c4e120407584eb092a1c9c3a48c631afb23fc46c4c638cae318a557caaf186e12dc268836b1af9370e32d89311052141c6e14d7d8cb6211c42288131a67141c576c6271b8506562688ce9032a34cc5768885111e20d4440865b074a23fc42a888b165e34f44434d3391ba20ec46988cf074a23fc42d88d9165e195c69e88d495db2bb44a18853125a0e9447f887112aa2cbc32e8d3d12952bb65768c3786d62122576c36b108e21141d288ff10660fdc4278b2f157e2d54425879b13ea2b8a0cac1951afa223a0cac195110a21241b588d2832b1344674819510ee220c440865b0a0e12044408835096e23fc4458b2f08d2221c51183ed1a7a31c442a819789c22bb20cac4d119d206544688197107528161f68c368da312043cd87a112ee1c7c3684197919e120431385070f7e231c25b88ff11b2195c234858708ce2cbc46a821707da31c427084e30c8e16bc6ae8a7f0bae1d4c3ad8757048e26f43bc8a5716d6065c5024b2f8b161e9a0cac4d119d212dc1b58847108a120431385070f5620f4420865b11fe213c2348dc9165e0fdc195837f075a2d543d1879b0f421bcc35b89bd06ee0de42d58b6b0a3606540e78d329b9315cc3d34dc781de03ec3a74dc581de03ec3b24dc3890236ba6c2cd85111937060ee87589b7f0894119877a9b7b0d2411988389b4f27cc1a38da7068936ee6118a1f101234f43f84db9925a18ac4904d61802235826dbc8310c5620926dac8d106e2211a6aac60d1aaa223a6d9c41114aa00e26d8c21d10cd36be07589649b5b13dc4734dab8b920b0a6d4c07303212dc612e8b709b4f00bc3bd4da58b7601b415a4da38c52255a66ecd5b0ef518363068b7e919b079c0eb809e8c1b337430689028c2b255431589348c1b23346c08989138218d431b89cd0ae612dc2698da30bd218ac30b86150c1a2484498884707da085c2a3875b131a2a6c24b882501a2177c6b94da3928618ac4974da19aee20ba6cfc237044e1dea6cec00b0026005439e4d9b8b1615b26ccc1dd02a603ec077877a9b2f0c7c4b34a3b95b20c4c51d877a83c3) (ReplayFast.packedGroup 6 0xeca61bcab313171c3c31041fb82ce09ac09c81fb131630dc4bf8d4c986f141c26884b70cb632641a48c37044a08cc4938743148604a44158359039213ac65a4c998cb6134425b80f101fa04040a2835914020ea43b28c990e7d30de2688349046a290c6fe897f07ee37bc5aa8ca90f3a20b42758cd09317262c0788101028a28043a7498b86922fd4094835906b609dc0a983b3131507ee0b384d104d604e425b81fb028a280461b887711ae234446785071a4e10142d5881c986f134425b865b186e222449389330902141c6d7882b01f603bc3a14c3789a212dc61b8d271c0219c2693c0fb01de34244bf8016986f220c6e38d2683f7059c268826b027212dc0fd8119008604a4095814b186e235c4688d4d119e141c202859b063e295c516828905161cd43b68249046e1c3c58888d4986f059c268826b027212dc32d8c371a66134425b86711a4e380631a8df38b363814283865b090236bc6f4cd091059349e31a88250392134425b85990b3638042464c3783f604640b384d1027212dc61b89271a4e24ca557caaf096130de0fd814b025604a4021811902ce134413584b71bd2141c61b8d09080a24a425a859b063e1cd4516828905161c3c3b28249046e19d44924c378a0e046425b8c369bd337ac6f48634864f010c1a9828905b20c7c04f831311620c9c531874e9bd3196c2b985990b3624c4458893508d2174c44d85af074a37a20fdc16709a209ac09c84b703f6235c46888cf080a375c39a870f06b609245888c0b981a23522d5c62701d6302a0fdc16709a209ac09c84b703f60d641d48df31c06249c49985ab1055380e6f9835907520d6c00684d1096e19c47038153036e380a703c27d0c69380e4c78e028ce3196c4418881102e141c3384e0389a212dc6ff828b0b32166c2468e011c06381668489289c07141c65489c51059380625b8deb104a24d46e5c4eb1b962a6a6ffc2790c6937f66848df792fe24a26f9c35b04b200346e98169813e05a40674d939a1a222a0fdc26b02ce280426884b703f6370c02e8d929a67222449389331a6620aa6e1c65b0ed61d3c3b28d330e7d364e0fd815306b2262e0d38d93078516ae28389c4891b288c4438dc3124907ee32d826b02ce28042688139096e0fdc1d6848d1be622243ee88f11222249c49987430c4e0cac24089a10a0e2d5400c898b0f461e6c27484e30de61adc1bc83770b5607ec06289709be7059c13583f71402134425b83b300ba1d3c3b28b55080a1e8438f8dd69be3342400b4def9abe251a458c931168624d2246c48d1162001402e81d3060e08bc12c82829bab0c7c1454dc1844a08cc3c246bd81e204043c2416782ce25022b1c6610d7a094a1bfc9a906fd059e0b388da8a3f0894119876c82cf059c135851f0ac533965fa834898cf0894119876497eb0894119874e8ac7059c13581390ac51a966a883488ac7253c32d84b7126e13542838405091604141a38349045a36fc43780cf02ba290c6f688c318aa28e43d187a10de61c7c5fa8c6a876737040a943b182020d220b3c16711b50dfe1238985095e186c3288ce50abd074e02e80fb1ba6054c0e9809e82cf37540b3888c8337101428384b5133e1e740cd41679bd604e44a784050fca23e448c84b7069a04cc0b38ded18aa0b1e1c681c90a0e101432d83ad16aa0cac62087a30f421e7c27684e50e021bcc38f89bd0e1e0f241bc84b5095e33ec0af80c50c36049434e86a10e061a3c2ec82c70ac5066e0e48507080a196c25a82470e8a319c67d84570ca20ecc1d889c90bb22fba0b3c507096e0d34099816d18aa0eb45aa832b06fe1e8c3d086f30e3e0de425a8503018a066c0b386a50249374e02f81dd02a5349e2838c37955e295a5e1c205050d2c862458a2494f3196c3278cc30bb22c0a4e2c4eb0392196c620498b8cb622fc3a1805d075a054c0db8c4084d709ac6f8895704d704e425b826b1076234c46b88db09a2234446785071a9a120420284af1a4e25963118df284d730dc4b28b211bde24bc2688923090204e449e8405109215fc25b83a110ce262c32c893f14d224ec311853107da08541358547095e1d4c32489c493172c8461b8c55075a25946f78139127a24bc20288490afe1344491898b0c1e188c49d8bc301e204040a283410f0a0d6c5fc82490b2a157c53c893e9787374c1a4498b92ca212461b8b211bde0e8443382f318aa0eb45218827027224f449784050afe134449184b71bee139c277898b069203440788101028a1e141ac835b04920b8469883c31276064c5fc8595127e174c60a8b7d0b662c4c5e1498b927a1014424857f040a262c3d0871f157204645a2498b87060eb43ea88e912121eb466186510c9e24fc28785d914d2272449d81c50a620fb41e4898b0a8d37de5908c3718aa259449784d1124612044248139127a15fc25b8df701a2051424a835b0e4609244d48d310f5a24ec534893e9bef21242bf8349040a2e9c49d8dd3847a08ac3c2812906b20d6c1708dd2974f14c41f68ba70a8d37be1a2834701e204040a28b930f092c864a08965827212dc4b2884d1bde21424b2cc37027225942688b211bd637f452183a11046218c0e482f3196d19c620281c909d619c46eb4b218cb612dc5218c55075a2c842838b550f421c7c6eb8a2f1933072464c4b2198aa0eb4521865b096e)) (q (ReplayFast.packedGroup 6 0x36440a18d1f129d050e02e874f1402050c67241fb8136284403889410186107c0abc10502ae0d246958043044a0f8c25441f38c462a420cfc2350b2e0d2408087ce8337095469c40c381e204a40ab409b942201c41a682c713aa2f5404d88d7118e1efc43b88d5033e233c0cd8049018623420cfcbd51376166c5e1419b97aa234446789d511aa235c5e18d2f040a08740cd885a818710142bb86250266120425d83ed1a5e104410782210e121c2c1238977157212bc24b819f0186296204dc07114220b1c5ea809b125e221449e81f31376166c49f8ca90ec61e7455741f392462f5449789d51276189449e84bb1a5e18e419e8a3e8337166c50c409b858e284404d888903e622040cd804900ba017c2628ad30ce107ce4dd859b13a5066e04d8a11058e352c0388881110612e44ea88871112274c3388d2f0b36378c102812b1ba9026e50882c700e2275404d805d033626ec13e835b028620e20cdc071058e284404d805d064e196c4ea8d91091a066c08c81291b8629d431e83a90c722c346f989a1124d066e1ad827d0c71026e1938a11058e352c038809b1b2226ec2cd8d65025204ac25f89d51376166c6f78933116224d44af85d30206056c0f98ad9049232443b1879d0f5a0fda04dc3270cb628441638d4b00e2275457689bb0ae6166c6f786251aca0464094812b05e2141c525819b013620ac3a1846903920e3412a8a750a4207ec1d48751194a26920cdcd090335292e4ea89bb0ae6166c6f786251aca04a409582f10a0e046432d810302b606dc0f98a4b1b9e026a525c19b14962d0c1248ad8833720b43f088f5122a066a178cdef104a24143e888e5126622c449a82f112bf1d3c12a81fa85e311a42e985310392196c081822f02b607cc05080af15b200d412483e719221d843b3898513ea26f43ba854116d6257c62d85fb0b62142c17889c89acb055c50080f302061d3c6f8874295db2844163807113aa0c9c246865b0c7a18e45768b0d904a248449a81c91b952bb62838df3124e2bb44154327858e284403883270092017402f8b0d1b222b4a586c05d13aa03fc41c4ad380e2284432d82c713aa2b4c08c83f7075a18f431c8def0ae637a44998921126a0fb423487ad161a1052569ca0115a6349e3ac815495a703bc6e9432780e20c9c5138d90864f01c4513807114220b1c6a58de3025604646c189d515a6027c0ee815b01f60c9c6938d650e85349e28380d11446196c6938c4504aa29d40fd8739133e36141d48cb50dba1e746f7838b043a376a569c65b04b20fdc1d68d8515a637a62838b5513421e84493871f18892b4e49988b103f60c1c569874e9b0b166c6c24327825624cc6e3825514ea07ec193859b1161378e6c18157140203ec6e9cdc71a4e1d0a163c2c712812abe3d688ba858f236c5578a11058e352c49b882f039212fc6e94ddb8c320cfa6e9c9370a0e097432d8ddb0e8a0d5c12e835b0256374c6cb8b6b12a5374e02f8daf9bc6027a557c07114220b1c12e835b126e04645578a2712552abe283848109722aba6c2c31f051134ce081877a858f34cc49b888d069a04cc48c88f90fca253c62a882f0f6a0b1a6a5c095012e0f0c6a54d83825203bc0ab4d3380e2289c4a789371b22347e6c2892a996b1f5c4354c9980160ffa5ffc35906ae04641248a62935712e44d54a2f904628bc6eb437f848e2ffc1bf4be382f22daa5e1cd4d11a1298e33a84bf080a2f8a510cde91055284609c80710c6d274e6c9888892bb3424490490f9112189c49347d790ca3424436441f926e141c32d892b148620bc0e484eb0972107a35ec5cd0ca50ece43a8b55110504e64a0813911b5059e22b895d139104e609c8851076604140b343b3926e059c1a38a4313a60724417426b8706243a09cc1390cb621444958c55126e141c25c8b550f4226f44d5882f01fa059a0b4c85102cf0dac44641399b0621444468a43068e20bc49b81c913a501c609c826b02ce250c4a889390d7a0ecc447807101e204040a2816880e30ecc44784d1125a120425b8349040a08d44a586230aee2e9c03884eb10610ece46e84d1125a12dc31383b3106201c40a280fb01de05a6500873a80e31014268892d096e05a408c814b15721cc439a89f50d9e1c3c3eb8071129614c42bb83ed0cea151c1248bc280e304ac09487eb14421cec11b8a6305160d4c18f891b12aa01c41f38d1e8faf16642cd894b12aa0fb468f43b38c4e12040e480eb09d612543938749152625fc4aa416994021fac6e983b300ba05a439d46bd82ce255a189c489018612ca0fdc22305060c1c189809e82cf09ac09c816709a207ec49e88d3125e248c3eb8a0119320d6c1248a110d7a0d22508c205046a24ec31185310aee0fb45088674993309ac0b381fb027224f449784d1124612dc44286271932034465a4c9982ce13440fd89230c4e09ac09c893d11a61f5c49784b71932209c0758cb5947e18d2617c48107da30bc5594a3f89021664654893b0ec20fb451f47d7925e101426889230fae1f5447484b7023204a4095814b15721cd44cf870f0e361e746548cb505d20c7c49f857b0cb2174c2ad85fb0a6e11b42318cc30ee62e2a65aca2d05120a2c3c28249046e19d449d4ca98b32166c49d8ab3127d32660fd87d704d6374c64c816986b609640b44c9984d628040fd878500ba) (ReplayFast.packedGroup 6 0x7ec1af8885128213443a841fb806a234c0fd88a1075e065445d826b0c7a24fc5ea8659127a15ec1af888512be099c1d0893b1442219a45dc03503f622840ca84b704d624bc1af88851176099c49d892309020cc431189d3139a24f24e9c4050aee14c435b8ce30ec233da133c599046a27045fc82670f0a262e078834892bf27cc38988b193ce1e121afc1fb006a234c1af88a0879b14c44c542678b32099a135c941006b09ac01a819511a20f3426889170c7a35321e6c8db04d700d40ca83cd04d6134448b863d13a61d460828a3684d70f3401a865b032a07ec458826b0ea222a41d7891911f21f945138937105e225462a850703920e841988b5510de1e8c3d087010de626f41e4837706f20be4175829302be257a51bc349046a36f2135c37d155a289c1358816916300d432d848b032a07ec25b88a9075e37ac28388b1039228dc4ad891911f21f9444a83a110de31541988b5518821e8c3d084ed09ca1c0437989bd079231ac1bb8cfb05d6057c59f4a37916205b401a848b1bf626ae0b6826a916300d42458ded006a1d4407f8a408ea322341e6c035032a07ec1e684d1122e18f41af88a50ce3229c684889e879b0d7c45843b389c22a4201ac195006a1d441d988cf0cb60ebc4d584b70c7a24a45ea89270ce20f341d183a106fa28fa338c3b3006a19c446749ab806a0ecc4678751146e26aa51fc823194e07243cb4a3786fa0ebc32d890111c21f34490850706be22041d183a110460fdc43181c906622d5465b87a30f420be417586f3137a0ddc1bc829302be059a4d5c0350766233c0ca83cd0ce30d7c44043b3876606543a888d112fe27346a643b3898a26ac01a81950ea219c41d94a2f85f61e5a510c2fb140b16e45be46718cb60ebc0e4835f09d60df433889c50742141c4328791137325fc49a43b3935600d41d98750907f288441243b38cb60d7c1d983a3172e209459387a10f3e1c7c38d8a2f138223fc414883f10590ece32d8817110628fc1d987a10f3e1c7c38d8dd7080a22244e088ff110e222c41fc5810b7211a441f49ab898a00d41d78195137227cc4f38713146e1cfc4e285070e9d19c6275816d0cb619c44418889090226ac4e087471446281444349b9806a06543a883af06be220c64487a10e3e375c20289cd11111d4649588db0ea200d40ca89b912c620bc26284eb03920ebc50849b992b600d21e6c9f313ce1d9463383cc934305441a4489593e61ef66a883468f230bec54989bf0791194e5fa834287fb189c06d8b52874b11542298652860f138c38c4035832a07ec449889d116200d44398cb107ee34ec183863d114e0e9417d8aec874b0e0c27581c90cb60f2437b89a917222c5c3de4307896e2714283889e806b22c40ca81fb1126196c44e803510ae0c1c31e88a713aa228c10e81dc860f227431384b7113e0e94451821d060d0e9644e89c1114a10146eb899f0f3a3722183c65b07da077445388ff114a14c420285770a8e33646eb41dd8b720bec5248ae2806b22c40ca81fb113a224c57d863d114e27544518035103207242758a9b137222d201ac1fb032a22c457d89d5114618f4453889d1126196c3dc89a1161a00d43b781f707ee34ec1958627113222543db86390ae6164c23488a50ba62c54298889b0f362f3c2d885b713ea1adc68d8790806b0e944ea805d01f601dc62b815b006a077404f83071b560ff2586c22f04461dba4d0c1fb032a18f445388930cb603bc69d889f163a141c25c89a10f4204644de8155036e2daa57dc89d0c4e224c32d8899112a1edc25b889f0a0e12044d688a307ee0cac5aa879b0da225dc35b84e909c607cc07680db0e312bb6509885695b30894119876e95a737841a14aaf897e15fc2028c4a8a8b1514307854a9523141c25f8c6294eb33a42b5495f897e059a220c4410b9506564af81950c6d297e2c083ed1a46103a52ccc2b0c9d292e31380db15f522d62628a928f7b22543db865b07921bdc37f89a9137a193c15585d10f7a22d2176c10105d905f6262817c895328fc44584a915ed28fe1d183a510a928f61278ada9357141c4d5495f92be214250cc22b047a1dea4d2c22b047a1d0a458c1fb115113761278674832b0654268885103f6065426887fc891b05d4248441f8b2a297a0cac4dd116212dc0fd89a5112620ec467881d12be33a446881950c1e188c46a848d11ae093c202857f1bae30642af4195883e120427581950cae236447f88d7080a375c398896512ee235451e84910b2a2fc24d2c8b1096e07ec32d8a19106e211440983af09d607244d28846943322c40fd895f0cb60d9444e8819113e141c6e689aa942324dc4d2c5071881257e0fd87fc85e308ac178402d805a100226ec8d303f622841b28848886b10d426e8718916307ec63e88b1148631ea458ca43106912362c5848c8ffb236c1b288a88ea3196c46d44a989fa2bd2246cbe70ada00240ff87fc883f0ed4456438d87da21a2193c23d04561cda178c23d0edd0b1e6fc892a83f7055c4c481fa84fb04645dc4221907200cc25441fb80e2255a0abc071125a01c4138409b8a2e103a038c0710c6e026a0a1c2210186055a04dc8db0136284403881fb0082017c110814304ba246c6758dae844301740828349046a20e20a1ca1103f6017c04d8071028603c40948d26828728440fd809b1282))) (q (q (ReplayFast.packedGroup 6 0x18dc25b8805090223fc40689c11012268c6b086350ae6122c1248261081a0d641e181a700ca13cc473440d840a122c08c89e9068e0e843f885b915c61d4c3ae8757048e1b1c3bc8ab904e610342fe49e9974200bc064811093470fb431189df06921fc406885b9042a28222fdc8050fde15642fd880d138a29a408c8809089b0d641ad82e1049209943c881ff089917ee4028637080a120431a8573096e1fbc3ff87fb0f4a0c042e98aeb0eea27a41ad89a30232143c4d68ab9049a1cd438785fa93d3174c20282491825271631b8a69100a12dc40484051373259455c45fb880a174c2bd8c2d0bf617dc2ad842b08da14dc4e449ad8ba615ec37f47918aee34c237fc4bb080a2ae460c85608d5336fc4284687902608cc39f45698ad208b411282330de915a6419823904521cda049c1f101260f1c245801b110a00d42b4884906fa201c4a0897f127e196434382fb19660e8c5a589cd19711a1e1d08866812707c41e3848b0036221447b80928ad30f1c0f8803506e2201a263c28d1b15101e1a28359068e0d5c01780c903fe1e120f8c3c70916006c01a81f1059b101c44641f194822d9c0f88569059a131c0e682050cb6122c62a88f90fca24644288a1306920d1443780d106fa0e8c41784eb147e2d4c4a98a0f058e252410f820d0d0e0f2437c89771a0d1a1e17582f90d161a1c33086a90e4e2cb22b4c1f1078e00d440742cd878e00d40f88b8084df273c5b541f183e20fdc5b38a41040a09bc0e684c7068a277c50884eb0ad22d4c16687ab12fe1f82166c4c7068a28444e283f7039a13ac4ef85070ad22d4c4dc84c714222714275865b107a213c47f8a69109a212c66889e90f3a11ac2308a7884df07c41fb8b670cb60f1c01a89ad0fde0b344bf87ed101a0e0c0e484eb098a1e4450987f083e32d9c52082050cb60f1c01a848b06e209bc4d6834501a2277c1be83a30fe21fb40f88215039213ac69b88090792191437c86ff0c6e25dc4de84b71441101e20387f294932b944174a41878e122c04946fb8c462922203c07506e2222c4bf883481271bec5208093080e2b7c0e08cb306e221244bf8a13139a24fc433893d0cb20bec1c78796959f13fc16fcad5088e2b3c16f820095bf024c52086fb104e0e8c5178371109128be4f98caf15bd101e4a0809394821bec32d84c7039a024c1d0840707ee0eb450884eb1882141c1b8856916a626e45174a938466089400b4a2f81c2213c47f863514d221342b9884b0c462d8c54c45698cb620cc4bf89cd10da21ac2b48a9294230fdc1d683a306fa073432d8b9706e2204c4bf89cd105a28bc41544079482024c1d186fb039a131c32d882f09d6230c50840938df6131c32d8a41006a101c1b38371164e0d1c1a2802f012605b4088801101920d641ad83a905c2271428383f715f60a7c5a989b90486107c4274b538706131c0e684eb0cb61e4257dc0111686099457d88ff109d2d0e509886495f720cc11d884b064f11a44f4409386e20d1c1a2802f161a0fdc1938afb1026213c07a873701262cfe36b8014864f0e041d68345068e073432d82fb07921bdc4d487ad064e27cc4e68bd0864f0dc440980f5064e07744254b27991a20da586cb0d16d92bee4f9897f15f6005a58ec0f5020e005a3a5c8131066213c2e1874b0c8d2c361a389f3068a284c0178be095f703d44164aed852e1aba51fc65b0a163102203c6fb098e290451f882f01c20dc44288345046a0b1c2038936947f290451f8ad79466369a51fca3f10a129262c284589483006c44286fb147e20d4520897f00ea222a520c01b111928fe1b886fb803600d43f98807101e26b406886fb0fde25fc183880d0fda072427584c5116a1d1c4bb849315320f9c40482350b32155237dc035100e131401a880f00361fcc4d680d11966201c32d86fb06fa0e8c1d081f10fda1fc469b81c905e619141e486f90dfe25dc4de8a99101213ac510c493116a0f9c6a2880c8df700d400d87f3101e26b465988070cb61bec3f689c50a0e201237dc80717421bec6dd880c935b32cc403865b135a1fbc4bf8307068e20343f6837d0742072427584c50f221fc24d6ccb3100e196c3d287fb068e0df41d183a10fda1fc40e484eb05e618dc1e484b70dee1bfc4e289a9137a148c2348cfd08c2203453c88ff1015101e32d840691770e8c37dc8e709fa1b5e2e086468a330bcc3f8430787460d1c166c3a313e62e82135c2cd0ab9083e615864c803700d400d88d3039f1fe419b80751902326c06dc97f11b5006e19b80350036327c401401b806a006c1b6880680370db41358cb3117609ac0e78035190225fc4068469098a0cdc4ac87a50ff61ffc32d86270fee0cac28c87a30f361e843ce86dd12ee1c444d6880907da160466a84150b6e036c1fe85b100360cf41078b8312e1036e1f689f5098a189c19f80ed01b6151c18384588ad32bac3a241cf806a09ac45d87f10f4a1ffc31387f706560dac3f7897f101a28840e7833f043a30344044519962a193c2b4880a839f0bec32d86d30db61b5c37589a9131a1bec1bb8b170ca20aac1e482930a32073c5f64a21806a196c1b587ef04d625fc406833d03ba202426b89d49177345c135c03506da203a01ac03504d609c43a8c98912590d7e11e834284d700d44ab426781e2040439d41fb95ae0dda01ac035032a) (ReplayFast.packedGroup 6 0x5e61e38a89101a25fc47f8a6919021fbc4058809100a1fcc4e28119089900e65b3803903720d3c21484710672122c2a58339112a0f1c1df83a10ffa1f9c049817912a605ec24682250d520d04263825b0bc20c3414d82e6898f07a40ad815500be049c04f448d86720d24143c591112a0e846a8825704060b54142417b812605e44a988a912920fb419c889518aa0cc41d0886f12c620bc24582c7078e1ff43f384b719d224dc240817b0d520d0414085cd0c9e1e8c3cd86f312ee31ac24681f2850316444b7856b04b609dc0f48c51013d05ee2c889a1050e095c352417991520ce444a8c5506620e84437837d12c620bc24582c712921f9447c858105f616e45bd85cd02f212641e481b702f60d040ad828104ee29d20bdc3ed067222540bd834889332dec37b86fd0dd626a438d8c6b0ca217f40b1819d08da118c615417b86fa03446a8825704060a341bb86ef0de21bac39387570d961bdc2a082b10792186c0bd849882f30fb41988339112a0df425b8937090205e453f820506920df40688d5103e6095c10184c70e45152e11a858d1a561f3a19cc3c7067110a6049803903722a241a7440d93ce15a21a7c1e1139a203a0dcc03916ce10341a78429129e06e4238c95b115106e60dc847118a6254a238c48b115225241638c55066210d621a893688b727d41bb867f054e151a21ac4810976274a0dcc5d30af622a447c87e51232258c44a8c55105e0df41d08b15066221bc3d1879f05f61c04379871b0bee0f240e2837706f216cc2dd81b9051e335a214c9e9069d01a649a85d3126201a45a1434f881a00e45b387f51016203c31b897f101a15ec25b8805080a2c5461987a1069e107638f8ab8881b00e41e381e113d20ce63fe885083c3207c3fa40c580be056a034c2fb11bd00e619c8069081a2d9c01c848b078e024c0628a25111a352c12e835b025204ac49b8ce909760784196c5911b2e365402e877a83c3254c0f08ce91a2625242c083ed090224643f288f904ba1c8c3a981f309220ff419e80ed14fe151c21a8ccb1af107864d4864f0b9a35e2062c4d317a900e619c8093091628244a783ff007224dc25d848b00d228944468339081a2d9c1968949080a12ec24080930a961c243918323018a104424b804901a203ac0f0815a865b0ce4134832d0e461d4c301432d8a621014240834d130a26a41e0841d1622330c19686a10d7e094a1ffc94f0ae615dc2bd894912a60fa62df845b151a0ffc23988c4807301a40498937080a120425b848b144a246447c888d067209a45b385150a961c2439187530c06252419180c5081e29542088a9d092e12446ab80ed085200e434086830e061c846168470818b101448c87e507ce0fbc1f4845b12a630b4062445b8b2e2b9a062c5d3162a1e8c3d0879f0de61c7c3878ab90ab6187436a80c508b5180e29883ed1a4a07ca2a5c4050916091c4d48aeb1572193c4a981190b9a11944a485970b7e180c546855108e60ffa232c9850d462c4206cc4bb07da036220ec481069a091c1bf83c11572143c6e240d99a5e0cf406c433980d210340498a8902d10bfe0778ddc81b30ce4395406996ce1034034809301b20f1c5448de7129d036604983c701b22a244a782ff0692076650c812906b607641ac42ff81e2354450c82f984be34e206cc09309162a244288949058e1ef4437821505e6290c417838f0b0a0fb448c87e511f224dc24084bb02f2151c3b8854b0c3a16f462a80d90e461cb437589a90e020ddc327865105fe0b2c3b940d98b0a0fb42a38b0f092203a406c84e70e3107666e88261078505e63ae875b0e0226341e4849702f212420e2c38f038a0be41e4406980d209a45048337081a0d345b3848b11f224641b98a4314261b9437386e9105e21bc35f8937097607640cf857b05f630b45be85b30b7610720ecc94907da15dc298848b058e246447c8481097610140ec8349040a151c5d3875309de139c4c28bcb0e05076625d80d11aa207cc3c881f70e46094c4d48cc280d328242068b6704da024c51089530b7e122c1e3893700d2049608080f1147e28642ab8d4107fe11cc293852f03b2144a034ca43105e1ef4437838f10a20bcc48c87e511f228441a48205143208f4060812900d20f1c36186f7079206dc0a9804900c609cc048808f04920f0c1aa4069880a12ec240834d048e26a41bf84b30c9e330c286850f024a176434e86a10d3e1c0c3478dd900d211941f4805314aa1c3433d4a3f8b7e04040788145029e28642ab8d4107fe11cc1ad8359180a14aa510c7bd10de290c4178851142224dc2e9838f05e624643f288f9097610145898c2d15d61bdc3ba83c90bee06e42dd85b3182a2722136c7bd10de2144508848b058e252429883ed042a151c3a9875b130a1c441368d2f126d09b625b8937080a09b433a47bd8742287c3de419f833e254a508c57f10a10bfe0e282fe941310344f4ca890125268e30784968bff08ac11e80168bf7120425d84ac881b203c5b383c7081a1fcc3138c8112fe203431b89cd181a18d425b880b100a20242b9853107da30bc575833d1a5115be63a856e881b10344bf880d139a202c5098c0d0fe2201440485b90bfd10365b3809309160f1c3f78637096e201424085fb101623fc4e08d61101a202418089a3081a0d6c4e389e9000e2ce41a3440d8fde)) (q (ReplayFast.packedGroup 6 0xd2201fc03f007a157a226c02316fe008c315817d126a110e47f8902886b0dc41b6883488532e74457417d82fa2dfc011438387462b5a0bec17d004618ac6c6884682fb0dc40118d5500462dfc01184290c5618a432c8c55075a05f4180838288533604011417d87060bec0be886b139a20ca1c1cc551512290c6db892f0706103627581c9079226fc45a440990a2203c44a888c833f05b41be83830f96067c204417d874210344ef41278c4605f2034c27900d1037606e81268337089c0cd43658c460d921a7c4c5069d0d062bb8340865b1834196441d8b663382173c63105cd0b8e25c82e2855b12e41564409878e26aa0b3cb9502cd05f62c2817c80d30974034412787e2049a1ffc4bf0da10fa60d88dde877f15d46a3439f8c46297a1b9c62f155d0d9625d8c2e869f188c22c43418c462e9a19ec57b11350cee31786fe83bb19740ee433987c21c62196c4b90b550c363178a6285ff18bc20442f98aea343a0e9c00503a50b9e2bc8a3c85c7189c56242ad8c56375a14dc63309b90a1e31787908433189c10c428197b22c9a13ec62f0bf509b6317867484b70e543c941f383ce33b20f4c0fd05fd07862788d7483b30e5c4f9402d888600b20cfca1f13be279c5f24179890207cc3918405048e2a0c2324177897607ca09dcb15134e2aca092caff0c8d03661b287f4812720cc1cf8a330ad20d12034c25904ea1792011c03900d20dc4428836d111a0d9c45487e70266024c24583c701b2254c62981b912920b1c1be88c3074620bc62a81c100460d241028233024a09741ab8ceb1b2e311c1e1412581c20fb4264848b129e0ffc29885470eb626340f98936804704cc245812504ba008a092c0e107da1324509886f0266122c4a783ff0a62049c0928022826f04ec208412780d6087c026802116b904961f68249024e14c448c87e511f20494391872d0e522614356897b14a619fc2a385d90b7a0ab40c1817f09ce05844b8412587da092409389190fca23e4249849709de139c30f8485024a000c3b0871d0bb2294a093c531041a2c0469440d986e221441b6888d142621bc32c82fb01b20d1c1a4837d11860e8c1028235105e25240e08c2715c503661b8885106da22341b388a90266122c1e3802306e221441b6888d06ce22a4509886f05f6095412e8ae5129e20bc0e08c55018719641d683830f2d008e1ab835b19d603246df8da707460f0c08882d900460a0a034c03906e20db41e38069106a25fc64d84c9139a303464b8cc9198a10142f58ab3026e10743b34069878e00e41b88367164e18dc31a84b70ae6030c4bf89cd181a036432c806881b304cc4a68935128e101431183ed0a62322c124835b169e04641a48ab9040a33c2034c3c700720dc41b38b27018630344e68a1312fe18d42b98637096e03641a48347040a09e41fb837d07460d6c1d6811900d22514499886b194a20ac31183ed090205da034c3ad162a1e843cf871f0e3630f403440d9878e00e41b88367164e04cc0618679181a2734509897f0c6a15cc31b84b701a22d3c1248279068a0df41fb83ad01b225144998bd1194a07cc0e08aa281b30eb458a8c330f3e101438d806881870f1c01c837106ce2c9c31b84b7171e36d406c884f0cb2030a06cc48111fe29a4426884b080a322c0f982490e4609f41ad40c380720dc41e38367164e18dc6da8b8f096e18d4061882103e61ca44bd80d906920d1c10283a115c620ca06cc03906e20f1c1b38b270c6e36d425b8b8f0c6a030c41081f30e5225ec39687010e4626a41fb83ad1712193c0938205068229fc5718b0d0bda0362093c34513be0e8c419881305f603660e083c8818715cc426840501860ea406c835b02322ae44cf8a7281b30ea41248c3281870d641ab8119049226b201cc179018600e432c895301b2024c407819f06721644454895b112a0f1c3fe87e719d20d2435482810ada17840f4859104ea09dc0a98127013e190423c860a833f22a44ad8339112a0d0414340d9807205e44a780c31152256c19c8c55066219644a9848b18a60362092c3ed0a621bb422d40d992920b1c21a40c3807219640bc8953101e024c1e380c301b205a412e87e706b604a40958ce9065903660bc83c7012600e432c80c302d2254c24580d91292165c1f440d9807205e44a78531078e024c32c80c3111a122c512816907fe0fb406c833d0676151c4bd89370902188206cc03902f2253c1e380930cb2030c4468169101e122c1ff812501b224da092c531007205e425b8937080a07cc3918247130a17ec324855a81870d344a9880f066e3154061826906e61b9c37186bf1bce24dc24082690f7a21bc521882f069a246447c848b129e0ffc25d819f12920b1c29883ed024a0d241028ba70a8e13bc27387570cbe0a4c2da85d90b59049629884bb080a03446a881f30f2207dc3918253130a0b3c2ad40c38372030c092834903b20782012c26104be07a4121802502b507860dc812519d207841ab8ceb078617842b841e18f7a0d240dc87e704c2097c0f48243004a054c095809f08f2190c289852a824b35441a082f88187122c0f08125069228640948349047a08ac2df8c6504ca096c04880630185096e132809105ae0b8c03186070a4a054a092c5bf02490786136894e83731174584417980721964049817913d205ee0f0897f1019) (ReplayFast.packedGroup 6 0x6761dc8379033a19420bec5cf02f9036e06d8c808037183400d85e888e32bcc63685c50956073c2ab416782ce2d3a22ec02306ce24b20e7c1cf0cc6236a0e7c45d10ee1834469803508ba21dc0e788dc85970edc1bb82cb0c9d11965b9864688bb041422e883b0ff22f6401780f90eda07fc0828b4e88bb03e428f4457940e05da226c10901ee1db21d6c581039213ac1d688b48887134441c42f391aa216c10a883a82870bcc0a144078e721da453343c9843a264a1e1c4e909c6123c0e043ad869e1d1a1c1c24b0d2d0e061b7884886e3087453f436d86520cac448416782ce09921b3c02304e1081e103824b16010c8e1248286859b114c166430782ee260c13e430191f21f9448c88c9084a2722175c36f108d0b362288b1b1209073620388a0838b28bc42441c18672151a0cac49d0aa501c6038864682d307fc5a74167969e02641708b4d06b1050e17d884e81b3057c285861918d5030e0fd8850804b0ccc3e2402398aa008c6748039004a0d9c1b8836d1152214444682351a26284c1c1894f10de20bc0e08a0f12a60bec061402380720094011836d1119008e06c80391292009449b8ce916fe1f9447c8023128207c40e6865b125607ec1be88c307420e8c62a886f105e2d540a187a30f42254c1b387010e3e26f445481c507920bac0b38af9129d059e28384c30aee101459584b50bb204740b3402381b200e40128133078e008c0b4819506ce22a20cac4f10fce06541a484ab046610042e0847300d20d5c675831f1a860f0a0cac10d01f219e43bd41698046315406c803912a607ec0a1c039075a252449b8143129e160432c80d916fe1f9447c802502660df41d083a310de20bc17d85b903820d9c1e4849911521be4309861d04ba27d42a18b4f12e9008e01c8b7f004624aa06cc039004a0dc4428403981b2009401c8133078e0db41668ccc8073198c01c40d9864600e40ca832312fe009419180390cc603645b38133060e0c0430a8935128e24fc28381cd18aa2d5462081690f361e84270867913ea1c7c0818349095608141f389cd129a14c42bb84050a8e18442574301864600e45b3802518aa198c1e38c8d19d2284c6398d5f060216041c085b905f61194600893c80730c8c6068038886b32bc51989f30ec900e61918b67139a240c0118921124a249c0a1897f00710c8e5b38025064629a41b888470c56008c4228443109e196442384c31092073421a4443899a362221ac8471092141c674884f17be2dac2c585670e8a26a435e432396ce009462a832308690ebe254881686470c8c06c83af06e2212c42087ab107a211c424862b039a196c2838b5518821e8c3d084e10e021c7c4de8a1d0a42115c419846b07020f2417588ff109a313c2028b2b0a0612d42ec8b5e875f0c8c06c830706e2211c42788490a0e2d540e6826e8647198c191436b86d2206201cc039004624a2191c36b08860c8a1d3cbb70c8d0dae01c832380460dc442243078cb6196449f4301996a219a146c10d01f21dea140c10d069107ee4cc8da6837300b425541958b3218e411a8349094215520bec5370ab505a61e38367050104ee290867d0825040e08680f9002d036626584c3125d00e66dc817d0c2900c60798d32804b00c406c802508e100c60b480d9101e00e4012888d0c1a0f1c01a84f1099e2654674803106460654689877b129e09541138a0f0406254c1468b6718aa0cac0fd87ac806305a401c80d9101e00941e3810312a619640184103911a183401a84f1099e26544e181b901fe040c3bd83a704aa088c69c403182d22d9c06c8949101e00e4012888d0c1a0f1c01a84cf19d224dc27889950276253c12e835b025600c466e83c305ca15c20cac3fb032905a606c802502d1065608184a482f7174c2bd855a806700cc1f14039804a0364446860d007224aa06cc0d9131205ea02cc10300b105ee06c817b0c1a0f1c1bf417b804a1134440415789a6355401a40d9804a036431b41438cb204ea09cc45b1019036606c87ef0fe618340118803078e256467484cd100e25fc406845b101609742b740d986d61fca038c5c111cd009622683c7004a01c406c892b11520414316848c81b301c401283c701b204e454480350c5a280c48b8836827301c401283c704d22a244f6819481b311340388025078e2274316837e80e300942268803101e1fd41d780d90fde01c45ea880b0c7a203432c8c0d101204ec402407181b21fbc25b84cd100e201432d8507060e1fb40e487f716aa09bc0bd4025889a0f1c012813902ae24ac4288143099e2dfc03841578272009422683c7131221144e68a89124e18a40ab4139804a1134401880f0fde25fc331880d139a201c22d880a804b11341e382690602117449587e7020a1ef41a484c7129e04e45bf803509e226542528a190066009466e8ceb1bc904e62678138898f04141e38629091b26bc01a44658cb2281222ec30104d211341e38a89032a26246dc437f951200d2180c44d1006203c1bf880b11fe20341808663100e20146b0845d068e0e8c6608cb688bb043407c877c86ff198c403865b0ff61e941e3862908ba203431a88bb14d218dc2b987ed101212dc40281c90a0e10145958bff06fe17642ee87090e8a32b40b3819308ca0d1c1d08519196d11965fd8b4e88bb198c403845b9a12201222cc101047a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c3a484eb037a13744a645218bbe35b226fc7270e9213765488950806b145405588890c1a00d2107c46918b62a4428384ed0a4233ec0dd820e854323340a489fe814b253c23e82a1014a24ca150c0ab11120df43238d6d117e17241c2886a814b029442681bd0a2a02ac444860d006a0a843238d6d0c6a17142cf42a181560a84487892701a222241ce839b117e20ac435832b05c6131e1088996814b24cc0de894d014a07c632b85e8814b0a8449386350b3225141f684c50ae606f44a6846901a205dc39486cf082a1c9c3a487231352091c0998951124e13140de894d0a2a02ac444860d12221f740f885071522295c5b580a509d622fc54082ab0d110a864a782a11312202a23ec80b054306f44a680ab00ea25420dec8bf0156222423e882b070e0cac0de82a1109a085c312836f1016253c4c4892701d6265c54d447d88fa235c6b684b58b823402152c4fd1ad90a864bf894e837b2514534894e8157137c1cb80aa816b012c33940ab816a137445281bd015627644a240ab816a15041d4891111e21f7429d894f096a21ac2a5893d126615a44a685b90c6a198c31b8573124e12dc2cf83ed098e2f4c41586ef01c205dc392872d0e52187429a897b15c6087c45f838906ee0c3c15082a5037e014423680aa88af115c571454b8a9625342b4c94f016a1374452897f0379152e05a84dd114a06f425a886b0b7202d42d58927098e20ac1a282051a0a341a263ca330ad112d605a84dd114a284c0dec369109902d640589e70a96253c263853b037a1504405894f0752179c0c980b513e218da0a8c5af14b502d6263862313ce152c4a78c4f0bce1f7c26e8541096a02d449e886b109a08541d488a511e20f5c17487150642254450181b1117e0cc421189330a0e12040a8815301a203f40bb882b0e461cb4394838917221bac4d483c10d9a25ec1bb812f0caa14cc147871682a3018c0a88978816b07ac50b84d307ae0b6405a809f064a06d4300852c816b023c05a8d1c8a9727cc3898742898f25144f3854a896b279c57084b5098d16ae4cc89f30e8608cc2b7c10d068515a665789f30e85152e4d28c23098d15061e984dd114a0d1c1a283d10a82213413f8635129d15061b4894f1016147e0a786368a330eec489450987ae0f4c1de8abc89bb13744a744e980222cf226ec4df0a1213a41a28347005e18d431b84dd0a3205b408880c906b609e45a2451989d218d41a383450fbe20ac5e889fb1746308c4c881e31456167a284c4e9068a0d1c0178999020a1d0c278c1ff138d03661dc80d889d30e5c26fc47d11ad13761a2834713ce00bc0a2874313e62d12263c34302021d0a25ac23904521d0a254c0ff166111f601189508867089438344018b020f0e00488da874f183419583c083eb0e740fa4383920e2c22181c3030caa186c594430f86f20ddc0af8161112d064e1e184011312064c534892483270e0c44088ff124e064c31b839713e20f5a0c9c38311020e5c190830f13b6075c0c980950632218c1748845125a28ac1e9889d036222dc1d38423990632121d3c24f0a6218a410a85850f9a238448084b709a6248c49083730a0e101414d8351060609443b4876702421774363871104e632b43334383925a21141c1836111390e0e49088450b0a23fc5448637124e248c25b84050a0e11f42e6838314360e6c18c842303ce0f5a1c1c9270bb2248c2838531108a085c29d8a150c1a1f34470890110c610cc25483a7073a22dc411832b0706039c06b8669084a12d4012829104961a5437844b592e20f7c27281630d72137a254c385116d11f6298860d060510ce2e6842303ce0c8432183d687070cac20285310b0a085c306833f052a1b4c14883828847108c219830f0776181c32283d08867276c09589fc884710ec23e4401931224a21b9c5070dbe1b84387871f06e50f0e4c48df686072c7c32a42958c4a08741c8849d067e0fac1f886d307be33fa0d0c0f9146d04fe21180150016004c1f184a2825f16f415a84330a89038e32384ab088a002c200409b8baa09342b04009898e18dc04d848f0ff2236431a859511aa12dc6be88d7107600244688c5f080a0da44498349168a046407184cd1372233a071cd7d0c6a026c41d88d7091e1fe44688369112600241a48b45068e317c46c859511aa234c071813f17fd038e2478595036204bc1d0898081b714240af84b5133e068204dc8d90c6a165446a8d7d11ae20ec43b88d101b6101410b860d096e15fc3df88cb118e134426988cf11a612041f68965024e0d04257870b013503562c280e30c4627d44bb86fb161e03541e1413f8a0e2372004c4a90c6e002424784d680df2d840bb400991b2073c53488d50952234c46884bf001203443df88cb118e13443fc80db12fe0c0c43b883b068a18d408580f90b0a01541be858f169e20743b688d718be09240e181f70a62101413687690ec21d9c33786f30d5a1c4438f813f082232b420985030232046c1f883eb19ea0d645fb85db075222b414a83770d5e187c2da84af0a2e01ba263c97f11b112a624784a911aa034446c87f90cc6233c18188ff11ae23441918b4e895329a446c44a18ff20da4449449d8c4a282c19f400980122364247849912fe23fc0b34499891e1fe4181cc8d17b220ea177c30305de2722247ca891afe00d2246c5070969) (ReplayFast.packedGroup 6 0xd146fa8647176226c46b88807178211240ff83691142073467583bb02d61a92351c5a117f90e061c081d7008105061cb8345068e00bc351898104862ff40a086808daf0e5c2e18319159d1a8e2c48ba48cbf219c50f865e86bf006c442839713ce308c3c283c106bd197e1e08ad28bbf1b5c49f43c18036221408088b0850326643c28dc105010e9e0128034808702340214381854a0f441dd8534837b199c02f808c813702341ea401b92821a8c04d83c70035026e35189431246026c46983a7100e039449d88d30c4e0fb426483810baa14c42bb83c109c2124c394897b0cbe151c2d78205043a219c1cd831113ba0b0c15f844705ba06f21e0c5770a620fb431383f706560f0432385af0cfe11943ae88670dba087448543c186fa0e6c6d8849c874f24ec313892f074e0fdc19583c106fa0e6c1ce8867104e0874075899702ed0f0649786471ae211942e08867127e087422b80d101d6177c41343a7927613841fb832b125e120431383ed09761244391872d074e1b7429885d51092085c6b884fd104e03ac19cc387067d026e62a89230136234c37483c10672201a374c385070e219c41385c71a0235c21e0c9230de224bc2a0832b09c2189c3ea890907820cfc10286e910ce171c2ab843f1ae11bc606880eb104e177c6b843c18976120419586270c1a1b4c36d82470782263413e84911496143461a46e984223034424409b91a60fdc6b88465084a17146808867104e0cac3138385181a212410880eb067e1b6c38886d3130a091c30687d511d2150431b8a69125e15fc20284b7127e09f40be809b0ee6014c2368c088d47250c4c4802311a61ba442485d503c2119443386a3100d1ba64c4836f100d11961cd846513d62a1c3c285c900251a8e19c893b06de18d4424892f12fe32a449f88610ec10ce6606838081db0ff407683388d3310143178ab919b219fa1e4c62507910c0e08c8637096e13442668935101a24fc08e811f0c6a229c2b985990b26251c60d847d105a255429888c1080a1b8418189850d46157a181c405076e070c38487450dca1a642ec8a3506050ede1db85dd06051a66374851d08c22f14243850302c61a6439846e989ca13b45e246e580a21d7a371c247130a2f22370c50712691b7e1e982d7034a02e401b46d186c2213a35fc10113ce005a35ec31b15751a961f1818e8d43254c0c9880c8a1313dc5cf4005800a1422150c005054119f60028aca8067001401945bb800a36122b6c0050f111566002867c8a6b00144664521800a2af228cc005168111f60028ae8884300144fd43e3800a2b0218fc00515490c5e00285ba861f001418f42a5800a28aa0f4c00513ed027e0028316812f00141f14095800a1082046c00513210116002898e8087001448d4041800a1c5201bc005013d00d61c4830e801f162c2aa400d89a20552002c035001e003400280370f0a0104021804508f9011e6848270808b34243a74043806a1f9c02380450b2615b201ac2a5001e003400280350fce1cdc4c481e8806b14d40078005001a14643be873700861cf401a874f001e001400680370f0a1f9c0468595043e005a046c6350fcd010e0078005001a023404b809513b614843b587e7001e0034002874f09020fb431180370f0a1314152833700861cfc27584910e461c9c4c2874905361a0c00b8a910e751466002800f001a146201bc7e7054a003c002800d0ab2134c3be803706d21cda01bc7e7001e0034002855909a61df40468097012a13344ed874f096e0a94020803706c61daa2acc6370fcd146628c873683d30da43be404183d21f8a01ac7db008200d2274c55909d11a7e2ac8b448d3b2a1401a41678ab2059a2f2c5590bc91a5e68980348d2b156441f4689965e00d2341c8ff00691a0664380348cfb2dc401a46759ac200d2333c99d0069197e2ac8d348cb7156462746598ab22eba324c559140519162ac89028c4315646bd461999ba00d2308cb470069180e6bc80348bf7356c01a45ed922e00d22f0c8210069176e3d380348bab273401a45cf95e200d22ddca47006916b659d80348b572a5401a45a18ab21d32130c2610069095e12b803484bf097c01a45658aca00d212ec25d0069167e2ac859e8b17162c01a45918b2200d22c6c58d0069164e2c9803484cb156413245718ae200d22b5c56b006915b62b680348acf159c01a459d8ab216722c7c967006916262c480348ad3163c01a454b8ab216822a0c9c10069087e684873a80831f9c02380451b3500de1b387c1054a047c3f3804500821f0c3e48037139a30344f180350fb61ec467983ed0b72087c1068bbf0cfd14d6007800d000a137a0f4c00f000a00340f4876d00461faa290c361054914661b482a483d31f9c2cd80450082275a021c1df0082003c02181e902a5137e3b684dd80461cea23ec00f000a003439d42a598f21ee214ec17d0ee506f600a829c814b032c0d74035814a00d449e8a89129d02ae0da8512814b202c01a893d015622243ef8cc906c60dbc4a788a5109a198c606897f124e25144a680e507da18d449981770e5225ec05289f70a32277201ac03508f90296055888910d616e45364035929e00d427081bd129a18dc26889271266137c01a80ab11120b8c152882a806b11f44a780a5006a249c26884a6806b02ac444803512660294290882b05c6)) (q (ReplayFast.packedGroup 6 0xe41f2822b01f202521f2c0f30bd22234011841911b500e621084f707ca153407985e9007216542c5845508e2191c20c83971b2510861fa827907ca153407985e900260054011876d08322bd41cb8647120e26c420dc49f0c6d0f961fa85510c6a29c213cc02f001613dc255410f80462bca079c3f50bd209e42a8855514c217142df863f195608d400984ab07ca2d5c01185db039e03cc087427987ea17a42c6859704f2155c2e286410c7e004c00a800b095603cc011876d13b22d5c087c10f02da108213cc5970b1a166411b822704f208d420d890701e5106e2f4841b03c2142403a8dac88370fd4255880f0ef603241ad8cde81e70fd42f48d8709560e940798df10e9d10661fa833708321194297841a8843198c1fa809d095603fc19b842108321194351cb87101d198e1fa866288430fd4210866394ba17142a88465105d10861fa809d09560cdc07f839d0cc615442e288e7181a108466f466387ea027425584650cc629c42ab4663844e34522b1c82d173e03dc04a441b866e106c42883f5101e35644838d870956051434080308a5f0cdc5c344658bd20cdc2ca85990b16115420d836f14de213a22ac1e1060a361a229c45306de2112229c3370836200c49585e90b2a24a431b892108a334241ba441b8bd20fd420c841b0b2a26244068dad1b0e116c182441b87ea106c2df8557101e0e0c1fa839b0c86361c2558145005e08fc0ff835b089f22a41b0885088370fd42a584198aa215542e285c7082f00546b743818d460d1a166c3810549035602388690b061ebc1c6805508d203543858414820f0d9c16680f5020e287c3b643a780462042166c36710b504ee0ed8036811308d44c54087820a134411083488107133c3234047808e245404189050276342448e40479232021c2ca8046810f2464043808302762414317890d0a621b5c3b3871f01122404166859b108212fc37489890ffd0b3631a89188113114c22884b91635021e09d80870af62452043c5730276011c2bb890c808f04ec023887d0bd22e941d340839232241404186f90ffd020e09d862f0836106420b8089010e020c31b84b7060a240437486f1108230345de41a98a2606a4232413b923a04ec166887d004627bc465413b8a5e0b3443e845308a2113c10289190046232c1cb85d50c6e18d43418841096e15cc48a85630cae115448089890ffe01545ee813b05d206dc1eb445588aa11442278d3d07da357442f840f0b5e2a1c38584e10df5158e25b845308a2113c1828901120a12041f6862b0e6514be20d80830112105c20c8087177a150448c43a78046232a14ac2cd052906ee1c483a682f318bc0bc40db8376036a1dbc62f076d103632e840c824f0b34093403d807a158a203c62f080d14b626586e4895b18bc25644a983be12a2246c62b09190dc62dc837082f718a40bd452b83ce1af2294c62d178d145631689ca89ab145426a41ef8a2a07ba27fc51509fd136e28a84da88f7145423d401b8a5a006a293c52b00351496294801a89eb149c00d44f38a5e006a0f6c1ed0035076e0ed801a83d707ac00d44d38a4a006a23ac475003511e623c801a88e711cc00d44cf89e6006a266c4f500350e96267801a86eb134c00d4305899a006a0f2c1e500350b3648c82cd10820c141b787fe860b011c2298451089e183431a85730b1618dc4868989096e2404482848118610b362ea80478dee24743318047121a2464228860d059a22641b088410dfa245455887610ec627d43ce8ce710be0c14526801a860b195c1d283a913b90b363318047121a14c448c860d060a21042bc86d70ece1c7c31b8989096e0b34480430592320d341e386630266011c48680890106114430682690dfa0dd448a86e70aea2ac43588761130a27d43ba8ce7060a2e6432b86f99512006a331c047121a246430683370ffe0dbc420897f122a247403a801b0cc61be448040479232011c3ff836f181a2102023c91914d22454544801b1312241402389008dfb348400d859b1376364437889008df3132437846f79196008c48e46f188aa114422785310aee0fb458546e988a6114422780550afe104c3848247130a12bc30d86d788a211542ad46a5804617a2238c3f508e11a7e1c28c548cbf05ac01b80b9031d177e1c983468b1f130c60444f199d21a220a3c53504b2051c4ff41bd837a163a0c5c31107260f4203bc00701f601dc0c540c583ce0312131c2d704c50f360468666878304ac211435f87da1caa140c481079a0a6a0e2c1290d3d006e00d88d30046250a00dc941003622141cb828109c20f044af89e706be212449d892f038a1a0c31b8989127e12dc49183ed0902188c248872912f6197c26bc21515c507164a0801b110a0f04497835f12760e5c4af8849050213840e286371312072c25b89230dae1204433821506810f064a086370782135a232c1b507a50f060f08281803622144a08397068a0a0445083c1100e27444cc8dc106d221221e0c01b110a0e5c4a08647068a18d42a6893b1ae2177c2328867040a26c4068863709a2248c22b892e8503006c44283971282191c6b885c1068a18d42a6863713620a044af814503961a041e04281803622141cb89410c8e0d1431a854d08ca18dc0e681d90502135a0e6c397068a26c4017898109e2090a0e2c01b110a0e5c0b681c51466) (ReplayFast.packedGroup 6 0x3c0ff862706561834102836f06c215045348637096e13d41ba86710d2a13ac1ab80eb0752023419f80a10da61b6c3758247166e263401d849307de011a27ac9c70fe9136606085e9004618341b7837f86fe1fe2263c02311b5030606081bb8d4a236a023c047037503b602380ec8943011c56342ef808e0bba01ac0470069126e02389708383011c0e04475808e33d2238c04716310f7e02383de88cb011c5fb4455808e1e62228c0471391108602387028833011c38e43fd808e19aa1f2c0470d1d0a66023868a8117011c0454265808e1b52060c0c1119107d6608892a818307d40608d5903ea025c14c80830bd20f9431480c104d2003c01c8265023224ac49b84810972141c258873112ee0b8c680882e83eb07d4446426586b60d641dd826487cb07d41f2888c80e70c5c0ef807302d705ac0c843e5812e232414c808307ca00e40fa8a25001e081462a892b06561064680882f070e0cfc36d898d07f905ae04781e300ca063c077816a8833034407280eb101e20bc18b81df1aee36a21f2c1f5111a35640604299818207d44468d59007207d4512888d18aa0cac007820506fa0e74417892b01d60cfc36d898d0736030413484170c860a645c6831703ce0ff404784750603144c2934299807207d4512888d18aa0cac007820506fa0e74417892b01d60cfc36d898d0da6091c06082690736105c3218097053224dc24084bb05c609f424b81eb0a020f9c293855108e6152a14cc1f5111a2e34060426583fe099211fc405055904de23984f2818303044284011800e004411f40c183ea232409b839b073a0df42128039144a003c10285e9046e089c04a80c105323154495886f111a20bc4a9832b0c1a03ac19f86d30db21bac4c2830107520ed4454835704f2092449b857b0ba62d62180c0470fca23e41bc8377004a057c0b1828f05260c044b8806707de02d214cc0970b2e0c7455a855084f333a434b4137812e17a40418851026e16342cb875512a504de04b81370aa1084e0f6808c83eb09e40fa8397001e08ec1158235040a17a462a8a191192214443789e7084a203c079804710a2279c4078055099203043f288f90ae60d1c06880c90b4229241ac835b0b120e241d4808d0492254c05082f704e61b0c36286c70dd625dc10980250376184c30e869b12e20a4c2e885b30d6909e601c892a83eb0e5c007822b012e15440198013026f10fc32340f386d222a204bc00f0a9a1714009809716ae18d450c4097801e171400580150b8e0cdc11f8c0d14e1003e2f4853b053209e407981370b8a2bf40098015001628a404b800f06de239c31b84511ae504de01c81370aae191c21f8c98826f03cc13c82990bd2008c01c86410aa616b409b8453119d04de14c862701e619042a985950ae6155c1f385ad06fa09e462a85e9004607d4514883b0f5620f44278425073a0e6c2e98813106603ac1fa87ef09920f943858637099203ac3138b5b0e46211c202813702790fd631b8451108d07d614c80f30c82154c2ca85570b5a315430685e903ea0fd41bf839d0c6e0fe634a837487eb31fc1ce82ab86de1fb20fac62707ce0df419580eb03ea18dc155872d0dba0cfc63f836f0422334a155c4b701d6189c24b848106de20120fac32b0c6e03ac313837d066e055c1ba81f50736131c3eb41f5896e2cd41ba40f384f2315414c832b066e17a40118039125629c446488db10a228942ab8553087210fc1fc82ab076a22a41fa854b14362c240fa886f06fa20bc10880eb067e1b6c4c6836f101e03cc1fec2e3126d0fd62f48c5505560ed445483a9119229c42ab83f904f2214414c861906b204a45c642ab919229c42ab843f05560df432342ab919229c42ab843f07ce109414c83370072289413c88510bd224ac62a82ab0c8d014e391872913521b3c51c80528557011c01188db0fca23e4195839d073620bc43780eb04220cfc36986d90dd631ac1bb802502c60584149897100d6013c33942798532183419b8c55007217a450782ab181a24ac53888c911f21f9451289530aae1a74212849b07ce10e421f85d31a02191c417837d073603ac437827911520ed41fe87a30c9e195432b850107e90ff6023832b0dba1bcc19f8c6b06ee009410d816302c225ca1fac52703d60d8c4074279925603ac1be85d3066e28943f288f90c1a09e440784c910860f94398879b07fa10641fa86548833192c13e893687fb19341fac50109b213d21f2c047065625b44bb833f07fa1e0c10d820b0c36120c4b882930b661aba155c5e900460f9214cc5e900460a641558c0f07cb236c579859914ed0aae606888c853317a4011803905560a644f785e90046236c41d848f09410aae2f48023055627bc46d85410bd218a40118039068a0d243208397074616842ab837f15e60fe408842ab8bd2008c01c829991022d5c57a8877111a20d468085570aa616542c58637102e0f9c2b9888b1b2612dc1ba87f3110601540708481080a1044384870b130a25dc4d1817a81e707ac07985a10229014e1558b1708d2103c20a80530d2109e6295804281e703cc09581290a26025c29384d502b609e4031820301220a6213cc25f06a6152c02083d481e70d640aa83bd0a2613542934099813219da01cc5e907ea03cc01c85570b8a19040118af308320d145ab403987ea09e421084f70956))) (q (q (ReplayFast.packedGroup 6 0xf1c1b3892d0022252c522810d01f2066c26e401192ae0224408818b06ce24b411582af069232fc11f8a1310e2053c1be897f12aa06842c082fb0b720c140088c01127219143ba83a9080a26146968356855f08ac044818b06ce24b408680f90cf2137211fc5d512ad062e46e818b0fd108ae044881104e224b4651818b872e053e4cc89f3197e15bc39d40898fd202240828d670466110c4ab4089811216644ab4089811208d46b5845917f21cea096c3bd0259045e00780a3814624aa05cc3970599028e16e818b047e233c1cb80a3108a0d144d8802f048602e4401811706d219d444e41178146072c49540b99256028c0e5892b047e233c4908397068a062c05189b1005e090c0ff80b90752249449488450b06218c17b85b90c6e33a41ba8571125a173432b862b16f502e6495823f119e0e5c1e8818b01460f4c05c832505ae21144d8863706ae053c115889c814722dc496823f119e0e5c4958929124a10fc2ea85750316218c2dc80a305d20f441d482af08d2045a157c0a305d20f441d4818b10c60bf421a88230baa15d42dc87cd11c2107c490889d06620abc3a9854507e22acc02386f30ed10abe4c28ab2825f174c4da8b14822f195c5618116814717542e9818b10c610d441183890aea16e43e688e1014617e43ba87810eee26a436689f5055e0ad40978293051e019c26940a38baa15d40c588630b72028c3ae87690a8a102c55840a38baa174c0c58863086a208c1c485b90f9a238437986cd055e0ad4149828f085a028c03584531352134e269865716062e2a269c5d50c521f3447083c112420ea43b9865488a7174c2ba85b90ea61dd464e85f70c26195c023844b87520f0221fc23f119e0e5c47b441f811a07b400244178dd6011a206c16102c6126a1e0c3d107a6076c29043ab99d2159a1c7c22d04ba164418a828485bb00ec0ca418b8316065211fc0231259062e5da8393047e2114116818b06220b0c1eb423f87262b8411f8803068e2ed41b4889d063e278411c876501920d643ac8045077602bc10042c385860afc05781c5834e071211fc39305da2ada11ec1db03da00da0a4c4cf0cd100ee49685e70076064c11e803b0bce064c1d48149008204ac1ac41498076179c0c983a907aa18dc0a48358847b22741da88b6807700ec4bf8844847711e4269809a83930e6433e403b90060dbc44083970c6a166c42285e703920f441eb83a90326200c01d808d0c6e2c8c0f641c98c6a166c42285e7008207241e982a5075222740c9822b86d2200a0e4c04503ae069440183590075071616e8036833f0dd431d4195925a008c467410f899e043a0c2c08f0781050e1ca81e50549025e2a086f9012e050c22c822b046a071439d4143966621c45218831033e116437c8989125a0f1c4c583490e7605145fc819b06b216540a183a9081a255204bc4590c7227542ca84e9012e1cec50f8870812f255417d8989125a13145218831071e0724275840d116a0ea43a28247012e0eac455409786b2046449c8645187901ee1ca8a32807302b414140118cba2aaa007c0c1181a03042f48023012e003c01c8011047a08ac03d883b145208fc31b407b818217a401181850012179c2788195018217a4011800f002208ac0c2848f0ff2132402a80090b0e08ec5d4823d0eda043c04b82050c52174c1b488930b420d1c46886430746342431a854f07ea1b0c38482730b1e092422f8ceb0896144c03d80af0a4d0fd6202898505fe2ddc2b04185801e0044115823b047a030404b80390bd226c41cb854114d218dc323823f00262e7c47d82f7030a13fc1ba8110830b174c26681850cae152c1e98d0b0ee908fe1cb80950106279c5914195801e0044115823d018217a40118097007219a446787651a020e5c4f3854110060e0401dc3691139004606085e9004600e40088881119e00ec229858a807718d406040118bd2008c008883b09b221da008c0110182025c2f48a870736107c01d81951452213c21f84cf0aa2162c42183f50fdd06560088097150e00e411f8551087e065211fc03b01820fdc008839b083e025c543800f040a17a42b9858b06de08fc26786f911cd08fe27084c5047e1a5427e8b9f07f334246b9423f8c4e0cac306838701d60cfc36986db130a26a44c682e3092a24d430d85d30cae15742948b1504922a2c338403b818200441cd841f012e2a1c2f48af5087e133c2a88d930b15004606085e9001e0814008803b10aa20d431a85730b2a162c44582f7047e1fcc31b8d9306e908fe2e98629026601541b488731106271c20282490ac225a4139403b801e105c00885e90046025c01d80330aa208fc26c883a847f03042c585950ae617a41fb8097001e0814680852f0c4e0cac31b836f07f20e1c075833f0da608fc29543f987f21fb211fc637048e13d44068375047e24d227ac32b0c4e26141c282f70ba613d42a587810dba0cfc075869489eb18341ba880506c2101461084f48a97195c471452f8b1616542b9862706561834419884f10260e142e980eb067e1b4c12389850a9609245ac8846807703042f4800f002207fc01d852e8a971504534884f07ea1fbc42389c7187e20da297c54114d2213c1fa87ef138e336a01dc0c10bd200ec1b7854114d218dc295c7f10fae0dd201dc00f082e004426c8097018217a468083f7070a) (ReplayFast.packedGroup 6 0x4a61e6825d0122179c20f406190a2097404389530b2204a41c78315111a18340c488db05120a14667866700c209e41d4887f126e2d3c674894912ae15ac2e6812b0a0e136c32a82210f3624ac0fa897702ed04ae18a819b0576182a094c85112a6164412e81290c2233ac18782850d5203244d881ba825321444a9859104ba021c0c488db063a0a14667867919d21a5c122410585c603ac4cb400384da1d9c38f876113ea1da436e8577080a14c410e832b0c4a0f2468d833f0b7a16d4189841900060a440fe40978c4a04a2043c851000a06ea006c00d012e252c043892d0c6a18dc25b837512720414102812b068e068c08c81dd12aa15a4322811483bb07741d68b9683470f1c1ac8bfb06b504ae0a28b9304cd04164c583b106921cec068814506b60c8c3404087812e021a006c08f0256008c4ab8759034624b4082800c8347008c4ab8097129633ac124812b06b20fa4068826712720a1c34040cf8346033a111c023111d087e0b1815f08a106f601188308313008c4ab4187800a2344011893880b700ac02d4129865610b204dc3eb0b7a2d92044c48719c5017e3cd8a3880631cb436e802998aa00661958338800b001410281bd069a09a40188119025200a425b805f11f21f9449b8da30d5210144468d9f129214c42bb81150c4a24ac1d280190ef607dc111886f12ae141c246830d0e621cd44fa86cf0e1e150c68d82dd0ab616d42ee83df08fa00f46f68c55065e035c0b0868c8033017c4ab805f000a08bc4378019005206f41028031023212dc6d189370252367c4a4811512560e9413486a9111a10143f288f9054204ac290848d0e721bcc23e83d51bda31541d4808d06560284023405f806200a40a582a1025604a400281bd06ea022402f8237044e005c10f874e80bf00c409580290542052c04481bd0c8a0dd426884b702320014102805f0086026c08ac4051572336404040898a4216ec1a983d4810314c42bb8cee80bf00a401883750252001410281bd1bd624c45fa83ed0c4614c42bb88830a8e1d6c4c68a9b08fa2092021c94b1a12251a014c4430052079c02140298052023422c4029800a056c01780310256148409481bd00520224040877b00be28b2040c0290112056c23e803102561484002802f025204541168225012a020208ac005005e00c409489890229020623d8081157502260ad863d037a1914002802f01a200c4095852102520464102834d04d223e43f289370f6a1aa43bd8957080a22340fb8223044e28b4283848d10de25242b983070e621cd4298830d0c4a24ac4fa870f01fe150c68d855b105e16942ee8295065e00f2014c15b006204ac290812908b20d4c14480890336166c23c8a3b09e606240144089800a00bc0188129037a18dc02fc77b044e1672018c9ff0a6a017c0ac800513fe14d4018835504ea0f52018c089126e00c41d2892b090200144ff853500be054c4ab87e511f212dc0688205037a0ea404680a118aa061c4a98365129208d41188227111a28944378d9906560e14417833f0da61b6c375898d1886011a0c3c08d063600144ff853500be054c017819b04762aec15c8187015500c604489ff0a6a017c0a984d5140200c202fc00504ee017c0468354828f248404dce05125902260028dff06b5007e34a8830800b06f40a3835d04920954205809b02b2054c068801f000a371c49b8deb104a0dd4606843f126218243b04005837a051c002835d04aa102c04d8153063a0a2c2b985970b3603441be84351aa231544a4888d0a620fb4195849d043a0e6c437401f828e102c04d815301a205641ae8249000a06f4044837506b20f2c145801f04f6254c2cb8287129102ae0408447015509ee00f809b028e00140de835d0816054c0ac8089074a0d641e5828b0ae6023405083a904aa09241be8929022e23843e68a31116e165c4408823124a0cac298826d0ed21d840f486f313ea218c68d8035804a00d200fc09b028e102c0ac808906ea0e94495809b028e00140de835d0816054c0ac84b701120dd41d2835907960a2c2b9808d075218bc068825504920df424088f90fca255c6a88d9918aa174c202888d144a20bc2b0832b0ed21d8436e86f312ee1adc19f8379092e10bc29c8537003e103212dc6b90839026e1ae814700be09ec04d40898112102c1ae8249028e00140de825b08a6134c1d4808d0796017c0f981590516034426a859b03260a1c4a344d388160d62229c40b028e303426a845284b7096c1ae440b86ba0964269435d828e0014205852107960d7212dc989028e096412a803104b601740a984d382560d4c532803684b702240a389530ef604a418e81f3013502260de84d3131230346c88d09125a252c234808909d611f4418414784b6051a22cc45907a9134e0de8d0912ad116662c852088a70564221c05f008510fe49a893915ba24c221ac031125510b61c2897c837b097418b80910ab206f420f442b81d6115a20fc5e30c05102e141814700be026a1cfc4a5198e02dc0ad42fb988a24d216ec4310856103a055c4730156149a157c39713ce204c0ec873f0d0e040447e425b861614d211fc00f117908ae0f583d483b703e408680948317287c0c541a1800a107c0ed852107a1066e18e841f07a1062e4cc873f047215ba0a7c87304b62062044c481080a0e7a008c22b0316)) (q (ReplayFast.packedGroup 6 0x236a039c60d066e25640398a0d04b9009e1fd88d5066e009c09f87f911b6164c46e8ab3192d04fe513813b89a2236a06ac4010b720352096c00f01fe13ec0dc84a8825304942f480e3021603dc29f8d930229033e265880e806700cc067412589f62a9c57b40e389f6003c071411589f6191c00a85c10892003c2ea8241022a0b5404c820305ae197a08ac3d707a231bc1f14113807222a206ac21d0a89033e08584aa80f713ec0f2807b002a004c09f800b060a1dea03dc4fb0c8e1cbc22284490a4e03dc0d7818e8067042c219834300f600ca05bc4ab088a1f1c1a540ad8c8e110425140ab8dbe0f42042c5a3075501ce1248adb04b901a62ad855f059e094a033c06710de01a4039800f10d2021442a83970156205405688330baa07641a380b710c602ee1cb8d070e5225ec47b8080816f266408686f4815b09a40428855001e01cc09981cd06d2215a055c08510aa0e5c437800f10d201a403980ab1066132c05680d10216218c1a2820501aa21b434180810eb6263454784e1024902b604289b110a902ae0b6839703b232bc5f0408580e602141b78832810b21bc0558857001e21a403985d508fa2054042887081570d8c039406990de02ac18280b700ce02b4034883300e604cc00786410c7e23ec1b7843d10aa0d1c1a281a9005e260429381e5022102de03380ad00d220cc03988fb01060e5c1b78854815b21bc03380ad10b202ac182886300e609c40078869071a23ec2988577010634041be8397102a215406f808515920cac24e40ad90de02ac4328405060a218c2d78271001e21a457f867f130e2ac2055c63710dd021e182863680e702ac431827100e602dc43780ab0fe2021c011885b015a150453487d6815b218c05d88650972215c41988690c46033c0568682819f218c434862310ca141c316886d0cae21641ff8cba817713842758815073a077c3ca4073816e21bc05588630fe2021c41986370c6a12dc4328481017615a42a0886d10d20e34234862310e2008c32b850710b631c427084eb102a0e7432380730b9502ee31b84b710e2219420286590fae0ab4534896510d102de3f886f910dd02ce2bf8405049e18cc24084910e461ca412389850dc61b3c281855f0242103c20885390a6e1184027849a815b1204434838d18720a6a055c7f1131221ba043c87100d221bc043859910d2166c436802310b626244318623000a215c314853110b221941988481186d021e31a886e810b037c4bf863710da21943eb8365060a218a034c5d510dd019e438802310b5015e0358067006b0cc401a404d8bb20a4c35a86f306ed00e60268851007206ec09489370492303c1cb894903f60d1c49580d1050d01364288087025204b40dd8039009a203c02b800f111a09243f288f91292189402d837d073a0e6c417886f18aa037c10e80190da62c0406f8625043a006436c897b0db61aac36986eb065614c42bb83c901ba08bc2da8431081a0dec63582a9075231240bf405b870624aa02bc851010e04a40dd880f00ae0e6c0cd81a080af254c446880f10de066c0d0839d105e315406f80aa809b2c84245888d04b2203c02b847d0226016c437808500d20132042c0e518aa016c437808508fa20bc12c80690bca0f5405d8037034a02b44a485bf0aa6033c6cf40ad89d60874050c0190db626345474085865615cc2cb89490a620fb4117406998aa11f441783870fca23e41d4808d0142068c0ee405b873627742e181e9011a0b0c05d806880af3154446880f01ca08d40ee404d83da04ec1ea403990a204b40dd80870252045402d892b111a07d45128357011a203c1d48c55044208d44a4803910de028402b804c807308c401c8236809b254c446832b12ae1f9447c838500ea0cfc0d086d30db60e74375882f008e01ac1f7804d0cd9015e4288129025a06ec08a888d00b624ac04381f5144a0d5c407822112a615ec26483a918aa08d44a489570ba60cac04680a10c1a0d343f288f9040a0a0c05980ad016e08dc437821b041601d40d0839d105e011c37786ed0e4e1e6c32a85010a4e015c270861b0431015e3b186b90aba120424184850cca00f43a0808500ad08de1cd8d10846b254c4ab888d012e21bc1cd80750341088662a832b011a08844a4847d0a6215dc1f6882f045e0e1c437849d03d20e6c2e18205058508be1c2821d0939089e1f6849c80b7045442881bb025a04a4043880f00b60d5a0f6c1ed07a9016e44687e511f20ea404680a118aa016c0cd847d070620bc1be839b10de068c4a482218b2e16fc43f860a8347037c19585310c4a08742bb833f01ba105c369419b92ae01d44a9405b98aa02341de81a103da0e741cd882f10de037c0cd828300b6254c055c09703b9016e23c80bf00b602aa0cdc1e1016e0c020c4c4050ba619543d0879f0e3e1c3c257861b02f5045642881bb022a066c4954115810e203c4288189126e12f411a8949040a04a46d1835b023204520c4c9ef037504b60dd8129010e203c428831d0622254c437812d04ea27bc44681dd0312255a096c851010e04a4290831110de0c744a9880f025a255c0d1888d03120776007894883471aa44f74189866e339c10e875d0dba062462a4129825206ea0cdc39703f5062644683850c4a0cac19f807501be35a40d0412990a204a4030412b8db61b644c6897b18d1) (ReplayFast.packedGroup 6 0xcac1c38253100631dc11342538fee0e9c3fc88e70406170468087ed101e08dc31b82550fe60e1c1958a691012189421280710c6a188440885310ae612dc3f787a50ff636b44028a1b080a141c033824d090e000c124824b06ae094c1d485b50099095647385c11a020e5c4d88223093e0e02129c25307bd026e230809a84a700040738294849b1aec25742038406203c31a82370a76167a122c16902cd08ee1d08066846f2044407897f101a01c422d85d4846b081456889ef0fe508c62dc885c83a311a41f28b0308a21acc5b58c5b03a108be04683d0833b0e2419887530eba1bac4d486cd18d6067402b816314b20bf415a4071901e01c410cc3a70ff101c6101821900e223ac0334071843218dc1828803100a01c440688e7045e1fcc1cb89b1068a03441028456845f01c4406821d08ae034407587ed1a0207941ce8a7c80e3204401187f9043201c440782230fe61fdc195839d0fda1a0c31b84b7060a20144018c7714d20d7c4044071843201c2111c39700e10886195822e8433133c4734209943e019a101c00f1011073e1a281cf068d07f62fe82c90be907ee2678d9c83e70e5c4f38c230bfe1afc1a141ed807624a20f4c955004600220eec94b004623520ebc5bd0e2d06ee26788c88353161c49441a58a6221ec5c54197891e1fe20bec99909bd05ee26784cd14b9059629b841c827f0cc41da8376827b14e41258c60823b04f44458683023a059409e888b0c6a166c41a800f110e04fc10a817a827f003c44383ed0c4604fc3f984c9027a222c31a859b106a0154298857716d105ee09e888b027e1fcc26486350b3620d4007888702f60384441836902f221ca0bdc13d075d0476441813f0fe6132c09e888b0c6a166c41a8055001e221c2988577111e18a443c87b30a0e0da4202887302f612b4281848d0c3e122408e8b7704da21d43b48767076e1c44296841107fa0a641f883eb0832198414b820903f905ee09f813d1116223c01188770fe618d42cd883506d221cc00788870e6a1c3c136824902f633ac020417b911e04fc3f9813d111618d42cd8835001e221c39a870f0c52101429885770ab6173402a84cb0d9e104c22f8bb30c0d04fe09e888b0c6a166c41a888f0c52003c44386f90c6e134444184b7110210144b282ac827b04f42a08197027d04f60cb813d027f04fc443413d832e04f40b2c087110104f60d287f3099215ec44785d30c5221e43d98883080a1204606883500aa0da44398875027a12b42038189076e1cd41dc86cf0e1e163c208856102f605f4213846d07de092c5bb861d08a20a643308c3b02ca031a09ec1a50fe6065c4418c0d106a0da4439888f004621dc43a8055080a13242bd85d30c5221e43d9850d0a1e04f45bb85610ed21d843b3870f0e22163c208842708da0fbc550879f023609942e98b150be217cc0d482c505a608f414781b383d2019a0d4c45115da119209ec055080a13242bd85d30c5204f455c833b0e121cd4126858f08221c3c213846d0539069637c8197911e008c43b81a50fe6195c23488831a1a12fc28385d50a82262441a8887144622041f68d3d0902019c638839b032d069603a888e83470724013413f827e068c31b83051102220c240853b14460dd43f984b7034a307c2f587290baa25ec41a84d715de019a0d2c0d101c2205c1ce81e51759068e2678af4833718c41404147811e075c0d98422827f088c43b413b8cae2fba09cc65710e60e5c4f389b3068e0d1444e810105e22b643b788a3106e287c69e8066825b0f4c1eb8acd03620b6401b40f7872e07ac1e9401f803e20bc41483c704d207645cd85d501ee045c0968647106229742e98a13068a133c03382050cae16e46ae412d84d20abc3f685d5078e2e6c41485af025a068441288190992047c34c412d8b5e17541e38b9b105220c42e98657068a08146ae401f905e20a400f8830822b0e6c033401f902e1754195801f104a14c4312860d15661d8435b8481010e208a00fc5d50bce007a07bc9990d0e15bc39f40698d9e1c3c03440e38b6a16f421040958a0a193203dc2d104d501a60348db30d0a1b02030c061115101ce1c48c6b004a1032019c48309ce1242013c067004e233c1ce8033099a079408b83d707a601cc42281a10a4232840da88030a4a0dd44954073822e22041b7892b0df2200a019c8cf073a00cc422892b0076045c494888108d2161c17b836f1006077c1e9892119d224b41d486571a1228e4344879f124a1c6c3d440339256233c01d81470ba9009e013839d00f600cc03980e30bd203fc04a847d12fe17543388363027102561ce80e301fe18d427d8647066e02542e088e706de28a204ac39d01c603dc08484fb001e191c2e5859f022a0252039c39d00e604a407f80e282530cdc351407384d201cc01c80d5866e01fe66f880e80e70e7427d84a903be03fc002818d019a07cc0a9805d0f1a01fa019c39d00f613ec094807300662232039c39d00f604a45538b87025a1fca013c027155221da013c4fb0786009c03980ff095501ce19b87f91902256446d88dd0cf201d422683050949009e19b84fb00e6009c07b84a701aa1fe446d830500ea237206ac0f709f604ec25340739902262446d4027866e019c013876d027e19e44ac402787ce0fec46a840101aa1d4c4c28027049201cc468826d0bda)))) (q (q (q (ReplayFast.packedGroup 6 0x5c2848276818b08ec13a8637093e0d1a057c0d3068902a61b587ec812718dc1828375015202bc154814d012620141b48846815318dc057830506ea02a444f8093136102a605780d3068e0a5c05440af821e0312049c167021e02bc0cd8093029b034c0aa83c104720f5c11e814d05c20a0a049c0930396133c51441cb81a609dc12e811103f2004a0cdc07104d202a40698345040a09e408b80d10c6a15cc0cd8369114614c4037419b81a60d141348ce90d06066c1eb826305b615c20cdc0d319d208f412983d105c20b942b8406f8c460fb403740a981a60a840544167821e004446e88530c6e034c1ba82a110220d1c0cd80a98502059c0548b4e83370da4455410f810e1172062c8dd015f08ec0878786808b25544a9808903d20e5c022882d00ba02bc062880d03be0f4c0a8c3d7159a0b6411440c592a607a4022882d015e033445340af872e28cc11b8be9068a2c745d1808d07760ef40f183d7016218fc32f40458916254c0f483970112213c0b684eb001e251c06288a7068a0d1c10280d103362ff40e680c905020d6c1ac80450eb20b8405781510401066e1a386370112051435f81cb0d0103164a981e9072e003c46089470112213c47a80cd101a031449a8507097212041c48215076a0cc4316862309d6066c2c283ed069e12443cd87230e5219543758b9112f6169c1bb8545051e075a066c08906d2213a033c0cd00cd03160628066846b08d403340ad853e02b2013c29f004d0ade16f80668317062c03342af8586019a04cc29f01310aa62ef806680ef01dc03341cd853e07320a0c29f02810a865708066853b0a7c4c0429b853e0bca14bc96b00cd0a2e3de806685130af4033428793ba019a142ca1300cd0a0618f806684f72fac033427987e6019a13bc9eb00cd027e04f806684eb286c033427191de019a135c9df00cd0986535806684bb2a1c0334259949e019a129c30900cd090e15b806684830a7c2e542398622019a116c29f048508a614f83248403080403342198582019a03cc07900cd07e62e4806683a70a7c12041c9857e019a0dac5c300cd06b6114806682b308e40334155845a019a06dc39900cd034e1c98066819b0e4c062c9e705da2b8400b40a984c208f2044c03d12a5017657f8236807b07a41e3803d0112203402e882d04aa222c1cb81d913ce1afc0544089811230344a340898112222c01e8259105a17540628723048e02ec044888b072e00f42ea81a1126a30fc45340c58112222c01e8259105a03840bb8934811300f4044800f128e03141298d06818b315419b80c500ce0e6c0d08c94818b00f4072800f0baa03144a34089811220b2062c53107da15dc1104089866e11f464a403d98aa07b406688a7000a18544aa880d126a130c18182690baa303431a8087080a251c2b980d30dc214c418683b70e621cd44fa86cf0e1e14b42ad85d9018a14c420288a711ea1f8419586251a36338c0448489007a07e44c98547043210c4033845103920ee406d882c818b031444540d3891a2552063c33502c2034c24480c70e7212ca066c95503da0ed43508c93018b07641cb8999020602a654988fc80bb0e7440681df00ba300c28c80a9123e031418581d2818b25540ef8c0301520c4429081ad036a313406880c50baa24d4283830702b103161ba801b0a4a10ec23f405d901a00140ef81ed0d4203fc26883a9018a05540ad878f019a01746264259872a28cc4f98caf002d095612c88a704aa254c4aa825d001e2a6c4a3425d8e46091c49a85070da224d413e85d484b3056446c8005109e085c12a80eb0063189c0188a9a84ab1be44a9425386ce2364007894712a61ca44bd872d0dba189c06f8363114e094c2ea8c55003219fc102821d0b5e019c4f2839b13ba0b0c18f425386de213a10cc95303d2087431285af18aa08dc41682190dba006407580df03da262440642379a022e7a10cc95303d208743068219109e18dc25b822303da13441b7880c84471d7439680eb161d08663ae87390baa18dc25b808103da0c14370830305f507ce10187f4830f224c0c3883a833b07cc4a34159801e251a097c1590192056a027c117110100864078021101a08dc4018dad001e202410c80670b7201c4408865704a61fb410187f50fee0ed447384251b1e0f1c3d287fb025e1fbc2c18215033a15141f384a3100a12dc28382268043080c3fa8021100636b411187f3101e25fc1b087ee8043203c03882530fda13ac10c80670fee0e2410187f5066220441da88e7084a003c40487a50ff625fc3f78215098a0fb412a8a5b092616d4391872d0dd6015c039804f0041095606880eb13621fca129c21911ce0f1c0138237096a203211bc00f1012086403382030fea1fdc40883b500e2195c2dc880f025e34f43f7412f8cae17542ba8469025d086647382350432203211ac5c907360c6416f8a1a8433080c3fa80711022195c47385c90fee201465d87a1150e26f41d9420380e2203c11b87ef0406086431b86830a8212dc4068809046a239c3fb8b23084a204431a8573078e01c43d287fb091636b40d188051b021fb42838227152e019a113c65708d216e41c4823117e61dd43c0877f0ba2175c37589a90d9a26f406c82f503a1080e11b880f04060e9c3fc86370c6a29a42b98809046a14c447387f70b8234043f682550fe6) (ReplayFast.packedGroup 6 0x7e4c485e90046233c490804f0c1a045c0018929016604cc0d4801f09e218dc4928a23096e0dd410b86570a0e02ec3c5801d09c2315444e8a91139e32ea05dc0031252195c492802311c21f3401389f900360fac1138c54803f000c490892904d2342400f819e816717a4011800300ce262446788450baa2484684837503d6067c4ea892515661d844fa80b3017308e408a83d68167000c494804f13aa164c6738924815703fc00d40a981b6006a052c38b0722009c00d40a3814a149a047c2f704223692037c1e50035010606486108037006c417401d822a06cc29a83bb04a60f4200dc01d003600ee0018635003f003c2cf401d90621504414803b1046006c4098003105a008c40e801f023a005c6a486f90039007e011881d0a8220a401d882307da188c31b84b70036204c001882d06de1fb41ba882508d2195c240850713f231c4270801e8077006c409803b13120aac08e403b906226243f68017066e150400d8813004620741b481cd029d007e12e81f914b9006e00d8c0d000620b400f881a803706f440e400d801e003405183670006236c11a88c8801b08ec003c383000718dc00d80030bce1a940048007060a07b401d800d008201c434180e112fe211c41b8177130630fa034c205043a27bc08e4041801a00ec2f386a50012000c18281ed096e006c00380710d0625fc0708179108d00362f386a50012006c0038041040609a429d800c8083006c2c2803b0bce1a940048003060a07b400380710d060dbc0708531023a005c10a836900de227a01dc03b0bce1a94004800300360104003807106de0da40a7404184d214ec003807106de04740e6801680771a0c01d85e70d4a0024001830503da12dc00d800700e225fc42388130286047407281788077179c35280090006001c038897f102620dc26680a8803729a42f386a50012006c0204003800629a401d804192fe212a01dc00314d2179c35280090037001c404826906d2228c006c01b0081000e2f4800d00d2023c2f386a5001200ec4bf88470a0e130434186290cb602ac41b81a3102628a42f386a50012001c62a8683108e10143d5883d0a6213dc11a8bbb0712047431280df06560934110848707ce000c5a884aa815728a427b80a997760d8c08e40938cfe02042d78205043a0aba047c97f0bce1a94004800d00d2023c08e848b0a76001c5dd8397002e18fc4d8834514520a740178d010221023e2f386a50012023c4bf82351451023e07286830a6218d42b983ed04420fda034c5e70d4a00240038020801b179c3528009000e0034010404186de047200dc017000e0732006c2690a76179c3528009000e0dbc08e8017001a0e5c00d8125003b0734054401b800e2c92008c0ab06b100362f386a500120dbc341811d002e09a429d8397017600ec4d883450c6e043424f8b3f0459001e534897f1312003400886830c62001c2f381ed1b22006c4a587d911da212c498857f049e141c202837304fa1cd4367870f195a157c2b0860f0a7214dc2ee83f706a2048c090829907fa198423883ef0165006e2f3801103da1a0c003800d003604741b0865b108e214c2838405018a0cb455f881301b61d2a00dc6830cb6179c0f683970036211c4298507060e23cc062401b8bce07b400b82150d060204078875b131a2ec44d8882501a22a62003c0070023179c3528008800f0dd4006834d0c7600741158acd06ea18ec00e822b03d60104006834d084604c40038063025d00362f3801106ea003431e863b0ae615a400e822b0752064c00d808d00d2228c41b811d012603c444f401b80220dd400681eb0c7a18ec00e822b008211e4289801a80d302344518837020e227a020c08f0362108a00ec1eb008218040a3801a801b179c00481dd0046003449c811d02ce18d42b9859b0ad2041c4294011803a1a0a006c0230022003200ec1330bce02e462a810f02aa22ac32488a3106e14c42bb863d096e13440f6889f0c460fb42408507080a031413e8307049a007439a833300d1055600282cd02b2212c423865b018a0e5c08a8abf0239043e05c85e70012008c54f40b987ee179c05c811d02ce15fc087893900460024498889f1ae614c41f682cd02aa08d20b3c5e702b20024011875082b3262401d415584420e740758824821f043c2bf81071295043e20284c50c1a179c0118507055a002419689651052228c1ce82cc8173262431a81170ae6179c134800d0012043c05c889e821f179c134800d0012005c07880b9114500fe2988579007e1014136855b049616941ef4107842e0312078c215018b02043ad87110ea6091c1f684051a5e12ec240827d06ea103c28b8340815f25fc01c40678112213a00bc0c502aa147c00b8117015e188c06280d101260554078810701a60a840878ba102021cfc275874f0972120424a87270e9209ec1338a9100cd05560878021020d02be087810701a60a8406280af04f2056440480f10e79053664e83bf0ea60ba44d48b6f07a1043e00b88b30125041e049810f032e005c08b80c5020e2074004800f11aa17a432b8326801b008c00688aa821f005c22e40c584760d1a00bc017047608240be810d02b20d0a00bc0170c6e127c1544017847617a404982091332031400b8657155a097413b856d00421d3c085826b0a0e13040c5824303860f4460e8b6a802f)) (q (ReplayFast.packedGroup 6 0x26c404a87230e5a1ca437586ad12f601aa0c9c59114f501ae068800d0712000c4a487e511f20e5c19b804302660b346a88409115207dc087877106620ed403581c7020906460808191000624aa0c8c003001e0b1c4a48003119208d402185c1031e2a6c39686dd01d60874014418f830205e432340e389c213ac065c1810c8d00ee14c845101c62f32004c009031e21da004c00f11aa17a401d81950012032c4688d09010d032e46885d51076065c26180170bd200ec0ca8009010e11a432b850702aa1dfc4de81cf16d6070c065418f8076065400f87f9066e0024043804180ea17a201dc197008220ec01d836f10ed010601d88770c1a0dfc00788d5007621dc00480e511a217ac2ea403b801e00ec0cb8017001223542ea829b0082038422b88d080832e6c01d8197002e00241a38499068a003c46a804113e62e8c0ff883b19d6160c264805509ae0fb43ad87110822100c6128570808300bc11680410ed905361a38245068900ee01d85e8826b16e433f875b0e220fb42bd84c9080a17ac0a68135082100ee01d8017181600242dc867f0ea6261455988d0829b16e40a6418d8c1a0a520b6c16d03dd04460b6811080fb05b403e401b831e006a0c5c18d003506260ea801a81f703ec00d41098212006a0c3c1e30035060e0ef801a83030e7400d417f872a006a077c0ef003503d607a801a81fb03f400d407980f2006a0bec4f9003505e627e801a820b0e240824035871200d20b5c62f07e900fe30b803e82cf18a40d240578712015a049c003012505663118c06815b003c056411b8c520622063c11b018d055e26286fa8247000c09141558b0608c209ec6290279054e318899a829f188c60f414d89761a620a4c36f00cd051e0018b0882871e2c0ca414180062c1a09cc017051504de0f68194807b000c01e413183b61112097c7e500061f82096c80f00062032095c8f9000623d2078c0e701ae126a06cc17f056a057c078406b8302060c035840c802300441ab408f89d613141b780eb07220bdc10886270c1a0cac00c86d30db61b6437589a9172226f4365871b01b20b2c22a846f011e16cc0e840a7814e33e2092c08b08a21994149833516e904860c8801a812704040908092824713ac00d8121873a35dc584410f9a7e000c08741198086236202cc05903ce0c5a02cc059062d03e607c810d0e9d017609586db0db226344bd805d0a91030614882930935010e2f48003098e000c0218573160e030418e860b08e62322060c00300862144060810f8b0a2522060c003018102be1f682a70b7a01cc08280e9009619b2021c003160e232426780831a02030413a837d072e006c4a48c550202087419580af03d604dc25b83a5125603ac02140af81060e5c080807100060dbc09480af19bd042e29985b50a85041e0f08148820b0ddc635828f043d040608e888c81ff214406fc00300cd036e085801a804f009c42280db01be308c425834701a20d1410280170006019c22b884681e30bf422840df81be003c00b80db045a00bc1a340df81b60d12013cc550bd2008c41d80db155a1fbc245800300ce005c013801b108e003c31b8087039a12dc2838657038620dc1378cba81b70e5c352883a81970e8c00d409581a203f454c801a81270e5c00681410549017630d853d092d010e1f68625067e127436d861b131a307a00fc5e90006008c00f804311b2014c02e811c80ef008c00188d900bb095400d81df000602241ce823700ba0f4c1eb82d9013208a4058863f031e0644065865e80a7000c021801f008a1be2021c5e9003e010c04986f90a76008c0998053023a175400b8197072e18dc31a8c55096e15cc03b81390b72195c1f68d4917a632f44234077872e0d1c4f78101028a2e4c1164053808617a400f8093012a036c10b848b0df236443118c5500a6006c075822300c71b7400c4053812a17a400f80430126036c37c8d4918aa045400e83ed0c6a15cc2458d910baa183432b81df04c20f4c09683a900ee014c031815301a205dc1b0889e81b7122c37c8d910baa183432b86230a76000c423846907da12042838c7109c23154064825d018b07e45144095866e055c31b40938df217a4021801f00d3195c31180230266024c08e8017032e0e5c2dc80690299024e2e985310c52188c01180950f361e7c3ce89f50e1e339c04984811ac61ae2049c8d1003a045444f82e7108e0a1c11c809307ad02562e9813b0fa2195c2e986290c9e0ea4326850b012a04ec0118623018a16c42db85b918aa0cac1da80db042e02043a98757166e1de4177854a81b7061c1438846818b19fc3ab8779185102ee2e9833c808718dc1ba85e90006007c05d80c5033a195c00b84b7072e003c49884690902010c28385d51096353c17b8c5501b61d143ba8c6318ba17f206dc5070c56195c19b8247135212c465d8a39023228d409c40c58176007c2f480230006047406282550036000c57e8236818b0314134801f023a189c31b8d5501760dd400185e90cae003c498850718aa032400e8115114614541ff84e10c8e07e46ce40c98656141c313848b157e0e14082801b03be0e741eb83d301320ea416c8651006e0ffc05884e102d5031631b837500060314498884b00861752062c3750bd2000c03384f1181a29ba05dc5e90046123a059c6570da61b6c4d489bd041d) (ReplayFast.packedGroup 6 0x55c3a9875b0ec21c2c375815300f604fc02b85d9015d00fe00085e9004603a41e1402d8b5201ca000c1010002037c00f804a800304040168005043a1894306812f025617a401183c312a6010c012853118aa0cac02685790f6a24dc28384050136093424380470b6a018c000829104961a4c01f406381e20632023c005043a189445c804700c61d72023c0d701ce0cac2f48391000a087445c87530eba1bac10386cd01b2199417a828f008e0ee4045404d98aa17a408983b500460f0c4a98101065600140128531008600b41c8821d0c4a1834097812b0aee00ec0c880e7009a16f42da80730dde1ae449b840504a20f7a026c5e9000a14c402689930ea61d5c375837900e605d41f5806c805b024c13485e900460f0c0c0802d014601dc02d8003026e262431a809d0c8e09042cf84450cea04242b1405b80b6254a03bc0f70126040402580770bd103de01680a30bd2008c1e18181012609a40808953059a04a2016c02d0127037c2f480230786019c07f831d00720604049807e81eb0a1401340ef815208e404940e982fe03f41a34027804e2142053c01f12a501ee1f684eb0a6219fc0ac87530eba1d6c3ab8483090a1bac366898d153203a403680c106f60ddc06c817302be01ec10682b1014e0492036c06d08c210da06cc2b302e60dea065c0fb01de1dea063c6910e0a12840fe40a39152000c453401b82f60484051801a817f010c0bd80830a4e1cbc120408f81a6030a032c0170272203a01ec21d0855002600488da806f02a4032400583ba001405f8809011e252401e80370081001605f8809011e001401b888706c6228c32081a0811f00dc443884b017e0dbc404408382f6032a002c037110e001449285e91292000c00f894710120dbc42585d51a32021a002cd9d011e17a44a488bd114600dc443818f070e0cac31380eb084a183447687d9000618dc31a8947096e15cc0028083003e0454404893109020dbc2f085d3080a05ac06386d30e460cfc5eb820b0436139c24d826504b5001645186350ae6000c4a3803700ea2024002801c811f252401b888706c6007c40440058006251c32b83c7006e221c47687d9000a023c425409f83d6054407b40538502084c0294037806e252203ec17d00f20482032c2810312061c04f822e80a70f441e98253047900de00189470d4a235400b839700ca014c01b82f710960d1403e8999164900de35288d5072e03d40ec8037133201f439e810d11f900de07a85d500a6202401b806501b2000c4a381170bd218d42e98573136d03d602980370d4a23541cb8017006a1a9446a8931000600dc02980f50b5e212c404806501b2251c2f489b106d2141c6ce88a30afa19d40ed40f5872e005c32389b1083600d201bc03702f2367201bc6a511aa0e5c1a289b101ea01f442580db01fa202406c8d370312061c01b836911460eec008406581b21a9446a8397002e007c082810b00c201bc0bd863500ca09fc1a2410b8d4a23544988017072e041408b801f10120364001894702160ea401a85d50342228c61f899f0f3a2c542f4410b802e0e5c082801f078200d206cc6a511aa0e5c00b810b021e007c08886471362367421e8449023600d422580d8823701bc07a8527035e006a06cc10f0d4a23541cb81111b3a10941a282051362034432385af0c6a08fc2f489310216045c00f8809097a000c4a3801711da1f6401a83890baa068413f85d30236228c1eb850d023e30fc0db823d05fe1ce44cf82c50d4e1b24379816500ae0362088c1fb021f000c0f8894682171a9446a83970006251c00b81f1020b000c0f08305015902fe00f894880fb08cc112873c805708640e4802b00f902d64a98581129101ae1da810480c301bc0bf83d6804b00942f4405998aa0e14080404b86de04b201ac34513620a740178110805b0d84080402580d60094003c101072e001a012c00f00d6000c2f38949005a15cc087885100c2000c483800718aa0ed418e832b022a08740c0837d0c4a1f9447c860d0086050446481930c0a109421c85cd0956034419f86d30db21bac4d4813f18d6015c012865505260a3c0b08163081a2c0c23a80b4805b01ac0038c550656003c0018949022a08741be8625066e122c2f3803511520184134836f03a6203c02c833f0da61bac016804b086a097c4b085fa805b000c245802d086a05143404059800601ac0078949006a22a400385e700c20dbc40780d1009600b6007800302822324321831708ee12ac19081e70c1600b430380bf0aca052c1ad404b801e016441c4035800e31541958115043a06041be862500061f9447c860d008600ec19f836101ae039c4288591063a24dc1da837d00061f9447c80430bce141c25f804b0e8a00d4376879b0caa17343208604806b0ed4635803502de05d4235851c80970ed437589a9027e009432a8293051e065201dc3b50da61b6c36c86eb12f604fc635802502160a3c0b0815f02c611d42a285bd0546070401d804b03550656330851080bb0ca418e8043000624ac26283ed036a038c0c0805d012607d202ec1b5043a16bc02e819186521a7c19f40e3843a03ac54c8391132d025608083970811024e0c183d680d7000c0c888c9022e0e5c19b8003001e0b1c02185e7084a170439780e3031e31540c9809310a222a40358369025901ae00189490086))) (q (q (ReplayFast.packedGroup 6 0x662f486a50012000414380b9034e005c00c816d01220f1403a82028033000405c82870752045400285750a6217a432b80170472061c0e28b150f3627d4144807900ea239a008c001000e203c089836301ea0402003c001027204043068a230bd21a9400480051b22001c07f87ab108a195c1f6801d18aa0db441b8847076a12042838cbb005e119c3cd84e312ee1adc0768176800f001c00885d51255004600385d5000a0fb40038d91000204e408085e90d4a002447c802500ce02d432b8469002213ac54d87290e4e1b3c38d8749081e11bc5488c5b0a46146c1ee8199018d004623485e90cae1a940048025016a000408a800507da08e40c183cf075224dc26a8a3900221e840248c168023060c0ad80cb04ae0962003c5e9000e24ac4ae80de800f001c06f85e900d20012003c00507da15dc29886a50012000411c813914460404089800700ce167407780eb09d62a6c5ed8729009225ec3dd400780021a940048115047204e45118101000a017413a82b701de0a1c05c81e7038a00aa000c019000217a40118009000e09a4008801b0201009e00f836f0405006e00f8637060a006c1cb803480230004003801906de00a2000c027005a001400380010bd2195c23481550f021b1c3ba89a90032008c004801f0b060bdc10a82690bce0e5c67480330042015413982490ae2173402580110276227a019c14d0ce100b60138019003e00042f4807503e5009e2f480070032008c004801f06d20082003c019005a021c00280010032001c01385e90046002401685d50aea14c400f80710b72013408b83ed0cfe132409a87530eb61f4447286eb131a006c1cb803301c203740d0814f0926227c62a848509de00fa016c007004e00642ea85e9004600240038027005a0004684839703b2266407c8652805b001c08b85e90002195c0038027003211a42ea8005000216e405d85e8800f006400380870bd20064000801f0202001423482f90baa01d43f740078202001c00c8001000a006c00f807118ee00b42ea8845007a0baa016c0050002025c62a4029803e01c200dc5e90046002400085e700de060404180290481001e08080070bd2008c0048019000a000423482f918aa195c30685e70baa21143f780c9108d006600d85e90046002400085e7003200b40f0803b072e191c0568241016e0e94098880f06d222a40b489ee807717a40118009003600b40f0801904d204045c3807103d60e94292836111520614289402d8002006417b801b0bce02d42f48023001200142dc865708d217f43c0866f0076040401688a913de26c44d980db051a203c06781ff00aa070c3e9402d8bd2008c004803b0202001400085e7016a006410a85b908d20bdc32b85fd0eee27d42a283f107d61dd44d486eb0fca23e458280e9005a315201dc005000216e423485e7016a006417b85e90cae17f43bb89f50eea09a42d182150c4a354c400861b126e141c25f85ce8033006c00087e511f217a40118009000a16e40898039008a040400c8625043a00ec03f81e100460024194848b014a179c0f583a509e6149462a850100820cfc068839e80830ed431686d30db21bac4d486cb00ae145432a85ef056900ee0c0806f01062324014c72f0085006600d848b02020294003802918aa001400085e902260ca410e86250cae179c05a87e511f200ec00c83b501ce035c49b8a39005e1e8c27284ed0de600fa017c6571472273c5484029803602742f48023001206044078183015606e4090401b925617a401180090002179c027804104d2168c00d8101072e00a44548345068e004414e802f009616ac3bd4029800200142f48d4904d2008c00485e7069a011a00dc001000a24ac02084d70eba1b742f48d49042a0b1c1b78071003603ac014401b800a00042f48d49004600240f5818106c222a41e983d7011a02f4058801a8083001449583ed0002179c05a87e511f217a401180090b722144089806100b20cdc0208397012a0f0426483a917a6315437783310712015c1bb829300c601ac0df82fd00a211b433d406389de118c21b40598bd2008c004803902260b1c4958001000a040410e837106521d4c3ae86eb0dba01fc0f58c5500b20ed419f837901a203ac0ae818102f6062a030c92b0bd2008c0048001000a195c030833700820c9c04a40619256131400084690bd2195c089804f000a0fb416385e7016a008c00485b90202001c10e83710652203c6ae875b01c6060c2e68711081e1054201804909aa21440ad80cb04ae15c2027c005125600042f485b90cfe1d4c4c28ab3126d01360028623022e288a023c0471609012e00085e716f1011e1cb809e808b0e5c06140438892006a020c17f004e27cc52489b0800f0104000c0070bd2008c08c8001072e010c4a98089003e041401a800700860224000839700de018404c8513017d00b61c48331076a04fc0168528807f0e24060813e800f00fc09680070bd2008c1e1800101120cdc0228397009e033405189b1029a19d40814007807e17a401183c300020cdc1cb8007008e012c13480348097008c1e18397008e000c07f8039063a340c1e881a7078a02440b64047828e000c6d0403f814e00fc0018133025e04ac2f480230786000419b8005072e0254012805b042a0b3429886290af2048c62a80a307120cc41da84c50102) (ReplayFast.packedGroup 5 0x400c81150012016c2e980110cae1f94002801f0af200a408082170c4a006c62a8387065624dc2838bef02ce1e8c3cd879f0dba27d4387833f11722e1409e80e70b6e0f7a011c00d003e00042f48019005204040138005000217a400c800d0052040400f821704d21894306801b001200443f28c55070e0cac08a805b004a24dc32b8507097e008c19f802d0f4226f45f18a90805b24dc2f4801117de17340424023802212fc00d80b30bd1007e01c80df003e00862f4801100560fe200fc0390baa00ac514400d80120044000800d1256001c44e801706c20472006c00d0bd200640008b49004500360108101001a007c015836311cd00ae2f48019000207e427b825c801b00342f480190012004400081150eaa016a006c0210bd20044015800d00ea028a015c02102020d8401081010056007c1b185d50fdd00ae2f480210202006c62a83b5070e0ca400c80090022000408a805b0cae24dc2838cbb0f461e8437989bd06f200bc25f817116d500862f480190002005c03280f3011d006e2f4801b0031004e00983d88037000400885e90042006c015802900e900ae000801b013a09d401540218042006c00080a9030602ac00f807d1191006e00480010036050a006c8a9003e1fd2004c001001a000c00b811d0012007c0a4812c80572bfc0c78b9e801300040068017023a002407580110916001c00282170061002600086a5001200dc008848b000e00040068017023a0dbc008848b000e00142c18001001a005c08e82170c1a188c01583db07c210a4694402b805617a4000848b0d4a002400680a90022195c00b811d000e00143fa87b703060f4c44f83a9024e017a015c001001a005c08e848b00220d84003400d8022122c00382690bd20004015802d0cae0032016c02b0022122c0038269000200b4006c953001a2e1a016c02b002200b41938004805b00ac008848b000e09a400086a500122e1c4f789b1035a2922015c00100ca040401580eb002213ac245800714a2001431180a118a900ae00080650202004424580070d4a002401b8d5880230004008802b020e050a015c6a500120004002802b002e00b4038803500660474038836f01be03942ea85eb191d00d600b8cdb00670454029402d803e00ae3528009000200cc016812900560352019c6a5001200040f58139020206cc05c844e805b040400b80d3037609c2015c115034100a6069801705520a8414640239756097200cc023001100462f480230002002408a808703c209c2003c0070bd21a940048001000a004407f88450fde195c19380c5031e28a2008c0110baa004406f804d000e006200dc1790cd1)) (q (ReplayFast.packedGroup 1 0x4470802b002a002c0094001801a0024001892b0bd200640008017023a0044003801d06de200a001c023000a000c0158021173d0016011800d0bd2) (ReplayFast.packedGroup 0 0xf0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h60 h100 h107 h125 h126 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3950,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z843 65),(R Z1761 u100 100),Z2904⟩,⟨⟨(R Z298 u69 69),Z4025,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1012,(R u57 Z2067 57),Z3352⟩,⟨⟨Z480,Z4114,Z480,Z480⟩,Z1200,Z2382,Z3619⟩,⟨Z675,Z1502,(R u36 Z2659 36),Z3832⟩⟩,⟨⟨⟨Z61,Z3970,Z61,Z61⟩,Z884,(R u101 Z1890 101),(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z334,Z4043,Z334,Z334⟩,Z1077,Z2158,Z3427⟩,⟨⟨Z509,(R Z4132 u107 107),Z509,Z509⟩,Z1228,Z2460,Z3691⟩,⟨Z728,(R u126 Z1544 126),(R Z2698 u100 100),Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3988,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z912,(R u101 Z1937 101),(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨Z387,(R Z4061 u93 93),Z387,Z387⟩,Z1126,Z2230,Z3505⟩,⟨⟨Z573,(R Z4150 u60 60),Z573,Z573⟩,Z1331,Z2562,Z3753⟩,⟨Z770,(R (R Z1602 u93 93) u127 127),(R u126 Z2793 126),Z3910⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4007,(R Z189 u100 100),(R Z189 u100 100)⟩,Z961,(R u36 Z2022 36),Z3319⟩,⟨⟨Z453,Z4085,Z453,Z453⟩,(R u71 Z1172 71),Z2329,Z3578⟩,⟨Z605,(R u28 Z1396 28),Z2619,Z3786⟩,⟨Z797,(R u37 (R u1 Z1678 1) 37),Z2839,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3954,(R u65 Z22 65),(R u65 Z22 65)⟩,Z868,(R (R Z1813 u100 100) u107 107),(R Z2910 u128 128)⟩,⟨⟨(R u7 Z316 7),Z4029,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1021 u92 92),(R u57 Z2080 57),Z3382⟩,⟨⟨Z484,Z4118,Z484,Z484⟩,Z1210,Z2389,Z3652⟩,⟨Z697,Z1508,Z2674,Z3839⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3974,(R u65 Z66 65),(R u65 Z66 65)⟩,Z895,(R u37 Z1907 37),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z341 7),(R Z4047 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1086,(R (R Z2167 u105 105) u122 122),Z3454⟩,⟨⟨Z522,Z4136,Z522,Z522⟩,(R u57 Z1239 57),(R Z2484 u128 128),Z3712⟩,⟨(R u71 Z740 71),Z1553,(R u37 Z2716 37),Z3898⟩⟩,⟨⟨⟨Z141,Z3992,Z141,Z141⟩,Z917,(R u101 Z1941 101),Z3219⟩,⟨⟨(R u65 Z415 65),Z4066,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1139 7),(R u36 Z2238 36),Z3527⟩,⟨⟨Z579,(R Z4155 u60 60),Z579,Z579⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2566,Z3760⟩,⟨Z774,Z1630,(R u126 Z2799 126),Z3919⟩⟩,⟨⟨⟨Z262,Z4011,Z262,Z262⟩,Z970,(R u36 Z2028 36),Z3327⟩,⟨⟨Z458,Z4089,Z458,Z458⟩,Z1182,Z2340,Z3586⟩,⟨Z626,(R u28 Z1402 28),(R (R Z2642 u113 113) u123 123),Z3792⟩,⟨Z802,(R u36 Z1723 36),Z2861,(R Z3937 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3959 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z875,(R u36 Z1842 36),(R u57 Z2917 57)⟩,⟨⟨(R u71 Z321 71),(R Z4034 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1028,Z2138,Z3390⟩,⟨⟨Z488,Z4122,Z488,Z488⟩,Z1219,Z2404,Z3658⟩,⟨Z704,Z1517,Z2680,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3979 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,Z903,(R u37 Z1911 37),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z363 71),(R Z4052 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1100,Z2193,Z3469⟩,⟨⟨(R Z545 u107 107),(R Z4141 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u57 Z1248 57),(R u57 Z2490 57),Z3718⟩,⟨(R u71 Z748 71),Z1562,Z2754,Z3902⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3996 u60 60),(R u36 Z159 36),(R u36 Z159 36)⟩,Z932,(R u37 (R u7 Z1971 7) 37),(R Z3234 u61 61)⟩,⟨⟨Z440,(R Z4071 u107 107),Z440,Z440⟩,(R u7 Z1149 7),Z2265,Z3548⟩,⟨⟨Z587,(R Z4161 u127 127),Z587,Z587⟩,Z1367,(R (R Z2588 u113 113) u122 122),Z3764⟩,⟨Z779,(R (R Z1654 u92 92) u128 128),Z2808,(R Z3923 u107 107)⟩⟩,⟨⟨⟨Z284,(R Z4016 u127 127),Z284,Z284⟩,(R u28 Z984 28),Z2035,Z3333⟩,⟨⟨Z469,Z4093,Z469,Z469⟩,Z1191,(R u126 Z2367 126),Z3594⟩,⟨Z656,(R u28 Z1411 28),(R (R Z2646 u113 113) u123 123),Z3820⟩,⟨Z807,(R u36 Z1728 36),Z2873,Z3941⟩⟩⟩,⟨⟨⟨⟨Z35,Z3963,Z35,Z35⟩,Z880,(R u37 Z1879 37),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z330 71),Z4039,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),Z2142,Z3403⟩,⟨⟨Z493,(R Z4126 u60 60),Z493,Z493⟩,Z1223,Z2439,Z3665⟩,⟨(R u7 Z714 7),Z1540,Z2688,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3983 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z907,(R u101 Z1932 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z368 71),(R (R Z4057 u93 93) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1119,Z2224,Z3483⟩,⟨⟨(R u28 Z552 28),(R (R Z4146 u107 107) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,(R u28 Z1290 28),(R u57 Z2503 57),Z3724⟩,⟨Z761,Z1569,Z2766,Z3906⟩⟩,⟨⟨⟨Z178,(R Z4001 u93 93),Z178,Z178⟩,Z948,(R u101 (R u71 Z1997 71) 101),Z3273⟩,⟨⟨Z447,Z4075,Z447,Z447⟩,(R u71 Z1163 71),(R (R Z2273 u100 100) u107 107),Z3568⟩,⟨(R Z597 u92 92),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2594,Z3780⟩,⟨Z791,Z1659,Z2817,Z3927⟩⟩,⟨⟨⟨Z293,Z4020,Z293,Z293⟩,Z1000,Z2057,Z3337⟩,⟨⟨Z476,(R Z4097 u60 60),Z476,Z476⟩,Z1196,Z2373,Z3615⟩,⟨Z665,(R Z1470 u61 61),Z2651,Z3828⟩,⟨(R u1 Z814 1),Z1757,Z2882,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3951,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z859 u89 89) u113 113),Z1765,(R Z2906 u128 128)⟩,⟨⟨(R u7 Z306 7),(R Z4026 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1017 u92 92),(R u57 Z2070 57),Z3353⟩,⟨⟨Z481,Z4115,Z481,Z481⟩,Z1201,Z2383,Z3620⟩,⟨Z678,Z1503,Z2660,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3971,(R u65 Z63 65),(R u65 Z63 65)⟩,Z891,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u57 Z2954 57)⟩,⟨⟨(R u7 Z338 7),Z4044,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1080,(R (R Z2164 u105 105) u122 122),Z3439⟩,⟨⟨Z512,Z4133,Z512,Z512⟩,Z1229,Z2461,Z3707⟩,⟨(R u71 Z733 71),(R u126 Z1545 126),(R Z2699 u100 100),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3989,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z913,(R u101 Z1938 101),(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z4062 u60 60) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1128,(R u36 Z2232 36),Z3508⟩,⟨⟨Z574,(R Z4152 u127 127),Z574,Z574⟩,(R (R Z1335 u89 89) u92 92),Z2563,Z3756⟩,⟨Z771,(R (R Z1603 u93 93) u127 127),(R u126 Z2794 126),Z3913⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4008,(R Z190 u100 100),(R Z190 u100 100)⟩,Z964,(R u36 Z2023 36),Z3320⟩,⟨⟨Z455,Z4086,Z455,Z455⟩,(R u71 Z1174 71),Z2330,Z3581⟩,⟨Z609,(R u28 Z1397 28),Z2620,Z3787⟩,⟨Z798,(R u101 (R u65 Z1692 65) 101),(R (R Z2856 u117 117) u127 127),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R u65 Z23 65),(R u65 Z23 65)⟩,Z869,(R u36 Z1819 36),(R Z2911 u128 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4030,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1022 u92 92),Z2117,Z3384⟩,⟨⟨Z485,Z4119,Z485,Z485⟩,Z1213,Z2392,Z3653⟩,⟨Z699,Z1511,Z2675,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3975,(R u65 Z67 65),(R u65 Z67 65)⟩,Z899,(R u37 Z1908 37),(R u57 Z3011 57)⟩,⟨⟨Z360,(R Z4049 u127 127),Z360,Z360⟩,Z1089,(R (R Z2168 u105 105) u122 122),Z3456⟩,⟨⟨Z525,(R Z4137 u60 60),Z525,Z525⟩,(R u57 Z1242 57),(R Z2485 u128 128),Z3713⟩,⟨(R u71 Z742 71),Z1554,(R u37 Z2719 37),Z3899⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3993,(R u36 Z154 36),(R u36 Z154 36)⟩,Z921,Z1957,Z3221⟩,⟨⟨(R u65 Z418 65),Z4068,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1145 7),(R u36 Z2241 36),Z3531⟩,⟨⟨Z581,(R Z4157 u127 127),Z581,Z581⟩,(R (R Z1339 u89 89) u122 122),Z2567,Z3761⟩,⟨Z776,Z1634,(R Z2802 u117 117),Z3920⟩⟩,⟨⟨⟨Z264,Z4012,Z264,Z264⟩,Z973,(R u36 Z2029 36),Z3328⟩,⟨⟨Z459,Z4090,Z459,Z459⟩,Z1184,Z2342,Z3589⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u28 Z1405 28),(R Z2643 u113 113),Z3803⟩,⟨Z803,(R u36 Z1724 36),Z2862,(R Z3938 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3960,(R u65 Z32 65),(R u65 Z32 65)⟩,Z876,(R u36 Z1843 36),(R u57 Z2918 57)⟩,⟨⟨(R u71 Z322 71),Z4035,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1032,Z2139,Z3394⟩,⟨⟨Z489,Z4123,Z489,Z489⟩,Z1220,(R (R (R Z2434 u107 107) u109 109) u127 127),Z3660⟩,⟨Z705,Z1537,Z2682,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3980,(R u65 Z71 65),(R u65 Z71 65)⟩,Z904,(R u37 Z1912 37),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z365 71),(R Z4054 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1101,Z2194,Z3472⟩,⟨⟨Z546,(R Z4142 u107 107),Z546,Z546⟩,(R u57 Z1253 57),(R u57 Z2493 57),Z3719⟩,⟨(R u71 Z749 71),Z1563,Z2757,Z3903⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z3998 u127 127),(R u36 Z160 36),(R u36 Z160 36)⟩,Z938,(R u37 (R u7 Z1973 7) 37),(R Z3235 u61 61)⟩,⟨⟨Z441,Z4072,Z441,Z441⟩,Z1151,Z2268,Z3563⟩,⟨⟨(R Z593 u92 92),(R Z4162 u60 60),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1384,(R (R Z2589 u113 113) u122 122),Z3775⟩,⟨Z785,(R (R Z1655 u92 92) u128 128),Z2811,(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z288,Z4017,Z288,Z288⟩,Z993,Z2051,Z3334⟩,⟨⟨Z470,Z4094,Z470,Z470⟩,Z1193,(R u126 Z2369 126),Z3596⟩,⟨Z657,(R (R u28 Z1418 28) u60 60),Z2647,Z3823⟩,⟨Z808,Z1732,Z2879,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3964 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,Z881,(R u37 Z1880 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z331 71),Z4040,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1074 u69 69) u93 93) u117 117),Z2143,Z3410⟩,⟨⟨Z497,(R Z4127 u60 60),Z497,Z497⟩,Z1225,Z2456,Z3668⟩,⟨(R u7 Z716 7),(R u126 Z1541 126),Z2691,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3984,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z908,(R u101 Z1933 101),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R u71 Z369 71),(R Z4058 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1120,(R u36 Z2225 36),Z3486⟩,⟨⟨(R u28 Z554 28),Z4147,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u28 Z1291 28),Z2541,Z3733⟩,⟨Z762,Z1584,Z2769,(R Z3907 u93 93)⟩⟩,⟨⟨⟨Z179,Z4002,Z179,Z179⟩,Z950,(R u101 (R u71 Z1999 71) 101),Z3274⟩,⟨⟨Z450,(R Z4076 u60 60),Z450,Z450⟩,(R u71 Z1165 71),(R (R Z2274 u100 100) u107 107),Z3569⟩,⟨(R Z598 u92 92),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2615,Z3782⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),Z2819,Z3928⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4021,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1002,(R Z2058 u100 100),Z3338⟩,⟨⟨Z477,(R Z4098 u60 60),Z477,Z477⟩,Z1197,(R u126 Z2374 126),Z3616⟩,⟨Z667,(R Z1472 u61 61),(R u36 Z2653 36),Z3829⟩,⟨(R u1 Z830 1),Z1758,Z2884,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3952 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,(R u36 Z1773 36),(R Z2907 u128 128)⟩,⟨⟨(R u7 Z314 7),Z4027,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1018 u92 92),(R u57 Z2074 57),Z3357⟩,⟨⟨Z482,(R Z4116 u107 107),Z482,Z482⟩,Z1203,Z2385,Z3645⟩,⟨Z691,Z1505,(R u36 Z2663 36),Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3972 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,Z892,Z1905,(R u57 Z2955 57)⟩,⟨⟨(R u7 Z339 7),Z4045,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1082,(R Z2165 u105 105),Z3443⟩,⟨⟨Z514,Z4134,Z514,Z514⟩,Z1231,Z2479,Z3708⟩,⟨(R u71 Z736 71),(R u126 Z1546 126),(R u37 Z2703 37),Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3990,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z915,(R u101 Z1939 101),(R u126 Z3204 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z4064 u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1129,(R u36 Z2234 36),Z3509⟩,⟨⟨Z576,Z4153,Z576,Z576⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2564,Z3758⟩,⟨Z772,(R (R Z1605 u93 93) u127 127),(R u126 Z2796 126),Z3914⟩⟩,⟨⟨⟨Z247,(R Z4009 u107 107),Z247,Z247⟩,Z966,(R u36 Z2024 36),Z3321⟩,⟨⟨Z456,(R Z4087 u107 107),Z456,Z456⟩,(R u71 Z1175 71),Z2333,Z3582⟩,⟨Z618,(R u28 Z1399 28),Z2627,Z3789⟩,⟨Z800,(R u101 (R u65 Z1698 65) 101),(R (R Z2858 u117 117) u127 127),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,Z871,(R u36 Z1825 36),(R u57 Z2914 57)⟩,⟨⟨(R u71 Z319 71),(R Z4031 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1023,Z2126,Z3385⟩,⟨⟨Z486,Z4120,Z486,Z486⟩,Z1215,Z2394,Z3654⟩,⟨Z701,Z1512,Z2677,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3976,(R u65 Z68 65),(R u65 Z68 65)⟩,Z901,(R u37 Z1909 37),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z361 71),(R Z4050 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1095,Z2188,Z3458⟩,⟨⟨Z531,(R Z4139 u127 127),Z531,Z531⟩,(R u57 Z1244 57),(R Z2486 u128 128),Z3715⟩,⟨(R u71 Z745 71),Z1557,(R Z2722 u61 61),Z3900⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3994,(R u36 Z156 36),(R u36 Z156 36)⟩,Z924,Z1958,(R Z3232 u61 61)⟩,⟨⟨(R u65 Z424 65),Z4069,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1146 7),Z2261,Z3534⟩,⟨⟨Z583,Z4158,Z583,Z583⟩,Z1341,Z2580,Z3762⟩,⟨Z777,Z1635,Z2806,Z3921⟩⟩,⟨⟨⟨Z267,Z4013,Z267,Z267⟩,(R u28 Z978 28),(R u36 Z2030 36),Z3330⟩,⟨⟨Z460,Z4091,Z460,Z460⟩,Z1186,Z2344,Z3591⟩,⟨Z652,(R u28 Z1406 28),(R (R Z2644 u113 113) u123 123),Z3805⟩,⟨Z804,(R u36 Z1726 36),Z2863,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3961,(R u65 Z33 65),(R u65 Z33 65)⟩,Z877,(R u36 Z1844 36),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z327 71),Z4036,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1038,Z2140,Z3397⟩,⟨⟨Z491,Z4124,Z491,Z491⟩,Z1221,Z2435,Z3661⟩,⟨(R u7 Z707 7),Z1538,Z2684,Z3875⟩⟩,⟨⟨⟨Z87,Z3981,Z87,Z87⟩,Z905,(R u37 Z1913 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z366 71),(R Z4055 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1102,Z2195,Z3477⟩,⟨⟨Z548,(R Z4143 u107 107),Z548,Z548⟩,(R u57 Z1254 57),(R u57 Z2497 57),Z3721⟩,⟨(R u71 Z751 71),Z1566,Z2760,Z3904⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3999,(R u36 Z161 36),(R u36 Z161 36)⟩,Z945,(R u37 (R u7 Z1974 7) 37),(R Z3237 u61 61)⟩,⟨⟨Z444,Z4073,Z444,Z444⟩,(R u71 Z1158 71),(R (R Z2270 u100 100) u107 107),Z3564⟩,⟨⟨(R Z595 u92 92),(R Z4164 u127 127),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1388 u89 89) u92 92),(R (R Z2591 u113 113) u122 122),Z3776⟩,⟨Z787,(R (R Z1657 u92 92) u128 128),Z2813,Z3925⟩⟩,⟨⟨⟨Z289,(R Z4018 u93 93),Z289,Z289⟩,Z997,Z2052,Z3335⟩,⟨⟨Z472,Z4095,Z472,Z472⟩,Z1194,(R u126 Z2371 126),Z3613⟩,⟨Z659,(R (R u28 Z1419 28) u60 60),Z2648,Z3826⟩,⟨Z810,Z1755,Z2880,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3965,(R u1 Z43 1),(R u1 Z43 1)⟩,Z882,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z332 71),Z4041,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2154,Z3424⟩,⟨⟨Z500,(R Z4130 u127 127),Z500,Z500⟩,Z1226,Z2457,Z3670⟩,⟨(R u7 Z720 7),(R u126 Z1542 126),(R Z2694 u100 100),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3985,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z910,(R u101 Z1934 101),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z370 71),(R Z4059 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1123,Z2227,Z3500⟩,⟨⟨(R u28 Z563 28),Z4148,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u28 Z1302 28),Z2544,Z3735⟩,⟨Z765,Z1585,Z2772,(R Z3908 u93 93)⟩⟩,⟨⟨⟨Z181,Z4004,Z181,Z181⟩,Z952,(R u101 (R u71 Z2000 71) 101),Z3284⟩,⟨⟨Z451,(R Z4078 u127 127),Z451,Z451⟩,(R u71 Z1169 71),(R u37 Z2278 37),Z3570⟩,⟨Z599,(R (R Z1392 u92 92) u123 123),Z2616,Z3783⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),Z2824,Z3929⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4023,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1006,(R Z2059 u100 100),Z3339⟩,⟨⟨Z478,(R Z4101 u127 127),Z478,Z478⟩,Z1198,(R u126 Z2375 126),Z3617⟩,⟨Z670,Z1500,Z2654,Z3830⟩,⟨Z833,(R Z1759 u100 100),Z2885,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3953,(R u65 Z21 65),(R u65 Z21 65)⟩,Z865,Z1791,(R Z2909 u128 128)⟩,⟨⟨(R u7 Z315 7),Z4028,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1020 u92 92),(R u57 Z2076 57),Z3375⟩,⟨⟨Z483,(R Z4117 u107 107),Z483,Z483⟩,Z1209,Z2388,Z3651⟩,⟨Z695,Z1506,(R u36 Z2666 36),Z3837⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3973,(R u65 Z65 65),(R u65 Z65 65)⟩,Z894,(R u37 Z1906 37),(R u57 Z2956 57)⟩,⟨⟨(R u7 Z340 7),Z4046,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1083,(R (R Z2166 u105 105) u122 122),Z3451⟩,⟨⟨Z520,Z4135,Z520,Z520⟩,Z1232,(R Z2482 u128 128),Z3710⟩,⟨(R u71 Z739 71),(R Z1547 u93 93),(R u37 Z2712 37),Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3991 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z916,(R u101 Z1940 101),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨⟨Z410,Z4065,Z410,Z410⟩,(R u7 Z1135 7),Z2236,Z3515⟩,⟨⟨Z577,Z4154,Z577,Z577⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2565,Z3759⟩,⟨Z773,Z1606,(R u126 Z2797 126),Z3918⟩⟩,⟨⟨⟨Z261,Z4010,Z261,Z261⟩,Z969,Z2025,Z3322⟩,⟨⟨Z457,(R Z4088 u107 107),Z457,Z457⟩,Z1177,Z2336,Z3585⟩,⟨(R Z621 u5 5),(R u28 Z1400 28),(R (R Z2641 u113 113) u123 123),Z3791⟩,⟨Z801,Z1712,Z2859,(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3957 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z873,(R u36 Z1839 36),(R u57 Z2916 57)⟩,⟨⟨(R u71 Z320 71),(R Z4033 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1025,Z2135,Z3386⟩,⟨⟨Z487,Z4121,Z487,Z487⟩,Z1217,Z2401,Z3656⟩,⟨Z702,Z1514,Z2678,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3977 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z902,(R u37 Z1910 37),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z362 71),(R Z4051 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1098,Z2191,Z3463⟩,⟨⟨(R Z541 u107 107),(R Z4140 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,(R u57 Z1245 57),(R Z2487 u128 128),Z3716⟩,⟨(R u71 Z746 71),Z1560,Z2753,Z3901⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3995,(R u36 Z157 36),(R u36 Z157 36)⟩,Z926,(R u37 (R u7 Z1962 7) 37),(R Z3233 u61 61)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4070,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1148 7),Z2262,Z3543⟩,⟨⟨Z585,(R Z4159 u60 60),Z585,Z585⟩,(R u28 Z1349 28),Z2583,Z3763⟩,⟨Z778,(R Z1653 u92 92),Z2807,Z3922⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4014 u60 60),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u28 Z981 28),Z2031,Z3331⟩,⟨⟨Z467,Z4092,Z467,Z467⟩,Z1189,Z2347,Z3593⟩,⟨Z653,(R u28 Z1408 28),(R Z2645 u123 123),Z3809⟩,⟨Z806,(R u36 Z1727 36),Z2868,Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3962,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z879,(R u37 Z1873 37),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z328 71),Z4037,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1041,Z2141,Z3399⟩,⟨⟨Z492,Z4125,Z492,Z492⟩,Z1222,Z2437,Z3663⟩,⟨(R u7 Z710 7),(R u126 Z1539 126),Z2686,Z3880⟩⟩,⟨⟨⟨Z88,Z3982,Z88,Z88⟩,Z906,Z1931,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z367 71),(R Z4056 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1115,Z2223,Z3479⟩,⟨⟨(R u28 Z549 28),(R (R Z4144 u60 60) u107 107),(R u28 Z549 28),(R u28 Z549 28)⟩,Z1288,(R u57 Z2499 57),Z3722⟩,⟨Z758,Z1568,Z2765,Z3905⟩⟩,⟨⟨⟨Z162,Z4000,Z162,Z162⟩,Z947,(R u101 (R u71 Z1988 71) 101),Z3272⟩,⟨⟨Z446,Z4074,Z446,Z446⟩,(R u71 Z1161 71),(R (R Z2271 u100 100) u107 107),Z3566⟩,⟨⟨(R Z596 u92 92),(R (R Z4166 u60 60) u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2592 u113 113) u122 122),Z3778⟩,⟨Z790,(R (R Z1658 u92 92) u128 128),Z2815,Z3926⟩⟩,⟨⟨⟨Z290,Z4019,Z290,Z290⟩,Z999,Z2053,Z3336⟩,⟨⟨Z473,Z4096,Z473,Z473⟩,Z1195,(R u126 Z2372 126),Z3614⟩,⟨Z663,(R Z1469 u61 61),(R u36 Z2650 36),Z3827⟩,⟨Z811,Z1756,Z2881,(R Z3944 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3967,(R u1 Z45 1),(R u1 Z45 1)⟩,Z883,(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4042 u107 107),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1076,Z2156,Z3425⟩,⟨⟨Z503,(R Z4131 u127 127),Z503,Z503⟩,Z1227,Z2458,Z3674⟩,⟨(R u7 Z723 7),Z1543,(R Z2696 u100 100),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3986,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z911,(R u101 Z1936 101),(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨Z386,(R Z4060 u93 93),Z386,Z386⟩,Z1124,(R u36 Z2228 36),Z3503⟩,⟨⟨Z568,Z4149,Z568,Z568⟩,Z1313,Z2560,Z3737⟩,⟨Z769,(R (R Z1601 u93 93) u127 127),(R u126 Z2790 126),Z3909⟩⟩,⟨⟨⟨Z184,Z4006,Z184,Z184⟩,Z958,Z2011,Z3318⟩,⟨⟨Z452,Z4084,Z452,Z452⟩,(R u71 Z1171 71),(R Z2299 u61 61),Z3577⟩,⟨Z602,(R u28 Z1395 28),Z2618,Z3784⟩,⟨Z796,(R u37 (R u1 Z1677 1) 37),Z2829,Z3930⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4024,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1009,(R Z2060 u100 100),Z3341⟩,⟨⟨Z479,(R Z4102 u127 127),Z479,Z479⟩,Z1199,(R Z2377 u109 109),Z3618⟩,⟨Z673,Z1501,(R u36 Z2657 36),Z3831⟩,⟨(R u65 Z840 65),(R Z1760 u100 100),Z2898,Z3949⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
