import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (lf 1351717) (lf 140200551833775) (lf 7449976939)) (node (node (lf 1187975) (lf 13087473688) (lf 1187975) (lf 1187975)) (lf 129205167022243) (lf 876635) (lf 17248952497)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 6376054867) (lf 9445872513900345131228)) (node (node (lf 990879889489084556) (lf 15301640271) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115288703129) (lf 140202833862815) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (lf 12148121765) (lf 141300197744825) (lf 68726792478765)) (node (node (lf 14026940557) (lf 10469531676) (lf 14026940557) (lf 14026940557)) (lf 130303739076749) (lf 14832771277) (lf 2056371)) (node (node (lf 2214797335) (lf 126456320278586) (lf 2214797335) (lf 2214797335)) (lf 33538661720085) (lf 6376104027) (lf 9445881521099197104318)) (node (node (lf 14966579355) (lf 125359358771296) (lf 14966579355) (lf 14966579355)) (lf 1126002723126591642) (lf 1153045214564942032) (lf 3359035))) (node (node (node (lf 1368199) (lf 12885426183) (lf 1368199) (lf 1368199)) (lf 15503515811) (lf 1614019) (lf 139104127590605)) (node (node (lf 12013707411) (lf 13087637548) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 1827023) (lf 16577650871)) (node (node (lf 32437539397651) (lf 13422362691) (lf 32437539397651) (lf 32437539397651)) (lf 11437260579666835849238) (lf 68725987057741) (lf 3162371)) (node (lf 106113677910173) (lf 68723839311917) (lf 1876069) (lf 3162443))) (node (node (node (lf 95118293082253) (lf 15301927012) (lf 95118293082253) (lf 95118293082253)) (lf 12416589961) (lf 1630279) (lf 140203907735783)) (node (node (lf 12147925139) (lf 12080242740) (lf 12147925139) (lf 12147925139)) (lf 16174686383) (lf 1794259) (lf 17114816699)) (node (node (lf 18143888236565) (lf 16913031292) (lf 18143888236565) (lf 18143888236565)) (lf 31339772813337) (lf 139103322218653) (lf 3244303)) (node (lf 8264866511433774596240) (lf 69823216705583) (lf 16040911075) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (lf 29140078338053) (lf 9371810785588483047582) (lf 7449960491)) (node (node (lf 1302663) (lf 117657945423896) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 1794253) (lf 811059)) (node (node (lf 100615985504407) (lf 16107618358) (lf 100615985504407) (lf 100615985504407)) (lf 12282405043) (lf 999917328870719638) (lf 1139548161054703836)) (node (node (lf 2214846487) (lf 1966159) (lf 2214846487) (lf 2214846487)) (lf 94905178124558541550665770) (lf 9371950412022486253726) (lf 3326257))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (lf 15369412773) (lf 141300197630113) (lf 13429720636300764741676)) (node (node (lf 11879587985) (lf 13892812828) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907596) (lf 13758931085) (lf 9224480056518695862450)) (node (node (lf 84122774184073) (lf 12885450816) (lf 84122774184073) (lf 84122774184073)) (lf 11363464594523139899412) (lf 14967087323) (lf 141304359002337)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (lf 35738222026781) (lf 1153045214564843680) (lf 3350935))) (node (node (node (lf 9731907717) (lf 1105987) (lf 9731907717) (lf 9731907717)) (lf 127005338427555) (lf 1613893) (lf 9298240007368016167084)) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 132505178579089) (lf 8389615723)) (node (node (lf 10404369013426501148690) (lf 1695939) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015642841239) (lf 12839492372788972978204) (lf 3252619)) (node (lf 123708011454623) (lf 68723570810909) (lf 1603340847750594596) (lf 3293515))) (node (node (node (lf 112710479093893) (lf 1966215) (lf 112710479093893) (lf 112710479093893)) (lf 32438747504683) (lf 7896134315035445444742) (lf 140203773452463)) (node (node (lf 99516071190661) (lf 125356405981236) (lf 99516071190661) (lf 99516071190661)) (lf 16174686381) (lf 14832787653) (lf 2072701)) (node (node (lf 51131384602653) (lf 13893173320) (lf 51131384602653) (lf 51131384602653)) (lf 35737953542169) (lf 139103053652125) (lf 3326229)) (node (lf 2885984291) (lf 106115691405471) (lf 16175128805) (lf 3539301)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (lf 10773132750418740527108) (lf 35738356162593) (lf 15906726059)) (node (node (lf 1695919) (lf 16107372568) (lf 1695919) (lf 1695919)) (lf 33538393350181) (lf 1794243) (lf 2007267)) (node (node (lf 118209782145171) (lf 12482797626) (lf 118209782145171) (lf 118209782145171)) (lf 12550856883) (lf 9076798001593970114710) (lf 1720444884832075838)) (node (node (lf 6375596055) (lf 17046683727) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 6510321697) (lf 3473717))) (node (node (node (lf 13221798021) (lf 10470088732) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 1153027620231053472) (lf 139104127639781)) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 8707854109071898083468) (lf 2007269)) (node (node (lf 6789122479188201341064) (lf 13893107776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1098979476296319124) (lf 14967070931) (lf 141304358772929)) (node (node (lf 35736342732825) (lf 139653278580836) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860085) (lf 6913024035) (lf 3506497))) (node (node (node (lf 13490004101) (lf 1695751) (lf 13490004101) (lf 13490004101)) (lf 11879637129) (lf 11953832472922519257092) (lf 9298240007367613317292)) (node (node (lf 29138736029701) (lf 138550008840236) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 8265082710607389065360) (lf 8523833435)) (node (node (lf 120407060603027) (lf 15033983072) (lf 120407060603027) (lf 120407060603027)) (lf 7010591510958326464662) (lf 16980353243) (lf 3350935)) (node (lf 106113677893777) (lf 35738356244511) (lf 130307497681093) (lf 3178845))) (node (node (node (lf 918828891648401540) (lf 17046757502) (lf 918828891648401540) (lf 918828891648401540)) (lf 96218878664867) (lf 4899528773) (lf 16175194349)) (node (node (lf 10537312389) (lf 139650057355316) (lf 10537312389) (lf 10537312389)) (lf 12953460881) (lf 16443482261) (lf 1711436586065690716)) (node (node (lf 88521223397517) (lf 126457259802696) (lf 88521223397517) (lf 88521223397517)) (lf 11511056563710617616408) (lf 69825498701911) (lf 3178785)) (node (lf 12013838499) (lf 140200686117047) (lf 1974503) (lf 3244397)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (lf 15369281699) (lf 11806208975238511067168) (lf 16846250155)) (node (node (lf 3288604689) (lf 98966515908636) (lf 3288604689) (lf 3288604689)) (lf 130304007577771) (lf 6241755205) (lf 2023651)) (node (node (lf 7896026205551489900678) (lf 13893058618) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12550824083) (lf 794697) (lf 140203773386943)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 123710025212065) (lf 3424567))) (node (node (node (lf 319495) (lf 12214255623) (lf 319495) (lf 319495)) (lf 10846928735012479320070) (lf 565315) (lf 132507057823917)) (node (node (lf 1812127763) (lf 98967589650476) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 778319) (lf 17114783959)) (node (node (lf 828750302635278472) (lf 126456722931776) (lf 828750302635278472) (lf 828750302635278472)) (lf 1499191) (lf 9224371956933029675162) (lf 141303419248833)) (node (node (lf 53330676293657) (lf 16913399932) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977645) (lf 15772475619) (lf 3227973))) (node (node (node (lf 13490135177) (lf 14362402902) (lf 13490135177) (lf 13490135177)) (lf 12416589989) (lf 15369609413) (lf 13503584176538449985582)) (node (node (lf 99516071190675) (lf 105565196386356) (lf 99516071190675) (lf 99516071190675)) (lf 11879702701) (lf 6107619411) (lf 16980599003)) (node (node (lf 120409073868947) (lf 15436636262) (lf 120409073868947) (lf 120409073868947)) (lf 9076653869361651826838) (lf 16980386013) (lf 3547567)) (node (lf 123705863905425) (lf 69823350956087) (lf 61029808365607) (lf 3318163))) (node (node (node (lf 647185) (lf 100065759117336) (lf 647185) (lf 647185)) (lf 129205167038635) (lf 936859236700815496) (lf 17248952557)) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 134154513055892) (lf 1711436585126035516)) (node (node (lf 121506572230797) (lf 14362001487) (lf 121506572230797) (lf 121506572230797)) (lf 12953526455) (lf 123710025195735) (lf 3211559)) (node (lf 15235080355) (lf 105015911309471) (lf 1876169) (lf 3244399))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473779) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338083) (lf 140200551833759) (lf 7315742819)) (node (node (lf 1302673) (lf 109961363914776) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 12175328519692063703106) (lf 9445818464107209818288)) (node (node (lf 87421443301523) (lf 123157516910646) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 6376054807) (lf 1153060609606975724)) (node (node (lf 990878240020267148) (lf 15302516836) (lf 990878240020267148) (lf 990878240020267148)) (lf 12416622745) (lf 140202699612375) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (lf 11611185285) (lf 141300197744817) (lf 68726792429645)) (node (node (lf 10805715081) (lf 13087506460) (lf 10805715081) (lf 10805715081)) (lf 792728653582860428) (lf 15906513101) (lf 1859795)) (node (node (lf 2214797333) (lf 16107651130) (lf 2214797333) (lf 2214797333)) (lf 11363464596172608782372) (lf 6241869907) (lf 9445881518900173848766)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (lf 9224227823600260169882) (lf 1013431976714698912) (lf 3391803))) (node (node (node (lf 1630343) (lf 12886007872) (lf 1630343) (lf 1630343)) (lf 12282355879) (lf 1630403) (lf 139104127590573)) (node (node (lf 10403111059) (lf 109962706092076) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 1958095) (lf 3080248)) (node (node (lf 50031738724379) (lf 13423370312) (lf 50031738724379) (lf 50031738724379)) (lf 101717107957911) (lf 68725987057693) (lf 3187075)) (node (lf 123705863954589) (lf 68723839311901) (lf 59930162520101) (lf 3195211))) (node (node (node (lf 112710479126669) (lf 15435874311) (lf 112710479126669) (lf 112710479126669)) (lf 1450121) (lf 56630687899719) (lf 140203907735727)) (node (node (lf 86321931657349) (lf 13893009460) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607919) (lf 1728659) (lf 16846250171)) (node (node (lf 51129505521691) (lf 17046683715) (lf 51129505521691) (lf 51129505521691)) (lf 3825655861) (lf 16980353229) (lf 3326223)) (node (lf 8265006124671624773776) (lf 69823216672815) (lf 15503777959) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (lf 55528894341157) (lf 9371806279240076607646) (lf 16040960235)) (node (node (lf 1433735) (lf 123155503644696) (lf 1433735) (lf 1433735)) (lf 26941055131685) (lf 1925325) (lf 1666398938913718322)) (node (node (lf 118208171548823) (lf 138550679928886) (lf 118208171548823) (lf 118208171548823)) (lf 12550840499) (lf 1108007568553951382) (lf 1153060609204256988)) (node (node (lf 4228128799) (lf 1966287) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550665754) (lf 1843297) (lf 3375413))) (node (node (node (lf 13221601413) (lf 10200743943) (lf 13221601413) (lf 13221601413)) (lf 15369281669) (lf 869299194036617376) (lf 132507057873125)) (node (node (lf 14027071633) (lf 117658213859356) (lf 14027071633) (lf 14027071633)) (lf 1062944631225090188) (lf 15906611405) (lf 16980549861)) (node (node (lf 88520954929289) (lf 13087801408) (lf 88520954929289) (lf 88520954929289)) (lf 11363464596172608667668) (lf 14832853203) (lf 141304359002305)) (node (node (lf 35736342749213) (lf 126459138850916) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311931) (lf 1153045214430625952) (lf 3375425))) (node (node (node (lf 110510650499205) (lf 1597575) (lf 110510650499205) (lf 110510650499205)) (lf 127005875364007) (lf 55530505183301) (lf 8855504637150434525356)) (node (node (lf 29138736029715) (lf 125355869110316) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 132506252353737) (lf 8389615707)) (node (node (lf 87421711769747) (lf 14362001475) (lf 87421711769747) (lf 87421711769747)) (lf 100617327796375) (lf 15101305051) (lf 3285391)) (node (lf 88521223381137) (lf 68723570745373) (lf 1603336999258325028) (lf 3342667))) (node (node (node (lf 112711552835717) (lf 16912449543) (lf 112711552835717) (lf 112711552835717)) (lf 32438613270563) (lf 8486430125394151096454) (lf 9372026984762366017742)) (node (node (lf 10268876933) (lf 126455917625396) (lf 10268876933) (lf 10268876933)) (lf 106114751766673) (lf 14832787605) (lf 68727732019293)) (node (node (lf 85837127663781805736280076) (lf 117661166649416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4362543157) (lf 9298167940976811278492) (lf 3424537)) (node (lf 6644080675) (lf 140200686117051) (lf 15504023753) (lf 3359079)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 10773348923200854310916) (lf 35738221944865) (lf 16040943843)) (node (node (lf 927837191354318982) (lf 138548666662936) (lf 927837191354318982) (lf 927837191354318982)) (lf 59927477755949) (lf 1925315) (lf 2007251)) (node (node (lf 118209782210711) (lf 13087752250) (lf 118209782210711) (lf 118209782210711)) (lf 12282388643) (lf 794711) (lf 1720444884831944766)) (node (node (lf 6375858207) (lf 17047347326) (lf 6375858207) (lf 6375858207)) (lf 138001528610971) (lf 12986944728738600452128) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 11543830572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 9445602264933327044768) (lf 139104127639725)) (node (node (lf 1812111379) (lf 16107405340) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 1695823) (lf 16443547829)) (node (node (lf 720660063086346376) (lf 117660629778496) (lf 720660063086346376) (lf 720660063086346376)) (lf 9002839869819446395028) (lf 14967070875) (lf 141304224686305)) (node (node (lf 35736342732817) (lf 16108011622) (lf 35736342732817) (lf 35736342732817)) (lf 33539064438813) (lf 15504023779) (lf 3522881))) (node (node (node (lf 10268844169) (lf 1105999) (lf 10268844169) (lf 10268844169)) (lf 1450151) (lf 13758963909) (lf 1957999)) (node (node (lf 29139004465157) (lf 139649520484396) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622125) (lf 8855378520966094717072) (lf 8523833403)) (node (node (lf 120409073885339) (lf 15301640259) (lf 120409073885339) (lf 120409073885339)) (lf 9076653869361651925158) (lf 14832853149) (lf 3416479)) (node (lf 123705863938193) (lf 69823350956091) (lf 15906676933) (lf 3244381))) (node (node (node (lf 918828892453732493) (lf 85772107743256) (lf 918828892453732493) (lf 918828892453732493)) (lf 102816082665643) (lf 13490512069) (lf 132507192107217)) (node (node (lf 12147990677) (lf 102266795671606) (lf 12147990677) (lf 12147990677)) (lf 16174817457) (lf 134155184259268) (lf 1711436586065690684)) (node (node (lf 121506840682651) (lf 16107765832) (lf 121506840682651) (lf 121506840682651)) (lf 106115288719541) (lf 69825364451415) (lf 3178789)) (node (lf 15235063971) (lf 140200686117039) (lf 1892553) (lf 3309933)))) (node (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 11806208974138999439392) (lf 9224444023324234498218)) (node (node (lf 5436219409) (lf 100066027552796) (lf 5436219409) (lf 5436219409)) (lf 95119232770189) (lf 7315497029) (lf 2023635)) (node (node (lf 7896026205551422750854) (lf 117660227125306) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1482805) (lf 794649) (lf 9445881521099734106334)) (node (node (lf 14966595743) (lf 16107880534) (lf 14966595743) (lf 14966595743)) (lf 1126004372998078634) (lf 141302345490641) (lf 3473719))) (node (node (node (lf 581639) (lf 12214919222) (lf 581639) (lf 581639)) (lf 10847144907794593103878) (lf 581699) (lf 139104396091597)) (node (node (lf 5570224147) (lf 100067101294636) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 909391) (lf 17114783927)) (node (node (lf 828750302635262088) (lf 16107700288) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579666835947558) (lf 1810525) (lf 1157564759124345056)) (node (node (lf 53330676293649) (lf 17047617662) (lf 53330676293649) (lf 53330676293649)) (lf 35738221977629) (lf 15504007331) (lf 3342661))) (node (node (node (lf 7379382255801213173892) (lf 15033171975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450149) (lf 13758931077) (lf 132507192090855)) (node (node (lf 10268876947) (lf 12080144436) (lf 10268876947) (lf 10268876947)) (lf 106114751783085) (lf 5839151123) (lf 16980598971)) (node (node (lf 981871590655615122) (lf 1966147) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653868811560468630) (lf 15101304989) (lf 3383707)) (node (lf 123708011454617) (lf 69823350956079) (lf 1612349146651181126) (lf 3342687))) (node (node (node (lf 647199) (lf 102264782405656) (lf 647199) (lf 647199)) (lf 102816082649251) (lf 647245) (lf 16175177937)) (node (node (lf 30238247673875) (lf 109963377180726) (lf 30238247673875) (lf 30238247673875)) (lf 3691421747) (lf 1098999269451923604) (lf 141304224768221)) (node (node (lf 121506572181645) (lf 14362992726) (lf 121506572181645) (lf 121506572181645)) (lf 106115288719513) (lf 140202833862875) (lf 3227943)) (node (lf 12013887651) (lf 140200551866551) (lf 1974473) (lf 3342703))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 55528357404707) (lf 7084410014100092207262) (lf 7315742763)) (node (node (lf 1433745) (lf 10201194520) (lf 1433745) (lf 1433745)) (lf 1053944579064430763) (lf 1695949) (lf 1007715)) (node (node (lf 100615582834835) (lf 125356540198966) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 52232641470487) (lf 1153060609606975708)) (node (node (lf 990879889489035404) (lf 15435874383) (lf 990879889489035404) (lf 990879889489035404)) (lf 12953526425) (lf 8265145767599913156766) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (lf 15369347237) (lf 141300197744801) (lf 68726792429613)) (node (node (lf 11879456905) (lf 109961632350236) (lf 11879456905) (lf 11879456905)) (lf 1062946280693907620) (lf 14832738501) (lf 1859763)) (node (node (lf 84626873552489231146975240) (lf 138550948364346) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464596172608782356) (lf 8255152219) (lf 9408965512754617893054)) (node (node (lf 14966579351) (lf 16107962464) (lf 14966579351) (lf 14966579351)) (lf 35738222026805) (lf 1153045214564941984) (lf 3440955))) (node (node (node (lf 1122313) (lf 548871) (lf 1122313) (lf 1122313)) (lf 15503581351) (lf 1728707) (lf 139104127393965)) (node (node (lf 12013723795) (lf 13892943916) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 123709085556937) (lf 2056315)) (node (node (lf 32437673615379) (lf 1695811) (lf 32437673615379) (lf 32437673615379)) (lf 135802505339063) (lf 68725718491165) (lf 3195139)) (node (lf 106113677910169) (lf 33538661785629) (lf 59930162274341) (lf 3244363))) (node (node (node (lf 112711552868493) (lf 15436144742) (lf 112711552868493) (lf 112711552868493)) (lf 828759099600830600) (lf 98530627489893313900199942) (lf 140203773485287)) (node (node (lf 99516339658901) (lf 117659824472116) (lf 99516339658901) (lf 99516339658901)) (lf 12953460909) (lf 14698602707) (lf 16846119099)) (node (node (lf 51129237069845) (lf 17047249022) (lf 51129237069845) (lf 51129237069845)) (lf 4362543159) (lf 14832738461) (lf 3178773)) (node (lf 1335331) (lf 106115691405495) (lf 131407143526599) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 55528357404677) (lf 1581121) (lf 15906726115)) (node (node (lf 1433759) (lf 125354526933016) (lf 1433759) (lf 1433759)) (lf 59926672416811) (lf 1794255) (lf 2023669)) (node (node (lf 118209782161559) (lf 139650191573046) (lf 118209782161559) (lf 118209782161559)) (lf 12148170915) (lf 1108003719927611542) (lf 2089087)) (node (node (lf 6375612447) (lf 16912449615) (lf 6375612447) (lf 6375612447)) (lf 94905178115550791936065562) (lf 6510338141) (lf 3391797))) (node (node (node (lf 11074183301) (lf 10201653272) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 1153027620231119024) (lf 139104396091627)) (node (node (lf 7674638256168252833928) (lf 123155772080156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062946280693858444) (lf 14832738445) (lf 2072821)) (node (node (lf 101715631349911) (lf 109964048269376) (lf 101715631349911) (lf 101715631349911)) (lf 828761849185206420) (lf 16846135515) (lf 141304358904033)) (node (node (lf 35736342749209) (lf 16107995236) (lf 35736342749209) (lf 35736342749209)) (lf 33539064504365) (lf 6913040483) (lf 3408193))) (node (node (node (lf 10268778629) (lf 13422362631) (lf 10268778629) (lf 10268778629)) (lf 8486322024707295297670) (lf 55530236715013) (lf 9298240007368015970476)) (node (node (lf 29139004465171) (lf 126455380754476) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 123709085524113) (lf 8389615675)) (node (node (lf 102815008792731) (lf 14362894422) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 139103322218715) (lf 3293443)) (node (lf 106113677893785) (lf 1564735) (lf 13134568224772871192612) (lf 3162451))) (node (node (node (lf 112711552966797) (lf 16912539772) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 8486466157489704943750) (lf 8855513644349823500462)) (node (node (lf 12147957909) (lf 16107601972) (lf 12147957909) (lf 12147957909)) (lf 132504104607917) (lf 16443482309) (lf 68727732019261)) (node (node (lf 85837127663781805736230924) (lf 123158724870216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 3825639449) (lf 1826911) (lf 3326235)) (node (lf 2886000675) (lf 106115691372719) (lf 1892581) (lf 3424615)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (lf 11611185315) (lf 11806208975238779568176) (lf 16040943787)) (node (node (lf 1187857) (lf 139648178307096) (lf 1187857) (lf 1187857)) (lf 97318390292645) (lf 1925339) (lf 2007219)) (node (node (lf 6715326495144419672198) (lf 109963645616186) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388627) (lf 712777) (lf 141304358985919)) (node (node (lf 10805829787) (lf 123159664394326) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 123710025212113) (lf 3359031))) (node (node (node (lf 1105927) (lf 12080021511) (lf 1105927) (lf 1105927)) (lf 56628540137507) (lf 1153027619828400288) (lf 139104396091621)) (node (node (lf 3422724115) (lf 138548935098396) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 663631) (lf 2007221)) (node (node (lf 828750302635278484) (lf 123158187999296) (lf 828750302635278484) (lf 828750302635278484)) (lf 1098977826827436180) (lf 14698569883) (lf 141304224686273)) (node (node (lf 53330676293661) (lf 138553901154406) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860077) (lf 15772459235) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 1695879) (lf 110511187435657) (lf 110511187435657)) (lf 1515687) (lf 15369576645) (lf 69826438291503)) (node (node (lf 10182728842672787832836) (lf 100067638165556) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416605713) (lf 8855446076609906966672) (lf 17114833147)) (node (node (lf 102815008776339) (lf 15302418532) (lf 102815008776339) (lf 102815008776339)) (lf 9076653869361651925142) (lf 139103053766813) (lf 3449251)) (node (lf 123708011454621) (lf 35738356211759) (lf 9003074083391570215076) (lf 3277149))) (node (node (node (lf 918828892453707908) (lf 94568200896536) (lf 918828892453707908) (lf 918828892453707908)) (lf 102815948431523) (lf 13490512009) (lf 17248952559)) (node (node (lf 12147925125) (lf 105565330604086) (lf 12147925125) (lf 12147925125)) (lf 16174686353) (lf 120960373522580) (lf 1711436586065559612)) (node (node (lf 86322065875085) (lf 138551887888456) (lf 86322065875085) (lf 86322065875085)) (lf 12416639157) (lf 105784551419033653416149022) (lf 3309861)) (node (lf 11476983971) (lf 140200686117023) (lf 16175112393) (lf 3342701)))) (node (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 106115691389105) (lf 1941613)) (node (node (lf 9731940489) (lf 102265050841116) (lf 9731940489) (lf 9731940489)) (lf 130303739125925) (lf 7315628109) (lf 2023603)) (node (node (lf 1253401) (lf 123157785346106) (lf 1253401) (lf 1253401)) (lf 29140480991253) (lf 598041) (lf 9445881521099734106302)) (node (node (lf 10671579287) (lf 138552827412566) (lf 10671579287) (lf 10671579287)) (lf 1126004372998078618) (lf 141302345474257) (lf 3522871))) (node (node (node (lf 1122439) (lf 12482723847) (lf 1122439) (lf 1122439)) (lf 11745419427) (lf 680003) (lf 139104396091565)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 1712335) (lf 16577781975)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (lf 11437260579666835947542) (lf 68725987057755) (lf 1157564758318907584)) (node (node (lf 87046200935750735069642768) (lf 139654889193596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311925) (lf 15772442787) (lf 3211591))) (node (node (node (lf 86321394720901) (lf 15033491552) (lf 86321394720901) (lf 86321394720901)) (lf 1515685) (lf 15369543813) (lf 140203907735787)) (node (node (lf 99516339626131) (lf 13087703092) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849709) (lf 12470404365078690807826) (lf 17114816747)) (node (node (lf 981886983952621714) (lf 1966275) (lf 981886983952621714) (lf 981886983952621714)) (lf 1515577) (lf 139103322218701) (lf 3162383)) (node (lf 123708011454609) (lf 69823350956063) (lf 1612349146651181094) (lf 3490145))) (node (node (node (lf 647215) (lf 105563317338136) (lf 647215) (lf 647215)) (lf 129204361715875) (lf 745551) (lf 16175177905)) (node (node (lf 30238650343447) (lf 12214460470) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 134155184144532) (lf 141304224719085)) (node (node (lf 720662262378037388) (lf 15033172047) (lf 720662262378037388) (lf 720662262378037388)) (lf 12416639129) (lf 140202833862871) (lf 3309863)) (node (lf 15235113123) (lf 140200551866543) (lf 131956832239816) (lf 3482023))))) (node (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (lf 55528894275619) (lf 9371810785588751483038) (lf 7449960547)) (node (node (lf 1695889) (lf 13892780056) (lf 1695889) (lf 1695889)) (lf 1053944579064422562) (lf 1679555) (lf 1007667)) (node (node (lf 118207768879251) (lf 126456051843126) (lf 118207768879251) (lf 118207768879251)) (lf 3959840803) (lf 1108007568553951430) (lf 1153060609606910172)) (node (node (lf 2214846491) (lf 15436734566) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 9371954918371161129118) (lf 3244337))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (lf 12148056197) (lf 141300197695649) (lf 68726792233005)) (node (node (lf 14026940553) (lf 10469629980) (lf 14026940553) (lf 14026940553)) (lf 8707655931444491223180) (lf 15906480325) (lf 1728691)) (node (node (lf 88520954929301) (lf 139650460008506) (lf 88520954929301) (lf 88520954929301)) (lf 11363446580124630417428) (lf 6241869851) (lf 141304359002353)) (node (node (lf 14966841503) (lf 138553498501216) (lf 14966841503) (lf 14966841503)) (lf 35738222026797) (lf 9445746397716005126304) (lf 3522875))) (node (node (node (lf 84122371432581) (lf 1597447) (lf 84122371432581) (lf 84122371432581)) (lf 15503646887) (lf 1859779) (lf 9298240007368016167116)) (node (node (lf 7748434236364146507923) (lf 117659287601196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 132506252353741) (lf 8523849851)) (node (node (lf 10404368998033204142098) (lf 1597519) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642841255) (lf 12839366271999406604316) (lf 3227907)) (node (lf 123705863954585) (lf 68723570810925) (lf 1603340847750594628) (lf 3260747))) (node (node (node (lf 95118293049477) (lf 1966087) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 127008023060679) (lf 140203773485231)) (node (node (lf 10537345173) (lf 123157382692916) (lf 10537345173) (lf 10537345173)) (lf 11879686289) (lf 14430134419) (lf 9372081034554964132026)) (node (node (lf 51129505521685) (lf 13422420040) (lf 51129505521685) (lf 51129505521685)) (lf 3825655833) (lf 16980353181) (lf 3227925)) (node (lf 2617548835) (lf 106115691405487) (lf 9076870067985174806694) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (lf 55528894275589) (lf 35738356260913) (lf 16846266603)) (node (node (lf 1695903) (lf 126454038577176) (lf 1695903) (lf 1695903)) (lf 59926403964965) (lf 1925327) (lf 2056437)) (node (node (lf 100615985488019) (lf 105565599039546) (lf 100615985488019) (lf 100615985488019)) (lf 12148170899) (lf 1108007568553853078) (lf 1720444884832075870)) (node (node (lf 2080595991) (lf 16913129596) (lf 2080595991) (lf 2080595991)) (lf 105015911276699) (lf 6510338081) (lf 3424565))) (node (node (node (lf 13221666949) (lf 10469212167) (lf 13221666949) (lf 13221666949)) (lf 125906229502117) (lf 1153027620231119008) (lf 132507057873069)) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 15906480269) (lf 16980549813)) (node (node (lf 88520954912905) (lf 12885549120) (lf 88520954912905) (lf 88520954912905)) (lf 1098979476296319140) (lf 14832853147) (lf 141304358904001)) (node (node (lf 53330676293663) (lf 138553766936676) (lf 53330676293663) (lf 53330676293663)) (lf 33539064504349) (lf 7181492323) (lf 3440961))) (node (node (node (lf 110511187370117) (lf 13422878792) (lf 110511187370117) (lf 110511187370117)) (lf 1368229) (lf 55530505150469) (lf 9298226494919463764140)) (node (node (lf 29139004497941) (lf 16107536428) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 132506252353681) (lf 8523833451)) (node (node (lf 102814874558611) (lf 15033172035) (lf 102814874558611) (lf 102814874558611)) (lf 135802505322647) (lf 123709890977949) (lf 3326211)) (node (lf 123705863938201) (lf 35738356244535) (lf 1603340847750348836) (lf 3227987))) (node (node (node (lf 918820095555379332) (lf 17046683655) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994736874783114616866) (lf 1646665) (lf 9372026984762365821102)) (node (node (lf 99516339626117) (lf 138550545711156) (lf 99516339626117) (lf 99516339626117)) (lf 132503030833297) (lf 14832672917) (lf 68726792364093)) (node (node (lf 88521223397525) (lf 125357748158536) (lf 88521223397525) (lf 88521223397525)) (lf 4362543129) (lf 69825498701915) (lf 3522845)) (node (lf 11476967587) (lf 106115691372703) (lf 16175128777) (lf 3457383)))) (node (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148056227) (lf 11806208975238779568160) (lf 15772442795)) (node (node (lf 3288473613) (lf 94568469331996) (lf 3288473613) (lf 3288473613)) (lf 97318390292621) (lf 1053962173398220994) (lf 2056439)) (node (node (lf 7895918115861830975622) (lf 12482895930) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824099) (lf 712729) (lf 141304358756543)) (node (node (lf 10805829783) (lf 125358687682646) (lf 10805829783) (lf 10805829783)) (lf 138001260044443) (lf 141302345490653) (lf 3408183))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (lf 56628540203047) (lf 1597507) (lf 132507057823949)) (node (node (lf 5570207763) (lf 139648446742556) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 647239) (lf 17114783975)) (node (node (lf 828746454143238280) (lf 125357211287616) (lf 828746454143238280) (lf 828746454143238280)) (lf 1098979476296204436) (lf 16846119067) (lf 141304224555201)) (node (node (lf 35736342700049) (lf 139653412798566) (lf 35736342700049) (lf 35736342700049)) (lf 68723570860061) (lf 15369789603) (lf 3178821))) (node (node (node (lf 13490069641) (lf 14362001415) (lf 13490069641) (lf 13490069641)) (lf 1368201) (lf 13490495621) (lf 13503516619794991923246)) (node (node (lf 86321931657363) (lf 102266661453876) (lf 86321931657363) (lf 86321931657363)) (lf 1369121227842879504) (lf 1728595) (lf 16980599019)) (node (node (lf 120409073901723) (lf 15435874371) (lf 120409073901723) (lf 120409073901723)) (lf 9076626847213796245654) (lf 15101305037) (lf 3482023)) (node (lf 106113677861009) (lf 35738356211743) (lf 1892455) (lf 3244383))) (node (node (node (lf 139271) (lf 98966247473176) (lf 139271) (lf 139271)) (lf 129204227498147) (lf 14027399365) (lf 16175194289)) (node (node (lf 6641530511650192507012) (lf 12214362166) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607889) (lf 134155184259220) (lf 14020088513050138345532)) (node (node (lf 121506572230805) (lf 139651399532616) (lf 121506572230805) (lf 121506572230805)) (lf 101717107974297) (lf 105785658223678075989245982) (lf 3162407)) (node (lf 12013854883) (lf 105015911309487) (lf 1974501) (lf 3211631)))) (node (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (lf 125906229436579) (lf 106115691389089) (lf 68726792478821)) (node (node (lf 10805715085) (lf 105563585773596) (lf 10805715085) (lf 10805715085)) (lf 130303739125901) (lf 14027432133) (lf 2056403)) (node (node (lf 1677910037) (lf 125356808634426) (lf 1677910037) (lf 1677910037)) (lf 31339638464533) (lf 1794139) (lf 9445881521099733975230)) (node (node (lf 12819095707) (lf 139652339056726) (lf 12819095707) (lf 12819095707)) (lf 1126004372998013082) (lf 141302345474209) (lf 3178809))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (lf 12282290339) (lf 811075) (lf 132507057627309)) (node (node (lf 10403094675) (lf 105564659515436) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 1695943) (lf 16577781943)) (node (node (lf 32437673631771) (lf 139650862661696) (lf 32437673631771) (lf 32437673631771)) (lf 11437233557518980268054) (lf 68725718605853) (lf 1157563658807279808)) (node (lf 88521357631641) (lf 35738221912093) (lf 8634112179769926238370) (lf 3227975))) (node (node (node (lf 95117487743109) (lf 15301640199) (lf 95117487743109) (lf 95117487743109)) (lf 1351817) (lf 8412634141899923931268) (lf 132507192090799)) (node (node (lf 10537312403) (lf 109963242962996) (lf 10537312403) (lf 10537312403)) (lf 12953460911) (lf 1761491) (lf 17114816731)) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (lf 35737953558581) (lf 123709890863261) (lf 3211535)) (node (lf 7084274890716363292816) (lf 69823216705591) (lf 1612345298024710182) (lf 3514795))) (node (node (node (lf 9961593105864873607174) (lf 10201096216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167055019) (lf 876623) (lf 17248952529)) (node (node (lf 47832447000599) (lf 13893025846) (lf 47832447000599) (lf 47832447000599)) (lf 3557187619) (lf 1761367) (lf 141304224653533)) (node (node (lf 990879889489084564) (lf 15034081376) (lf 990879889489084564) (lf 990879889489084564)) (lf 12953526453) (lf 123710025162911) (lf 3326247)) (node (lf 8338730055520019054755) (lf 140200551866527) (lf 1925227) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f544bb475f8ebe01fa5c4c5ad0bb52e1e34f868f09ed2e1607684f6970703b41984b8181ce13da5bfc0f3066127ae36a89930dae25944f5869f0d1e13ca5bec1a102b92dee08380c696f3091c1a94b778e6a26ea5bacb5713612dce088835696e30ea45b747c58f8a120a5b7c1b1082d2db64db85f113752dae2d685c696d304342864b67821a0d525b2c10d06fa0d525b1c75716352d8636a899310e21a8434b835d06c60db41b5890d112a24fc086876f06aa0fbc04981d716bf014c09c4b5d8f1a0c925adc5f713612d6636a896513262b4c31d89ba96af17dc4dd4b25825609923eac6d512ca264c56986d70d3e1a3c59247c7847e0d4a3a5c7d509061d2c3e34b5580da0ab2590c69f0d1e2c824fcc2c503ea0a1a3b5c9f90ed52d4e13c82aa9443071c5104337821a0d5a196c32d0d2a0cda5a8c03700720cfa5a7c713159a1bd25a6c5c916971a143794b498d862d1e4ea8322966f154459b4b4586220f941ce4b43878e0c8a5a0c0bf167f14bc0ad4b1d83ae0bc458e4b3d86160cba59dc0a901251d9600180d50e82204c3b24b3988b213ca59bc4e109f52cd6084809296671ce40ed85aa966306a420b4b2f87b21052596ca0b16292cae27084f296531e5440b42e185c2024a593c0eb09f12c964f58b20964717ec4524b2188a613ca58fc2f705c6024a58ec38508651f0626785a88e871d0c3e0848296370bf41d28322963316b42e4446988da17cc2344b17873a14cc3924b158d8e1bca589c1a10a66161a588c6d307112c3e3438712961b1a543478061160d2c2e0e681cf12692a761ef833c8e17076c54e47078e0e1a3c3854a7b8e6629ea584c6870de92c1e57e8093160b05341fc839c95fb09cc57e4b038d820d52580c14f139d2bfe3e1848295fb0fdc1cd4afb874e249257cc9a70782232257bc6bb06a92bd647983ad11752bce1fe83ff01252bc62fd89a495df15f435c871e95db17ec4844aeb84ea0e82574c5fb13752b9e0738ae58ace1ab4571c4df09ed2a461f38a9095c315c43894adf832a2aee1ce83a103322aea56ec2d901252b6e1fd835495b3090c1fb835095af039c0994ad58d4613da567cacf11492b4e36b86d9092d2b463568a3c959f17ec4594acd946a205a565c3f307ea024a564c3e506a92b1e11f8356958b090c0494ac3877a224a560c27505492afe1dc83bd11a12af618c8317002d2aee16380929573086c19a4ab784360cba55ac7ad06552ace25384a50e012ac6357832e955f1b543804aad909e17ec4344aab88ce1af42864aa98d8e18943794aa78eaa106a552c6cd0de92a8e1aa8aa18d2e0e7254fc7fd103d2a7639b843495372a2c4964a99847e0c4c1ab4a9785f60d8c3c68326952b0bec1b1832695270a8c15284af00dd2a461f480928edf090c3b783ed151f1a741ac4a8d847e0c4c1a84a8b8bf624ea544c2c3150f0664049476f87da0d423acc7590edd275e2fd88ce8fc7275c3f14a8585be024a541c81b0fc52a0610b832e94ff0fac1ce4a7d87960ecc4924a7b8c7a1c0a53cc4e109ed29de381870b0dae27aa52ec6b10d4616dc52e84f894eb16b42e587538ea61f8a539c6b90a1529c62fc89ac94df25c42f8897294db0c3c535c0d9066129a6172822106fe0992533ca6705ca0ba449d4a67917e0bcc46747578f221d5c3f385ca94cb1aac32187028f5b274c3d64a6381b604da3c0c8150f01202e1c1838511b11d563d7875510161b0a530c5ad0b95297e26585aa94bb036c00b49cf89c6031a406c943109e273a3f2c80d0fc9244e489883f002d296e2fd889094b3237c2fd88ec94af076c09c4a558e6e16aa529c5fb135929460768136949f28c44b74a4d8b7a1aa2525c1a102b52926076869d0661291e1ef8712948b01fc241875f102a1f0a521c35306ae068c08b4a41882e27ec19e4a3f8ab613da51ec5670e091f7e2ac84f68f631ec43eec7df0fb928ee26f850c94730c3c0708330945328a441147ed901a1fb251bc45d09f51e763ac879c946b20944114a33901a202a518c5f712e528be0ce80c3022928b626f850a9457159c3844799901a1e62514c8250f551e4e3ac8792944f137c2834a258c3a1bca3ffc68b0dea1ffc41288169447036c27184f6944307640494a1f83ae10d23adc75b09ae28763ff868a943705341ce4a1981e60cd250bc8830a2e25aa3b1c06105591d4603f87510ec51e363c687538ea6285640486c294270f1c508c20b0645283e0fa824c941b07240ee809294171e3c40e4a0985fa0c92503c2ad055207bc1434a05882e280e3d6881990362062500c229066527fe3ca880693fb0dfc21647eb904a1faa4fdc7ab0f2b20943ca49f9901a1eba4fbc00300fe1d1440a875e8e930bf417d891507f623ea3a3c0030e921d1a4fac5ad13e717244f8c79113df1ff43f349ed85f60c923d9c7590f6527ae2a88563092d27a607c833c93cf020c042840493cb000c2418747100a1f124f1c383066527862ac87008f1f1d543c749df8d9a1bca3a7c0030ea21d3a4eec6f313b71b0c4ecc81913af206c40449d59012274e40d878c8f0b01fc16b875d10261e124e8c3910551273e10b8227002d124e2498016939b272428989cb8a3225aa4e4c9950a2a25b24e3c513138b146c44449c39386265428a84f308aa25b24e1c5130a3225ac4e0c45509e526fe48085131205) (ReplayFast.packedGroup 6 0x25460ac8490929b1a5435383171293110427d494784e609d42328092928700ac0374213977e1d1c3b987c50c46084a495c93104f2002c498827504f223e6009883091bb0dac5b147718e5e1dc2460c08915bd005e43480169147217446e488190da2302423c82d110120ce41d88a29063210c423481b906e206a40ac8591029204e4328812900b20c4402480390c2200a400c87110011ff641987fc8fdf213c3f74469897e11a2425c6af1571125e42a84968f9f214c3e747a9806a1ea2221c043088510de42484368fb30104507446d897e11b2235c4bf08d5119642a87d8887712dc21d8464892f212c24b4015802a125a005c00b092d004e0098496802f257400b48dd92a2005a460c961002d22064408016914723e400b48479256005a40dc8dd002d20564a680169027256400b48059146005a401c955002d20064b280168ffb230400b47ef9286005a3ecc949002d1f3e4a380168f53211c00b44918922005a221c443002d10de21b8016888b111400b4487890e005a220c441002d111e22380168f131ea43c4477f8f521dfa3b6c7a90ed91da63d4876889071f6424140038fb2000a26ec80509b91dee402877a8ecf20143b347bf900a1efa3e6c81515fd1d1640a87448e9b204c3a6477790261dda3b0c81b0ec11e8e40d87a28f931ff43f7468b90061a2a3b0c8010d1513763e784dc8e9b1f3426e44838f92120a03fc76100fd000e3a68002957b124455e4a85807e2a123b8cc490ee12b161be8ac481f700dc07d4b0786222c1a3e1c4bb0f8516be21f85ae962f1b9458b4adf811e2b7a52ec44714b92a8e1888aa298930bb46244c4b83b6312a5a9c63316a511a6221846898a30dac58d4afd86222bf256cc31115b12ae61868ab8953b0c0c54e4239807208e211dc0390475137621e84dc8cb312ec32c46578976195a2bbc4b90aed15d625c857488a310e42284465807611921cfc4bd073d311e1fd8c46966f1ab459b4a398d6a28e202dc03d00b5134e25e84d289a312f426844d5897a135208bc03f022d046e01f811a822b00fc08a4119807e0462507c2c5141d19b6261866c849b010412645878982161a22fc44108bd19ae261866a8cdf130c33745bf888e16fa2c4c4c10b111616260858488db110c236446b888611aa5e5c2c917951f5636a87d4976b00f45da4b4182ee2d02589c4c1162528be01f8a2e98071cc46014c4f87e21cbc2194c4d8afa1692625c73914bd31263978c02988f1aec37087248e8b1d1400147b58c3a0a9213bc27705491e9e3da87a6904b0e2c3c587a1904a1e82544c0a915112b761738adc988b1a242e44c4382220d523a0c00304261d04409877298831e345044c3f85f60f245ae4c3d8afa287626585a085df209450e42dd85de0b740494c3b84ea0e6a61cc6e3073530de17380929047208c4128c35900e1b0a3e1c4830cae1f0c40a87f6952b03241008a949867014c391813b095a009c03a4c318d82044c1aa4c2f895612b41544c2d8a7630ae3638c2993b61bd2613c10d0a112f4648c8bd0984b016409d4c238622308637182790735307e32e871c93b327643784c1d894212ac3414c178dc6182c3088c170e391dc63b88c029837014c0984c1987920ec444e4c178d3a0e6a60ac15b0739304e1f58720982322bc607c5f711651dc637083eb05c61cbc58f814d07320e7434e831717961c723aec07f0eba204c3b84c0d810a020c2054a57898212f42d4450f807e00f452b45098a121a6c2874c0b8d8e1bd2604c38508550e7e25084d487330e7c3508398957b14bc296817d00ce2af2296c52d0a5e0e722b8c91d124e15c448d4c0780c205f2602c36306da21e2601c3eb0861300602b80ac97ff1974317868297fb0f344f44bfb879a0e6a5fcc1070a152fde1b186c2958b0d541a9810915892fd6121835297e7194c3884bf18346024a5f7c52b0a52141a542c42f086a068c5424bed86c627b25f5c3ef07da024a5f4c69f0e352f9e1788a8497cb1004201809297c7043409c4be192ba125a5efc5f70c9d1c8e02980ac8e431c8c34b872097bb0e1421a4bdb8bf624b25ecc68d0e352f5e31289ac97ab0bc421a4bd38bee26825e8c83f01252f3e07c856d0a152f3636086a8979718541414bc9842a09d41514bc784ea07fa5e2c2fd07620ca25e1c6c70e252f0603081cb03092efe409874100051ee640287b8977b0f3419d4bbb86c623d25dcc63b0e011dbe1bc876e89cb143428784e50b0d2ede172842c976b028c010812f00b52ece256806e97631b345d7c5430de92eb61bf832c97570ef449f47cb8f96120a5d4c9fb082d2e9e1858334974b18743844ba385fa0e941924ba185f60cfa5cfc69b09e52e762b384f6950f0d5c1aa82cb150d2e6e3718b4497330ec45524b978d4e0cd25cac3ab13bd2e4e33c873a97231ad419984fd8d4e13e227ac4f50d2613f25c7c7e70b9116be2d785b113c903f617d8b4281f703f407d89f697170bec1934a09876228225b0c3690655290e11f8a4295a703fc19e4a9f88c6177a4f5c2eb05b6024a3f3ca9f0fcd1f564f580ed112a1b543ea49eb8daa25944c98ad311e227ac229897717162d845c6c515133d2e2e36a896513262b4c47889eb08a625dc5c5851d11292e2e36a86db124e0bf406480e7116e2d661d78b5c94ef1b544c989650d1e2d6453b47d58a3a)) (q (ReplayFast.packedGroup 6 0x36b6103820f18b21d146d5c0cd064936a619186890b95369e10387469b4b082c16b4da38ad218ec3844d9d83a236726d0c2e916a9367e1ec88f29a731ab469c4d9d8382024a6cdc17f02fa12b40384d998d561c126cbc1cd17b9351e3568d469aef35dc3794d958be224826c9c5fb124536462fd89149b1f079c19146218d9218843794d8d834a04526bac3251aea1bd2489c30d061e244a6c5c0f3147d362654185c6972f03cc5cb8a3e9b0f039c27a4d85841622f26c1c1cd01ce04d26c0c69b09f135fe29e8d7d8d961bd26bdc6f50de6127429e87c49af3105420d8d3307aa06ec5224d5f9506357a6bbc6850b8d35d6064853b09ed03465b0832301a231626b9c75f00fe1d1462c80cb0649311662283229ae3171c34286f09adf187c3e24d6d815611e26b5c4df138135a62b68a269acf1f9c37c4d65962a0f645024d6381da2e426b0c3650d85357e22485c69abb0f0420a4d5b8a1a141c0d280bd02291396284850d09ca1a9c0d38c309ab308845584b8589be2e126abc4df09e5355607283309aa703ac27c8025026d35462a884f69a9f115c5934d4d88c6176a6a2c6d90aa21c126a1cc9f117934e648c8d430c5a18ec69c8d451939352e0e88bd49a93038407a89129a8f350c64f86331a71351636c87049a871c0c38386d71a7135061868375148534e648c85511a7134de1998b91061e0c3469b4d3f81f215b462e4d3d8d4e13da69dca7719e934e62b18c9c9a6f11742204d3591e61b344854d3387ae06bc20b4d31877a0eac46b4ce587563392696c2c51a5930ee18b8c3a9a5f0c640a7839c9a5b07d414142e185ea0b82695c3bb07b231ba694c2fb07b20cf2693c22116792b261888ac89a4b15b40d485a49a47065c08a4d218d4e1a545c0c55b1701347e27b8d1d805e117a68dc557098e16aa4b0c961094a2e1a68cc0cf075e0c9259ac6870e21092e1bd8beb06a60d541258b349a2f136426d89e49a2b1b040868a3a9a270c4c18a84409a231ad40768ba69a1f1ae4673c57d144d33961de83c10786235c45e889d19ca08b410d891319ce0c3c198481f93de207c379476d85da10d2302c38b0172051e1c4838b0c0a051c3b687ca9a1b08c43fe4d0b90321bd23b1c2eb0ec5061e1e88417030e0e2a3e1c2b70f85342632e86dd0e35341e41788a114893396197832d061e0c34672422f8d6608bc1974d0587560ec446c47f387be1c42241c62909061fca681c9ad13421cb44d8474b8e96151a57bc3f115ed063e0c7838a9a030c3c4194cff8d5e1c1267ec1b700fd33ee4c780150016004c4404cf98ada1c4a67bc1b9082d328636c86d7110e002c6504cf58d5618d43804cb399de32ca679cca70c7624ea678c63d0c8a2f82677c6350c822f864c58be0996726b44c1863b002a002c6594cd58c7a3352676c8cf0c6a232a675c6d70db232ba47cc8f9117d33a61848373065d339e06e8ce581de244a650c8870dae1b646504ce385fa0e941c54ce18752337e0da841699bb331c18188f699b70c241b9833099b3335c4dd87331351335e39487271349335632189ac888f111422386a899a71cdc39a89a499a325f43998988999f2ddc49f872712752dde3958b76999b190c35587089997062c0c68712999312ec25c870e998f10f421f82ee998b08b41964cbf874a32fa514ca29082d330e36b86310e1133061e98b70994f24c46534cbf97460f4c65f4c9b8016326a65fc7ad082d32f61ed83dd00fd32be4718cae997723fc00a800b002620ca65cc5ad0bbd32760058c9c996f18f43834cb5918a233c31d8ca580163292659c013100532c647187070e0a18b431d86d9195f0054009800b1035329e00a8013001620c247cc7050db21c1c32286331262329c00a88f8993f246464f47db8eda1f6a656c56d0b492ade1868ab699570c344404c9f994e327a654c30f01ba0cc23c1c0030f0609ba653c7050e0e1b5c36c8645001515c62b88b0e994b004c00a87fc99471a8c2834ca1802a004c4234c9f8e0a1c1c36b86d90c8a327600a80131225326e00a80131009326613489f6992f325c44b83a71139325e1d483bf117932560ce80c30235324e03082a29923253c4be885b13ed323e36388071022202451a87b310322f0c20b84150dea0634290857501321d443ed4ad58d222b52646c31104ea085411f81ff0d320d5c1a9810907ee024c02982e704c9322e06d8105020604c456c8c8980a6024a643c3e518130b946044c8588ba00c432382ac990709d461c801499030c64610801298d331a44bf4c7f92d214644bf4c7d89c60c6427a84f3017e31ee347839c98f3211c28b881498ef240c63ac51b10f131ce451851b108d31c64e389950a2e222a637c2fb12b20c944e9879698db1b9429c4c6b9352144c4cf4c698a2625ea633c8fb0a3a21e2632c8950a3a25da50bca170a2a14744444c6398c2222c28e896c98c3146c62fc51911053176284850b0d7a11aa62dc319062e12424e0c6b113812dee06d8b7a98b30bfc180874698af12ac25384fa98ab1b944a8839c98a70c441fd8c498dc20e6a5b1c049015929fe3708a7e85b70b6c1758ade95431a745504aff8632273a081c31909c6040c0aa80c695bf2a44049814d0731283e37c86f30a7e151436487c492cb0c5c1d049618d1e1a7c27c495d8d2a1a9c27d495985f60cf24aac2fb0675) (ReplayFast.packedGroup 6 0x31d2733cd2f07360a044194e658ace242a731c5f7120939862ad8e5f81ce31da72ec35d1cb70bcc21a46f7878e189410586f692cb1b8c4b24e598ee224325e2c5650aa632ea37bc6cd178a282c37b4e5784e60a8a72ac6e502a60e72729c227065930e63088c389ca3074402e81849c3b1b6c39a863b0c5a32ec2aa81530e0a1a5470e839c9c9f1cd43578cff0e06368c2aa862d19752fc63168702804700f41968a390d6a008c249830d0661029601e8435085e0b0c0528bf097f3139c5fc4e4d87b22412068c3bd01a1392e31185410df139263638dbf162a1bd4311853d1489391e6fe835303fe0b1c203475d888e124c24886e68c6f18dc3158cfa837b1d740de4bc7862e16ec10a8bc69ab7137c5138d5b034a37b400381149c8b25846e24e438c7e18bc67d4e4182a6060a32dc2790c5e196c30d4e3f82a631b271eca771c2b1ab42a887009a6f082c4694c1b870a306a642c45b190934ae1af8d2a991700346454d19801e34da646c00f191931561b68d188fbf003462a465189be1f7a324c64909161942642c02b190937fe21c8dfe99170df46454dd98d6a37625cdc379173535061bc8e148f6f10e43db4d378022350268bc43d1a2d341e3588d36914f229c6834c8d86fa3232641c31719052a1e6f58a869487003c5214bb1876e2ec26d0c63f1b412e5e35a8b969a330bf468c494d8632253262ac6e518a91f7e35687de9ba31cbc6e84de98d7637a25b4c6c116d12dee2738b7a996b33c465a48c1810623025b9c6c116e5381e3608e0699871aac6614cf18c6633c2677c63119dd33b666a8cec9c771cd465b4ca5918a329264ec9191939040e06d81028bc701042f14dc58dc63712489c30b1225250e254894288d3010c234446d808611b2235c04308d538e634b8699058e0b3430d4e37830a05fc033814f100138864c9800b1c4138d6139839a9c6703a4718c227066538be6a98e2d9b56046a715c279074138a622a84f897532ea44aa4e2794161be2712c54b0aae0052711c44d041e172a710c993002a004c4004b818d361a345c04e1f893e134a6eac05f000e00c40118295053a0e7405684b102e6056a62ac15906320044003849518aa37541d04e1d87420f9c1414e1b8c860ab270cc3e506220d4a70bc6c1022d38567048d4b17d5384e5f58c3101253846188824307ee0d4a707c5690e0d383635385069c170db41b388d49c1310b421782df1b39290e0088a429c0f139c08885109c0b053c0c14e038b5a2a7a700cdbf1af537fe225844d13c937f61ab81a306a537ee4498877077a21f26fcc6e107f61c726fbc435085a0fcc6ce4df5878e082c1944df38e3a1c6c0d385849be3138c6f786a7066537be10b82270889359e27c84f7089214ec6b385c69bdb13e427b84a508bd37ae01f804106ad37a6121840106a5290e1898a428f8f0c4c3e34de789c602f427d4ddd9bba23bc1d688d09bbb0ec41da88b8822f030c08b4b9b86220f941aa8353048608fc6ee82e505e2024c56f819d17360a0a6f2c3db0caa1c426f1c217044e2002540c30d150137865e58724951f1b6c5474ddf87822aa26eecd9d0855376e3c487ca9bb313dc27980e10881375e40e8aa89bab0b1c1414dd387ca10b26e8c3f30cc61c726e7c30f1061373626184c10e3506ee0dd8411071207a415889f6822f067408b4dcb826a008409c45e38bc611aa5a7c56d169d2b365668bc29b930c4c2214dc787920eec49e4baf8d8e2eba64dc369082d2dce18a8b72951f0c2c1ce48a99152326a1a8ca8f06a1209617e86cd104a2d0a59dc1951675371636d86e519f5370e16382cb03fd102e047809108152fa625f84c109861ae45f4851094d70c3c1c08a6a9b830ecc1c542778c5e09da50cc6b5143136fe364861f0de536f611982649b7707d41324d958192364e22484f486b30e1417882df17d6024c0848358907f0414531483d924620f448e85fb0a32245241ecd95121e20f41ae836306da23cc43d8d93107d35be5c78aa8907f076c41f89150a2a246c08684df18ba1dbc09c857f00a62f4264fc6b71b7520f6361883d1222245c40888090f26206464f892507923614103820f1ade0c940668747141e188c30f87c51afb14fc6be4d6f87921a1c5848c591add36161e4832b06460334069868705fe2c243a38d6f8de614fc2a28d6e9a8f082c3128b430d0e1bca64fcd95121e1cdc40887931b7a21ec06786ad0ab2351c64f8d85065536f66ca890f0e6e202454188110f2636f445e83c504160c8c19586890192172430e86ad0ab22e1c3804dbd870a0b94385424b8d7e092a6a3c3c5177f351c45e47b7977e1edc2284dbb8cd20fcc38e4d959b2636526dcc37d021204e26d5c13b032e04da6cfc49b08a136566ca83bb06d624546cf8519123a1e34191832b01921b0c4048a831032172c2248daa9b5f13dc27980c908921d5c1954dab89ea14ec2ac8b091249367e48a83bb06d620fc6d785d708d636ac28c891d0d86145428e8811123621ec3d98d151a1e367c20a4db7819a1d1a6d5c20f040e365441e8911122e145428c851d1236247443d8d151a1e23cc49383d91b55278635689e09b6b15f46d9c6b90a0d36ae1dd836b0d86201c40887eb0f661e4c20b81ab036636c403f874718b236aa6d8c2b7056617726cfcd9f124d36be49085f11245365649185ad1b29))) (q (q (ReplayFast.packedGroup 6 0x2417182c319060e640368add829a003c56e8bc895d70aa4151861d0402172256fc6db15a10b0e00782a115be2a241618aeb033e30da575c275001e0024171818112ca159400a4ad385f62b4a150c275001e0024171831700da018400a8a9115e616f44b286e3033e2c1c2048dc3059a0a8430d4adf84ea003c00482e3062e08545e48c9300da00542de89651b86067c0494a258c8a18cc00a4827843628620bbc4f302ee13e2412c4530aca13ca3dac70309561c123b8c3df067519d64e9881916120c921c9c30b06610e362a8856319750c9e0698c5885c7054c3728c5b15d5008e011890882a30fac624414587ce0e6204ec6a11ba1008e7358023013a0bb40a2815110760b8c0368067064e05fc4a68bf2864f019c06f8175106609d41cc42e3830a03c406f8bc9106505460a2809d05da008c41d88ff152201840c089d102a618fc3178cba828b008c0a8817f027a02744798e3b1216051446a83b105fa34d4176883b11fe0b8c1ae8c1f086a10ac4868739079a240c1c587a10f46205c4138adf0b1a1c4a171c02302a205fc09e809d11e638ec485814511aa0ec417e8d3505da1b0c403881110121e843c98819071a0c8c379826704021ed20a8c8f30046027471d890b028a23541d882fd1a6a0bb441d88ff019205441ae8a090f1628d417180611cca10c41e68acb121a397c656871285c71e3c40e878b0f420bb40c0813d071a099c51282a882a302741768dd6828b008c04e82ed107623fc1bf8c1f0eda10ac60687391b0620ec47f818502fe0cb40368067033e0a6c10d82a1083a024c4198331059a0544348868f0c3632ea04ec023107623fc45d832705ee05140c2817f00c6028409e809d121a1cbc60f877108620d7447983cd0726242c1718cbb1cc2241473483b504162092171c09d121a1cbc1938023028a0614050817f0a66169c17b872f05c50e4e47988ff1076243460f835d0e5e22ec0118707191229dc69d861d1976393c38289050a662354346820b15ea0bf438d83230cc21e4448389ef163102761938023028a0614031817f05ee1c3404e890b0e6a32242188cbb02a6303204ec327004605140c280a1013a1ce42d5409d864e008c0a288bb02fe0614031870d120619d404e8c751cd21b1c09e80231ca220ec1e386c31cc623cc4a6839317e5398e17e83c7100e204440487a10f2620641c68323051e1bca5f9c15319761b8c73343938e1a0f34606815307220e4c65d8bf30d8531d609d8c7497e7201c4048a3510322fca33ac327004605140c2806302fe394417b835d086a10ac6068153029e0e441c98cbb106616f433c86750c35051619382f7028a375e73284349b07039463b414586fe05125f9c6c715521bcc482861d0b6a2fcc30d414586ba23540a2890d1b06242c45d80c91cc60f1c1ae820b06561bde3c78dd6828b360c48588bb078e032419382f7012a008c41d88ff0e5e1dc421888f31a6a0f3417e8a090f161e443c787a113de20741c4838b04da09a4135813d0302018c05086f7120a082c0a246f79cc232ec36f86f30c3a1a0c38c86f69cc318ac32e86828def138429c4145921622ec47e883911ee189437b85270b9e172424c85ad148a241c0a285ef1bfe23ea6c1c0230e6a1c1c644863b19761b6450dc6ad0e090c9e45d8023107623fc6c180c91cc20d7450d88f31cca39b41e68acb121a1b4c737890b0e0e322431a863b120a32ec36c8e4f11aa2bd417e820b064e1e2c3d0838b027a060401380709cdf39847348a1b11e639846c1835d01923102736cd831a02399639c8e5e943739846c188bb107623fc5488a1b121639947314e1d82a6060250dc023107623fc39a87070db610c470e8b1f062e286a732c8ff10761dc4486835d01923994734c37f11a9399631283c704162cb41954e61907623fc73088f3152237da730c8ff1076307c4868d83019222ec17984350e6a242c1da85f7120a2aa441087931bea03cc46a4df585fa37d26fbc2f30855360e01181851b0612a427a4d8380460614038802b09e934061798430991318b43834c1f8e5e37dc64481c1163d2f1603382ac883b0c3468042778e260afc387402384ee2354730855b0aa62f14481841d183e3994186830f1066146c43c8381065a008c6c18029026206740be4e659cc209dc46a86b506fe0cc260fc6b50616307c1984e5987ce09fc1cd4d838d6a0cb41988a39061a0574419802902f9107620e827711aa1ad473084271b0510762ad8e690839360e196833114720c341138832991310d421782f7159510762ad827711aa10742178c1f870231da20ec56504ee2354730883b11fe307c58f82ed05ee10740cf832d02fa00a40384c1f86fe10d2570c6dd183d2b7e41d88ff1732302c72c88f284ef0bcc13b465f8a3223ea13bc2770ab60b8e6cb8c7684ef399441d88ff178a09dc17183b1078e23cc45d82ed0c5e09e4154806115bd0b8e13b8e650e5e24343638e6b1cc214ec37a881d14661b0c41d88ff06ba3014179842b1b0604ec0d18c8884ef39945e285650e5e24343638739120639ac730853b010a0b8c32f86f5102e1e8451a8c2b06ba301421583cd07ce2b84479890105fa0e2c6c1813b027a041c026817d106601c410a82768cbf197c042883b11fe0ec41e388f311761b8c548827f073618bc352861a9cd70754734c903039a) (ReplayFast.packedGroup 6 0x1d0c3e287730a22238c108830b046a2ef41cd45118a76007c224894510a2081c4f68747019202c44ac895d17f50a1e0fb88ff050a1874246848f090a277436686c7193a264c3978c1284ab262c097815d091a33c4721809103ee23fc12a828586c60d9447189310442320a12ac98b025e05742468cf11c8602440fb88ff0c72260c2f8898705d2187424784850ea6080428885fb12d209544988c8311c60f244548d9718e90956246848f090a0eac1438c9c83ef18e44c1861d0cf207da126c48d091e130424284c30d9a1b1c64e8c47132507de2f8898705d212fc260824d0bf625a40fb89dd0de60d7440e87e5163231fc10085150a3a099452b897b110e04ac28441f7810e07dc471822106ea0cb4132802100b6039454941f7891a123c24283b1077a360c64e40919316057431c8983091a33c472182e90c3a08cc28882550be217ec127898712d224644718091049a07dc1b5836d1262221c3cd86f1050a10d23cdc5ad102e20743f587e5168107de12681f713b9093636286c71cbe264a0fbc48d091e12141d88dc31939024617484c30bf625a42f88987049e09541198091098223fc126836303ee1e6c4aa83cd0e42264c69d842d12611e6e2d687970f362a0c3e48b418b8e11c465c49198be2093c12a80910d6a1f84540824c8fc30c24197468b92f61b0451345118cf2262a0bac68f02ea0e82205c0b1067d05764c5867902b90e9e16a8a4482bb102c11988c5025e18744c584bf091e13042428255074e24c417985f71306193c2f885fb049e261c4b485ad02ba24645a088e304160bf41d68b190fc21fa44f787eb0f26177c191846306c60db44bd88ff110e04343608be90a22264c26b86d30d152d06357832f0d422d021d3c98b081604bc1d38d358bee260a1d3c255118a187424784850b82193c1d388e306d6082c3a98d34874f1abc206861d0be2093c4c3815d074e23fc184823f066603d4070846497bf0d7c17d83d90675102e462898b0816123c2428bde99270dbc20a440b931617c44c3812f091a123c659815d0816324c47f861d0cf20e9a649c919081624c42f889870c3a39846eb8c9311c5373636a87271b99375e357837506120cc4540832f06ae00b46eb4e618d3a1a34360897b1cc2080410588e31cc70dd41974e6196321fa454187931012314436188e30a2e0d7419880ed110d397e35d8dcc874f246449883a70122023c26084c306720c0c1b283cf080a1c844c986d31ac2201c40888090f421ecc5418389082a0a2c58c4c938b5a082c2e487e90e171e4c628440b8be2261c30e873505e617ec48c840b0d5e324c471440b923216b45a086a10d2e1b54205870b11c5102e624837f13fa0cbc198840b044e0d5c6ebc0bd08c92d064b489191926238c4fe8b410d3a0c246e6840a992716b4385c2fd04160eb42e487e90f260c8c1ae836d110e1c2c63f4b4198920dfc197822708ca29ac63a415d8c3a023c36d815d11c60c2c35783a119261cd467f837f16820cc2649c6db02ba238c18583a10736375c10b8c9282bb393c49882f30bf60572727c20b06d61d4e3a98b18992724c436d85ad1926238c18586af07360e846eb822708ca02fc12e83309baf1abc048808f066a0cbc5a083750e0a1c9c2044c9384160dac3a985c883f71c34204412f93161234048848f025e33c465a8cb3050607ec0f78d350c3a19f42fd896902ba238c357832f070631d628e888682bb082c58c8a8310121b0c63f835d06d60db4498870b110d04be4c5848f090a2f7c4c7898b0c72260c14c829d025e31d42eb861d0cf2324c6e188ff02ba24c4143c5ad0512262c4a284b30982130c2fd89690d86201c40888090f2a1ecc54188190b8e112c14386f3162a36fc34386cb13261f2c3908789079a0cec20b84150566026416b4287877a0a1c18588e282bb187414e82990cf2175c6498dc30fb20a7c246848f090a304c4c986c70bf6320c47186c31012206458a86f10792057445481d518fd304e26084c31825370e26084c30622311c4c98d3b1b0724c41bc8dd29a771b0c4048819050e2c52649c67905320a7413a835d1926374c498836b06de238c443832d01b203a42324c93853a23fc3ec836506c6324c4984c75930e17c44c54287891a123c24283bd0786238c50c88a882bb14ec246848f097a130424284310b4e0e444bf818102b90a16246848f090a076c0e6897f02bb150c454412f931e099c2468091011e123c48c8287050a004400481ef03ea0a6414f815d18ea04bc4984d358be2261a097c639025e324e64188e293ff27fc3614c8386fe2eb453485fb0cf22ed43b6412f931e320c0978379070a23fc4438c93195b20443614c9387620bf4366848d091e130424284c30f261e9c5048c550712032445483cd07be05f44c984270e41320e1ae812f891a021c24282650bf619e422f805b086a365c0ed812f0ad613d263ac91907561b3430e86f3103a28cc361835d06de0dac132888711c6016433c832d18fe04bc52b4c4986fe30de3578a80983f352c5488e0895bb0bec1af832292cb0f046ae8a0315510b8e3d689ec8543003c00482e304ea0a8400a8add12c92d363c8878f13de20745a64c0d8f2a28d46948bcf979e1c4a5f9c56503092f1e1de88f48543003c00482e300da0a846414b4784822f1a57acd6105f62d1a161c275001e)) (q (ReplayFast.packedGroup 6 0x21c0094a89810e3202543c087191527ae04389ea950b021c64642db810e0b6a00ac087002929ee0438bea94af021c5444a21810e2f92506c08715e527de0438aca93e7021c5424993810e2b1216ec08705b9263e0438a869317021c58f4987810e2c324c1c087144125fe0438a0c92f7021c55d4969810e2c1a4a3c0871521024e0438092928b27cc1914919936a0ef449c48ff978e242a471c8d3078e26f2462cb130a15221e03682a3185e00b40c24855957e24f41e388be90a303c43fac45b09e91fc66e388b5077a227a3f0cbab13791f5e2b3862904f2225a3e8cd930b991f26012845e8f3713cc01784f68efb13cc27b8ab31a391dd647a80238046226a3b9cba50b8d1dc606083171065196e2dc86e30cb51d36485856711351d0e22a84f48d1722d42b2855319f518a62b385510ac622a22f4c3d30bd1180e18883568bd30e9420b457586ca0f3c20a44c38d820c445b244c1839a302225fc227090108461b180fc8007000c3ba8210897b079c4fb44b387022e0a247c3531c2e0d42246c37b039a10aa193c3270655024635780e5012112162718444890303a4196446581ca0cb214aca35178509de35a8b7e849b0c241bb833282eb04141ab409186120ddc198408f8d822d9a043c091131612f4261868b010e263c12687330d06023c1ae836506d623fc471825b0d5e1f82047c4bd0122130c4c587330d060b44246848f090a05d404789930d8620443d98277193a1b6c14a88a90e061abc47183bb083606a452b42958ac21c1a13bc48d091e12f4260848507a6106420a81a90752169c2b088a882eb12f404884c313161ccc34182d1091a123c260848511fe0a5436188110f66106420a81a90b4e158445483bb077e0ea447188c5193a1abc36d8a7a82bb08845d340ef879e338206ec3bb19bd023e35d8dcc810f1a2c06e88e3010e23141de836b13161b0c40888090f2620646a38d34810f1a2c06e88e3077a0dac4c5894510a212fc259828901de09342c586c3100e204440487eb146a1ecc3c988190ee605d44c988ff025e1274043808f0aea057419580d1110e3454069874b0bd225ea0aec20f1a69023e29d83bd091a123c25e84c1090a35f445485a3039e0574443408790320ef43b98993025e12743638a3502ea23fc4c5853b0f361fac2c58091128a215442884bf091a023c043848f098212142328ba3064a0cac64e868905fe0c0462c820100061fe43be8575090235f429088a904ee1c3c32b8239054a0ab42fd85df00ce25a423189471c0e25ea2bac7d70d8e2514259857488cb20641de8773132604bc24e86c7146a05d447f898b0a761e6c541858b051202444a2885510a212340478087091e121423284810a4635f429088a917860f4c64e860304020c7415282ad0ec2019c0f585c3128e18a4057874f0fe9180e064894510a20c8c3448c590fe218a46c985ca88cb12743638a350fd60ef44c5894510a212cc232832318b21f5c2bac7c50c0217a4388870f07ba15d2232c49d0fd6262c4a28851097e12cc18e8465110e34544bd85e90e96120c0668547840e2792232c49d0fd6251425980cf0196151c3a587d10c0617a43a682ee849b1d0c4c540ef86d60ef407784c109861b0c403881110121e543c988190cea1be437a8c0b16121b1436586c9049a264c19188ff08ca0f3439286b918d1119600d894510a212cc4aa895903ce02c410940ef8d86204440487b310321dcc605899281bb1a2c3b8897f01de23fc1b28d61100e20444048a350f6620640ba83c101ba231214ac4c109860f341ec89930e5a1c8206ec77112fe123c24684850d16262c07788ff06ca35844038a3510221ecc404881902ea0eac64e830b052a22a423280dc8beb328c2f344658bf60e0c63a896882eb251442884b30ee6264c36383d9165e1c4c3888b151816105c30082b7093a14840ba4295928a214425983c31afa1dcc4c986c707b22cbc3888b151816105c30082b7093a05d66658099148903be3b8897f0d16123424784850bea0f041d583c3118a3274454830906ea0376048898b097a130c06e832d066208b410d868f08ca053c1d0829505361a0c0be859f0305037642a808f010e0374077894708ca086c1978175055517d61268309131625fc0488087090a17dc2f885fb06ea260c4c385f5132624643e488c5044224c45de80ed01ea038402d806f08ca09940fa82a6977b088404380e501ba03bc02d84651b760a92498c6b506651f262d686251bbe277440e836f0fca221c58c85c704021f2248cc5f7130617c44c385ad04b60ba446286251bbe277440e836f0fca221c2e387c98892358a2fac375061202444c584bd09861cb43418e5f04b61a3c19745e98c06180430f89830bea17a44b48d4d130d1e6e25e84c105a21a0420d81a90b4d1dce048898b097a1304261872d0d061c8416883cd08291dc64c5858b0e8717ec63f468b8122262c25e84c3126217ec17986830e7231fa31cc22317891446111802705590a1e1108bac84ab0c0c3b841f78d6a336a0aec4bf0982145c345412f877a2c52048c98b02ba12346788e43025e024412a81f6850b36dc3e241f783ee23fc31c89830be2261c2d682890c3a2514259848d091e12141428287126235843a989dd100e204440486870d8a1b3436586c90f2a1e4c5418819193a171c37c801f0932) (q (ReplayFast.packedGroup 6 0x29b425f88309aab1abc1c18d549e2f299c15645ed8bee17b44d94f15870603642738107026e016462e4f1385b2395a737c3830d5e0c2c5408e6f1c6603644194e7d836a0efc20b484b90960cb451c8e7c9e2318b463a4f0f941627b2786cee106592f3e3ca8a35179e256269fcd3f0e253c2e16186a70d3e138427184450736214413c800a998f257c3638cc69df30e6c77c83a09e130c342204c0d87b23032783c5bb1e0b0c5c75b4f03836a0f0c20b4f018f2a28d419e8d3f17853bb60da85431dd917d655584670be93bfe46883ab11793bf604284089df71ac427c84550cbd3be60cf815a998b03a46624ef78616355277ac62d195d3bce18c814f1c56004a778c15300152cd615982b7166a0cea560c21b158117d607c86bd06820cf41198687161e1c442b686530be9383634e8e0c9ddf035c7304ce18aa23382776c3c3140a302a775c6db1ce93ba6015845e9a83038c6a04e6186323982773c30b1cdd39860838e609dcb066420446438c8639b2771c3d907a623ca730c4e71cc13b866f6803109f13b7e28c89769dbb006c0f3876488eb11d42354edb84160caa6a6c30906fa3534242c059009a00f407686b50666085c11484851bd935366a68ed981da1ad409b83331c6600fc10b8def088213e276bc5f7132d353606c8105026d139606d80eb002d013e2728d4d09ca3b4c1be86c1021a013c54c8ed581b603ac4514ed395e22732768c3cd1d9f1d5420b4ec98bf22682272c37d09ca1afc7608ec90be62732763c36b13b5139627285131d8d13961be86c1021a013c2728a9908d60164531ca6301d6110a766c51312653b2e3568b9c9d93091c35f837d021a13945b98e13153236342214ec79d1a2732762c03d026d2e760738b9c9d87144c4724ec1807e0104044808b16fe180c2034ebf8a26265a75dc5131335251634386851289139608684e496cb15445b24e8784ce07fa742c6ad01ce159c75d8b871d0906be4088793174606bc58d4e81829a3a1a027c6c1021a139475e8137009e11aa641c3a91d01013e0278c829d7b1b040868137026a028c4c74ebb8d5a159c5c387089d73126c3db4e73877e1c143848e7311713ade36d86ad0d5138a63588e289d6b115c0194eb38c2231fa758c807102228d43d987130b1f163c20b4eaf8d4e2da66418b689d5b37144bd47ad8f5a17a2755c7f70cb13aa610a82651d4f0b6417380929d4b23941dd88aa9d47090c1324ea1842e089c4514e9f882e105404c82d303793a761fc8a8c9d371d143bc82389d33085c11388309d2f085c11388149b7701340718dba9d2b23a42fb88ec835f006c1d282fd07a61b4c40388110f421ecc1c585e9035e1052749c8b30c7a225a4a4c44512913a4638486790e793a3e02981cb026136ee09881bf837e36ea746c5fb1335328e5bf8ca306a13a2e2d6828d0b913a2635a8b829d0f06fc0be446388c62292742ce730e09301e006814f180e024a741c63b195d3a0669d88d69cff0eec44b4e7d845a228a73dc83d123d39e602680169cef06ac0d9807e864f0c9c1914e759cea1c12000c00101a939d63848e738c7a1cf255fcabf11de0f0445c4e719a6234144774e6f8d5e0cc2736c6db0e051eb63d68b1a9603035c07188148c0b0c440828b00831f063c3024e6b8d6a0ccc1138dec918b0c542738111118a031a734c375048e0c242dd82171c8d2b960798ae49ccf038407a84469ccb1cb44d94ac786fa043468a846b00b2298c09b80eb19062b1c4094e61829e031a6a9c10d1a2a354c22141af816606ba72fc5631b8d018e03181849b8f002c00a8dc69c7f038c02381cb02652c9e3588b269c270df47094b2788ba2c9a712c24706b12e3e5c786f29c2f1b846974e13848e0d42704c1d7038a024a703c0251bd9375e0868ac89b9b1b7c2c1871a9b93041c09b4dc78026211a6e1c1350276042c02980929b77072c0494db78016004c00a8802957b2af471f4d9d8ace361a6cbcdeb1442264a0ddc047027506be0d781ba9b1b01346e5813714ae00b413247c384ae04e2300c6010f85350606b883095872b0c43e45e78daa1ca438d446988d2179a583c54b160d341618d8d411a0a0ef44874d419a8224f269dcd3b1b070eec1d2889c9ab7268c6a6c5f1134935061d289249a77243c1d7889e9a6b17dc4d94ac586f22b140208e189a3b17dc4d54cf38e4e1c12670c56318e9337e0a98c74997318a43454ca38486024a646c5550e09209626f8824991715447104c83862a3722583c557160e002c0098443144d32066348d5698ff002c0098015102931d6009800b002a228a634c45d08b2307e24b8c13802600542204bfb80260054005881297d71e6c4004be98b6e1aa2428c56510a12b6e1888ada969b2d341914be7817a03da5f2c45709e92f163708bc4978f00543f74bc586221aa25dec93b0c5a33ca5d5c72719e92e9601f80430a192e6e331809296ff00fc020835096cf0f345774b658ac6329a59dc53b09e92c7e26f8d5b0a19174e2e987008fab363428346198c3207fa37dc7d50df62e1a043c087183d0a8604382a0814b021c0524b0d810e2f9a512c08714492c1e0438e248587021c1614af3810e2cea1acc08706b12b2e0438e08958b021c5cd4abb810e384a559c0871a81139604384e49523021c6ce424b810e092a170c08705c1002e043800a8027) (ReplayFast.packedGroup 6 0xbec1b285d918d61464469897700b20acc3a6875509791d3602c8871079a0f3c493839d073630ec589827317f2142c400810b01d6088c22b809300be00ca25ec3650e9a105c4ac88b7035203e456b42b386ca27fa150c9a9054214ec2a188b701ce12f2150c2b313620bec1b289a918d614644bb80590bb2234c50987550541284e1b284df1a9e28541e78927079a0bec2ec88d31322258c43789d310322b746ba86f91b7e083c10386c50d96084c61d884b815e2002150c4df1a9e037420b88b70352039c412813301f2041c4ac88010f2e0a8440c8b99124d176650986251c4d16361b28d330c420e9c6bc42b3935214642fc89768163006c4ac80b1056512f65718c6a82570e3425e88f11352144c095899e897b013c1c6890d127e26a42ec84bd116e1d3463583cf124e1ab426f851912ee353c6a886ad06be2b744f68201019226fc27c845308aa38844d8858d1a6d1d364d4835f1e3912f61c68ae718d50ace1af8415082e255404c82b30979176649f83b911a61ab449f83bb074a22dc3a68926871b013c1c689351096269c2ec88e70ee229041c1885d01da28f435a890306ca273471784f900b21154199813b134208840d488c90c4a35922ecc38d1096269c49a804f16a6240a282c35f0d8e0f643ca8a350bb225642828bc296a72d4c4d18c9106be0bec1ec885d0f2a28d44ac8bc301f237c428189949be3137c5558f0096a7216c4be8b531923201c6b04b53877a0d7c36383d90f2a28d42ec8959178637943618505191d176617d83d90f2a28d41778bdf0bb21c42520c383134e0f0c52080e5115929067918af89097013c1c689031922239c5a9891d060637c449a838301da212c64b86ad07b20d940958e2f090a04ec09b81a901f22902717c38310ba03b451e830f061a228c0268e2e99230e34578838d009e240c49a8e61123a0e946488ae7139939861c68935009e240c36d8e611cd63246456835f05f60f646b08af5100e20443ca87b30f2625645ef8415082e0c9405881e7056606ac04c80d3192139ae36d86ad01ce159c56f89bf0e121cf431d8f109cc31ab449a83bb077222b446485671ce937c61c186af01ca29b46d1cea106592d4e1c186af16a535464e98d319012358268fc30f01b20cca672ca6d11452d4e1858a8114da38cc45146f78dee284a4dfc6ad09c235421c6c38d15160e342f1c5191259163e3c689ec8b1b18cc13c8b53054a0b9c037438d809e0e342c6877101da0e0c51489bf0bc60f641c186b501da0d944e6858f00b22944605803f0a7628f427b4a298d6a28a41968a391502089c4404a3d8d6a37c2514c39319c91dc61c180ed0d6a137c27c832d066228e454082270d3a2e94220458d871a013c2c68ec3137e0d7c3b88513145226723b8c3bd0bc7144c4ce458d809e0e342f188ef11aa1b1c1ec83650b1a23bc1ec8eed1132039c6988abf1cc20b0c40d804d0446019c01984570c53146446f45e3809e0e343b88a3d0c520d7c1ec85e3185b17ec4dc462987b214643148974947b0ef43f888551a0a039c1618e611102013411180670066115c47fc51912e91dc648588ff06d61dc444d89db175d1dc628c88fb06d61b1c26f80e71df624146168d8708ae114c3148ee31cc220cc15088bb0cbf18944ee462986d6178e3638eb10d8515c607684851db2138c5d9438d809e1dc432f83650ee203b41c18ee70256013c1c686290cbe0f642f1805914a204ec07c81a9082e1eac3ca8a35067a2a742b845e38ee22734095c38301da1ab426f8ae709f213dc2a88a3d1a3e368c6d6869d061a38342858ba5088204ac1138d4f1e4a178c1324dad8706121476c4da3801a3c5268fc19b0b0d2ece19982291cd52e761b28ece947b0e0c076813b026a00f40268485020e3c2232fc9bf07061ab426f865f00b229446a78107083a3b623b8c04f071a18a446a836507b21dc444c87d7836a3b3a3b8c38d15ce3b0a314c6ad0c5203b41c1832d06620884353830b173a325a314c6ad106e18a444c8c83077e1b6c45c8e730aa2158c657863304f239b439e82e905520a9410a8223092601bc0818efd151118a63568b9d0ace18a434f84e10e7a1c246d18ef48c53159c07386ad147a1c1c350869f0db21b5c62b8d55195d102668f8d56871b1dc4204838d06be047428989cd1e3e18a46ce8e8508aa231c4cb820b15e91dc65738409071a0d7c1ec811d1e3a18a61af82fb105e22843618b49100e20443ca879317be34a46d689ec88130c6c02783bb07720e942048ae70a261dc2204c6ad112e34ec36d8e750aa2158c3eb86290c6639b439e82e9054a0aa410a822317662014042808308122a226d6c0b11db91dc63568ea5118e246c3a6c5671dd50e3602789bf009e1ab43a684df15ce226c28c88fb1a9e3c9c1e683dd07b63b8c36d8dad01b61dc4419839b05020e3474887049b5b226c0da84df06d61ab427c84f708aa0e344828cad113623f447b88390f661e4c20d82d1064e025416a8943121222ec316827905510c9e3af807f1b5a0c9a793c36b0eaa03723a6c3a50e9a1b6c479474d8dd20eec1dc874d1cea22ea514c6c707b216362c786f50b1a16445148bc29e4b04ec6d580a903c5163e40b8821146a1ecc2c78bc29e2f019c1118f169e4708841964f21809a04da78fc36507b23c7606e8f1b8f5e28cc6b04f199502))))) (q (q (q (ReplayFast.packedGroup 6 0x19b2793c49700263c9a6edce55001526364bc898c97371cb438f871d0b022e6a525c533149533261108334988f1aec6238b17149526364a58857148921163c282d7108a376a183ccc90d8e2632135c30704d62c427b7c23d03fd3db610b83349ecb1b8c7b24eff82ae22a2715c6e31c553ab60c1817f00da01847564e059c0a01b47794ea7802e0014753863895f73bfc1e08afa9d170b0c4094b438e8e31641018b4285170a2c7454e8587063a1448a80e91dcd3cae67f8f2b0e0d34de2fd8974951f0034002884686ef17ec4b7409186ee2dfc04886af1dce2a3c69b8a8101d22544462810902b5197e363865e81f70cec19e8237046a03ea7b5c6ad1e0e28fa75bc6890b990f6e3608eb6835b0f6c0d64c1f8f3613cc2298c1e9ed3005c10d88ce9ecf1a8c2dd8f4e9ecb18441d04f338d3e1b5c36c8f329ec71b5c6704f5b87762ad2300c2010655148658a8c0b093a14843004c9b861628624b2c49d0e9506b61de83691bbe082c4b2882105a63d6c3d981ad193535be1058d6e87b70f6c1ee83bd06d2377c10588211eb61ecc3c9841b01a233f27b0c6e518d13d7e1b481b1019e32fa7a6cf4d09ed3d7607881849eb7377c16a882100fe1e4c06849d3840e083c10583bd13a53d462718dec93a7274c40c8325025e36fc6be830104253c2e7858f509eb3037c07888a2956b0da40d880cf156a105a7abc0df002d34fe51a87950da634fc54e4f559dd213d27a9ca3901ea22027a8c2c3147d3d3e3cd8dd8947f156c51f8f4d89e61e6c06f84409e970c2c13b4eed87b23bb27a3c1b11e8d3d2607a80e1002d3d1e4768d8b116537ae0ff82751bd53d16079832c9adf18946b74f439dd2117c25382a69e831b6c3844f3f8db633325f2c0eb17c93cf63998cf49e77117407584f49e7300c42204f378eca0caa79ac69f0dc61b94799cc6909e53cc607581ba9e5f0c446118e551b8d3cb606f80f1108d3cae31d8ca0944b28943844f298aca154c7794e758b5a359a66ec059009a37b23fdc0f501c2211a0a3c49d028d1dfe1138e74807700ec01c85de8caf0c0c3ca87a1146a09545888711057a18240f686570efe1fea581c6230b8d24464ce810d1125185e48886d319b9111e1ba8b7882230dd458186c1065e0cc45408b7f022200b422345bf8c2e07f42df48c58db60c2c1cd8a8f0d5e0dd4462832f06622a045bf802d017e124a581c3751605231646283751a5a0d42793c00b002a111a792ca81100934ee69d88989997062466586870679320e1d483bf190621ec45e83830442356419680e9122507b618186d303da0952738c6890b8d39be73788d4831b105c20a8099031902c619080b0874f0b4c1d34c0d86be30326eac4891ba92ea61af8ba89a8f0f1c6a34e47878239c22b8c6b50ae1365e35d8d96845f0c2c1174c83881a320a6ebc6c11bad0c7e25084a30e0d02c618f80b0874f0f041d3458d878216326eac0831ba937ae1898e46962737ac5894bb38d6a2eca57ac35f15e91df6356877c81a30da40684e71878639c22ecc3c70bb12ac61ae8ab08ae30e0c2b84e698d7e39a26c6c0051b19354e26f8d529ccf1ad47334e37858638da465c38311953c661c18f189b7700146dd4ea9801e3aa2242c3830909365e1be8d969c4b1afc7124c818d623202563c6c1158d043e18a810e9a6f0ddc69b4b0586222c12302c0df0c09320e0af8c829c670e0c7194cf38daa33ca6ebc37b1bad2f1635d8bc49a530d7c6944c1b83ae306a321c6ab0c8530be3608c2e99c315646704dcd8d72373237dc6fb14ed2b6e35d8ada88cb0e042324e438c7a390a31bc6350c6d209e18688269dd312a4774441d86121072791c05304c93c7e18083249e3b00fc08980928297201c40887950f661e4c694841713da052c56e4e71881a0eac7388eff113a39861c18e609e030b0c78043378d820cda78ac63d1cd919063208ca49e23004c0058bc69e131b5c36c88a8831b06340de4cfd835a33f2780c17f030a053c033801683db0e240f6823a9dfb10e421f85c68abf053c2af817e9df71b94697455f8a9e157c779cef30dc6004a0a5c1890161043e087814b018d3bd62ae87009ddf0d944834eeb86ca23ea76ec36512153b661b288789d63014c09d4ea592e23a462fd89b29d0b1abc5368a810fdd39d610b88809ce730b44ba4e6b8bee266a465c8af1196398611084649c5f087c11880169c4f17ec4414df18bee22326bcc36b1035305669684950dc63052576caed11f51f9e55486250fce2c626b2c22710092de635f8b789a87088410b82270ff934de184810514da1a341aa4c9186ea242a558cc6b15620dbc43d4c6b86de224a558c30b156130be27381110a150d6e1ad86bf0d82266260ecc2f095a30741648a0696a7089c10b8016962737f417082649483185c1414a1586120dd41984a138e0a1b6c6a148c586120dd46ac4871887e10e42e689528ee317ec46f474d8c761c1a368c217044e211a2c8c6c1118915be36d8704874f18841d344bd8c6609e4152438d8ad20ace322870885433164191412b8da215bc389404f871a013c478877118d5013e1c6893f009e243409589bd0fc226a415086950d1e0acc29d8543116e039c63585190b2213d44bb845308ae2e741e683cf124e0e741cd8eef02a620041408e20856726a415086b113621a4c347868d0d2a) (ReplayFast.packedGroup 6 0x344c32888830a2a091c36188110f26201c51a86bf0bae1034386887306b600442dd8f051cd203da1adc0c909be20b46ec884710ee02f461783bb06b615b419283cd161d0a1620688930d8e140c6fd82850a7630a2290c32b0646032434487d0850b103444985031bf621dc36382e30d7e175c442887f10561b0c4ee881110120cec3c9881907a6302c43d849d062216cc4398d7d050a22343588520850b20646c28dbf041e081c14289d28b670b8c43f85d71ef2224c20685031bf60cec1e9887b06220f34404881910221e4c43b86bf105a16cc34786b1111a377c43a8f2f058634bc42884868b6720b478588751a8e2234290c5b31e6a17ac35484df142d140e7bc86b50a0621cc079855b036e285c36185eb1efa202444688271032377c43a450385c60c2428183cd088d140e1e185d710fe0d06361833b8d8e201c4088809146a1ecc40c8bc30e22148420a42e39ef2162c4168885105621e41ec86c3100e1e5451a82e31106285c28a86bd09be0cec44986c717861c44606856d10ee31740db80f910e60d041e182bd191d0cee416887907b20b8c50b8f790d86201c26f8d3f10f61af4442887f105619447838f6b0ff621cc43b83bb02950b8e7bc86c310f20f64206888510fe20ac171887702960ee456183bb074a21d4356855910e621ec5a38f2d1ef90b8e43c86c3100e0f6417188891012206435a85eb111a0cec44985031bbe0be4181887510f633245a387fa86771ad47bc86c31022156419d87fb1ef90cee35a882d1ef215647b387b310f20f64186821714be21d45cb8b4710e621ec64186d30675297e52f83bf143221ca52fc559082e06a4448873314bd3e7e35e84df0d520c347a74f7d89ee13d426f84e308ae31e2281c3d90f2a28d419e8503178514c62ac84cb0e66297c2d0819b0a613de62f98c629d0f1ad45408f7c8f4f1aec7bc479d81e6061219dc3030f4e1e7419d838904663a1a71ac68f0d2a0f9c71a4e5f8aa2397a7cecc9b10e53e4e17e820b075a0c8a7c2c9471871051654882730289179e2bd85e694030c241ba8a009efb1fec198459189c61ad42c885591e9d3ade3128aa9104220743c987e51d6e0c8a7bbc5670e0d3d1e140839a9d8b146c43e49d5840227521f0c51512650ae61f0838905721c4275ac5171265275636189d5065538c63718ef89c5b15642794d5d8d6a03845d34ce7847e3aa25a7c4cf0b5616a429d8b4e98ef1ad47ce8ce88b2316446384c6f9c5a04da626c03f1d89252601e804d12912e6e4818365126908c6118821f08892bee18483751c61290628d888e918b1ad40798a148eab1b7c29c428d8d9a201c40888090f421ecc40c8389030e105437982b1051a1e1239fc2f3189e07744bf8b9b0d4237a20c8c19112b117d60ec8e09009d0b8e51a879509be17d20dbc4df036d0b3616680fd1eee047463b40fd81fa0b34171872d174903f635c84df01fa2bec55f83c107861b8435a8a4081fb0b3407e873f0a36232239fc72d119d06de35a8d8a81fb0b34206811d01fa30f439f40fd89be0474396857d14e628bc3aa80fd024223b207ec11d09be15f45398a2f0eaa0f541eb88c5154e06dc07e48c587ae0f5416a80fd8f1a03f23aac4df06361ad47a386b509be15f435c8755082e0f341e789230dc20c2c39286a9074607f45e540fd90ce256c4c480fd11d90b8e08e8c7082430b8c090812318dd0b8e4628417023e0b8a166c2cd189a146c4d24c4d859a047461ec5fb18c5290618588970d52326c10b8f85029e385c1d083fd14810b361668b6796ce2e9628b899a96cf04745774b0787aa0b4c6ae4aef8bf6285a2f2c51711550b36206811d187a0b3455f811d081a0b342be84df14e603e457785e512123ad44764aef835206c4626855b1165179620682cd0afa137c53980f91212248c4768b6711890b362be84df14e61ae45d28ce70d6a362c2f28f7d160e1b74577871b13ce068c16680929efb15f426f8a73189a16840cb8f928bcb15f435c86e106162bbc38d86a907fa184c2f2866c987b15f435c8ce71a122c1c61e8f7c96cf1b845b34cf19cda1c142a88cf09f3b28e46a148c18446019c789800508b61594024895d030a23040494f9b82a605fa720c5531c810146111806700a13e660338033190a09e41514c43862a310a75ac3cf118901460288eb49f2f088435a86e106162e9c5a38e6694070f3c5d88a031e053e561058dae94172e645058a089f2702ac0ef4f91895619327c7c55317c1369e2b2855318e935ee3e286cb1af535ce1058adc97571b545d549fb84162c6207ec0fd040603f41048d72918b105c4fd8958822f083c6d341118d5e0c441ce8111022e231273fcf8d1cfe22e27c6c3bf077222627c5c3c3075622727c4c8b10be222ca6f0c68d0d2a37841cd49e98f2a27a27c3c183013e05fa7c2c77f0782350a001c30500053e0e1fe839b05921c9265accf1196a18b446740498092088c01945318a6216227c0c9b50d5e23aa7bfc5fb12e12e6e35d8a2117353bd631d8ef49efb17c42354f7b85f60bf44794cef98ea18b44d24cb399de32cc31689ac987b1cb461e4f7987f60d4a502ca050de5398e18482211cc53dde39689089eeb18ec4544f738e4e32da264c39d029a0e6c13980931caa390c16e84c91baa2d527b8c91d079e240a2b4c63b0ad22aba30ac6150592)) (q (ReplayFast.packedGroup 6 0x3ac3fa4341879a06dc4d18e650bce26d407e88eb06d6103448c8957068226da394c1d90f81179e0db89a31e2e26cc2f381b713461b6c4f085590d5a3bd479e862d17f613842fd877c8bcf06dc4d187290bce1a5c34685590e091ca60db8c9a8bcf179c07e88eb124232fc39489ab036e268c35587031f66157479945e78bce26ca4d5cea51355179e07e88eb124232fc394888f036e268c432862d0c6a18ec5fd89ab0a9a3e4c105878b146a179c4db86d307a61eb469287128bcf15342bd85e70cc619cc4c185a6997f03f41b588ea8e5326cc65f89b7119a06dc4d187290daa18f44f04cbf919a03f447581b713460dac356855913661ccc31e87011f662e1c68d80c9035232fa447c9b3111e17ec78f4fbf841618944a24fbd819e3eee1e48f2696c3033c30f862301960c945b082ff041e2794361853f1f7319d44044fb787a61e0a5f1c059021a2f8c3b78e089f6b382464347838da61e0a7d1c4ef02753e861f2831107353e061c28c249eff045c3e24f7d82de0512175c435085e0bac4a34e8b81ae038c74541b7836e26ca785c31707ca3c2c5a24f7986f22b227b0c6ad1e813c8e17e83b106453bde217843505ee251a777c38519313a963c68f92989f3ca40bf4b1d86f20bcc3978c4f0d762c74704809d1b2d28ae548814504e605c415444738d5a28aa13bc36b0d8506de28c8f7e81fb11cc07e89b506363e040db856f04ee326e78b89a284ef11cc07e89b506363e040db8f411efa0c6c07e8f81136a11cc0db8f4104ee3c8c36d830b168d06de23980fd136a1b6c18585510ac6159c5fd81b701ea038477c8281102509de07e8fa1136906de23980fd136a3b9c2ac8ef7134503f607e89b308e60c2c7d540fd81fa22c413b89a3111e06dc7bc40fd993624e41e189b30dd23a9477784730616241c35a8f6110221ecc7d5888f0362105c1e683d9136e1b8407e82211992357461d8fa29f5717ec2b84f61993624e47528eef0d8529061e6833c84ef29041c182769def0e0c520427788e60c2c64d89391dee0f0c13b88b09def326c49c8ea51dde11cc1858f61119a146c44786b501da3bdc19988b10452150c4d586251e0f276c37c4a1d8e4e2aba239c92108e628744d14dd181da374250ecc9b12723a9448381471e0e03b444789b50ab22872783c31b193624e47528907028e3e044da865113323c1c28b888e9e0f15646e8ca2309ee1a9c6d644738636326c49c8ea5120e24840a38f81136a21942c5851b1e0e144c28c888f0daa26644b880ed0d72137c4df84f908e6304a64dc37f1f55291e365853d0de11e763698a46846312bc25586b501e6326c3ce8c5704622a4434d8dd10c913e0e2c28f829f671b6436b8bfa9ec328e435a8f61156e3e8c1964fb18d9a1b1c49083eb136d3ebe16f842c9f5b1ae438e4fab94721ad45408813044e3ea607a832c9f4f024436d81109f4b10d421783ef161934d669a89aa9f4703d44094d77878218946bb4fa18c5a26ca7bec63b13653dee27b84f90a9631a2752cea51a9a223a7bcc51713313a9628e8ea49e4703b45204527836a0eec20d418786fa0c4c11f8f231b2d058e1be8105062a3a3c6cb414786ca26144ab86c301731b341d583cf06060d94403881110121e543d087b310320cf41c58187082e277437a80b90a4e058c0a34f6b8606201c40887950f421ecc3c9818715ba02c41924f61845a086c4094f5d936a0f1c1e483b112322334458892103aa156c1618f2f1026037c2af4f2f80ce3d72793c3630b1d3c7e28e8970943b26d435a88650a2e14744cc89711aae26cc3998a1d0af2304c36b862d13c13c5e39989b29e170de411f848e9e0f268c0278a409e0b05140c04ead81ce0612743c5230ec1034608b80d082970f640a540fb861a085c50c40038b5a1d4c361880710121e5454185c7003e000c07d4e698aca114c6c340cb81963c7a6a0cd0510aa0b0c6a082c3030a05fc033814f1061388e1d88dfb9012206440386cd05fa2e646df86f3093a1d2c2e1852305dd293637c86250dea1b246be820f040e1b0c1098809019a19d2239c4df1a9e03b427c84731a2e11041868a4c94c701641be86c1021a345454c8a63026d2df62998b7c9bdb0bf436982ee9a2f139c083850c94931a345244c99886a10b40eb894696071b4c1c58b11027e050464c44db95061d8471184da8b6737b427c80070b65136e26d84d91a2e37fc5814deb82a6060c756806718b50a16142888e8f070ae400d8b1107161c4430481e901661e0a691c30f01c22eca5cfc68d173d02f609380bd1a4534fe7bd83229827115c2298c12991f056c1cc4b97908620dc1de886c8fc71f8c36149d58bf61bec5cb89ba8bab11544ea85d4981b0ee476d4b978ab21ab43948704971f145c4cb47e38fc6171a5a6c497002a002c0098441088a13ca5a3c6ad137e13dc587c69b1e4d2b0e34f86d90dae13ec62b800b08bd25165a689450d122e3a52fc3131bd5274e1ef8d3e8fe71b4c3f948278e3a0b1c30d46f7878e1bda3abc75706511f461448f168bd71b8c7b045b3804a31ba281c6c90c3e1bc2142c28506ba0dac1b2887710f20c24743435b8dc61aa2171c2c310e90a167bc86c310221e4c14282e30d7e20b42f98a1709be1944064835b036e3dac43b8ba310f50d6e41682850d5a3de42ac85f3142e137c3cd82e31aae) (ReplayFast.packedGroup 6 0x1034243849109261c3402786ad0cc10da608e83690c0622021b4c00506de0da440d86b5023a111463986691bb2362c400853b100a10de36383c318510da621b83bd06d204743348c2b100110de0028657077a0c6c08e84870f9e1ea421b84410922124c29d851d18e631e43348b4d09ea1fbc64086511002032407b8803035a1ff4336878f103a36fc33546578d960ef41b48c29000a0da418d811d090e1f3c3d4843708821244249853b0a7e14746398c790cd2201427a8b4d0cae1fbc32888010192200c0d687fd0f1a19b6002868f06d2121c2488493174632744b4898703a60b9c2668c008cd7001429d811d0f9e10dc220851b0cd213d440080f7162a057c4b24669800a11142218c731b6a31e2332cb0d086119862c58ce11699196e08e86028caf001424984450d623dec51f80f68ca300142208445088618543468a3f01ee13e230ac7d50a19180e0028441088a31cc3568e2c8baf198c1f987208b7f175c2df45fd8bae185207ecf9f01f917ce7cb80fc8be33d9c07e4447888e03f22f7cb7901f911d62eb84748bcf389407e45e19c2603f2234c46901f9174e32d80fc8b77327c07e424b849603f22dccaab01f9092612480fc848b091407e4241848203f2233c46701f9157e33480fc8a63199407e450f8b7603f2123c24701f9140635b80fc89b71af407e44978be603f2236c6bf01f911ae2f780fc86bf175c3ec43458bae19b20dbc5d70cd5062633080fc8297178407e41478b7203f2045c5d708d902262eb85fc8103175c23540438be203f2020c2fb06c6284410589f4807f1abc381403d85ca10c201ac189082d003e1c2813a801b1d4c00f85c6800b01040448043001e001401f800d011602044368035114631cc28988591476142434686b90b0e14a457180c901ce03b44028c3f106d00d60078035151e14745564035828e022c040886d0082010c01e884910a600d40078005007e003441b82fb036e20c45cb86c316ba2044404814b01921e4c40c88010266343c0e78859100a14544d5884f0bf221820dbc3850a1d022e020836306ce20dc0a3882c81031b0c40887930082010c0078005007e003435683450ab2020442785150a3a21644168a3b0ca22b9c07686970192201441b89ed07761c1439b884281031b0c1a2808b01022182045c559008600f422a89c108f213842628cc3092d02063618345010221942f788688103202454181b710b2275438685590d5a01040458089010216b41af8bd11e8218742e3844909e614c4434435f900e28d440483030da61e742808760836f15643568043007e137c51d8d5715561a5c22481b701f90d16356880915060224021800f000a00fc00688a30a26146442c884f09be28ec2848aab0d2e1ae42c380fd0aa2355c6b5844910c206de2d68772828f03b41c18c4c808320ec0458345070e010435d8089028e101c1af4147828e20ec02086c1036d010602088430ba6051c0dbc8590cae00f401f85130272076c42e40418ba6195c2e98859001e001400681b710761034020837d1d8101060408041107600fc0078005001a365c1be8d2106a220141e6855e868b20ec045808901022f441a284db0ba7010c01f8a3a89b7003c006800518f200fc020837d0c050d1641d80890102022c5e8800f000a0034360885909b60f341f28345106206dc0078005001a179c2e988048caf003c002800d18f1179e0078005001a2e0463c45d3801e00140068c790abf00f40078005007e003409c8c4d035203b441b8d7907763b3a26dc83b06bf1b0442c851716fe0df441641b78a26228a0a3c379107503f60db89a3028e24e407e87370d5a15641af8b870e090d7e0db89a3028e24e407e888f0ab20d7c62589b286bf25c444780eb036e268c0a3893901fa076c2ac8a550d5a136c07e81b7134615643568d5706bd136e0db89a3028e24e439b849f1f66174c22f40fd9366223c0db89a3028e24e40ed87390abe2ccc26780fd11d626d426d8865070a0bcc21983cd1f6229ec4a389f7120e24844db83630cae30d22afc147127206dc4d189b30e7203f447589b509b6223c0ed853b0a96179c1c282f30abe10cc09a8907079a3ec407c83630dea2ca44ac45e7819206dc4d1854b0a76051c49c89b30e7203f447589b509b6223c0ed838505e610cc7d886f510421e4c2af8bed120d157e0a38939036e268c44781db0e720bcc1c2843310ca1cfc1f78ac714f6162439444db836e268c07e88eb1eba06dc4d1814712721cdc447814712720e140db89a303b603f44758865086a10bc58682e507d223341d6892086830e1464c842f05e2251a0a3cd3501fa23ac1b58e9112e2179c4da834112421b3407e88eb05fa103448c888f130a218c0a389070d86277456388111012187c4cc87931636081c2e184da87ef082c75b435f8a2a26621a0c9b31a3a179c4da80fd11d60dac361881110121e4c40c8d47119a0d040db89a3111e073c74582c30abe204c033855b03090d0607e88eb0bce26d42068919111e06dc4d188650fea0f341af890707f60fdc1fc89b71306024c3638341169e26ca1afc8b106be26ca3fac8b113661fd4483835f9a3a03f4475835f13b6179c4da80fd11d60d7c2068919130a255c431878d135736fc6be835f13da2b7406980cd149a081c2a289e48feb26cc44784c30bf6266428a89708f83))) (q (q (ReplayFast.packedGroup 6 0x2fc0618c1a82ef26e40398c39079a3d94308860f1f42242424a861d06ce05dc0a788b3037623b406783c9165a27b20ddc37f147105de4dc80730c3a005c77c82c3119e19240bb88ed043e28620bbc367078e2c5440b88210f2a1e4c4ac811f13d901ce18b8319002d011e30e893b050606ec3078fa1121201cc1d083990d2a1a9c18583e70e5223b40bb89b90cc2011c4d2866b13322692023c6a70d2a1ea41b0804711210d8627c845704b314744b94177850601cc49d83990e520f9c1c7889101d623ac023c047001d01ce49d828303761254245800702ee18cc1b084fd02b6020c0ca80731c62067c12c80eb11220e3e28d82618d5a269466985590add09664ae838f0dfe10c412c826100650e3e1c7895d0dfe10ba27ec56701e219921b0c49502ee32d4659860f1f422424003861d089200bc012845712e60d8456f845d8a32334a1b0c495116638c40ad82f9061606540ce88ed04160f142e787e90f260c8c1ae8361026222420bbc17708ba00c4015864905ca0a8a0bbc61d0c1e3e8448489b90d7e23b433089bb0d8e001c27e86650a76156c4d286f1102e1e5433686950d4e05da336c6bf11da30e44b483cd06c6146c4ac889101f238fa332c95d1ca225a227ec4951c621a5427e4661937603c445983c9165a1f020ddc283127606ec4db83990cda009c01686650912055c330864c8ccb0a0c49d81bb136e0e6435f88ed0cda03c4003815b033a19947d086971ef119960788665116519b61cc89b50cda1a54353895d18ae14bc5f0466d87361a3c34f866c936f1afc476872907ca199445980f100ba394472084ab17c11afe004800706163d2435a83351c5e08b43244665921219944dd41bb8d5a268c2b78cd3136e108439484250d7e146c0dd8890936f1b6c35689a313a20e6a330c84905450a0e33086ad0c22268c36d8009000e26dc244864505060234163885102b60e744e8c6a70f3526de30889a30d5a2f84270879a9347158c2a88be08cc3184449d89a30cc226dc2558f8e936f03c430889b509e9268e30889b51372002418883e513661adc47689a307920f1c45988cf04e6218479749b588ba129c32349b386e63d2435a8330934713d44dd89b90d8e187407580f5112223b41b689dc8cc322cc33089088f83032407589ed06c22242330c6110012001c4dd86610cca23b41858f49066a38bc14e86488ccb26e430e82fb06c60f2458a88210f260c9406788910cca2f8432384e1164d199625587c08cc326e4363861d0d6a23b41b18231879227720b7c93b12461b841f58661121205bc3958731134a1994118839d0d2a1a9c18b8319002e146c44889999a9e264e28c8972800b00147d24341800a0d024c5c00517c5261e0028f7c85d700141754985800a3bda4c1c0051ddd25fe0028b1c92f700145154971800a3c122fac0050be925a60028f8492cb00146f54145800a051207ec00501f9255e0028c12837f00140df4951800a274a2c8c0050b2125360028f38928f001464c44c9800a13222f9c0050be524e60028f4c8be300142f84921800a3d3a48cc0051479179e00285e6920f001455e48eb800a3822466c0051b8522c60028e66810f0014043475d800a1d72447c00515e50d66002835890db00145654869800a37ba432c0051575218e0028ab290c30014548485d800a344a125c00504950b8600282e090b300146834853800a2542427c00518b5212600289ea908700144a64441800a1102248c0050921124e0028492888b001422242db800a0b6a243c005090d20ee0028c5c906f001453d482d800a295a409c00514411ff60028a0c8feb00144fb47d9800a264a16ec00505b91f56002898a8f5300144bf4773800a25ea39fc00512d11ca600289468533001452e4093800a024a118c0050c2226e44d283eb0dc20e5414c8e171caa05345f084ab095e129c3948017058609ec4678231152223b40c282fb06c60f1c39bc0c916b91ca600283eb1caa1b840788e51012609cc32486b109f61a6c26f8f82853318441f587290e6e001c14c4737800a005c4a880130956129c63e47298c2209d47c8864d0c92129c35885131aae266a14cc2990d7f03ac33542998012292c30883eb0dc21afc3588de10c8e0a6464284ab09e91afe1ca861107d619b42708be109561af625384f48cdb315c5f086470a5a28da332c72b0e6226941f586e102a21a5434e86a7062e0c6400b86650e4a182c28d8891164e03ac62b86468ccb054418c8317002e1a9c34a83eb073206845258177000a03c422e8031004a19244f58f988bfb0014586416f92760fac3708c1702de05441cc86950d3a1a9c18b83190e3e005c525853301e20b2662b8be082df24ec1f586e102de1c8438f85fd0a0105be002893b07d60b2460b853303422f8425584a718fa13d4525816f0cc90b2600283eb0dc22a841ce871d062e0b245e5866d053226942188e090cd51ade255852d17c119b614c82730cd919a61b1881110121e4c40c821113da283c10480cd1685198649d8c530cd20a643708afd0cda19844d2466d800a25fc601466192761984335c51b112119a6629831118721aec69683791c311986002831106f61e9c61c8c531a5a0b147da465787662c0a1cbc36d1d4905ce00284a10956019c0a6817313d6221c15689d104e60e5c1ca8dd5012519460028369108e) (ReplayFast.packedGroup 6 0x269c09181fd126a154436c86ad19a61c120fec1fd07d913be0678b5c89d70de436d8dd307ca2d1421782df111d0fb661e89a4869f1ab46708c1e83fb1f7c09189a7119224d435681fd08920d3c63a8c6912ae129c22d84a9093e268410583ed12060d8c4d28cd31c1e39b402188ad123a29844f8866487db21741f684e98fc627321f6c5e70496075c391434f83fa23241f68903069e0f14456856701ce2b9c585818502fe330c7748c9500b22b5a1f6c93509d6334c27784e907da1b5c356870287db0e1435686310c16184437f8cdd000a36ac47585fd07da090c16744eb8dae122c49a86ad13690d3e1b182fb11921b0c408879314221ada0fec8c9126a26cc2b388ad078a25fc0fe890305f60d8c3568af1139a137c39b84f883fb13ac67083850d5a13e406d80eb114616f418986a903fa0fb441b834f0cc107f61c28a8d0212049c0fe44eb870a1a9c34d84eb136e04ec02988370fb126de34d86a711d6075c1f687d8936724d44bf86ad136626d66698cef0e0126ce49a897f0d5a26944ccc735177125fe356869f0dae338427947df934e048c3ef49698a1e11b418986a88fbf24d43ef89a48fc7298c0408d148fbf1ab439a863d1c763d8c381466585fa0ebc19145698d7637e2091c36b081a269c4d28d5b024623241dc8665115a159c2b4804f0fbe26846388d6b18c51f7e2b3836b041610146ca8a748ad3159c3568cd7143a2eac2b48cef134213842d68f948ccb1ab4332891d0fbe33cc66b86d517e23382332c12311920ee41b5840d0d5a199402785f7134216b410587e319c2287431d8cef09c236ba3f1c40d009e335c36d87c18d5a2fc2332c88b0a3a1992202c36b0f1a3032091c40d0d5a18f417487c1024622b420286db19e23d043938ce10ac6154402784bd111608041118215156a228c1e68a88880b048c45682e90c7a1034356891d0fbe1c3466b86d5143a38f4670856317fe19742fd896d010213440428083080a1f8c28e888a880b37cc2c286bb080a1c823f1cfad1a2a279a3efc40d1352013c7af888a824718f43e0836b081a159c7b984731ec226a402786d90dae24744458c7505fa36841008b5d02461eb23e0c3bb074a22b448e87a98db611ca290c793150614821e8c3d10356105a35fcc530b7e2f1235bc9a10d4717dc4d2466d8e520e72332c5fb12d919864758b5e8c9b0bdc21683ed11d519261f8897e8b6f0f1476d42f786f610bc21a82f7106d13f63fa871e88470e1421185fd02120d42259c42b073a05342fe441f86fa17ba175cdbb016304240494035806a02c2160c3af06510a761e48bae84630b0c4bd801701be3c0210ec42f0582065c054809283f30bac4a381c5109107d618b827b1edd05be1788722817f0b945e4404782de248c0f9893b008e087405f837f11d902fe4dc80bf0cc207d44dd81778d8e18744ee40bf83ea26e40bb80731376187400b84e3017e07e41188be10c9a1b945a283a1073a2424139829d079a0fa420f8d5d11da12cc1e488b301be301a259cb15102e20843ca879312b227b407c80c915fd08c627185ce817f26ec4dc86c70c3a1ad435888ed0c92191c25584af094e02fa10ec93b008e07d44dd89b90d8e05dc039861d043a1a3c35a86b111da19243238489095612bc253829f002e02fe05f8971046222ca05fc0bf09e90a7e008827505863be210ec93b008e07d44dc817700e626ec30e84b311da0a7c00b866109fa2f84323864d0dca16dc10e827518763e840ff83cd121208cc4aa879710322c5227ec4a7095612244dc804700e612cc476893b053e005c33081f513761b1c30e84f31aae13d434f899b09fa2c5477c839b1f42205c07383cd12121e5456988908cc30f241e388b30586233a27ec9b90c3a09d446783c713b90a7e03984b311da07d40bb801109c607e414f86b7073a1b9427e8be0853f138c14f85cf895613f625384f2853f0f9448483e9079a26ec27189b917c21934372884907420a7c2e784fd144622422e7c54b134a1cec28d8947112113f663689710ada22cc1e480cf13da0a543c544b3865e28e47178f6906c30a2432441f586ba01cc0fa890906c60d9c4768e89112107d61ae807307ca07d400b89b311da0db4448810501b6040c60d8ca283eb0f941ae81f50d2e1f1a0fac07307ca0d745a28fa103ea09ec1a8848f11d606740fec5fd085507ce491893b02de011c039826103e607f4476836306da24244488dd71d750b262fc897283fb0a0c259889106ce24220f9c923127605bc023817706c213f435186ad134615bc13086db00e607cc00b81f90a26266c5bd866a83f3005c42980bf059107ce2e081f303f207f4287839b0e52108c210826500ae022227ec9ad19aa32cc2db87df002d0d860b789231276011c0bb89a306c232cc27089ad0d5a09842c589c3135a09846b5899289671ab436d8fa1136607bc67443618d5a268c13086db00e6187475d84df0d52136c5cf85ad08921f8a141c6ad096505de039861d092a183c30686111f4224240bb86ad196632d4130838f11220a0c1b084b311d90d86105875303763aea141c6ad06ba0d8c5c188ec8377137c26d86a882ef26e403989bb02ee22440dd86b5096506ee0398c39079a3d944b486110c1e3e8448484950c3a23b41b181bb002e3be416180e7119e0f1c58a88170f2a256407c8c1a8377)) (q (ReplayFast.packedGroup 6 0x2644183870f0e6a260c3b9488b878a284242dc5f713111dce36989168d6f12dc25d85da8a8f1ed43828633191513be18b8830890703c434f8dc50aca116c27d44659efe120a22ac36d06d621f2027c0bf009e146c52d8c628533115414c43ed8022002407b439f8d1a360216dc2db054509760e088611092395a0fec2e705b2024a0bbc8eb04862c943b740bf817e0d74232817711ce07f4445836706de240c1a2893483fb02fc2328d4d173603b41434177817e0db41b58363111624d448181770fc62734045805903fa07146dc41fd817e0d7402c883f08ca339c2fd88a301d6115c5f289f7073e11e20bbc177092e27320bbc24708da02fc1ae810d16e62a641a88d8d1145048e17289fc817f26945e98123017e239a091c25d126a0dfc35a8a8103f902fe05f891d0d6e22b4091897d129e216c0bb4345851231da0bbc2fd076e1b344ee8b5d0d86188c30f80d3019a2044404879310323c8c6be8546817f1adc456846504ba24d417281230dd20d1400480bf042a09d418b8151054a2a4c4d4809f02ee0f24473837f172610d20bbc17702450d1612e8935068a239c1bf81fc868b097449a84650d6e13bc1f683e506220de41a2860103c2024c3ec869715f918060cb819515450d1612e893508ca0de417283e5085a0c442f78c230d6e22b404281d7013e222c067860113521cbc57b8a7f068a030c623460182461adc45683c908ca097449a82e50d862324408861d0f26180415643ed920613bc12e893508ca0b941f68983038a23ac0eb842504e60e643c6846504e6097449a8e3505f6048c35b88ad07920b944f68323019208047898a931286001c0ad8b3f0a6a13ea277c1230d6e22b41e4825d126a119417284ef181210ac4458379019e163c48144ef8d6e22b412e8935079a0f94394890309de3b543b944ef92060bec09183c909de222a3b9c2fb04ba24d460d80f913fe0cf235bc25d0d6e24744d28465058624d417287731eb225b431c88a3029e313a4b6c46505863d6431f862f18ea369c7cd477388ca25ec0a2863f0c5e337a35bc46504ba24d435b88e701e60a1a35bc6b70246057c4be894f0d86204471187931e450cfe7c3877302fd09764d289c9141a222c232825d11ce0884688425d8bee268419f825d141a222c4d0833f06fa240c09183bd12fa253c42d896d079a00d617d86c315ea2d7440388110f2a1ecc01a833c92db283444589a1067e0df448182fb0246103402783bd08ca0ba44e4897d129e216c3618b5d102220240648793103226ac45682c31c2e228c03386391d023c4c33d8093037e2d8a19fc40d141a222c027846505d227242fd896d067e240c18883fb011e14544ca433f947a1b0c404881910221e4c4038795081a2834445804f02460ef44e4846512fa253c42d82fb13da26ac06488ad058628fc07c8959067e0f341198e1704ca01344514a3f88ca0b0c74787fd1c2e228c6dd80671e2528f6091840d141a222c02783bd1392119410082150446228c4f58af5120527ae0828ada9393048c48e86cd0dd228344458e4712fa253c42d86c3101220644e4838306fa239c4818f711ed527264d281230dd22474506888b1c8e11944be894f1392057c73088e717a61c2e36188111bf61c2a4e4c91d141a222c51e85f71342272417c82fd11ce1ad407683329393247409186e9115a28344458e471afa1b3437a86f3093a25f44a78dbf0f8a28fc47386b513d617ec4e44a3f915a048c3748a0d1116391c4a7885b0f1a0c9419180cd022d05d618a8174947b048c48e846504420804473878d1e4528de4088e230e1528ae06783c30d862d7440886870f262d844ee4a2185fa2d72506c11d07d9278618483750665270e2368e18936b1f944e148c98d8e2772351c30d042e0dfc19944e98a0e1c84040818888cb11941f6448586fe0c3435a832e88cb13a447380ed1192048c35189a10c4a13a4473838308ca12144da853b12ff1ad448c84f6890b13a447389e1103a1f941c18485026e04ec6d588eb0bfa25fc58c8201065925fe12284850706099424b8ea1020e2732242c485009a25fa4fbc1d71d61278627488e713c2240c49a8d3107062a0c4d2832d0402270a4a3c2f3128d26d637c812288cb26d427488e71192048c37483b507962be448e88ad126a1b841f584651a5e3a824dac4e911ce013c4da88ad0702119451c8ea0936b3b4c4da8d5a93e30c2c2b849b589d2239c4da815f009e0e0457881230dd2020407689190ae22b8c27c869d17de12942b549eb8a762e124f0c4e91a9a239a4e8cc151f4126d627486b511cd13a64648123078e26d448183ed09d226a4027837b13a21a8c4d08aa913aa208423685e10f262b2441b891d183603246fa49d1824604344e889d5134217e44e649d5878e16b46b749d1821a125c4e444e989d2356a4c5c37b131513a627488c90246274449a836b1d92274e1e38fbe93a326d448183ed0c922692274c9b5120613a41f649c39632010a4dbc2bf0cb126d609188c91ab61adc4d9c3c70c4a010214bc2db10920a5c0a68970934f0ec44ef497f861a0c3c451464d8c9a223e0e287d48fbf119c68b466183121c6a091c3ed0246239c1c189a70d5e2a0453686611b451c8e1ec8ece8dff0dbc78d8cc08cc3269c09188e70d5e03a4672460b8c6627e415141fd9472228c7508fa88247) (q (ReplayFast.packedGroup 6 0x1f162bd8660889f113c3e241f1899615f40b485d703e202fa4efc3b513bd28de28c857c8b97083422685ca828720dc0ee8004828305040a188a294570fd42fe4a0f86ca02e2506c2ad054a027c163c199058d191e24484950c8d27fe3638807146a146c1e683e90e521c44267865313ed27f61e18b6e93ef0b7434149e58392077404949cd88fe33d24e4c36b07b204824d5c20b042126a63128752934b133c05f49a183aa10c205cc0b90d8526564ed8bb0858f0b1c04949918d7215f438f498d8dc21cfa2e6cadd0f221e3c4f7881d169617324c4c1170b860c0417780b7064926061b583bd11910cfe3728153067d25f62a6855d096d25e607686b507023b8409d8e07172125b6299858692cf13842a589c0929f0c2423686a88cc3140433044678ada136c26f846692871504497c4510f721aaa2f8cbd90e0503f62f880fc922f155c2a58cba80ab01546bd446580aa119201ac05500691c2e02a870a9207015451b48fd80aa28aa001c055000502e602a80b88cd3015433448e180aa388a32bc0550cad0a3602a828c835b01540d648a380aa2792422c0551089221602a8cfc831b01540c6432780aa0c9a1d3c055074d1e1602a87848b1b01542c6485b80aa3a7a0d7c055035d20a602a8e76837b01540de482380aa39223f6c0551c011f3e02a8dfe8f9b01546c2418f80aa063a3e5c05519791f1602a8a448e9701543a5477380aa1f323afc0550f951d4602a87508d6f01543af46ab80aa1f1203fc05500fd084e02a82128c9b015450745af80aa16ba29bc4c70b5514d6669891689771b6436b869f005a002c2b184fa896f329c00980150016194223fc5f70dae268c3558f3285ef193417b447d80c21ca21f7c42f086a0fbc424447b8a6a14dc35443078d7215f428341f18392024a0b4c4cd03ba02fa096c3750612085c11f87c71bfa20dc2fe805704c901ee09680bd066501e61148d1e80ab262402a85190bf6259a02ac05500f21ce44c4407980aa01e44c8872d131101e649781f1060e20a451986c31ac20dac1b788fd1342238202ac97d00f2262402a857d1322228c03d405592f201544d5407d83b604d202ac98910b6260402a892f134a1b0c40387eb02d211aa02ac98900f207c442d8981097612dc48185ad0bb61fb44148307132216043ea8517110a03b41c081db027610cc02a87f480f707c403d407990b601e203dc823060d01e64c087730b5a07c423f847d08f601f403d80790d6e1fb4414830713221f3c4b385150102263426f8db28f9f17ec4c44773931211ac4b389890ee6238435a81f10e1e11fc23e847b00fa01ec03c8515131a136c204854b12861f3c4038d09146a0c1c4c8440989be10224a1c9890d86228e4d28995125d1c3e26385570b41119e2338506896b169405585a083e307c42ac84b48ce71ae42be8d08896b07c433984b50afa15e42bf8cd11312228c38788e10d5e137c4b68885128614744b34943869e22b43168700896b07c46688989096a19cc451870f11c21abc2d285a10156132c0408509032e137c57284f701da077a25ac98903e2334c25a86d7129d245e2ae8706896b07c466988a30e1e23843578bf1128507c6451870f11c212d40f8892e8f63089c25cc0e9175912d633988a30e1e2384357847f08fa11ec03e807b00f212e425a851b110a2b9c07687e3134a0e0c4538ae311fa3b9c0da853b122e164c3d880ee8ce725e428989a88c6b15642d084cb0c6a19cc3be869b0e3526961b2836f134926ae28a8966935325e4451870f11c21abc28b88850ab237424d2c8fd13433534442499586ba39740ed81c903ba22143ea8367085a20dc47e497d8ee623824bdc57d184d25b635780ed15c626fc2c38558929f1b643e7855d0e99250e38287b50a9a1f3a49ac57d0e350a0e45685590e0907c6357847f08fa11ec03e807b00f2146c2898885131a03b4141838114d6137c19684f903e225320f6c3df03d90fde1e383f685731b4c15c418b8316332a088c0391d350246048811082ef0e140bb464d86f619321e8c3a907a124760e68eac868b0dcc1a246018332180239ec38513ed05be0eb816e800b0de4002473b877235ca2ebc72f0bad17d604285f4809f1cd4027458b8b161cea0f0c58b03c1078e2c581e28ad7162c2b545a98b161cf2268c58b09a113562c584d48b0f162c2c345858b16161205fc5a9017d168e2d180be8b4f169c05f45a58b4a02fa2d0c5a1017d16ae2d580be83b3076405f41dd83ba02fa0e1c1c3017d071e0e380be8393072405f45798af202fa2a7c54f017d15362a680be8b3f167c05f454b8a9602fa0edc1db017d16762ce80be899f133c05f44cd899a02fa265c4cb017d16662cc80be8b2b165405f457f8afe02fa2cdc59b017d16062c080be8af715ec05f457d8afa02fa2cbc597017d131e26380be8aaf155c05f455d8aba02fa262c4c5017d1cb639680be8ab7156c05f41cf839e02fa0e9c1d3017d15862b080be8e731ce405f45598ab202fa399c733017d1cc639880be83ab075405f404f8e4e1ccc02747cf802a004c00587ce920711ac4c448e78e6a0bcc4c148ad8d3e1b5c36c834e9147010c4c4477393121c3c02141698b5a1ada0b3c16902ce0c92387c70f0b5a216c4c0470f897212ec35b87eb0fda201c41489890d860db41b1836b110a23f449782f30c92) (ReplayFast.packedGroup 6 0x6c5eb820b0b99196e32d8ec71166256c4338a710f9b0dac36188110f261f3410782070f9d1a8e27184448cb70dac4e98a708abb0fec72a44d383b2024a0f5c55d0a9a2f820b3c9c109a6168200dcd51119e0bec1b281eb00360c945d1816683d7354446782fb06ca0c8c628816787760ef449188b30cb626e200dc95b10ce006c42d892280370c8410080c90036233c1b2895b10ce00d429583cd118226ea00dc01b06421a8c2e08d51119e0bec1b2840d12b6219c45980cd0e8207ac0f389bb151e0f645ef89b917521e5c36381671a1507ae433895b0d4617043a083650bf225cc2f680810d86201c3f581eb03ce2a7c4cd86b9146e289a4b2c6b10df2193429d874703ca13dc5118f3b08891a8e6a888cf05f60d944ad8867135a216c49186a313720ef429589ed064600d44dd80c90402081c10783cd118222cc3e7cab30f9d230637082c31c2e005c03388c11c822f8413c82a3073205340fe46a390ce256c42d89231aa2233c4d388b30cb70b0c36d86e908e6159c351896501ce037c17180f10cb5269e6a8886712b6216c49189a7119e0d9436188110f660bec1dd89ed064600d4064820107b21ab466c852705a212f44d18ae31d75269e36d88cf0d5a33c242dc365074a2912414c4e308ae11120ccc19901251e763a388288d4732cc39d8cb48cab132c2d5457390ee0ec444944b98ab6039c51185a516fa05fa24ec6db0903156450d428f8e723402080c1010a2e21ca0b9c733116504062898101113205cc357828f113e0e0c61b848106763592240c6af1a3e1204328433b8ab2288a147c101113205cc1c086af14da31244028d65097105ce08088990a2605cc1ae8365031e227a0dec5151149063e0ed86b501da246409d86a3184a348c026880482e722d4080889902e6063c44f8f8b0706238a0c7c17302022264289838103b622cc20687390eda06f41da889682e71b0c4048819100e28d43d087950d8e040444c811d1142144c6058b15093a05cc44f838103b622cc39c81bd07be0c0c54e879d0ae6063a0dec89f130a22720b9c6c310221ecc4038a350f2a1b1c41788a107b20cec5978b9d0e2219540c580990379040641788a10a26040445a8173113e1fc4295417386c61b0c40387a1146a20443c9880910320a3c0ed885b078e225c1728c09079a05cc394485b870a076c1b186c3100e1e8451a88110f26202440c828f05f60c94064885b112e0b94215873d0e51216e1b186c310221e4c4d58c10851f0bec41788a1113a30641ef8f231412269c588828f0f05040608e85131166013c08086cf83b6190e1c28e5a82030d8c36188110f261ecc4038a350f421e5417d831b105e144c44f83d91a52040442d86431a76227415c86ce8c8722cc02786431521216e41788971cfe216a548c6db1166013c457873b0d5a33c444b46cf831a1e72303c6cf0c0e1d824e1c3d90675261e0648b8a92e326e4483c3851bed0b8e43d887305c63cb2471c30b1d110b7e16f88ea910f05fc0138180900303e409b476386fe0e0c43e466d8e72076c219452b86d60f6401a44a39a9a21ca23ec0e101ea121a14dc6b5156e0a6a1f4c04f1e29050e1bc8cd3000a050c0e485fd08590b6e1bc82f305b61ce421642db8e72050a14dca39100a08b47d44297950636a20bdc379048e270a0a2c6e907620f244718927028a22da0b9c363070a014c361880710221e543c9895912aa03e41198c1b152a09920a2c2c3028a122c24a82791de62004033822305b505160b98297028a261c0bd8e210dca054c4b8806100ce0976427866c82f70b0c0368181029e0534400802d110e00841568273094602b4049414582e60b0c71b814502e2053c12e8223100105ce0b98145053612ac710852b0a5205ec483847d02f905ee0b9840d02f62a4a14dc29b0ec61ca41728aca853710341f4817307320a6c548417382a63884161814f02e62002565c2c316aa0ab4152806704f2200477d8e208a8f29dc2a387028c2b1a9c1878614958f22144784abd86d6082c5a44aad809e16a2551c86f155a2a8c103820f0f9f0f2436189dd10121a1c34286c90d962a0c40c8b5d0b8e1be406684990f9e1eda556caab0792258c437861f0c462ab44b1886f15771b0c55ac81110121e4c40c87cc9567188c30f836b07922ab63618809103235f42328301019a2d72555c20b0c4a2a8e1e4894487d30b0c49f872900c20f9c43083e910922a4c1c8814f02a620044438e20952724fc548c9710aa61594710448d87ca2d14246848e951f190c79f85a90ab129fe360883717ea219253dc6250df1298e28d8cd894c317ec6324885910a29765748c6494b717f4178814d0cd9295e39c876c910b35344424a4d8ee63aaa442c90d149a24fc1b28b571362221410086b501da0e0c48c84f9089226ec52aca750085293644286b501da0e0c48c8b57149a25dc02c80ed070622146f18a51020e04ec4cf851303b529362378ee0910b2db45ab838301da1ad419989191a3e0c344008d4f12ee01344f080810a32043e27b85b30276166470640d7820a035c747810f0125007e00f801d065501e6359838300f10e2610583b91b510ac635685590e0107a61b583a505fa201c40887a10f661e4c1c48415082e31445d180cb056207a4442801b0e8d292e1708682948b0f3c01a4a3f83a6024a51ec7290735)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x239c39a891505821e444f78b190c3a09a628982b0827f092c044864912ee25bc2d680811a2a25ac4a0884d000a093c100837d1c32245417e86d302ea0bdc3f781e5042a1f1c46183cd106e27541d6809512ea1cd443188a50e7a03243ab83290f161e846f68b111b82195c26c826d04d204fc22742f7800a092c044864912ee25bc11188c313aa25d439a82f688bb0df43b788eb02610b0617e82c08847097c002417781b603ac40a412980b204e2002c129000a0b7c0bb425186fa10cc6dc85fc8253108c28a8129048611741288105047e03ac2498491090e1fbc2fd8be088bb04a412188eb06fa1f0a211c129048623ac1be87c30252090c12888eb047e0414084810d0bfa024c40a802716c619fc4cd425191d60df439e80b1026904a6128824b06fa0474211833704ca016402680531b2e20dc3ec83510d321a34082810902520ccc049845d09861484472881503fe09c446389d51cd6265a290c24b04a20df419b842304ca016402680531b2e20dc3ec869906a20414094868d06660424049811d08ba130c28a87ef11be07fc13888c313aa293a261c99f08d314544bb445d88d2244422e896a88d314544ba83d18e6a25ca1cbc73913710d2e0298dbc860f14a42c2425186fa0944183826502ee0d2c09c435981d62202183c69d04a60d6214cc02f10b90a5e41e889c84a31a7414b825106b10a5e18a8313009a014c41b80590fde0df414b85190cd90a5e18a83131cf1092e1be8497048e179c14b8265009a014c1258837062a0c4c2f084930fde1244243810d0a2a31fa14bc25f048e0df414c8337052d0a6614c81d706fa1a9c183810d026200b45b4430786260c54352829903ae0214021824708da0df4234830707e20d243378131005a124a183c29903ae179c1be842a853320dc2f0810d052f010c24b85fe8297146428989731316266a099c0d11f0224ea06ec4f5093e387c22f8083014e1ac409d813314462b8c1bd811a81a30c1c4cd855d01a226e406e82971122052c00d83b906d60a6475289ac853315645f286ad0b821d0c4b38299196603242ea430781ba052c17e801b077203444dc85590d5a0dac39b8ae2852f052c00d80d1137203742ac851d0a2e25cc4cd8d6b04070e5c4d6414b924603444dc80dd0db6052c2ac86ad0e11052e06889b90db6006c1dc80dd0ab21ab41b5814b135a32cc4b384e1137e25cc279879b0192174403986a90b1e006c1dc80d113721ab41b5895b067211b45e286c11376266c3618b5d100e2044343868905fe0c043f58a350f26379454f832b041204420a5c61d01a226e400d83b901ba15641b5820b0d8620442908808803703444dc80dd0ab2233c00d890902960eec1d288b312461b6c7b0873f196a074c0308e1c82970a5c448825906d61b0c4048a83029626b400d8909119e03444dc80dd0ab21ab4456820312463d8418882b30c3a32d43198b4709c203242798b5d089239c214bc0dd0036242446780d113721564356836b0d86080c49186db1ec20c441598633168e2a14272420390221e4c4038a350f4203444dc80dd0ab20dac4ad886705fa31445d180c9137e2e1c65a82b11f6e33620a5c8cf01a226e406e855908fe333206ec20306d61b0c4d6830701a226e41b5881110121e4c541814b04163e4c49186db01ba22cc239861d188903764d688110f26052c39d890906d60c1c508830105fe1a247c98923181a082c4048a830f66256c43380dd01a6033c1e6874f11221eec26183890b92266c28a8d9e829720443d980d113721ab41b5840d119e006c484829701ba0f341e889230db60c441ce8cf1184616a44d186bb0e1232d4270847b162e1afc0a543d186d620443d9829701ba149c15a82d1003624243c980d113721ab44ad886718aa06bc1e88c51112226ec3c2820106fa061c04a8d970d4e0c5400b8d531a9e17fe4cd855d8a2a25ca14bc01b121220443c980d113720dac206895b10ce22cc14b81af174626ec06486d508e626fc65a42978ace1ab4491829714250c1e06889b9081a0eec1dc83a51166006c491890915be0a5e36d8473062232d42ae85a881a30dac4ad8867077a034418389ad04ee2044404879310320a5c6a386870d8e1b34467801b06460c944dd89231212080406483fb118222cc2a18ab30df10a5e433895b06d60ef40688307135a14643f686f50de61ee42a085ff0d86201c4048989052d17fe00f8450860f0344101c5f913250346068820305922242097c4df060d03462ff88b30ab6080c44883bd06d6256c43389ad13a61b0c467801b1022202448189090f26206449180cb01a236fc161812f0c3a188c355851f0c4e03c47ab46279e0238140e18ea6825f0ef409786f313761a1c4c6832503a6032478045ff840622441b5895b10ce23f44d682c98a3a0b22101c7cf0d62196c1de836b04063cec5118a1b002e03242ff858f8b1e24222ffc97306fa0c4c11f83371381080e3e7865b12e6155c2ad854b17c2080c48485ed0fc62702101c5ff1166256c433801b05f60ef41b586c315ea2d7440486690412080c06688190c4e35f44514a1b8f9e1ac432d897315c6270628a899a934f07640e3c1c701251f3e1de836b12b6219c4d68fbf0d86233c40488190f9a22cc385855b039e039c78089228cb70ef432d855b039e039c6c38743089226b4612837d1212) (ReplayFast.packedGroup 6 0x1b6c2b38bc10e7d058e0a588ab000a24cc4cf811d01ce07bc472836b1296215c3618811101206343c98a831236058c463820b1f7e31144ce8e450c3a11ca0c6c2fd07a61b4c1b5880710221e8451a87b3035e1c4c15c818c82c7039c0b186050586042440a81fd00ce214411186390546390475941ef829622ac0028933133e0df41848e6103de03946aa88c7132e267435a86251bbe0ccc40e8201136a266a0a5c14b0413353447241ef8d6603b450041e7932e071e2fb80d082970014499814b008603420a5c005029624ca0b1c37d15b62b640e38177151a0fe4049805302c5071e1be8ad903ce04dc09a8053038d079e104800506fa04dc09a805303de078c74e81e684130df456c860501ce3a3c6dd80931d3a20520a5c99f06d61b0c0b0891b06fa052c08280db150e04dc05181ee8297267c1b586c302c2246c40887930f660eec1be814b0212082440a8177009a04ec0d485f5154e024c16882431c2209944a6839e84130dac3618161123620443c987b3100e28d41dd894b10ae2a144638209154e105c16a82d307ba03441938ed6841307941dd836b03520944064832506561a1c18082091bca1e72128c37d02760944029809282c320443c987b3100e1e841b585e9049605845d14251847e0c4c1be8e1104f61a64346869b03fe086466e414b86fa079c54683cd082e06a409c813500a603245d1814b1235079e40a81771e4105be016808102de14644bd416f8e1a035c01682510e1a035c1dd836b005a05bc064827710221e4c19182010a3204fc1be8dab03cd094609f86bb06fa0be434482fd1b2e246c1fd87a70f8e08cc40a82510bba1fac403827684a31b841fd86bb06fa194c392856904a206d439680d084a30eec1b58aa705a214640ec859b0276009c5b141e783ce034209fc04d00a604fc40a41e786fa0b840c38815009a099409d824309a505be1b58b5c82972b641fc809281af0dac016837d062a04140a58d970d86201c40887eb0f2605bc06d81ef124e2e8c58d81e7116e2e3418a837d066e139c12180d683cf258c4378105062a02bc002837d0672034c3f189cf133e094411981e706a204440cf82af080d094654f8e030b621d020f7c31503dd05be06d83150296365c082837d02de249c0f7cad903de024c06383f90d360d520b7c36b062a052c6cb86c310221e4c7c98b748297014c082837d0296058e2fa81388297014c1b586c310221ecc06d8105062a0df435d8355079a27ac0b181311b062cc2016c02d0296230c002892d02de237c1b58105062a0df4361880710221e843d980db04a225dc35d89eb1b2e058c1aa80531b060f34598813084a30c5406d8105139e04f4002892d06fa1c341258915150e17d40f7424b8da60f4c67141ef82aa2b64049416f820a0c541be80d90442347c346869302ea0d540638243033e024c029816e8297052c6a688de82970014496814b149d06fe07486b315f506de16c8ea2827f0c4c6cb402d805a25ca047c6b515f500b64268005125a293c0db88df06d600b404787ef030e25dc36181ef100e20440df813f0f4228d43c9825112e9061e189818705ea365a09fc20b06d6101453a801d027d06fe002892d06d6250442689d30d86230c403881105d22a143d08a350f26061c48a897705fa0f4c1258c50811f00b4002892d036e237c1b58a4f128221341be8019009a023c4bb86c301d6201c40888090f4228d43c9881903de04fc46182e904ca090c12889750f9a22940df813a84a31ab4128413f86d61b0c4048a8310221e4c105840514220e2409f8b1884a3013c0f78941109a230c31e83e91eee245445282fd07a61994125c783174507be1dd83b9077a229446189750ace013c65b408f86fa013404788c305d20994121804d06fa07bc3f1896a83df144c0758dab09a604ea047c005125a0df40f782f90e92365c047896b0a26076479841ef87722af2016c1b711be17dc527824f04be092c3f7894d005a09444bb81ef0d2a1a9c7704251800a24b411188c3077208041b5865f0ea61f8c4ba861d12d6013c35684bb04d1092e1008005125a0dac42681e5042a230c1dc84050ea629d4361801d093620443db879306020c8a0f7c37d066e25ac6cb851303b204ea0dbc80d01da0c241be893082df0df409b414b86d61b0c4048a8310221e4c426820b080a0ee41c483231632007c09fc2ff016a3ae2002c423049600141be824f027e262c2fd826d02de052c125898b011611e41be883f03b61334262883704a216745cf87c706a6124c2488695169905be1be883f0bf6262c002824f04b6253423b845303de08540a5824b06fa076c1158db91f46039c2d585a300ea1cc42c4816f092a20dc04981b7059d09b60458031005a2f94115873d08f2128426a413f827e0bdc194824b010234541368515000a092c40a899f04321924044432985ee09b412580811a2a04fc0028515102a3a5c47282150432231c044899713aa267439a88630a32076c002825b04960df410a8219011219b439c8837099e30cc2d542f7827e00141be802d0a3208aa160c51511c908ae0ed813a827f001413682c10fde089c115813e8583001410c8217027f04fc46f426d820a036c22e413f8496020468a896b000a25bc044864912ee04fc346869b0d2e3b8410080c9005a036c07387ef114a085446189d512ea)) (q (ReplayFast.packedGroup 6 0x1ab42b388ed01f703ec22944798d5a159c39a8cb101e61172122c24504c90b8636082e088ef159c35e445d8d5a159c193870715862b42214c5190851113e027893a885310a42278ad108b31ccc49d445381e613ec4ae84e310d22862227c5670db611fc487844f11b203cc5c3444f926e3a9400744298d5a334c0ea82d9093a12e434f86d70db20c7c28e8dc6863f159c38386ad063e315c25785a701be2df40c044238dc6156c0ea80f102fe0614728814d0056024c4ae8e5886831b8c18b8f4685071ab414142df85be0d02205c57d132205a43fa4405996a1c0a08dc4e309be046a141ccd305050fe635a845701ea13e21eec49519690eb661a86c70d86232440888090c3e188c3c988190646302c4c485c31d0e1aaa1cfc4df09b62f3a1c4c5ab0e2e168a1adc72d0ce5003e46785fb001d0d1e07683831849003e00788c285eb14c439241a1834225b212dc5030de2188c3af40fb81e61ad407d837f175a32a44a6421f8d2a34f206ec0dd0b55084e38e81a70b09079e066821282cf013c4e6400f88de145428c88c705ea087c00788d10d5a355c0b38409094e1c1a0b3c6ad1aae137c4e6847f08b20ac40f38579096a059a007c21f05ea145446384df0a3a21d428c846f04b622ec1a388d30d8e0e7c27b84f50d1a1ad435888b906c61b0c4038bcf07b222fc0ed85ab093e117c012800e843f147443a8515118e1464237853b0ab2156c4688897068e234c26f825b11760e7c1c4835d06c60d9445c88bf1a46076c10f42f585ea0d1c1ad88d285eb145446384df0a3a21d428c825b11760bd446886ad1d96334c57188bf019203b473f8f2711710bd628a88c709be147443a851904b622ec1a388d30d8e0e7c27b868d0d6a22e41b186c3100e2f3c1ec82f4873f096c45d80c901da039c45c8fbb112d0d6e28a88c709be147443a851908de14ec2ac855b0b3e165c4688897107603e4083835b0712087e12d88bb06ba0d8c1b288b9117e25e410f88588713137c12d88bb0d86201c4048951103222f460583c3079222fc45c838111c50d6e28e88750a32096c45d80c901da039c45c88971a560bd617a88be868f1454463851908de15f435c8a270102233c35c857d0e5a34240c4870f1b9a329219bc6c90d961aaa182c30508150ca626580be864f11fc6cc42f78d5e336a175c739085e0bac21642f58e72233a10ec21d08590bae0e487d4858b3e84188842910c20b1424642e186262fa216cccd309010b4e2ad8ae2859f013c56f42b98b5a17746d882bb19250ade32c82bf056e324a157c5ad0a3a145c1b583bd0d8629d44038811041e081c3f5879301961d143de8779087609de2ed85df057a08e2088c0cb02220bfc6c7426d864636a462282ff0602007c75c42698d3e137c271869b0d6a0c241ba8869066603b452188b084b7275c461825b10ea097e28a802e84b7275c28e88c284a720a427a421f843e3432128c3d31d9d091e0a3835a84331ad477084e310d108562718d428413037c078848683cf18c432041e38aa21b64270877c83b3154459540bb817603fc26e41bf8e6206fa0e3c739037f279421941af8f362f9c27b419d862238640c3c48f154105de2de86190d5105d60ce853882df115c6b68f3082c70f3c767414b8ab204fe27a844914e904e62fa81e2825300bc082c51514b103a628a88de81af144c017c02f06fa035c19b87e3048d035e02e802f021a0df41a38d8d1d5d023e02e802f0d8204341be808f1d5e0cdc121824701ae263c0498129034e020461340d780a6076409c408f805e0174360810d06fa372c6c681d9068e263a02ec02f021a1f8c2f0402f82961aec002893306fa06bc4cb805d089200bc0088313047e04fc3d3891b011e16b44cd8b1304023a5c46e88e4811f010c4cd402f80ba052c35d837d005e05d409f894d1336099435d82f5162619dc34088130d421c72017c0d700ba11240d78997000a24cc12385ad005e0c2418888e51236082c46e402f80ba03a4220802b005e052c09f82471b2e3a34129899b020a023c472410582960014499816f139622ac0e784cf015903a60a5837d01d1035e0a5837d01ae03a618a8d9700a620fa06bc05d129a1104463899b00ba00ac22481af132e0ba402185ad03ce202454185c70c3a0ab202ec14b0d760df44cd80430bf60174463817701ae093c11181751029035e0a5817706fa079c404881901ae23941848e611ab2365c455899d00a603a440a810513d60364098891b17620762074c0e9038d035e0a5870d000a24cc1be80d702de04fc40a88ab036e2c04033804902c505de10a818680bb0df40a586bb1336010c2fd805d02ea079c4088793037e20540bb8208837f0df40a586bb02ea00144998313030e1e9c1008e97037e246a104c1af132e266c02185fb03ce202440c88110f26052c0028933011e23941b5816f1a8e22ac6ce899c80bb052c38680051266090c11f8257049e05dc0f788e501ae05bc40a88ab006601740b141ef8d6a27820f3c00512661b0c1b58208838f017c02441af8bf206ba0dfcc5111c906be0a586bb06fa06bc0088313047e086409f8b13133506be2f6814b0e1a001449981af102a01e406b88e4835f06fc4728005038e24ca0b1c37d05d5052e002893303de23940f381ef11ca052c45580051266039c0b183b9077a0e94463899d1236) (ReplayFast.packedGroup 6 0xa346b0444d8d86202454188110f26146410583b904d90d3671386bb008611bc040846f069a289c50b434d8a2a14642be8888850b1cb42be866083771ad40dd428185023be20fac62d0c7612da0b3c161074a063205cc285112202e4356844d10ee0dac02784ad0ab2059c446834d03521b0c40887b30bd221ec36d83e9001e07d472744ad8172146444184ad0dae328472f8b20895b02e4448804f0d5a12b472f8704895b02e4448804f0f81113605c86ad112211342248aef1aae12842ac444d81721ab4386844d0ac6156472f8ca1138e146426f888307f212b41b28879083a1b0435485bd0ff6164430144ad850a224405c844d1cbe18b42ac8519110617e444689c709be0fe42b388730ac632843568a750d86080440887b3095a1fec301830f066912b626f81b5061a16f435486c110f20f640778e7d083221ec00782d115811136448844d09431464713444d817222443998f2a869b16ac32a84c70812285a087ccb7001d02e644988911be22244415887f09421874312800f05d2043c43c83650172123443d887706162b0435a87fb1991043e4488aef112217ec36088910942189400782e9050a170444180810a32289c51d8579069a043c774844d10ee1ad4731444d8c4a003c30e836b14ea0804156410f850a128444185190d82020451d8a270af20d34312800f105621fc087887706d60ef436183ad14ea202417e831d156619d41718b3a869b220c312800f105621fc22485c5089a043c43b836b077a1b0c1d68811156a0c0417f87931e6d043e36084df0d6a0884184810f09f2355c1a687fb0aae05dc6e344a1850a16b43638891130221dc35a84a10de6277440b881d06ba0d9451a87e510f21724184820103de1fec11f8aef0d820d4c1e685fb0e2602046b441d98ab21274159861d0c6612dc2e3844903b112861e083ab0786003c171815d10f507d630e82b10e6622420abc15703ea024a24ec5590e110e26265838889230dbc43b8365091f04a446a412788122b8c26381270b4512361de852a88f7076c26f897885db0bb421844778a26334a12ec6e503aa153c0a98181110e018412e445d802a002c009844282d31cc436f857b02d10b561c283d6837f1cc40df82d50e3d0f5e0ed8731086503a608280e8874f0f0420b841b07ae0e9a074ce9511b20f0422e880910322a0c47280e90c4a1bcc37c86850a76171c2248d5688bb358446c4389934e02fa074c8d906ca1b0c47688d908ba1a3c34683c1102220243d988190d6223a43128aa913be1be447888d70a761cb41c480e90e3d0e261b283cd0ffa105c26781a9071111761e0836511b620d435888e90c4a358440888090f6620645838a4708ba1be2074c8ed0afa23942fd80e888bb15042c6445989f213dc224853b1ae1113e18183df1621101e0e984cd0b450f6e28e8a5887a30bb4007431f8c5a3a0a16cc56313310b562c085fc82d305a427e4225870a089447583f31f5d0a46540829085430db41b18873000a226a148ca391aca3ea44024225885e28ac21a413398aa39ea089c14306f2001418883e50db63e845a2848f044a044c69685b5052217e409985151389089600286db1f4205ec0a185bf04490a4e06785b6852300141bc83e506221b6c5a2848f048613ac1628f0b10ca1b0461882f1188610ac0ad89d1013e214c23d82230dfa0ab2112c311138e137c1ed4113999a0b941128e1b095a29941bc831107ca2d1416284bd0a5a10ac0ca801302b5022615886d70db212dc53b405b8a2a14642d6846f0112201c40888090fd61e4c541803b0b96016c5538ecf05aa147404082930542044c09789010e760f3c47289f11235044e16c82bb121a1f2c32f83d302260a4216cc73b07b22b1a150c3cd10f2222444883d909be225435c857d0e5a13a2149c3cd06720aec04788890d82137c513857d021e225443b87cb0227082c150410f86ea0c243e387fb1765016e04085c106ba0d9402d4089810217046b086c306ba016e1b5836f00b6319c48088d509be1ad4076857119ba043a02dc35d010217040478293111221dc36084df0d6a0c240f78a2701ea1fec2b6857d0af208fc3e3888502ee0f346e38089098e155c5898bb500b616ac042873302262b344494293811e222443b86d109be348a089c35d081a023c44488770d82137c28681ef144e044c3fd857d0f8e22142038ddf070e0a4a15dc8f7011e21fa149c291011e2ac443b4291921621e473788f285070d94699426b85260a4458c4239857608e2109c65d042634220a0c3b30da6370413581408263070c51f40fb826203ec496828319a6075416c8adf08ba1a7c36b86d901e2037c18f8bc685070f441414429800a23ea141c45d01ce04ce28d888281f71ab42b3842901f62b4436b86d9169903ee07d828308b103ee22780fb0e6a11dc476866b039a04ca243c6ad0d3e1b5c36c895709f511de39a80e70cd503ee356856701f61ab42b380f315c63b32214c429089e12242b38bbd0e0d114e6028e0b10ed10a673486ad104a271c14142c586f20b141f28311096504c6214848708a60d740988c0510c61cd41b6889082631ab42b38ae7123a0734073800502fe325460d8131009a01c4254847709f61a7c239448788520d74356848711b232a474c8f44890f10a41b1845508ff097c47a4479809e0ac2229c46f08f2))) (q (q (ReplayFast.packedGroup 6 0x76c2ac8cd301b907ae491830306c6011c5ac88b2833f1c0c38386d703d50086034837f081a248c02388b307660edc0c0800f14ce26e4187830d050e088400b8021004e14443058a688303011c45983b3075e0edc00788ed1ab226e2034c93b008e22cc03481b512460ea40c0890906ca058a0c0c66b01a2353447640699276034447680471166248c03489bb0d6a01c4448811f06ea1bfc484406981a223b404386b5137203444768867023e0dd4034411f950228e47a482de810f1b5466b848080e72244038c383097e0c82031c1b106de0ea4767404785a6224402380631276034447680f30a361102031c49b008e0b4c44880631372140c0ea8cd30ac221b46a5843505ca17f428e819f034e25cc0c088870b4e1314038406385a6224428d804700e6021c4918063081a26ec16988910ab6075413e8a67086901ce03186e905a622441b689bb0b16156c0ea82030192047c49180731e02242400782fb0a59047e10180c900c61ba42c581d50ab626ec36382d311220db4206804705fa0ec413e8a67046210ac484817f079a04f41c5811f0f4a1e6454e427d85fa0db437b851d0a2e12e44d64231881a003c533842b030a018441b420380c61ba42c581d50ab626ec36382d311220db420680470462003c533842b1e5e0f3413e892307622824101878b0a3a20dc51a897319f2101a118c2d311220db41e3820300e6288449142039e4e2422039c2c50d2e2b12031c4e500c60b4c448851b0ab61cc4293406385a6224403188ed01a2080a031c06313720b4c4488073040724ec28d81d480e7011c4338f4b118a248c034c28d1211018e260870d008e24ec667886107e621b2023c20309ca10341c380470f5226e41bf88ed06f2242417d835d05a6224403480630dca1b8c5f0856500e6003c533823080e71b844dd868f0dee3cd44d6406384060b4c448835d09ca0dfc4768379121210341c380470f5226e4034807305f6018c52d827d001e0f1c28d855b13420fac28b89bb13361bdc4d686b10aba2b8a13ec40d070e011c13e8f29046101a628d855b03aa108c44380691de1018e10184e505a62244213806300d2146c2ad84231de2221a034c0f100d22fca031c20309ca10341c380470f5226e41bf88ed084234bc13e800f078e109c0398017073639541ce854f068209ec5f0814d0192024c2b2806284fb0b0c3e880168407139420682d31122080c07d86ad051209f428d8cd284fb0af465a827c8407248c272837f11da26e41d882030abb03242a7c4e506fe23b41bc890905f60d745ae420385a6224428d8203137114b637b89ad0a2e1ac4571899a8a4f14b45d2420389ca156c4918527001e0dfc47682d304062242296c57d0b49080e28e89730e86080a293c4e506fe23b41bc835d05a622440af895b0a06156c0ea818502fe3cbc0368a2f0a2e266c26f8ae309ea1ac4224845f135a16e453a88e10d85140e169866a89cb0b4c448893b0a36034447686b501e6156c571899b05a6145c44844c181a2126e47682d311221ad4079851b0ab62b8c5d242d385a60e0c1c2843b91da034449d42d381ce10ec4d682d311da08a6114885885a710ec4d680d11276073409d86b100b20b4c4b9426384c60f5a169c5190a2a0b4c4cd443b8876073c09a813b01f2014c24d80d112760014484836305f627cc66987310d8626e44dd88070dee1e540078959079a130224dc43b039e04ec029804d026a23b4730832d1b36030c5a944418ab625fa21dc43b11da0a047a2443b81a224ec0e68c2513250c865408a6d002d0b7e5a9832c857f08a41858332857b1b64646428194722d4a13ece0f0e061b5c36c8be0847b16f411e827d03fd08de2b385510ac6156435686db11ce08dc00883170502005211bc38509be139439e84f904e61ca411b80591a9e04dc083844084e70e1404681c5119908de2c38093011a137c41d8107167e2a841cc8a2704fe002c221422584e6003a0c9c4df1aae288c3cd844083230b7c4c140d58e56089205bc2bd057e255202ac1930321007628c851b09fa007410786c31012206454185ad064236fc02a86f90b8e291c77e894280ab13f436188091032146428d801d064236fc107820705f6201c3ca8b5110221e4c3f585130c4602dc3b283ad00aa0c143df8989046e10ec3658a4d171102de4a085fb12b5007617d86c3100e1e545a88809150620443c985ad152e29d43a9826d003a126c37684510ec21eec05b876901a9079e36188091032274c2a183c91576140c33a86f91afa081c10781e68a43146457642a38546003a27ec5190a2612841b1802f15d9128628d84a089d71894105881f163113a622084f889cf00bc47a41458dd205143f044dd87b621da26cc8b5148e150445344d589be1ae42be850a81ff21cc07f88aa89a7076c1c084cd94ae003a261c9a70a6d12ee2ab8cfa8973266c6b5897289670dfc6248a390ff61b445d644af817221f2256c1430943128444843ab912a0d361a68890864f20dc216414391221ccc2ac87070c76328438286950756225405c887d1e5621dc71d800f064e22341058c891b8e18740218b190fd21e4c0a1820b10f2301417d8b8b1f26222c064887b067e21ca1d5c55907561a3467943ab8e661b541d5871b0ce20ac21d5c57d111217ec28a8882851b0c0c1e7836507563c6c20b85750132) (ReplayFast.packedGroup 6 0xaa6721800e854f2bac00742a59c6e003a14ccc3b001d0a066ea800e84fb2edc00742799ab2003a13ac76d001d09c6693800e84c724ac00742619512003a12ccc09001d08de424800e846338ec007422f950a003a116cc87001d088e1448c9684432f24007421d85ba003a10dcc23001d080e534800e80c30184007405f80be003a0f9c271001d01d6144807483d709e400741e78512193a0ecc2890c95019e033800e837f09d4007419f85ca003a0c8ca07001d0606155800e82cb0a9c00741578552003a036c06d001d01ae035800e80cb0194007412d8c8a003a08fc2a5001d0376156800e81ab18bc00740d18c7e003a057c63d001d0296111800e80f3086c0074073845a003a038c2e9001d01a6110800e808f0f9470c821d1591008635c8934802f01a44488021002e01c449d817b121201cc4dc8047116601e47de88ec80f301c40b2893a80e301cc4dc80691122005c0108047116603441b781b1078623b418586b500f224241ba85ef00e2349c1e689bb001e17b43638bd7140901e6034889101a223b403989b9008e22cc1b7801700420ce403c89bb07b227f43d5851d0a2e28d44b9899b08ce2f0a03cc5010be60b32039c0691122146c010807304c224ea039c0210db601a4448801701a223b435a80730ab203f45d2407380e601a4448840d0b521c345314073804201a444886db0a361202038c3fb0bdd01a6034807112e501a603488ed00420c2c237857080e3005c24b4069802e0084068893b070a01e44dc80690dc20fac0388017030101c628087310b7606fa034c9bb01a224ec002890906c60bec02388b30792005c4ad8867075a08c200bc0691122005c03888ed01a20d8c49d8005121101c635a806900e5005e0348891002e26e405288ed0d5e01c2052c017137201a4448807981a224ec010819108ee266c06a86db070e07cc35682370e11005e0348891002e23b4068893b000a242406e8047116601e44ad8867079219a4361407980d2224400b88ed01a224ec0028909070a011c45983c901ba00844ad8867001e07e403c8f270d86032406680d3101220644b24079802e23b4068893b008e22cc4ad8867135a079c05287311375005e3748069112200841c1830b00f2003c110822f198a349c08f832d0d1e191c06c829f002d01e603c80af025a005a057c021061601a444886b51c6501e60348891015e01e44d6804711660f2c06e895b10ce1b0c4d48809041a081440c87470c9904b6010830b00d222441c18217126201a4076889081bb01a444880210c3a03744768383023e003c5eb86b301da0afa08fc02106160e0c1108cc51a4e0cb4348868f01b2005c13a829f15820e84173815681bb01a444880d112760e1401080471166256c43380a513760fac06e862503ce299c1eb40dd81a224ec0348891000a242417d804711660f245ae80d1127602944dd89ad019217e44b9851900420fac0348891070a098c11540a580d22244068893b000a242417d804711660f244ad88670d8e0eb43618f27135a201c40480c9019a034c40c86b11afa302c29d854509ee16bc3ad4069808e22cc4ad886700d226e416489ad01ba047c47680cf079204b405283ad11921b0c55d83010c46187c40484650a7e19d2052c021023e23b4068893b0a3626ec370873107d60292096c20b0b6e2f5c4fa411f81ba01a44dc80471166059449d81b107863b3c35a83cd1372008408f837512120f644dd86e1059a30ec7a4815c81bb00841ae836d11da0a0435a8b3c814b26445d2407d9582003a034c0691376146c04340698d5a1c34034835d00421b6c02388b300fa103406881b111da0dd448483d9014a16a424e80dd077e003c67685ad0d86202454181d881bb01f406888ed00d20d7402388b303620dd43918908814b008436d8047116633c400783bf1d9d01f6034893b06fe23b428d80210226242402388b319a6067c2b7861d0a9a32cc65a83c5008101a60108069071e24ea034c0d101ba23b2010c06900fa00840528908804301a40108385025a2242010c07d0a3607ac476836300fa248c02388b3004226544dc4021912207ac476836312460bf4010807d0d5a080c4dd85130d862d744cd88070192137c3ca89511c5233744008a9c8407224406a80688303125c4c940219246011c45983af004223b2096c51b00f90296002866a80fb01f4484812d014a1a543538313062a09f400b897308ae13e2052c07d1212029424b8298814b248c034807d12120de40c080051122011c45980a511da033c10140a5814a25cc491806900fa24241bc8181025a0bdc35a83450bf224644dc800f135a2f5c73a40a580d201f40528908825b01a403e8909000a22440968258853301a4052897284fb01a4052c005014908c62f689ac825b0324034807d121200144488923025a1a543538309053223b4279836d0a76156450589b8825b0324034807d12120de44918181025a3d24476820380d201f448480051122248c1b68a20825b01a40028891008e0fb409686c1174901f603e88ed03d701a40b2c37f01bb1ad408f40a58a3a224203ec923060601a402388b3075e0d8c0f580c9019e22441c281db045601f4612804d01f203744dc86cd014a1cc44dd83df153a1e5c3d188190716059460540a580d207ac06480471166033c44881db070a08ac052807c81bb)) (q (ReplayFast.packedGroup 6 0x226c1e680908223227c09f88110f66044420c8aa7001a22dc44f83d911360f3460788af000604fc40488191bbe22d41118fa71f19044644f8c0f115e003445b8003027e202440c8ddf116a02d42ac86ad15063e241358ecf11660f4c399856f113902d60d08c0f115e227c001882f0a32229400f844d113200340768383068e01646d58138801b0034043c519159d007e1b58110801b00340018c0f115e227c09f88091032007c04388b4803f0f0453d400d8a76007c05a853b0006303c4578f890b5a227c450813f1c9e202444c8a8310321ad429385c7001a11240ac8d570951056624c8451125e1ee43e985490782188205ac0b5116504fe44f86c31ac20dac1b7889b0946226200fc8b30a4a147c29d80031f12303c457889f016a007c45a83c109d62774088c5271131007e393801e816b000c60788af0c3a189445a86ad1439007e3568aaf0c5a3dd2001c01f0d6a056409f88b5000622cc30e801f0d6a227c4508a0f113a01a40388ba700fa0da2001c01f113e04fc45a80b50d86202440c86b50636303c4578f89114220bc3a98b95040222740888ba710e60da40f281bf02e622dc3708c530532226c1e687fd012a000a0b9c89f003e1ad409f88b5016a303c4578f890d86202440c85ad1506171c22486c70de214ec6ab88ab0202056616f889a827f3a4c09f855902e61c1a09fc51b10e6007c35a83e68223007c07686b5113e2284688824d0326227205ac36f06ca21cc44d805d81da01a40f7401f981e22bc7c485ad113e228444c836b0d86201c40888090fd61e4c40c8159037a0ef402e8dbf003e0ae46bf8e4b0ef61d7c3b987890fee04fc6058b090646081c088801d016904fe44f836b077a20bc45086c31012303c457881905722a0c4088793100e14ec09f86eb0a3207a64c4826c827f303c457889f06d61b0c4048a831f1216b46c985c6803f303c457889f11320dac3618809103206f41de8dbf02b22a0c7c485ad114204fc00f85c70df212643a5401f913205640de813f181e22bc44f836b0d86202440c83bd1b7e201c3f58f891142188c459874b0ebe302c37a8789116e007c36281110e5a0f344c885fb097104fe02e889f077a0dac36188091032303c4578f890b5a1b2c37a853b0a461d8418e813e837b226445981bd113622d4356889f06d61b0c40887b31f12228441781e9015e0fa4027889d02ce22dc71e8a77143a144435d8cb915c2084c1e687e30a06105a0dec8b50d5a227c450882f11660fa41164159913e0dac36188110f2603245d1889d00ba22d4356835480bb227c1b586c310221e4c40387eb181e22bc7c488a1105e0ef47938b5d0656226c180811711661e1c08883cd02b221cc02e85fb037905667c48c0f115e227c1de8f2706d6228436188110f260cac5ae8687105e05564ee85c5055d019618c839b073a08940ac8155012609840fe806501b9149e1b2889b06de128a288ccd7056107a63f883e91b05059e0b386d307a607a2281c1b910e50da607680e101ea0da43fd44e5898e119a203c1510fe10f9e03483831a3e101c792435587d222ca116c85b1139064e507889a80570de41aa402798320f1c1e480d501a222a43728299004e214c427839c804f001c1e4819318320f1c06a80d111521b940a8831b014a08b44f2838d044a0b9c1cd8399004e00ac353852f09f508b61e481510343146c4394193878e0f4433c843082a3064c1e4840d18320f1c0a8822d0eea0d8c3618807146a1e5419b83cd07d60cf40a280f902022f0c455856d09be068213cc69518f506862fd883a8327241c0a8c3c918320f1c0ed88eb038a08941f383990326056c18c81510736068434b851317f222aa0c9cc19078e23ac11283e707320e340ed83c90dca14bc14c8513032622aa087c0af0d5e1c0c36b86d914ee1a840878279096e01c424d427986fe09e2013c02701ed132602d8042898307540c244bf8f262a0c13644bd823a298219bc40d05f61dd217fc72903ba261215cc7ed1c960cda15bc02f120108e610e80d503d60592088c6c310221ecc2d684151d9e36c404c8da4816b26dc11c85dc803f1b0c4048819077a36fc2d688070fd600ec40887930f66274c57a8a7506560c8c21c801f05fe02d462c87cd0ff21d9415b82b902221772253c015094d12e645284a98a2a22aa190c0f501c21d72039c32100e60cd2253c013001612761b48846888303b43fd425384a613da039c0730d450cfe19f844085db06fc77c428980f225320c0c69f09e624845a686e7094e12a40df8180801f0bb4007425d84ba003a07dc28901f506de0db800e89373074007415d82ba003a23bc2891bb9119e4fb800e85670acc007429b8536003a232c547001d0146028800e8883381400743e987d2003a213cf15001d108e506800e884327fc00741f983f2003a203ccc5001d0a7e14f800e83fb07f400743ef87de003a1a2c345001d048e091800e87f7308400743ed956e003a1ebc5d3001d00f601e800e871f3cbc007438d9c6a003a1c5ca25001d0d0652f800e86432ae400743159992003a17bc4c9001d0ba67cc800e8093012400742e79e26003a172cf29001d0b7e731800e85bb33c400742d39c56003a166cf43001d0b261c6800e858b12f400742c385122afa15fcea9001d0af6779800e855b0a2442a42ab8586003a143c287001d) (q (ReplayFast.packedGroup 6 0x237c02d88e8816b065c05e8ae3023102260a88051016a1ccc04484b712fa1d32044c733091618b40444173934e233205ac1730c5a1b5c05a419383b62f720c7c37b1d7905ce0b985350c7605ce2ac86ad1699054636a85110c76054436a873302e618d42bd80150016004c222834e82e718ec0a881730afa15ec63f85151e2105ce36a87330c69054636a873302a2197431685f082a318b432e87330b02292c2c0862d0daa1ccc2ca84cf143a024c348868d104d052e2ca8a4a828b353c2f1413983fa029415140e991aa03a4477412b814a0b9a089c0f30005043e172833e82031f1402840ff93aa010a07dc1cf0005039e0cf84348187112405dc53b0a8613d4058c0e70005027607882e880d70f74253405180a22972032c3b9018501465ba80b1110a23c403589bd00a201941b18aa30006073c3618811002e1e4c39c809d127d02de2fd80168163005c44288f100d626f4028806506c602c40e7800315462d6a058c06b137a0144321893f016e20443c98b5b013b2214478806506c605144f680c912c621bc55189ab10b6000c493855b054901ae028801719b201ac367893e80d7014466c801700d626c4032888511e20d8c3c68a7700ca2214478873b015e0ac2028cb7500a226f444288f1016e20443c980b10176103404e80c3878a03ec001409d80a226f405b88110f26027405dc6ad00ca2214478893f155a1cec23240b1816e20443c98051137a1ab4032888511e20d8c17d8a1101622ab423240b780ca22145fb88f0816301444de809d8d5a2ddc232405180ca2214478836316ea2a8c00180e700a224fc1c281cd184a3b7a028c09d00ca2214478836316ea2a8c001811d01ce14644bb805100ca221447883631546000c0a282fb12c621bc57a8b5d141e083c10389270eca0aac425409d96ea2214478814500ca02461b18fbe80cb2974486802f0a260192047c043002d0196032806b8bee005a032c90d110a23c40328a5d000a0dac49f40658f1a221447889b1011e24340488065112a001449f809d124e2e8c62880c904020df400285590d5a0cec03584f715aa090c0db869b0682252204ec091011e1b6c356855905663d841ee8e2109c22434117833b17d50246047890d110a23c47c98065124e2254089893f181a032444288f104162434047837d029601ac2368e10811f297444288f1137a2434002837d127e0dac047809113622a8c00181cf01ce309204ac55b000502462fc808f921a11a4047406b934e04ec09a80530161019625e801680ab075400140278d5e109c087401f876e2a92001c003116500361e68729084a256407c81388007000c00f889d02e61ba40c780270d6a0e3444c80550056003420381a080571ce44f2800e801b003436188091032027445b81730d8e1bcc30e801f113a063c013868f0d2a1ad444c8055073607ac14c827900060e341e8802b01ba0194402805f00d63bfc049402b803e2274013868f031e1ad444c8055053209e43468695001a1b0c4088793000608040528323100a0cdc061802a804f000c0c783d1013a22dc0b9801f113a00343618809103203fc44c80550122226c16d8379000a37dc0ce860103c2027c04a861d004e2c5204ac24f01b9024604881a1013a22dc08088ab09be03fc44c82fb02e61b1c00686c3101220644088793000605446ba4091813a22dc08088ab09be03fc44c82fb00aa000c0c783d102e61b1c00f889d181e00343618809103220443c9828f1aea279401382250bf6047c10089871dc101560b9801f113a000c39480910ada015439c81dd1349015600f889d00061ca404a800d0d86201c3ca83e51136027445b81730122015441786c7146a0f3438880b700fe1d444ac83370dd2303c457880910322284095882304b6101c377887309b202ec303418f82e6303c457800d0d86202440c88110f26351c44c86b501fd007e00f8173800622d439a86ad02e61c0c382862d197105ce00188b50e6a1b5c7848cb90e9903fe07f8002803f20bc450800d0d86202440c8c0f115e027445b81591132007c554806902e5007e04e88b7001a20bc4508c0f115e056444c801f000505ce41788a1001a1b0c4048819181e22bc04e88b702b2226435a86d3100e1e8400186f3155218741e88ce9023e226c133844e82b30ec417e83ac827f0ec4088cf230d9a1bcc4c482b8813b2c8c28c809c81ff0dfc148409d801a1b0c40387950006027444d8111079a0fac1f987f5113a2794181833d01f204e426a80fe82730e145af411180060bcc16a8873022215f42f2411180061cbc60788af001a1b0c40387eb0bae1c844f2865303122e2408888ab0652118a04ec00302721aec1f88379038e02746f4413985e6000a088c12f03e2020205accd30561024600686c3100e28d400183cd07d62f0c45b40878e720bfc175401f876a0dfc14d400d810e000c150889906ba063c43988b30a3a2c8a001c89f003e227c60788af001a22dc001813f101220646ef88b5016a22cc3998091100e28d408887130d8a1202088c00d116e02d408881a9113e303c4578003027e202440c8ddf116a22cc39985590ada1692048c0b5113e303c457800d116e000c09f88091032377c45a8f8907a6227436d80911132393c459861d08f1024644f8c0f115e003445b8003027e202440c8ddf116a0f4c44e86db07b2) (ReplayFast.packedGroup 6 0x1b0c403880912e6254440c8739122a302c37883cb0c3a10840074019802224b401080510a3600242ad80030a7601e44ba811d142e137c00c86b509e213741b680cf0792007c6058f0f18cd006600c8011125a0084028851b0012156c00180630a963c4429d807912ea047450b84df0062051c12388210f2604cc26e837f17660c8410b8176806325bc03c8975002224b401080510a3600242ad80030a76047450b8081144e2c7c2b6857f0b32165c01884dd06e625cc02384cd0faa24541d98aa90866205c1e6829480630db406783c91f721b0a00cc011125a146c004811d142e137c34a80190102289c2868b1f0b32165c0628343085d0066350869505f21a9403c8975002224b401080510a3600242ad800300c6152c788853b023a285c26f8169028e205c4108793037613744a7830b18ce24541b389508023146c00480630a963c4400880cb00a1004628d807912ea002429d855b00060f0c1b78c2a8013047450b8063002201e44ba801900a204740048c6706ce018c50b851b05f600c4496807d010a1ac40d08f26810b250442683ad12dd01f61e483b1078e000c48a81d504ba0aac1c782bd0fdd00c61de89c8803304740048c6706ce01e44ba8063142e137c28d80210d7215f40978a73125a020451787551e221b7417a80fd079a13741de81208013047450b80630012004626e86b514621022004c07912ea006408e8a1709be146c1b6800912de1ac417084f3034217ac620891480130db418d807912ea00640048011023a018c2e0845f09ea032407b86c3102220243c988191412351c15589148033047403c897500c62504426807d0d6a1ac426e896f06da021427a845f003202d478880cb00a21b0c01888090006206406783c91afa0222065c11d142e146c1ad89728063018c05a8f1100fa021427a86b108be00c47748449023a1ad426e836d12de1a3c03c8975128221341fb8159122a25cc5828238816b01f404284f50d62018c22f80191dd2047435a84dd06da25bc3478a170d82137c28d851f0af214e4513813d010202d40018153122a25cc1428051186a1e84260824b125902d61b6807912ea250442680cf0169021608e8a170d820214513808114dd02d63618089879220444048ab50f26206433a8207019636fc2a288a2810b032408e86b509ba0db4358896f0d2a285c03c897500c6146c2b6857d0af2014478886c70d86201c4088809146a1e4c40c87131412351c1e683fb122901f608e8a170d82137c4908939035e068c51d40798a3604644b940638a3612240de8079125a018c1b7811d142e137c28d81cf12de155c4a0884d00fa214404284dd077a25cc263870f0b461cb425e81a9026206b44e4806d01a223ec25886c110ba30bc51384430102143c155824903e624540ff82010f59021635a80f315c501f608e8a1709be01e449680631076146c2ab807d025e020404286b5124203f4279849f0b42168c38a80b5061a111a042c11d142e146c03e812f010201e449684df00c620ec2ab81af0d1e0a144b9407d80f224b400183c3023a285c26f80631076146c2ab805112e6131c2d1819703be02a404f808901a212c422d807d09ba06bc4e48f5f0d1a23ec48a8a27185e0784221407d813e02a404285570916137c35a892100fa0642044c11d142e137c28d81cf12de01e449683c306de197a03cc11d142e137c28d81cf12de155c245848900420144044897502aa137435a892115c613cc0798449030201e43128aa9103a1f9410b837f167a1b9c5b580fc80f3047428d8a1700420144044897502aa13742ab86b509be248403c84848303000c18680110d6a25d41e583b700f224540c082ec82ab137c0e7855702aa0f241d883c7000624540ea806d055608240c2415586da25bc4a0884d12e6131c39c85ab03aa077400180cf1e4e0eb447d82f906f229fa044c51b09120222031c51b091206f428d811d142e137c2ab815509ba1ad42e78ae301e6000c1e1806312e5055628d811d142e15f402886c709be073c4b78941109a0ef44e4897303e20ef41b78155008507c61de836f03cb1b0c0f1c811097e20220f0c84d0a36073c4b78941023a13740d6836f0aae12240088009062606fc155800301ee056c0f184f507460b341e682011eb5018e2be805106de137c0e7896f0cbe155c35a8ae301e6000c26f89210afa01442bf821d00fa24541e98062839f1ac40e7401f8a76007c21b892c803f220c28d854b0aae3c4429d801f122a0f9436188091032302c1e5821a803f220c00f88210f26315426e830903c1078e441851b0d422e1c4b0853b0a96156c78880030dc6245400f88210f661e4c6608c55125a13740f0c3731765073e2ab8b38837b25d4044c08912e503f635a80fc828f051c605801f02d21b8c48a41a38102068a0ddc36d03420c920d1c51d14dd05de1208176818b068c1a480c5022905a61e483b709ba245418581ba8043147428d873116ce15f40b4812f010200840de854b0aae3c420dec731096a16943fa89e50abe1c82010c6dd0a6200820b4c51b16ce15f435c8731037a05a4347869f0dba141c0e7855708b9073e2d084c5169906f6398840a83430324067809515c500ae28e891f0bf22452007c3d1001e00ac13089a104fe0724647419d8a2a265a0a8c1a91d9d046604487330a9a27342fd81e2817b))))) (q (q (q (ReplayFast.packedGroup 6 0x16b458c85c70402112428a89fb133a23bc35a84df09f205dc076836902fa07fa165c01f009a187429d80d284af0f04783401f8bf6007a11ec45d019e068c28341e7819e068c028419d834a067200fc01f03ce010c04081a51266031450b41e7803e13fc28a8a17018a24b200fc119003e25d40218081034a069e28a899c834b033c0d18a26803f013430e89db003d05de1848bcc822b002444940d38d8e276436140158a9603b435a800b002a004c056c44509d1013616680ad0956013417540ad809a0b340568739022902b608c84ab009a02b406982dd09a5045625582e481a7034c02682cd095619ec1748529017d034e056804d059a12ac0ed82e4815b0134166835d095604640698739015a27942fb81a503ce0b2c09140ad82320b74266407580aa10d2026c2cd022a034c179873908a617ec02686110c1a03541ae84ab012a05dc03a8493061a085c0ff823d0cf6095c0e389e5015a02fc0d38092822b12ac1ae862b0bf6035408a804d08be0bb607686b512323b846b1421b9dba24f208ac2cd018a04520e4c21d0436024a08ac11901d203ae09e8bba809b17ec02182cd0102045402682ed01a50136069804d000e0d742cc80eb18de13fc7068dad0155045602180810cfa19e400382cd05de07242cc81db022a142450b42ef86ba10d2069c0d31db221f2176c04d06ba03ac09d42eb8a96245c1b18cae85cb152c172891685d332ec172c365194d0b3616682db09560b942a582d485cb1154307860d09ba0c2457786b504d22f32170c88d06de24da16ec5f703cd0b6644987e711190b562538ca6859f06bc0d68db6859b010c01785fb0407145401641a58bf617dc0f38287176a080a0bac1a502e90b263568d44857b1ab465885630aa233ac18f870285671ab439a8c450c3a39b469c42b1870a073421a42af881a0aae08c843a854b24ec08c893c84432a6c19c847e821308fc02c82bf04ca04246dc882d06a104e60d180cf145902861d085330b4e0284110813910a5030642180c109dd0a86030807c853f02c404a84f6853702c45714297803229e214ac0b1012a13d2148c1bf025a054c1d0428f87161a8a144c50d034a096a142c14f05a50a06116805084ff0354233419983321a3c346805103e21c3c65341998a9601ac0cc41df83e609220ccc68f0d1a014425a824b0b4a07cc0cc415f82be15aa0c1c15f03bd01d60af807480df057c037415b82be056a001c183000505fe0bf80028387070c00141d383a6000a0e0c1c100050186030800280cf019c00140e381c6000a078c0f1000507460e880028397072c00141cd839a000a13cc56700050396072800280db01b4001426b8aca000a0a9c153000505e60bc8002829b0534001417182e2000a0a7c14f0005099e38685a884bb1c342c5425b8e1a161a127c70d0b11014638d805084971c7c02842498e3a0142123c72100a109062c0805084731cc4028422d8cce0142113c3fd00a1088e1ff8050843b0fd4028421b87e6014210ac40100a1084e20180508413160c02841fd87d601420f9c66300a107c632e80508313062402841e18e3201420eac72f00a1073e38a8050837b1c9c02841bb8a0201420d7c6df00a106b636e805083471ae402841a18d7601420cac6e100a100d61b28034831b0f8c59a416182c206320c9c0890b990646245849a830b35043f8418192322eca0b7c439125d012e025816e81df0d94077417d8d3a18520bbc4e31a4505a635682dc82ab022457a40ab827a02aa042c0690109051e35682d8825b0c5c14f405f905a108a024c05f0091018e2e0806282571ad45c2410f89b61f7a06fc309088d034e1b780d28013147400440d386ce23d2055c8d906c6139a00fc53b0ab6007c37c40a98d1a1a744f1406b8af60142015c51d14a6002200dc02b0aa202a400d402b8056129c096856300371ab400d8700805702ac035800301a6014405c8f5f052e00aa069c3dd0156144428d882b10fe21ec1a6885b10f1006e027801a81571ab41f4801a813b1ab42b182b280d71ab423982c900d5022604e83bb00060ee4044801a815302bc00d409d8776000c1dc840d1a0a0aac1de80df021e22040338147013a1a2c0f580a9011a020c0a68b05073205f43fe8ee481530ee42068d05077a0eec04e868b03d6000c15580df021e22040338138813b0ee41dd8003081a341415583bd01be043c4408067071e060c0ca812b014602ac05481390556037c0878881028e019c72081eb072a0e4467d80d305020272095c2ab01be043c440806703060e3c0ca812b0125051e3478482821f0c6408740df81e2037c44040d385ee0fec6ed403981a603344514037806e00e45d08838827b0dac248413386d61132098c36b13a500ce0528032825f146c05c41218232005a07ec72d00a103de206831b01b210ea079c6c705de30d206cc51d0bf60022067c57d00a1032e529896f0a3226b4062c2f30e72064a05ac059044e200c06c8dc88113019402782cf074a2efa042c19f054501ce35a84f7043e01ca03ec185000501e61c0894680c732cc31b89b8808f155400140318512085427c40218a76156c605801f8786000a00cc55300050046101819f13f20a8a007c36308510026518807912ea0044496802100a21b1c28d80090ab6000c031854b1e2214ec08e8a1709be00643608c6706ce) (ReplayFast.packedGroup 6 0x2d605a851b111902d607880b5034f353448240b5870603b435a80c706ca144c5018997123e0c2c1998181042e02d2078c0ed0706246435a80c7135e3b9c48f8d4d120a0d9418183cf01de1eac3ca8cdd067a03e452840c781e21ad444681130a36145c04a80c681e303c408983830d6a2464199829f042e144c4cb80b50431049610a835281e3044c08e888d061a0c3c40183831ca5011635a8069008a044c4658335023a2232022c0690d6a069c374840d0786071448f80f106120dd44f080c901da0da444682e1047e06c40f08265008a078c1ab87c701f20f34092876b16e1078e12881a083c30b4455341c5834e0f0c03486b504e2344416f835d111a24140d88ecf036f0f341ec805a829b0654111814c826706541138132834f26bc00389ad004f06f4013414d829a0e720cbc51906ed061e0308092823702ac22a402982ae047c014806e81bf0394196407b870601646a683470bf2294435a80ed01be065c4d7811b09f20fe4224818714ea080403d405b832a016a0c6c0fd019e069412384610ca62e240c44187861e32aa0adc04d06c10476353811d02b60c3c18681870939062e2a584ba830f0fe400440f1935e254c50789048007019c07886a70d2a029403880dd0546315c06a839500160064001417d86320c5c40d4161831209220adc0f707b5038e03380e300f904ce112839a81b7036c17989b881b710ac0998151039a036c1ac81d711d6071418b827b073228f4372815a82a3146c4494133872e10b208ac3110486061c70841098d6a0e4a081c6b515023d4a006c00d039a25c436188070f2a20443c9800512162e2c06482fb070a0f3419e80f90269003636188070f2a20443c9810312ea001448582fb070a19944458925033e07e428c800c820700144858b8b01920bec1c28059045604ec0e686651116249408181f88027004c73941038bf60972006c1db001a10aa009c46f135e1b0c4088793100e001c49e895f10d6004c48582fb1e4e284419180c90402012c4928103112604244ce84df0e7a09cc049838d05ce043e77484f88213144c06289b8820711bc004408b9eaa01f2025ca350f420f7c3c1401388de001c49e80050229001e003813d002621ac4af89af11de022407b889302062494361852b121600bc27f8109021e022c28a837d10d625d40f180590402082c41f81b7045e0d644408dab0096024a084c8ef01ee224c044886b12be14ac485813d06fa00bc3618103124a3b3c0d48a870a2a25d40f18c250402082c0848358821f0f341ec890b0622107a081c8ef01ee02244af886b027a05843614013800e004c081810f11be146408c410f881a10ea012c0250529040e15781030a3225ba081c2af081a10ec081840d009e027428c884d0265040e206813d055e10ec081820b021e06d43d6883c821f103421d81030416013c07b84af0d5a09e4058810f0e0218747278042821f04f434f84fb08922952081c04f081a02bc35687030e0e0b2436b8563096d027635681028027001c2068013055501fe35680b1137e0e2a009c12f000e043c0a8817d1d8613fc017817d11aa0f6435684df1a9e13fc206807f036a1b6c1c3813d0d863b3c40883bf0f66027421d8419015e0b447b08551025a12dc32882c501b6080427c8449002505f6206807f036a04f4289818b005e20e40be418b81121c8a0bec40d0d5a04cc1f4843a82cf0224295415182a23afa03fc6db0d5a09e4058829700fe1c220a8c00711d213fc044895310be00bc2958904821f001c06b81510d5a04f4289810f01622b8c48d8857129623940b386c2821f3b8c08e813d021d0546771811d027a09e4087cc830fad01fe38281f504cd001e05b8007081a0024257838300fd040e36d809d1cda0b241ee84b6818f2b8c4cb405b8d6a016c0ae4099861a3db203fc6b5150228e41b48e530ca1004e009840d00fe29d44cb891f020e040c13081fb04b638e4516407f821e0f5c48d407382260254039405b85320da2003c0df135e1ad436188110f6630b44ba805b000e0f6420a841902fa06a41c18893037206c40898151012a13ec012cee900f9001e36188110f66242c648826902fa2a9c20a83d3004a249428c89b9000e224c0d880c680b730b44ba89af0d6a01fc20783d9004a104402d82df121501fe61686c310122a0c4038a350f421e544d7886b03c2104c04c81a7070603b46a6890b031a062c03f86b70ef61e040f68925061606020f6c255089e1fcc0f682350c120a2c13741a7985a078420989750d8620443d986b5112633dc0d8809502262b8c0d341e19d9e05f41c1811482fb1ad4514814f95020da2063c1130d6a0c2c1988335192208043bf83d914ea053c67b8449018e02546f3415182261ad435384e30efe0cd206fc1e118d500961e683d901be242a003c119000e05f44d740078232078407686b50b8200942718d1f000e13e4224815083c310346a6821a82a3080453a846a804b03b435a840d1b5a1a9c184830b061a13e414f821b124a3b8c44080250752054409d4007800e3d420bec0ed045105de02680bf0d0614a412781e080c7069c4ba404d8bf60464255854b059633ec308860d0c1e018c4d782a9009a18744ba81770a3a03144494177823225d449e81770466010c36188091506201c3f585ad168105de08c89750d86202454180430102)) (q (ReplayFast.packedGroup 6 0x28649e88d9014213f449488410071028646c887d014213f405386c28143299c00b8195014209ac00c8ca704c603540f880bf82ae186c03086a501a1029e404881910221e4c403893d125221044878d0502210286058805b00060302024c1df0162116435386a301a2115c024408d8376058200dc01b10ed01ce3818705008e32d2031c70116ca07c4124805104260c1a02dc1870396034202bc19f00ad005603180150472005c1798073038e19b402d407380e6005a02dc1f30bf6016c1234073802a0e1402185fb0102069450b406b907a235a031c063002a07240ee8239134a005a031c015019e07240ee821d0bfa08e400b84cf02ed016e0678a1680af015421840538aae14da00ac1210029007e28e8974802b005405b8008802b014c00a801f10f2015c43b83750d6a053c50a40578056014c00a8893003e21e409881a100b621dc35a806906ea0c2413481ef00e60da411f87c7153234646fe80cf034a3c7415f8057176a029c23a80bf039e25a202dc82b10fe0dac01c836b011221fc385809510f60b8c18880d100c204ca00fc0151126014c19c801f078201ac074801701fa016c0ba8aee80b7005c35a809502262b8c577401f80a60d9400a88931056007c43b86b500d2018c1e18017051a01c407e887b00b606dc0ca830b02ba069c1118ecf06d2024c0d481bf025a152c050406390563e74146887a803f014c1b28015112620ac43f802b0072005c2fd80151056224c029828d029a21ea00ac0530056005409e8063091e007c00b89d312160404017401f80a60054031848f027a0334485802f002e023400f40cd80a600ac00b81e30bf6033427f810d057620e408540cd856e010c2d686c3100e1fac01d81730215005635a838301da246466e84f7027600544d3859f0b3206b41168a4900a1018e0298365067200ac03180e905861cec17d80170f161e543f5806b019a2674080c5151a6d033609c8bfd031901ae1b2833900561cec3c58795006e1e3c40e87af0f2227bc1058625160e36fc37c86f310e2064c36584990e960e9c3b981b30249018e066801701fa17ec03181a500d602040c440cd822e014c0668835002e0a342fd88d711be040404081a505810336029802b0306005c2fd80cd019e06940b3870f0102067422e40cd819a0d9419c86c3100e1e5401b803902e714544a040cd86ca252c42b80cc82b71ad40898314829b025417184f5043e3ba4068813383a601f201ac089006904960d586b6823723ec426828d1229037e016804281a305340998092815301a41c180de80e70684092405380a621f428e8a9a80a70884545892d0a2a00ac47a80731266068c0678bf901a2014c08d8e990151046e499813901f2236408d82fb11161e2c3ca87eb12b20f340c6801680a723d406880cf012a03ec058829502b6168c09d80531c3d0346015807306ba202c17d80d10f1a222a068c09502b6005a039c073054902a635a80ed1a3e353405489190666337427b86a118de04ec00a80cf02e6167c140407380e6034403481990d6a0e0c0768d4d1ac6347c1998919043e337400a8fa318de24ec2cf816680e701cc068c0d10316066643e893b01fa05d475a418b91b2062c11080ea831700ac420892911b2034401cc3c900710496121812481a3060c43e893b01a200220adc0fd019e06640ad418383c6005a08bc0fd002d042e1e180398d86042c4048ab51032081c1078d7d1b7e228c01c830116b903361e18d611e4e042c0aa8809019a206408b8d7d1b7e1aaa046c0fd023207c40f98515134e25d40c58654803f03f408c806b133a14544ba84cb011a007a085c5450c463c1a080c195037604041eb80cb195e155c26140158aae0052035c167019e068c0f3869f035e142c154823d0216139200fc467003e0aa403585a080631ad40184175819e04e426f870f02ce0b540d7854b02ea169425a818282cf06b40f881e6811b02340b341438286224a068c09501fa195426581c303a61684049806b03e609fc23380d1194d07b654188191aed078e04a80fb01fa195401241df832a078a0c3c14d0266061c03e419d835e04020cbca41049100ae0cb802a8197065411381de8057294c06581f512de00ac065ca5303da2414065819c83eb24dc00281ec805700ac47480f704be22320ceca5312de26b402180810339059e1208388821b043409c40cb819600ac474895310be059c49b41ed80122232012c095016200920f1c3170521065e0cb89ac83c31b6470a41c58faa287a015c02b1359011617980748057011449b802b111a065c0ed8381000a071435a80ed068e24642d941c5808a24dc015888d032e17ec23d417782ee16aa0d8c1d5070207342178435043a1f520d3c30b026501b6135806d00f9056e067870f0811052e1f781c103a208dc19340f183a2024a063c1dd17a902d617881c8808b011435a802b1ba22232022c045018e0efc29d80b50ab226bc0788c2b029503c60788365034d052e05a8557059e03c42a58db70ab201140ad89ad1a0607c40a5869d1f55052e0288241029503c605a854b0aae36dc2ac89af0a761ad402280c7111a03c40d882cf023a145c4cb84df0d52184c68181e68363031c20682e1016a15644d780450a760efc61540f1881a0b8444683bf01e2302c28b8821132e1ecc3608e4d13f903c644681a3171d) (ReplayFast.packedGroup 6 0x542029c003007b146c2574015802e000c0038015000a0cdc3ba83630056000c10586c310221e4c5088065001900560018007127a01cc08c400f812a19541ae84530162014c27a87c90275000e00780150006005c0ea805e803b044c1434015802a146c02c80150056007401e807710ee20ac43f807880ef016401580150006003c03b8083802e01ee28c877080ef01dc00b407989fa00e203bc1d503f201ac27e8994807b016400e800300560d741c2887710fe009e4158038803b003c0018027002a0164001800f00560d7403b887710fe20ac0cf86c3100e20444048793103204fc43d801703fa075400e803d0d3a07440684077870a000a013c02703aa005a013c19f004d017e034819f06fe048c21a81fd0392017c04f80a3010a1844008405980ee016400a4077801e000c5bb86fb0d5a0b24202405b833e0ac2028cee119ba09cc09d85fd048a23aa023c5190066237a020c1c101e1003e007808e804f10b40138434807f146c256402783a20722007c015001e128200ec1d5032a07f406584310496066c078400f802e000c015801d001e02dc2d6801503aa06c403c851914fa25d401389150c4a150c18186cd00a21ffa00ec00f00060e045bb803f008e10b4447842e801f02dc00a802b001e005c314851912ea26cc013400f800600ac05b8015002e007428c86fb16ee020446f8027000a239c105800f078a0bec69f80410a261e2c30e896b0f2a07840a381a314763c4407c81f1032d014626b86b501da359a023c21d038a072201fc003070a2ddc37d803f19fe312425587b11472124c0ec40338162309200ec1cd070a2ddc21780b50561000e00a8003003702dc2f1400b89fa1d4a001c017000602dc6308014800702dc00a802b0036002c00183bf036a0074016c043077e146401689751dd618942a18f06803b010c28c802d1d0a009c77581628037000c00a802b002e006c00e8033112603dc477401b8056000c00d84dd01ee020c1d5805a8037005c0de86fb002a04f4015800b00060efc0da801b008e3b440464047802e00540058003077e06d42fd80bc8037020c024400b802a002c762800b0036014400b86af0df606f467f87b50e06011c31682d480a30054005802b0036000c00b82790d5a1bec0de87010c3a18ec31682d509ba03dc72781bb0312144c0288209111101ce356827905363b32005c01700361ab413c80b10df606f4380863b0c5a01dc039845f14f2002a039c0b1052e255a00dc003002a00ac00b80730036016431283c1006601ec048846f0d6a044c02185ad012e0d7448c8d66812f0f0431289a90d86277412b820d10121b2c364854102de07b2048c1130a32220c47d811d06ea060203dc62506ca1ad408989c715c614ec12b40338c4a00cc72784dc80b721e407b88d48067125c09e83c1006603dc0dc84c911bd00ce4e98876803700540398017000600ac00e801b11fe01ec021401b805600540018073003a0e0c07286b51232006c019801b002a005c28c8026803700ac00a800300e60074072838312321ad41e0862506ca016c1a38d4f0352006c4898e8880b70ce40158015000601cc00e80e50706042428c811a804f037c47d401d827a009c00e805b004e020e1058154803b0124312820b05f600742ec4073802a3b1403986b51e3101ce00a893d0056000c46c82ad0122018e28984e68067353c20e8e88804f04a4074401b879e1b345024003802a00ac00186fb00c6005c01381bd00e604f43618169102201ac3d980ef0a36144c019801a80e7005c0de86fb0d5a01ca03bc6ad166e257458784fa80c7000c00a8ec5002e02bc66786fb00ee23d427381a109fe1ab40314077999e005c0578a670df60ce4356816903c21c042b18b6503e217ec34184d10106279c124824703461612001c0cd002a000c02c405b81ae242a02cc0170bf623fa001c0a1002a000c01540498a2600ce0178520803b030c0c94003802e000c28c80488007005c28c8e27002e146401986230c3e000c00e8059091e01a435a80ed0bf6093447d4059878606d465687b308363c0c15a87590a86358450182831012203c40c87dd1afe211404d80970b2605b40b58513016605243ed8576803b0f0c0da8cad0f66106c78182b5002e1b0c40488191afe00d43af80390f1201dc16b400380661874054800301121b0c403881110121e4c5418819003a1bac01a80018fd60ae43b380010b862624426803b092d0006191826d06560c04000401d8066187405480030d86202440c88110f2602240388b9916120c8c100801d1b22016406e831900b50076019861d0152000c00e80358bf6250200ec0890d86202440c8b09100e1e545a888110f260c8c103820f0cea0ae43b280350ef60c141ea801d047500ce71380bf0066150c1e18f06817f02244a286c31e0e277410788090a8214f434286c902de3622001c071091e236c50788d7000606541358019195e07c40f580be80b70184068405983be0374030806701a20c4441940038162235c02d800302f9012671385fb01be3baa019c0a90162236c24788df141e358402c88d71012033c0ef8a83103209ac00c8049195e1a54276828505a6124c0bc8032819f02c410f805a8143005401580a1019b146c00a40c18132373c19a40a190fa028403483830d6a03b41998d1f1232029e18681451061))) (q (q (ReplayFast.packedGroup 6 0x9e4356800711f2013c1334011802a00ac04785ad0032008c004800300220c6c075801b0d86034c01984ae80230054015808f0b5a000c00c80230012002c00e801b095e02a424780111ac2034c019c0bb1abe202200ec0190012000c00588d9015200f200ac0190046000c004801700660c6c07586c3100e204440487950f262a0c40c8037003a302c04480148067000c00c801b095e005c004800b015201ea018c0190c3a002c46c8a670d6a044c03480c100ce0372011c003000e24f2010c009000a146c43f40198032002400b85190069007600485410a7a000c363802b0c3e146437781e90d55006600c801b8a36002200cc01b0086006c001802b0016002400e882b11260d1443b83790296097400c857305fa13f41d6401986f221ec17183e50042010400c401d800a006e005801b003a09e41188890803b00ec00dc003006200ac2d6800b003620ac449801d08a621dc0cf86c302b22024448887b05c62a0c0108019038207440498729044a0e640b882a68043067c24a80d50dc607ac010811f02ae02940308847063228f200dc031001600240e680b1003a008c289801b06c60bec361838504b2201c1e689e90269006e05881cd0012000c1c288e50036137c040813b19ba022c3468032808700142564031806212b401dc6ad04f2002c0e680b100fa038c01d8ee9166e13ec34f828e807702c43568279090e01fc12940318076002424b8c5e80330064036803102fd00ee004800b0006016c021825c8063054c6e3401984d600646e3402d870a067c12c83cd0e520d2c4aa40258d6a03b41c08a6b00620cb2010c6e30259007e35a81f706e60fb42204011827a2362007c0690d6a0a1c1bf8113167a2a041db8d488013005c2fd80110012002c00b8071003e003c01086b501da01a41c182ed005a246427b8ee904ca01340b2835f008500860108043000604f401585ad0d86201c3f5803b004a0144282894b0919009608288e48043000c09e80250d8e0084023805107b20e7c61a4051805623dc41c8050808f000c09e848f11b6270c361402587860092010c003027a00ac2d680810d86201c40487eb146a206401d8021008e15b45e183d911ee2354028c0390049011e26f8a2710761a34093400f802e003c021402581f60092007c00f125a02041f0800f002223d4004801f002e046427f80470d6a0e0c2b8812b05da00b470685991f45011e4208929000600ac46c80ab05f600e41d6809501f60612008c0170bf6002400b8043040600ba004c0170bf6003c0018009095d003e00b80c5002e17ec00b800b008e003c0048876801f1ce435a828700d20dfc043800f04ea031c1f680f501c211f45da849300de0042023c01f002e1ce418d800900e620ac43f8003001600ac01c8159012a015c02a887b05c60a84394401f802e000c00382a5018a007a022c28706fe040a019cbef0512141a014c3d1070a02bc118873511ce064402d827d01ce075c163802880370e140e680328017005c06c800a801f1ce41bf80448017003c02c8739081a002c1bf82f3010e01d4028887b0bf6220c02180030056006c1e58aa9103a197c43f882b0fca205c51a87eb0f421894374800b063616b416c85cb0b8e08142258471008e09dc1b887770f3d014602c800f00160dfc0ed86b500a1016600184af00160e0c2fd86b501da2464786401b802e17ec004801a80a303b409d802d81da246466e401b8006003c00382a5018a050a007c0170016003c00d851b005a010c1bf802b0796000c5d7881d0fca146431285ad1632171c10084491ac6389a016c0030a3612bc01585190dd217ec016892c8037146c00d40478766011a00dc00b0d6a000c003800f0ec6006c02f889300b203b424b89190a2601444ce405f989212cc3d88a39088202b202cc003000e1d8c44980ed1232144c4ce812b09f23374252813702be041c2948dad0bf60204706401b8006001c00d404786060f7c22780470fe5005628c8bda801f002c00a811306fe2eb410b86b5123228e400740158016000c01e81130d6a0e0c04c891914720cb4007c94d09f1002e005800f002a23b426e802b0006046447783cb1552207451986c3027a017a00ac00f001600ac001820b078a005402c89d51552208400b879304220194035807385b6114a035c20b0cca0a4c035817b10f1019622a806480b30054007801f002d005600a805880cb2aac0154059801e000c00382a5018a005a007c00f0105011e3048140801f005427e800300160f14015820b002e003c01e81510d862044404879315061994159400f8016003c1e2802b04161b0c408879314220be417d86c310221e4c19580c90a261464290818f10ae0792007c003000e002c1e2802b0416210428c81e48017002c476804700b2137409e88d9000a04f446c873900aa003a02cc04700b2002c47684dd0056189400188c90782017e06288d8808f002c02384dc8083045402040478016016402f81cd070a011a02fc0030d8e00ac31288d9027a0f044ee40598016000c00388d911da23bc39a82bc8017002c00ac017000603fc015400b811e005400b800b003f04640a185fb003d002e0158015002e000c003820b00a601643ba800b0c3a017c449837906da004c23b892507ca04540208df680bf1cd413c870680b300ac1b182fb0d8620443c98a1100ca) (ReplayFast.packedGroup 4 0x242908009000600ac000800b0a261b0c40388090f2a206414e899d0026067c1c284df075e00344928201130600b412e88eb084a17ec173838d01b6043a008c00f00120044289893309be236435a80ed0012002c1c180691a3e029c19940118016003c012801700f60022007c011001d00661f4826701390046008801589fa0022008c009007e0004015801b004e224a007c0310012002c007851b003e21da007c003001e006c257400f801e006c2598876801f002c007893d008a23ba007c009000600f4005800f08a60d7451c86b51a860fb4197832d088203d41b3841c801f002400180010d86202440c8baf0016006c0078876800300240018019000210f421f8929000e004400a88db027a03cc17d8048802b004400580a88023000c00c80011252002c05c80f7023a056c46d4001803200240058003002a00640018023000200744c0801900220ce400480630063014c004401d8022002c0188339003900c60018009002204bc00c800b11b201a435a811313c1000600c8023006200d4015800906d603dc00180890d8e1b0c403881110121e4c54188190a32000201ac0110062006418d843b00060ce45ed801b08fe12ba018c0110672002c00e8031000604bc00440338a26002200ec05d091d004600c80090016000c00880158dd2)) (q (ReplayFast.packedGroup 2 0x148400440018006001c000800906ca3bb2002c00f0012003419c8063001a0014007400d80220c6c006884111ea03ac00a893d0032004c48740198d5a00240058019000500564208001007200aa006c011002a0044007800b001a00a400b401380061b0c4088793100e0bec000800b075e19940258f26801b) (q (ReplayFast.packedGroup 1 0x17dc00080051252008400080051252000c00588f7003621fc01288db05f60d8c36188070c2e331c473895a80030024001840d0a3612bc019802f0002) (ReplayFast.packedGroup 0 0x2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h60 h64 h84 h94 h106 h116
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,Z864,Z1597,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z319 71),Z3947,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1067,(R u37 Z1885 37),(R u116 Z2903 116)⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,(R u57 Z1245 57),(R u44 Z2171 44),Z3205⟩,⟨⟨(R Z702 u94 94),Z4120,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1432,Z2418,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z901 84),Z1639,Z2762⟩,⟨⟨(R u71 Z364 71),Z3966,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1121,(R u101 Z1933 101),(R u121 Z2941 121)⟩,⟨⟨(R u44 Z553 44),Z4060,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1305,(R u37 Z2278 37),Z3261⟩,⟨⟨(R u71 Z746 71),Z4147,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1498 u94 94),(R Z2482 u108 108),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3909,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z947 84),(R u101 (R u65 Z1692 65) 101),Z2796⟩,⟨⟨(R u65 Z421 65),Z4004,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z3041 121)⟩,⟨⟨Z605,Z4079,Z605,Z605⟩,(R Z1366 u59 59),Z2343,Z3317⟩,⟨Z787,Z1515,Z2541,Z3661⟩⟩,⟨⟨⟨Z287,Z3928,Z287,Z287⟩,(R u84 Z1013 84),Z1765,Z2837⟩,⟨⟨(R u106 Z476 106),Z4023,(R u106 Z476 106),(R u106 Z476 106)⟩,(R u84 Z1215 84),(R u121 (R u106 Z2096 106) 121),(R u121 Z3144 121)⟩,⟨⟨Z653,Z4100,Z653,Z653⟩,Z1397,Z2371,Z3385⟩,⟨Z806,Z1568,(R u116 Z2621 116),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,Z881,Z1604,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z327 71),Z3952,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1076,(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨Z525,(R Z4046 u56 56),Z525,Z525⟩,(R u121 Z1265 121),(R Z2218 u108 108),(R Z3209 u94 94)⟩,⟨⟨(R u7 Z710 7),(R Z4124 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1469,Z2434,Z3551⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z905 84),Z1652,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z368 71),Z3970,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1126 u94 94),(R u101 Z1938 101),(R u121 Z2945 121)⟩,⟨⟨Z574,Z4065,Z574,Z574⟩,(R Z1313 u58 58),(R u101 Z2304 101),Z3293⟩,⟨⟨Z758,Z4152,Z758,Z758⟩,Z1503,(R Z2486 u108 108),Z3613⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3913,(R u84 Z179 84),(R u84 Z179 84)⟩,Z956,Z1712,Z2801⟩,⟨⟨Z440,Z4010,Z440,Z440⟩,(R u71 Z1171 71),Z2053,(R u57 Z3110 57)⟩,⟨⟨(R Z625 u5 5),Z4084,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1379,(R Z2354 u42 42),Z3322⟩,⟨Z794,Z1519,(R (R Z2563 u52 52) u58 58),Z3668⟩⟩,⟨⟨⟨Z291,(R Z3932 u56 56),Z291,Z291⟩,Z1025,Z1813,Z2850⟩,⟨⟨Z480,Z4028,Z480,Z480⟩,(R u84 Z1221 84),(R u106 Z2148 106),Z3158⟩,⟨⟨Z668,Z4104,Z668,Z668⟩,Z1406,Z2375,Z3420⟩,⟨(R u1 Z817 1),Z1582,(R u116 Z2674 116),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z885 u20 20),Z1614,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z332 71),(R Z3956 u56 56),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1087,(R u101 Z1898 101),(R u121 Z2932 121)⟩,⟨⟨Z535,Z4051,Z535,Z535⟩,(R u121 Z1274 121),Z2222,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4130,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1487,(R u44 Z2448 44),Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3898,(R u65 Z71 65),(R u65 Z71 65)⟩,Z910,(R Z1656 u94 94),Z2784⟩,⟨⟨(R u1 Z389 1),Z3975,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1132 7),Z1957,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z593,Z4069,Z593,Z593⟩,(R Z1337 u94 94),(R u101 Z2313 101),Z3300⟩,⟨⟨Z770,Z4157,Z770,Z770⟩,Z1507,(R u57 Z2503 57),Z3618⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3918,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1002 84),(R Z1734 u42 42),Z2805⟩,⟨⟨Z454,Z4015,Z454,Z454⟩,Z1182,Z2059,(R u57 Z3117 57)⟩,⟨⟨Z632,Z4090,Z632,Z632⟩,Z1388,(R u106 Z2361 106),Z3328⟩,⟨Z798,Z1556,Z2573,Z3742⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3938,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1050,(R u44 Z1820 44),(R u116 Z2886 116)⟩,⟨⟨(R u106 Z484 106),Z4033,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u84 Z1225 84),(R u106 Z2162 106),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z680,Z4109,Z680,Z680⟩,(R Z1415 u20 20),Z2388,Z3469⟩,⟨(R u65 Z845 65),Z1586,(R u116 (R u84 Z2680 84) 116),Z3813⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,(R u84 Z894 84),(R Z1631 u64 64),(R u101 Z2746 101)⟩,⟨⟨(R u7 Z342 7),Z3962,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1106,(R u37 Z1910 37),(R u121 Z2936 121)⟩,⟨⟨Z544,Z4055,Z544,Z544⟩,(R u121 Z1280 121),(R u60 (R u44 Z2240 44) 60),Z3257⟩,⟨⟨(R u71 Z739 71),Z4142,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1494 u94 94),Z2465,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3905,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z938 u20 20),(R u37 (R u1 Z1666 1) 37),Z2792⟩,⟨⟨(R u1 Z398 1),Z3999,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1973 7) 37),(R u121 Z3037 121)⟩,⟨⟨(R Z597 u108 108),Z4074,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1341,Z2325,Z3310⟩,⟨⟨Z777,(R Z4163 u56 56),Z777,Z777⟩,Z1511,(R u121 Z2525 121),Z3635⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3924,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1007 84),(R u106 Z1755 106),(R Z2830 u56 56)⟩,⟨⟨Z469,Z4019,Z469,Z469⟩,(R u84 Z1209 84),(R u57 Z2076 57),(R u121 Z3137 121)⟩,⟨⟨Z644,Z4094,Z644,Z644⟩,Z1392,(R u106 Z2367 106),Z3339⟩,⟨Z802,Z1560,Z2607,Z3756⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3943,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1058,(R Z1866 u108 108),(R u116 Z2896 116)⟩,⟨⟨Z493,Z4037,Z493,Z493⟩,Z1235,(R (R u106 Z2167 106) u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z687,Z4116,Z687,Z687⟩,(R u84 Z1425 84),Z2409,Z3500⟩,⟨(R u65 Z853 65),Z1591,(R u116 (R u84 Z2689 84) 116),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3839,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z869,Z1598,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z320 71),Z3948,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R u37 (R Z1888 u5 5) 37),Z2909⟩,⟨⟨Z520,Z4043,Z520,Z520⟩,(R u57 Z1248 57),(R u44 Z2177 44),(R Z3206 u94 94)⟩,⟨⟨(R Z703 u94 94),Z4121,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u84 Z1434 84),Z2420,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z902 84),Z1641,Z2770⟩,⟨⟨(R u71 Z365 71),Z3967,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1123 u94 94),(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨⟨(R u44 Z559 44),(R Z4061 u56 56),(R u44 Z559 44),(R u44 Z559 44)⟩,(R Z1310 u58 58),(R u37 Z2281 37),Z3262⟩,⟨⟨(R u71 Z748 71),Z4148,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1499,(R Z2483 u108 108),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3910,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z948 84),(R u101 (R u65 Z1698 65) 101),Z2797⟩,⟨⟨(R u65 Z424 65),Z4005,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1163 71),(R u101 (R u71 Z2000 71) 101),(R (R u60 (R (R (R Z3074 u52 52) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z609,Z4080,Z609,Z609⟩,Z1370,Z2345,Z3318⟩,⟨Z788,Z1516,Z2548,Z3663⟩⟩,⟨⟨⟨Z288,Z3929,Z288,Z288⟩,(R u116 (R u84 Z1015 84) 116),Z1773,Z2841⟩,⟨⟨Z477,Z4024,Z477,Z477⟩,Z1217,(R u121 (R u106 Z2100 106) 121),(R u121 Z3149 121)⟩,⟨⟨Z656,Z4101,Z656,Z656⟩,(R u60 Z1398 60),(R u106 Z2372 106),Z3390⟩,⟨Z808,Z1571,(R u116 Z2630 116),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,Z882,Z1605,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z328 71),Z3953,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1077,(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z526,Z4048,Z526,Z526⟩,(R u121 Z1268 121),(R Z2219 u108 108),(R Z3210 u94 94)⟩,⟨⟨(R u7 Z713 7),(R Z4125 u56 56),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1470,Z2435,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z906 84),(R Z1653 u94 94),Z2780⟩,⟨⟨(R u71 Z369 71),Z3972,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1127 u94 94),(R u101 Z1939 101),(R u121 Z2977 121)⟩,⟨⟨Z577,Z4066,Z577,Z577⟩,(R Z1314 u58 58),(R u101 Z2307 101),Z3294⟩,⟨⟨Z761,Z4153,Z761,Z761⟩,Z1504,(R Z2487 u108 108),Z3614⟩⟩,⟨⟨⟨Z180,Z3914,Z180,Z180⟩,Z961,Z1724,Z2802⟩,⟨⟨Z443,Z4011,Z443,Z443⟩,(R u71 Z1172 71),Z2054,(R u57 Z3111 57)⟩,⟨⟨Z626,Z4087,Z626,Z626⟩,Z1381,(R u106 Z2356 106),Z3324⟩,⟨Z795,Z1520,(R (R Z2565 u52 52) u58 58),Z3670⟩⟩,⟨⟨⟨Z292,Z3935,Z292,Z292⟩,Z1028,Z1814,Z2853⟩,⟨⟨(R u106 Z481 106),Z4029,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1222,(R u106 Z2150 106),Z3166⟩,⟨⟨Z676,Z4106,Z676,Z676⟩,(R u60 Z1407 60),Z2379,Z3434⟩,⟨(R u1 Z821 1),Z1583,(R u116 Z2676 116),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z887 u20 20),Z1620,(R u101 Z2738 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3958,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1091,(R u101 Z1899 101),(R u121 Z2933 121)⟩,⟨⟨Z538,Z4052,Z538,Z538⟩,(R u121 Z1276 121),(R u60 (R u44 Z2229 44) 60),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4131,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1489,(R Z2459 u64 64),Z3570⟩⟩,⟨⟨⟨Z87,Z3902,Z87,Z87⟩,Z917,Z1657,Z2788⟩,⟨⟨(R u1 Z392 1),(R Z3976 u56 56),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1135 7),Z1958,(R u121 Z2981 121)⟩,⟨⟨(R Z594 u108 108),Z4071,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1338,(R u101 Z2317 101),Z3304⟩,⟨⟨Z772,(R Z4158 u56 56),Z772,Z772⟩,Z1508,(R u121 Z2516 121),Z3619⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3919,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u116 (R u84 Z1003 84) 116),(R u106 Z1749 106),Z2806⟩,⟨⟨Z457,Z4016,Z457,Z457⟩,Z1184,Z2060,(R u57 Z3118 57)⟩,⟨⟨Z635,Z4091,Z635,Z635⟩,Z1389,(R u106 Z2362 106),Z3331⟩,⟨Z799,Z1557,(R u116 Z2579 116),Z3745⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3939,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1051,(R u116 Z1847 116),Z2888⟩,⟨⟨(R u106 Z485 106),Z4034,(R u106 Z485 106),(R u106 Z485 106)⟩,(R u84 Z1226 84),(R (R u106 Z2164 106) u108 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z682,(R Z4110 u56 56),Z682,Z682⟩,Z1421,Z2394,Z3488⟩,⟨(R u65 Z847 65),Z1588,(R u116 (R u84 Z2683 84) 116),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,(R Z1632 u64 64),Z2748⟩,⟨⟨(R u7 Z344 7),Z3963,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1108,(R u37 Z1911 37),(R u121 Z2937 121)⟩,⟨⟨Z545,Z4057,Z545,Z545⟩,Z1288,(R u60 (R u44 Z2242 44) 60),Z3258⟩,⟨⟨(R u71 Z740 71),(R Z4143 u56 56),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1495 u94 94),Z2469,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3906,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z940 u20 20),(R u37 (R u1 Z1672 1) 37),Z2793⟩,⟨⟨(R u1 Z402 1),Z4000,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1974 7) 37),(R u121 Z3038 121)⟩,⟨⟨(R Z598 u108 108),(R Z4075 u56 56),(R Z598 u108 108),(R Z598 u108 108)⟩,(R Z1363 u59 59),Z2329,(R Z3311 u124 124)⟩,⟨⟨Z778,(R Z4164 u56 56),Z778,Z778⟩,Z1512,(R u121 Z2529 121),Z3641⟩⟩,⟨⟨⟨Z189,Z3925,Z189,Z189⟩,(R u116 (R u84 Z1009 84) 116),(R u106 Z1756 106),Z2833⟩,⟨⟨(R u106 Z470 106),Z4020,(R u106 Z470 106),(R u106 Z470 106)⟩,Z1210,(R u57 Z2080 57),(R u121 Z3138 121)⟩,⟨⟨(R Z647 u69 69),(R Z4095 u56 56),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1393,(R u106 Z2368 106),Z3341⟩,⟨Z803,Z1562,(R (R Z2615 u52 52) u59 59),Z3757⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3944,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1060,(R u37 Z1873 37),(R u116 Z2897 116)⟩,⟨⟨Z496,Z4038,Z496,Z496⟩,(R u57 Z1239 57),(R u106 Z2168 106),Z3187⟩,⟨⟨Z696,Z4117,Z696,Z696⟩,Z1426,Z2411,Z3501⟩,⟨(R u65 Z854 65),Z1592,(R u116 (R u84 Z2692 84) 116),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,Z871,Z1600,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z321 71),Z3949,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1073 u69 69),(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,(R u57 Z1251 57),Z2183,(R Z3207 u94 94)⟩,⟨⟨(R Z704 u94 94),Z4122,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u84 Z1437 84),Z2430,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z903 84),Z1642,Z2771⟩,⟨⟨(R u71 Z366 71),Z3968,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1124 u94 94),(R u101 Z1936 101),(R u121 Z2943 121)⟩,⟨⟨Z567,Z4063,Z567,Z567⟩,(R Z1311 u58 58),(R u37 Z2284 37),Z3263⟩,⟨⟨(R u71 Z749 71),(R Z4149 u56 56),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1501,(R Z2484 u108 108),Z3593⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,(R u84 Z950 84),(R u101 (R u65 Z1703 65) 101),Z2799⟩,⟨⟨(R u65 Z427 65),Z4007,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1167 71),Z2048,Z3105⟩,⟨⟨Z611,Z4082,Z611,Z611⟩,Z1374,Z2349,Z3319⟩,⟨Z790,Z1517,Z2560,Z3665⟩⟩,⟨⟨⟨Z289,Z3930,Z289,Z289⟩,(R u84 Z1017 84),Z1787,Z2843⟩,⟨⟨Z478,Z4026,Z478,Z478⟩,(R u84 Z1219 84),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨⟨Z659,Z4102,Z659,Z659⟩,(R u60 Z1401 60),(R u106 Z2373 106),Z3412⟩,⟨Z811,Z1580,Z2632,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,Z883,Z1606,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z330 71),Z3954,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1080,(R u101 Z1895 101),(R u121 Z2930 121)⟩,⟨⟨Z529,Z4049,Z529,Z529⟩,(R u121 Z1270 121),(R Z2220 u108 108),Z3211⟩,⟨⟨(R u7 Z714 7),Z4128,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1472,(R u44 Z2436 44),Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3896,(R u65 Z69 65),(R u65 Z69 65)⟩,Z907,(R Z1654 u94 94),Z2781⟩,⟨⟨Z386,Z3973,Z386,Z386⟩,(R Z1128 u94 94),(R u101 Z1940 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z578,Z4067,Z578,Z578⟩,(R Z1335 u94 94),(R u101 Z2310 101),Z3298⟩,⟨⟨Z764,(R Z4154 u56 56),Z764,Z764⟩,Z1505,(R u57 Z2490 57),Z3615⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3915,(R u84 Z181 84),(R u84 Z181 84)⟩,Z969,Z1728,Z2803⟩,⟨⟨Z446,Z4012,Z446,Z446⟩,(R u71 Z1175 71),Z2055,(R u57 Z3112 57)⟩,⟨⟨Z628,Z4088,Z628,Z628⟩,Z1384,Z2358,Z3325⟩,⟨Z796,Z1553,(R Z2566 u58 58),Z3697⟩⟩,⟨⟨⟨Z293,Z3936,Z293,Z293⟩,Z1032,Z1817,Z2855⟩,⟨⟨(R u106 Z482 106),(R Z4030 u56 56),(R u106 Z482 106),(R u106 Z482 106)⟩,Z1223,(R u106 Z2160 106),Z3167⟩,⟨⟨Z678,Z4107,Z678,Z678⟩,(R u60 Z1410 60),Z2382,Z3449⟩,⟨(R u1 Z823 1),Z1584,(R u116 (R u84 Z2677 84) 116),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z891 84),(R Z1628 u64 64),(R u101 Z2742 101)⟩,⟨⟨Z334,Z3959,Z334,Z334⟩,Z1103,(R u101 Z1901 101),(R u121 Z2934 121)⟩,⟨⟨Z540,Z4053,Z540,Z540⟩,(R u121 Z1277 121),(R u60 (R u44 Z2231 44) 60),Z3241⟩,⟨⟨(R u71 Z733 71),Z4140,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1490,Z2463,Z3572⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,Z932,(R Z1658 u94 94),Z2790⟩,⟨⟨(R u1 Z395 1),Z3978,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1962 7) 37),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R Z595 u108 108),Z4072,(R Z595 u108 108),(R Z595 u108 108)⟩,(R Z1339 u94 94),(R u101 Z2320 101),Z3305⟩,⟨⟨Z774,Z4160,Z774,Z774⟩,Z1509,(R u121 Z2519 121),Z3620⟩⟩,⟨⟨⟨Z185,Z3920,Z185,Z185⟩,(R u116 (R u84 Z1005 84) 116),(R u106 Z1752 106),Z2824⟩,⟨⟨(R Z462 u42 42),Z4017,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1196,Z2061,(R u121 Z3132 121)⟩,⟨⟨Z637,Z4092,Z637,Z637⟩,Z1390,Z2365,Z3333⟩,⟨Z800,Z1558,Z2592,Z3746⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3941,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1054,(R u116 Z1854 116),(R u116 Z2890 116)⟩,⟨⟨(R u106 Z486 106),Z4035,(R u106 Z486 106),(R u106 Z486 106)⟩,(R u84 Z1227 84),(R (R u106 Z2165 106) u108 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z683,Z4112,Z683,Z683⟩,(R u84 Z1422 84),Z2404,Z3495⟩,⟨(R u65 Z849 65),Z1589,(R u116 Z2685 116),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,Z1637,Z2753⟩,⟨⟨(R u71 Z361 71),Z3964,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1109,(R u37 Z1913 37),(R u121 Z2938 121)⟩,⟨⟨Z546,Z4058,Z546,Z546⟩,Z1296,(R u60 (R u44 Z2243 44) 60),Z3259⟩,⟨⟨(R u71 Z742 71),Z4145,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1496 u94 94),Z2475,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3907,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z944 84),(R u37 (R u1 Z1677 1) 37),Z2794⟩,⟨⟨(R u65 Z415 65),Z4001,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z3039 121)⟩,⟨⟨Z599,Z4077,Z599,Z599⟩,(R Z1364 u59 59),Z2332,(R Z3315 u124 124)⟩,⟨⟨Z780,Z4167,Z780,Z780⟩,Z1513,(R u121 Z2532 121),Z3644⟩⟩,⟨⟨⟨Z284,Z3926,Z284,Z284⟩,(R u116 (R u84 Z1011 84) 116),(R u106 Z1758 106),Z2834⟩,⟨⟨Z472,Z4021,Z472,Z472⟩,Z1212,(R Z2086 u42 42),(R u121 Z3142 121)⟩,⟨⟨(R Z651 u69 69),(R Z4096 u56 56),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1394,Z2369,Z3382⟩,⟨Z804,Z1563,(R (R Z2616 u52 52) u59 59),Z3762⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3945,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1062,(R u37 Z1879 37),(R u116 Z2898 116)⟩,⟨⟨Z499,Z4039,Z499,Z499⟩,(R u57 Z1242 57),(R (R u106 Z2169 106) u108 108),Z3195⟩,⟨⟨(R Z699 u94 94),Z4118,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u84 Z1428 84),Z2414,Z3505⟩,⟨(R u65 Z856 65),Z1594,(R (R u116 Z2694 116) u124 124),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,Z873,Z1603,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z322 71),Z3950,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1075 u69 69),(R u101 Z1890 101),(R u57 Z2925 57)⟩,⟨⟨Z523,Z4045,Z523,Z523⟩,(R u57 Z1253 57),(R Z2217 u108 108),(R Z3208 u94 94)⟩,⟨⟨(R u7 Z707 7),Z4123,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1447,Z2432,Z3547⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z904 84),Z1651,Z2773⟩,⟨⟨(R u71 Z367 71),Z3969,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1125,(R u101 Z1937 101),(R u121 Z2944 121)⟩,⟨⟨Z573,Z4064,Z573,Z573⟩,(R Z1312 u58 58),(R u37 Z2285 37),Z3292⟩,⟨⟨(R u71 Z751 71),Z4151,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1502,Z2485,Z3596⟩⟩,⟨⟨⟨Z178,Z3912,Z178,Z178⟩,(R u84 Z952 84),(R u101 (R u65 Z1704 65) 101),Z2800⟩,⟨⟨Z436,Z4009,Z436,Z436⟩,(R u71 Z1169 71),Z2051,(R u57 Z3106 57)⟩,⟨⟨(R Z621 u5 5),Z4083,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1378,(R Z2351 u42 42),Z3321⟩,⟨Z791,Z1518,(R (R Z2562 u52 52) u58 58),Z3666⟩⟩,⟨⟨⟨Z290,(R Z3931 u56 56),Z290,Z290⟩,Z1023,Z1799,Z2847⟩,⟨⟨(R u106 Z479 106),Z4027,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u84 Z1220 84),(R u121 Z2106 121),Z3155⟩,⟨⟨Z665,Z4103,Z665,Z665⟩,(R u60 Z1404 60),(R u106 Z2374 106),Z3415⟩,⟨(R u1 Z814 1),Z1581,Z2646,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,Z884,Z1608,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z331 71),Z3955,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1083,(R u101 Z1896 101),(R u121 Z2931 121)⟩,⟨⟨Z531,Z4050,Z531,Z531⟩,(R u121 Z1271 121),(R Z2221 u108 108),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u7 Z716 7),Z4129,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1485,(R u44 Z2442 44),Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3897,(R u65 Z70 65),(R u65 Z70 65)⟩,Z908,(R Z1655 u94 94),Z2783⟩,⟨⟨Z387,Z3974,Z387,Z387⟩,Z1129,(R u101 Z1941 101),(R u121 Z2979 121)⟩,⟨⟨Z583,Z4068,Z583,Z583⟩,(R Z1336 u94 94),(R u101 Z2311 101),Z3299⟩,⟨⟨Z768,Z4156,Z768,Z768⟩,Z1506,(R u57 Z2499 57),Z3616⟩⟩,⟨⟨⟨Z182,Z3916,Z182,Z182⟩,(R u116 (R u84 Z1000 84) 116),Z1731,Z2804⟩,⟨⟨Z452,(R Z4013 u56 56),Z452,Z452⟩,Z1177,Z2057,(R u57 Z3116 57)⟩,⟨⟨Z631,Z4089,Z631,Z631⟩,Z1386,Z2359,Z3327⟩,⟨Z797,Z1554,(R (R Z2567 u52 52) u58 58),Z3701⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3937,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1046 u5 5),Z1818,Z2856⟩,⟨⟨Z483,Z4032,Z483,Z483⟩,Z1224,(R u106 Z2161 106),Z3178⟩,⟨⟨Z679,Z4108,Z679,Z679⟩,(R u60 Z1413 60),Z2385,Z3458⟩,⟨(R u65 Z843 65),Z1585,(R u116 Z2679 116),Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z892 84),(R Z1629 u64 64),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z337 7),Z3961,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1105,(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121)⟩,⟨⟨Z541,Z4054,Z541,Z541⟩,(R u121 Z1279 121),(R u60 (R u44 Z2233 44) 60),Z3247⟩,⟨⟨(R u71 Z736 71),Z4141,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1493,Z2464,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z935,Z1659,Z2791⟩,⟨⟨(R u1 Z396 1),Z3979,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1971 7) 37),(R u121 Z3036 121)⟩,⟨⟨(R Z596 u108 108),Z4073,(R Z596 u108 108),(R Z596 u108 108)⟩,(R Z1340 u94 94),(R u101 Z2322 101),Z3306⟩,⟨⟨Z775,Z4161,Z775,Z775⟩,Z1510,(R u121 Z2523 121),Z3632⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3923,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u116 (R u84 Z1006 84) 116),(R u106 Z1753 106),(R Z2829 u56 56)⟩,⟨⟨Z467,Z4018,Z467,Z467⟩,(R (R Z1205 u20 20) u56 56),Z2064,(R u121 Z3136 121)⟩,⟨⟨Z641,Z4093,Z641,Z641⟩,Z1391,(R u106 Z2366 106),Z3335⟩,⟨Z801,Z1559,Z2594,Z3753⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3942,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1056,(R u116 Z1856 116),(R u116 Z2892 116)⟩,⟨⟨Z487,Z4036,Z487,Z487⟩,Z1228,(R (R u106 Z2166 106) u108 108),(R Z3183 u58 58)⟩,⟨⟨Z685,Z4113,Z685,Z685⟩,Z1423,Z2408,Z3498⟩,⟨(R u65 Z851 65),Z1590,(R u116 (R u84 Z2686 84) 116),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,Z899,Z1638,Z2758⟩,⟨⟨(R u71 Z362 71),Z3965,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1112,(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨⟨(R u44 Z550 44),Z4059,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1302,Z2276,Z3260⟩,⟨⟨(R u71 Z745 71),Z4146,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1497 u94 94),Z2477,Z3581⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3908,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z945 84),(R u37 (R u1 Z1678 1) 37),Z2795⟩,⟨⟨(R u65 Z418 65),Z4002,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1997 71) 101),(R u121 Z3040 121)⟩,⟨⟨Z602,Z4078,Z602,Z602⟩,(R Z1365 u59 59),Z2339,(R Z3316 u124 124)⟩,⟨Z785,Z1514,Z2537,Z3645⟩⟩,⟨⟨⟨Z285,Z3927,Z285,Z285⟩,(R u116 (R u84 Z1012 84) 116),Z1761,Z2836⟩,⟨⟨(R u106 Z473 106),Z4022,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u84 Z1213 84),(R u121 (R u106 Z2093 106) 121),(R u121 Z3143 121)⟩,⟨⟨Z652,Z4099,Z652,Z652⟩,Z1395,Z2370,Z3384⟩,⟨Z805,Z1566,(R (R Z2618 u52 52) u59 59),Z3763⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3946,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1064,(R u37 Z1880 37),(R u116 Z2902 116)⟩,⟨⟨Z503,Z4040,Z503,Z503⟩,(R u57 Z1244 57),Z2170,Z3198⟩,⟨⟨(R Z701 u94 94),Z4119,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u84 Z1431 84),Z2415,Z3506⟩,⟨Z859,Z1595,Z2700,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
