import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478605 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326251) (lf 286725) (lf 286725)) (lf 26940786663433) (lf 114912455614661) (lf 13282160193960349040680)) (node (node (lf 11879456905) (lf 3359063) (lf 11879456905) (lf 11879456905)) (lf 12819243183) (lf 5704933395) (lf 9298240007367613317292)) (node (node (lf 50031738724379) (lf 3375485) (lf 50031738724379) (lf 50031738724379)) (lf 135252682399894) (lf 14967087323) (lf 8523800631)) (node (lf 87045020344130017658339344) (lf 9371810785588751548574) (lf 141302345474265) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 3391803) (lf 40133852274697) (lf 40133852274697)) (lf 15637749927) (lf 1925339) (lf 7449976939)) (node (node (lf 1253523) (lf 3375457) (lf 1253523) (lf 1253523)) (lf 26941055115281) (lf 186922882998340) (lf 132507192090799)) (node (node (lf 18143888236557) (lf 1245208) (lf 18143888236557) (lf 18143888236557)) (lf 35738222026797) (lf 123709890863261) (lf 208915598770236)) (node (lf 7084274890716363292816) (lf 11806208974138999439392) (lf 15504023779) (lf 3293455))) (node (node (node (lf 24740957888517) (lf 3227973) (lf 24740957888517) (lf 24740957888517)) (lf 102815948431523) (lf 15906611405) (lf 59930565189677)) (node (node (lf 47832447049751) (lf 3424615) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766697) (lf 8191327264458147414166) (lf 13577312605488242360368)) (node (node (lf 6375596059) (lf 117660227125306) (lf 6375596059) (lf 6375596059)) (lf 35738356211759) (lf 69825498701855) (lf 140203773386943)) (node (lf 1876131) (lf 46734412128261) (lf 130307497681093) (lf 3490073))) (node (node (node (lf 1433745) (lf 3293515) (lf 1433745) (lf 1433745)) (lf 15906218155) (lf 12396716473473078755344) (lf 130307900350637)) (node (node (lf 48930482233353) (lf 3342703) (lf 48930482233353) (lf 48930482233353)) (lf 3959840787) (lf 12691792317210438467608) (lf 9445818464106941382832)) (node (lf 1318945) (lf 106115691405471) (lf 1144037465621479582) (lf 1157564759124345056)) (node (lf 10846928735012546469922) (lf 179227241136199) (lf 8781695141208057757862) (lf 3457315)))) (node (node (node (node (lf 1327250) (lf 3457325) (lf 1327250) (lf 1327250)) (lf 57727112241161) (lf 8560262142083443769540) (lf 128108608659625)) (node (node (lf 14027202705) (lf 3490135) (lf 14027202705) (lf 14027202705)) (lf 16040452267) (lf 14698586323) (lf 69826572574823)) (node (node (lf 10404369013426501156891) (lf 3473789) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953558553) (lf 14967070875) (lf 17114783975)) (node (lf 123705863954589) (lf 1581121) (lf 8302034753247350751392) (lf 3178761))) (node (node (node (lf 9740205152083120300036) (lf 3277117) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 32438747504683) (lf 7315529805) (lf 13355938164705535475754)) (node (node (lf 1286297) (lf 3514795) (lf 1286297) (lf 1286297)) (lf 62125695672337) (lf 990910679573217476) (lf 140203773485287)) (node (node (lf 1279055281669775372) (lf 123155772080156) (lf 1279055281669775372) (lf 1279055281669775372)) (lf 68723570860077) (lf 139103053717661) (lf 16980476124)) (node (lf 1335331) (lf 106115624206496) (lf 15504007331) (lf 3490065))) (node (node (node (lf 9887797121270329483268) (lf 3227975) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129205167022243) (lf 1712209) (lf 62129722662957)) (node (node (lf 118207768879251) (lf 3178857) (lf 118207768879251) (lf 118207768879251)) (lf 106114751733905) (lf 9076798001593970114710) (lf 132507192107217)) (node (node (lf 86441664369572614550798358) (lf 1736788) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956063) (lf 12913288357932669026334) (lf 1153061708313116862)) (node (lf 1876141) (lf 11953940561512800755716) (lf 61029942616135) (lf 3326235))) (node (node (node (lf 1140957193) (lf 3178833) (lf 1140957193) (lf 1140957193)) (lf 3288719403) (lf 132506252353741) (lf 132507057823917)) (node (node (lf 10330573028833030774806) (lf 3457393) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 30239992635415) (lf 123709622509721) (lf 974899)) (node (lf 53328528793625) (lf 140200686117047) (lf 53332690018385) (lf 3187075)) (node (lf 127004935774371) (lf 15436792007) (lf 1908841) (lf 3227943)))) (node (node (node (node (lf 1170973287317045253) (lf 3309873) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 10920724719606218145800) (lf 8560262142083443769480) (lf 132506789388489)) (node (node (lf 5570224147) (lf 3490139) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715651750) (lf 14698569875) (lf 69826438324271)) (node (node (lf 102814874558611) (lf 3383707) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455804051498) (lf 139103322218715) (lf 16577781943)) (node (lf 106113677893785) (lf 35738356228129) (lf 9445746396616225063072) (lf 3178765))) (node (node (node (lf 92369178460297) (lf 3375425) (lf 92369178460297) (lf 92369178460297)) (lf 32438747488291) (lf 12249124497688531337228) (lf 16040943843)) (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (lf 62126769446929) (lf 52232641372183) (lf 1144046262788341934)) (node (node (lf 14832345243) (lf 126455112319016) (lf 14832345243) (lf 14832345243)) (lf 68723839311901) (lf 9298154428528259072156) (lf 1720444884563640414)) (node (lf 1400995) (lf 1153027620231053472) (lf 59930430972003) (lf 3211543))) (node (node (node (lf 112711552966797) (lf 3408201) (lf 112711552966797) (lf 112711552966797)) (lf 26941055131661) (lf 53331750395921) (lf 68726792429645)) (node (node (lf 118208171532435) (lf 3457387) (lf 118208171532435) (lf 118208171532435)) (lf 7084346957107568115856) (lf 48934106603545) (lf 141303419363505)) (node (node (lf 14966595743) (lf 131956697071716) (lf 14966595743) (lf 14966595743)) (lf 69823216705583) (lf 140202833862875) (lf 141304359002305)) (node (lf 56627600613411) (lf 125908377247941) (lf 108203214755541699262988326) (lf 3490077))) (node (node (node (lf 3288473609) (lf 3342673) (lf 3288473609) (lf 3288473609)) (lf 3154468903) (lf 123709085524113) (lf 139104127590605)) (node (node (lf 10805780631) (lf 3359091) (lf 10805780631) (lf 10805780631)) (lf 93696104730989123407855638) (lf 123709622395033) (lf 1666396739890462770)) (node (lf 53328528777241) (lf 105015911309471) (lf 1585320401457315872) (lf 3285391)) (node (lf 127005338427555) (lf 44535120453641) (lf 62129454243913) (lf 3424553)))) (node (node (node (node (lf 40133315338245) (lf 3473719) (lf 40133315338245) (lf 40133315338245)) (lf 89464347826477860678582280) (lf 876635) (lf 1080992019110461608)) (node (node (lf 1728659) (lf 3244383) (lf 1728659) (lf 1728659)) (lf 35737416622121) (lf 1531272257522516036) (lf 13503584177088541540398)) (node (node (lf 837756402579759250) (lf 3506559) (lf 837756402579759250) (lf 837756402579759250)) (lf 12752216234) (lf 123709890928845) (lf 25502392428)) (node (lf 106113677861009) (lf 11806208975238779568176) (lf 6778806307) (lf 3162383))) (node (node (node (lf 24740152582149) (lf 3506497) (lf 24740152582149) (lf 24740152582149)) (lf 10994736874783114616866) (lf 14027432077) (lf 62129722712165)) (node (node (lf 30238650343447) (lf 3506533) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 103367511432038939215052822) (lf 13577312605488510992464)) (node (node (lf 4228128799) (lf 109962706092076) (lf 4228128799) (lf 4228128799)) (lf 35738356244535) (lf 69825498701915) (lf 14093884494345342271550)) (node (lf 15235113123) (lf 55530505183301) (lf 1603340847951945826) (lf 3375385))) (node (node (node (lf 253969) (lf 3162443) (lf 253969) (lf 253969)) (lf 11068532865974057410602) (lf 62127843385361) (lf 132507057873125)) (node (node (lf 963857191877664914) (lf 3244399) (lf 963857191877664914) (lf 963857191877664914)) (lf 3959873587) (lf 53332287332425) (lf 9445818464107210014928)) (node (node (lf 12819095703) (lf 1966192) (lf 12819095703) (lf 12819095703)) (lf 96114251527134608588390430) (lf 140202833862815) (lf 141304224686305)) (node (lf 30239724199971) (lf 1630279) (lf 131407143526599) (lf 3277089))) (node (node (node (lf 82209907429036952849055752) (lf 3424597) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449600047) (lf 1080978823225868432) (lf 9298240007368016167116)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 1794139) (lf 16510632146)) (node (lf 35736342700049) (lf 140200551833775) (lf 141302345490653) (lf 3424517)) (node (lf 1035923583082487970) (lf 99135754527527676485877828) (lf 62129454227497) (lf 3162411))))) (node (node (node (node (node (lf 286739) (lf 3375405) (lf 286739) (lf 286739)) (lf 57727649128487) (lf 119311039013063) (lf 13282160193960214593576)) (node (node (lf 14026940553) (lf 3408215) (lf 14026940553) (lf 14026940553)) (lf 16040468655) (lf 6107619411) (lf 1957999)) (node (node (lf 50029859659795) (lf 3391869) (lf 50029859659795) (lf 50029859659795)) (lf 135252212498582) (lf 14832853203) (lf 7986798679)) (node (lf 87046201075363972919820304) (lf 9371810785588751483038) (lf 123709890896033) (lf 3522821))) (node (node (node (lf 40134926016521) (lf 3440955) (lf 40134926016521) (lf 40134926016521)) (lf 1044931881915957384) (lf 15705260236) (lf 7315742763)) (node (node (lf 1286291) (lf 3408225) (lf 1286291) (lf 1286291)) (lf 62125695672361) (lf 121510599237843) (lf 140203907735783)) (node (node (lf 33537319477275) (lf 92369446043676) (lf 33537319477275) (lf 33537319477275)) (lf 35738222026781) (lf 139103322218653) (lf 140754468831452)) (node (lf 8264866511433774596240) (lf 141300197744817) (lf 15772459235) (lf 3326223))) (node (node (node (lf 42334217674757) (lf 3342661) (lf 42334217674757) (lf 42334217674757)) (lf 129205167038635) (lf 14832738445) (lf 68726792478765)) (node (node (lf 10256777031044749778962) (lf 3457383) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 106114751766673) (lf 9076798002144061571222) (lf 13577312604388730732592)) (node (node (lf 4228112407) (lf 1523770) (lf 4228112407) (lf 4228112407)) (lf 35738356211743) (lf 69825364451415) (lf 1153061708850118878)) (node (lf 1417385) (lf 55530505150469) (lf 15906676963) (lf 3522841))) (node (node (node (lf 1433759) (lf 3342667) (lf 1433759) (lf 1433759)) (lf 15906250925) (lf 12396716473473078722576) (lf 139104127639725)) (node (node (lf 48932092911641) (lf 3375473) (lf 48932092911641) (lf 48932092911641)) (lf 1499191) (lf 123709622509781) (lf 9445818463007429755056)) (node (lf 18144022470681) (lf 140200686117051) (lf 1144037465621446814) (lf 1157564759124213952)) (node (lf 10847144907794660253730) (lf 127008023060679) (lf 9076843046387410583718) (lf 3506467)))) (node (node (node (node (lf 872488965) (lf 3522861) (lf 872488965) (lf 872488965)) (lf 57728186064937) (lf 7969930299079227113608) (lf 132506789404873)) (node (node (lf 7674638256168252833928) (lf 3539287) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 14295916691) (lf 62129856897071)) (node (node (lf 10404369013426501148690) (lf 3506557) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 31339772715033) (lf 14698569883) (lf 17114783959)) (node (lf 106113677910169) (lf 35738356260921) (lf 9445746397716005191840) (lf 3211529))) (node (node (node (lf 110511187435657) (lf 3277119) (lf 110511187435657) (lf 110511187435657)) (lf 32438613270563) (lf 5436448781) (lf 16040960235)) (node (node (lf 1745049) (lf 3539297) (lf 1745049) (lf 1745049)) (lf 35737416572945) (lf 1761367) (lf 140203773452463)) (node (node (lf 10805813403) (lf 1277980) (lf 10805813403) (lf 10805813403)) (lf 68723570860061) (lf 139103053652125) (lf 2089087)) (node (lf 2886000675) (lf 140750441922736) (lf 15772442787) (lf 3358995))) (node (node (node (lf 95118293082253) (lf 3260743) (lf 95118293082253) (lf 95118293082253)) (lf 1053937981860438178) (lf 53331750395977) (lf 68727060930637)) (node (node (lf 100615985504407) (lf 3228009) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607913) (lf 1777753) (lf 132507192107185)) (node (node (lf 10805829787) (lf 1753174) (lf 10805829787) (lf 10805829787)) (lf 34638576148527) (lf 12913288357932668993566) (lf 1148553160883421374)) (node (lf 125355869667490) (lf 117111747322053) (lf 108203214782563847118798918) (lf 3375389))) (node (node (node (lf 3288473613) (lf 3211601) (lf 3288473613) (lf 3288473613)) (lf 3288719399) (lf 123709085556881) (lf 139104396091597)) (node (node (lf 10330573028832560988168) (lf 3482023) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 34638307581975) (lf 119311441666201) (lf 811091)) (node (lf 53330676293663) (lf 140200686117039) (lf 53332689952801) (lf 3195139)) (node (lf 100617059377319) (lf 1646665) (lf 62129454243941) (lf 3309863)))) (node (node (node (node (lf 1122313) (lf 3359031) (lf 1122313) (lf 1122313)) (lf 10920940896786848227366) (lf 8560262142083443753096) (lf 132506789388457)) (node (node (lf 10109185075051814371347) (lf 3539291) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1450033) (lf 981902380739747986) (lf 69826438291503)) (node (node (lf 120409073885339) (lf 3408255) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455804051482) (lf 123709890977949) (lf 16577650871)) (node (lf 106113677893777) (lf 35738356162593) (lf 1859683) (lf 3195149))) (node (node (node (lf 109961364504713) (lf 3408193) (lf 109961364504713) (lf 109961364504713)) (lf 58827026554915) (lf 14027432133) (lf 16040943787)) (node (node (lf 17044108140563) (lf 3391845) (lf 17044108140563) (lf 17044108140563)) (lf 91882494582086001678942224) (lf 103367511432038939215151174) (lf 1144045712696983726)) (node (node (lf 990879889489084556) (lf 131952670539816) (lf 990879889489084556) (lf 990879889489084556)) (lf 68723570745373) (lf 9298167940976408625308) (lf 1720444884563640382)) (node (lf 1859747) (lf 140750441808032) (lf 57731139264581) (lf 3227927))) (node (node (node (lf 112160656195725) (lf 3424585) (lf 112160656195725) (lf 112160656195725)) (lf 59926672416811) (lf 62127843418129) (lf 68726792429613)) (node (node (lf 118209782145171) (lf 3539307) (lf 118209782145171) (lf 118209782145171)) (lf 8855301943827497320616) (lf 53332287348809) (lf 132507057856721)) (node (node (lf 10671579287) (lf 1867876) (lf 10671579287) (lf 10671579287)) (lf 69823216705567) (lf 123710025195679) (lf 141304358904033)) (node (lf 30239724216359) (lf 116561924391109) (lf 108203214782563847118569510) (lf 3522845))) (node (node (node (lf 5435957257) (lf 3227987) (lf 5435957257) (lf 5435957257)) (lf 4228243499) (lf 132505178546321) (lf 139104127590573)) (node (node (lf 10805780617) (lf 3391859) (lf 10805780617) (lf 10805780617)) (lf 93696104703966975552176150) (lf 1008925627905638552) (lf 2023651)) (node (lf 35736342732817) (lf 140200551866551) (lf 1585320401054597152) (lf 3326211)) (node (lf 127005875298467) (lf 57729796874309) (lf 62129454243881) (lf 3457321)))) (node (node (node (node (lf 22541666164741) (lf 3506487) (lf 22541666164741) (lf 22541666164741)) (lf 10920940896786848227336) (lf 181426532859980) (lf 1049465172316979368)) (node (node (lf 10403111059) (lf 3277151) (lf 10403111059) (lf 10403111059)) (lf 62125695688745) (lf 186922882998354) (lf 13503584176538450182190)) (node (node (lf 981871590655615122) (lf 3539327) (lf 981871590655615122) (lf 981871590655615122)) (lf 12752216218) (lf 139103322218709) (lf 208915598770236)) (node (lf 123705863905425) (lf 11806208975238779568160) (lf 7181492323) (lf 3211535))) (node (node (node (lf 24740957921293) (lf 3522881) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609451) (lf 14832738501) (lf 68727060930667)) (node (node (lf 47830836387863) (lf 3539301) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 103367511432038389123694614) (lf 13577312605488510992432)) (node (node (lf 6375612447) (lf 1409068) (lf 6375612447) (lf 6375612447)) (lf 35738356244527) (lf 53332690034719) (lf 141304358887647)) (node (lf 1384611) (lf 55531042054213) (lf 1603338648727339076) (lf 3408153))) (node (node (node (lf 385041) (lf 3195211) (lf 385041) (lf 385041)) (lf 90673421238059478307651596) (lf 62128917192721) (lf 139104396091627)) (node (node (lf 963870386419851410) (lf 3260783) (lf 963870386419851410) (lf 963870386419851410)) (lf 3691405347) (lf 53332287332377) (lf 9445818464107210014896)) (node (node (lf 14966579351) (lf 2064508) (lf 14966579351) (lf 14966579351)) (lf 96114251522628260181950494) (lf 140202699612375) (lf 141304224686273)) (node (lf 56628003266595) (lf 56630687899719) (lf 131407143297191) (lf 3359011))) (node (node (node (lf 10805715085) (lf 3473749) (lf 10805715085) (lf 10805715085)) (lf 91277957943850287122169894) (lf 1728595) (lf 9298240007368016167084)) (node (node (lf 32437673631771) (lf 3449251) (lf 32437673631771) (lf 32437673631771)) (lf 135802505322647) (lf 6376087579) (lf 2023543)) (node (lf 53328528744465) (lf 140200551833759) (lf 123710025212065) (lf 3449251)) (node (lf 1035927981531652258) (lf 99135754527523827993837576) (lf 57731139051561) (lf 3195179))))) (node (node (node (node (node (lf 141839281831940) (lf 3391789) (lf 141839281831940) (lf 141839281831940)) (lf 31338833174537) (lf 128107132035271) (lf 132506789404901)) (node (node (lf 11879587985) (lf 3424599) (lf 11879587985) (lf 11879587985)) (lf 11745452199) (lf 12470404365078758055954) (lf 62129856929895)) (node (node (lf 50031738707987) (lf 3416479) (lf 50031738707987) (lf 50031738707987)) (lf 1107989974220062870) (lf 14832853147) (lf 7986798647)) (node (lf 87046201075363972919787536) (lf 9371810785588483047582) (lf 141302345441441) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3473723) (lf 40134926082057) (lf 40134926082057)) (lf 1400875) (lf 1679437) (lf 7449960547)) (node (node (lf 14295474323) (lf 3440993) (lf 14295474323) (lf 14295474323)) (lf 35737416605713) (lf 121510330785989) (lf 132507192058031)) (node (node (lf 1279039888305635340) (lf 94568469331996) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 68723839311931) (lf 139103053717709) (lf 17181941996)) (node (lf 8265006124671624773784) (lf 141300197744801) (lf 15369789603) (lf 3440913))) (node (node (node (lf 42334217805837) (lf 3162439) (lf 42334217805837) (lf 42334217805837)) (lf 102816082649251) (lf 15906480269) (lf 68727060930661)) (node (node (lf 10256777044239291965458) (lf 3506535) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 132504104607917) (lf 9076770979996205891734) (lf 132507192107241)) (node (node (lf 6375596055) (lf 1572928) (lf 6375596055) (lf 6375596055)) (lf 69823350956087) (lf 69825364418591) (lf 1153061708850118846)) (node (lf 15369347241) (lf 55531042021381) (lf 1062977070778040516) (lf 3195163))) (node (node (node (lf 11678236816) (lf 3440973) (lf 11678236816) (lf 11678236816)) (lf 1062946280693907596) (lf 123709085556937) (lf 139104396091621)) (node (node (lf 10330428900450345598984) (lf 3408241) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 34638441930791) (lf 119311441764553) (lf 974947)) (node (lf 35736342749213) (lf 106115691372719) (lf 1144036915530088606) (lf 1157564758318907584)) (node (lf 10847144912193109418018) (lf 14362935495) (lf 9076870068535266164902) (lf 3522851)))) (node (node (node (node (lf 4630585349) (lf 3457327) (lf 4630585349) (lf 4630585349)) (lf 57727649128457) (lf 8560226109437932765320) (lf 132506789404841)) (node (node (lf 1204243) (lf 3227993) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 14698602707) (lf 69826572574767)) (node (node (lf 102815008792731) (lf 3539325) (lf 102815008792731) (lf 102815008792731)) (lf 35737953443865) (lf 999920078253867162) (lf 17114783927)) (node (lf 123705863954585) (lf 35738356260897) (lf 9445746397716005126304) (lf 3227913))) (node (node (node (lf 110512261177481) (lf 3326271) (lf 110512261177481) (lf 110512261177481)) (lf 58826892337187) (lf 5167947789) (lf 15906726115)) (node (node (lf 1745053) (lf 3228003) (lf 1745053) (lf 1745053)) (lf 62126769446953) (lf 48934106587159) (lf 1080995317913796782)) (node (node (lf 88521223397517) (lf 94569274638376) (lf 88521223397517) (lf 88521223397517)) (lf 35738221912093) (lf 8265136760400524181660) (lf 69826975096895)) (node (lf 10699552943005631823907) (lf 140750441922720) (lf 1053968771944571042) (lf 3490067))) (node (node (node (lf 112710479126669) (lf 3293511) (lf 112710479126669) (lf 112710479126669)) (lf 1053944579064422562) (lf 62127843418185) (lf 68727060930605)) (node (node (lf 118209782161559) (lf 3342697) (lf 118209782161559) (lf 118209782161559)) (lf 132503030800529) (lf 53332287348821) (lf 141303419363561)) (node (node (lf 10805829783) (lf 1835104) (lf 10805829783) (lf 10805829783)) (lf 34638576148511) (lf 12913288357382577635358) (lf 141304359002353)) (node (lf 1368103) (lf 125907840344261) (lf 108203214782563847118798886) (lf 3391773))) (node (node (node (lf 5435957261) (lf 3244369) (lf 5435957261) (lf 5435957261)) (lf 4228259887) (lf 132505178579089) (lf 139104396091565)) (node (node (lf 84628054252200188107210760) (lf 3506545) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93694038668630720082395158) (lf 123709622493385) (lf 811059)) (node (lf 18143888220177) (lf 140200686117023) (lf 1585320401457315920) (lf 3227907)) (node (lf 127005338443943) (lf 44535120453701) (lf 57731273498697) (lf 3375401)))) (node (node (node (node (lf 13745036271621) (lf 3408183) (lf 13745036271621) (lf 13745036271621)) (lf 10920940892388331929608) (lf 745549) (lf 128108474212521)) (node (node (lf 1237139) (lf 3162463) (lf 1237139) (lf 1237139)) (lf 26941189365801) (lf 1744981) (lf 13503521126143666995246)) (node (node (lf 102815008776339) (lf 3441023) (lf 102815008776339) (lf 102815008776339)) (lf 11584825526706189451290) (lf 139103053766869) (lf 1144050110474928310)) (node (lf 123705863938193) (lf 35738222010417) (lf 6913040483) (lf 3244301))) (node (node (node (lf 109962438246537) (lf 3440961) (lf 109962438246537) (lf 109962438246537)) (lf 58827831894059) (lf 14832771277) (lf 1071986469458690218)) (node (node (lf 30238247673875) (lf 3424613) (lf 30238247673875) (lf 30238247673875)) (lf 91882494649641645491191824) (lf 103367511432038939215151126) (lf 1974385)) (node (node (lf 1302559) (lf 1376296) (lf 1302559) (lf 1302559)) (lf 11658900736126696767532) (lf 1826911) (lf 1720444884563509310)) (node (lf 11476983971) (lf 1613893) (lf 59930430971973) (lf 3277079))) (node (node (node (lf 112161729937549) (lf 3457353) (lf 112161729937549) (lf 112161729937549)) (lf 59926672416781) (lf 62128917192777) (lf 59930162339885)) (node (node (lf 118209782210711) (lf 3162479) (lf 118209782210711) (lf 118209782210711)) (lf 8855234388183685070992) (lf 53332287348761) (lf 132507057856689)) (node (node (lf 12819095707) (lf 131956831289446) (lf 12819095707) (lf 12819095707)) (lf 69823216672815) (lf 140202833862871) (lf 141304358904001)) (node (lf 56628003282983) (lf 125358017413317) (lf 108203214782563297027211302) (lf 3522847))) (node (node (node (lf 5436088337) (lf 3375445) (lf 5436088337) (lf 5436088337)) (lf 7449468971) (lf 132506252353681) (lf 130307497500845)) (node (node (lf 14563877001) (lf 3424627) (lf 14563877001) (lf 14563877001)) (lf 93696104730989123407757334) (lf 977398781112287384) (lf 2023635)) (node (lf 53328528777233) (lf 140200551866543) (lf 123710025212121) (lf 3350935)) (node (lf 127005875364007) (lf 44535120437257) (lf 57731273269289) (lf 3506473)))) (node (node (node (node (lf 40134925950981) (lf 3522871) (lf 40134925950981) (lf 40134925950981)) (lf 11879653543) (lf 1794253) (lf 1080992018976014504)) (node (node (lf 14161207443) (lf 3318163) (lf 14161207443) (lf 14161207443)) (lf 62126769446959) (lf 1531272257522516036) (lf 132507192090855)) (node (node (lf 981886983952621714) (lf 92369177608216) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550750362) (lf 123709890928797) (lf 25502392380)) (node (lf 123708011454617) (lf 11806208975238779502624) (lf 6913024035) (lf 3244303))) (node (node (node (lf 42333143965709) (lf 3547567) (lf 42333143965709) (lf 42333143965709)) (lf 10994736881380318601250) (lf 15906480325) (lf 62129722712109)) (node (node (lf 47832447000599) (lf 3359079) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 118211661586583) (lf 111225344864161882050265136)) (node (node (lf 2080595991) (lf 1490998) (lf 2080595991) (lf 2080595991)) (lf 35738356244511) (lf 69825498701911) (lf 141304358887615)) (node (lf 1417379) (lf 46734143692805) (lf 1603340847750594628) (lf 3424537))) (node (node (node (lf 148437157003280) (lf 3244363) (lf 148437157003280) (lf 148437157003280)) (lf 11068532865973856059404) (lf 12396644407632368042000) (lf 132507057873069)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 48933972287513) (lf 8892402629997261095088)) (node (node (lf 14966841503) (lf 2080894) (lf 14966841503) (lf 14966841503)) (lf 106115691405495) (lf 140202699579551) (lf 141304224555201)) (node (lf 56628540137507) (lf 179226167279687) (lf 9076870068535266394310) (lf 3391779))) (node (node (node (lf 14026940557) (lf 3490133) (lf 14026940557) (lf 14026940557)) (lf 11879702699) (lf 5839167571) (lf 8855504637150434525356)) (node (node (lf 32437539397651) (lf 3187075) (lf 32437539397651) (lf 32437539397651)) (lf 104465886920854) (lf 6107586587) (lf 8523800679)) (node (lf 53330676293657) (lf 7084410014100092207262) (lf 123710025113761) (lf 3482023)) (node (lf 1384489) (lf 99135754527527676485877768) (lf 62129453998121) (lf 3244331))))) (node (node (node (node (node (lf 1335443) (lf 3440941) (lf 1335443) (lf 1335443)) (lf 57728185999399) (lf 128107668906183) (lf 128108608659657)) (node (node (lf 14027071633) (lf 3473751) (lf 14027071633) (lf 14027071633)) (lf 12819226795) (lf 14430150867) (lf 69826572574827)) (node (node (lf 10404368998033204142098) (lf 3441021) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558569) (lf 14967070931) (lf 7986667575)) (node (lf 106113677910173) (lf 9371806279240076607646) (lf 9445746397716005191888) (lf 3383707))) (node (node (node (lf 9740205143287027277828) (lf 3522875) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 25841543503907) (lf 5436448837) (lf 7449960491)) (node (node (lf 1745043) (lf 3490145) (lf 1745043) (lf 1745043)) (lf 62126769446957) (lf 14832804051) (lf 140203907735727)) (node (node (lf 1279055281669775386) (lf 102265050841116) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 33539064438813) (lf 121510330736797) (lf 17181941980)) (node (lf 8265006124671490523280) (lf 141300197630113) (lf 15772475619) (lf 3457297))) (node (node (node (lf 9887797112474236461060) (lf 3211591) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167055019) (lf 8707854109071898083468) (lf 62129722662989)) (node (node (lf 100615582834835) (lf 3539303) (lf 100615582834835) (lf 100615582834835)) (lf 132503030833297) (lf 9076798002144061472918) (lf 141303419363565)) (node (node (lf 6375858207) (lf 1638472) (lf 6375858207) (lf 6375858207)) (lf 69823350956079) (lf 12913153249393756520478) (lf 1153061708849987774)) (node (lf 1876137) (lf 11953868503918762827780) (lf 1892455) (lf 3277083))) (node (node (node (lf 1187857) (lf 3490125) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 10330573015638421454856) (lf 3441009) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 34638307680279) (lf 123709622509769) (lf 974931)) (node (lf 35736342749209) (lf 106115691372703) (lf 1843297) (lf 1157563658807279808)) (node (lf 100616656707747) (lf 15436677319) (lf 9076870067985174806694) (lf 3211559)))) (node (node (node (node (lf 4630618117) (lf 3178801) (lf 4630618117) (lf 4630618117)) (lf 57728185999369) (lf 8560262138234951729288) (lf 128108608430249)) (node (node (lf 1812127763) (lf 3359067) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 14430134419) (lf 69826438324327)) (node (node (lf 120407194837147) (lf 3359103) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 123709890978005) (lf 16577781975)) (node (lf 123708011454623) (lf 35738356228145) (lf 9445746397715736690848) (lf 3326217))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (lf 58827831877675) (lf 7315496973) (lf 15906726059)) (node (node (lf 116558702772370) (lf 3309923) (lf 116558702772370) (lf 116558702772370)) (lf 62125695639569) (lf 52232775720983) (lf 1144046262788374702)) (node (node (lf 10537361549) (lf 125355600674856) (lf 10537361549) (lf 10537361549)) (lf 68723839311917) (lf 9298167940976811344028) (lf 69826438225983)) (node (lf 1368227) (lf 1153027620231053472) (lf 1876069) (lf 3522835))) (node (node (node (lf 112711552868493) (lf 3342663) (lf 112711552868493) (lf 112711552868493)) (lf 1417261) (lf 62128917192781) (lf 62129722466349)) (node (node (lf 100615985488019) (lf 3359083) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607889) (lf 48934106603593) (lf 141303419363537)) (node (node (lf 12819112095) (lf 126459138850916) (lf 12819112095) (lf 12819112095)) (lf 69823216705591) (lf 123710025195735) (lf 141304359002337)) (node (lf 30239321546787) (lf 125908377215173) (lf 108202919607636519910162470) (lf 3440925))) (node (node (node (lf 2214731785) (lf 3293521) (lf 2214731785) (lf 2214731785)) (lf 7449485359) (lf 132506252353737) (lf 132507057627309)) (node (node (lf 10330573028833030774792) (lf 3539313) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 93696104730989123407855654) (lf 123709622493337) (lf 679987)) (node (lf 35736342732825) (lf 105015911309487) (lf 12986944728738332016672) (lf 3252619)) (node (lf 127005875314855) (lf 48933703852103) (lf 57731273498665) (lf 3408169)))) (node (node (node (node (lf 22541129293829) (lf 3424567) (lf 22541129293829) (lf 22541129293829)) (lf 10920940896786378440712) (lf 876621) (lf 132506789159081)) (node (node (lf 1269907) (lf 3211615) (lf 1269907) (lf 1269907)) (lf 35737416622125) (lf 48933972369477) (lf 13503584177088541573166)) (node (node (lf 120409073868947) (lf 3473791) (lf 120409073868947) (lf 120409073868947)) (lf 104466155389082) (lf 139103053766813) (lf 2072701)) (node (lf 123708011454621) (lf 96716463925156082222497824) (lf 7181475939) (lf 3326221))) (node (node (node (lf 1155085) (lf 3473729) (lf 1155085) (lf 1155085)) (lf 58827831861283) (lf 15906513101) (lf 1941613)) (node (node (lf 47830433718291) (lf 3457381) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783085) (lf 103367511405016791359471638) (lf 62129856946257)) (node (node (lf 2214846487) (lf 102266124582956) (lf 2214846487) (lf 2214846487)) (lf 1564735) (lf 53332690034775) (lf 1720444884026638398)) (node (lf 15235080355) (lf 46734412161093) (lf 13134568226422340206660) (lf 3326231))) (node (node (node (lf 112161730035853) (lf 3490121) (lf 112161730035853) (lf 112161730035853)) (lf 11068316686594672508940) (lf 53331750363153) (lf 68726792233005)) (node (node (lf 819742003801809042) (lf 3211631) (lf 819742003801809042) (lf 819742003801809042)) (lf 8855301943827363070096) (lf 48934106505241) (lf 132507057660081)) (node (node (lf 14966579355) (lf 1884262) (lf 14966579355) (lf 14966579355)) (lf 69823216672799) (lf 123710025162911) (lf 141304358772929)) (node (lf 56628540153895) (lf 125358554316997) (lf 131407277777063) (lf 3178785))) (node (node (node (lf 5436219409) (lf 3391829) (lf 5436219409) (lf 5436219409)) (lf 7449468967) (lf 1008921229187940496) (lf 139104127393965)) (node (node (lf 972865490711134344) (lf 3539315) (lf 972865490711134344) (lf 972865490711134344)) (lf 93696104730988573316399126) (lf 1008925627771322520) (lf 1859795)) (node (lf 53330676293661) (lf 140200551866527) (lf 123710025212113) (lf 3391749)) (node (lf 819750800968704162) (lf 57729796874249) (lf 62129454227529) (lf 3522857)))) (node (node (node (node (lf 22541666230281) (lf 3359035) (lf 22541666230281) (lf 22541666230281)) (lf 11342766217) (lf 1925325) (lf 1925227)) (node (node (lf 14161240211) (lf 3342687) (lf 14161240211) (lf 14161240211)) (lf 35737416605737) (lf 186922681647172) (lf 140203907735787)) (node (node (lf 1286173) (lf 102264782405656) (lf 1286173) (lf 1286173)) (lf 104466155389082) (lf 139103322218701) (lf 208915598770236)) (node (lf 123708011454609) (lf 11806208975238511067168) (lf 13060772241828668530722) (lf 3260687))) (node (node (node (lf 42334217707533) (lf 3178821) (lf 42334217707533) (lf 42334217707533)) (lf 102816082665643) (lf 13758931085) (lf 68726792478821)) (node (node (lf 47832446984211) (lf 3408231) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607919) (lf 9076798002144061571270) (lf 13577312605488510795824)) (node (node (lf 4228112411) (lf 109963645616186) (lf 4228112411) (lf 4228112411)) (lf 69823350956091) (lf 53332690001951) (lf 140204310388927)) (node (lf 15369347235) (lf 55531042086981) (lf 1603340847951945796) (lf 3473689))) (node (node (node (lf 1302673) (lf 3260747) (lf 1302673) (lf 1302673)) (lf 11068532865974057410572) (lf 12396716465226405969936) (lf 139104127639781)) (node (node (lf 31338296188951) (lf 3309935) (lf 31338296188951) (lf 31338296188951)) (lf 3959840803) (lf 53332287234073) (lf 9445818464107209818288)) (node (lf 8191210140627843104918) (lf 106115691405487) (lf 1008928926708973726) (lf 141303419248833)) (node (lf 56628540203047) (lf 179227241021511) (lf 9076870068535266394278) (lf 3424547))) (node (node (node (lf 10805715081) (lf 3539285) (lf 10805715081) (lf 10805715081)) (lf 11879702695) (lf 6107603027) (lf 9298226494919463764140)) (node (node (lf 50029725442067) (lf 3219847) (lf 50029725442067) (lf 50029725442067)) (lf 135252682399910) (lf 1558297154224275482) (lf 8523800663)) (node (lf 53330676293649) (lf 9371810785588751548590) (lf 141302345490593) (lf 3490053)) (node (lf 31339370061863) (lf 99135754527527676485861384) (lf 13282160193960349040712) (lf 3309867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc8419c82a70731 0x257e4a1893b12b2 0x15c24b0c3cf0951 0x113c2b949638a6e) (w 0x12d437782f092cb 0x259e060853f0686 0x25a628b852b0845 0x224b5c1b10011)) (q (w 0x624032496d8376 0x23f44074189832a 0x204c17841958f32 0x11d416686e0901f) (w 0x25c6210853092df 0x106c3b688f910b9 0x147c2114973800a 0x241443b49758a22))) (q (q (w 0x1454292842292ef 0x20ee3c2883a8a4b 0x1db24bcc8eb116d 0x1e543b6c0050ede) (w 0x4a4093804901fa 0x1dac47f879a8edf 0x3ec4bdc00500ba 0x4a4093804101fa)) (q (w 0x25fe47d883492fb 0x72a4c0c1b30b59 0x2541814983800e 0x204a4c2c00903f2) (w 0x262641889879222 0xa7c0eb839705de 0x22f24c5c705060e 0x263e458898d9222)))) (q (q (q (w 0x16540eb85b90b9a 0x11d42c649918e0a 0x265648289029327 0x266638e89979066) (w 0x2414419499b8736 0x267e4cb839a933b 0x9324d0c17d1335 0x21f2126c2650362)) (q (w 0x3e40af487d8f02 0x1743ba87a29347 0x1e224d2c84f0f47 0x174014879911fa) (w 0x26a647886f0934f 0x24024d5c19b00c9 0x1c7447889ad9222 0x24143dd49af8de2))) (q (q (w 0x26ce24384be9363 0x17324dac9111061 0x18dc39249b783ae 0x26ee47d88849373) (w 0x26fe25a89bd922a 0x245440bc8fb102d 0x270e24384c29383 0xe824e2c1c10011)) (q (w 0x14f42b849c782de 0x54c04d80d69393 0x230447d89149397 0x273e186839e939b) (w 0x15c24e8c911121d 0x1e1440e49d382ee 0x230647d88c0903b 0x1ccc487c9b5121d))))) (q (q (q (q (w 0x27564e888e2936b 0x23924ebc6bb0e62 0x121c26249d9932a 0x277648288a293b7) (w 0x277e2b889039206 0x20e4453c8a9114d 0xe824f1c57113c3 0x56406c49e5932e)) (q (w 0x216a4f3c2ff0606 0x106c3cd89e991fe 0x1a2c34289eb80ba 0x204c48887b893db) (w 0x27be1a787349027 0x1fb24f8c91111c5 0x274445049f3930e 0x262e19c898a93eb))) (q (q (w 0x1b824dac9b50731 0x13ac4a549f78596 0x22d647d88b493f3 0x1bc24fdc4f11299) (w 0x26743e649fd88fa 0x1fee47f87fa93ff 0x4a2500c6730e49 0x26744594a038f9e)) (q (w 0x15cc4ee8876933b 0x2016482880493bb 0x23fc3e24a059066 0x281e05089c48f8b) (w 0x2292504c47d0939 0x10cc1eb477b8ef6 0x1c92207c411081e 0x24144594a0b8cda)))) (q (q (q (w 0x16fc506c8e51167 0xaec0324a0f8d86 0x202647588088577 0x1e143e94a119212) (w 0xa040a780648fa7 0x2856454890a9427 0x285e45b88eb10f5 0xeaa50cc36100c9)) (q (w 0x242250dc3b3029e 0x284438d4a1d91d6 0x176c3a54a1184be 0x287e329871a8bb7) (w 0x28861f1870f0989 0x1ed4425c8dd1095 0x289635187449447 0x289e21e843b0e45))) (q (q (w 0x28a6386837b0601 0x17123e6c9050f99 0xa1c0324a2b8b42 0x28be15e8222945b) (w 0x22f2518c35d0601 0x274448048bd93e2 0xdcc18049f18e6a 0xc740a78a2c9467)) (q (w 0x1cd2516c14b0636 0xd7c50c4a358a7a 0x1dd63ba88629433 0x1d1a51bc7b70836) (w 0x1d3c51cc5550e16 0xdd41bb80649477 0x28fe3868300947b 0xc623c0c7810fa1)))))) (q (q (q (q (q (w 0x216c20d47d186de 0x290e1f184c89483 0x1ae2522c7130601 0x11fc24f46b98d12) (w 0x29261e785c4948f 0x130a3e8c23f0fa1 0xd3c1784a4b88f6 0x23ec43c4a4d8e02)) (q (w 0x1cd2527c90710f3 0x11f425a4a518dd2 0x55c284856094a7 0x1c4037839e94ab) (w 0x69402f81a694af 0x69e37b85e2834b 0xc6252cc3e31442 0x18ac357828f0512))) (q (q (w 0xfa430783e494b7 0xac422d86c294bb 0x1da442c841a94bf 0x21414180648ed3) (w 0x298e239806494c3 0x299616782bf00c9 0x192533c5a30b89 0x261c48042bd857a)) (q (w 0x26b64d6881e94d3 0x192535c3450731 0x123425f4a6d8196 0x169c2ee4a6f8a9e) (w 0xf442114a718d3a 0x29ce042806487a3 0xd6c3cf88dd1055 0x141408d435b80ba)))) (q (q (q (w 0xc6a53ac0971057 0x24444404a7786ba 0x216447e87909103 0x113c22d841b008e) (w 0x29e64f2871a90b3 0x17d410b4a7b82fa 0x1ba44da4a7d83ae 0x17bc0eb8212936b)) (q (w 0x2a064cb839894ff 0x1c6a541c3390e36 0xd3c38089f193e2 0xa9c3268a82950b) (w 0x1c140eb82ee950f 0xf8c30385e29513 0xc0a545c5a10e1e 0x6344d54a8d819a))) (q (q (w 0x2a3e4bf87bc9357 0x2c419b80e9072e 0x1c8a548c30305fe 0x1f02549c5a312ea) (w 0xd2c1774a959152 0x7342e84a9783a6 0x106c3b8885e9533 0x217e19083988ee3)) (q (w 0x1b8a54dc1e705fd 0x5840994a9d8c2e 0x940774a9f81f2 0x2a82551c4dd1543) (w 0x3341804aa582e2 0x2aa61dd84a0954f 0x15ba555c3bb1411 0x13645544aad8a6a))))) (q (q (q (q (w 0x2abe375849c9553 0x19242dc4ab18b76 0x5f40744ab38b2a 0x17dc2df4ab589b6) (w 0x24444784ab78776 0x1c0c24e89fd10ea 0x16da478c59508fa 0x22cc3f749fd8b2a)) (q (w 0x21de4d888769573 0x106a4d8c16f0735 0xc8c4d8485d90ba 0x2aee06983029363) (w 0x1fc255ec4550ae5 0x86c1cf897f92fe 0x2b064f08572957f 0x86a3f8c8fb0fe1))) (q (q (w 0xa2c1804ac392fe 0xbfa4c2c9850606 0x7bc5484ac583de 0x21a447e87989523) (w 0x1df43f94ac780ba 0x1c1c05e880e8efb 0x55c08e47878f0e 0x203e2ca85ca8fe7)) (q (w 0x1e6c02e4ac987b6 0x1e163c287c28f37 0x1c6a3dec8fb0f79 0x28543e047c38c8a) (w 0x285626f8aa48f83 0x22da565c4df1579 0x5c42b948b7943a 0x2b3645b85b6943b)))) (q (q (q (w 0x1920cac19500b9 0x1742567c2c3056e 0x1c1c1784ad187b6 0x79c4f34ad3817a) (w 0x1c6c4ec86c295ab 0x2b66527849a95af 0x14d42644adb8e42 0x27f61dd89fc95bb)) (q (w 0x25ea541c3251505 0x2b4a56fc0b9016a 0xce416c83971312 0x16744b94ae18612) (w 0x285c2db4ae38b36 0x11f426783bb093a 0x1c8445b85b895cb 0x22942b94ae78dda))) (q (q (w 0x2bae37b85e695d3 0x126c576ca4f0e39 0x2bc628a850c95df 0x16e2579c6370e51) (w 0x16542f78a7f1572 0x3b454783a094ff 0x218e431841a95eb 0xce03f80f30065)) (q (w 0x3ce03f80f30061 0x1be23bdc77b1109 0x23e43c648858b52 0x2bde01782228f1b) (w 0x210257cc0bd01d5 0x241c38c484191f2 0xb34016822295f7 0x2bfe319824a95fb))))))) (q (q (q (q (q (q (w 0x2c062d085a30d65 0x14be299841d0a5d 0x1b0a299c6110b89 0x11f425b4b0388aa) (w 0x2c1e373849a960b 0x1924b8c41f12e1 0x1d1a584c37906f6 0xb2415d4b0b8e1a)) (q (w 0x2c3619b8a888577 0x2c3e1b3836500c9 0x2c4621d84350811 0x2c4e2818501097d) (w 0x14ba58ac6830e65 0x108a58bc191033a 0x1b8c2208b198c56 0x7ac17f4b1b8dc2))) (q (q (w 0x2c7e23e8ada963b 0x127a590c47d0935 0x3242614b23876a 0x2c9e19b8318964b) (w 0x1b7a594c3e3097d 0x14c2595c69f0cba 0x1a8c3704531823e 0xcdc1d74b2d8c16)) (q (w 0x2cc633786de965f 0x1e7a599c5050635 0xf8c263479f91ba 0x1bd42634b358e1e) (w 0x17c1c344c18982 0x23f43eb44c780c2 0x1740c087d78f32 0x2cde34185e68303)))) (q (q (q (w 0xfb62b683ed0965 0x16da3ebc7d700b9 0x150c4f54b398776 0x46c18d4b3b8a8a) (w 0x10d422086de967b 0x2d0634f8744967f 0x13025a1c2430631 0x15543a54b45819a)) (q (w 0x2d262808746968f 0x2d2e38980d50601 0x1dd620d87751001 0x23fc46b4b4d8472) (w 0x216e20d869510b6 0xdfe1c0806306fd 0x1921c0c2410631 0x26a215cc2c70572))) (q (q (w 0x139c2c349a99222 0xc125a7c55508de 0x34c18045db8bb6 0x2160428a1296a3) (w 0x209a40fc911103d 0xeec1fd4827907a 0x1dae3b580049427 0x225a4a0c0bd1281)) (q (w 0x1d2a4f4c41b13d2 0x1e7c02e4b538e1a 0x11f405e84b48f3f 0x1c3c1f185dc96ab) (w 0x2d662ca85cc96af 0x4c453a4b5b8d12 0x2bfe1448afe94eb 0x29325a9c37316a5))))) (q (q (q (q (w 0x12245784a4d85b2 0x2bf630b8afc95e3 0x2d5252cc70f14b1 0x17bc4c84b5589a2) (w 0x262e190898a9323 0x2a92543c32f150d 0x1c1c4b34aa589b2 0xfb626983ec92cf)) (q (w 0x1aba4bec32712f9 0x2d7639e862b0d8e 0x42002c7730009 0x1dfc00847738eee) (w 0x1de63bc80108eef 0x172008c7830021 0x1e6402e477f8f3a 0x1763d0805c8f07))) (q (q (w 0x1e23ccc7a900f1 0x1e9403c479d8f4e 0x1e863d6809280f3 0x24a3d2c7ab0125) (w 0x1f540a440938f5e 0x1e9e3ee81ac8293 0x6b23d4c7e10359 0x1f6c0d647ab8fbe)) (q (w 0x1ebe3f181ac8f5b 0x9ea0d6c7e50359 0x218420d427b901a 0x1f5643384308837) (w 0x1212218c8650861 0x224427f448590e6 0x1f7644984fe8fb7 0x167a27fc88f09fd)))) (q (q (q (w 0x22bc2cf47df915a 0x1f8646886288b3f 0x18a23f1c8d30c51 0x23cc3784629919e) (w 0x203647a86f08fcb 0x1e92378c8f70de1 0x24443d647a59222 0x13fe48884fe8f5b)) (q (w 0x2152314c9110c51 0x23ac461485591d6 0x219647588e890c3 0x1ea23cec8eb0f39) (w 0x23ac13d47a991d6 0x1f8647587e084f7 0x222242bc8a910ad 0x22a43bb48679152))) (q (q (w 0x1e6645487988eef 0x1f523d0c8a90f41 0x22a43ed47d59152 0x208648288208fb7) (w 0x1e9a3b9c9050ee5 0x24143f247a7920a 0x214e47d88528fcb 0x1eaa3bcc8fb0ef1)) (q (w 0x23ec40647ab91f6 0x202e41e880a901b 0x423fbc83d0fed 0x20f40494011907a) (w 0x52641e81488127 0x21120d6c83d0359 0x23f444a483d91fa 0x1fe647e87f8908b)))))) (q (q (q (q (q (w 0x1e0a439c8fd11a9 0x23fc3c9478391fa 0x1dae47f876a8f27 0x2122444c8ff1481) (w 0x23e43d9484991f2 0x1fa647c87e88f67 0x232a446c8f91119 0x23e4242488f91f2)) (q (w 0x1f7e47c87de890b 0x2132448c8dd11b5 0x2274437484d913a 0x17644e805c90df) (w 0x1e3a20dc89d0835 0x20bc3cb478f905e 0x1ede41787b68f2f 0x20023e4c82f0f91))) (q (q (w 0x20bc4164801905e 0x164178004905b 0x2d52417c28f16b9 0xb644c548938e0e) (w 0x227632e8422912b 0x1792454c1170011 0xc622f0c5e10de6 0x22a418d45e586e6)) (q (w 0xac239808a9153 0x22be2d186f8915b 0x1304261870f07cd 0xc6412081f89187) (w 0x232e17e83010e22 0x232a160c2c10751 0xea415b8acf0196 0x227a160c35d0582)))) (q (q (q (w 0x1d4c37148cb8f46 0x5dc09348cf88ea 0xb64114831091a3 0x235638082ee91a7) (w 0x1e6601d84570f31 0x1e9a16ac05f05a9 0x73c11582ef0dca 0x24fc46982d915be)) (q (w 0x6c012801f1272 0x207c3de80e901de 0x20c44198835130e 0x2a3c07748db8736) (w 0xa7c01288dd8742 0x236c19c8937127e 0xc8c196893691b7 0x23ae31389ea91d3))) (q (q (w 0x23a44928321124d 0xc1c184891c91d3 0x2574380873491e7 0x257247ac5350aaa) (w 0x13043a780b1149a 0x255c1f188f50b16 0x251c4ad894b129a 0x134426e8339112a)) (q (w 0x20c44e8898709b6 0x225614f816f0742 0xf8247bc2a70d85 0x1fc447343e1934a) (w 0x1b0a47dc6c311f3 0x1ef457448fd8546 0x219c25b48ff88aa 0xef425049059036))))) (q (q (q (q (w 0x3ac4098a4c9223 0x1a243248990923b 0x24de0e78ade924f 0x261c40f82ef11a6) (w 0x24e600f801b05b2 0x24e249fc22912f5 0x1ef407780e9160e 0x20c4419883512ee)) (q (w 0x24ac19c816f0732 0x132c474829f1286 0x9448e49398616 0x290629a85709317) (w 0x1dca49bc1d3126d 0x1dce02083bd003a 0x252c4ab8a21128d 0x2a245518099012a))) (q (q (w 0x20d44c387bd15a6 0x6f44d880091062 0x24ac16c833902de 0x23cc4a489211286) (w 0x253452084c895d3 0x251c38784e707c6 0x26404a894b12ae 0x229c5698a891546)) (q (w 0x20d441c89870f7a 0x6f44d880091062 0x24ac16c833902de 0x132c4a489211286) (w 0xbba574c8f315d2 0xb641858a4d126e 0x2a92583c34f0e02 0x23fe0b884db11fe)))) (q (q (q (w 0x217a5aac9d10e65 0x2084419485f853e 0xa7c19083990626 0x1e7422d854696bb) (w 0x225c34a801f02f2 0x1f1c3e288910f3e 0x8bc0998107006e 0x2d7418880f909f6)) (q (w 0x224608f829f0642 0x17745aec6f7097d 0x2e44484b5f87c6 0x29343998735016a) (w 0xb645448ad30e02 0x224619c832111a6 0x4725b0c17d1545 0x284a08ec1330146))) (q (q (w 0x113c4f54a138bf6 0x2d963248ab696c7 0x6f45b3c0a30011 0xc42574cae916d3) (w 0x7c56f8b6b8456 0xb6455a80ef0036 0x207c190833911a6 0x2534469c4db02fa)) (q (w 0x1c9c448895d0e9e 0x274440f8987106e 0x217c41a87bd1062 0x23d426048918672) (w 0x234c1f180b1129a 0x5bc44a88db01d2 0x255c44889391256 0x1ef45698a891296)))))))) (q (q (q (q (q (q (q (w 0x20c441a898713a2 0x2ba449d832110be 0x24844a4895b11e6 0x22464a1833905b2) (w 0x1a3417789c10e65 0x126a44ac70103a6 0xec12f48d38902 0x2d43d248db8542)) (q (w 0x1a0c4c847a58902 0x23d637587ac91e7 0x1eb249cc01b042d 0x126a574c22b0b3a) (w 0x136c5b6c5b90dd6 0x2dbe45888750bf2 0x3bc074801f15bd 0x2da44954b718616))) (q (q (w 0x2bac2644b739276 0x14d4341870f07c6 0x252c4ab80b1039a 0x293417787350e66) (w 0x261c4e88ad31512 0x2dcc47f894716de 0xb6431b867312a6 0x25643ae894d0616)) (q (w 0x1d444ae87010eb6 0x23fe394893b128a 0x17f42ee83e3128d 0x2dc2575c70f0bd2) (w 0x1b0c0e7801b0ad6 0x168457582130436 0x1a0c344894b12ae 0xc2c39a87330a7a)))) (q (q (q (w 0x238c3f687b90e02 0x942fe821a95d7 0x734545894716eb 0x2a24177894b12ae) (w 0x2bac48d881d15a6 0x136c3808b6f12a6 0x1fb416c830b112a 0x1de42184aeb8546)) (q (w 0x218c22780430782 0x2e458387a30036 0x25ca5b7c30b149a 0x1efc3ce803f0072) (w 0x7c0bd845b01de 0x2d426d8b6f0546 0x14e4343830b149a 0xbbc39a8733039e))) (q (q (w 0x1c04575898713a2 0xe616c830b112a 0xfe00f817b01dd 0x2bae29c854113d5) (w 0x256447f8af30071 0x25343a8895d0eb6 0x252449089450eba 0x1d441d640398e4e)) (q (w 0xe419b834f12ba 0xe64a18891128a 0x75c2f785950ba1 0x21241ef48918e0a) (w 0x25dc24d48ff8efe 0x13445bbc81516df 0xe44ad4b7988fa 0x1bf434487328073))))) (q (q (q (q (w 0x28d637f8a3496f7 0x2dea5bec6871111 0x2e061cc8b7f921e 0x11545074b83867e) (w 0x12ca507c2a30c92 0xfea5c2c731137a 0x6bc0fb4205840a 0x17745c4c28d170f)) (q (w 0xf8c2d08a8b1717 0x1ef41868b60971b 0x1c0574b61906a 0x27604e86f8971f) (w 0x1aea5c8c4db0935 0x22cc2dc4b93941a 0x2e5e44087b8972b 0xab40be8b61073d))) (q (q (w 0x5bc4944b99861a 0x25406c492982fa 0xbfc18181591737 0x2e7e31586ac973b) (w 0x2aa25d0c33f1469 0x2a943dd8ba392ee 0x117c3b48868974b 0xd1c1a4877e974f)) (q (w 0x3f405987a09753 0x73405883048167 0x1da63b487908f43 0x25325d5c33f1361) (w 0x2ebe4ae8bad8e9e 0x217c1d0833f02fa 0x1e8a5d8c321061a 0x11407488630176)))) (q (q (q (w 0x1344495816f11b6 0x1234285894b0266 0x2ece27c8037061a 0x2ecc2e1c5c30df1) (w 0x9642118229045e 0x18dc338865f04be 0x1ef441988050642 0x1ca41568bb1106a)) (q (w 0x25745c189569767 0x2ecc5c1c70d0e22 0x2ece18682ad0642 0x25325dac65f0e51) (w 0x2ecc49d4bb78b12 0x24844a189490392 0x2ee64ea86ba9767 0x14325ddc68916f6))) (q (q (w 0x15c423d80f90a6a 0x2ef626d8b91024e 0x7c05d83bf13d5 0x134407780e9093a) (w 0x13e423d848d1296 0x2f062c985b8977f 0x1a1c3468bbf0df2 0x2ef44a6874f12ba)) (q (w 0x198c33b86bb0846 0x1f342fc87290c6e 0x1ef441988b312ee 0x229c41b8865106a) (w 0xc8c0b783a11072 0x252a5dfc2ad061a 0x7341094bc38dfe 0xc8c5c18bbe978b)))))) (q (q (q (q (q (w 0x250c4a48b691256 0x254c1568921061a 0x2cc0234b839766 0x1fac3c9876b00ba) (w 0x16541e281e50fce 0x8ac11486ed0dd6 0x84c361842b00da 0x97c12c85b90b7e)) (q (w 0x201445987f110ca 0x20cc41a88371072 0x24ec1908bb10c92 0x2ecc4a985f91706) (w 0x24f44a18949055a 0x1ca2059c921061a 0x16a44ab4b838cda 0x16e45b385ef1767))) (q (q (w 0x123449586f90b26 0x19ac4a98423177a 0x253431b86650cb6 0x2d9a5dec7290eb2) (w 0x1c4c5de4bbf8382 0x22cc4538ba11296 0x20e44e887cd12ee 0xc845d888311066)) (q (w 0x5f45c1893b053e 0x1d643a6894d12ba 0x24844a480b312b2 0x2f02059c93d1286) (w 0x1c4c45186f91166 0xd9c29a85630ae2 0x98c21183a90a1a 0x1ca431b86630cee)))) (q (q (q (w 0x2640e48953129a 0x17e40de8009012e 0x724495895302e2 0x1d6c4ac875116d2) (w 0x98e3ae894d09b6 0x2dec2ca8b951225 0x20bc25e85e712ae 0xbfc18185f9066e)) (q (w 0x6bc4f386f912a6 0x2d9c05181b30382 0x170c0e544bd8c6e 0x12f405780070132) (w 0x17cc34489d6897b 0x1c444a589570a7a 0x18dc25e86fb0e26 0x12f649d82a30e52))) (q (q (w 0x158e1e686070b89 0x25344ac82630979 0x1d443ae875b12ba 0x24844a480b3128a) (w 0x14ca059c727127a 0xd4c39a4263879a 0x1a1c31c86ba897b 0x170e23f849a8a67)) (q (w 0x18e4417c5970b71 0x275e1f185e68c73 0x1bf43984b83928e 0xe40594b958d12) (w 0x2ce3f481e48073 0xe825d8c3370e65 0xab4186817d16c2 0x2ef61b38a6496c3))))) (q (q (q (q (w 0x2dea01cc03912b5 0x73459b4bc1867e 0x2f1e34185de966f 0x222201cc0391269) (w 0x2f2631c85bf077e 0xd445e5c68d0e65 0x1aec2278b7c979b 0x150425e4b7d8d86)) (q (w 0x60e3eb8182979f 0x4ee09c813b0e69 0x1f5e3cd88d30ed5 0x13fa25ec1450979) (w 0x3a25e8c47f0a72 0x1ca25e9c167028a 0x181c5c64bd58ce6 0x170c2a34b8d8e1e))) (q (q (w 0x2f6646f869a97af 0xe6a5edc4270941 0x1e6a5eec32302ee 0x2df63618b7d08b6) (w 0x3ba5efc1750ae5 0x1e6a5f0c01f02f2 0xeba5f1c35706aa 0x19c42114be58526)) (q (w 0x7c0b680ee97cf 0x2fae234858c97d3 0x1c8a5f6c2a10435 0x5f41cd4bef8cca) (w 0x2fce3418b5697e3 0x11725fac5350e69 0x1b0c13b8bf7958e 0xda417f4bf98d76)))) (q (q (q (w 0x191c4444bfb8e1a 0x8625e4c6391792 0x6c10d4bfd8f42 0x300616f89a897ff) (w 0x1dfa601c3dd0ba1 0x24dc1784c0582f2 0x73c1094c0785de 0x30245ff876c9813)) (q (w 0xecc5de83ac9817 0x290e3878a42977b 0x16e2606c48d0df1 0x192c38c4c0f8b32) (w 0x304e1b48a3e9823 0x30561d48b4b159d 0xe8260bc6870e65 0x1cca60cc2ab02f2))) (q (q (w 0x11fc24c46918d22 0xad640882b49837 0x2ac2408c34f0e65 0x22cc4bb8c1d878a) (w 0x16a40f985de983f 0x308e3058c218e22 0x309614c83470731 0x22245f18bcb13d5)) (q (w 0x21742cc876c984f 0x30ae34f87429853 0x2a5a616c6eb0ba1 0x9bc42d4a9785b2) (w 0x30c609b80ea985f 0x84a619c32b0e39 0x1a5261ac27704de 0x15c261bc7fb11ae))))))) (q (q (q (q (q (q (w 0x29ea09bc137028a 0x21e42504a7b853e 0x124437c4c39920e 0xd341a5877e9877) (w 0x30fe4e08b7a987b 0x310616c834f1512 0x2b4a621c8b50b7d 0xd3c16c8a351382)) (q (w 0x116c22789ec988b 0x49a4f6c6c30d76 0x15ca623c0fb02c6 0x312626d845b02f6) (w 0x271a625c4d11641 0x215443d49c7855a 0x313661c871890ab 0x13445044c4f89b6))) (q (q (w 0x34c2478a209413 0x24965b3892498a3 0x2b5a629c8671035 0x2a8a62ac64d0546) (w 0x16da62bc30d02de 0xeec2fd8aaf955e 0x127443b80ea98b3 0x317614681f698b7)) (q (w 0xeca62fc6530b71 0x9453e4c61858a 0x318e61c8c3294fb 0x1c7448388791551) (w 0x319e1858c4498cb 0x31a637f853d0e61 0x31ae4bc89090e35 0x31be62f8c6d8ca6)))) (q (q (q (w 0x2292638c2c5075d 0x276435d4c738f7a 0xc2c53e4c758e36 0xdcc3868b4098ef) (w 0x11b45984b418ea6 0xb743b54b31858e 0x192453f4c7985b6 0x19044174c7b8546)) (q (w 0xc040fa8a6c8c83 0x3ba417cb0f05fe 0xf542544a6d8036 0x31fe430881898fb) (w 0x35a640c46f0825 0xa343564c83829a 0x7544d283dc990b 0x21724d2c5cd0b96))) (q (q (w 0x1e6a643c3dd1092 0x4a409f80490f26 0xed42054c89824e 0xaf616682bc9917) (w 0x224a646c1b50495 0xc6a629cad318a6 0xa146464c8f8222 0x2aa450b85be991b)) (q (w 0x111a648c3bb0bf6 0x211c1ee4c9388ce 0x11f424085d10ed6 0x265c38d4c958dce) (w 0xa9c326839d192f 0x2b6656c8c329933 0x326e1a1816b0735 0xe8264ec80d120d))))) (q (q (q (q (w 0x25fc10c4ac39586 0x2f9e32f8be692ff 0x2dd20dfc1bf0011 0x31a264fc30d055a) (w 0x26241cf4ca19772 0x328e33287249313 0x3a2652c17101d1 0x3a2653c4b5172e)) (q (w 0x21de0b7849b10ee 0x32a645d87f716e9 0x29fa655ca170931 0x25dc4414cad853e) (w 0x11f424d84b3195f 0xbcc40980ea9963 0x32ce16483b29027 0x32d6460891518d1))) (q (q (w 0x14943934cb78b96 0x273a65cc7250cb6 0x192435d49cf82fa 0x11542fe86c09977) (w 0x32f61ed85ca8d83 0x32fe37786e7180d 0x2c02660c3d90971 0x2c0637186d90506)) (q (w 0x1b8c36c82830d65 0x330e4fa8c688507 0x12d2662c6eb0b79 0x2f426a8ad30dde) (w 0x2d8e22d8b62998f 0xe7a664c4870951 0x12ca665c347053a 0x1e440234ccd88fa)))) (q (q (q (w 0xf4c2e24ccf8f06 0x2c44df873699a3 0x26fe17f8303066e 0x334e40b89151469) (w 0x2c5266ac43b07ad 0x25406b4b1593a2 0x335e26284bf02b6 0x267a66cc32f0731)) (q (w 0x2b224cfc71b068a 0x2d6a564c6ff0d12 0x1a244074b5b8bd6 0x174a407c5eb0dfa) (w 0x228a66dcb7b139a 0x21541ff4cdd96de 0x337e0b8857090ab 0x2bba4efc9df0e39))) (q (q (w 0x1a1c4f54ce188fa 0x218443d4ce38d1a 0x14fc29b89ea99cb 0x33a64ca888299cf) (w 0xe8266dc68919b5 0x1fba675c2ab02fe 0x31e41794ced932a 0x2ee65dc873299df)) (q (w 0x33c639989c105e9 0x27d639a89f50ae1 0x1e6a679c6ef096d 0x136c2b84cf598f2) (w 0x2e4267cc17d19ef 0xc2c65f4cfb88f6 0x35c0ac8746997f 0x155425f84c1091e)))))) (q (q (q (q (q (w 0xbcc37685d099fb 0x222c443881d10c2 0x31fc2e848878e0a 0x12dc37786eb05e6) (w 0x2f426b83db110e 0x56c06b48878e0a 0x340644084b899ff 0x25ee0e981cf12f5)) (q (w 0x3b436188650f7d 0x2fc23dfc17b055e 0x265438e4bf1921e 0x34162f58bba9a07) (w 0x3ba683c17d0741 0x26543904d0982c2 0x343622486e09a17 0x2a240eb86ed0b99))) (q (q (w 0x11d42ac80649a1f 0x12ca688c6df0e92 0x5743a24d13985a 0x345635187090e86) (w 0x345e2aa87530e85 0x298e5968d1514c5 0x16845458c5d16ad 0x31760c38064965b)) (q (w 0x346634e85a70bbd 0x346e34e85a716ad 0x1ca262ec19318b9 0x28aa68ec52b0cd6) (w 0x1c245124d1f8c0a 0x9ac2e64a258e9a 0xdac3a24d2184de 0x1c444174d238d56)))) (q (q (q (w 0x348e3848d22905f 0x30a2692c6890b99 0x11542b64c298b2e 0x34a629c85709a4f) (w 0xc4a695c6eb0b6d 0x1c2c6064d2d864e 0x9426f80ee981b 0x34c632d84229a5f)) (q (w 0x52c5394d338cd6 0x34d61848a6a8297 0x121c271851b18f9 0x32dc3758b8498fb) (w 0xf6c37f84d30a7a 0x25dc4598ab0970b 0x24041c78b549563 0x1bf4344871b18ea))) (q (q (w 0x32de01a80f6871f 0x1c7269bc1f30605 0xc945448d3994d2 0x1a742f34d3b85b2) (w 0x15443a34d3d8b4e 0x217411a877e9a7f 0x177c20385e6846b 0x350e0a980d89a83)) (q (w 0x35160be830d1a5d 0x1c4c4ae853d1295 0x1ac3bf4d478e1a 0xcfc188839d04d2) (w 0x1dac3b688970a9a 0x352e06783009a93 0x35362ca85eb0b99 0x353e16c834f05ed))))) (q (q (q (q (w 0x32d63448cb51a99 0x1a24480898d1a99 0x354e4ca8a1e9aa3 0x1923e0c7c101cd) (w 0x35426a5cb0f1a96 0x353a6a8c7190dfa 0x1bfc05e834f19a6 0x355e4ca8c329aab)) (q (w 0x2d6a6acc9771895 0x19146a84d5b8dfa 0x337666e85709aa3 0x35762ca85eb0b71) (w 0x2f8c3cd85410e69 0x19146ae4d5f8e02 0x358e1ae83aa9ac3 0x92a6b2c88114a5))) (q (q (w 0x29c0044d67850e 0x35ae32888629ad3 0x32d26b6ccaf14a5 0x31ac6b04cb58dfe) (w 0x26fa6b8c6451adf 0x14f465a8689039a 0x17824dfc47d0e06 0x10f41eb4cb58d06)) (q (w 0x15c46ac88a29ae7 0xcbc50f4d7589aa 0x23ae13a88ea9aef 0x35d406f8d6d0935) (w 0xd3c51a40df88fa 0x1bfc29e80de9aeb 0x34163228d0481bf 0x1cca66ec17719b9)))) (q (q (q (w 0x35e637e83470d26 0x1fa42ea81ab03c1 0x1dfc31f868f0c52 0x165437e898d13d6) (w 0x17ac3448ca083c3 0x35ee4ec87189943 0x35326bec6450d76 0x238c17f898d039a)) (q (w 0x17ac68286bb066e 0x341637e86890c8a 0x10326a1c09b1a85 0x1c6a6a6c4490026) (w 0x7bc1814d7f8c9a 0x37e26a80de9b03 0x12da45ec8bd0d75 0xde417f4c2d985a))) (q (q (w 0x240c38f4d8383d6 0x27f2481c1710ae6 0x144c2864d8598d6 0x21e445a8aae9b0f) (w 0x240a6c4c721120e 0x22e26c5c4df08aa 0x124c37c4d8d90ce 0x1ab431587249b1f)) (q (w 0x1d1c3a1828f1b23 0x36560ae84c89b27 0x365e181815905fd 0x2b426ccc3bb0b75) (w 0x15ca568c5ed0b2a 0x13226cdc45702fe 0x2b526cec48f01a6 0x354c4894ad5800e))))))))) (q (q (q (q (q (q (q (q (w 0x16a40f485de9b3f 0x5c44ee8aa89b43 0x17c43448b8493bb 0x215642a8498970b) (w 0x1926d1c0950011 0x2dea6d2cb0f1696 0x39a6d3c8c1122a 0x197c3924da98162)) (q (w 0x185630a8a669b57 0x14e46434a67879e 0x101c2614c878a7a 0x1c4c6a144078992) (w 0x36be1ae82fe9b5b 0xb41f38d9d0011 0xc741af824a9b63 0x359c18e4db38636))) (q (q (w 0x45c00384211152 0x359e6d483029153 0xd7c18e81b10495 0x16542f685b89b53) (w 0x2524243894a9b6b 0x271e18689c69b6f 0x3da443c5f5110d 0x75c4434db981b6)) (q (w 0x36ee54780e8910f 0x329269dc3391a75 0x1c92652c0bd09aa 0x1fdc1094dbd8cc6) (w 0xeec65585ba9b7f 0x133c23e85950bda 0x1744672849c9b83 0x11f41ed84cf0776)))) (q (q (q (w 0x14042b24ce58b2a 0x371640e86f09b87 0x6c67a4dc795a6 0xab4109401b803e) (w 0x199468f4cf58be6 0x346e3058d1a9a3f 0x2aea6cec7131b39 0x17c5164abb8e26)) (q (w 0x98e3338262945b 0x345a2b1c5a10ac5 0x1c346c14d178e16 0x353e3808d4e9b07) (w 0x221a4fec5ed13f9 0xcc446848878616 0x1e9616e87a491a3 0x2f82574c2df15d1))) (q (q (w 0xc3460c4be1861a 0x2cb63038b2c9833 0x2272564c5eb1591 0x5d43cc489d8cde) (w 0xe60fe80388f33 0x27726e4c4cd19c1 0x1c1468749dd89ba 0x331e3838cc69a1f)) (q (w 0x34ea6c2c5ed1b09 0x17f45074d3b860e 0x372e2668b20941f 0x36c2688c7531a21) (w 0xc2c6034db18e26 0x302e1858c0a980f 0x1efa64ac6eb1929 0x18416b47bf88b6))))) (q (q (q (q (w 0x107c34042d385a6 0x1a2422f42d78cf6 0xf7c213878310d2 0x15b403a877f1092) (w 0x9e452981430ae2 0x242c45383ed146a 0x12cc48388790932 0x220423e86ff0a7a)) (q (w 0x24044e88c69099a 0xcbc64c43ed8e3a 0x1a0600f87be8cf7 0x309a3dfc4cd137d) (w 0x44c28649bf8e02 0x309e317831e94a7 0x90c32e869d0c69 0x2f1e0e68bc69933))) (q (q (w 0x86a6e6c87f0939 0x29445444dcf8bf6 0x374e19b87469ba3 0x108a6eacab9156d) (w 0x2bba6ebc6670cb2 0x3126ecc47d099e 0x2c926edc79f0f6a 0x1a0c4eb4b25891e)) (q (w 0x377632d872493af 0x1c9468e85171a61 0x378631783189bbf 0x226f1c1130635) (w 0x265438c4de5837a 0x194c1dd8d889bcf 0xd7c12383189bd3 0x5ec00f80ec848f)))) (q (q (q (w 0x1cd413c87309bd7 0x37be3298a109bdb 0x283a6f8c1130265 0x148c3934a0f8776) (w 0x2e4e3448b929be7 0x23526fac35f062d 0xab434b48d5869e 0x1a5e02e88df0426)) (q (w 0x25744a6875312b1 0x1c9422087269bef 0x37ee32285be9bf3 0x24bc49985eb1261) (w 0x17bc2fc8954925f 0x253c2f989509263 0x108a497c92f1262 0xfa2330c6610cea))) (q (q (w 0x256a202c4050bbe 0x19d64a989590c8a 0xbba498c0b31751 0xbfa499c6ed0dca) (w 0x2546388894f83e6 0x1be42f383e30925 0x22cc55749558c56 0x1ba41764dfd92ee)) (q (w 0xf146fd42ed85ea 0x21f43fa42f58bf2 0x2e4e5c98d5c9bff 0xcbc66c8997143d) (w 0x380e1978a789c03 0xbca702c8211029 0xc2703c2dd016a 0x325c53540f581ea)))))) (q (q (q (q (q (w 0x3826155839c94d7 0x132267ec70b19f9 0xbe42f34e0b8162 0x235616c88d49c1b) (w 0x341a707c1d705d9 0x2d742f34e11853e 0x2a9e3898aa696bb 0x12e2709c32f18dd)) (q (w 0x6d40fb4e158162 0x38662cc87ac9c2f 0x126470dca4f0e31 0x337270ec3bb0c8a) (w 0x2270fc47d0a7a 0x9a245c1c10916 0x6441d44e218f1a 0xbfc6d682fc9c47))) (q (q (w 0x2d6e0eb8b5a9b5b 0x271a6d4cda90635 0xab41cc4e258662 0x114e22986c29c4f) (w 0x38a6153864d18e9 0x2f7a715c9b90d75 0x344d34bdf88b6 0x38be1db84989c5b)) (q (w 0x312439c87310d1 0x14a44ad4e318f66 0x254a719c9491256 0x255c4a589471516) (w 0x38de26e89469c6b 0x147c2888dbd0845 0x17e42dc4e398e4e 0x38f637286491c77)))) (q (q (q (w 0x2582529c48d14a5 0x169c64c4e3f89ca 0x390628084229933 0x182c1f189b31622) (w 0x2241114e439a36 0x386c5c840838106 0x39162d480088447 0x139c62883e30bc6)) (q (w 0x24ea723c1ef0c1e 0x168437c4e499c72 0x38fe2438e3e9c97 0x12fa726c53513bd) (w 0x1a8c2ef4cff99fe 0x2ce05987949c9f 0xbf23cac2a71a0d 0x2c4728c1cd066e))) (q (q (w 0x157435380649ca7 0x395658487470e8a 0x395e33584670db1 0x3966351860b0db1) (w 0x108a4f3c1f313cd 0x1a8c68b4b2b9656 0xb3c2398b1a9cb7 0x397e2d286f89cbb)) (q (w 0x15b2730c6710e45 0x121c37c4e6388be 0x398628f8e609ccb 0x399e27183d11991) (w 0x1c9a734c48f0df1 0x1c0c4ab4e6b8e9a 0x51c1ad4e6d9296 0x29605280089cdf))))) (q (q (q (q (w 0x1d0a738c6a90845 0x25bc5844e738e9e 0x39d669f842292df 0x32d273bcb510011) (w 0x157c3a54cb587b2 0x39ee01580649cf3 0x339a73ec9e10741 0x21143c84e7f8c3e)) (q (w 0x1945848b4a908b 0x3a060f985e29697 0x1b6a741c5190845 0x8dc4f54e858112) (w 0x3c11a876d0462 0x1db411a4231885a 0xc4407e810101f6 0x24aa11bc6e90626))) (q (q (w 0x22423b4e8792d2 0x2d5c36c86db144e 0x3a262d086051a3e 0x24ea745c55b0e85) (w 0x62c032489d913a 0x253c0044e8d8332 0x3a3e2ad874a929f 0x251a748c2cf0dc5)) (q (w 0x32c5144e9393f6 0x3a263328e889453 0x257274ac5a90bcd 0x1c4f34bc39786) (w 0x3a062d48e8093cf 0x2e8274bcd330e51 0x1cc2487cbdd121e 0x16fa5eecded10b6)))) (q (q (q (w 0x2840044e99916e 0x3a761e98d1e9d37 0x34da74fc16b0ae1 0x19b43b24d378e22) (w 0x3a72750c7270e52 0xa641cf4e9d8876 0x3332751c77f1752 0x21343f54ea58a7a)) (q (w 0x5940b9877e909b 0x2ea61558ba89d4f 0x3aa60bb833113bd 0xc1418c828503f1) (w 0xc140da83189d57 0x1d92757ceab1d5b 0x3ac639487270cca 0x2522759c0a91255))) (q (q (w 0x33a45824eb58156 0x35e43478aea99d3 0x39442e84eb78e66 0x263425986eb0e6a) (w 0x6ec74d4e519102 0x39464e88e509d73 0x126a75dc59512a5 0x14f425a4a4b9496)) (q (w 0x3afe198892a9d7b 0xc0a760c3ed1295 0x1c4c0668985035e 0x2a466e892a9d87) (w 0x252429e84cd08fa 0x3b0e2e38ec31296 0x3b162ca85ef18bd 0x3b0e4a280ab1d85))))))) (q (q (q (q (q (q (w 0x3a9c1cd8ba90741 0x3b0c4a64ba9984a 0x3b1e28584929d87 0x3b260668d371d35) (w 0x2c418083371469 0x228444089d1096a 0x5dc266847d0ae2 0x1c444a480a91256)) (q (w 0x2ac764894b0a7a 0x25344a28ec312ae 0x3b2e23984109d87 0x3942766c87d1231) (w 0x274a70ac8811c2a 0x168c31a4e51899a 0x3b4604c86f89d9f 0x25a2765c6171d95))) (q (q (w 0x3b4e39387251bc2 0x2e52761ceb91d85 0x1efc4ac4b9593a2 0x3b5626689488f7f) (w 0x7bc18180c712d9 0x11246454ed78e22 0x1c4c0668a4a9917 0x3b0e761895c9db3)) (q (w 0x374276dc85107f5 0x16ea6e8c98713a2 0x31e41774edd878a 0x178276fc01d0402) (w 0x25ea770c683039a 0x3b8e17782f1017e 0x33625c5cb8b0bc5 0x17d44a34ee5853e)))) (q (q (q (w 0x2514183893c9dcf 0x3b92775c9351dd3 0x3b0c49e4eed9076 0x3bc60de8e9a9ddf) (w 0xe7c14f8ef39276 0x2344bd4ef582ee 0x3bde0e080090426 0x1264240897b0421)) (q (w 0x252477b83f307ee 0x2e8c4a943f3928e 0x252414f877307e6 0x3bcc1f9c977128e) (w 0x274c2b98d9b0a82 0x20d441c87f1114e 0xd142658ef51066 0x3ba4275894702ee))) (q (q (w 0x2a44958eef1d86 0x252c29e89f487ef 0xd14495817707ee 0xfde05484cb1dde) (w 0x24d277ac3311335 0xe621fbc94507ee 0xe7a77bc29f065a 0x253277cc2ab02e6)) (q (w 0x15ca1fbc0ab07ee 0x1a0c5ae4efb80e6 0x73452887330a6a 0x3bf638782ed05e2) (w 0x294439b8b3705dd 0x3bf259bc5350dee 0xf8c59a8efd8162 0x3b7277fc9d1130e))))) (q (q (q (q (w 0xf6463c85d1131e 0x2c406184c10f62 0x12ac5448e0f05ba 0x263e2ca85ef03ae) (w 0x24ea780c97b0425 0x3c1677b8f038392 0x30c3478427146d 0x1bbc16e89b50932)) (q (w 0x261c1a28a891c1e 0x28de41989771062 0x3bfc4a38d9b07e5 0xa7c1968a3712ae) (w 0x1fc44198831068a 0x15cc694894b106a 0x274c2a0853502ee 0x3c0c41c88a71292))) (q (q (w 0x3bbc1a28f0501ba 0x3acc7618ee907ee 0xaac00b879c87e7 0x218c63c879f007a) (w 0x1a3c3d887b50f6e 0xb743998d790186 0x383c29c85410ad2 0x2e344ab8dd11512)) (q (w 0x252c1f984d9128e 0x27444c3883701ba 0x25240bb8f051062 0x3b0c7748eef068a) (w 0x14f472840179d66 0x20e44538017007b 0x3bbc1a289491e0a 0x5e7598ec31dd2)))) (q (q (q (w 0xfce1a2817713e9 0x20645d188611805 0x17bc2ca898f102a 0xfea2b4c84903ae) (w 0xeec40a88511dbe 0x14b23cec5fb1746 0x182c25f8b11091a 0x1c3c3ce894707c6)) (q (w 0x1e6c2b4895707c2 0xfcc29a85411d46 0xa6415689591d42 0x3bdc77c839f1276) (w 0x5dc77a895b023e 0x15a64a58949068a 0x255c77f8ba3128d 0x274c29a8541131e))) (q (q (w 0x20cc41c8987114e 0x25241a285691062 0x3bdc77945699296 0x274439a479d868a) (w 0x3bfc4c789568f6b 0x261c3da85350a82 0x13644a3879d1062 0x252406e894b0ad2)) (q (w 0x3ba41fb8eef068a 0x5c4a98eb31d86 0x14f426683f2802f 0x3acc7778949002e) (w 0xfce1378732802f 0x235200bc0171269 0x75c5ac43f783ae 0x15cc03681248ad3)))))) (q (q (q (q (q (w 0x5e00b89448f3b 0x1ed646a89c10e69 0x2dec61f89cd1a1d 0x46a4c7c6890be6) (w 0x136455e4a3782aa 0x300e671873296b3 0x5a61fc51507a1 0xb744bd40178156)) (q (w 0x28841f18efc9b37 0x3a8e0bb8ef49ba3 0x216c47084510f45 0xe6a228cb630d2a) (w 0xc72761c1770662 0x349a51bc319146e 0x344a693c53d09a6 0x134e26985f507b6))) (q (q (w 0x263a00bc0171299 0x29aa4c7c307068a 0x29ae18382ad0c8a 0x344e0bb832d0735) (w 0x2af476fc9e10739 0x3ae400b4eef854e 0xe7c03b8572802f 0x150474f4efd82fe)) (q (w 0x192422a88f69d3f 0xcbc1f648f78bee 0x3c164ad893b1296 0x1262783c1c31275) (w 0x331645a8879198a 0xf546644f09920e 0x3c2e329899e87ab 0x20c2786c1d719e9)))) (q (q (q (w 0x326c060853f1a02 0x5e00b895c8a7f 0x15ca64dc5390e69 0x19dc3944d019156) (w 0x8f412c4f0f8a56 0x202640488249e23 0x1282412c54119c5 0x6541594f13877e)) (q (w 0xace599852c832b 0xaca6f8c5171be1 0x3c5639382b39bf2 0x41e23f8481020d) (w 0x3a765f78e9d1a3d 0x26a278bceb714a1 0x27240624f198902 0x1f5e26d87d70006))) (q (q (w 0x209639988250e69 0xa43c7c78f10e1 0x1cc5ed83f508be 0x136c250857301de) (w 0x3c7633887289e37 0x398a78fc6830db9 0x398e3d18aeb10e2 0x3222790c0171241)) (q (w 0x3064007842d053e 0x12841d0839b184a 0x1f344bb88350252 0x309618687bb0f7a) (w 0x1aca529c51714a5 0x3adc4ab4c898512 0x1ccc34186dd0c0a 0x22e443e84a09e47))))) (q (q (q (q (w 0x3c9e3058b569e4b 0xa7c794cb691275 0x3c840be830d073e 0x222434887829e57) (w 0x1a4622f886b10d2 0x34a435a8bdb007e 0x1ef46a2883312ee 0x15cc74f883113a2)) (q (w 0x3cac41a84db02fa 0x3312435cf21061a 0x290a214c4270852 0x255c38783e3034e) (w 0x3c9e7938956834f 0x2bac394861f12d1 0x3cae49d866d13ea 0x3cac7818f1312a5))) (q (q (w 0xaac790817d09b6 0x25dc1cf829f0532 0x21ac45588a31076 0x24d4790817d061a) (w 0x3cae0e3895290d7 0x25b274bca531d2d 0x21ae4358f2d8146 0x3cbe3938dbd12d1)) (q (w 0x27442b9845b1049 0x229c4b28d291062 0xe7c26d817d1072 0x24d2798c2a702fa) (w 0x3cd60518f3392da 0x3cbc49d8f31061a 0x3c84435876512b2 0x3cbe1fa869090d7)))) (q (q (q (w 0xa4c5d28f2312a5 0x3cc60e189349e47 0x19b435a86911e46 0x274c694839f1276) (w 0x15cc2248efd1d3e 0x1e7a791c4db02fa 0x290c3e389571af2 0x494058808f0216)) (q (w 0x140c3c287d301d2 0x2f6c296894710fe 0x3c8c212844b0856 0x15cc77e85351296) (w 0x34a44e9803d1d3e 0x24ac5d5817d09b6 0x18942dc8952807b 0x3adc61781c90c42))) (q (q (w 0x112e29c87330d6a 0xefc310c1c912a5 0x9bc0ca820d0896 0x295c4fa87330a82) (w 0x25dc45980ef0942 0xf445588a30f0a 0x5f426d839f1d42 0x1ad449d886b1e42)) (q (w 0x1cc5ed8f2e807b 0x3bc6948e9f0ae6 0x25dc3de88a70942 0xf441988351072) (w 0x1ad4790817d09b6 0x21a414c8782807b 0x2f6c1fa845f1e36 0x3a7c2b98efd001a)))))))) (q (q (q (q (q (q (q (w 0x229c1cf80ef0942 0x246441d878512ee 0x1ad401e891b1226 0xf6790817d09b6) (w 0xe7c106c2ad1e61 0x1cc671444b82fa 0x3a7c2b989650e66 0x1ef445380ef1a52)) (q (w 0x136c22588351072 0x256449d8f2102fa 0xab4716444b807a 0x128474f8efd16b2) (w 0x229c1cf8ccb01de 0x246441d878512ee 0x2564225891b1226 0x3c840be84db007a))) (q (q (w 0xfd44128690807b 0x3a7c2b9842d0076 0x4a425080ef1a52 0x1f344bb87bd114e) (w 0x20cc41a883913a2 0xf41968d131062 0x24ac790817d09b6 0x10a4501403d90d6)) (q (w 0xf9c1f58691008a 0x3a7c2b985351b3a 0xa9c1968d2913a6 0x3adc4fa444b854a) (w 0x25dc09484a1085a 0x112c45588a30fa6 0x3ada225c32d054a 0x12844e9842d0076)))) (q (q (q (w 0x1f344bb88a70252 0x112c1ce88331072 0x1ea43b5444b865a 0x10412886ef0f36) (w 0x126c74f8297054a 0x25dc453839d0252 0x246448b883b0fa6 0x1654225891b1226)) (q (w 0x2aec0e681ef12ae 0xcb44a98e1f1296 0x25b449d808d038e 0xc3449e89350386) (w 0x21ac495803d0612 0xf6790817d09b6 0x492225cba50c41 0x1e143e98a6d0092))) (q (q (w 0x21c43c8845f1a02 0x1e72348c7a30f06 0x1eec3de87cd114a 0x24d4225869117d2) (w 0x37e43b286b50386 0x25a4296892b084a 0xc6c75080f90a0a 0x136c4a1893b1686)) (q (w 0xd1c1a4833f066e 0x112e790817d007a 0xcb41d089ff024d 0x34cc09887288d23) (w 0x24ac76981130eca 0xc6c07c817d0d22 0x1e4604b896c8263 0x1e4449a829f0261))))) (q (q (q (q (w 0xcfc19b89430636 0x4c62258f21007a 0xc6a225c00b199d 0x250c49a87918f22) (w 0xcdc19f8131061a 0x301a01ecf21007a 0x2b041cf413198f2 0x3ba3cec2b108b6)) (q (w 0x20e43de88a71df6 0x2da44964825906a 0x11544ee486b9246 0xf601e894c9247) (w 0x3aa496cdbb073d 0x27fe58289dd972e 0x4c2501c52b1e39 0x1fb43f78987183e))) (q (q (w 0x2dcc77a895a94af 0xcbc4d04ac182fa 0x24845608b9792b6 0x33e2560c017007a) (w 0x35f4485872f114e 0x30be32285f90e32 0x10a6328842915f5 0xeec665cf090e31)) (q (w 0x27ac22f863f19f3 0x21c469485730852 0x1ecc3eb44298f46 0x2ea46758a6d156a) (w 0x20cc3dd88a310f2 0xcc438e8d03120e 0xd241a28b7312b6 0x24d40be84db068e)))) (q (q (q (w 0x1f5e4f2871c8f67 0x5f414f895b065e 0x2b0449087b3126a 0x24823d9c017007a) (w 0x1eea4f2cf07172e 0x184c4a94ab58f9a 0xc04069896c9583 0x3c14680cd47172f)) (q (w 0x256c19789df127a 0x93c49084db02fa 0x279419b83451e0e 0x1ece00b803d0f66) (w 0xc344f2cf311275 0x2b043704d7d9e42 0xa5c15284490852 0xe742b986830526))) (q (q (w 0x274441d88a70e66 0x2564480890d1216 0x27d433d871d0a82 0xc344ad8935065e) (w 0x35f479084db02fa 0x34044a544298ec6 0x24f449a80df13be 0x248426d830d12b6)) (q (w 0xcdc1a283910716 0xf400b87b30852 0x123c06984c2802f 0x37e4de8a50807b) (w 0x9be135826f19e1 0x21ac0e181bb1249 0x5a214c32f0662 0x5e3958389092a)))))) (q (q (q (q (q (w 0x24aa3b1c60d12ad 0xc3449047b396ce 0x249616c894290d7 0x1cca4dec0171299) (w 0x261c4e888d5178e 0x2f1e0bc879a9583 0x42a678cef31241 0x2b12680c4fd0902)) (q (w 0x17bc2dc4ac58e22 0x19245c94d7d8b2a 0xc6404b896a9b77 0x38b648f8e1f8636) (w 0x250c74d81b10631 0x38b619f83371c5a 0x3a7e326868918e9 0x339259ec4211679))) (q (q (w 0x133c7174ce58bda 0x22717c47d1676 0x1cca75bc6f90132 0x22044e88b05196a) (w 0xe545dd4cb59202 0xcc438e4395871e 0x3bf61978d7e9df7 0xe562f586450729)) (q (w 0x2654782cefb1d65 0x2d12784cb7b1226 0x16546cc4f1b89d2 0x3c1448388b512a6) (w 0xc0c1ec8a989e3b 0x2a6638980cd168a 0x3822790c5950b71 0x194459d4e0982e6)))) (q (q (q (w 0x3acc1988f211c12 0x251c2788a991296 0x35e429a868f126a 0x20ec45a87350e66) (w 0x2434483898d13a2 0x3c142ca89bd1202 0x24d254cc9531e3a 0x2a664a98a990bde)) (q (w 0x3acc1988e091c5d 0x1a3c49a8f1b1296 0x1cd43998d790a6a 0x241c4e8883b10f2) (w 0x24844de8901121a 0x171c1f583e71c5a 0x1f52717c9211e0a 0x102432b8045076a))) (q (q (w 0x3c6e4a583e91676 0x3c6c25584e11db1 0x1e8c446887108c6 0xa7c1ce813b1d4e) (w 0x251c23784f10ace 0x1cd429a89bd12b2 0x1a3c75983311c12 0x20ec43c87331af2)) (q (w 0x2434483890b13a2 0x72449d85c71202 0x3c144ac89470c22 0x2a647848e2f126a) (w 0x24d254cce2d1242 0x3ae454c4e098bea 0x8145684a999242 0x132c274894b07b6))))) (q (q (q (q (w 0x252c5fa8b44840b 0x274442b82051b82 0x16ec45888b9131a 0x26f44a985950776) (w 0x38242e383eb07ce 0x24847168a07126a 0x2b4675c8920840b 0xa941ce4205840a)) (q (w 0xbfc379863497eb 0x1b7c13f828104fa 0x26ac2118d330d42 0x161c2c7851f0a22) (w 0x26e42dc427d8eb2 0x14d439a89131166 0x25643ac846f04fa 0x254c2ca85ef1b76))) (q (q (w 0x24ec49a829f09e2 0x3ae44a38a071de2 0x5cc5fa427d92b6 0x81413e46a1865a) (w 0x248471689bd1532 0x19146358dfa840b 0x194c74c427d8776 0x2c542f349b99aee)) (q (w 0x3a6c55581f310ea 0x16ec2c984cf0e22 0xf9423e84cf1956 0x17ec1dd83eb1296) (w 0x255c49a89531d92 0x3b5c4ab4a99940e 0x23aa54cca99162b 0x1ccc12c85430a8a)))) (q (q (q (w 0x202c022803b0e6a 0x194c14f8def13a2 0x3bec49d8901121a 0x3a6c49581bd0662) (w 0x24d4054894b12a6 0x255a475ce2d1242 0x8144758bf59d92 0x142c18e48eb9242)) (q (w 0xc4a655c6f9146e 0x484020876d05c2 0x202c1ce825f1d4e 0x3706196883b104e) (w 0x37ee2c485111b1d 0x14d46e0891b0e69 0x10144ac86491bf6 0x99c14785e71846))) (q (q (w 0x6c465589430706 0x7cc2d480cb01e2 0x24ac4a781a91a6e 0xe2405480a11d36) (w 0x24ec27887110e56 0x3bc449d829f1de2 0x24d44a9894712b6 0x2a644de849512ae)) (q (w 0x248410288eb17ea 0x2c544908a071c5a 0x1712102c921040a 0x1d6430986651526) (w 0x107c23482828707 0x1d64332838307a6 0x17b42f8895312b2 0xe0e4ab83eb0bd2))))))) (q (q (q (q (q (q (w 0x3baa1e9c2a71975 0x81610284058712 0x194c48388b513f9 0x2b4410248eb9aee) (w 0x2a4e695849e840b 0x24ea5afc70f16bd 0x70c13e8d2b865e 0x1134671427d8bee)) (q (w 0x1b0c080814108b2 0x27444328d2d0e6a 0x2ee44188837103e 0x37ee69987249b83) (w 0x1b82717c7270a22 0x9f44a94e998502 0x814186893512b6 0x8141868935038e))) (q (q (w 0xe541c5838e84fb 0x391c5ce438b8bd6 0xe2c4ab871103de 0x24d44de89530cea) (w 0x256c184893d061a 0x9f44a386b501ba 0x71c49a427d840a 0x9f41c7c30d0717)) (q (w 0x2a6c6d1427d840a 0xe5649a83370602 0x391e184893d061a 0x782764c6531e41) (w 0x4a409380450282 0x1f4c41d816f0d42 0x24044e88d79121a 0x3cb449541e19aee)))) (q (q (q (w 0x3b242e481e10d43 0x391c39987350b86 0x21e418689350612 0x24044e88907116a) (w 0x786102895b1aee 0x7843898ce11295 0x256c49d8309127a 0x1c4c5cb41e1840a)) (q (w 0x14d401e896c8b93 0x1c4c2e483370e6a 0x78426584d11296 0x24ec6bb890113a2) (w 0x24d44ad8309127a 0x10a40e18205061a 0x814186893512b6 0x32d20f0c95312ae))) (q (q (w 0x24ec4a58d7709a2 0x2c479981c31576 0x7bc17f8303066e 0x254c0f087110c1a) (w 0xc2449e830d126a 0x81413e895912b6 0x8141868935038e 0xc0c04a896c83c3)) (q (w 0x10a63ac8e2e84fb 0x17ac5c94b9792b2 0xa9c4a98649196b 0x24d40e1893b038e) (w 0x7bc13e4d79861a 0x35e44ab871104fb 0x24d4184893d12b2 0x1aca102c205061a))))) (q (q (q (q (w 0x35e637086e30cb6 0x812717ca2707ad 0x7864de81e10852 0x3bea102c2ad1701) (w 0xcc44e38b81932e 0x38a61978e289c8f 0x384a6ddc5f31b75 0x5bc77a4e138b2a)) (q (w 0x7c0128bf69d93 0x3b5e480871c97ef 0x86276ccc4b0a8d 0x36fc4864ef5804a) (w 0x2fda782c6450e32 0x862784c0e117b6 0x303c56b8f091262 0xd241a383450bf2))) (q (q (w 0x241c45a88790fee 0x243441d83a11832 0xd2632282ad0e36 0x1e6a6eacdd5193d) (w 0x2ffc0b381790262 0x261c41d87f7073e 0x1fac0f28901121a 0x5e4784821900ba)) (q (w 0xe7c60786c302ce 0x1fdc43c88b510ca 0x243448389091076 0xab40f089bd0ace) (w 0x2ee434687190bf2 0x5bc6128c568263 0x191c3248b4c83cb 0x1cd40e784fb156e)))) (q (q (q (w 0x235454b83110626 0x274445988650a66 0x20cc41b8987103e 0xab40f083991062) (w 0x1fc410d47eb85b2 0x30963768c06969b 0xeec64f8ab10fdd 0x3b62558c5f909ba)) (q (w 0x11f426884b30a86 0x301264fc88b10fe 0x24cc2e84c0582ce 0x79626e81e49db3) (w 0x12d278dc7bb01d5 0xb6c0f14f1d9676 0x261c3f48ad305da 0xa9448087e98efe))) (q (q (w 0xd147008d7704de 0x193c4b9426f817a 0x20cc2fe8dc10ee6 0x20c44e887330d0e) (w 0x315c5478baa8ee7 0xc7404b8a369b83 0x9c3c7845c9e47 0x86c36180410856)) (q (w 0x1fc443288db04be 0x20cc41a8837100a 0xcfc2fc864910be 0x2734564478f853e) (w 0x133c555485f96f6 0x21d43768786939b 0x2aae0b38bc68f0f 0x13741dd85f7155d)))))) (q (q (q (q (q (w 0x9bc0b3899e955f 0x18b42d6426f8ca6 0x267e0b7892c8b5b 0x282648989771411) (w 0x2e4a546c7131519 0x254c49a8645055a 0xc6a497c5c7125e 0x25625c9ceab1a86)) (q (w 0x3c0a497c95b125e 0x24d434485f31c52 0x24be4ad892f12b2 0xcdc17f81cd1e09) (w 0x2434388883b0732 0xab4535871b127a 0xcc45b94a6b8bf2 0x255c5358bc7865e))) (q (q (w 0x24bc0f089530cea 0xc0406389c494d7 0xcdc1a2893d0e22 0x3bec77e8b729c53) (w 0x7841cc8833132a 0x24844ab8e29178e 0x24d449782ad14d6 0xd241978b7294d7)) (q (w 0x17e409883499c8e 0x26f42b389530cea 0x2712098c2ad03c2 0xcfc4a18e29991e) (w 0x3aae723892b066e 0x3c0a782cee516e5 0x3c1441989951dfa 0x3c1672381e11d56)))) (q (q (q (w 0x4c23d0c7a101d9 0x24d4535892f1e0a 0x2b44098c95b12b2 0x29ae1538f06925f) (w 0x3bf2782ceb31241 0xcbc540c2a71502 0x20ec53583a09dfb 0x5bc1988efb121a)) (q (w 0xcbc6b88f2a9e5f 0x3cbc562895716e6 0xd1419b81e1127a 0x4c2497c92f0262) (w 0x7844978efd1e0e 0x5e4158839e8263 0x2f4c2e189ea925f 0x4c6098895897a7))) (q (q (w 0xbc2797c16f01d1 0x4c44ad4f3798f2 0xac40b983a08263 0x3cee06a80649e73) (w 0x255a79ec00f0091 0x32ac6dd8f3f8e22 0x27144b581b312a6 0xa9c05089351d36)) (q (w 0x127a4b5cef3023e 0x3ae44b54cab8dd6 0xa1470b496b9242 0x385e3888e80850b) (w 0x3a2a519c70d1465 0x1c2c7474e818e16 0x39863a78e609d17 0x1be201ec7130079))))) (q (q (q (q (w 0xb47654e8f8e1a 0x33963818ce49d97 0x3a925adc6fd16b5 0x17bc2b44ea58dfe) (w 0x243e19f890e8ad3 0x3952786c3071e19 0x1c444a74e558e1a 0x39de3898e76929f)) (q (w 0x1ed2225c0690895 0xd5444a47b5869e 0x390e3878e42912b 0x20922edc70d0bb5) (w 0x1c0c269482582f6 0x336e37e8cda89a7 0x371a29fc7070a7d 0x1c0477f4dc78e0e))) (q (q (w 0x255621089549dff 0x328a771c7071dc5 0x1c444f34f418eb6 0x3a962668ea493cf) (w 0x1ed22b4c7050ad1 0x139472147b58e02 0x3d0e3898e649c87 0x36ea0bfc17f0f39)) (q (w 0x169c4aa479d8546 0x281c3c7895292ab 0x26f42b38a991de6 0xc8c71682051242) (w 0x24d40f0896b1286 0x47c77888e8840b 0xa9c783820491d3 0x23a40f08e2d0732)))) (q (q (q (w 0x2c52474c92112d6 0x20c44e889431782 0x24844b5820511d2 0x2b4449a42059e0a) (w 0x7841cc82ad11d3 0x25e45e4496b9c5a 0x11f424f887b1533 0x1e6c6018547077e)) (q (w 0x3792568c7a3113e 0x252c274870f164a 0x159c29a8ad10a86 0x90451b4ad18e6a) (w 0x2f540508e9b0a22 0xefc23e849e8483 0xeec2704b158a8e 0x11fc2a185c3093e))) (q (q (w 0x255c7168ad0964b 0x594102893d131e 0x248412089530bf2 0x26f435a8131023e) (w 0x27aa778ce2d1796 0x2c943d1889f162a 0xefc3238a92962b 0x1f6e23f87da9527)) (q (w 0x3a9c4468b1513d6 0x74c1094b1582ca 0x21942998a93162a 0x245c3fb89771166) (w 0x3bc448d89131232 0x48c12089530bf2 0x23a41568ef9073e 0x78449e89211276)))))))))) (q (q (q (q (q (w 0x159c35a8e2d0262 0xcb408f8205137a 0x1904788412392d6 0xef463c49178c92) (w 0x1f7c24f84e10fca 0x106423f85430b86 0x1e6c41989771806 0x20c44e8877f111a)) (q (w 0x11411e825a89c3 0x138220bc4170c9e 0x20cc4598805122e 0x274439a805d0ffe) (w 0x1743ff84171062 0x20cc402830f0ace 0x74c4da82ee89c3 0x1382327c2ad0d1a))) (q (q (w 0x138641a87f11812 0x2f9c3efc8a91389 0x11f45918a2b111b 0x251c4a98b8d1296) (w 0x13842f485fd0bf2 0x3ae449e883312ee 0x138612789571242 0x245e0b9803b0251)) (q (w 0x50409e8a5105e1 0x27124b5c9d1130e 0x1c3c2d089b59cd2 0x5944b58126962b) (w 0x26f448b84e11647 0x263c15688330f9a 0x24f409888e90c9e 0x48c4188987040a)))) (q (q (q (w 0x13860f086b51c5a 0x86a48bc5f915a1 0x245c0b9812900d2 0x193c4c78957055a) (w 0x9044a985f903c2 0x26f435a8131023e 0x784270893b1646 0x1fc441987cd130e)) (q (w 0x48c41889d1106a 0x24f447489211c5a 0x27445e54123840a 0x48c1968ef28483) (w 0x307c3b641239242 0x8e44a587fd095e 0x251c3c784f11dfe 0x24844de85670fd6))) (q (q (w 0x20cc4c78957112a 0x293404788d5039e 0xc443138313130e 0x81449e82d9103e) (w 0x274439a85350e66 0x78415683991062 0x38b409189430646 0x13c61e084a089c3)) (q (w 0x194033897b1676 0xa4425789ab02be 0x93c3b982d31c6a 0x25dc0fe82d90d6a) (w 0x2c40e781cd1066 0x1a0c39a8535097a 0x3c0c41889d10e66 0x17e4270429192a6))))) (q (q (q (w 0xe241bf89bd0522 0x22544c789210e56 0x261c526808f11aa 0x3e41888627044a) (w 0xb6440f83130202 0xe6441889d10e66 0x38b419181e1055a 0x81449e81231286)) (q (w 0x2f0a091cf0511d2 0x27845ac420597ea 0xa461918177073a 0x1cac102c2051279) (w 0x248409187010dfa 0x254c61783488247 0x1ad4098895b0dfa 0x3aac091830d055a))) (w 0x1a4c12312b6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224852409729028),(8,1950096022852141061),(11,8264713367052251471937),(13,16624611794784794387357705),(25,13423091849),(28,66498742336049359281422377),(30,999917878961954963),(31,84628386437721898168295441),(46,222654191878160),(60,126940162754778232313184264),(65,1044950023857815697),(66,12819243169),(73,15975249690491451785235),(78,135255098056851),(82,14295515293),(89,9924807708507631837218),(111,1544804497485185075),(121,11275608201),(122,119308287082633),(131,10404346509172259651611),(142,66498963696978244198965388),(145,572019280787808280),(152,9298239946887090839617),(155,1585320401054195735),(157,1720444884563009567),(164,130869688240410236721250326),(165,97318457319579),(191,34155733468816079336177681),(192,19344510362924130330935312),(193,29016581061176261829951504),(196,123706736386205),(202,33851730937318615227285520),(210,1008911880453062808),(211,70125888860401651118424166),(214,15975321748086563586083),(223,15369347218),(240,572022029566877753),(242,314462462345670802419814211609),(258,1143998425978421302),(262,95115339636785),(273,4612172460519162789913),(280,222850063218666273810692571149),(282,119686976898087566174306320),(283,52174612629486409095711725292586401796),(288,15237582626915535536175),(291,129205569806511),(294,71335257271255916770336908),(305,1085493419445952713),(311,11602063203519176969556097957082674483819043946521),(317,128452426897000134244384806),(318,135255433863337),(321,633902075796053851399440351440),(322,100067035119783),(328,2292152471272627305893065981820957),(345,633901772937342083144164532380),(346,122105640140007374858846224),(348,132503030833310),(349,106114751733918),(350,132503030800542),(352,7121285486199130292377),(361,1080969475564863656),(362,8855234388183685071007),(363,1135039063399366828),(374,11437260579666835849238),(378,107599010140682712871411717),(420,76167012617669851732238377),(429,38083487868852574695440400),(448,104466155413667),(449,628950013001579505326182178889),(453,1876008),(455,125898443923481),(458,135252211654696),(488,1053968221517553861),(489,111225344864159682825560109),(490,68916889258322026468835528),(496,3763523139640452431888),(502,4686035998007800537148),(505,14093884494342120677423),(507,93696436957031684236566569),(514,100066832949305),(515,74357535088955371766227094),(519,70126110225840184923570312),(523,408388356340072090387031234929552987013149),(525,222658218901580),(532,16980517089),(536,15495751454661412421644),(549,2804112281281264459785),(552,274854729019146898384798203934),(553,111225344855152481960067089),(578,14647120165776485146642),(581,15369674963),(608,999917878962077846),(611,1144019321196298385),(617,7261949420227588158694346490978342),(632,1531272257522475013),(639,1860038329258098714),(658,139103926198485),(663,1135030266232471708),(664,9298154428528259072029),(665,111225861386506195044180016),(671,1967611635297845671606734394155039),(689,1062976521022054601),(692,13208364209366676987945),(719,14905446649199623692322),(726,1067479570826682530),(737,186923084349525),(740,118210252169385),(749,77077544396103195135762582),(752,1071984270166769830),(754,140200283398314),(778,8707921674610912297129),(784,1417316),(788,15237506060223909740586),(796,1603343596932366437),(800,1603340298196131885),(816,130307497607341),(826,138554573095021),(829,4612194960923569791008),(832,18777536198219978954535994059783323665),(840,19647110820271502831886362),(843,3300681810140649012377741940929723768064163856),(848,1384476),(860,111225861386506744800010320),(864,111225344864155832655675433),(888,1945619916787433522),(945,132506788896870),(948,147891428212812),(949,216056316706820),(950,218255339962372),(951,47189135462065029008588937867175264260),(952,220459195646028),(954,164384102629452),(955,1932081624342659077),(956,1896052827323695109),(957,2892119),(958,3481897),(959,217706389553168),(960,3514653),(961,213858098855952),(962,3547417),(963,103064578969320987835162649),(966,3252489),(968,12752216233),(969,3219725),(970,792315780876008606474164346905),(971,3350797),(972,1062181872851422762905601449992),(973,215507366297616),(974,4685981958111746170921),(975,220455168622608),(976,46527969795707080394128591874676695048),(977,224853215133712),(978,15237393441090730926099),(979,15385025937727857934371),(980,15680173842907210760227),(981,15532599890317534347299),(982,15237451985138181521443),(983,15790854307349468069923),(985,1327132),(986,4685896365526550503462),(987,3350807),(990,3449113),(991,4990067029030210091113275831541845),(992,14056815318527750881288),(993,1711436585461653564),(994,3219739),(996,3350811),(998,3416349),(1000,102816619552941),(1001,3547421),(1002,15827792847988184350732),(1003,4611978785392274309152),(1005,1932095923296051226),(1006,1945606722178138138),(1007,125908779753644),(1008,15680227917992938979370),(1009,15938482335024872701994),(1010,1878065922376876082),(1012,4605242733158889523842514228799812523123720208),(1016,3449129),(1017,1004422576154566802),(1019,3547433),(1020,3186987),(1021,3219755),(1024,3350827),(1026,3416365),(1028,2580781),(1029,3547437),(1030,1896080320886358066),(1031,13208440776058035019846),(1032,14093884494345341984823),(1033,2393542227604802178607948161531912),(1035,3449143),(1038,3547447),(1039,3383611),(1040,3416379),(1042,11843246592867656998929),(1043,3547451),(1045,995382389537726610),(1046,3350847),(1047,1040437629076840592),(1053,3547457),(1054,3187015),(1056,3252549),(1058,2875661),(1060,3252551),(1061,3285319),(1062,2679079),(1065,3449161),(1066,257518127675706450706294145032),(1067,3514697),(1068,279806488991789448598548226052),(1069,33854018603831622046941230),(1070,217710416576588),(1071,38387564200851427451019326),(1072,3481959),(1073,224307486343244),(1074,3481969),(1075,3514711),(1077,83567246254121),(1079,3318097),(1081,3006801),(1083,217903139613452532104625856534),(1084,3449173),(1086,3514709),(1088,3383639),(1090,135255434084515),(1091,3800421132487614603289),(1092,216061149134924),(1094,1139541013222088876),(1095,3252585),(1096,13208332683067693391913),(1097,12617996332616766644249),(1098,38387563989156953713926185),(1102,132507057733676),(1107,3514721),(1108,120409074008211),(1110,72845197015620544632070284),(1111,135255702675666),(1113,3416421),(1114,3449189),(1115,3121509),(1118,13245271212161739063344),(1120,3449191),(1121,8191327264458147430550),(1125,192967377928208),(1127,77077913394053208400593041),(1128,10478313637151122890778),(1129,186922882998291),(1130,11437553315291949621286),(1133,90673421238057828771667985),(1134,217897094172657182921040535560),(1140,327704),(1141,37782732347146642385281069),(1144,31133566493744192247332914),(1145,8818030112624548962345),(1146,15237384431143770964003),(1147,111225344823623436009480237),(1148,3023145),(1149,10957874945921974403120),(1150,111225344855152482161369129),(1151,3763460089245669244944),(1153,309517654397539374763851620377),(1154,93998336303003415255498774),(1159,38386973832963681618952221),(1160,1531272257522442245),(1166,314463368523486144181328592904),(1169,34155881083312061513179161),(1170,12482699315),(1171,38387564200851425303306281),(1172,1008892082800304153),(1174,217897094246444159215878742038),(1175,96718234826099056733003793),(1176,2576118579079145463128063090114576),(1177,11437427216151650689062),(1179,16624242828369326241873924),(1180,89464347826474012186451973),(1183,146090526637718666236546646020),(1184,7896044164967907401751),(1191,127006345191570),(1192,127006345191587),(1194,609138136854229424748105089170),(1199,96722920844089807614705719),(1200,8449599696438547857609),(1201,12986944727089064632352),(1202,12987016787981637361696),(1203,6937351636592926365221033232228383),(1204,139103926198429),(1205,1022576860198207726905341501467),(1206,1384594),(1207,5192928280801425499390009832562857),(1208,1135036313546424476),(1209,3911115109376611991556),(1210,139103926231261),(1211,3416405),(1212,3481957),(1213,16624242828372074685399044),(1214,703167775667238447381385289744),(1215,97020134199069293020495880),(1216,128658297356515),(1217,125355869667475),(1218,9076834012795984167062),(1219,3383607),(1220,11474167581911739138080),(1221,2576083919175749546769181778845718),(1222,3383655),(1223,4685981958109330333737),(1224,4058770141607484645417),(1225,77380144799411771899379857),(1226,3416445),(1227,3121473),(1228,21542969404),(1229,4611978786492054437920),(1230,2924865),(1231,217897094246444159215677415446),(1232,37782510824075526029115417),(1233,8191210140627843072027),(1234,487303957775044286251988678992109318160400),(1235,21762362033678585266511876),(1236,1860051523867394098),(1238,3121467),(1239,4612217497064990801970),(1240,96716463925155532466528281),(1241,9076798002144061595846),(1242,135255299997911),(1243,886400735498763035597200613417),(1244,4612154448318535573549),(1245,3449175),(1246,1008876143438897217),(1247,7748194939520982107760326575636496),(1248,3137847),(1249,9076798002144061595798),(1250,1876114),(1251,96718234826097956214775833),(1252,12987079838376420630560),(1253,100065961246871),(1254,1531279404482338889),(1255,96717644530288697490612249),(1256,3383679),(1257,12986944728738331893789),(1258,3137905),(1259,74357461319993474833236079),(1260,3121521),(1261,9076770979996407218326),(1262,12654862782119964491784),(1263,4612122919274195419168),(1264,2892097),(1265,1445708813008830496),(1266,360488),(1267,1040449173949014168),(1268,192971404951628),(1269,3911115109377417396240),(1270,7464206541237527728241128952430622),(1271,14093884494344268242999),(1272,38388006990267039651184700),(1273,2548009),(1274,38387748641266718558634016),(1275,77380144857964063808299177),(1276,119310501748822),(1277,119310501748832),(1278,13134568225872584286281),(1279,2393542236975084175347634990661640),(1280,140754468774061),(1281,139103590523037),(1282,2629933),(1283,1876121),(1284,1724926491743518745),(1285,140754468872365),(1286,3023205),(1287,34155881083312061513310249),(1288,4612172440175714344972),(1289,812119194395164532798566768648),(1290,84628386370167903757770777),(1291,2924885),(1292,106115691405456),(1293,140750441808031),(1294,12986944725439259844633),(1295,1711436584656011309),(1296,8523368657784919367830),(1297,2679063),(1298,1148557009375518910),(1299,140754468577477),(1300,140200014766233),(1301,1062977070912282820),(1302,12550676639),(1303,8892375574860164022408),(1304,1107991623756079254),(1305,140200283398294),(1306,1720444883154165822),(1307,981887534513750162),(1308,1153061707440644286),(1309,1148557008301646014),(1310,140200551866512),(1311,140200484724886),(1312,1585389670891192352),(1313,8523395679382683590806),(1314,118210252169366),(1315,186923084324932),(1316,8707908163813708046537),(1317,841873583843292151079768883285),(1318,11437553315291949621270),(1319,3121493),(1320,1720444882952634419),(1321,9335052420825262547101),(1322,139653010940059),(1323,4382500706571392080723139468568359948137996304),(1324,70126220906306276448059542),(1325,1144046262788399291),(1326,128107467563177),(1327,111225344855152483302383633),(1328,131403519107230),(1329,77380661380308376332140718),(1330,132504104607902),(1331,8707921674611717644457),(1332,3121463),(1333,92916316381233),(1334,84628054252205136379322373),(1335,9076811514592278274246),(1336,9076883580983483097286),(1337,97318457319582),(1338,14832353435),(1339,106115422937242),(1340,37782916652444047859122208),(1341,2535568624823793917763891337961497),(1342,89464311009555305910837273),(1343,32644797613768524266078249),(1344,37783101119885884734767149),(1345,37782916652443498103365680),(1346,38388006945223344514359351),(1347,37783101119884235198881837),(1348,93695551328666912121307177),(1349,1040457422434017446),(1350,118209782268057),(1351,2629913),(1352,334876234220681145294091235755179678892057),(1353,107606942240636058320150605),(1354,3514649),(1355,93696104717478324525719593),(1356,128462867983860224796344405),(1357,1107989974220087459),(1358,77380144848943669944123561),(1359,990878239079800859),(1360,84628054328774576985866265),(1361,84627943648310134728556569),(1362,693275741587213894793495289881),(1363,118210252169369),(1364,1531279405153427529),(1365,1765446791144415257),(1366,12987512183940648140832),(1367,881516070835308604157183205401),(1368,34155881029262268378193945),(1369,13134590744420611301421),(1370,2335001),(1371,13134590746619500208201),(1372,2924841),(1373,118209782268051),(1374,12987016787981637328928),(1375,257511175503576328013254754312),(1376,562187348620351752458918840267265846738999),(1377,257511175429789351718416547848),(1378,127006345191593),(1379,185270796533776),(1380,108203546837467422882717769),(1381,12987016787980630360089),(1382,14056905430107817787460),(1383,106114751766686),(1385,93694961032856553415655449),(1386,9076761955202013356184),(1387,37783101313563759798091824),(1388,4612082381929344098333),(1389,4612172455571360464956),(1390,9076766473646993752159),(1391,16624427273292065200537604),(1392,215421214094099937019488895001),(1393,3800475185030400983044),(1394,32644834507279763577151561),(1395,4612172464368527048755),(1396,15237474508084322025507),(1397,38387305919409498479771664),(1398,22885146684),(1399,562998337637859388),(1400,1139532766214004890),(1401,16980344941),(1402,1785012995462407642489164067422216),(1403,8560194570494699421849),(1404,84628054391824972708519944),(1405,28186746988),(1406,1085478022457639057),(1407,131403183644834),(1408,633902075796053850299727372496),(1409,111225344855152483302449200),(1410,103367511405016791560798230),(1411,767561209928672056132652630020),(1412,140200551833744),(1413,1153061707239112887),(1414,93698798140271469724581929),(1415,106115691372688),(1416,8560284664479895593158),(1417,9076793500193768792262),(1418,15504023767),(1419,9298154425228448768153),(1420,131407546106060),(1421,77380144830936419401334960),(1422,1107989974220136617),(1423,4612172455571494707260),(1424,186922883014741),(1427,12550750271),(1428,74357461301979627019452617),(1429,633902378027427675967910707373),(1430,69823915659915026832359586),(1431,1153027619291398207),(1432,9445818464105129156753),(1433,121510733267131),(1434,8523395679932774949014),(1435,4259864323932777642917659065996000869873025079),(1436,107598382910851810973098057),(1437,38387305910397901178519568),(1438,8670825501387631329426),(1439,9445818464106203160752),(1440,9408924974309784903863),(1441,129205368479917),(1442,8191327264457341984921),(1443,9408947493957189427390),(1444,9445881518899032973502),(1445,1148536114761810064),(1446,15532626915214236131336),(1447,77380661380305079072645321),(1448,1108003718585311379),(1449,1148548761762881719),(1450,1860056473012125758),(1451,8781695141208057897161),(1453,108203546837467422882455593),(1454,609138438938069845619039060134),(1455,71939646596774211337511113),(1456,279803768465896887926265290777),(1457,34156065550755547924774942),(1458,13134590742770135670829),(1459,1327261),(1460,1417373),(1461,94902964506261946789896227),(1462,107606942218118060183322709),(1463,229254080667730),(1464,5679292583093809250455823604457476),(1465,360476),(1466,89464679944436779632107545),(1467,170979964395602),(1468,170979897286681),(1469,1720444884228038718),(1470,61147063951932887628704169165414842398),(1471,1445725306958438462),(1472,176480005398557),(1473,74357719596934553157288008),(1474,4685981958111478079561),(1475,100067236446375),(1476,131403854708903),(1477,74357498236005667501949096),(1478,8523427204579471048872),(1479,116559172567192),(1480,1531277205324840985),(1481,4990042279600924153621894797738136),(1482,1860056472676524126),(1483,16980385904),(1484,279803768465896887926399508505),(1485,117658348617879),(1486,1108003168359596184),(1487,1080995318115123374),(1488,14093884482798926438459),(1489,1878056576460955721),(1490,250093207523047756379608817689),(1491,33853834064321745101848592),(1492,980545229865356109741195337757),(1493,96718751334931471333040153),(1494,141304359002208),(1495,141304223744096),(1496,1720480069539774574),(1497,15235047526),(1498,139103993372892),(1499,8191345279406278180960),(1500,314472437459624837383008534576),(1501,38387564223371075928965168),(1502,1153054008711504032),(1503,1876125),(1504,14093884491596093202491),(1505,17047404663),(1506,10921224649952188563497),(1507,8389140541),(1508,118790096367881736891875413),(1510,14093884494345543311407),(1511,14093884494344469569567),(1512,15237582615369187237914),(1513,3791507817615355376105772702667866795252326416),(1514,139103590645933),(1515,866660789736636188410354769950),(1516,14905536726140376105006),(1517,1531272257522507853),(1518,7748194941032360815279387865464908),(1519,12987016787981636968465),(1520,10330573033781437079569),(1521,1765480877145907216),(1522,1153027620230922289),(1523,139104127590618),(1524,84628054252205136177995793),(1525,77380144799411771899748512),(1526,89464347826476211410968584),(1527,1153060609002873052),(1528,115758226189219107797663769),(1529,8560329705974398525551),(1530,118209782161510),(1531,237708971094752496350132379657),(1532,500914421643819637894367853433639535886352),(1533,140200686051494),(1534,49186425787276912730232021302349324296),(1535,89464347826477860678475781),(1536,15237542083521692524579),(1537,7748194941032397636695645447503888),(1538,1783461189653897241),(1539,6287839149721668752245907385352196),(1540,89464347826481709439066147),(1541,983013855540413912530955739154),(1542,140202900938967),(1543,1603340847951945763),(1544,208915598811213),(1545,140200686051478),(1546,7932969250889076678816),(1547,14093884494345543704638),(1548,11806208974137992618001),(1549,1531273906991308868),(1550,107606942200102011533959173),(1551,15385052987366256058373),(1552,1071984270166646947),(1553,8892402627246401446051),(1554,6287839160904490860616257321959428),(1555,1067482317055287450),(1556,3726688208735562776580),(1557,9445881518900375281886),(1558,59489889687644719326815724927050891286),(1560,84628054252200738265702408),(1561,208915598368797),(1562,10920972448373055807529),(1563,11031657420266587078702),(1564,209462871367748),(1565,135255098613907),(1566,1783460091014864912),(1567,9335106469518751998149),(1568,38387564200828335626313769),(1569,1896074823731028036),(1570,38386973832960382882734105),(1571,10478020882282341179417),(1572,12987016787981435609105),(1573,186922815889433),(1574,563009332955488324),(1575,4612172460519162675225),(1576,8523368657784315240595),(1577,232759024658453856363122933785),(1578,37783101295536165806776361),(1579,84627943648315082530856985),(1580,881516070650809631075870515241),(1581,217903139613466042903239507976),(1582,106114550341789),(1583,13134644787616005505069),(1584,1153054008711422112),(1585,4612082381928404574237),(1586,4612140935321771122748),(1587,38386973832960382815510553),(1588,1720444884026662999),(1589,196271215050812),(1590,1607853793226489901),(1591,4612154448320548798509),(1592,9445818439365110898848),(1593,2892057),(1594,37783101322573159686701104),(1595,10920936402533539455001),(1596,216057726263300),(1597,34155954888286810734436393),(1598,76472970819351034809909448),(1599,2941239),(1600,72846340934460285912645768),(1601,819743653069250706),(1602,1080995317913796775),(1603,38387305919409498479984711),(1604,1144045712696983723),(1605,7969898772228406386757),(1606,128654404575399),(1607,104466155282579),(1608,3984951636815646367785),(1609,72846488485888830138253452),(1610,7261360160768445546277880891457540),(1611,176480005750844),(1612,1085496718316232877),(1613,14093884494344469831742),(1614,1715936335791538226),(1615,71785410930219172053785906231877287961),(1616,314470926117851349313292787760),(1617,140754468872421),(1618,84628386433218299480481817),(1619,2393557092557860895834081910267926),(1620,107900798693559874546376729),(1621,186923621195844),(1622,267426182052032283734584959017),(1623,2810197),(1624,4353854988144777797702),(1625,1153027618821636241),(1626,4685981960860659916848),(1627,65289373713512167852130448),(1628,140754468872405),(1629,111225344864159682825420845),(1630,886400735498763035597200875593),(1631,767547911855336759653988171780),(1632,103370499912668569821437974),(1633,1589840494832918615),(1634,15532644954354441953348),(1635,6937351636593147726148268479406105),(1636,990910679707459780),(1637,4612172462718387396676),(1638,103367511432038939215175750),(1639,22971287808256118655918084),(1640,71335183677961896250147016),(1641,1400689309610860606),(1642,125359158362309),(1643,74356907868128918665347224),(1644,96718677547956825762431021),(1645,38387564205356125449076774),(1646,29319919509904116838572061),(1647,12986944728738331598873),(1648,562998337772101692),(1649,38387564236874176417480720),(1650,3800484190580992712742),(1651,32040113316027771239383056),(1652,115154538146259426014183446),(1653,96717644530287598515855377),(1654,3121449),(1655,973114566983012863045458378756),(1656,360472),(1657,103367511405016790554009622),(1658,89464680079549716792418342),(1659,12986944728738130296857),(1660,4612172462718387396681),(1661,1531339878292955161),(1662,633902377437122862257838407832),(1663,4990007617582793537179848369430674),(1664,10404346509174138716187),(1665,27985420348),(1666,609121812370690471340079358000),(1667,96717644530287598515912729),(1668,10330901809199625478152),(1669,229256563884092),(1670,9445818464106941120593),(1671,7261870194180952373618037546737705),(1672,631422266597888873911945658542),(1673,96717644530288698027515933),(1674,1153061708514517151),(1675,1148550412104376535),(1676,9076883580983483097254),(1677,1085496718316462281),(1678,139104395829405),(1679,1139543212379906244),(1680,108203214755541699262816303),(1681,1153061707843117231),(1682,886403455877045606638934573094),(1683,12987079847173117632585),(1684,12987079838376621965344),(1685,94566389129277),(1686,94902964501753399024525338),(1687,84628386370167903757795353),(1688,1139543212782469324),(1689,139104396091610),(1690,96718751334932021021900825),(1691,127005875265686),(1692,20871880764),(1693,4612149924927094841385),(1694,9076883580983415718054),(1695,9445881518899301408958),(1696,74357719596934553291792550),(1697,117658147291287),(1698,10330613570577740668953),(1699,135801967747167),(1700,1961829263682237775553143334990581817427066336558056579076),(1701,9076667379610173989008),(1702,8560194582591138570249),(1703,11437553315291882373142),(1704,4686036006804967432230),(1705,1878069770868719661),(1706,38386973832960382815485977),(1707,229256563482653),(1708,229254013558809),(1709,13208440776058035019814),(1710,1603343596999467109),(1711,118488824206716455900004368),(1712,1603350194404778085),(1713,1153027620029784240),(1714,124825944730198607066210326),(1715,693320777689975230534252699656),(1716,1745058),(1717,15053106174030913511514),(1718,103065279977135281921499158),(1719,4612194984565821710396),(1720,563012082741321788),(1721,130307430449349),(1722,14093884482798926389303),(1723,1711436584656052269),(1724,5192925808548235067940539735605422),(1725,24764194924),(1726,1603340847884836905),(1727,1711436585461317677),(1728,1108012514208456854),(1729,140200014897321),(1730,37782916823603375633932348),(1731,8302034752697191866522),(1732,309517654655852342990665711676),(1733,309519165960682791220285775897),(1734,2924887),(1735,9076816017642015588498),(1736,9445872508402451398830),(1737,77380661434359820815483102),(1738,74356870952116175569674390),(1739,135252212498591),(1740,13134550210374361849929),(1741,16624611772265696738803716),(1742,999917328065290387),(1743,1724947383538122797),(1744,9076870068535265927331),(1745,1327255),(1746,968380035039084688),(1747,1616862092798517310),(1748,1053948428227543194),(1749,140754468823269),(1750,855784545655677080),(1751,1107991623756079270),(1752,569519521387187741719314702473),(1753,8633945524040033910938),(1754,1603340847884836937),(1755,14160674900),(1756,534854781217969167059611959432),(1757,38387564200851424833544233),(1758,140754468823213),(1759,15975348772983265370150),(1760,2576076491535735208927765536677913),(1761,1144036915731415198),(1762,1400684361875603506),(1763,242662544862056434120058617881),(1764,563003285574426684),(1765,186923486994517),(1766,1945603423240601668),(1767,89464237222579010602868744),(1768,4259864321440170894869544279904479809655734327),(1769,1153061708849987647),(1770,279807093602250686109111885849),(1771,132507057823962),(1772,562997787881971772),(1773,25993897577256564964868112),(1774,140754468872427),(1775,1153060609002807453),(1776,130307900031163),(1777,120409275457693),(1778,1417362),(1779,27985420396),(1780,309516445619293715474005065773),(1781,693275741697817789794676293649),(1782,1720444884563509295),(1783,4612140914978322751500),(1784,9335038892430503157900),(1785,140754468741277),(1786,869297544165146778),(1787,141295700803680),(1788,17181941965),(1789,140754468872410),(1790,126034501659974905216278596),(1791,2793769),(1792,37782658398028115437027373),(1793,37782916652441848298971168),(1794,2580791),(1795,93696104703966974746763283),(1796,92366024007753),(1797,9076798001593970114583),(1798,609138438938087850120333156503),(1799,93695551328666912121233430),(1800,792310943992116007042155880473),(1801,4612154449420261793837),(1802,68625107277826187321898532995148210246),(1803,1044962120432017571),(1804,15237465495937063632931),(1805,22885146732),(1806,37783101282029766649200713),(1807,1556667),(1808,14647039066893768007684),(1809,869299193499590809),(1810,96718677764131256136867865),(1811,96718234826099057001693225),(1812,125906833596573),(1813,111230621276984458877927472),(1814,69823350956056),(1815,1153060608130318533),(1816,14647102133782165250066),(1817,121504357056540),(1818,747653619948109896),(1819,109957136162841),(1820,140754468741293),(1821,13134590746619500314665),(1822,13134617770966043172905),(1823,1031445275377049801),(1824,128657827537100),(1825,8892371096552391483593),(1826,15504007314),(1827,4612194960922160373785),(1828,140754468741164),(1829,135255434240210),(1830,8227810860160101351456),(1831,77078097884011944036024486),(1832,106389051217823866460577821),(1833,100609542119447),(1834,9445881516149850955920),(1835,77380587593335931865243849),(1836,77380661380311127124738249),(1837,1148550411634614487),(1838,633898146455031147735266369681),(1839,135255299866787),(1840,1148557008570163405),(1841,479138676391006790312927478226269904289808),(1842,135255098581205),(1843,70730610069672442763862229),(1844,135255098581139),(1845,140204713058524),(1846,15436791927),(1847,38084668482993489803853840),(1848,1148549312122929356),(1849,9408979023553500029150),(1850,77380661402828025347276990),(1851,118210252169378),(1852,631423777755109345156205625502),(1853,905319193217540233),(1854,13023694083003829846048),(1855,71027970998599562123657232),(1856,1153061708313092311),(1857,1053966022695665877),(1858,77380144857966264442298513),(1859,139103926198300),(1860,633901773564607953291932598487),(1861,1148548761561784510),(1862,106114550341785),(1863,140202900865207),(1864,77380144848956864553558161),(1865,119307280056392),(1866,9076870067983295496355),(1867,76473450421188901289287837),(1868,77380144857964063808282799),(1869,1327257),(1870,77380587593332083373277384),(1871,314474553079782138634568073261),(1872,9372085523310244790445),(1873,4612122903329531953181),(1874,12618144956902162473030),(1875,1783461189653897245),(1876,4612122919274195460125),(1878,9076653871010919243926),(1879,74357424264360346458062998),(1880,9372085526059292524736),(1881,1253404),(1882,1253460),(1883,16510632098),(1884,1384601),(1885,15301664867),(1886,846789374619841371450957774870),(1887,85770296107069),(1888,7895778489426351136828),(1889,96718677692073663508447261),(1890,13134644787066249257001),(1891,963886882651070610),(1892,4611978786491785781273),(1893,8892303531561723437201),(1894,3137877),(1895,1071986469458714794),(1896,16510632083),(1897,1153060605579976861),(1898,116554742833239),(1899,27649876028),(1900,59489240650537402473281080076882337830),(1901,125732122559045669837373448),(1902,13134550210374361849861),(1903,13023694084103609909280),(1904,1044962120431427623),(1905,51509349559822499632578216524083494916),(1906,96718677547956825762406441),(1907,109958210052137),(1908,105565330546729),(1909,105565331456057),(1910,130870831952070099947855913),(1911,2292152472179321670604037929934880),(1913,1253420),(1914,732891938021731965830582026265),(1915,96716463925153882460987421),(1917,208915598417949),(1918,4612194960923569881133),(1919,68626081068725392844500248376023384119),(1920,49183545353306575972219338839082270724),(1921,1876012),(1922,229400),(1923,1384492),(1924,56494137142655164282419462481633288201),(1925,2576175535201358781155762256584736),(1926,10920981455023158779945),(1927,139101979648157),(1929,1531279404549447757),(1930,77380587516760441730064540),(1931,63473212956934379383516109616364019728),(1932,15237542083521893777427),(1933,15348087416881559027720),(1934,465527381835863706676182555875416408768528),(1935,8892393620597372223599),(1936,1603340847951962213),(1937,119859318177948),(1938,196268731834436),(1939,8892402624498562048102),(1940,1286188),(1941,1384548),(1942,1384605),(1943,84628054292745779161538582),(1944,1417256),(1945,1196072),(1946,1286184),(1947,973114566983039885194119266308),(1948,96718234826097957221408785),(1949,968374536876777616),(1950,9887797135016103903245),(1951,16577388646),(1952,139104396026049),(1953,124259244089527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478605,get4 s2478605 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478605 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc341a48efd16e5 0xd26091895b1c8e 0x25b21bfc1c90ce9 0x24d4257c1ef1576) (w 0x2f0c4ab8349097b 0x1ad409886fd0e56 0x1ad40988701127a 0xe0404b80088263)) (q (w 0xc6c4a98dbb1276 0xd264ab8337055a 0x378c5018bb50845 0x20ec4e344e18a46) (w 0x1aec49d88ef065a 0x193e15686370ce6 0x1a442118b431275 0x193c394851f0a22))) (q (q (w 0x17cc270892b02de 0xc3415689570d12 0x26f41a481310246 0xd2619b831b01f2) (w 0x250a270cde51275 0x36fa1a4c33f0692 0x21fc24d464f861a 0x193c091847d09a2)) (q (w 0x254c2fc8123055a 0x27e04f8ec68c9f 0xc140e6864f1295 0x168409180dd1a86) (w 0xcdc18d809f0df2 0x1a461a48711092a 0x46c06a81571669 0xf8c2738c5114de)))) (q (q (q (w 0x1c4408f8ab1128e 0x39142f3477392a6 0x37544a383e30f1f 0x296c2118f0f191a) (w 0x378c39486371bc2 0x1dcc4958c8f0a46 0xc6c38886b512a6 0x1a443b9cb150632)) (q (w 0x26f409181310e56 0xcfc4a18349066e 0x5bc5bf839e8693 0x1a46091830d055a) (w 0x148c39486371775 0x26f415686911256 0x4c44ab85f30692 0x2f9c2a78a528d23))) (q (q (w 0x7342d0864e8fd7 0x350c04f83050df2 0x1c4406e84950636 0x193e091894b0d22) (w 0xe7c48bcd591065 0x48c186816f055a 0x19f420e84929357 0x16a40f989550df2)) (q (w 0x37544a38b670146 0x1c4435a849512a6 0x255612787290c6e 0x16240f98d4109e9) (w 0x37c42838b6700fa 0x25542d08be70df2 0x6243948b7314b6 0x1944d5892b0a46))))) (q (q (q (q (w 0x252c327837106de 0x37435a872b092a 0x1c441a489bd0246 0x92a1b8c1310d22) (w 0x108c33b8c8d1d2a 0x38322c4ca5b0c5e 0x108c59a85a70c66 0x1c94394851f0af2)) (q (w 0x31445378a370b12 0x315c4a383e309ce 0x5bc1cf88350f7a 0xdbc388830d023e) (w 0x16260f98b6686df 0xf8c2738c510f1d 0x1fac4a9464f8e22 0x162432789471baa))) (q (q (w 0x148c394863714b6 0xdbe3b9836f1256 0x48c35a872b06e2 0xd244de82ad0262) (w 0x10b409443718d22 0x2fa42a18ce30942 0x25dc3de87350e66 0x20d405d89d10f9a)) (q (w 0xc8c49688311066 0xc34156816f1362 0x20ca2c4c12309a2 0x5841cf864f96de) (w 0x162449585230072 0x12544a584d108fa 0xab4098871701ba 0x250c4de8123061a)))) (q (q (q (w 0x1bdc5e285e68b13 0x1a0c5af84bf0bd2 0x139c39a87330a6a 0x251c4e887f107c6) (w 0x26c46e08831106a 0x26f4091830d055a 0xdc42c489430e22 0x2d723c7c3490d22)) (q (w 0x251a3f5c3e309ce 0x14d434187eb1546 0x1ef439a87330fd7 0x7d4418883513a2) (w 0xe40b08189073e 0x16243c7892b0a46 0x1254348871106e2 0xab4098871701ba))) (q (q (w 0xd244de8123061a 0x1d947698f148693 0xcdc19f89430ee6 0x48c35a84950712) (w 0x255c3958bc30262 0xdba1b8c3490dfa 0x13821b7c2ad0d6a 0x31444e289531c7a)) (q (w 0x20cc4a388b309ce 0xc3449589b11b82 0x255c1b8836f1286 0x48c0988bc30dfa) (w 0x37922c4c3490e56 0x38e42c2857f007a 0x38f45518e348aff 0x22cc3de857f1276)))))) (q (q (q (q (q (w 0xe7c0fa8833106a 0x148c01c81610312 0x37424a836f0b12 0xc3415681310e2e) (w 0x1cac5e186ff0246 0xdc41a486fd12ae 0x15fe4bb8b9086df 0xdbc4a689cf1066)) (q (w 0x48c1a486e706e2 0x24c64f4349855a 0x295c605889b05ba 0x2aac602879f11fe) (w 0x3e40aa838504ce 0x59c0bc8319063a 0x24b40d885f91baa 0x27145b3863712a6))) (q (q (w 0x11f44c7872b0e52 0x267c49583890146 0x24f41a284d1017a 0x48c156830d0692) (w 0x5844c440938262 0x24c4a18039149a 0x2f44cf892b0a46 0x1c5c06e849509a2)) (q (w 0x48c18682ad0262 0xd2449e83450ace 0x3bfc59b8dd08127 0x315c4a383e309ce) (w 0x20d44c389d10f7a 0xab40b7839f1062 0x1c3c1a28123061a 0x2e0a0aac98f12ae)))) (q (q (q (w 0x254c2d481af1baa 0x2c545b3863714b6 0x24ac38786b50e52 0x1ccc0e687ea86df) (w 0x27443de88d50e6a 0xe7c4188835130e 0xdbc4a1803902c2 0x1c3c0aa892b0a46)) (q (w 0x263c4ab80931296 0x1cac24a893d068a 0xab4098871701ba 0x24e1a48123061a) (w 0x24c0aac7011279 0x5544de40938692 0x250a049c3490126 0x55619b833f0f22))) (q (q (w 0x1cdc258880f1e55 0x1c4454843498d12 0x26344e8834912ae 0xcb44cf839f1062) (w 0x70c49d82a702de 0x1344049893502aa 0x139c1f343498246 0x25b46ce803d06df)) (q (w 0x255c34487370a6a 0x20c438989d104fa 0x26f41a4839f1296 0x70c49d82a703c2) (w 0x3cb4495816f02aa 0xd260918093126a 0x1bec37e827d12ad 0xd2604989350692))))) (q (q (q (q (w 0x251a1b8c70116a9 0xe0c22483b5081a 0x4c35f8a090bd2 0x3ac1538b7b1776) (w 0x24d4395849516e6 0x1ca431b88e30126 0x1ee4797892b0a46 0xd144ab868906e2)) (q (w 0x48c18480bd09a2 0xd2449e8701137a 0xe0e4a583e90262 0xa743dc85450fd1) (w 0x267c7978ca70562 0x1c041a2830902de 0x48c05e847d09a2 0x2b943c389cc8563))) (q (q (w 0x17842f4860912a6 0xe164a5894707ca 0xf6425b8b6f1105 0x7a41c2860f0bc2) (w 0x11f4268870116ce 0x296c495894b017a 0x1ad439587290c6e 0x254c3238ab6870b)) (q (w 0x2f340e28c0311fe 0x2454582892f12be 0x151445988671062 0x206c4c388170a86) (w 0xb645268c53102a 0x24ac29183851286 0x2f41c185c70562 0x4c435a894b09a2)))) (q (q (q (w 0x48c1848093126a 0x24f438089bd068a 0xd145bd41c58692 0xe0e535839e8563) (w 0xac61a482b11279 0xac448d883b0705 0xd141848093126a 0x5bc1a48957127a)) (q (w 0x3cd449542b18246 0xac604982b10707 0xe1644c878d0051 0x10439a8bd7155e) (w 0x24c19681290076 0x12ac38089bd0ace 0x1f344cf80b9038a 0x3bc41988b312ee))) (q (q (w 0xd141cf88350f7a 0xd2449e830902de 0x17dc59c44b18246 0x290c37c89470b26) (w 0x19dc211854f091a 0x18dc258893b0cc6 0x1c3c38089bd0262 0x267c05881c50562)) (q (w 0xd141cf88331166 0x5bc1a4893d0612 0x160452544b18246 0x12c439287290af2) (w 0xe7c058883312ee 0x26f41a28309133e 0x1c3c1a4893d0e02 0x48c0b781c50562))))))) (q (q (q (q (q (q (w 0x2fcc39b41318262 0x3bfc6e885350dee 0x132c26e89470c1e 0x27440e389530262) (w 0x29ac1cf8831130e 0xd141848093126a 0x7141a4893d0e02 0xe0c091816f0562)) (q (w 0x139c59a40938126 0x4c63888d808247 0xac609e808f1bb5 0x17a43088ebb0b95) (w 0x243477689348693 0x3bcc7598efb1d72 0x12c6716892103c2 0x26f4258842912b5))) (q (q (w 0x16da258c09312b2 0x28479945818ca2 0x1c0410289208b0b 0x81639584b10dfa) (w 0x2482258c5ef1c25 0x2ee2102c2051d6a 0x38022c4c3370d06 0xfd43614609853e)) (q (w 0x1fc443285bf0436 0x20cc41a88371166 0x26742df43f58c92 0x1a462fc86491dee) (w 0x1c462ca8dc51511 0x24ea3b9c3471261 0x1cbc2e547878cda 0x1e4670b80088f1f)))) (q (q (q (w 0x172a3f4ce4b07cd 0x3a0a2e5c6890be2 0x3b8417645f18a1e 0x1fae05e898706e2) (w 0xc34197865314f5 0x24c61978f0a925b 0x2b4a4aac78501c9 0xa7c561495f99e6)) (q (w 0x263e3de8d449313 0x257a4cec66f0dc5 0x2b024afc9871102 0x2f44af49ab8e02) (w 0x29bc4578e6692bf 0x26e45b949b1890e 0x1e0c43484609373 0x273e0b78b7288c3))) (q (q (w 0x273c6bb8ced1b9d 0x814012830d0726 0xeec0f289b8939f 0x26e65e385fb040a) (w 0x24ec504c1bd1ad1 0x25244e789891497 0xc344ad8bc71372 0x24d401289530bf6)) (q (w 0x25224e7c947040a 0x24ec4a389b91412 0x81418689cf0c12 0x26e649a895312b6) (w 0x18244e7cec916e5 0x26343c78e148c13 0x70c49d8d771202 0x1bf410284d707b6))))) (q (q (q (q (w 0x2b144ab85ed0b2a 0x17244a5478f866e 0x256c4a383370f1e 0x3cfc0f78b9c8f1f) (w 0x241c45a8db512ae 0x70c49d86531aee 0x256c4a3820501ba 0x23ac0f089ce94af)) (q (w 0x81425789570dfa 0x273e0538f3291d7 0x295c4758a6b9292 0x7f44ad89470f1e) (w 0x36d23c7c9b912a6 0x35dc48388b50ca6 0x1a5420c854691d7 0x237c44d88eb04de))) (q (q (w 0x1743cf87350e66 0x59c0bc829713a2 0x24c477e8e011202 0x814184832f1aee) (w 0x254c7838701068a 0x24f40fe856712b6 0x9be4a389b90f1e 0x5bc46fc0ad1255)) (q (w 0x2f0c257895691d7 0x12be39581e10dfa 0x252452bc0a712d9 0x2a464c7883494f7) (w 0x2522557cea316e5 0x2b064958ab1815a 0x24f418489311e0d 0x25340be89b90f1e)))) (q (q (q (w 0x256c102895304de 0x1e3e23f8aee84df 0x1e143fb8bfd01d5 0x2b465df892a9373) (w 0x24d41378bc703ca 0x251c102894912b6 0xc340b788dc83cb 0x8144a584d7004a)) (q (w 0x6fa46ec29f128e 0x1fa44d841bf814e 0x17c23f4c4e3090e 0x1c4c24387e9115e) (w 0x2f1c056892b11ba 0x9bc0df893b12b6 0x25345488d068be3 0x24ec14f85f1065e))) (q (q (w 0x814186895b037e 0x24d40f2826f128e 0x195c3218862837f 0x17c60e08d6883cb) (w 0x6fe13781c7037d 0x257c3f583db12ad 0x1c723f4c4d70e02 0x3b944198995178e)) (q (w 0x24f41a2830912b6 0x3c0c1028935037e 0x151c4f841bf84de 0x1e7c3d1889b03ca) (w 0xe640b38179052e 0x6fa3f5c9a10736 0x2e820dfc26f038e 0x18bc18e426f97e2)))))) (q (q (q (q (q (w 0x24c5cb89bc91bb 0x22f24d8c1bf1292 0x35a24f8cac90d12 0x1fa2548c9571c2e) (w 0x2a443f6893d068a 0x255c2f081cd0432 0x187431b82ad13e2 0x10a43948a5b12b2)) (q (w 0x9418683e51296 0x251c49a85fb040a 0x2f0c4d8851b12a6 0x8623f4c1bf0e56) (w 0x27443f887331dc2 0xe7a4f8c831106a 0x217c4ab89f111d6 0x252c4ac861d055a))) (q (q (w 0x814012830d07ca 0x254c4a389350bf6 0xcfc3958bc31362 0x6fc21487e91286) (w 0x263c45285708fd3 0x5f429e894709ae 0x217e4a58935040a 0x25324c7c29f157d)) (q (w 0x29ea3f4c7e910be 0x1fa42148959038a 0x37c663485f837e 0x29ea06fccd315a6) (w 0x2f0c42f894d002e 0x29aa3f4c7e90e56 0x217e102830d03c2 0x146c5ea888d0e51)))) (q (q (q (w 0x10a44ac81c51292 0x273a446c1bf0fd2 0x24ec19683a1053e 0x22ac41d83371686) (w 0x8140be853d0ae2 0x26c46898f029363 0x38cc2b888ab1076 0x14f44a48eb10a4a)) (q (w 0x22344a6801702fa 0x6fc38b838910be 0x252c26b872b1786 0x217e3f48947040a) (w 0xe3e3f4838f0409 0x251c4a584d71541 0xe3c1cd88350f7a 0x250c19f820502de))) (q (q (w 0x7144a489cf10be 0x256442f89430642 0x252446f81bf0852 0x6fc2148959038a) (w 0x2b020e2c7e91e06 0x7144a68017121e 0x250c3958bc31296 0x9ba00bc38f10be)) (q (w 0x9f449e41c5867e 0x1bec37e870112ae 0x9f618689ce84df 0x12a463e843d0e51) (w 0x36dc4a484e30a36 0x6fc21489590126 0x24ea1c7c0170956 0x272c46147e9837a))))) (q (q (q (q (w 0xf447a1854f15e2 0x12a41c78bb50b4a 0x36dc28d84e31ad2 0x10a44ac80931292) (w 0x5c255820501ba 0xb7c3b5438f837e 0x31411487b10622 0x12bc4a443d19bb6)) (q (w 0xc3413e893d126a 0x2a8a2d2c2050612 0x5f41dd8dcd0f0a 0x217e49a894d09be) (w 0x217c446cb1512a5 0x26f437386fd12ae 0x5c4a382051292 0x1d9242fc5a5071e))) (q (q (w 0xc6c7698a551d2e 0xcdc4a1892b1c66 0x26244c78321065a 0x28da487c7170712) (w 0x14a4121c243014e 0x262675085150a4a 0x2eac41a87bd1a5d 0x243c49d89891286)) (q (w 0x251c01284950bf6 0x25340be85a5126a 0x6fc00b838f10be 0x237c1c4872b040a) (w 0x217c2f8885f12a6 0x252413789bc802f 0x5c52b8017071e 0x6fe34483d2802f)))) (q (q (q (w 0x1dfc42e864708a5 0xb743b685430a8a 0x1a1c5ff82db14a2 0x9043f8886515a6) (w 0x20dc4c389d106e2 0x35a2137c831106a 0x17e4137438f8b52 0x1ae035812884df)) (q (w 0x108a229c7931e79 0x281412c45a98796 0x14f406f46479a0e 0x13445e38aee81bf) (w 0x256c4a5847d040a 0x3144305879090bf 0x8042e8479187c6 0x212415883dd01ca))) (q (q (w 0x30641d08ba9024e 0x263441d87850fa6 0x5bc77d8901121a 0xc342f784b116e6) (w 0x2f1c00b83eb040a 0x24d2100c5950dfa 0x255c100890f8b92 0xd141a3893d0f22)) (q (w 0x24c4ac8953066e 0x5c27384ab1292 0x1bf40f086088403 0xf145234347840a) (w 0x24ac1a38f349313 0x255c37e81e11d92 0x25644a982050f22 0x5c27389490126)))))))) (q (q (q (q (q (q (q (w 0xc2430441e18402 0x31e21a3c205127a 0x1a542ca89af1312 0x1ccc3f5841908fe) (w 0x274441d887911c2 0x240448689070f46 0xa5c0b381791556 0xcbc4988a1f1c02)) (q (w 0x1c0410283090126 0x24f41a389351e0e 0x217c255820103c2 0x7864a4895312b6) (w 0x136c3968ea90f65 0xf8c70b8205129a 0x2564305872b1786 0x1c0449e80170126))) (q (q (w 0x8064de86fd12ae 0x814186892d155d 0x12bc751892a868f 0x24f41a389351e6a) (w 0x25344de82010e02 0x25244ad895303c2 0xe8414f8f0283c3 0x5bc77d890d1076)) (q (w 0x2f1c1868bbf1256 0x256c0f082050716 0x78413e820483c3 0xa7c47583a08403) (w 0x78410289cf065e 0x287c486883b0402 0x35a2100c95b065e 0xcdc19f89430702)))) (q (q (q (w 0x7841008a4a868f 0x12be6db8b288403 0x1bfc5e1853512ae 0x1ccc39b86fb0dfa) (w 0x8044a946098e56 0x1a5651089568403 0x782245c48b12c1 0x255a0f0c2010be2)) (q (w 0x385c5b342019c86 0x1cb64ab860b07c6 0x14d439bcd9d0011 0x1ecc214894d19ba) (w 0x255c30583e31c2e 0x26f427986e70dfa 0x5c10280dd0852 0x2524049895903c2))) (q (q (w 0x10a40f047eb8996 0x255a42fc09312b2 0x1cac37e8bc30f22 0x1b8c30b89348f23) (w 0x2522475c293053e 0x1e444de485f90be 0x24c4ac801710be 0x26f23c8c7eb1292)) (q (w 0x1e4449e87010852 0x2524049895903c2 0x89440282588127 0x19244e383191066) (w 0x24ec49a832d054e 0xcfc1a381551286 0x5560498205066e 0x1a44561842717ed))))) (q (q (q (q (w 0x17a430786c3126a 0x5bc1cd883710ca 0x12bc4a5433f8c92 0xcfc6108d68868f) (w 0x1a0c29a83470a8a 0x182439a89571e7e 0x159c24a8bcd1782 0x274400b809309da)) (q (w 0x5bc0aa839f1062 0x3c8a19fc32d040a 0xed411284a90912 0x295c49a869104b2) (w 0x254c324832d023e 0xe3c6db86f8868f 0xcfc4ab8f3f0dfe 0x12541a389431782))) (q (q (w 0x78404984ed0a36 0x201441889d1002e 0x254c0aa839f1066 0x221219fc20502de) (w 0x1a246b489571e7e 0x17e421186bb0912 0x24d431b86630cee 0xcfc49d81c30e52)) (q (w 0x5bc1cf883710ca 0x784049851b040a 0x27920aac95302aa 0x55219fc2ad054e) (w 0x24c102833f04fa 0x9f6016893482ab 0x5560f08155172d 0x11457587730e69)))) (q (q (q (w 0x1aec0df82750356 0x97c71e82130a66 0x1fc443288db0c8e 0x17e44e888051166) (w 0x20c44198835106e 0x169452b8795126a 0x24c102832d0c92 0x25344ac833f05c6)) (q (w 0x1c9c6de8524868f 0x1d941a384279276 0x784049872b0712 0xa7c4f183a0868f) (w 0x14f42d28a57126a 0x5c26584e51296 0xcb4102816f0126 0x255c2f785be895f))) (q (q (w 0x35a42548c23076a 0x18dc69986c70912 0x295c49a87270e52 0x182626a89c88a8b) (w 0x1c4c37c85ab1ad1 0x18242d5c94b1b6e 0x22cc45385450a4a 0xa7c1d088331072)) (q (w 0x12bc2d28a57126a 0x24c24a8017065a 0x2534102816f03c2 0x90c49d4347868e) (w 0xc8c0e285aa8487 0x145429282431286 0xd1c49d85a51d42 0x24c24a872b0712)))))) (q (q (q (q (q (w 0x2534102811f03c2 0x24c46f895302aa 0x146c276848a82ab 0x7143958eb0838b) (w 0x5c0f0809302aa 0x1c4c45742438712 0x1494304894b1b6e 0xe8441c88a70486)) (q (w 0x295c1968935053e 0x5f424a88df0b4a 0x24c0aa81c5129a 0x3c0c102801703c2) (w 0x105c444415582aa 0x78c2a187e70ff6 0x1a3434482db14a2 0x2b4c13782ed0d0e))) (q (q (w 0xc2405e8ae106e2 0x27444c38701068a 0x34d441988051062 0x5bc0aa893d054e) (w 0x17ac0df41c5840a 0x252c6db8dd0837f 0x71446f42438e02 0x21940df89570486)) (q (w 0x20c441b898713a2 0xc2424a82a71a6a 0x55449e8345040a 0x5c214895909da) (w 0x24c52581e10126 0x24ac1968a4a837f 0x6fe04981bf015a 0x90c4ab8cad1e65)))) (q (q (q (w 0x344c418898713a2 0x125405680a71256 0xe2431b8ea11276 0x252c27287290e56) (w 0xd140df894d01be 0x8140aa893d0612 0x6fe0f08093002e 0xbc40ef81dd15bd)) (q (w 0x11478b81c585de 0x90c4ab803b0082 0x344c418898713a2 0x252c27287171c66) (w 0x78428d894d01be 0x81418483450e02 0x24c24a8155127a 0x20cc3e68129002e))) (q (q (w 0x1c5c719832d1a26 0x253424a85291252 0xd140f081bf0a36 0x8140aa893d0612) (w 0x6fe0498a4b0126 0x2584394848917cd 0xc2406f424389da 0x55449e8345040a)) (q (w 0x9bc121894c84df 0x254c0f08e3f1296 0x90e0498017037e 0x25644ab87f11e19) (w 0xe6c3088607106a 0x24a41968a49126a 0x38cc5f385a314ce 0x1454292851b0a52))))) (q (q (q (q (w 0x12540f087170486 0x24f41a282050612 0x5c0df895302aa 0x6fc4a98f030126) (w 0x24e30b86e0802f 0x55660d8c290b75 0x2daa0dfc02d0115 0x2a3c60c41e185be)) (q (w 0x14d4449420597c2 0x9be07c831a8487 0xb6e68188a319ed 0xe821a2c9951df5) (w 0x3bec5b943479702 0x1f4c137812686e3 0x2dcc19b8371121a 0xdc6225825c84df))) (q (q (w 0x38d220bc22501de 0x392245c5970b36 0x1e1420b437186e2 0xfe44d344179016) (w 0xbac30083e101da 0x331437581ad03ba 0x974215842d0932 0x202c3c28c790ed6)) (q (w 0x241c43c8853121a 0x8943d188cd0f36 0xc6c07c87a50632 0x105c2788901066e) (w 0xc644838879121a 0x125c2de41ad866e 0xb9c2e889af0c06 0x22d4480898d05d6)))) (q (q (q (w 0x1a641b88705120e 0x187c646848b0fc2 0x1e14484824f10c6 0x2384466890d1016) (w 0x3e43ed81e5044a 0xf7444f854b1216 0xdc63d1884f09ba 0x39424f82eb11e9)) (q (w 0x21e448687851202 0x269c12e842d120e 0x24344058c790ed6 0x1e9418c82250f36) (w 0x240419b831b01f2 0x10c3ea425d89ba 0x118c1b8825d0782 0x1f6c0f281ad09ba))) (q (q (w 0x227c43880f90a96 0xcdc3d1831b0632 0x170c2a640439216 0x136c67b87a3113e) (w 0x229c48388790086 0x241c43c8c4b1216 0xa9c00b83430e3a 0x9bc14f826d054a)) (q (w 0x39468187ba8087 0x108c235808b0026 0x194089812f0256 0x1ecc1228249015e) (w 0xd6c09a8143012e 0x3744a6831b0632 0x4be1878337092a 0x242c4538e6f19ed))))))) (q (q (q (q (q (q (w 0xc3c00b812f0e3a 0x9bc13682a50526 0x43449540438086 0x252a0a1c065025f) (w 0x9766fb81ad9472 0x2d1a021c0430fad 0xdc64a6894b0e16 0x386456f43c192ba)) (q (w 0xf2401480e505d6 0x340456d849f09ba 0x210c3e28c790f12 0x1e8c3cd878306b6) (w 0x94412a8041008a 0x21e40938129027e 0x243448387850fa6 0x5c77d826d1202))) (q (q (w 0xa7c1528043061e 0x10e021834704de 0x1eca09fc3091279 0xc6c18c8dad036a) (w 0x9b63198c8c836b 0x46c2848df70e8d 0x9b418f81530136 0x1c3451982ff06e2)) (q (w 0x1c3454d409b92ba 0xf044ae893515fe 0x1f4c09380f9063e 0x26c326871f121a) (w 0x26e08f824f066e 0x1c3456a8aff0e89 0xc7c4ae89351bee 0x19343e9812701f2)))) (q (q (q (w 0x13446258adb10fe 0x37404d84ab08fa 0x4fc0da824f066e 0xcdc1378043061a) (w 0x27a204dc0dd002e 0x21e43f0854d17b6 0x241c48486eb08fe 0x7921a3c71f15b6)) (q (w 0x126c2e18d010f92 0x241c3e9887911a2 0x5c1a3871d121a 0x15cc16d8dc909b6) (w 0x9cc26d8d031146 0x39c039835b04f2 0x351c2b983010162 0xb6c3dd88a3028e))) (q (q (w 0x6d404d84db1a06 0x9bc0218309027e 0xc3c19b801701ba 0x243440582588087) (w 0x1f6c485409b8e3e 0x89404d81e50e3a 0x2f4c449414781f2 0x241c440878510f2)) (q (w 0xe440bc8901121a 0x105420c84d10682 0x224c3cf889b0a92 0x59c00b89011102) (w 0x6d61a0817d02f2 0x152c18d81470631 0x51e3cf87a31136 0xd040a381b50e39))))) (q (q (q (q (w 0x5e40b38337002e 0x51e021839302fa 0xc3c1ad82730135 0x24ac71489528137) (w 0x51c19b809b0ca6 0x5e40b3816f002e 0x5bc5b980430726 0x2da469580438086)) (q (w 0x472021c0431d7e 0x1942118521009a 0x26e353869f0312 0x255a08ec0d31489) (w 0x243c2f985f9111a 0xdc434181478d76 0xc9456d41b58956 0x2424432814684df))) (q (q (w 0x1a0c32682a70e36 0x159c255837104ba 0x9f404541479276 0x6fa13ec293053e) (w 0xf3422341bf857a 0x24d425889530cce 0x1342c884f5037e 0x108c03284690a42)) (q (w 0x1a7c2ac89570312 0x1d1469f86a30d4e 0x159c6fb89590e8e 0x134326826e809b) (w 0x51c4a5847d09a2 0x5c24a80dd1276 0x6d2026c70d064a 0x19d20dac71b13b2)))) (q (q (q (w 0x1d4c15681b515a2 0x12ac51c890f04ba 0x159c08f8717002e 0x34fc2ac809a836b) (w 0x37dc4ac87470e8a 0x1e3c4f5409b8ace 0x6fe325863b040a 0x134456b8f091371)) (q (w 0x20ec1d0890710f2 0xc34156871b121a 0x9be2fc8620840b 0x26c79881bf040a) (w 0x1340da894b09a2 0x250c19280170ace 0x3842026c93d0e1a 0x10244a341b5861a))) (q (q (w 0x12dc24c83db076a 0xfa473680b108fa 0x1724180894b09e6 0x6fe4ab870d092a) (w 0xc1400480cf00c9 0x6a412681f90096 0x6d43bf893b0eda 0x24d41868ceb14da)) (q (w 0x1a8c353869f037e 0x1b3c36686c70da2 0x1e1443c876711a6 0x1d1c3a588811076) (w 0x14d4480890d120e 0x5f426d89df0e3a 0xe2406e804d129a 0x1c344a183250e2e)))))) (q (q (q (q (q (w 0x271c798404b927a 0x252c2b3825d028e 0x153403688ca809b 0x253426d82db0ae6) (w 0x49c6258101009a 0x1f4c43c88a70252 0x2434483890b1076 0x12c495816f1866)) (q (w 0x250c1928017127a 0xce419e833b066e 0x5c4ae80431286 0x62429089928087) (w 0x13668187ee8097 0x24ea0a3c94f12ad 0xa7c36f81b58cde 0x36fc45d42058526))) (q (q (w 0x1b7a184c5ef1d8a 0x10944f543258572 0x2c4d343478846 0x11b4163899c86b7) (w 0xe4634f8422858f 0x1d1c3a28df90ab6 0xf06021895a8727 0xfe64a183371c3d)) (q (w 0x253220ac55b14a5 0x74457444179476 0x122e2ad8dfa88c7 0x1c2c4ac874d0725) (w 0x3cb4797892a8727 0x1d1a24bca450162 0x17e410944af9482 0x108c2d189b48963)))) (q (q (q (w 0x12c44a944f19406 0x3212278c93509e2 0x156c745848d1486 0xc140e684f10842) (w 0x3a2278c6b50e16 0x5f43f884f10162 0x125c49a8b61128e 0xcfc68388350f7a)) (q (w 0xac2278ca3b129a 0x24ac797812717d2 0x1ef424b893509e2 0x5f441988350f9a) (w 0x24f419f894d1a0e 0xe421c9ca3b0726 0x347473587451692 0xcec1c944978e9a))) (q (q (w 0xf041fc83370672 0xe4e3a78df28677 0x252a19dc33b1295 0x136c4ad83f9882e) (w 0x10e02183370676 0x6de0db80071b1d 0x329a19dc0bd1279 0x377c73544f182de)) (q (w 0xacc73545158e9a 0x1d344a18ed30852 0x125449e89590672 0x14d427842b3866e) (w 0x125c3a38e6d1256 0x11f4255874d144a 0x2c44ac870d09a2 0xace19b82b3147e))))) (q (q (q (q (w 0x1c94599862f0845 0x250c18c8df90e4e 0x10a619b893d0672 0x5f47978ab5024d) (w 0x2014225825a892f 0x1e54153883315ea 0x109478786371276 0x5f44b484230e52)) (q (w 0x9243d9425b9256 0x24ac6f1825b0493 0xc6407c8225092e 0xd041a189430636) (w 0x1d3c49e894d0672 0x134419b833b0852 0x18ac4b4425b8566 0x1c9219dc7270e4a))) (q (q (w 0x1af2214cdf91632 0x2784257449791ce 0xcec495816f1a0e 0x34fc214433b8e8a) (w 0x13443a2833b129a 0x96c19b833f0e1a 0x2c4180433b8566 0x96e19b825b0e1a)) (q (w 0x13c64b48e7f0ae1 0x20d43de825b01d1 0x1d3c4a6817d1a0e 0x1344159833f0676) (w 0x18cc14486ac84b7 0x92c78784228567 0x18cc14486f90372 0xc6c18c8de3013e)))) (q (q (q (w 0xcee28386f88373 0x10e021825b0781 0xcdc18c81b116cd 0xf0622d857284b7) (w 0x39e212dc25b1285 0xc8479441b98372 0x96e021825b0643 0x1cda283c0971bc9)) (q (w 0x14d43a586ad07c6 0x13c2292c70d13a6 0x378c0dc44f18782 0x25320dcc31b021a) (w 0x1d3c7244529972e 0x1516495894d065a 0x250c49d85070635 0x96c4958323065a))) (q (q (w 0x3cca021c043066e 0x15645cd425b812a 0x105c4a6874f0e8e 0x141e73b894a882f) (w 0x24d438682ff03ce 0x228429a8d6483cf 0x1ab22a5c4af0e8e 0x14d45b1874b0c3e)) (q (w 0x16964e989630ae6 0xf6c006803b134d 0x2c1407381290942 0x22043c287d312ee) (w 0x169445088ab1146 0x1c0c2a5874d12b2 0x255c20b84db03ce 0x24ac49a8ac51b06))))))))) (q (q (q (q (q (q (q (q (w 0x1c3418080b101ba 0x4fc3868394801b 0xfe2021c043061a 0x19c451541e789b6) (w 0x19dc3914395944e 0x1a415843f98a3e 0x1f4c79781270252 0x2572158c16f0f0a)) (q (w 0x10e021854b802e 0xac63c282b101dd 0x3cba2d2c16f024d 0x114c3cd45ab8f7a) (w 0x1746681895a88a7 0x28e43a38a411299 0x20e4453894b0e16 0x28e44a646018736))) (q (q (w 0x10c300817d1296 0x180e2e888328c03 0x5f449d82a71bed 0x1804301839b0732) (w 0x18065b48043002e 0x15543a981230d59 0x251c14486331472 0x13744a58371129a)) (q (w 0x272c495860109b6 0x48e06e831b0632 0x264c289804b0721 0x2a045b943718312) (w 0x1d0c1b889590723 0x252c385892b0aaa 0xdc44d0894c86e3 0xdd44ad8a3d0086)))) (q (q (q (w 0x108c2908bea86e3 0x37da300c7430d3e 0x159c02180170722 0x188602189a08723) (w 0xdc44ad8391129a 0x136c4a641238246 0x48e091894286e3 0x126a1c8c0431335)) (q (w 0x9a43cd87c5020e 0x207c43c83130622 0x10c38e8901120e 0x41c4cc8398820f) (w 0xb64021839102f2 0x185475d880c820f 0x1c1448389350c56 0x255c38e8d3b0846))) (q (q (w 0xf8c290851308f6 0x163c26189470802 0x132c26e8cfd0b16 0x62409a8159020e) (w 0x15543a1828f06fa 0x374495894b0e16 0x41e16c830f0712 0x24f20bcc48d1b0d)) (q (w 0x41e09181ad020e 0x20ec1898a9f0735 0xe46480890d103e 0x1441c8837f0e35) (w 0x2684083894c86ff 0xdfa083c95b0086 0x2a24798437f8a42 0x5e421186a912ae))))) (q (q (q (q (w 0x252c2aa870b0e96 0x1d4c543893b06fe 0x3e44c3892b129a 0x37dc76b881f0626) (w 0x10c08380171342 0xe46091893d05b2 0x83649d820d0731 0x1c6c31b8ecf0ce9)) (q (w 0x108c1068833132a 0x8941c8873d02f2 0x207c189831101f2 0x2a1c49d837f1dae) (w 0x37dc16c85550ea6 0x24ac49e894b129a 0x48c4d08107002e 0x192083c95b0086))) (q (q (w 0xa2421186ad0096 0x1d1c3a487090c66 0x48e68188828097 0xc646f1810d0095) (w 0x1e3c2a4404b8636 0x59c13587a3113e 0x20ec176839b0732 0x5c480890d130e)) (q (w 0x59e05e84d10086 0x28f403385670e3a 0x48c44985350096 0x20ec497404b9256) (w 0x1884021890d02ce 0x5e63268b7282cf 0x37dc0bc81670e35 0x250c091804b1126)))) (q (q (q (w 0x12e310894d002e 0x12c16c8d3915a5 0x256c0838043127a 0x264c28986008097) (w 0x3c0c33a41078312 0x20cc4ca871b0c9a 0x48e4ac82ad0732 0x6b41bc8b09020e)) (q (w 0x15544958f350e1a 0x193478141679296 0x20cc4ca871b02f3 0x19d402182ad0732) (w 0xe6441989950e36 0x59c6fb8753055a 0x3cd402180170ace 0xe6a0b3c04b1256))) (q (q (w 0x10c4a6817d0c06 0x3a3c2d38c8c8313 0x350c04f83051d5e 0x17941b98b690636) (w 0x6b679a81fd0e1a 0x48a04dc6b50135 0x2cac49d41238086 0xe647728293040a)) (q (w 0x11d42a887411332 0x26c1bc8b09020e 0x48c3a98f350e1a 0x6240b384ab035a) (w 0x10c00b849501ba 0x12e025892b1e6a 0x108c04dc65d1275 0x12e025895a820f)))))) (q (q (q (q (q (w 0x48e33386110db1 0x2f416c8b7705e1 0x22420b3c4d108fa 0x59a0c4ca8918fe) (w 0x25fc1cb41678e0e 0x1a2c00f8696835b 0x343c0d680b90d0a 0x5c0eb85f31c1e)) (q (w 0x366a0d6c2ad0086 0x2b4c4b382ed1bd6 0x17cc5594205817a 0x9ae3a98b4e841b) (w 0x1ea21bfc02d0819 0xe4657185cd0c4e 0x12c3a78df31255 0x1526383895e8803))) (q (q (w 0x17e471e8c250b71 0xf046f2893b0c92 0x255c4a58b8d12a6 0x6b40518947040a) (w 0x3cb449a8b6114da 0x22cc3de87f1114e 0x20e44c38881131a 0xe6c4188833106a)) (q (w 0x253449e895902fa 0x1004021851506e2 0x278c3ca41ad8096 0x25344ac893b02fa) (w 0x198c3a1853506e2 0x145c21184290cb6 0x1c3439387251bf2 0x1a1442c825e8c03)))) (q (q (q (w 0x180e2f986c30d76 0x124637c84911389 0x13e430189570b42 0x1c343948af317ce) (w 0x3cd43a68959129a 0x25cc11382568c07 0x252c278853710b2 0x1be44e2808d091e)) (q (w 0x15cc2b8861f0b46 0x29b4386860312d2 0xdc44a689651e6a 0x89e781874d12b2) (w 0x303c61a80b3008d 0x83425883d304be 0xf0479485f90c92 0x29b44b2822712a6))) (q (q (w 0x1ef43f88865114e 0x20dc41c88051166 0xcfc1cd8833106a 0x25344ac8f3502fa) (w 0xb8c300874d06e2 0x12c2008043035a 0x111421140479256 0x11c18683828097)) (q (w 0x2ce5c0839a808f 0x130a0d6c5c11ae5 0x1444393422786de 0x10c059895a84af) (w 0x95c21440b382de 0x2cc38585551ce6 0x35643dd4257808e 0x134405e8f2f06df))))) (q (q (q (q (w 0x95c1e0c93d1296 0xa5c1cb4257808e 0x128443f883b0562 0x111c12683b51276) (w 0x3622200c16f0086 0x199c4a983bb0bda 0x21403d84010c6e 0xb8c1358993128e)) (q (w 0x1c342aa8c2b0956 0x11d472d895706f2 0x256c51c83731caa 0x24d46ce896c84d7) (w 0x24ec475829f07ce 0x8d2126c293049a 0x126c469847f1c62 0x311c7978977046b))) (q (q (w 0x207c3e687bd0622 0x10c4188833106a 0x132420383e68803 0x10041268396880f) (w 0x10c13584410886 0x12ac02382e302de 0x396c38685551856 0x395423a806706f2)) (q (w 0x95c51c83731286 0x2c3b7426b884a 0xe5c0778129052e 0x20ec3c287d30562) (w 0x1bbc16f849b10fe 0x5bc021842504d6 0x19c255804705c6 0x28e41b989431caa)))) (q (q (q (w 0x16ac3e7426b84ae 0xdc20381290162 0x5bc149824d0dc6 0x4a421787208887) (w 0x10043e68995088b 0xc42200c16f1066 0x243440f82b104d2 0x110c31b87211202)) (q (w 0x5bc0218401072e 0x250c03384ab05c6 0x89c264440192b6 0x100437788770162) (w 0x11c1358423091a 0x396c38685551856 0x11d451c837306f2 0xd1a113c2571caa))) (q (q (w 0x1c8414c81010c7e 0x26541cb8c470b4a 0x231c45f883b0fa6 0xf6449a89530692) (w 0x2c6c20586170c22 0x5bc021841d0876 0x1b8c308898084d7 0x1b140d68c808693)) (q (w 0x6b62118c0d0692 0x251c042807f04d6 0x132c26e858f0b0e 0x19c23a8943044e) (w 0x39541b9868312ae 0x125451c8d171cb6 0x1554615895b008e 0xd1a135c2570e1a))))))) (q (q (q (q (q (q (w 0x1c84311810104e2 0xc4418985cf188e 0x207c4c687cd132a 0x9341cb88311066) (w 0x2c6c20585e907b2 0x10c20e84410876 0x250c4ab895b02de 0x21403f807b035a)) (q (w 0x13742c78587128e 0x1a0c03384750996 0x3954113837906e6 0x125451c8d171cb6) (w 0x1c342aa8c2b008e 0x95c13586e50dd2 0x2c45198256835b 0x252c23e84d110ee))) (q (q (w 0x89e4ac81ad008e 0x9544d482df0edd 0x250c0808adb15c6 0x2dc43a8425044e) (w 0x1c42d2847d10ee 0x2c021883b072e 0x4a4268878501de 0x252c625887f0fa6)) (q (w 0x39b4023816f12b6 0x89e4ab8959035a 0x1c345a083731ce9 0x1dbc5718c00849b) (w 0x40456d8255085e 0x255c113824d1286 0x2dc43a82571cda 0x1c42d2847d10ee)))) (q (q (q (w 0x2c021883b072e 0x4a4268878501de 0x252c625887f0fa6 0x5bc4ad8959035a) (w 0x18dc56d4071808e 0x1d1458484750dbe 0x95c38680710d46 0xe5c14984d108fa)) (q (w 0x252c625887f1076 0x5bc4ad8959035a 0x159c2948043008e 0x36742ec8c0c80e3) (w 0x2de246850d0232 0x28ec3a183791b21 0x2cc35a870d0aaa 0x466023825700e2))) (q (q (w 0xcfc0d6c917072d 0x5bc02181191296 0x9ea08cc04700e2 0x37f20edc22903b6) (w 0x251c41985f70776 0x161c15384e7072e 0xfe423589531276 0x1c8c31b85551cc2)) (q (w 0x89c05b8422844f 0x28ec584837306f6 0x1c342aa87430d52 0x15543a186a912ea) (w 0x193c1cb40b78e1a 0x2dc4a5847d067e 0x2cc0b7811f0086 0x464023825700e2))))) (q (q (q (q (w 0x1d0c28f8e7080e3 0x11c42aa8a6f0b0e 0x251c4a58b0907c6 0x132c26e84d103ce) (w 0x2cc386811900e2 0x3b0a038c04704ae 0x10c4ad85d11066 0x122c1e040b7929a)) (q (w 0x4660238071016e 0x11c0388df9016d 0x1c439280b683cf 0x15c13e4227808e) (w 0x35c26483e700af 0x19b4364893b1152 0x69451e8377044e 0x1d1c1c4811f01ba))) (q (q (w 0x79c211848d0e86 0xf0438581191856 0x9360238071016e 0xf144be8cc50f9d) (w 0x1c1417781c503ba 0x7742ea425585b2 0x20643e6886112fa 0xa942ca8255102a)) (q (w 0x199449d8953052e 0x100c37186370cda 0x101c26183d907ce 0x250c1be81590992) (w 0x10c1c48293049a 0x24f4382837102de 0x1d0c35386830e8e 0x30ac0f38423091a)))) (q (q (q (w 0xf0438589570232 0x4660238071016e 0x7140eec6ef1721 0x4a4077800b00d2) (w 0x261c3e689770f7a 0xe5c4188833106a 0x10c4ab87050232 0x1c44a6837102de)) (q (w 0x24d208cc93d008e 0x396415e8947174a 0x34cc2968435167e 0x34547448e8112a6) (w 0x125439381190d46 0x2dc1e0894d023e 0x386208cc04700e2 0x1e7c1e4823303b2))) (q (q (w 0x21043b68c791112 0x79e44c88971136 0x2c05a84fb0a9a 0x2af42b8813712ca) (w 0x4a42508f2f01de 0x25dc3de88a7024e 0x20cc41a88390f9a 0x25640bf839b1062)) (q (w 0x24f41e084ab0232 0xdc40b78043002e 0x4660238071129a 0x1c405b848b12b1) (w 0x15c4a34233808e 0xa5c158887f1552 0x1994364893b12a6 0x1d0c113866d0cd6)))))) (q (q (q (q (q (w 0x6941b8816f0466 0xb8c4a6838901ba 0x256472a84ab0e1a 0x47c03880b70232) (w 0xdcc18d4057808e 0x1e4c02483d11286 0x10b400780c50f62 0x3cbc07c813d011e)) (q (w 0x1ef409381290942 0x20d440f87cd12ee 0x15c1cb88311066 0x10c2558e5500ce) (w 0x11c038837102de 0x15e4ac811905c6 0x4a44fe80bb06b5 0x1f4c4bc8f2f01de))) (q (q (w 0xa9443f887b0f0a 0x24ec625829f052e 0x2fbc31b866d12a6 0x2dc1b8816f0e46) (w 0x251a062c04700e2 0x21ec765897913fa 0xa7c6258b09126a 0x34cc49d89531692)) (q (w 0x89c31b866d0cca 0x1c3402380b7018a 0x13cc4ab89590232 0x252c038849501ba) (w 0x252c0d6805707d2 0x11c0b7804300ae 0x1834686856e80af 0x2e9443c8935114a)))) (q (q (q (w 0x251c74e89531552 0x316351849514c6 0x29b40478c4b07a1 0x1ef40938c471e5e) (w 0x20d440f87cd12ee 0x24d449d88311066 0xa4c15e82b9072e 0x250c0338535018a)) (q (w 0xde41b98b090e86 0x15c51286a31a2a 0xdc40b7804312b2 0x11c03880b7129a) (w 0x15e08c870d05c6 0x24d4169826f1c55 0x364c04586830262 0x14d42248b090e86))) (q (q (w 0xcfc25780b10026 0x3bc4e98573006e 0x219445381291e5e 0x20dc41c87cd0f7a) (w 0x1ad41cd8833106a 0x2dc08c870d00ae 0xdc40b78043129a 0x47c06e8071034a)) (q (w 0x1b8a02bc389008e 0x1a7c21184690442 0x1c3469f82ff1a22 0x1c3417f821d1b06) (w 0x21ec4bc85ba80e3 0x254c2ca83bb0942 0x17a430b8613128e 0xdec58482bd119e))))) (q (q (q (q (w 0xc3449a813f00e2 0x159c12e407180ae 0x8c425040b7963e 0x21e41888129188e) (w 0x11fc240881f0fa6 0x240448689070dde 0x250c033872115b6 0x18dc05b83731612)) (q (w 0x10c00b895b00e2 0x15c09f804702de 0x159c4ab85290d6a 0x18344b740718d6a) (w 0x24d403886a3158a 0x1c602b813f061a 0x252c7368d6d1895 0x2c2c05885350aaa))) (q (q (w 0x114a05bc70d0602 0x4a4623829d085a 0x243441d87d3073a 0x19c6198c630cf6) (w 0x2dc1b98b091286 0x2de4ac816f0086 0x31638684170601 0x155437c86311ce5)) (q (w 0x312c24d894b08f6 0x466288851f0846 0x27ac4b9868b03b5 0x3f40808041008a) (w 0x1f4c2d28129188e 0x5bc021887f10f6 0x1444211861f0232 0x255c38687230a3e)))) (q (q (q (w 0x70c49d8959067e 0x2c2403383731286 0x1c405b895b018a 0xc3449a8567008e) (w 0x31602b813f01ba 0x16b437c80990925 0x15542a88ad517ce 0x256c0628b9f0e86)) (q (w 0x11c24a80dd016e 0x24d409f8d830e1a 0x1c602b8071061a 0x5bc021867b1e0d) (w 0x256405bc30d126a 0x7bc25e8b9c818b 0xc3449a80dd00e2 0x1c602b813f0e1a))) (q (q (w 0x36140e186531275 0x185c309894712a6 0x6a46d84119926a 0x3c4a1808b1a92) (w 0x4a41b98141006e 0x1f4c2e48b4b11a2 0x2434627894b103e 0x11fc240847d1202)) (q (w 0x18dc56d871f0dde 0x4fc6c181190dc6 0xe2408f81a5126a 0xa4c16d853512ae) (w 0x11240218833073a 0x5bc2e888a30ae6 0x253406e830d12b6 0x314023805700e2)))))))) (q (q (q (w 0x31602b804712b6 0x2a7201ec03d1e65 0x16b419d411988e6 0x6b63868a9b0e8e) (w 0x2b920edc9811819 0xfa476589470bda 0x2c240ed84f31296 0x34cc4a98595035a)) (q (w 0x1c9431b86650cb6 0x24d44ab849501ba 0x14d476f8570835b 0x6b44ac8d93054e) (w 0x10c06281c31276 0x1c34186893502de 0x15c038894d027e 0x20c37040c5808e))) (q (q (w 0x6b6351860d057a 0x25b420980d309e5 0x183c2508083076a 0x20cc4a38977005a) (w 0x256419f839d0522 0xdcc5848943035a 0x7bc56281311b2e 0x374038894d018a)) (w 0x11c0b78043092a 0xc3449a813f0e1a 0x7180ae 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224852409729028),(6,190836765883382886377732596499514268692828382866685977),(8,1950096022852141061),(11,1040449),(13,16624611794784794387357705),(25,13423091849),(28,66498742336049359281422377),(30,999917878961954856),(31,84628386437721898168295441),(33,46733606772761),(35,9408222319298352480281),(37,130307833151629),(38,19932356668),(43,77380660677655565533904921),(46,222654191878160),(53,10478020876784850149393),(56,77380660691177359867871257),(60,126940162754778232313184264),(66,12819243169),(73,77380144857950869198864553),(77,132507057872940),(78,135255098056851),(79,117661972979867),(82,14295515293),(89,76165462874981133516513305),(91,37783101209959526348070937),(111,38386973832962032150175769),(121,11275608201),(122,119308287082633),(131,1085497816955584556),(140,77380144848939819975647377),(142,118210252169363),(145,77380144857962414540955849),(151,102815008776220),(152,127005875314838),(155,1585320401054195735),(157,1720444884563009567),(159,100059920670745),(161,842268798232952860),(163,104465886756966),(164,130869688240410236721250326),(165,97318457319579),(170,59157542089216054707477727540804730884),(179,26297272802366331422171161),(188,125902470914157),(191,34155733468816079336177681),(192,19344510362924130330935312),(193,29016581061176261829951504),(196,255046176052557030302132092969),(202,33851730937318615227285520),(210,1008911880453062808),(211,70125888860401651118424166),(218,132507057627180),(219,9076779986645838782627),(220,5172640920948257372057245400391837),(223,31243388971758366619281688513010464583153340842069),(226,51509978416033109481407974467386343428),(238,1531277205324587033),(240,11584834534455804010531),(242,1837537374759501869),(243,562204791857310457803250873429058618785796),(256,8892326057257448579174),(258,31243054494586191749158138855096199735238369419268),(262,13134590743870720811049),(273,4612172460519162789913),(282,462798642264927643077281110787737751052304),(283,52174612629486409095711725292586401796),(288,15237582626915535536175),(289,12618577296968697438233),(291,129205569806511),(292,129205167022108),(301,1237032),(305,1085493419445952713),(310,131403183644839),(317,128452426897000134244384806),(321,633902075796053851399440351440),(322,100067035119783),(345,131957436235947),(346,122105640140007374858846224),(349,106114751733918),(350,132503030800542),(352,7121285486199130292377),(355,9445818460806594273425),(361,1080969475564863656),(362,8855234388183685071007),(363,1135039063399366828),(365,37782510954692559606382617),(374,11437260579666835849238),(378,107599010140682712871411717),(388,309516143387694676285791215654),(400,86316025356347),(402,77380144857966262831390878),(415,7583834161),(418,229256563531805),(439,154487222870041),(440,123151275696153),(447,70125372288515545213771921),(448,104466155413667),(449,327708),(450,12949938620908582281220),(453,1876008),(455,15504007381),(456,38825129235623703467079932898611558949924198563844),(457,140204712927389),(458,9445872504003868008653),(488,3501334063606262694055103079482448037181259780),(489,111225344864159682825560109),(490,68916889258322026468835528),(496,3763523139640452431888),(502,4686035998007800537148),(505,14093884494342120677423),(506,6510933288656862583106005081890857),(507,93696436957031684236566569),(514,100066832949305),(519,70126110225840184923570312),(522,9408979008708549238941),(525,222658218901580),(531,140754468642860),(532,140754468856026),(536,15495751454661412421644),(546,114858431177015927268179997),(549,2804112281281264459785),(552,274854729019146898384798203934),(560,33853465088905123471802384),(561,15237474508084322050083),(578,14647120165776485146642),(584,135255299997915),(587,126941380519152061321445424),(600,89464680070537569198481446),(608,999917878962077846),(611,1144019321196298385),(617,7261949420227588158694346490978342),(624,1196076),(639,1860038329258098714),(643,104465886888022),(650,140204713058461),(658,263420966445077572641792163427046492978932080544587805),(660,16979460192),(663,1135030266232471708),(664,9298154428528259072029),(665,111225861386506195044180016),(671,1967611635297845671606734394155039),(674,9408978974065946009661),(676,1022565072027804383796517068825),(677,2080833),(689,1062976521022054601),(692,13208364209366676987945),(703,1878054376632369177),(704,107599010100150317097787460),(706,1253416),(708,591793069672302851552785006640),(719,14905446649199623692322),(722,10478043400830099603481),(724,1053962173867958469),(737,186923084349525),(740,118210252169385),(741,886403455877045606088843010118),(744,27986460732),(749,77077544396103195135762582),(752,1071984270166769830),(754,140200283398314),(760,1876181),(772,12987079838376353071129),(788,15237506060223909740586),(796,1603343596932366437),(800,1603340298196131885),(816,130307497607341),(826,138554573095021),(832,18777536198219978954535994059783323665),(842,7969961829224621981798),(848,1384476),(860,111225861386506744800010320),(864,111225344864155832655675433),(888,1945619916787433522),(904,2393579379407392388913846813081641),(918,8892299027961089335398),(923,999917328065290402),(945,132506788896870),(948,147891428212812),(949,216056316706820),(950,218255339962372),(951,47189135462065029008588937867175264260),(952,220459195646028),(954,164384102629452),(955,1932081624342659077),(956,1896052827323695109),(957,2892119),(958,3481897),(959,217706389553168),(960,3514653),(961,213858098855952),(962,3547417),(963,139104396091436),(966,3252489),(967,562999987106652220),(971,3350797),(972,1062181872851422762905601449992),(973,215507366297616),(974,4685981958111746170921),(975,220455168622608),(976,46527969795707080394128591874676695048),(977,224853215133712),(978,15237393441090730926099),(979,15385025937727857934371),(980,15680173842907210760227),(981,15532599890317534347299),(982,15237451985138181521443),(983,15790854307349468069923),(985,1327132),(986,4685896365526550503462),(987,3350807),(990,3449113),(991,4990067029030210091113275831541845),(992,14056815318527750881288),(993,1711436585461653564),(994,3219739),(998,3416349),(1000,102816619552941),(1001,3547421),(1005,1932095923296051226),(1006,1945606722178138138),(1007,125908779753644),(1009,15938482335024872701994),(1010,1878065922376876082),(1012,1335340),(1016,3449129),(1017,1004422576154566802),(1019,3547433),(1020,3186987),(1021,3219755),(1024,3350827),(1026,3416365),(1028,2580781),(1029,3547437),(1030,1896080320886358066),(1031,13208440776058035019846),(1032,14093884494345341984823),(1033,2393542227604802178607948161531912),(1035,3449143),(1038,3547447),(1039,3383611),(1040,3416379),(1042,11843246592867656998929),(1043,3547451),(1045,995382389537726610),(1046,3350847),(1047,1040437629076840592),(1053,3547457),(1054,3187015),(1056,3252549),(1058,2875661),(1060,3252551),(1061,3285319),(1062,2679079),(1066,257518127675706450706294145032),(1067,3514697),(1069,33854018603831622046941230),(1070,217710416576588),(1072,3481959),(1074,3481969),(1075,3514711),(1077,83567246254121),(1079,3318097),(1081,3006801),(1084,3449173),(1086,3514709),(1088,3383639),(1091,3800421132487614603289),(1092,216061149134924),(1095,3252585),(1096,13208332683067693391913),(1097,12617996332616766644249),(1098,38387563989156953713926185),(1102,132507057733676),(1107,3514721),(1108,120409074008211),(1110,72845197015620544632070284),(1113,3416421),(1114,3449189),(1115,3121509),(1118,13245271212161739063344),(1120,3449191),(1121,8191327264458147430550),(1125,192967377928208),(1129,186922882998291),(1130,11437553315291949621286),(1133,90673421238057828771667985),(1134,130307900006554),(1135,1744924),(1140,327704),(1144,31133566493744192247332914),(1145,8818030112624548962345),(1147,111225344823623436009480237),(1148,3023145),(1149,10957874945921974403120),(1150,111225344855152482161369129),(1151,3763460089245669244944),(1153,309517654397539374763851620377),(1154,93998336303003415255498774),(1160,1531272257522442245),(1166,314463368523486144181328592904),(1169,34155881083312061513179161),(1170,12482699315),(1171,38387564200851425303306281),(1174,37782658542144952042070041),(1177,11437427216151650689062),(1179,16624242828369326241873924),(1180,89464347826474012186451973),(1183,146090526637718666236546646020),(1184,7896044164967907401751),(1192,127006345191587),(1194,15975132587005468393480),(1200,8449599696438547857609),(1202,12987016787981637361696),(1204,139103926198429),(1205,1022576860198207726905341501467),(1206,1384594),(1208,1135036313546424476),(1209,3911115109376611991556),(1211,3416405),(1212,3481957),(1213,16624242828372074685399044),(1214,703167775667238447381385289744),(1216,128658297356515),(1217,125355869667475),(1218,9076834012795984167062),(1219,3383607),(1221,2576083919175749546769181778845718),(1222,3383655),(1224,4058770141607484645417),(1226,3416445),(1227,3121473),(1228,21542969404),(1231,217897094246444159215677415446),(1233,8191210140627843072027),(1234,487303957775044286251988678992109318160400),(1236,1860051523867394098),(1237,68626385329632782282582835457035796535),(1238,3121467),(1241,9076798002144061595846),(1242,135255299997911),(1243,886400735498763035597200613417),(1245,3449175),(1247,7748194939520982107760326575636496),(1248,3137847),(1249,9076798002144061595798),(1250,1876114),(1253,100065961246871),(1254,1531279404482338889),(1255,1744936),(1256,3383679),(1257,12986944728738331893789),(1258,3137905),(1259,74357461319993474833236079),(1261,9076770979996407218326),(1262,12654862782119964491784),(1263,4612122919274195419168),(1266,360488),(1267,1040449173949014168),(1269,3911115109377417396240),(1270,7464206541237527728241128952430622),(1271,14093884494344268242999),(1273,2548009),(1274,38387748641266718558634016),(1275,77380144857964063808299177),(1276,119310501748822),(1277,119310501748832),(1278,13134568225872584286281),(1279,2393542236975084175347634990661640),(1280,140754468774061),(1281,139103590523037),(1283,1876121),(1284,1745069),(1285,140754468872365),(1286,3023205),(1287,34155881083312061513310249),(1288,4612172440175714344972),(1289,812119194395164532798566768648),(1290,84628386370167903757770777),(1291,2924885),(1292,106115691405456),(1293,140750441808031),(1294,12986944725439259844633),(1295,1711436584656011309),(1297,2679063),(1300,140200014766233),(1301,1062977070912282820),(1302,12550676639),(1303,8892375574860164022408),(1304,1107991623756079254),(1305,140200283398294),(1306,1720444883154165822),(1310,140200551866512),(1313,8523395679382683590806),(1316,8707908163813708046537),(1317,1744940),(1318,11437553315291949621270),(1319,3121493),(1323,1745065),(1324,70126220906306276448059542),(1325,1144046262788399291),(1326,128107467563177),(1327,111225344855152483302383633),(1328,131403519107230),(1329,77380661380308376332140718),(1330,132504104607902),(1332,3121463),(1333,688168),(1334,84628054252205136379322373),(1336,9076883580983483097286),(1337,97318457319582),(1338,14832353435),(1339,106115422937242),(1340,37782916652444047859122208),(1341,1384532),(1342,89464311009555305910837273),(1343,32644797613768524266078249),(1345,37782916652443498103365680),(1346,38388006945223344514359351),(1348,93695551328666912121307177),(1349,1040457422434017446),(1350,118209782268057),(1353,107606942240636058320150605),(1354,3514649),(1355,93696104717478324525719593),(1356,128462867983860224796344405),(1361,84627943648310134728556569),(1362,693275741587213894793495289881),(1363,118210252169369),(1364,1531279405153427529),(1366,12987512183940648140832),(1368,1286228),(1371,13134590746619500208201),(1372,2924841),(1373,118209782268051),(1374,12987016787981637328928),(1376,688156),(1377,257511175429789351718416547848),(1378,127006345191593),(1379,185270796533776),(1381,12987016787980630360089),(1382,14056905430107817787460),(1383,106114751766686),(1384,1875996),(1385,93694961032856553415655449),(1387,37783101313563759798091824),(1388,4612082381929344098333),(1389,4612172455571360464956),(1390,9076766473646993752159),(1391,16624427273292065200537604),(1393,3800475185030400983044),(1394,32644834507279763577151561),(1395,4612172464368527048755),(1396,15237474508084322025507),(1397,38387305919409498479771664),(1398,22885146684),(1399,562998337637859388),(1401,16980344941),(1402,1785012995462407642489164067422216),(1403,8560194570494699421849),(1404,84628054391824972708519944),(1405,28186746988),(1406,1085478022457639057),(1407,131403183644834),(1408,633902075796053850299727372496),(1409,111225344855152483302449200),(1410,103367511405016791560798230),(1411,767561209928672056132652630020),(1412,140200551833744),(1414,93698798140271469724581929),(1415,106115691372688),(1416,8560284664479895593158),(1417,9076793500193768792262),(1418,15504023767),(1419,9298154425228448768153),(1421,77380144830936419401334960),(1422,1107989974220136617),(1423,4612172455571494707260),(1424,186922883014741),(1427,12550750271),(1430,69823915659915026832359586),(1431,1153027619291398207),(1432,9445818464105129156753),(1433,121510733267131),(1434,8523395679932774949014),(1437,38387305910397901178519568),(1438,8670825501387631329426),(1441,129205368479917),(1442,8191327264457341984921),(1446,15532626915214236131336),(1448,1108003718585311379),(1449,1148548761762881719),(1451,8781695141208057897161),(1453,108203546837467422882455593),(1455,71939646596774211337511113),(1458,13134590742770135670829),(1459,1327261),(1462,107606942218118060183322709),(1464,5679292583093809250455823604457476),(1465,360476),(1466,89464679944436779632107545),(1468,170979897286681),(1469,1720444884228038718),(1470,61147063951932887628704169165414842398),(1474,4685981958111478079561),(1475,100067236446375),(1476,131403854708903),(1477,74357498236005667501949096),(1479,116559172567192),(1480,1531277205324840985),(1481,4990042279600924153621894797738136),(1482,1860056472676524126),(1484,279803768465896887926399508505),(1485,117658348617879),(1489,1878056576460955721),(1490,250093207523047756379608817689),(1491,33853834064321745101848592),(1494,141304359002208),(1495,141304223744096),(1496,1720480069539774574),(1497,15235047526),(1498,139103993372892),(1499,8191345279406278180960),(1500,314472437459624837383008534576),(1502,1153054008711504032),(1505,17047404663),(1507,8389140541),(1508,118790096367881736891875413),(1510,14093884494345543311407),(1511,14093884494344469569567),(1512,15237582615369187237914),(1516,14905536726140376105006),(1517,1531272257522507853),(1518,7748194941032360815279387865464908),(1519,12987016787981636968465),(1521,1765480877145907216),(1522,1153027620230922289),(1523,139104127590618),(1524,84628054252205136177995793),(1526,89464347826476211410968584),(1527,1153060609002873052),(1530,118209782161510),(1532,500914421643819637894367853433639535886352),(1533,140200686051494),(1535,89464347826477860678475781),(1538,1783461189653897241),(1539,6287839149721668752245907385352196),(1540,89464347826481709439066147),(1541,983013855540413912530955739154),(1543,1603340847951945763),(1544,208915598811213),(1545,140200686051478),(1546,7932969250889076678816),(1547,14093884494345543704638),(1550,107606942200102011533959173),(1551,15385052987366256058373),(1552,1071984270166646947),(1553,8892402627246401446051),(1555,1067482317055287450),(1556,3726688208735562776580),(1558,59489889687644719326815724927050891286),(1560,84628054252200738265702408),(1561,208915598368797),(1562,10920972448373055807529),(1563,11031657420266587078702),(1564,209462871367748),(1565,135255098613907),(1566,1783460091014864912),(1567,9335106469518751998149),(1568,38387564200828335626313769),(1569,1896074823731028036),(1570,38386973832960382882734105),(1571,10478020882282341179417),(1572,12987016787981435609105),(1573,186922815889433),(1574,563009332955488324),(1575,4612172460519162675225),(1576,8523368657784315240595),(1577,232759024658453856363122933785),(1578,37783101295536165806776361),(1580,881516070650809631075870515241),(1581,217903139613466042903239507976),(1582,106114550341789),(1583,13134644787616005505069),(1584,1153054008711422112),(1585,4612082381928404574237),(1586,4612140935321771122748),(1587,38386973832960382815510553),(1588,1720444884026662999),(1589,196271215050812),(1590,1607853793226489901),(1591,4612154448320548798509),(1592,9445818439365110898848),(1593,2892057),(1594,37783101322573159686701104),(1595,10920936402533539455001),(1596,216057726263300),(1597,34155954888286810734436393),(1601,819743653069250706),(1603,38387305919409498479984711),(1604,1144045712696983723),(1605,7969898772228406386757),(1608,3984951636815646367785),(1609,72846488485888830138253452),(1610,7261360160768445546277880891457540),(1611,176480005750844),(1612,1085496718316232877),(1613,14093884494344469831742),(1614,1715936335791538226),(1616,314470926117851349313292787760),(1617,140754468872421),(1618,84628386433218299480481817),(1619,2393557092557860895834081910267926),(1620,107900798693559874546376729),(1621,186923621195844),(1622,267426182052032283734584959017),(1623,2810197),(1624,4353854988144777797702),(1625,1153027618821636241),(1626,4685981960860659916848),(1627,65289373713512167852130448),(1628,140754468872405),(1629,111225344864159682825420845),(1630,886400735498763035597200875593),(1631,767547911855336759653988171780),(1632,103370499912668569821437974),(1633,1589840494832918615),(1634,15532644954354441953348),(1635,6937351636593147726148268479406105),(1636,990910679707459780),(1637,4612172462718387396676),(1638,103367511432038939215175750),(1639,22971287808256118655918084),(1640,71335183677961896250147016),(1642,125359158362309),(1643,74356907868128918665347224),(1644,96718677547956825762431021),(1645,38387564205356125449076774),(1647,12986944728738331598873),(1648,562998337772101692),(1649,38387564236874176417480720),(1650,3800484190580992712742),(1651,32040113316027771239383056),(1652,115154538146259426014183446),(1655,973114566983012863045458378756),(1656,360472),(1658,89464680079549716792418342),(1659,12986944728738130296857),(1660,4612172462718387396681),(1661,1531339878292955161),(1663,4990007617582793537179848369430674),(1665,27985420348),(1666,609121812370690471340079358000),(1668,10330901809199625478152),(1669,229256563884092),(1674,1153061708514517151),(1676,9076883580983483097254),(1677,1085496718316462281),(1679,1139543212379906244),(1680,108203214755541699262816303),(1681,1153061707843117231),(1682,886403455877045606638934573094),(1683,12987079847173117632585),(1684,12987079838376621965344),(1686,94902964501753399024525338),(1687,84628386370167903757795353),(1688,1139543212782469324),(1689,139104396091610),(1691,127005875265686),(1694,9076883580983415718054),(1699,135801967747167),(1701,9076667379610173989008),(1702,8560194582591138570249),(1703,11437553315291882373142),(1704,4686036006804967432230),(1705,1878069770868719661),(1706,38386973832960382815485977),(1707,229256563482653),(1708,229254013558809),(1709,13208440776058035019814),(1710,1603343596999467109),(1711,118488824206716455900004368),(1712,1603350194404778085),(1713,1153027620029784240),(1715,693320777689975230534252699656),(1716,1745058),(1717,15053106174030913511514),(1719,4612194984565821710396),(1720,563012082741321788),(1721,130307430449349),(1722,14093884482798926389303),(1723,1711436584656052269),(1724,5192925808548235067940539735605422),(1725,24764194924),(1726,1603340847884836905),(1727,1711436585461317677),(1733,309519165960682791220285775897),(1734,2924887),(1738,74356870952116175569674390),(1740,13134550210374361849929),(1742,999917328065290387),(1743,1724947383538122797),(1744,9076870068535265927331),(1745,1327255),(1746,968380035039084688),(1747,1616862092798517310),(1748,1053948428227543194),(1749,140754468823269),(1750,855784545655677080),(1751,1107991623756079270),(1753,8633945524040033910938),(1754,1603340847884836937),(1755,14160674900),(1756,534854781217969167059611959432),(1758,140754468823213),(1761,1144036915731415198),(1763,242662544862056434120058617881),(1764,563003285574426684),(1765,186923486994517),(1767,89464237222579010602868744),(1769,1153061708849987647),(1771,132507057823962),(1772,562997787881971772),(1773,25993897577256564964868112),(1774,140754468872427),(1775,1153060609002807453),(1776,130307900031163),(1777,120409275457693),(1778,1417362),(1779,27985420396),(1780,309516445619293715474005065773),(1781,693275741697817789794676293649),(1782,1720444884563509295),(1783,4612140914978322751500),(1784,9335038892430503157900),(1786,869297544165146778),(1787,141295700803680),(1788,17181941965),(1791,2793769),(1793,37782916652441848298971168),(1794,2580791),(1795,93696104703966974746763283),(1796,92366024007753),(1797,9076798001593970114583),(1803,1044962120432017571),(1805,22885146732),(1806,37783101282029766649200713),(1808,14647039066893768007684),(1809,869299193499590809),(1810,96718677764131256136867865),(1811,96718234826099057001693225),(1815,1153060608130318533),(1818,747653619948109896),(1819,109957136162841),(1821,13134590746619500314665),(1822,13134617770966043172905),(1824,128657827537100),(1830,8227810860160101351456),(1831,77078097884011944036024486),(1832,106389051217823866460577821),(1833,100609542119447),(1835,77380587593335931865243849),(1838,633898146455031147735266369681),(1839,135255299866787),(1841,479138676391006790312927478226269904289808),(1842,135255098581205),(1844,135255098581139),(1846,15436791927),(1851,118210252169378),(1853,905319193217540233),(1854,13023694083003829846048),(1858,77380144857966264442298513),(1859,139103926198300),(1862,106114550341785),(1864,77380144848956864553558161),(1865,119307280056392),(1868,77380144857964063808282799),(1869,1327257),(1870,77380587593332083373277384),(1871,314474553079782138634568073261),(1874,12618144956902162473030),(1875,1783461189653897245),(1878,9076653871010919243926),(1881,1253404),(1882,1253460),(1883,16510632098),(1884,1384601),(1886,846789374619841371450957774870),(1888,7895778489426351136828),(1890,13134644787066249257001),(1894,3137877),(1895,1071986469458714794),(1896,16510632083),(1898,116554742833239),(1900,59489240650537402473281080076882337830),(1901,125732122559045669837373448),(1902,13134550210374361849861),(1905,51509349559822499632578216524083494916),(1906,96718677547956825762406441),(1907,109958210052137),(1908,105565330546729),(1909,105565331456057),(1911,2292152472179321670604037929934880),(1913,1253420),(1914,732891938021731965830582026265),(1920,49183545353306575972219338839082270724),(1921,1876012),(1922,229400),(1923,1384492),(1929,1531279404549447757),(1932,15237542083521893777427),(1933,15348087416881559027720),(1934,465527381835863706676182555875416408768528),(1935,8892393620597372223599),(1936,1603340847951962213),(1938,196268731834436),(1939,8892402624498562048102),(1940,1286188),(1942,1384605),(1943,84628054292745779161538582),(1945,1196072),(1947,973114566983039885194119266308),(1948,96718234826097957221408785),(1949,968374536876777616),(1951,16577388646),(1952,139104396026049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478605 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc44a585550079 0x4fc03884cb09a2 0x174201ec057061a 0x3c0f340578e9a) (w 0x2af425084fb0a9a 0x49c04781450252 0x274c4b28ca5104a 0x1d3c1b8894d1e5e)) (q (w 0x229c02b89590166 0x20e43e689770f7a 0xe6c4188833106a 0x10c00b813f127a) (w 0xd144ad407182de 0x5bc1cd88330e9e 0x73457440838086 0xc0c49d876b1286))) (q (q (w 0xa40e1878b1466 0x8da014c70d126a 0x250c2e681f90352 0x1d2c18d81cd051a) (w 0x33d2059c70d060a 0xb4c127876f03a2 0xdcc58489430116 0x17cc4f686b70166)) (q (w 0x255c571802903fa 0x20c44c6881f0712 0x20dc43288350fe2 0x4a400580370026) (w 0x11241cd88330f9a 0x1032014c959067e 0xc143a585db0bae 0x8d418840b38e1a)))) (q (q (q (w 0x93c3b782df1896 0x2c244a1808b05a6 0xa409880b306e6 0x2c4a38449076a) (w 0x128407c84fb006e 0x14d40948abd0ae6 0x2c404781450026 0x274c4b28825024e)) (q (w 0x6944a68f2f01de 0x229c4ac808306e2 0x1f344bb80570f7a 0x20cc41a8839103e) (w 0xe2406e839b1062 0xb8c0b7811f0086 0x2dc6fb402980e2 0x1d3c4ad80170ace))) (q (q (w 0x15e023803d0052 0x24d406e8aed037d 0x652041c371061a 0x4a4623826904a2) (w 0x1bbc40f87d30622 0x30cc56c8901121a 0x2b143668082816f 0x2dc4a1837316a6)) (q (w 0xe742b9844900ee 0x20cc44188a30a6a 0x1d9c2e882db0d6a 0x5bc021838912b6) (w 0x1c4014830d126a 0x9ea041c94d06e2 0x734341800d0452 0xc6c17f874b1286))))) (q (q (q (q (w 0xe7441b870d023e 0x39a006c16f0086 0x2de1e8854d070a 0x13cc2098a5d0815) (w 0xb407e80b70956 0x341b98b091286 0x3c1da85350892 0x3e40a084fb0076)) (q (w 0x4a425089d30ae6 0x25dc3de88a70b4a 0x20d441c881f0f9a 0xe744a388311066) (w 0x256449d833f1dde 0x2534041874d0386 0xc3449a805706e2 0x37403882e30052))) (q (q (w 0x5bc0218017092a 0x29e2006c03d008e 0x344ae40298c8a 0x256c5e3800d802e) (w 0xf63418568805b 0x282a023c7bb01d9 0xcb478340578e9a 0x1c6796800d1256)) (q (w 0x73435d859313ad 0x12c42fc85b912ae 0x280c57989531afa 0x32fc24d40838a56) (w 0x2d4a05bc935127a 0x14d405b85e50c66 0x20c211817f0ae2 0x20c44c38b99128e)))) (q (q (q (w 0x1fc441988b312ee 0x20e4453883710ca 0xe7c41a87bd14da 0x14544ac8043055a) (w 0x5f41b88071126a 0x10543858393129a 0xc844a14083805a 0x20e0068083018b)) (q (w 0x31438683730371 0x20c4a58205127a 0x261c44087bd14da 0xab41cf8831106a) (w 0x25341b8895902fa 0x10c24a83930a2a 0x1c449a802d001a 0x1c2c75685248107))) (q (q (w 0x3161b98b430fa2 0x1c3475680b31725 0x112405b8373018a 0x15cc1da80130a6a) (w 0x128453680ef13a6 0x261c4bb87bd114e 0x20c441988351072 0x267c1cf89470162)) (q (w 0x136c1568b9902fe 0x24ec02b854512b2 0x5bc191832d1286 0x37449a80831256) (w 0x1c4016800d0086 0x10e23d8adc805b 0xc8c4a1825b1465 0xb4186813f0706)))))) (q (q (q (q (q (w 0x3600b895d001a 0x15e49a802d94f6 0x3362038c6670dc5 0x602041c341052e) (w 0x6bc17f40b3871a 0x3160a680d8816f 0xbfa06cc5fb18bd 0x356c5bd81cd066e)) (q (w 0x12c20bfc98d13a2 0x285c4e641818546 0x1074210867e832b 0x8a414a8258834b) (w 0x1f4c40588db12fa 0xc9c3298721121a 0x108433e41ad82e2 0x1c2472741b9883a))) (q (q (w 0xc4413a8732837f 0xcb41d041db86a2 0x8fc6fa41e782ee 0x28646f0420598ba) (w 0x8c63298cf8844f 0xd4c18981410e69 0x8ce3878e648283 0x21b211ac4730dc1)) (q (w 0x18fc38c42379082 0x946199871e849b 0x2b3438c42558c9a 0x97664e872084af) (w 0x11f4449857f1105 0x25c18d42698a7a 0x9be1b78ca484d7 0xbca138c8a50c11)))) (q (q (q (w 0x3bd213dc6f1103a 0xa4647c827d8bea 0x9ee2ca81d704f5 0x174a10cc2af0431) (w 0x16fa0eac68b03aa 0xa5e32a825f085a 0xf1c11e88011085 0xa966858814853b)) (q (w 0xac607880951905 0x28d215ccc6d01b1 0x6641d942db9b3e 0x3ec07e893e8643) (w 0x286219dc3130622 0xcfe1d983ab0332 0x13121a0cc6d1d89 0xf5a064c48f0192))) (q (q (w 0x14243f94345887e 0x15cc03b821a868f 0x16da03bc17b003e 0x8e20bdc6450bee) (w 0x26b438d4349986e 0x37a21a9c31306a3 0x31c4c2435b89b2 0x21e4138436f800e)) (q (w 0xeb41b382ba84e3 0x22cc71e43718766 0x73c11587ac870b 0x3ec189438d8b32) (w 0xe6e15f83aa8727 0xe7e02f80811b71 0x36a21e0c16d0251 0xf461b08a7511ba))))) (q (q (q (q (w 0x2d921fcc81515a5 0x58c0744195832a 0x3f43d241638172 0x101e05e8ebc8803) (w 0x90220ac3291afd 0x4b4132424186aa 0x4b662e8205047e 0xecc102c2cf1431)) (q (w 0x28641cd4417875a 0xe6e20b819318ba 0xecc1d682c31431 0x10b673e8abc884b) (w 0x1b0a217c90b0e31 0xff221fc45b055e 0xa3c359444380de 0xd1e04b834688a7))) (q (q (w 0x78e1ef884d03c5 0x1b6221cc43908f1 0x136470e44798cb2 0x12be2e387148917) (w 0xf9a258c60512ad 0x171c30c43e78b8e 0x13c62e386b2897b 0x255a1f4c5c707d1)) (q (w 0x169c4ab45158b42 0x14ae2e389808a4b 0x255a29bc5c70d61 0x17744ab45458d46) (w 0x15fe2f189568adf 0x255a2d0c5df12ad 0x179c4ab45a38bc2 0x7ee2e381fa8b4b)))) (q (q (q (w 0x7e22d3c5c70d59 0x182c4ab41f98b8e 0x16b630389568b57 0x255a2e0c5c70c35) (w 0x1c3c4ab45cf8c1e 0x175e38489568ba3 0x255a0f7c1ef12ad 0x1a744ab45d98bb2)) (q (w 0x177635489568bb7 0x255a2efc6ab12ad 0xf8c4ab45e18d4a 0x7ce0f9895687c7) (w 0x255a0f4c1e912ad 0x7d44ab41ed83da 0x7c60f8895683eb 0x255a2f1ca8b12ad))) (q (q (w 0x30844ab45e594b2 0x180661189568bcf 0x255a2b1c56312ad 0x20bc4ab460398a2) (w 0x181e68a89568c0b 0x255a305cd1f12ad 0x346c4ab460d9a32 0x184e59689568c1f)) (q (w 0x255a30acb5712ad 0x171c141461994c6 0x186e69189568507 0x255a310cd3d12ad) (w 0x32644ab46239486 0x191e59a89568c63 0x255a327c95112ad 0x28ac4ab465d9c2e))))))) (q (q (q (q (q (q (w 0x19b656289568cc7 0x255a33bc5c71cd9 0x34dc4ab467b93ce 0x1a465c589568d0b) (w 0x255a34bce9d12ad 0x36844ab41318262 0x1a765af89568d33 0x35e2351cb1512ad)) (q (w 0x29c44ab46a58b8e 0xe3e1c789568d53 0x255a355c9ab12ad 0x6fc4ab4395872a) (w 0x8ce1198956837f 0xdba159c5c70565 0x171c644436f8b8e 0x114e2e384528d5b))) (q (q (w 0x191424586eb04ad 0x2b6a12bc5f70776 0x14d439c448b8dde 0x131667f84c48b8f) (w 0xdfe30b847306fd 0x1ac607c83370635 0x15c2359c4e5097d 0xcea35bc5410276)) (q (w 0x9fc0fb433b864e 0xb5e12782d68d8b 0x109419f818b159d 0x9fc0a68a728d9b) (w 0x263461646d1875a 0xd9474646e99102 0xc6a378cbbd0756 0x5341d747099432)))) (q (q (q (w 0x2b7a387c0d702b2 0x1c5607780eb02da 0x1a5238dc1e10675 0x15143a1474f89ca) (w 0x3261f180c88ecb 0x72c05780f10d09 0x2992078cf411306 0x1bc637881cb8316)) (q (w 0x3b23b9cca9156d 0x386c62547918f72 0x1e5618583f68f27 0x16fa3d8c3071c4d) (w 0xeec2fd87bd98d6 0x1f3e28a86f88f93 0x1f462eb85450e89 0x1f562588515037d))) (q (q (w 0x7bc57e8b0f0cd9 0x19b613f8b8683df 0x26a230cca650c31 0x1a0c2d247d785b2) (w 0x9464ca82508fc3 0x1f9e55d836503f1 0x335a3f5cf3f1b5d 0x5ea3f9c5d107c6)) (q (w 0x5ee1dd849f0dd6 0x1aaa096c12d0751 0xb2c57b46ab869e 0x135405e84b8904b) (w 0x17441f1857e905f 0x210e33885629073 0x2532276c4ed1299 0x65c4a6475d8eba))))) (q (q (q (q (w 0x1d5e3ab894c832f 0x25323acc7591299 0x13bc4a6451b8a36 0x1d7e3af894c89df) (w 0x25322bac5751299 0x14744a645238a46 0x1d4e3a9894c8a3b 0x2532232c4651299)) (q (w 0x14844a6451f8a3e 0x146628c894c8a43 0x2532234c4691299 0x15544a645798af2) (w 0x15462a8894c8aab 0x25322a9c5531299 0x155c4a645598ab2 0x15de2bb894c8aaf))) (q (q (w 0x25322bdc57b1299 0x11c44a6446f88de 0x15f62be894c88e3 0x253223ac4751299) (w 0x160c4a6446b88d6 0x139e273894c8b07 0x2532274c4e91299 0x6744a644e389c6)) (q (w 0x143e287894c833b 0x2532288c5111299 0x153c4a645138a26 0x63e0c7894c8a9f) (w 0x25320c6c18d1299 0x66c4a6419f833e 0x16462c8894c8337 0x25322c3c5871299)))) (q (q (q (w 0x16344a6458b8b16 0x163e2c7894c8b1b 0x157a297c5670a5d 0x159c2b0455f8ace) (w 0x11de2b384768ac3 0x14b23b3c5670ecd 0x159c0d1452d8ace 0x13ce2b384f28347)) (q (w 0x1d8227bc56709ed 0x1bf44ae45678ace 0x48e23381228ec3 0x2042426c70113dd) (w 0x13ac06448118e02 0x209630b88248193 0x7522e5c6fd0b95 0x1c044b541d58be6))) (q (q (w 0xc1e1838cac909f 0xfd2120c7010481 0x4e405943f58bee 0x4e6322842e8167) (w 0x9ea217c7050e21 0x1c140e2427b8e0a 0x1c46193871a838b 0x1642001c0030721)) (q (w 0x1b821c8c9fb033a 0x214e0328a650bc2 0x161c2c88151033e 0x217e28d872690b3) (w 0x161a431c46f0dc5 0x1aca43bc58b010e 0x1454524488587c6 0x14642c3488d8b5a)))))) (q (q (q (q (q (w 0x16a4204489f88d2 0x13b42a783e30c1e 0x14642c848ab88de 0x39ec2388410915f) (w 0x2336275855700ca 0x233e1f184e70811 0x2346238819f0b1d 0x2b3a285c50b0df1)) (q (w 0x23ae1d683b306ce 0x2ef247ac553176d 0x18c16a46f18de2 0xbcc4a0891e85ab) (w 0x5c4a248f991aa 0xc040638146921f 0x245e3f78b74818f 0x2c3a48fc5f11291))) (q (q (w 0x11a42c84929833e 0x24c60d781f8925f 0xc2c620493f86ca 0x11f4267849a9283) (w 0x1be0378182929b 0x2e005842b0091 0x8ca0c1c50f0845 0x121c442438f871e)) (q (w 0x175c3b248858ba2 0x67c16783ae8ecb 0x11e62ed8478929f 0x1be2425c84b1135) (w 0x3f409349519e7e 0x1acc2d588aa92af 0x1ace24385d107c6 0x22ae244850f12c1)))) (q (q (q (w 0x1d7c0cf818f10a5 0x164458883d690a7 0x139c1f18853119e 0x214a4afc46f0b56) (w 0x14242b0496188de 0x2c4c0c688f492c7 0xf340f884231cf6 0x233c2f186130822)) (q (w 0x11bc30785d107c6 0x2a9a0f8c5ab13f6 0x67407b802b161e 0x7d44664613819a) (w 0x3342f183e30982 0x1b820f8c1f113f6 0x185c43144c1857a 0x65c289858c90c7))) (q (q (w 0x63c0cf8064919b 0xeac5168ace919f 0x2e9a212c35d084a 0x139c2c348f59a52) (w 0x17441f18b1292cf 0x5fe389817e92d7 0x1b7a4b7c3e30c39 0xaea01ec861007a)) (q (w 0x25d61d583ad031e 0x3f607e810112e5 0x25fe587819f06e1 0xeac1d68a2d0575) (w 0x3f439784fe9303 0x5046718ccf0676 0x1bac0368bcd001e 0xa5c2df8c750dda))))) (q (q (q (q (w 0x37bc71e8641181e 0xa8c2fc8c5518de 0x274440f83290c92 0x1ae44ea8b7a8283) (w 0x162c21a858e8677 0x1cbe03381c48d73 0x26160c785570b1d 0x147e288851f0845)) (q (w 0x18624c4c5930b49 0x15443b246198c36 0x1d9650c83188c37 0x2ef46b18a2d14c9) (w 0x171421986d8931f 0x266e0f68a2e9327 0x36924cec75f18c1 0x267e3898b0f163a))) (q (q (w 0x168210cc01f0431 0xd8441549a18a2a 0xeba415c319063a 0x32ac76e49a79432) (w 0x45403249ab878a 0x73c3b541158e12 0x31e479b82ef016a 0x1c560e78714935b)) (q (w 0x29f24d7c69b0d79 0x26c61858ec51572 0x3aa4dcc3550e65 0xeaa037c0e900de) (w 0xdc44bf818f0576 0x6741d8497f8eba 0x1d42b649bd8ebe 0x12d24e4c9f5138f)))) (q (q (q (w 0x168a173c6ef05ce 0x12d60e682eb1982 0x1b624e3c9c70ae1 0x214c2c649cd88de) (w 0x2756237859093a7 0x11bc27a49d789da 0x26824ecc58d0b16 0x7a441c49a18ba2)) (q (w 0x11c42c841e99766 0x66c238858e93c3 0x279e238806493c7 0x6360cd818d00c9) (w 0x157a085c7c50215 0x1d7c4ac47c58a02 0x27b64fc894693d3 0x27be2ca85ed1b31))) (q (q (w 0x27c61ed8b051b1a 0xbec57e87bf12b9 0xbee587836905f2 0x27aa0cdc19b01ed) (w 0xf4a3dfc10101f6 0x27e63248d5d141a 0xbf418089311e7d 0x2816514854a9407)) (q (w 0xa2c0328e7b0335 0xf942d2419b85f2 0x125e2248496941b 0x4c649a825b0261) (w 0x251212dc3270705 0x15c4a2402d805a 0x25b250bc5851242 0xbf2067c2bb019e)))))))) (q (q (q (q (q (q (q (w 0xaec1b380cf043a 0x54c28640cf926a 0x24d4067802c82a7 0x1c72016c5851242) (w 0x163a067c1710f82 0x25fc4ad421d8a6a 0xbec4ac8d710a1b 0x96c4f8894715fa)) (q (w 0xc0c4a18b0f0162 0x2fec3b08daf05fe 0x254c0e1893b0262 0x2aec4a584d1038e) (w 0x248449a8a171e66 0x194c58f42fb8b0a 0x5c44fa47c189a2 0x1f044ad897f1a8e))) (q (q (w 0x29dc19b894304b6 0x24ac04a809705fa 0x248426882fb0146 0x2fec3b0895d0b0a) (w 0x254c0e1893b0262 0x3ccc55d894b038e 0x24d453d8935142e 0x1d7c6b8895885f7)) (q (w 0x25fe6d6831a85fb 0x27c61d4835d1285 0xec24edc4e313b5 0x28963af8a21919e) (w 0x285c60985851735 0x285c49a83690b92 0x5341d44a2780be 0xbec0f58c1300ca)))) (q (q (q (w 0x285c49a8369005a 0xd742e44a27944e 0x1db22e4c935142e 0x1a3c3bf89eb0786) (w 0x1ccc2de85390d26 0x2ba445a8bcf0e6a 0xcdc480890713a2 0x96c50f85950ca6)) (q (w 0x24ec4a9808d023a 0x7340e181c71e66 0x19c098876105f6 0x250c49a8a17133e) (w 0x16f6513895d0b92 0x336a2e4c75b0d49 0xf642e489590bd6 0x130c6ce84f70806))) (q (q (w 0x1d844ae89f50a6a 0x136c069848f0e26 0x47419b89211292 0x5c44a9822114ae) (w 0x256c1c181c71e66 0x4c42c289210b7a 0x7ac0e68a17005a 0x100e513893505f6)) (q (w 0x13cc2078ce5128d 0x87c1108a571292 0x252c0e681c712a6 0x4c42c2840307d2) (w 0xdc210fc93505f6 0x96c4f8422185fa 0x7ac10f88cf005a 0x70c49d8a1705f6))))) (q (q (q (q (w 0x884286402d926a 0x233c0e38953005a 0x285c17d81eb043e 0xc42016c9350262) (w 0x1a3c11787e3104e 0x70e48087208263 0xd4418984fd04b9 0x87e19b83a883d7)) (q (w 0xec110c2d90e35 0x2f4242425b8082 0x22d40a0425d8122 0x240448689071016) (w 0x19ea0a0c3290f86 0x1f1217dc4ab170a 0x31cc62442fd82ba 0x56c2b04351807e))) (q (q (w 0x100e29286f886e3 0xf8c34a83711365 0x13f63a987d086e3 0x7a20cdc9fb0335) (w 0x16ac41c41e98b9e 0x3322286c1f31766 0x167c4d445bd89c6 0x65c28e89d68b3f)) (q (w 0x13941b845c98ebe 0x1d7c4314371890e 0x1a960c78a648d27 0xeaa0a6c14d00c9) (w 0x370c2c846d18da2 0xd9c587808913c6 0x184c1d683b306d2 0xeaa309c19d13f6)))) (q (q (q (w 0x1a963af83ad0d4a 0x151a38dc3450825 0x1cc6398873306ae 0x3c623b0cbe3180d) (w 0x14d45db477f85ba 0x12042c081548fa3 0x1cec2c841558dd6 0x35ac38c4581976e)) (q (w 0x55c4b147e3849a 0x189c0d5834892c7 0xb6440881db0622 0x267e0d48ade8693) (w 0x2e442785410291 0x278e4f18a3c8173 0x1d82455c4ed1155 0x17441b847618ed6))) (q (q (w 0x25864b089d686e3 0x279a28dc75b0a36 0x233c2c585910ab2 0x14240ab855e93cf) (w 0x27c628c84a88a13 0x2dc250bc75d10bd 0xd5c05c4a2794da 0x2c432340b982d2)) (q (w 0x37e433e4a298a6a 0x25ca515c5250e4a 0x11643614a2d8b86 0x28ce016893c945f) (w 0x248247dc8fb16e9 0x18045064a3789be 0x28365d981f31e7e 0x3f223bce8508ed)))))) (q (q (q (q (q (w 0x28e61938d2d03c2 0xeb24d9c4e31365 0x8c251dc19d0eba 0x133424c423189b2) (w 0x22f645e8568947b 0x1ec24f1c9e30e8d 0x29e24cbc71f132e 0xa7c1844a3f82ee)) (q (w 0x290e162893a9483 0x55224cc1550931 0x21444bb88b3183e 0x13741dd885507fe) (w 0x12620aac0250bf6 0xeec4bb88b3183e 0x33ba24cc5fb09ba 0x1c041ab8be312f6))) (q (q (w 0xfdc4e0873890ab 0x7446924a45869e 0xd3c18841d18b3a 0x27446344a4785b2) (w 0x29460c6858e9493 0x2b6a03ac0750885 0xa8c74f44438666 0x22f62fc88bc94a7)) (q (w 0x2b7c14d868b0d75 0x24e410c8645181e 0x8660eb85f90616 0x27fa14dcbb30011) (w 0x2ecc74d468b89a2 0x17e44ac81bf14ab 0x75c0e685e912a6 0x186630c894494b3)))) (q (q (q (w 0x5f457a83310f65 0x1d3426a894512b6 0x25643958df70eaa 0x15243c84a5d9242) (w 0x5f605e84d502fa 0x13b42d489f10845 0x344a4817d0aa2 0x1d0c30383370c32)) (q (w 0x248405e8a5d0e8a 0xf641f1894b14b2 0x183437b8bb30b46 0x25644a381bf0a8a) (w 0x7344a985f90bf6 0x82410182070bd2 0x27720bec1d70bae 0x135405e8209040e))) (q (q (w 0x1f544ac85fd1c6a 0x7340be85af03ae 0x181c582891e8c0f 0x14542bf83d909aa) (w 0x2f438385e90bae 0x1f544ac85fd1c6a 0x7340be85af03ae 0x279c22084228c0f)) (q (w 0x1d5c44684ed1156 0x186434589488c33 0x82410380bd0c0e 0x177c2ee857f07b2) (w 0x17a42eb85150b42 0x38d43838947128a 0x75c3ea89590bfa 0x181e0e6817d0b5e))))) (q (q (q (q (w 0x18662c785591cf5 0x181c3c8ca071241 0xbac674460782fa 0x247e26689970e3e) (w 0x24ac01b8df11285 0x79c12f833902c2 0x20ec40583990742 0x210c24884228733)) (q (w 0x175c28a85a10bba 0x181c1c487670bd2 0x1f544ac85fd128e 0x12460e681d702fa) (w 0x145c49d832d1255 0xe543938a010846 0x1be23b3cbc712b6 0x3c25049978a06))) (q (q (w 0x25ec419880504be 0x15ac05f845b0742 0x23bc6668b050d7e 0x24ec1cc887f1116) (w 0x265c39186370ce6 0x1c1c34183950846 0x3b543b3853f1292 0x16842ee84910be2)) (q (w 0x17f471a82070406 0x14542bf83d90b5e 0x1f544ac85d70bd2 0x181c0e681d702fa) (w 0xf640bc891e801f 0x15fc2f889490e0e 0x1f544ac85fd1c6a 0x181c24887670b5e)))) (q (q (q (w 0x73428a85a10bba 0x75c2f4817d0bae 0x2fc007895a817f 0x6344fd858a801f) (w 0x14444a4800d1242 0xe5421188ab0aa2 0x355c49540bf975a 0x1ec428989431066)) (q (w 0x15446e9858b13c6 0xe66006892113f6 0xf3423286190825 0x108a248c9fb031a) (w 0x6345e384910732 0x167a1ccc00d1242 0x192c31d88310836 0xce416c8a830f62))) (q (q (w 0x80c10381d7039e 0x250c285831a8923 0x2f1c38384f90922 0x1cf42d78e3508fa) (w 0x3c05f895b0732 0x1f544ac85fd128e 0x16842ee85df0c0e 0x175c0e6817d0a2a)) (q (w 0x198a248c5e903ae 0xf342328bb70882 0xe6439d84910846 0x34490818d13f6) (w 0x251c00780bf12b6 0x177c3ea89590bfa 0x73428a85a10bba 0x5f40eb85e90bae))))))) (q (q (q (q (q (q (w 0x3cc2c040bf8c0e 0x108c21b84410826 0x13b4455888d079e 0x251c00780bf1292) (w 0x16842ee89590bfa 0x175c0be85150faa 0x17a40eb81cd03fa 0x11e42378cd0801f)) (q (w 0x13d205fc515083e 0x16342c88557140e 0x299442986630876 0x98c3af84690dc6) (w 0x1d7c6eb80bf0846 0x5c4a285e912b2 0x28449040bf8a2a 0x18dc4e2879301e7))) (q (q (w 0xf34421895b0cc6 0x12ec175873482fb 0xec44089d11676 0x9545088901008a) (w 0xe6623e87010666 0x2a449080bd0d15 0x168c1ec83991256 0x1984315895b1276)) (q (w 0x17a40e6863717ce 0xe6630f895d0e02 0x134405e847d18b5 0x16bc71a80a11242) (w 0x271433183b5039a 0x5f421183990bd2 0x7342d78e35128e 0x252405f85fd0bd2)))) (q (q (q (w 0x81c0eb81d30be2 0x3c4ae82090406 0x252c2e889b4817f 0x1e420bec1d70a2a) (w 0x2fc4a4817d04d2 0x2fe2f8800f12ba 0x24844548c451285 0x5f64ae8a07138a)) (q (w 0xe663ae85110e4d 0xf3e4ad8017128a 0x38d41e781c902f9 0x75c0e689590bfa) (w 0x2fc007895d040e 0x25144ad8f410b5e 0x5f6007895d002e 0x202c1e7c25b04bd))) (q (q (w 0x10de480890d103e 0x1246194834f0e3e 0x2934696813d0f45 0x207441385ff0f32) (w 0x223c399891b1232 0x190c32b885d10b6 0xb64380849103ca 0x17444a5413d869e)) (q (w 0x12ee4e886ab1aea 0x1f7c4a1813d15a1 0x81c0e981c91276 0x75c2d782090406) (w 0x25740be80bf09f2 0x1e4209ec6b5001e 0x18dc390450b817a 0x153c26184e319a2))))) (q (q (q (q (w 0x252c2e885e3091a 0x107428a80b10a16 0x24ac28981328987 0x142e1a7803704b6) (w 0x142c29fc1971255 0xd3c00b894504b6 0xfac6b48cd08a17 0x70442e888f0bfe)) (q (w 0x142c12f86370cae 0xc44189822f01f2 0x130c52688151042 0x200c0e4893b0652) (w 0x80c10385e9039a 0x10740eb85150b5e 0x1ad40be80bf09f2 0x25741a782d9027a))) (q (q (w 0xca4261456b801e 0x15ac7818987149a 0x75c10385e9039a 0x257409e817d017e) (w 0xed400844c3801e 0x18dc0f28663000a 0x3e4047850b04be 0x72449d83290626)) (q (w 0x261c40f880b149a 0xd3c2618901121a 0x81c2f481cf05b2 0x13e40eb82090406) (w 0x3c4ae817d017e 0x93c3ef4005827a 0x3c0c09ec9430023 0x250a002c0bf000a)))) (q (q (q (w 0x2b4412784910fbe 0x144ac8f030c9a 0x257410180bf02fa 0x368c3a74005801e) (w 0x20aa05fcbb30dee 0x14bc57f84291152 0xf8c4af8bb30b46 0x1b2c19f417d9072)) (q (w 0xf6449087250b46 0x14f42978ea51126 0x72624a8017128a 0x7242378853082d) (w 0x47c24a817d1296 0x1d920bec017128a 0x1c5426a850f1cba 0x97c12c8041044a))) (q (q (w 0x1c8448687851016 0x24844ad894b0ca6 0x25240558cb90402 0x75c0e981cd02fa) (w 0x82410182070bd2 0x17ec4a385f912b2 0x2514127800512a6 0x5f6007895d002e)) (q (w 0x252c3c284d50e29 0x80448680411242 0x194c3908def0156 0x1d7c3ad895b0a5e) (w 0x80c10381d703a6 0x251c2fc89590412 0x47c00289530bf6 0x3c4ae8017128a)))))) (q (q (q (q (q (w 0x22a4112882a8393 0x1c9431b8d3304b2 0x202c4ca8a1f12b6 0x7240be888b1106) (w 0x254c2fc89590406 0x251408f824f000a 0x5f6007895d002e 0x1c9469983d11665)) (q (w 0x5f4199895b0eb6 0x3c4ae8017128a 0x144a985f912b2 0x202412c417d849e) (w 0x16cc66241c98622 0x252c23e8ed51352 0x261c52680b10c46 0xb643808803100e))) (q (q (w 0x244c39c42019292 0x96c42d8aeb1042 0x80446d825f008a 0x140c28081c9045e) (w 0x18dc69984f90a22 0x80c10381d703a6 0xb642fd89470e02 0x5f44a18327069e)) (q (w 0x5c4a2875b1972 0x17e44ac800f12ba 0x1d6c392800512a6 0x17e44ac8017128a) (w 0x3c4ae800512a6 0x194c21b8a1e8393 0xd3c19381c912b6 0x2574101817d1286)))) (q (q (q (w 0x5f60028953001e 0x188a0e4c5db0845 0x12ec4a585350dee 0xca438082db0e6a) (w 0x261c52680b113a2 0x2a405e89208403 0x1d7c2e4895f1296 0x24044c38a4d0402)) (q (w 0x5c4a28329143e 0xe6c4a2420192a6 0xf8c2d14429802e 0x28d4399894b0d06) (w 0x1d7c38c890113a2 0x250a21bc017128a 0x1c0421b84290402 0x12d2100c9530ca6))) (q (q (w 0x14f426a8c690d06 0x69c4a544918e02 0x388c49089cb0922 0xc6c4b1810d14ca) (w 0x1c64480888113a2 0xd3c4a184290ebe 0xb8c3298201066e 0x5c4a28953039a)) (q (w 0x1d6c6ef410d92ba 0x5f4495810d12b6 0x251410385e903ae 0x2564007895d002e) (w 0x254c2fd89470bf2 0x1c9c4ad410d800a 0x2934702831282fb 0x69e16c834f0652))))) (q (q (q (q (w 0x3e40d3839b1285 0x12a0d3c017128a 0x1b8c09981a50c5e 0xc7416784730326) (w 0x90c4a4404b8e12 0x65c2e489d910ce 0xca452682db1036 0x69c0258943069e)) (q (w 0x5c4a28921017a 0x252c38b824f12a6 0x20e45d987b28097 0x2a408f804b034f) (w 0x277a025c17d12ba 0x8060b8853d09aa 0x25143e0894912c2 0x3ba16dc333002e))) (q (q (w 0x136c0b88d030f76 0x20e405f894912be 0x5c4a282db1296 0xe4216dc33312a6) (w 0xfb475a439188de 0x295441c894b0722 0x5f419982db1242 0x12c4958017128a)) (q (w 0xccc759404b92ba 0x252c055894907da 0x2ac20beca551072 0x5c4a2875f04d2) (w 0x69c4a542db92ba 0x255216dc92b05b6 0x287c21b890d05d6 0x194c380833302e2)))) (q (q (q (w 0x1d6c4ad817d1242 0x12c00b89450ebe 0x8242fc8959021a 0x144a985fb128e) (w 0x17a4103800f12ba 0x248416d81cd03ae 0x1d7c3ad895b02fa 0x75c0e6810d0096)) (q (w 0x251410482070bd2 0x2564007895d002e 0x254c2fd89470bf2 0x2a4490404b800a) (w 0x69c4a58c670153 0x1d7c0eb81cd1256 0x43600b89451286 0x240440f89d10691))) (q (q (w 0xd3c3808c330656 0x17a40eb8943021a 0x256c02585fb128e 0x254c2fc89590eb6) (w 0x257400b8945000a 0x2724731410d801e 0x1c0429e84ad0182 0x179426584a08183)) (q (w 0x251c060894b090a 0x5c4a289590ebe 0x2464453891312ee 0x1f9404880b110ba) (w 0x74c0e682eb05d2 0x246489870103ae 0x5c4a2812d1255 0x392060c6371276))))))))) (q (q (q (q (q (q (q (q (w 0x246c3c28209040e 0x3a6c490412d82ea 0x2f8c06081bd025a 0x81c37782f1066e) (w 0x24ec3af82c50e02 0x244444891b103a 0x1d6c4ad863f0ca2 0x16d400b894512b2)) (q (w 0x17ec025810d0b62 0x257400289530bf2 0x392060c5e9001e 0x127c4a440e582e2) (w 0x1e1407289210156 0x2dcc48989771236 0x18fc32880910182 0x81c2f485b10b6a))) (q (q (w 0x256c3af85fb0412 0x254c2fc89590eb6 0x257400b8945000a 0x188a048c04b001e) (w 0x123c18d89cb12c6 0x19c5758bdc8183 0x286431f86510122 0x74c10f83a9086e)) (q (w 0x12c49d810d058a 0x17a438085fb128e 0x1d6c4ad81cd03ae 0x256400b89450ebe) (w 0x257400289530bf2 0x9a44a54091801e 0xb8c05089210182 0x28244a48de512ba)))) (q (q (q (w 0x5c4a2875f074a 0x2e4449040e592ba 0x13c23f8977115a 0x1cd450c89491226) (w 0x108c10f83a91412 0x39404884f90a72 0x75c3af810d0c62 0xb142fd89470e02)) (q (w 0x5c4a2804b1276 0x17e44ac800f12ba 0xc72027c00512a6 0x246211811704c2) (w 0x286423982c70dc6 0x5c4a28631058a 0x124466340e59276 0x1ee44c3888113a2))) (q (q (w 0x14f426a80bd01da 0xebc06081611296 0x248416282e301ca 0x257400b89450d9a) (w 0x19bc04840c19276 0xb14060846f0dc6 0x257400b89450c62 0x24649d8de51276)) (q (w 0x2f456984d11209 0x12c27040c188fa 0x304053894881cb 0x1032086c70107b2) (w 0x13b42638cd50062 0x214c2c783af0b1a 0x1ce429a853d08de 0x245408685a30d06))))) (q (q (q (q (w 0xb8c06e8ad3102e 0x5c4a282c50e02 0x25744a1834f05b2 0x13244e885c6821b) (w 0x247407780b10f72 0x4b61a7870102c2 0xebc1c380d11b29 0x1a0c2f084db025a)) (q (w 0x2fc2d1894912be 0x174441c83e3091e 0x284490810d1296 0x7f4048894301ca) (w 0x17a40eb81cd05c6 0x17ec4a38209040e 0x2514025893b058a 0x2564007895d002e))) (q (q (w 0x13c00289530bf2 0x3e19b83aa800b 0x1b72025c34f0e71 0x30fc34b404f859e) (w 0x163a048c60b17de 0x214c072c3910a02 0x1682086c46f13f6 0x196c31585a512de)) (q (w 0x522096c5250ba2 0xd5c09b884f0276 0x2209dc9d10a82 0x252c06680c90d0a) (w 0x752064cf3f128e 0x26942cd8aeb190e 0x116c227853d0a82 0x2e542f9868908aa)))) (q (q (q (w 0x1f640c240cd931a 0x11bc52841498f3e 0x11cc015841282eb 0x6161998d5282fb) (w 0x69e37982331295 0x2c21584fb0ed1 0x49c2b8857300d2 0x1e0445380ef0252)) (q (w 0x24ea005c171152a 0x1edc0f240698cd2 0x756598893a837b 0x147a103c6671325) (w 0x214a104c7591bba 0x1c9a130c46f0b56 0x23f2104c7590412 0xa8c65d42c58c92))) (q (q (w 0x1ccc0e687e0858f 0xb6e4c389d111aa 0x1b8a15ac05d0569 0x24ea174c46f0c22) (w 0xd260ce82eb933a 0x84a214c09501ed 0x1df4188872104a6 0x205440c8821132a)) (q (w 0xca416c81d71512 0x8fe11f893a84a7 0x169a215cda71ab5 0x30e43904485851e) (w 0xcdc3978a188923 0x25ec42a82ec893f 0x7c5f644ad9bd6 0x12d665f8b90803f)))))) (q (q (q (q (q (w 0x12ee4bb88b316d9 0x376a261c9770941 0x9450e80cf08ae 0xb0e161893a88af) (w 0x24ea028c0511275 0x93c125426584ca 0xb4612782d08497 0x19f202ac24f00a9)) (q (w 0x93c33f44c7849e 0xade15b893a8a17 0x24ea297c24f15fd 0x2b3c49d42c18582) (w 0x160660a893a8ad7 0x22a22cdcc611275 0x93c169459f849e 0x169e1278db285a7))) (q (q (w 0x24ea2d8c24f1b51 0x93c13643818702 0x171e127898284db 0x24ea0d2c24f0349) (w 0x36f449d45e58c62 0xf4612783d08c0f 0x24ea078c24f01e1 0x93c16a460b91d6)) (q (w 0x1096212893a85ab 0x24ea30cca0b1275 0x93c5154325864a 0x6e612781b88c63) (w 0x12a2127cc711275 0x2472254c43d0882 0x1e4a325c30b017a 0x12643f746578c8a)))) (q (q (q (w 0x86610c82f28cb7 0x1182330c32b0e41 0x198205dc0bb0772 0xa2230c9950c8a) (w 0x31cc6524029855a 0x34ba156c1710c12 0x312a333cacb18e6 0xc2c137427184e2)) (q (w 0x23b44538a1c8cd3 0x2ee45be868708a2 0x35cc1bf466f89b6 0x17d465e41198232) (w 0x22e38d808a8beb 0x72e1d681cb067d 0x56602f8159196d 0xcfa01ac0350851))) (q (q (w 0x23520e5c1cb040a 0x19443904205902a 0x37b419980b2867f 0xfb451a8571138e) (w 0x32bc44940b38a7a 0x19f619987c08ce7 0x1b422f81db158d 0xccc100467f8252)) (q (w 0x28640cf84168403 0x115c37781da882f 0x24044e8881f15de 0x21e4469890b114e) (w 0x76e26f871d120e 0x79222bc1d71481 0x11a403841e58f46 0x5160a2854c80e3))))) (q (q (q (q (w 0x16442c6854f09e9 0x29942ab84f48d0b 0x1ea2345c5910b1a 0xd7432741d983b2) (w 0x1aae147818c8c9f 0x2814553819b1519 0x254404c89c48d7f 0x1745ec46cd8a2a)) (q (w 0x73434189888e2b 0x1c6e0c082c71c76 0x1c7e4ca86530e31 0x66459e824b0581) (w 0x7d40f980cb0632 0x36bc51886050142 0x1d3a065cf3f06ba 0x105c35242c1890e))) (q (q (w 0x185c11a44178ebe 0x1d7c467824e8e5f 0x1cee2fe8b02849f 0x1fe43c18c470479) (w 0x9dc0d58627107e 0xb1c12c88db078e 0x2ffc14b85bf0302 0x342fc864911ee)) (q (w 0x22cc40287cd065a 0x219441a87f11066 0xa8c18681e7106e 0x13b413089d484ef) (w 0xa8c326873a8e9f 0x147628e892a8e77 0x163a3acc5830dc1 0xe7a3b3c5911b86)))) (q (q (q (w 0xdfc032439f8852 0x1bac2d9849c86ff 0x102407a840c893b 0x3c45de476987c6) (w 0x186c4ae40f18c32 0x40407d81e48f03 0xc4418987210452 0x10220f2c823120e)) (q (w 0xf6c37447a99c5e 0x34b411487be8dd3 0x6741d947b18622 0x1ec400c87768f6f) (w 0x661dd86551472 0x5323dfc5d107c9 0x53617f830103ea 0x1f06115822f12e5))) (q (q (w 0x17823eac54f12cd 0x1f6637186df0b82 0x37da3efc5e10db5 0x1f8635a875f121e) (w 0x243c4ae833709f9 0x8e4080877489fb 0xb6a11cc3110626 0x254216dc6f50dee)) (q (w 0x14464946f58912 0x145c49540518a4e 0x98c08684228a2f 0x1d7c23784790a2a) (w 0xc44b58e5c8a4f 0x139c0f884110b22 0x11bc130875f07c6 0x13e239804e83e3))))))) (q (q (q (q (q (q (w 0x1dd64ac85fd128d 0x17ee4a385fb12a5 0xca44a147e58be2 0x200e2f889528ff3) (w 0xd3c1e748078bde 0x24344a1881f1016 0x1b643908c271202 0x290c2ed86530666)) (q (w 0x57458d84230526 0x256c287851902ae 0x275c3b3858f1256 0x98423785c90a36) (w 0x55e4ae84ed0ebe 0x2482156c30b0559 0x24ac15683cf8156 0x3cfc49e81a7015a))) (q (q (w 0x69e3ad8cb8815b 0x17e44ac80ad02ad 0x3cfc49e85f112a6 0x25742f488070ba2) (w 0x2b62a589450fca 0xab62a581a71289 0x22345f384890df1 0x25642fc89530a2a)) (q (w 0xab605687e5055a 0x146e4ac85f91005 0xab42f881a51495 0x200e10088de8b93) (w 0xdc44a5895b113a 0x1f9428d89210b92 0x256a2e4c2ad12ba 0x252c4ae82ad1006)))) (q (q (q (w 0x1b74224856c9007 0x228448a8c690d06 0x135429e88811376 0x228466f88de8adb) (w 0x119c36e86831492 0x12cc1ec86a90846 0x290c2b684d50a7a 0x1461e580508967)) (q (w 0x319c49e85e70149 0x108c2ed85e51286 0x14f466f892b00a2 0x194438c405189aa) (w 0x1ad4259848317ba 0x187c29e85f112a6 0x1a0c36e84670846 0x27444ca8a4318d2))) (q (q (w 0x200c02888a11146 0x17a41b88bc31296 0x152c4a287e512ba 0x146c156895b015a) (w 0x292a028c5c91242 0x22052c9211006 0xab61f184c50a1a 0xab4003860303ed)) (q (w 0x2fc30a88390bc2 0x14424480a509ca 0x2b43f285e903fa 0x254a028c0ab0a36) (w 0x254a052c9590bf2 0x24f435985f102ae 0x152c4a285e90a36 0xc0205fc7e500a2))))) (q (q (q (q (w 0x1d9c2c7836702b6 0x146c359875f04c2 0x2b42a58945017e 0x2b63f2805109da) (w 0x146a05fc75f0e9d 0x1f9402880ad08de 0x1e540794051900e 0x3ce2398e90815b)) (q (w 0x4421182470229 0x24044c380ac822b 0xc72056c3290e3a 0x108c0278633012e) (w 0x2b44a18011022a 0x3c0c7a0895b138a 0x169a008c6f304c6 0x1c0568943022e))) (q (q (w 0x4432c8dd7138a 0x256c2f48f03127a 0x25642a589451e82 0x2b42008c95d0be6) (w 0x1c4c4a583ed0666 0x1444a4895d0022 0x152c4a28f4112b6 0x462f989591e06)) (q (w 0x1d7c5de89290d49 0x27ec6258920809f 0x154c483858f10f2 0x11bc31b8dd70e42) (w 0x1c8453483f6815b 0xccc1858943022f 0x14144958921063e 0x163c2c388cd033a)))) (q (q (q (w 0x375c35684530a9e 0xba437086370cb2 0x12bc273898514ca 0x1d7c237804f127a) (w 0x256c2f48f030022 0x25642a589451e82 0xc5a008c95d0be6 0xfdc093894301f2)) (q (w 0x243418589870fa6 0xbfc390893d1202 0x1ab4229828d0666 0x1b8431b80690cb2) (w 0x2484532892b05d2 0x6740c788cf032e 0x25747a0895b02c2 0x163a0abc46f0ebe))) (q (q (w 0x1d9a0cbc4e70a9e 0x312c056892113f6 0x241c43c81971296 0x11bc31b8dd70e42) (w 0x24f44c38794815b 0x250c250830510ea 0x2484265815b02ba 0xe442c8858d022a)) (q (w 0x98c49883b512e2 0xa0c53282bf1486 0xba458085c501e6 0x7f408f80ad138a) (w 0x1d7c7a0895b12ba 0x2b64a4815708de 0xccc0348a4305d1 0x256c3af8ad1015a)))))) (q (q (q (q (q (w 0x2cbc39940ad9e82 0x268a08ac6db0d06 0x49c4a18535093e 0x1e5466f8a6d0dde) (w 0x136c5c881710616 0x2ef4050893d1242 0x229c08a8a6501a2 0x27443c287d310f2)) (q (w 0x2434483890b130e 0xfb438e894b1202 0x256c37e8f030666 0x7044ae87b31e82) (w 0x3c3994115938a 0x136c2b988a113a2 0x1a0c22480a11242 0x3e0b086e30db6))) (q (q (w 0xc2c68182051285 0x24f418d8333000a 0x62c6a5892b1242 0x290c0a58085030e) (w 0x4540078a65057e 0x2b44a486fd01e6 0x3d044ad80510022 0x17cc4ac854b128a)) (q (w 0x3e2f489c512ba 0x5c41998e4d02bd 0x1ecc04a809709b6 0xe8c52180a11242) (w 0x2f8a079ca65074e 0x49c65f810b8216 0x2bbc6948a6d17d2 0x1e144c384db02e2)))) (q (q (q (w 0x240448680b90fa6 0x45638e890b114e 0x1e5408a80a31255 0x23438e8901130e) (w 0x1ccc2248f1e8297 0x340c4518913143a 0xcdc78187b30666 0x136c0e08f4112b6)) (q (w 0x24f4185814a82af 0x1ecc04a83330602 0x28449081571e06 0x27140e080f30dfa) (w 0x3c4a48f4112b6 0x17a40288011015a 0x17cc4ac854b128a 0x24fc181400f92ba))) (q (q (w 0x1e5449e80d316a2 0x284490859f1286 0x261c0fe83ed1296 0x34e4ae87191202) (w 0x34c194859f1285 0x18dc0348dd7138a 0x256c00880ad001e 0x17a44a489591e82)) (q (w 0x152c2f9894500a2 0x145479f8ed0801f 0x22008c9c5001e 0xf8c34840ad8bce) (w 0x7f4079c5d101a7 0xd54037414b8a2a 0x3564441406f86ae 0x252c26880bd160a))))) (q (q (q (q (w 0x25242f489210296 0x4449e870100a2 0x232441e83df12ba 0x3c2d786b50bfe) (w 0x2cc4ad414b87d6 0x228448a8f411e06 0x133475288811376 0x24f438089490a4e)) (q (w 0x2e2430a40b381ba 0x52c059894b1c6a 0x17fc464883d07be 0x25742f481fd0d6a) (w 0x14541f585af00a2 0x442a58945001e 0x7f40e081f68167 0x252c71a8615051a))) (q (q (w 0x52e28a83eb0b5e 0x256c0abc64d0f25 0x250a0afc92112b2 0x1d746aa80df164e) (w 0x57c0c5c95d0e4a 0x1abc31586331e06 0x57e490893d1292 0x25644ad81571e05)) (q (w 0x23544e0881082af 0x55c0c58a5b1286 0x2574341815f0512 0x57e490893d1292) (w 0x250c445881d11a9 0x168c1ec8765160a 0x319c1cc42058e02 0x62c18c8be71286)))) (q (q (q (w 0x55e185895d02ae 0xd5c00dc01b13fd 0x222c40e82f305da 0xa142d183d9160a) (w 0x257438081fd02ae 0x24f405e84d10616 0xa1c102415784ce 0x257403081570516)) (q (w 0x24f405e84d10616 0xd5400d41579242 0x207417982ed06ae 0x168c1ec8b051116) (w 0x7f4003815703ee 0x1344185895d0e02 0x2714490893d017a 0xc2c0a5815f1292))) (q (q (w 0x281c4a2893d1242 0x4449e80050166 0x1442a585e9001e 0x97c0de80c2801f) (w 0x82c080808f01f6 0xbdc12d8d2d0616 0x2074413880b11aa 0xb641a78701000a)) (q (w 0x1f8463181148023 0x10cc26e808d0dc6 0x334449089c5076a 0x25244a38a070cc6) (w 0x256c78183330a2a 0x37fc250401b9e82 0x1e4401284dd0422 0x25244a38663076a)))))))) (q (q (q (q (q (q (q (w 0x2574568801b0526 0x261c46a813c8037 0x18dc6eb87211202 0x257478183330036) (w 0x6e7a0895b15a2 0x1400d830b0f21 0x251477380510bd2 0x6e00787750a96)) (q (w 0x1b9c451813703b5 0x340c6ec80cf1286 0xccc4908a3115de 0x1ecc74d809509b2) (w 0x3c0c0e0804f138a 0x2482046c93d1e7e 0x7040468e9b004a 0x251c4ae8f4112b6))) (q (q (w 0x1dd42a589451dce 0x6c0288949001e 0x6e388892a801f 0x37743ad89690e4d) (w 0x1d7c5de408d8eb6 0x20544bb849c811f 0x11f406e88f91b8e 0xb641a7830b09a2)) (q (w 0x252c047893d000a 0x1d7c130895f1786 0x25242a589450bf6 0x17e44ac85ef00a2) (w 0x25744a1800f12a6 0x236046895a811f 0x256c046801b0c31 0x12842da83c50e32)))) (q (q (q (w 0x1c644ad401b9286 0x128400d85b50eb6 0x25dc4ca8a95007e 0x235440a881b1042) (w 0x1418582d9069e 0x23c26d894312ba 0x3c4a985f912b2 0x152c4a280511292)) (q (w 0x2343ad80f08037 0x150433f40b392b6 0x207c4e887d31206 0x1b9c2da83bf13be) (w 0xcac480890d0dde 0x30cc56c8c6302e2 0xd940a640f189b6 0x45679f8c5d0326))) (q (q (w 0x290c79d83291d81 0xea418081f5059e 0x372a09bcf3f05fe 0x252c51a891312ee) (w 0x45409b83370e5a 0x24f405980f11256 0x25744a1808f0036 0x152c4a285fb07d6)) (q (w 0x25642f780511292 0x7f400789530bf2 0x5c413885068037 0x1fac0f98b671256) (w 0x25144a4804f06ba 0x3c61358008811f 0x254311853513e9 0x7dc41c86f70012))))) (q (q (q (q (w 0x2e3c078833706be 0x136c0b8826f1296 0x1c0406e8949082e 0x3c6495895d127a) (w 0x228c0778d4d1439 0x31346f383b50f76 0x2872077c17109b6 0x1e144528be911ea)) (q (w 0x16d4250887f10f2 0x4de3af895e822b 0x24f418580f11289 0x17e44ac801b011e) (w 0x3c2fd89530bde 0x17a44ae854b00a2 0x9a420b40f183fa 0x267a09ec93d12ba))) (q (q (w 0x19c1088009052a 0x119c20687690026 0x7f46f180a30846 0x28e30783e30616) (w 0xcdc1af8b87086d 0x2e4256839b0146 0x1dfc4c387850fee 0x16cc1e28901121a)) (q (w 0x136c6658719076a 0x194c09e894b026e 0xc2c38080051292 0x17bc00d808f127a) (w 0x2342f480510bf6 0x254c2fc895901e2 0x152c4a281fd001e 0x6e0788f2912ba)))) (q (q (q (w 0x2c44296408d8152 0x252c4f683e312d6 0x14f4658408f87d6 0x178414585a28147) (w 0x1b2c33685a28153 0xeaa078ce8d0766 0x1c92054c2bf0152 0x28c1ec80a901e2)) (q (w 0x24f4380808f1daa 0x256c05982090e4e 0x3a32047c9490bd2 0x6c49085e90152) (w 0x254c2f785f912b2 0x28e007854b128a 0x235412d820b04bd 0x24344c3881f1016))) (q (q (w 0x166c3298a1f1202 0x23c195834f0146 0x17e44ac801b1242 0x152c4a289530bde) (w 0x7f44ae800f0bf6 0x14046892b00a2 0x22b41a2840c8147 0x11cc0cc802b059e)) (q (w 0x17a4051893d0c0a 0x250c2f785fb00a2 0x256400d89210396 0x251400789530bf2) (w 0x5244be402b8a96 0x236c114822b0147 0xa4c3e9880b04b2 0x1d9c58d890d026a)))))) (q (q (q (q (q (w 0xe440868653143e 0x98423782eb13f6 0xac1f1894b07da 0x23c0e589430656) (w 0x25242fd895d0bd2 0x17e44ac85ef00a2 0x24ac0fe800f12a6 0x251400d8921011a)) (q (w 0x28a46a7402b8a96 0x24f4002808f909a 0x27b44c389d117ea 0x30cc1f689011296) (w 0x17ec1f5895d0656 0x24842f780511292 0x1f84046892b0036 0x2514015875b12b6))) (q (q (w 0x254c2fc89590a96 0x3cc4a540b3801e 0x3bca079ca5507da 0x250c06580f30666) (w 0x1f843ad895b0166 0x2484046892b0056 0x17e42f789590036 0x17ec4a2894912a6)) (q (w 0x25742a58051001e 0x292007c5e903fa 0x6bc0df401b940e 0x3c00d85e91766) (w 0xb64406400f9d36 0x754211401b8e0e 0x1b8c2e085448057 0x25746fb8475064a)))) (q (q (q (w 0x3a028c95900be 0x186c44e408d8bde 0x2ce4ae89591bee 0x32e14f83f503cd) (w 0x2a0a079c4770db1 0x4364a2893d1dd2 0x16bc4a385fb06b5 0x80c12c41358652)) (q (w 0x8ac16f8c0f0f5a 0x7a474d413d8b32 0xf0438841499296 0x253a0a5c2d904b6) (w 0x1d7c3db41578ebe 0x15544ae415f8596 0x6663a9895c8317 0x3920dec33905dd))) (q (q (w 0x1f844fd846f033a 0x4a60b8812881cb 0x18dc329872512b5 0xbfc3688300837f) (w 0x76e2a8895c83ab 0xe4a101c5190845 0x27406d4205867a 0x82e32f8ece813b)) (q (w 0x251203ec07d0871 0x1374488413f827e 0xa0e3b1899a84cf 0x1a4a143c4b108f1) (w 0xb3439742898596 0xb3e1ab884e855b 0xe32181c4db1439 0x1c1c17342df85be))))) (q (q (q (q (w 0xcf61ae897e85cf 0x7421a2c705136d 0x27ec0ba41d18dfa 0xb1e2fc82c682eb) (w 0x562162c5f90589 0x1c0c2fa4159829e 0x53679f814c86b7 0x6f209bc6b3026d)) (q (w 0xc8c10241bd85b2 0xc8e2688b1e840b 0x4b2060c7070181 0x1bf4522412d8cbe) (w 0xdc62f98a5286cb 0x274a1c6c7030dd1 0xccc6f443918ebe 0xe6e1988a3e8727))) (q (q (w 0xfca1d1c5eb13f1 0x1c0439843a786aa 0x96e193825a8783 0x462066c6fd0199) (w 0xc9c1104119859a 0x4ee380813a8443 0x1ec20f2c32903c9 0x13944e142cd864e)) (q (w 0xfce386895c8797 0x25721fac70b12b9 0x1d444ae44338bae 0x10e63a6895c886f) (w 0x2572229c75512b9 0x1d044ae437386e6 0x11de39f895c88cf 0x257223cc73d12b9)))) (q (q (q (w 0x1a7c4ae44838a8a 0x1276353895c8913 0x25721b4c36912b9 0x177c4ae436386c6) (w 0x12b62ae895c893f 0x2572257c55b12b9 0xde44ae437b86f6 0xdae1b5895c86f3)) (q (w 0x25721b6c36d12b9 0xdd44ae437786ee 0x12ce2ee895c86eb 0x2572283c75712b9) (w 0x1d244ae450d8ab2 0x15163a2895c8a37 0x25722a5c74712b9 0x1d2c4ae45518e86))) (q (q (w 0x155639585648aa7 0x13c22acc72b0d5d 0x1cac29b44f18e56 0x156e39585608a6f) (w 0x159a1c3c72b070d 0x444495455d8e56 0x43e087892a8223 0x24aa089c1131255)) (q (w 0x64c49541918322 0x4ae095892a8327 0x24aa0c3c1871255 0x148449545138a26) (w 0x148e291892a8a43 0x46a099c1331255 0x47c029411b823e 0x2be08f80ae80a7))))))) (q (q (q (q (w 0x14b20d0c11f0341 0x47c0d1452d823e 0x68e04d8324823f 0x152a049c2bd0125) (w 0xf9215ec551090a 0x12cc2a885a50316 0x27c18d43258a4a 0x158623e8a3c890b)) (q (w 0x2a8a242c4850df1 0x159626e80251862 0xf522b3c15b0ab5 0x154a254c4870952) (w 0x61446f456d86e6 0x14722cccdcf0fde 0x135c57c45a7830a 0x17261b985448b6b))) (q (q (w 0x175e1ed84d707f5 0x188a2eec5ab1399 0x230a2efc5350162 0x138c1fa818b0796) (w 0x16ac11a43cb890e 0x1d6c3358724846b 0x17963ad8ddd0846 0x254c30c81bf1921)) (q (w 0x1a5c4a482090eb6 0xe1a2f3c9470eb6 0xeac0a7828307a2 0x1c9416583b30066) (w 0x24d401686190e4e 0x3ca019c5e70eb6 0x199425883950bb6 0x1e62048c2090122)))) (q (q (w 0xca011c0230542 0x159c4424033834e 0x2c3c0ea40f38582 0x1fc1c383ae8507) (w 0xf5c20680f500be 0x92c18e86cb083a 0x1e1c2108bb30bc2 0x1ea439385050afe)) (w 0x16ac39285a30d92 0xcc3ad8ca3034e 0x7f8bca 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4739395658645471614633780871412543817129418756),(2,57728051781671),(5,8701416192574593135350146704580633),(6,5704785945),(7,84119686791209),(8,589390163537059698116874897606029726785565),(11,1040449),(12,321044594821625692974093784932372893589709044523966476),(13,15532599910661183987767),(15,89464347826476211411034129),(17,129660873150806793201623057),(20,309519165702284251853182279712),(21,77380144857965163990622252),(22,1499176),(25,9335137978771345236070),(26,65289373713512167852105872),(28,66498742336049359281422377),(30,70620430169690623809192061025626021929),(31,84628386437721898168295441),(33,9076766467046702309459),(35,125731532119097580047220744),(37,115457101777677043888513079),(38,19932356668),(39,132504104656992),(40,39216850760273865480493221884027732012),(41,112159850864669),(42,112159850864685),(43,4362403865),(46,222654191878160),(52,132507057823788),(53,10478020876784850149393),(55,381137354393213383361074151707152497188886),(56,77380144830940816575168608),(58,99135754527523827993550865),(59,7140141072424295309030387215441937),(60,126940162754778232313184264),(62,131955422724237),(63,42041825436207410676394365904894287974),(65,96718677547953527160430637),(66,12819243169),(69,38552236802006370609541773780141088904),(70,84119686783017),(71,63476924880561949099239906713815932966),(72,9445872508951535878246),(73,77380144857950869198807198),(77,132507057872940),(78,9076816015440844406935),(79,117661972979867),(81,386576720856355818947518267406025551446032),(82,131956697014313),(84,77380144830923773339623526),(86,1071984266945118310),(87,116558434287645),(89,8744324206070873194540),(91,135252682399907),(92,1072180900297924403201027858457),(93,152463283831353964195324634165003885404176),(95,72845898158551074480111712),(96,215427259092146402988661293081),(98,963858841145106578),(99,1107989974219956326),(100,824242851294134344),(101,2292162378419719047775853224468509),(102,124826276857168573766443049),(103,309514329519367912377387499528),(105,609136625364841449492237844582),(108,107599010086637867270250537),(111,38386973832962032150175769),(114,8892317042360269873248),(119,38551689132354932773772779985521844249),(120,348489191527919547269790466008270345805926),(121,65894390228326215200850017),(126,32039338390617948640468996),(131,1085497816955584556),(133,2576088867913555241248216557174800),(134,58035154519354361671712809),(135,120407194820636),(136,102814740275228),(137,120409073868828),(138,6378222002728342569702667002159780453390966744770501278933017),(139,2576175537318380918032614572875817),(140,633898146307416653402893262993),(141,981871590588432413),(142,118210252169363),(143,5940563244048148340765),(145,9445818464106740031689),(148,10478187516018175451148),(149,10805796892),(150,76473302905780354835333222),(151,102815008776220),(152,21103685198273035725521273528028381229),(153,990879889287643164),(154,495213798372694265907747594281),(155,72846193315463453087678560),(156,235303877877861),(157,8783306003243781053655862208815135),(158,68628616563011850228200275941207121955),(159,105565330546713),(160,38388006967745190874685481),(161,842268798232952860),(162,12913288357382577635351),(163,104465886756966),(164,905316444102508630),(165,52177959192408086021519725078671204356),(166,855784545320042598),(169,8191345281055679832215),(170,37782658488110004729880601),(171,1085473625820242016),(172,7969894264782636441753),(175,1085473624411021408),(177,84628054252212832893640729),(179,26297272802366331422171161),(186,77380144785889425058111584),(188,125902470914157),(189,107606942294684201650921545),(190,72846340893919642593206417),(191,124829523799390715776917605),(192,89464680070537568997154854),(193,1053963823135424608),(194,1878069770868596765),(195,106113677910044),(196,255046176052557030302132092969),(197,122609975935072),(198,95668317397088),(199,106113677910112),(200,106113677860892),(201,106113677795356),(202,4169419072055183745069),(203,77379333097628834548940896),(204,141303418437728),(205,60755569916121824711876704),(206,106113677860960),(207,106113677795424),(208,7084274890716094791709),(209,77380144857965713075453996),(210,1135037413527871533),(211,139104395894977),(214,2535551293663022493948916749541401),(218,132507057627180),(219,9076779986645838782627),(220,1080994217999425581),(222,93696104744501571624558630),(223,140744804048941),(225,226507784814652),(226,6287802011520527106848753769906180),(228,1085498916467212390),(229,1153054008711536793),(232,108203546837467972772372515),(234,1153056757490630839),(236,128451984143618267335180323),(237,122610244370528),(238,1531277205324587033),(240,11584834534455804010531),(241,30830265051100523125858338),(242,1039907414219244393085784006672),(243,96717644530285398955761693),(244,968384432145981542),(245,2535593386950343254033372371443762),(246,96218610196582),(247,8892235973168259735654),(248,4888635187877217166837695361368160),(249,100616522457190),(250,100617059360870),(252,783718705347706983),(253,819750800901554279),(256,38388006895679899315707929),(257,1053963823471042656),(258,11584848044704326213661),(259,77380144857964065217855693),(260,16980516960),(261,1139541563380900010),(262,13134590743870720811049),(268,2256099855300922881576612084002815529795087621131348525081),(270,9445705857618749947999),(271,106114684551231),(272,777445085198386362807048339460),(273,4612172460519162789913),(275,1067482317256614032),(280,4612140935321771122733),(281,124259244089446),(282,77380144857947019230191718),(283,2761029),(284,427412266665259512823777056977336614010909),(287,102816082649132),(288,1860056472676130863),(289,12618577296968697438233),(291,129205569806511),(292,129205167022108),(294,208915598762085),(295,8892199942721368752172),(296,1878069771338358813),(297,2535558723116757679175594693468201),(298,1711436585461194781),(299,4612194980717128228937),(301,94902964501756147803594765),(302,119989208389033215431745559),(304,8892235973166782791776),(305,1085493419445952713),(306,1062946280492335148),(307,1531270607449300997),(308,4685909891720541560857),(309,12752216211),(310,131403116503085),(311,29319661241960341291900953),(312,4685909891720541372441),(315,279804977834402320531058827289),(317,255046176495251865923305676822),(318,732891635790277062173288349721),(321,1153056757490573456),(322,100067035119783),(323,9445818462457472614502),(324,8892393603553935302752),(328,913630881525942582308560486425),(331,881503981245039526145455161389),(333,15234908262),(334,17613974854745491238333836469593194500),(338,170982447611964),(342,9445818464104860688529),(344,12215132311),(345,131957435752551),(346,33852284353152725176008720),(347,106114751782956),(348,37782658546652950722617385),(349,106114751733918),(350,77380329334413100609159271),(353,106114751537196),(354,13577312600538829135913),(355,13577312605488040747049),(358,6368939081806831248420678647652368),(359,15237582592826782507035),(360,7084346957107299483693),(361,1080969475564830765),(362,1080961228623568941),(363,1135039063399366701),(365,68625675361085295746792848339610566711),(367,124825317383255969222696995),(371,103366625961301252025802803),(372,77380144848955214816215136),(373,1085473623806574636),(374,11437260579666835849238),(378,107599010140682712871411717),(381,453135323713980694441245728841),(382,1004424227301351521),(385,12986944723789992402969),(387,32644797613773472068378665),(388,309516143387694676285791215654),(400,1153027619291340945),(401,4612172455021604470809),(402,633899657722891526279481049184),(413,38387564223371075929112638),(414,869297544701984920),(415,1711436584656150588),(416,4612149944718371168297),(418,108202919607636519910039593),(419,14966800539),(420,1085473623336812588),(424,279803768576631390614973521937),(425,37782916638933249178353690),(429,108202919603130170765549609),(433,106115691405438),(434,314470019238978642115173998633),(436,106115691372670),(437,106115691307134),(438,106115691176062),(439,9076622335366153789543),(440,38388006967746290453422121),(441,105015911309438),(442,105015911243902),(443,105015911112830),(444,105015642808446),(445,105015642677374),(447,72845197114719529053003934),(448,104466155331628),(449,327708),(450,15385120547958608470057),(451,7047494005754975993983),(453,1876008),(454,1022569908321459731210250272790),(455,14430150758),(456,596757224824436216000735395936),(457,309516445619293715474004942877),(460,139102919336032),(461,37782916796561984714047517),(463,534854781218045729352788877448),(465,4169459613248996778029),(467,14093884494341650915375),(480,945891975709215253539553198135),(485,968391027940376672),(487,1744920),(488,8744752092571667750957),(489,111225344864159682825560109),(490,68916889258322026468835528),(496,3763523139640452431888),(497,118210990497894),(499,13423403111),(500,14362927207),(502,4686035998007800537148),(505,16577388670),(506,16577650814),(507,93696436957031684236566569),(508,125731495252644226545369113),(512,124824727087445609443172371),(513,135255702519910),(514,100066832949305),(515,6936898556885740514926246092005401),(519,70126110225840184923570312),(522,1711436585461309485),(523,132504104689760),(525,222658218901580),(530,1153027620029784108),(531,140754468642860),(532,972865490711109768),(533,4685981958111746310182),(534,2292152472179321670602938149896224),(535,255046176495278888071161331753),(536,15495751454661412421644),(537,16576921702),(539,141304224292990),(540,141304224686206),(543,111225344855152483302187025),(545,37782916756040584928796701),(546,114858431177015927268179997),(549,2804112281281264459785),(552,274854729019146898384798203934),(553,141303418986622),(555,309516143387735213081155182633),(560,15385147569556372807709),(561,15237474508084322050083),(562,114912724066400),(563,131406606360702),(564,132505178579040),(565,114912723607648),(567,132505178546272),(568,114912455172192),(570,132505178087520),(571,135805726613630),(572,141303284752510),(577,132507191197798),(578,9076816015442857935035),(580,132507192090750),(581,4612172455571360284723),(584,4612172455571360350268),(587,126944922307526112217727024),(588,126035128835753815358906393),(590,132507191599230),(591,131403384602726),(596,71637267518375069864337608),(598,122609976205438),(599,122610245099646),(600,132506789388390),(601,131407411134566),(602,56498477608022116198917793571361914884),(605,15385071003414905421909),(606,1080992018975752295),(608,77380144857964063808102558),(609,229254080667716),(610,609131789255712101706524459154),(611,8855504637150434525229),(617,7261949420227588158694346490978342),(624,1196076),(625,119311441764448),(627,119311441666144),(628,119311441272928),(630,119311307448416),(631,119311307055200),(632,1076488965479981159),(633,977398781111894113),(635,977397680794959969),(638,1085473070158446655),(639,1860038329258098714),(643,141300197212256),(644,122609909063777),(645,9298226494919463764013),(646,122606217838688),(647,121510733455456),(648,139103053766752),(649,121510732496924),(650,15369789542),(651,139103053766684),(652,121510330736736),(653,1153052361390276734),(654,121510329843740),(655,139103926198368),(656,121509792972828),(657,139103052759068),(658,15772442726),(659,596757225082605056390727516256),(660,16979460192),(661,128658163130471),(662,8154442781860312129565),(663,131403116462125),(664,9298154428528259072029),(665,111225861386506195044180016),(667,1080995313886421095),(671,106113677393948),(674,1153056760510529662),(676,1022565072027804383796517068825),(677,1153056759436787838),(679,122610245099616),(680,1153056760510791806),(681,1108016365116571774),(682,1004422578033639551),(683,122609976205408),(684,1080995317913337983),(685,1004422574275289185),(686,1157563658806485089),(687,1004422578033639521),(688,1531277205459083332),(689,1062975419899781222),(690,84627943648310134728548377),(692,13208364209366676987945),(693,106114751643692),(694,9076870063034755113086),(695,9076870068534930620518),(698,122610379333728),(699,122610379268192),(700,141302211256416),(701,122610378874976),(702,122609573568608),(703,9076843043636752203878),(704,7932969250889076572204),(705,121510061940832),(706,1253416),(707,9445732885817342951520),(708,591793069672302851552785006640),(709,9445732885817342558304),(710,9445732885816805687392),(711,9445732883617782431840),(712,9445723876418527690848),(716,4320462761115697567501607992893448),(717,1153054008711315500),(719,120409073803309),(720,9076870068534930358374),(721,1071984267951915110),(722,9076870065234516426854),(723,126038671115041117970366509),(724,1053962173867958469),(725,132506789159014),(726,128108474212454),(728,1053948428227395629),(730,84628017435286430506229768),(734,990910129817288800),(736,1049464070926041191),(737,186923084349525),(739,125355601059885),(740,9445840982102058131582),(741,108203546837467422681276486),(743,128106594902118),(744,16577650790),(747,812120101642940573180854738952),(748,131406874861670),(750,77380144857966262361047136),(751,7933045818124619472919),(752,132507191599206),(753,1031442525658071142),(754,139104395935937),(760,1876181),(765,125357748199465),(768,8892402610752518905958),(769,7969961824275611672678),(770,869295343665283174),(771,140754468823084),(772,12987079838376353071129),(773,1153027619761160236),(774,9076883580983482564710),(775,1085496717242605670),(777,9445638295379546153056),(778,8781695138458540515430),(780,140754468872236),(784,9076883580981200863334),(785,8191322758109136601190),(788,15237506060223909740586),(792,77380587588826834343346221),(796,1603343596932366437),(800,1603340298196131885),(803,8191327264457543041126),(805,314463369556517323109019361288),(807,869297544701960294),(811,4612194980716457140249),(813,89767354247314940117721113),(814,1044943977483362406),(816,1711436585125765149),(819,34155733401257135713812505),(820,29319661241959790596562969),(823,778596043165852219341383260751622443466745922813341966361),(825,12581102844469347541017),(826,138554573095021),(827,14362271847),(829,963870936511217766),(830,37782658497119950884544537),(832,18777536198219978954535994059783323665),(834,5192841618348624176098336503431264),(837,348489191183069069428713506585020611100768),(842,7969961829224621981798),(844,9076870068531105128550),(846,71939646556238516089069670),(848,1384476),(849,15369691238),(850,132504104714336),(852,9076883580983482826854),(853,1076465325107781728),(856,12549873691),(859,115465402853047008081149983),(860,9445732883617581105248),(863,7933005275835791048769),(864,111225344864155832655675433),(866,819752450236145826),(870,15369429094),(888,1153054008711504025),(890,1017933926604660838),(900,106115422699664),(903,77378373718300618474578066),(906,38085258972482821205245968),(909,33618507594191305781062380030798119795445043929129),(911,229256563826733),(923,999917328065290402),(925,111225787599524400567001129),(940,633898146676441617863271522400),(942,141304224292960),(943,141303418986592),(944,421971238869857301982370894341530389184516),(945,132506788896870),(946,106115422830736),(949,216056316706820),(950,218255339962372),(951,47189135462065029008588937867175264260),(952,220459195646028),(953,2292179710789637620600897236443161),(955,1932081624342659077),(956,1896052827323695109),(957,2892119),(958,3481897),(959,15237542083521893818387),(960,9445818453654466510944),(961,213858098855952),(962,3547417),(963,139104396091436),(966,3252489),(967,562999987106652220),(969,563009332888379417),(970,93696436957031684169343001),(971,3350797),(973,215507366297616),(974,4685981958111746170921),(975,220455168622608),(976,46527969795707080394128591874676695048),(977,224853215133712),(978,15237393441090730926099),(979,15385025937727857934371),(980,5192923326320816256789780679434438),(981,15532599890317534347299),(983,15790854307349468069923),(985,1327132),(986,4685896365526550503462),(990,4612172464368527114300),(991,135803109433446),(992,27203635112165480195047428),(993,1711436585461653564),(994,1004424227301081185),(996,37782916814587379480756265),(998,3416349),(999,135255299866726),(1000,8117540284311662231647),(1001,3547421),(1002,77379370009135229238321248),(1003,15237542083521692524599),(1004,5192893616968799191242416038731944),(1005,1932095923296051226),(1006,1945606722178138138),(1007,77380144848956862405927014),(1008,17248952416),(1009,1837677563565875290),(1011,532372554610990411323010080871),(1012,1335340),(1013,869297544701984870),(1016,3449129),(1017,65289927305008105422782566),(1019,3547433),(1020,102262970490925),(1021,3219755),(1024,3350827),(1026,3416365),(1029,3547437),(1030,1896080320886358066),(1031,13208440776058035019846),(1032,1720444884026351671),(1033,2393542227604802178607948161531912),(1035,3449143),(1038,3547447),(1039,3383611),(1040,3416379),(1042,8892235973167320187033),(1046,3350847),(1047,846786653761970476089734520857),(1052,8560307181928007909478),(1053,3547457),(1056,3252549),(1057,1139536613565079654),(1058,2875661),(1060,3252551),(1061,2875719),(1062,1720444882952609847),(1065,72846340857886445178503264),(1066,51510160858682525777925392121121079300),(1067,3514697),(1068,5192893615759578259755803716927584),(1071,140754468642912),(1072,3481959),(1073,77380144848939819975647328),(1074,3481969),(1077,83567246254121),(1079,3318097),(1081,3006801),(1083,9445732885817342435424),(1084,3449173),(1086,3514709),(1088,3383639),(1091,3800421132487614603289),(1092,216061149134924),(1096,13208332683067693391913),(1097,12617996332616766644249),(1098,38387563989156953713926185),(1102,132507057733676),(1103,77380144785897674012991584),(1107,3514721),(1111,77379222408157193305325664),(1113,3416421),(1114,3449189),(1115,3121509),(1118,279807698323495990641417388073),(1120,3449191),(1125,192967377928208),(1127,106114550341728),(1128,77379443782593027605930080),(1129,186922882998291),(1130,11437553315291949621286),(1133,90673421238057828771667985),(1134,130307900006554),(1135,1744924),(1140,327704),(1144,31133566493744192247332914),(1145,8818030112624548962345),(1149,2292179711696147517871132021956633),(1151,3763460089245669244944),(1159,1572991),(1163,125732454532875654873292825),(1169,34155881083312061513179161),(1170,12482699315),(1171,38387564200851425303306281),(1172,869299743725199456),(1174,37782658542144952042070041),(1175,77380144776890474221011040),(1176,95668787273831),(1177,11437427216151650689062),(1179,16624242828369326241873924),(1180,89464347826474012186451973),(1184,38387564200828335559090201),(1190,186922815889481),(1192,124258908299366),(1195,10478020882282408288275),(1202,12987016787981637361696),(1205,8154447287659701805158),(1206,1384594),(1209,3911115109376611991556),(1210,1153027620230996064),(1211,3416405),(1212,3481957),(1213,16624242828372074685399044),(1214,703167775667238447381385289744),(1216,1153027620231143593),(1218,77379222417164391754752096),(1219,3383607),(1221,2576083919175749546769181778845718),(1222,3383655),(1223,1153054008711536823),(1224,4058770141607484645417),(1226,3416445),(1227,135255098630363),(1228,21542969404),(1232,8781695140107807670374),(1235,9445602263283522601104),(1236,1860051523867394098),(1237,13135613061535890055173),(1238,7971754532725062739510226304835588),(1239,500956458844291995273170048441107347800110),(1240,309516143387771241327747211289),(1241,9076798001594171441248),(1244,14093884494345341952047),(1246,8892199942721503436896),(1247,7748194939520982107760326575636496),(1250,1876114),(1253,100065961246871),(1255,1744936),(1256,3383679),(1258,77380144776890473952575584),(1259,77380144776888824685133920),(1260,5192893612737263701714228334493792),(1261,9076766475296261193824),(1263,4612122919274195419168),(1264,77379369995616730553131104),(1266,360488),(1268,141300197097568),(1269,3911115109377417396240),(1270,119307279974472),(1271,1603338098971418697),(1273,2548009),(1274,38387748641266718558634016),(1275,77380144857964063808299177),(1277,119310501748832),(1278,13134568225872584286281),(1281,855784546192654486),(1282,100615985504321),(1283,1876121),(1286,8892402617899344486502),(1287,34155881083312061513310249),(1289,812119194395164532798566768648),(1290,84628386370167903757770777),(1291,139102516682848),(1292,106115691405456),(1293,140750441808031),(1294,12986944725439259844633),(1295,1711436584656011309),(1296,9445602264932790157408),(1297,2679063),(1298,8892199942721503608928),(1299,5679292583396372769274654231887897),(1302,841831266495288179329465466884),(1303,111225344855152481691631633),(1305,442408),(1306,1720444883154165822),(1307,83569393999945),(1308,6368939081806831248420678647652356),(1309,1139516821348753504),(1313,132504104607788),(1315,11585127268431583174698),(1317,1744940),(1318,11437553315291949621270),(1319,3121493),(1322,15234965606),(1323,1745065),(1327,111225344855152483302383633),(1328,131403519107230),(1330,132504104607902),(1333,688168),(1334,84628054252205136379322373),(1338,14832353435),(1341,1384532),(1342,89464311009555305910837273),(1343,32644797613768524266078249),(1345,37782916652443498103365680),(1346,38388006945223344514359351),(1348,93695551328666912121307177),(1350,118209782268057),(1353,107606942240636058320150605),(1354,3514649),(1355,93696104717478324525719593),(1356,128462867983860224796344405),(1361,84627943648310134728556569),(1362,693275741587213894793495289881),(1363,118210252169369),(1364,1531279405153427529),(1366,12987512183940648140832),(1373,118209782268051),(1376,688156),(1377,257511175429789351718416547848),(1385,93694961032856553415655449),(1387,37783101313563759798091824),(1388,4612082381929344098333),(1389,4612172455571360464956),(1391,16624427273292065200537604),(1394,32644834507279763577151561),(1395,4612172464368527048755),(1397,38387305919409498479771664),(1399,562998337637859388),(1405,28186746988),(1406,1085478022457639057),(1411,767561209928672056132652630020),(1414,93698798140271469724581929),(1415,106115691372688),(1419,9298154425228448768153),(1423,4612172455571494707260),(1424,186922883014741),(1431,1153027619291398207),(1442,8191327264457341984921),(1446,15532626915214236131336),(1453,108203546837467422882455593),(1458,13134590742770135670829),(1465,360476),(1468,170979897286681),(1469,1720444884228038718),(1470,61147063951932887628704169165414842398),(1475,100067236446375),(1480,1531277205324840985),(1485,117658348617879),(1489,1878056576460955721),(1490,250093207523047756379608817689),(1491,33853834064321745101848592),(1495,141304223744096),(1496,1720480069539774574),(1497,15235047526),(1498,139103993372892),(1500,314472437459624837383008534576),(1507,8389140541),(1508,118790096367881736891875413),(1510,14093884494345543311407),(1512,15237582615369187237914),(1517,1531272257522507853),(1519,12987016787981636968465),(1521,1765480877145907216),(1522,1153027620230922289),(1523,139104127590618),(1524,84628054252205136177995793),(1530,118209782161510),(1532,500914421643819637894367853433639535886352),(1535,89464347826477860678475781),(1538,1783461189653897241),(1540,89464347826481709439066147),(1541,983013855540413912530955739154),(1543,1603340847951945763),(1544,208915598811213),(1547,14093884494345543704638),(1550,107606942200102011533959173),(1551,15385052987366256058373),(1555,1067482317055287450),(1556,3726688208735562776580),(1561,208915598368797),(1562,10920972448373055807529),(1565,135255098613907),(1566,1783460091014864912),(1568,38387564200828335626313769),(1569,1896074823731028036),(1571,10478020882282341179417),(1573,186922815889433),(1574,563009332955488324),(1575,4612172460519162675225),(1577,232759024658453856363122933785),(1578,37783101295536165806776361),(1580,881516070650809631075870515241),(1583,13134644787616005505069),(1585,4612082381928404574237),(1586,4612140935321771122748),(1589,196271215050812),(1591,4612154448320548798509),(1593,2892057),(1594,37783101322573159686701104),(1595,10920936402533539455001),(1597,34155954888286810734436393),(1605,7969898772228406386757),(1610,7261360160768445546277880891457540),(1611,176480005750844),(1613,14093884494344469831742),(1616,314470926117851349313292787760),(1617,140754468872421),(1618,84628386433218299480481817),(1619,2393557092557860895834081910267926),(1621,186923621195844),(1622,267426182052032283734584959017),(1624,4353854988144777797702),(1625,1153027618821636241),(1626,4685981960860659916848),(1627,65289373713512167852130448),(1628,140754468872405),(1633,1589840494832918615),(1634,15532644954354441953348),(1637,4612172462718387396676),(1638,103367511432038939215175750),(1640,71335183677961896250147016),(1643,74356907868128918665347224),(1644,96718677547956825762431021),(1647,12986944728738331598873),(1648,562998337772101692),(1649,38387564236874176417480720),(1651,32040113316027771239383056),(1656,360472),(1659,12986944728738130296857),(1661,1531339878292955161),(1665,27985420348),(1666,609121812370690471340079358000),(1668,10330901809199625478152),(1669,229256563884092),(1680,108203214755541699262816303),(1683,12987079847173117632585),(1684,12987079838376621965344),(1688,1139543212782469324),(1689,139104396091610),(1703,11437553315291882373142),(1704,4686036006804967432230),(1709,13208440776058035019814),(1710,1603343596999467109),(1711,118488824206716455900004368),(1712,1603350194404778085),(1715,693320777689975230534252699656),(1716,1745058),(1719,4612194984565821710396),(1720,563012082741321788),(1722,14093884482798926389303),(1723,1711436584656052269),(1725,24764194924),(1726,1603340847884836905),(1733,309519165960682791220285775897),(1746,968380035039084688),(1749,140754468823269),(1754,1603340847884836937),(1755,14160674900),(1764,563003285574426684),(1765,186923486994517),(1767,89464237222579010602868744),(1771,132507057823962),(1773,25993897577256564964868112),(1776,130307900031163),(1779,27985420396),(1780,309516445619293715474005065773),(1783,4612140914978322751500),(1787,141295700803680),(1788,17181941965),(1793,37782916652441848298971168),(1795,93696104703966974746763283),(1796,92366024007753),(1797,9076798001593970114583),(1808,14647039066893768007684),(1810,96718677764131256136867865),(1818,747653619948109896),(1819,109957136162841),(1821,13134590746619500314665),(1824,128657827537100),(1832,106389051217823866460577821),(1833,100609542119447),(1835,77380587593335931865243849),(1838,633898146455031147735266369681),(1839,135255299866787),(1841,479138676391006790312927478226269904289808),(1844,135255098581139),(1851,118210252169378),(1853,905319193217540233),(1859,139103926198300),(1862,106114550341785),(1865,119307280056392),(1868,77380144857964063808282799),(1869,1327257),(1875,1783461189653897245),(1881,1253404),(1882,1253460),(1883,16510632098),(1884,1384601),(1890,13134644787066249257001),(1894,3137877),(1898,116554742833239),(1900,59489240650537402473281080076882337830),(1901,125732122559045669837373448),(1902,13134550210374361849861),(1905,51509349559822499632578216524083494916),(1906,96718677547956825762406441),(1907,109958210052137),(1908,105565330546729),(1909,105565331456057),(1913,1253420),(1920,49183545353306575972219338839082270724),(1921,1876012),(1922,229400),(1923,1384492),(1929,1531279404549447757),(1933,15348087416881559027720),(1934,465527381835863706676182555875416408768528),(1936,1603340847951962213),(1938,196268731834436),(1939,8892402624498562048102),(1945,1196072),(1948,96718234826097957221408785),(1951,16577388646),(1952,139104396026049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478605 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc378873709e5 0x2ecc39385010412 0x168c36487a90afe 0x328c0d385ab0e4a) (w 0x1fe2f280330eb6 0x1c3c06883d706fd 0x7bc41284f30c46 0x1b2c36487a900fe)) (q (w 0x16ac10485a30bc2 0x10740d380331946 0x1c9c28085030e4a 0xeaa03fc5e50eb6) (w 0xeca068c2cb0eb6 0xb2c3ad80d1029e 0x34408c806481a3 0x69c0198ca303da))) (q (q (w 0x1be2068c07f0eb6 0x2a40fb40f59766 0x466019875b0b56 0x13cc3d484730505) (w 0x8243ad86f11946 0xbe453283aa83db 0x4640f6862301aa 0x140403f80d101ea)) (q (w 0x16ac3ad87270a06 0x1fe2f281a70066 0x11cc36b8a1b00c9 0xecc16580f081a3) (w 0x3443d484f31d1a 0x174479f87250152 0x328c2d5820900fe 0x1fe0d380330eb6)))) (q (q (q (w 0x2a629e8ed51961 0x1be406ac6fb1296 0x8244a480a10536 0x1fc1f183d9034e) (w 0x1d6c39385030066 0x171c05740f18bca 0x328c16580f10233 0x1c9c28b8787034e)) (q (w 0x1682078c5e50eb6 0xa2c050829b01aa 0x1b8411a80d1023e 0xf8c1ec85ab0412) (w 0x53c2f287270a2e 0x3c44a483b30756 0x1d6c0d3803300fe 0x17644a883868067))) (q (q (w 0x53c1e880330bc2 0x140c07883b30756 0x1fc2f2875b0e4e 0xce3ad87250f0e) (w 0x54a03fc2bf0fbd 0x11b436f40d182b6 0x140469840d58cd6 0x19406a87270e4a)) (q (w 0x15441b6836b14ca 0xcc21984830a8a 0x1fe44ad40338eb6 0x3c629f83b281ab) (w 0x10cc2a2836b170d 0x24820a9c48308a6 0x254c4a3893502aa 0x7b62c183b282ab))))) (q (q (q (q (w 0x6bc0fb828b0755 0x21e04383b283df 0x256c4a583231241 0xa0e02f8a748497) (w 0x55a150c765063a 0x17e030805f070e 0x256c4a182531269 0x252c268892084a7)) (q (w 0x250c195824a8583 0xdfe31b82f992b6 0x256c4a580d5163d 0x14fc2cd8eb30582) (w 0x1d7c4a486370412 0x281c1bf4395882e 0x8240a7859b034a 0x1a9420b875f1292))) (q (q (w 0xecc58b837e88db 0x1254298846d14ca 0x105c220875f0412 0x11bc2d5841288e7) (w 0x2514027893c89e7 0xc3649a830d0616 0x1bc449e45679242 0x252a2c1c7e10aff)) (q (w 0x26822cdc4e9129a 0xdac1458d4f03ae 0x564058806501b6 0x11d41d88cb7006a) (w 0x163c36986c90dae 0x241c4c388790b36 0x25244a387211202 0x18dc28780e5034a)))) (q (q (q (w 0x354171819d126a 0x1f840e589431de6 0x14c201ac20912b6 0x82401a80db8156) (w 0x140406d40358882 0x160c759803501cb 0x56610485670882 0x2206dc44101b5)) (q (w 0x6943c08e5f06de 0xdbe1f982090a06 0x3bcc1b780db1d65 0x1f840ac890f1dd6) (w 0x163a06dc5670412 0x14c2072c19d01ca 0x39427784e908da 0x3acc1d98a650dae))) (q (q (w 0x6743af84410412 0x5661f9855081cb 0x36c1d8c1fd0059 0x13be24e851a88db) (w 0x108a0acc19902b1 0x13022b3c1990f02 0x15442a2857702ba 0x2482260c7630866)) (q (w 0x1d7c4fb413f827e 0x36a2bbc61708de 0xdac03245839d72 0x295c06d459b86da) (w 0x1d7c16580f10a62 0x8242108583027e 0x4fe23680db0882 0x233c23a84f50b1d)))))) (q (q (q (q (q (w 0x15441b5859b07ea 0x142a236c75f0a36 0x160e10482eb038e 0x17660e3850b1e0d) (w 0x17622edce410a35 0x82422080db027e 0x18ac10485d8827f 0xbae46782ea8bc3)) (q (w 0xa3c24e86a5121d 0x248400689448bcb 0x108c28789490bcf 0x18ac22085e505d6) (w 0xdbc2f345e59de6 0x7f42878949121e 0x1b1c027836f805a 0x1794220862b0846))) (q (q (w 0x7341338e348beb 0x235449a8a890296 0x142c2d785e1069e 0x207c4c382d90c56) (w 0x21e448687d31202 0xccc1918721120e 0x99e31b820912b6 0xcdc17883e71c15)) (q (w 0x233c5128705032e 0x99c24e848307ea 0x1b2c36383231296 0xb6431584230d92) (w 0x250c3908901130e 0x8244ad8333082e 0x176401a42678c6e 0x179409f82671242)))) (q (q (q (w 0x144c28185010412 0x18ac211850f1292 0x99e2fa893d0882 0x75c2e98251117d) (w 0xf6c2f089351c12 0x163c4a384e91296 0x120c0c681750e0a 0x99c48785e7093a)) (q (w 0x144c4a485f5127a 0x256c21185010a1e 0x1b2436386830c6e 0x18ac10484410bca) (w 0x250c195811684cf 0x174e2208182822f 0x174c31684a712a1 0x169c0128046894f))) (q (q (w 0x254c4a380bd09ae 0x256c49089351b6e 0x163c0b084950412 0x15543af813f0946) (w 0x24f437c850f00c6 0xa2c4de80d713b6 0x1d8c0a98b8700c6 0x188436a86d30b56)) (q (w 0x18b404d86590d52 0xf92023c4a70ba6 0x174c31685ab0466 0x1b140f740d7808e) (w 0x121c07a800882a7 0x2ac018400987ca 0x3d425284f30063 0x15dc27681531cba))))) (q (q (q (q (w 0x11c06b85a10012 0x18b4287875f04ce 0x1042004c4a70ba6 0x11bc2768e5d0062) (w 0xfe2018c50f0ebe 0x24844a9894b0b4e 0x250c16c834f027e 0xa8449e820912b6)) (q (w 0x242e884330156 0x174c317809b0cb2 0x1762004c0a7094e 0xb2c07885310842) (w 0x243af84410412 0x1d7c36b81ec808f 0x163c2e884f48137 0x14c405785011876))) (q (q (w 0x144c6eb40af8a2a 0x281c2208209015e 0x1d7c04d88530012 0x3542fd8de8815f) (w 0x256c49a8953128e 0x1a940ae858f0996 0x214c5218a65015e 0x82420b809b0dc2)) (q (w 0x1d7c004894904ce 0xdfc2894047808e 0x185420b85270846 0x110410486590a2a) (w 0x16ac13380091292 0x69429883948137 0x1b84521809b026e 0x1104104846f0b56)))) (q (q (q (w 0x26e004875f04ce 0x2be210853101e1 0x24d44a1898b128d 0x105c1bf40d79242) (w 0x142c1a480091292 0x11c25882090882 0x9476d40f58136 0x254c4a384990776)) (q (w 0x54e4ad8921126a 0x3c6a0f6ce371241 0x132424c80250162 0x248449a8953128e) (w 0x17444ad815307b2 0x1404281851301ea 0x7b409f87630bd2 0x824220850b0692))) (q (q (w 0x252404d80470962 0x2bc22084230012 0x2404d80470daa 0x263af84410412) (w 0x251c4fe83bb1e49 0x7b4004863712a6 0xb2c3ac8582808f 0x1d7c1338441126a)) (q (w 0x196400485e91dce 0x34845a6409b808e 0x3ac2b28be91bb6 0x1bac240890718ee) (w 0xc8c45f87bb0fde 0xccc6858adb0e42 0x251c49a8513004a 0x71c4ad8dd71242))))))) (q (q (q (q (q (q (w 0x7b402380690136 0x1bf409f86370412 0xccc15c40478012 0x254c4a3889d0b2a) (w 0x14744e7895b1bae 0x82402389490a1e 0x24f2023c0e50012 0xcdc587809b84a6)) (q (w 0x17a420b82090d4a 0x4fc220819f020e 0x143c13385770012 0x2be3af86d50766) (w 0x29944c283e90061 0x15dc237875f0dc2 0x99c00480af09da 0x4fc104809a8063))) (q (q (w 0x105c13385770012 0x1e5419582a48137 0x256c490893d1286 0x290c17580f106d6) (w 0x24104809b0692 0x24d420b83370ebe 0x26e31b82670aee 0x26c49a85ef12a5)) (q (w 0x99c2bb8009009e 0x139c23983948137 0x2994042815d0b1e 0x99c04d86110dc2) (w 0x1d7c018894908de 0x26e2898422810b 0x65c0ba841705f1 0x233c04d85310a02)))) (q (q (q (w 0x18444a486e1057e 0x18dc104846f0062 0x99c32c875f0882 0x26c02385da8137) (w 0x19643af844104ce 0x15ec27788ce8137 0xc6c08b40af8ebe 0x140428285130a36)) (q (w 0x14fc5f240e58c6e 0x39444e85310612 0x254c027893d03ae 0x2142bb809b126a) (w 0x110413380090062 0x8244ad875f027e 0x24f40af8034810b 0x99c023815908da))) (q (q (w 0x375c280850f0a26 0x22fc76c4035810a 0x38240eb8d0b102a 0x251c0e383db126a) (w 0x3a6204dc20912b6 0x26c23781750c22 0xcdc37d83f51296 0xdbc28d8551127a)) (q (w 0x140409f863704ce 0x179c289895b0666 0x243c3c0850f1292 0x824220850b006a) (w 0x179a01ac7e10842 0xd24236409b9de6 0x11dc01a809b010a 0x154428789490a02))))) (q (q (q (q (w 0x14043f082670a36 0x243c0428046806b 0x14c201ac035008f 0x24d416580f1139e) (w 0xd43f084410412 0x3961b18de08137 0x39406a82b90135 0x21400489470b2a)) (q (w 0x108c44e820912b6 0xd46eb89530882 0x7341924009808e 0x17ec14f84330426) (w 0x130204dc32f0682 0x251c04d89351b6a 0x108c31587e1027e 0x24343fb80470882))) (q (q (w 0xcbc3908907116a 0x254c44e8009128a 0x8244ad80351bae 0x974602409b8c6e) (w 0x77c1cb89210bce 0x1f5c0ba81eb05e2 0xb6419c81bd0526 0x1654031850d0e0a)) (q (w 0x1304049893d0dc2 0x4fc49a802d0c2e 0x1104211862b0fc2 0x20ec4808987008e) (w 0x25141978721121a 0x375c4a9889d0012 0x18dc104895b006a 0x2522031c09b08de)))) (q (q (q (w 0x24842f3816f0a3a 0xcdc1be83970336 0x15142d0827f0a1a 0x16ac21986e10aa2) (w 0x11bc0318341053e 0x1c84486883b0136 0x1f8409f86371286 0x1104211862d0c56)) (q (w 0xcbc0238dd712a6 0xd444e8009128a 0x100a031c20912b6 0x20427983d7094a) (w 0x168413f857505a2 0x16ac21986e10aa2 0xfcc2e4409b88de 0x24d4656809a81cb))) (q (q (w 0x18dc2a8850d0126 0x254c316889d027e 0x24f400489451bae 0x18ac023806301ca) (w 0x1f8422080350846 0x24c49a409b88de 0x24d2075c377060e 0x146c286809308ae)) (q (w 0x11bc04d843301d6 0x8244ad813f0c6e 0x25146eb8953113a 0x18c072893d0012) (w 0xd4211862b008e 0x70a049c7e10882 0x2ac49084d70a92 0x2b944a4409b87b6)))))) (q (q (q (q (q (w 0x252c18c83370136 0x10cc1fa85ed0b2a 0x254c317813f0c6e 0x244a2832f1bae) (w 0x24f4104895b113a 0x18ac023806301ca 0x1f8422080350846 0x179a04dc093128e)) (q (w 0x252429880eb9d66 0x135c05e8ca681eb 0x11ec055892102de 0x1c1c07a851d0df2) (w 0x154429a818b1296 0x24f404989470136 0x244a2806301ca 0x108c315862d008e))) (q (q (w 0x110410487e1006a 0xfd44d94009827e 0xfd42a840358316 0x1512031c18b008f) (w 0xb32049c3f306f2 0xf0c166409b869e 0xc6a07ac34f0442 0x8fc18c41078222)) (q (w 0x120c22985448223 0x15bc03183e4822f 0x65e2418544827f 0x25644a985f7128d) (w 0x6f665c89588337 0xb5a0e1c18b0a95 0xd2c4be41eb8012 0x10cc2cd811683df)))) (q (q (q (w 0x14e0298264822f 0x1862110c12f0635 0xdd408842338872 0x8861bb82208223) (w 0x23ea129c26d05fd 0x6e4296425d88aa 0x9b60cf8cb284cf 0xeac1d682b7119d)) (q (w 0xda41f981d48543 0x50e0a18708856f 0x142215cc01301cd 0xb4628d854507ea) (w 0x15ac0328193075d 0x10ca110c1110442 0x146c18c854b0566 0xebc2be86de85af))) (q (q (w 0x1e146048a2685d7 0xe9c15a43078fee 0x163400486de8613 0xecc1b68a648673) (w 0x6462298191075a 0x1862190ca650641 0x24a415043498eb6 0xf44392436f8c16)) (q (w 0xd8c2a543758e4e 0xdfe1b1854486fb 0x18521cac4e70aa9 0x15aa1d3c62d0c56) (w 0x15044fa43c38a1a 0x136c1a8416982d2 0xf461b1831886a3 0x141c1ebc3630759))))) (q (q (q (q (w 0x2442c43f98a7e 0x104623785ab0bba 0x45a22bc0090b0d 0x19211ac453046a) (w 0xc921bbc28f06ee 0x2ebc42f43258866 0x11ce006892088db 0x2b0223bc3790a35)) (q (w 0x21aa251ceb30bce 0x2752252c9451de6 0x1aac2a544a793f6 0x2ebc0c580630b16) (w 0xae0d1802a8983 0x6820d1c48900c5 0x143c068858b10ee 0x138c44f81a30846))) (q (q (w 0x3460c583cb090e 0x108c2d481b5088d 0x76c03d802b0912 0x275c23781510342) (w 0x16c03989ae80f7 0x16e3c588d7004e 0x1ce0ba849d08ed 0x3941b98253063d)) (q (w 0x32ac2dd40e587e6 0x254c2fd89470776 0xa5c5b28bf882a3 0x239440588b50426) (w 0x59448689070fde 0xa412a871f02e6 0x194c14f83310bf2 0x5ce2678de88053)))) (q (q (q (w 0x18342ee843d0a15 0x10cc24185ab09e6 0x251c4fd834102eb 0x86c0e6801302e6) (w 0x1c5c0c287ef0426 0x254a0d0c9531de6 0xcc43e4408d811a 0x24f20d1cef30ca6)) (q (w 0x251c35f817503ae 0x13a40e680130346 0x1fbc4a582130436 0x256404681850342) (w 0x254c779829f0052 0x251425183310e2e 0x11242c741759292 0x1a0c14786bd031a))) (q (q (w 0x62c27480630a96 0x239c0ca894b07ea 0x6563248b65116a 0x97c75380411c41) (w 0x20ec405839711b6 0x1f720d0c32d053e 0xefc444876b01fe 0x26ac31c85bf00b6)) (q (w 0x68443f88bb11de 0x60410d8c0903a6 0x31ec324829f001a 0x1bb40b28ee280b7) (w 0x236c4d58e3b072e 0x20144bb88b3106a 0x1fb43f787f1130e 0x151429a833700b6)))))))) (q (q (q (q (q (q (q (w 0x1924196829f0aa2 0x16e63d843308fa 0x1c8c2c88465098d 0x127c259818d0a3e) (w 0x251c4fd8c7b00b6 0xa7c1048959032a 0x12f45d9405b92a6 0x11c404586f91d36)) (q (w 0x63473d80650926 0x27ec2a8809303b6 0x22e77985c707e6 0x634032851f13c1) (w 0x24e4fd849f0966 0xfa445a84970f51 0x1a0c049820d097a 0x192414f8a050116))) (q (q (w 0x3bcc4a9820912b2 0x16c49e408b93f6 0x6544a3894b0116 0x3bcc14f820912b2) (w 0x31ec259405b92a6 0x1304031893d0a3e 0x27ec02d83f50d7e 0xb4c0528195128e)) (q (w 0x256c14f820912b2 0x25244a284a31de6 0x256a02dc17512a6 0x6644ac8ef30052) (w 0x2514251805b175e 0x1a6a014c9531292 0x83413a845d10e6 0x96414b864116ca)))) (q (q (q (w 0x241c40588b511b6 0x23941e98d77121a 0xcb414f818518aa 0x22a02dc6490bf2) (w 0x2ebc0ca89470d7e 0x17e4169805b12b6 0x3ba44a489530d6a 0x128c0148ef3053e)) (q (w 0x634253405b928a 0x1b842d080db04fe 0xd042d585dd14aa 0x256c77483f31de6) (w 0x102a045c46f0412 0x39ec1f4892f0876 0x12742418423031a 0x1cc0ed808b0912))) (q (q (w 0x5cc4a389fb08de 0x256c7798ee91296 0xf9c5fa40738412 0x62c27486bf168a) (w 0x25646fb808d00e6 0x3bcc502832d00b6 0x128c4a980291dd2 0x344908949128a)) (q (w 0x2ac014c9451292 0x1ce294895a80b7 0x19144908c971c49 0x292c014408b8662) (w 0x1bb40028c5e8127 0x22cc56980db85da 0x2f44188833130e 0x34427e894b072e))))) (q (q (q (q (w 0xa7c3298a7f12b2 0x24840b783310126 0x16c4a980290116 0x35a2049c4a3128a) (w 0x34407fc483141a 0x16c0148df712b2 0x14342c741658946 0xc140538b9b018a)) (q (w 0x251c0e684ed08de 0x25646fb835b0b9a 0x29e33b894b07e6 0x9426b87a104f9) (w 0x76c101807a818b 0x3144a3854b00f7 0x29c46387850fee 0x5bc2a286830912))) (q (q (w 0x3444a583f31242 0x562062cdf712b2 0x19423a802b03b6 0x161a015c37906f6) (w 0x13b40acc89f0306 0x1224233835b128e 0x11d44c6802b0d06 0xde41cb80651062)) (q (w 0x5bc062833706f6 0x2564068894b1242 0xac2a240c59bee 0x2ec1fe402b87e6) (w 0x135c1ed85d701da 0x1ec0ac40bb804a 0x2ea03dc4ed08de 0x231c462878510ae)))) (q (q (q (w 0x3141ad82990556 0x122403d85ef128e 0x5942ca802b0d06 0x24f44ac80d11296) (w 0x24840b7802912a6 0x37dc251894500b6 0x34407f893c8057 0x22c6fb809312b2)) (q (w 0x128c4a2895300b6 0x1a0c053407b8052 0x20ec1cb83370a8a 0x3b1445888bb131a) (w 0xfcc03d85ef0b2a 0xa7c4ac80d1127a 0x5bc6fb80930056 0x254c02d808b1242))) (q (q (w 0x128c4a283310052 0xae4a2805b10d6 0xac014846d12b5 0xddc2a54029926a) (w 0xae0c583f500c6 0x218a02dc4731291 0xa203dc46f08ae 0x15c490408b9d72)) (q (w 0x251401481fd00af 0xd8c11040298116 0x24e5bc8ad28117 0x14342a540a78616) (w 0x29c19b83af0ad6 0x9ec219853f0a0e 0x252c185847d017a 0x29e49a802912a6)))))) (q (q (q (q (q (w 0x141c1b6856b01e1 0x62c1fa854b0052 0x22c4a182d9014e 0x33c401485071292) (w 0x23442cd854a8117 0xfd428380a789ce 0xadc49e40bb8316 0xa4283808b018b)) (q (w 0x2041cf408b91be 0x3b6185877281a3 0xce40b3818b1295 0xd8c24184491286) (w 0xebc4ac83ff066e 0x22e414982a310ae 0x137432d85bf0436 0x17ec01283bb1362))) (q (q (w 0x194c0148507128e 0x3fe185895312b6 0x194c1fc80d515b5 0x252c268847d12b6) (w 0x248407f80bb1292 0x254c4a489351d66 0x31404580290a7e 0x22e46f80290a0e)) (q (w 0xb7c1a6834b0145 0x28c063893c8147 0x16fc1df82cd066e 0x202c45a88db0c82) (w 0x241c219881f0fa6 0x1c841a08901121a 0x23457383d71286 0x24843298333033a)))) (q (q (q (w 0x141c1c4895319e2 0xf0c16b40a38052 0x444467824f075e 0x251a063c50706c6) (w 0xfd4283817b014e 0x3162053c94b0316 0x3fe4a4894703da 0x163c2c3859b015d)) (q (w 0x3fc273846f11a2 0x21e445a80a712b2 0x1c844a589070316 0x252406e85070646) (w 0x1f6451040a78656 0x55402884490b36 0x2be0148a430a0e 0x231c1d7881d1619))) (q (q (w 0x1a0c24e8569119e 0x11bc37186df0b56 0x191433a8a43015e 0x250c16c80a70c6e) (w 0xadc49e830b018e 0x374014850712a6 0x24d44ad89490146 0x220c44940af8116)) (q (w 0x14d40c58d0b1296 0x19f44a5411185ae 0xd8c08881570056 0x252428380a71286) (w 0x3692015c3330ca6 0x7d40c584e711a2 0xbfc33e83411296 0xac49e83f306d2))))) (q (q (q (q (w 0x194c19987c9128e 0x256c4a480a3015e 0xa42838953126a 0xac42c5402b8116) (w 0x18a051c18b0796 0x146428784230966 0xa82051c4e30146 0x261c56983370a0e)) (q (w 0x31c4a182d91202 0x141c17180a31296 0x31c4a186610616 0x252a053c9350052) (w 0x251c1f38887006a 0x2f41e5894a815f 0x118440a41118162 0x29c38281d705e6))) (q (q (w 0xb6449a830b12a6 0x44401480c71286 0x166c175851a814f 0x120c059823500a2) (w 0xa44ac8a430a0e 0x75c15282f280a3 0xc2c05380510e0a 0x250c19582d9126a)) (q (w 0x29e0888029018e 0xbcc237803d1031 0x290c38281d7015e 0x18dc322867500a2) (w 0x250c16c8111014e 0x141c4a9830b018e 0x24d4015808b0052 0x141c0628cf112b6)))) (q (q (q (w 0xf3c015403d8052 0x1fd454a85b480a3 0x362053c0250616 0x120c2d2859318d6) (w 0x373c0e682a312b2 0xf9401280a7042e 0x254c32989470bf6 0x252c219830b0666)) (q (w 0xa428382e30146 0xd8c4928ad2815f 0x169c2c840b3866e 0x2cc0cf8471102a) (w 0x13b418585070b36 0x108c23888ae8167 0x14340ed88cf00ca 0x15142a5849f0966))) (q (q (w 0x2cc27684330a0e 0x141c17180a31296 0xd040148953015e 0x28e1998953126a) (w 0xbfc057c1f31ad1 0xd04014836907e6 0xccc02880a3127a 0xac49a895b007a)) (q (w 0x24ba015c9530116 0x12cc2a2403d8a32 0x141c13640518866 0x22e014859b0056) (w 0x143415d85070756 0x1dda015c02b0052 0xefc3b584a101c2 0x25f4166879b0242))))))) (q (q (q (q (q (q (w 0x311c115822f0452 0x10043e983110626 0x2404486890b103e 0xb640f2872110f2) (w 0x9b42cd40a38ca6 0xeac0c78a608167 0xeec24840c5875a 0x31428d40c789ba)) (q (w 0xa4283802b0116 0x22e1fa81c28057 0x3863928df9098d 0x1e08d80070a5d) (w 0x1c946fc862b098d 0x146c2bd87268223 0x31628383ad018a 0x15d462980f71241))) (q (q (w 0x10cc2a8809d0a6a 0x141c031872718f6 0x3440ca8e92813b 0xb6404e830b1242) (w 0x256449e894b014a 0xcdc4a98943126a 0x25241b6836906c6 0x18b4040829310be)) (q (w 0x18c3928df9098e 0x67c1d982c30222 0xac10480c50b36 0x312040c0290a0e) (w 0x204283826d0b36 0x250a014c0290056 0x96419b82250632 0x243441d880b19b2)))) (q (q (q (w 0x194c6bb832f1506 0x256c49e8cf1053e 0x10144a2893512a6 0xefc225402b928a) (w 0x252c0e685610422 0xcdc1398aa705fe 0x21e466c825f04b2 0x5ac41d880b0fee)) (q (w 0xe6c701890d120e 0x194c1978d771242 0x254c4ad8cf1053e 0x25141f989490052) (w 0x206015802d0056 0x1a0c24182c712b1 0xc7c5538508813b 0x2961f983730ada))) (q (q (w 0x1e8c082853b0fb5 0x235c470876d1792 0x297c163869b11b2 0x219448585f905ea) (w 0x240409e8d7d1212 0x8a41178907116a 0x35dc486880b04b2 0x3161978653053e)) (q (w 0x3144ac86011d35 0x8940528943026a 0xa7c486880b04b2 0x22d46be809d065e) (w 0x24244328653120e 0x24844a980291aee 0xac4a284a51292 0xac016895b0102))))) (q (q (q (q (w 0x2522015c9210156 0x27600680819496 0x25140148953125a 0xae49a895b0056) (w 0x14b437c841f0a55 0x14ac37c40a58926 0x29605284210a06 0x3c9a062c43912b1)) (q (w 0x16ac72b40d18906 0x10cc0cb40f78906 0x8f41708204820b 0x1e243fd876b0f06) (w 0x1040d580270f16 0x60435d82750c4e 0x219446d825904be 0x20dc40f88050fe2))) (q (q (w 0x2b0c4188833106a 0x5dc14f83a10196 0x32e32485f9065a 0x37e439282670e4d) (w 0x1be428184928243 0x3a6c0d781b3151a 0x124c52a895082af 0x5640dc872882b3)) (q (w 0xfcc0ab86b517ea 0x14d4728894a82af 0xe7419b8553154e 0x22e4341883b114e) (w 0x55c10683a31176 0xa7c4a48eeb07e6 0x24842e3832d02ee 0xa46788f050196)))) (q (q (q (w 0x2ac015894512a6 0xbf42a840cb9242 0x29fa0abc483020a 0x1c9a0acc29f037e) (w 0x108a0b2c43302ae 0x3dc0b284af0c1e 0xe5c4198ba3128e 0x120c0828551066e)) (q (w 0xa7c49e81590866 0xa4052815681ef 0x2fd2052c72707e6 0x20d43f882130bde) (w 0x2a3419b81cd072e 0x3dc2e380a5154e 0x254c14f894912b2 0x3c14196802902ee))) (q (q (w 0x314490894519e2 0x3140de802b0196 0x2fd207bc02b0196 0x2a9c54683791262) (w 0x3c144ac8eeb014a 0xac07b85c7018a 0x2ac065892119e2 0x2744a240a59242)) (q (w 0x34560409d814a 0x254c04e8277128a 0x27605289450052 0x252404e80c50379) (w 0x2940158945001a 0xf8c264402b926a 0x276219848d095e 0xaa052c3f51295)))))) (q (q (q (q (q (w 0xac0fe80571d72 0x22e443e8aa88057 0x25e44f7405793fa 0xae2062caa910f6) (w 0xac4a240cb8162 0xac0c889588057 0xdb4190859a81ef 0x264428086830a36)) (q (w 0x1c9439386371a66 0x114c75c893512a6 0xc9c1a041058056 0x256c082857e82af) (w 0x114c0e5894302ae 0xac4a9893512b2 0x48207bceb901ee 0xa421b8eb30156))) (q (q (w 0x41601580f70d6a 0x22d448382551d65 0x3dc082895b1ac2 0x145c69940f792a6) (w 0x28b2082c7250e4e 0x914297415991a6 0x64c18c82d10286 0x114c1b183af0636)) (q (w 0x2bf406289468287 0xeac2cd836b03f6 0x254c0d382cb1292 0x10dc0dd82b70052) (w 0x273c09040c58056 0xa449a86a1018a 0x31ea062c02b086e 0x4144ac893d0616)))) (q (q (q (w 0x1a0c023894a8243 0x1404185899104de 0x69c699893d1292 0x48439286370e4e) (w 0xadc07b8921018a 0x254c014802b086e 0x24f41858a7e808f 0x31402389590546)) (q (w 0x18dc07b89531242 0xac21b82b70e4a 0xecc0c9859a808f 0x30f40e240c58756) (w 0x2ab428d412185b2 0xab4370859b0892 0x59616584530c2e 0x1a0c314834b13d5))) (q (q (w 0xec0b287c10146 0x3c4c6238947078a 0x31c2e184a10252 0x241c43c890109b6) (w 0x1f4c4ab890b114e 0x5c43298721121a 0xb2c0628a6b0666 0x256c49a8a3308a6)) (q (w 0x165407b8921008e 0x5964a980290056 0x5944a183631301 0x5960158453126a) (w 0x250c231876d0241 0x381c49c82930286 0xc2c0eb8a7f003e 0x114c15b893d0e0a))))) (q (q (q (q (w 0xb42090c9870bde 0x263c18d893d11e6 0x4840ab894306c6 0x3b1445888bb0fee) (w 0x24844ad865302ca 0xac014895308a6 0xeb207bc04701ee 0xb2415d859b030e)) (q (w 0xca46b84121818a 0xaec09583a88287 0x250c1b1831b025e 0x4ae49a895b0286) (w 0x95448388b51ac1 0x4ae4ac812b12b6 0x3b14097c8b515f5 0x3dc095895b0cea))) (q (q (w 0x11e023802b12a6 0x13344a583e3081d 0xbc2658029092a 0x1f147348f3281ef) (w 0x4442a2836d0aa2 0x18c421980290e4e 0x11c01584370066 0x1b8404381168257)) (q (w 0x114c24187630596 0x21e0158935008e 0x45e49a81e90f65 0x35408b8dc91295) (w 0x41e083896c822f 0x45a0a1c6990f65 0x95c4a38479020e 0x273c4a4895b12b2)))) (q (q (q (w 0x173c0a189350242 0x273c4a48257128e 0x10cc014895312b6 0xac49a812b008e) (w 0x2c82083c08712b2 0x251c2e7814901ee 0x21e4023895304ae 0x29ac0148255120e)) (q (w 0x256449a812b12b6 0x103207bc107010e 0xed41f186230196 0x11ec224894b0a6a) (w 0x15cc6258cf70942 0x251c0b884db15b6 0x173c53580cb9b16 0x251c3c28879114e))) (q (q (w 0x362c48689071216 0x256c490833304aa 0x41c07b89350c92 0xa44a9808712b2) (w 0x2562043c12b008e 0x11c01580f78066 0x13346738ccc820f 0x15bc4a5822907b2)) (q (w 0x3f42d580d1062a 0x10cc4d58135077e 0x6144418ae70906 0x236c43c8901103e) (w 0x303c320890d1016 0x16e437285930b7e 0xccc3908907116a 0x2344a18eb50ca6))))))))) (q (q (q (q (q (q (q (q (w 0xa422981910396 0x254c04380470056 0x346083895b12b2 0x11c01580f712b5) (w 0xefc117815881ef 0x331412c813d078a 0xa4c4058879116a 0x8d4480890d120e)) (q (w 0x194c26d81350e42 0xdfc4a1871701aa 0x2b0421984530906 0x11c4a98029010e) (w 0x34449080f70056 0x45e09e81ac820f 0x2434483880b116a 0x35408387211202))) (q (q (w 0x114c241837f1286 0x11c219802b0052 0x1c5c0688921010e 0x25644a980f70ca6) (w 0x157c5c3812c81a3 0x15142a8836d06d6 0x37e408881b9098e 0x11c21980290e4a)) (q (w 0x21c06886b503fa 0x3de4ad802b056e 0x3dc083c43712b5 0x22dc32040f78056) (w 0x30d446c869b0e32 0x1c7c3f7830b1816 0x4ae0f987b28243 0x48449e836905fe)))) (q (q (q (w 0x3acc49084db11a6 0x4e4472887d058e 0x11c21989490e3e 0x21c15185f90c92) (w 0x34401480f712a6 0xc2c12e41218056 0x482096c921128e 0xb941ac412191be)) (q (w 0x9c29d821b042a 0x4045c8831309fe 0x222441683c7047a 0x2384420878d0ff6) (w 0x1bac34d88d911ae 0x16fc60782750082 0x96412f8e3b0c72 0x207c40588b5058e))) (q (q (w 0x115422d844f10fa 0x243448387ef11ca 0x2b9c56b81391202 0x4841998255030a) (w 0xac1c4802901ee 0x254c2fc8649008e 0x9e04380d10546 0x11e3038e870e4d)) (q (w 0x21e2418a430469 0x1682068c5010579 0x3de21985250966 0x292090c02713c9) (w 0x29618582bd04de 0x3a44a580b10139 0x27626d8171194a 0x261c4bb8c1f0969))))) (q (q (q (q (w 0x19c04e87b90f76 0x10cc2a583370b36 0x136c5d28947014a 0x2524280830b0bf2) (w 0x33c40238959127a 0xa44a984270846 0x1c9c30382b70466 0xac21b80271bf2)) (q (w 0x21a023c95b0242 0xac4a985fb0bde 0x290c062409d804e 0xeec26140c588a6) (w 0x4f60138cf0826b 0x4a42a688450091 0x24341e287d3188e 0x30cc631878f0646))) (q (q (w 0x379c4518cdf0656 0x218464a414389b6 0x205440c8135183e 0xc2c0eb8a89085e) (w 0x2564062802a826b 0xc44440c5804e 0x26544308847067e 0x206423f83dd0002)) (q (w 0x10bc0c48135102a 0x250c19582d91512 0x2e9426d833706c6 0x75c382830b04de) (w 0xfd4257854a8003 0x21c00083aa8007 0xa44a98ba5128e 0xc2c04e8a43008e)))) (q (q (q (w 0x256422982b7127a 0x48409e802b004e 0x24e43b74001818a 0x1f344ca877d088a) (w 0x75c54488151032 0x21e16c832b0616 0x601380010101 0x1fdc45a88650431)) (q (w 0x24344838909130e 0x2060eb87051202 0x2e4204ec02716e5 0x188c23d813910fa) (w 0xd8c18c85530566 0x2c429a81431286 0xfd4074857112ca 0x251c4a587bb1146))) (q (q (w 0x95c13783511bce 0x5c432286b509b6 0x19c04340c58616 0xcdc1b1859b1286) (w 0xb640408c32810f 0x21c1c040818616 0x2044a18d690352 0x3144a481710bf2)) (q (w 0x4f40908001013a 0x254c014802b008e 0x13943f94081804e 0x21e4a4894b1b6e) (w 0x21c6528de70f75 0x191406e8667128e 0x20418582e302e2 0x9c090802b018a)))))) (q (q (q (q (q (w 0x274023800112a6 0x1382000c029027a 0xfcc1b48301012a 0xac0138001127a) (w 0x25640d389488003 0xa6121894a804f 0x1394079859f0989 0xae24385d107c6)) (q (w 0x203474d81a91929 0x195451c88231182 0x16546be8edd0c82 0x37447485ef0dfa) (w 0x30a023c00112a6 0x11f407d83dd1446 0x26a417b83131122 0x261c40f898d0efe))) (q (q (w 0x254c2ca80471162 0xd3c16c83270dfa 0x37447481d70002 0x96c3478018808f) (w 0x22fc40f834500ae 0x27bc5d188b11172 0xc9c16c834f008e 0x16542f78943127a)) (q (w 0xcc01381cb0de2 0x25144a988e90eb6 0x3acc06e8001002e 0x102436781ca8033) (w 0x16ac30a83e31286 0x251c4f6894b0136 0x207c11883ed077e 0x202c46d83411202)))) (q (q (q (w 0x164c3208ae7121a 0x2342df83b518de 0x1c7448388b50ca6 0x9e199800112a6) (w 0x11e00080f512a5 0x25142c280271d69 0x644ad8001002e 0xfb406440279d66)) (q (w 0x3ad400089530462 0x9c519893d0682 0x3acc00c895b0666 0x47a00cc95912a6) (w 0xdd40a7838700c2 0xb416583b30756 0x25143ad8105126a 0x462013c95b002e))) (q (q (w 0x1d6c082802703fa 0x5c4a2895b034e 0x1eaa013c0190002 0xfc7318adf045a) (w 0x136c17782f306aa 0x16cc380830b130e 0xefc4838231000a 0x4ec3c28ccb078a)) (q (w 0x242c453890d0616 0x240400c892109b6 0x254c32980010e32 0x303c03b876080af) (w 0xc2c38081dd00ae 0x1fdc4c38ccb078a 0x229c26d88d3121a 0x6449089011216))))) (q (q (q (q (w 0x1c6448388b510f2 0x254c1c180270ca6 0x19743d940578002 0x252c1f18057127a) (w 0x22d47628dcb0b56 0x8c4483894710f2 0x9c4a986530e32 0x1c0420340578706)) (q (w 0x15e02b8ac080c3 0x1db43c1822d03b1 0x117c5d3886d10d2 0x3c4c37580410076) (w 0x34a446986b70916 0x110c06381290606 0x24840b8865309b6 0x24044e889090032))) (q (q (w 0x241c43c890d0fa6 0xccc50f890b114e 0x1c044a9802700ae 0xee5198a6b0002) (w 0x3bc10780b1019d 0x16ac1f18c5f0c46 0x3fc23d86eb0a6a 0x125426d844319ee)) (q (w 0x8044a581710ca6 0x229c48388b510f2 0xccc1a08a1f1216 0x2402040c9530002) (w 0x194c48388b5022e 0xccc50f890d1016 0x28544a3408792a6 0xc2c04389430056)))) (q (q (q (w 0x1e14100894b05c6 0xccc1a08a1f121a 0x2044a489530002 0x248401380570076) (w 0x2bc3f5402b8032 0x24f40438943013b 0xd0404089490056 0x9c02b83330076)) (q (w 0x400b894512a6 0x664ac80191242 0x25cc3e381090f49 0xb6c2ef40278ee2) (w 0x261c1a7884d149a 0x64039402b93a2 0x63c2de85548077 0x18ac4eb85870b52))) (q (q (w 0xa2401884ed034a 0x824000846f0aee 0x2018c0190ebe 0x640af4057921e) (w 0x16ac0be860480e7 0x11c4a3893d13f6 0x19042df83b50776 0x207c40588b511b6)) (q (w 0x2b9c480890d120e 0x250c3298a1f0682 0x254c38b81cb01aa 0x3acc01d8935011a) (w 0x3ad400c875f00e6 0x3c2023c0571242 0x1642039c75f0596 0x240d2815d072a))))))) (q (q (q (q (q (q (w 0xa4c36f83af0672 0x44c88a7f0d06 0x1d7c01d86530e2e 0x254c00c846f00ae) (w 0x144c0e485dc8103 0xec38b81eb0a42 0x21e00c80570ebe 0xbc2037c38900dd)) (q (w 0x2074459806f01b6 0x224c44588830f0a 0x2f404383910a6a 0x16ac09b894b0582) (w 0x1cc49a830d0102 0x13c29f893d0e02 0x37401d800112a6 0x642378057008e))) (q (q (w 0x1a0c025894280df 0x1ec2bb8535082e 0x29944e889351466 0x261448086fd0682) (w 0x92c390813709ce 0x194c38b806f0666 0x374000803b12a6 0x11bc02b875f008e)) (q (w 0x14744eb404b8032 0x254a037c75f0a7e 0xccc01889350682 0x15c025894900de) (w 0x722018c03b0032 0x2fc208803d0a1e 0x2524276803104c2 0x6402b875f0096)))) (q (q (q (w 0x24f463b89348063 0x22ec02780730fee 0x194c2f689fd0726 0x12e2b283e0807b) (w 0x12ac44984f50439 0xffc50984490096 0xa54440878510ae 0x22c445d88b9003e)) (q (w 0x942df865b1b9e 0xc3449e89350bf6 0x194c027853f00e6 0x7b401e83bb0ebe) (w 0xc44a380dd092a 0x6401d804700ae 0xccc063403d92a6 0xec4a98653007a))) (q (q (w 0xf60188947008e 0xf453d404b9582 0x1bc1a0893480df 0xec025833312a6) (w 0x233c53287d880df 0xf544978469031e 0x1ce271875f0952 0x143c28c84030845)) (q (w 0x295c24385d100e6 0x15c01e894900de 0x16d200cc0310032 0x1ce44580578f0a) (w 0x9406c80571175 0xee43de40578616 0x165c14a8f1c80f7 0x373c00f80730dd6))))) (q (q (q (q (w 0xc2c05380bd00ae 0x1ec26b86ff004a 0x254c32980010666 0x37433d8d68803f) (w 0x644a5801f127a 0xec2fd80470096 0x25240378a57126a 0x25640188947007a)) (q (w 0x7e2fc83828033 0x2f2401380591abd 0x9e4e8800112a6 0x27445e886b11935) (w 0xf141df80268063 0x192460785bf0c82 0x400c824112a6 0x2e44738b7c804f))) (q (q (w 0xc401388bb116a 0x1924120802b1286 0xf8c18587010546 0x400c89530f3a) (w 0x22c4471871a804f 0xf8c2e880270fda 0x644a9879d0c92 0x12ea013c30b0002)) (q (w 0x18444184db0c92 0x254c013894b08fa 0x9e26d80190002 0xb1c5dc838511c9) (w 0xf8c2d283370d06 0xa6c33d81f3016e 0x24f479f85c70f66 0xa8c7598921004e)))) (q (q (q (w 0x25241c181fd0f3a 0x64000801f0c92 0x156200fc8df12a6 0x18541d38839051a) (w 0x1d742918726804f 0x5c4a2801f12b6 0x35844a9401f8002 0xee48388b50032)) (q (w 0x6c42d285890631 0x250c3d98bb3035e 0x19241f185d10e02 0x5042fc82a30f3a) (w 0x6400089530706 0x1e4c4a5403d803e 0x3acc4908649007a 0x252400f801912a6))) (q (q (w 0x24f409587ea807b 0x1e740a08943007a 0x7c00c89530706 0x237c0008017128a) (w 0x113c0ef8aea803f 0xcec21589f508b6 0xd3c16c83270262 0x165400087010c92)) (q (w 0xf64a980190bd6 0x22c419b89d116f5 0x250c4b68d5d04d6 0x24d44a98649007a) (w 0xf600080191466 0x25b429280970b61 0xc0a023c1bb1d6e 0x4a422887cd1146)))))) (q (q (q (q (q (w 0x96c4088bcd182e 0x5a4193881f13a2 0x136c1a789f50a72 0x2042025c70102e2) (w 0x96c67188211226 0x22840948f1317be 0x14e402587cb10ea 0xd3c193816913ea)) (q (w 0xf42e880471286 0x5c426d82711296 0x5c4a2801912a6 0x45198701126a) (w 0xf744258546807b 0x203c39c847f01f6 0x26344e887d70626 0x1a2416c8701103e))) (q (q (w 0x11e4a985950002 0x12ac02388b11ab9 0xc9c00c864907d6 0xefc51c404792a6) (w 0x6c4788823078a 0x11c4a5847d09a2 0x6432485950262 0x28cc16c800112a6)) (q (w 0x1c9200dc01f064e 0x173c3ae8001004e 0x12dc11481e2804f 0x22046a78a4703c2) (w 0x11e3808987103e 0x2f402388751895 0x9c4a5847d09a2 0x250c193801b0c62)))) (q (q (q (w 0x1d744ba833706ea 0x1ad44a488e9007a 0xfac00b89450032 0x28cc49a895b003e) (w 0x23a00dc9cf0002 0x322a013c98713a2 0x8542df82c50026 0x9c3f688b111c6)) (q (w 0x174427585a5039a 0xd3c5dc868307c6 0x192438082a30bf2 0x9e000801912a6) (w 0x35d401ec4bb1225 0x254c2fc86491daa 0x9a023c0010032 0x19ba013c01b14aa))) (q (q (w 0x136c4fa81690a72 0x12e5dc868d02e2 0x248401380471295 0x17e4380834f0096) (w 0xa8c65a8949003e 0x254c00d80190c92 0xf451a40278002 0x2fd419b894b1daa)) (q (w 0x24f42e38119028e 0x7c2fc81fd004e 0x41518cb51292 0x254c00d80190c92) (w 0xc741b0811a804f 0x1be40d8848d0632 0x174452a80a11d36 0x29b449b8180807b))))) (q (q (q (q (w 0x1eec3f7803f01d2 0xc2c2fc86490976 0x2a62023c17109b6 0x21ec42383371936) (w 0x126c1ef83191226 0x11f405481b10976 0xf44a58e9b1daa 0xfac38080471242)) (q (w 0x7c00b89450bf2 0x41518cb51292 0x254c00d80190c92 0x3a6a01ec0271286) (w 0xf449e81190c9e 0x192465a80271286 0xa8c4a981fd003e 0x5c4a280190036))) (q (q (w 0x184c08c40278002 0x249c4a9403d8eba 0xe1a023c0190002 0x28ec1d982d50502) (w 0x442025c75d033a 0x235202bc0190d6a 0x44a9818113e6 0x4442d240598032)) (q (w 0xf8c2e88059039a 0x248418580931296 0xc3c1a782d90096 0xf449e80470c62) (w 0x6c4a4801f03fa 0x9c3ae80190d6a 0x256c0008017128a 0x89c14188dc807b)))) (q (q (q (w 0x250c393872501c2 0x1ad4013875d007a 0x5c4a2895b0032 0x5fc4a540278002) (w 0xb1c49e88e31942 0x254c3248689117a 0x9c50b801b0546 0x6400b894512b6)) (q (w 0x222c417403d8002 0xd541ab88ff060e 0xc2c0b880df0d02 0x248429e84d5017a) (w 0x1c041c780ab1296 0xa8c00f83eb0c92 0x285c4a9801b0bf2 0x5c4a2895b004e))) (q (q (w 0x11e01e80010032 0xa6c33d86f501e5 0x24f405585c71ad2 0x9c50b803d008e) (w 0x25144ad801b03fa 0x248200dc001002e 0xec2e780cb0292 0x24343c2864907da)) (q (w 0x242c453890710f2 0x254c00f83330f86 0x252400d80010032 0x35c44a94027926a) (w 0x10a44b6403b8032 0xbe0ce89fb005e 0x96c1e280150ef1 0x241c1a7814b0146)))))))) (q (q (q (w 0x24343e98901103e 0x644a983330f86 0x1a0c34e40158002 0xf639a87330a6a) (w 0x49c12380f90b61 0x251410f8161119e 0x14bc18b4047802e 0x155c323869d1396)) (q (w 0xf419b80470576 0x139c0f480151286 0xbc490867d1296 0x1c04013803b0b9e) (w 0x251449a8a33005a 0x1f4c48089d1002e 0x254c19987c3121a 0x6c4a480010032))) (w 0x15803e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1867902),(1,1153041915560050814),(2,57728051781671),(3,72241361272592638654390301),(4,132507057758304),(5,8701416192574593135350146704580633),(6,5704785945),(7,84119686791209),(8,589390163537059698116874897606029726785565),(10,1026937276762267688),(11,1040449),(12,15301738541),(13,125357815463981),(15,125357814816796),(17,129660873150806793201623057),(20,12618577366787685802009),(21,68625756498172809354598458356903903287),(24,124828490529516060033114197),(25,139104395731046),(26,968391031161602144),(28,66498742336049359281422377),(31,84628386437721898168295441),(33,9076766467046702309459),(37,42041703622903917811625043678198497325),(38,19932356668),(39,132504104656992),(40,1153050709974827110),(41,71334150421572197374328861),(42,112159850864685),(43,1153060608868646957),(45,14228324417),(46,222654191878160),(47,72844901912763455643836512),(48,846789373845037587408418693145),(49,1153052360919990368),(52,132507057823788),(53,10478020876784850149393),(56,77380144830940816575168608),(58,99135754527523827993550865),(59,7140141072424295309030387215441937),(60,126940162754778232313184264),(62,131955422724237),(63,77380144848956863546777702),(65,96718677547953527160430637),(66,8892398118149216018528),(69,1153039714858549344),(72,9445872508951535878246),(73,26297272802364682087579673),(77,52174774963043871869655090817893900304),(78,959372836052852838),(79,117661972979867),(82,2854822095368585746674320050614690056363024409),(86,1071984266945118310),(89,9445602265482075816032),(93,968384433756291168),(96,215427259092146402988661293081),(99,37782916814587379480756249),(102,124826276857168573766443049),(104,633899657907512119646718247015),(105,609136625364841449492237844582),(106,138550947848237),(107,4056942485205441052270080718987286),(114,9445575239485258448941),(117,12885598236),(118,2292179710789637620600347480629273),(119,38551689132354932773772779985521844249),(120,1153027619290873884),(123,1058473466921992294),(126,32039338390617948640468996),(131,141300197212284),(133,2576088867913555241248216557174800),(134,58035154519354361671712809),(135,120407194820636),(137,120409073868828),(138,6378222002728342569702667002159780453390966744770501278933017),(142,118210252169363),(145,9445818464106740031689),(148,10478187516018175451148),(150,4056858288658416209653906291425321),(151,23958888556),(153,990879889287643164),(155,72846193315463453087678560),(157,8783306003243781053655862208815135),(159,5192905996973802609869859230367840),(160,38388006967745190874685481),(162,12913288357382577635351),(166,855784545320042598),(168,13135613129712254754857),(169,5111731781230624851584610340610118),(170,68916151172351655450157136),(172,102762605773350607828303876),(177,84628054252212832893640729),(179,26297272802366331422171161),(180,38387748641263418278666265),(188,125902470914157),(189,107606942294684201650921545),(197,122609975935072),(199,106113677910112),(204,141303418437728),(205,131956697792617),(207,106113677795424),(219,9076779986645838782627),(232,108203546837467972772372515),(234,1153056757490630839),(237,122610244370528),(243,96717644530285398955761693),(246,109961364054101),(247,5760360325715709542160222109540368),(248,4888635187877217166837695361368160),(252,783718705347706983),(256,38388006895679899315707929),(259,77380144857964065217855693),(261,1139541563380900010),(273,4612172460519162789913),(283,2761029),(284,427412266665259512823777056977336614010909),(287,102816082649132),(288,1860056472676130863),(291,129205569806511),(292,129205167022108),(293,9298122867040003465276),(294,208915598762085),(295,8892199942721368752172),(296,1878069771338358813),(298,1711436585461194781),(301,94902964501756147803594765),(305,1085493419445952713),(306,1062946280492335148),(308,4685909891720541560857),(310,1153027618821513312),(312,4685909891720541372441),(322,100067035119783),(323,9445818462457472614502),(328,913630881525942582308560486425),(331,881503981245039526145455161389),(334,17613974854745491238333836469593194500),(346,33852284353152725176008720),(347,140750441865342),(352,117657945448533),(353,106114751537196),(355,13577312605488040747049),(359,15237582592826782507035),(363,9445813951708402245758),(371,103366625961301252025802803),(372,77380144848955214816215136),(374,11437260579666835849238),(378,107599010140682712871411717),(380,76170222679938286517657629),(381,453135323713980694441245728841),(385,12986944723789992402969),(388,63473212956937098249030549277700767760),(401,4612172455021604470809),(402,77379923325862104066211936),(414,869297544701984920),(419,14966800539),(420,139104395730988),(425,37782916638933249178353690),(433,106115691405438),(434,314470019238978642115173998633),(436,106115691372670),(437,106115691307134),(439,1153027619760635948),(440,38388006967746290453422121),(442,9445872482560706568237),(446,9445840973306367795326),(447,9445840982102460817534),(449,327708),(453,1876008),(454,1022569908321459731210250272790),(460,139102919336032),(472,1499305),(480,945891975709215253539553198135),(488,106115422830718),(496,3763523139640452431888),(497,118210990497894),(499,13423403111),(505,16577388670),(506,16577650814),(507,93696436957031684236566569),(522,1711436585461309485),(523,132504104689760),(525,222658218901580),(530,1153027620029784108),(534,2292152472179321670602938149896224),(536,15495751454661412421644),(537,16576921702),(539,141304224292990),(540,141304224686206),(543,111225344855152483302187025),(545,37782916756040584928796701),(553,141303418986622),(561,15237474508084322050083),(562,114912724066400),(564,132505178579040),(565,114912723607648),(567,132505178546272),(568,114912455172192),(577,132507191197798),(578,9076816015442857935035),(588,126035128835753815358906393),(591,131403384602726),(598,122609976205438),(599,122610245099646),(600,132506789388390),(601,131407411134566),(617,7261949420227588158694346490978342),(624,1196076),(627,119311441666144),(632,1076488965479981159),(635,977397680794959969),(639,1860038329258098714),(643,141300197212256),(648,139103053766752),(649,121510732496924),(650,15369789542),(653,1153052361390276734),(655,139103926198368),(656,121509792972828),(662,8154442781860312129565),(663,131403116462125),(664,9298154428528259072029),(665,111225861386506195044180016),(667,1080995313886421095),(671,106113677393948),(677,1153056759436787838),(679,122610245099616),(680,1153056760510791806),(681,1108016365116571774),(683,122609976205408),(685,1004422574275289185),(686,1157563658806485089),(689,1062975419899781222),(691,8892384597999451160672),(692,13208364209366676987945),(693,106114751643692),(695,9076870068534930620518),(700,141302211256416),(704,7932969250889076572204),(709,9445732885817342558304),(710,9445732885816805687392),(712,9445723876418527690848),(716,4320462761115697567501607992893448),(717,106115691053182),(719,120409073803309),(720,9076870068534930358374),(721,1071984267951915110),(725,132506789159014),(726,128108474212454),(728,1053948428227395629),(730,84628017435286430506229768),(736,1049464070926041191),(737,186923084349525),(739,125355601059885),(741,108203546837467422681276486),(744,16577650790),(753,1031442525658071142),(755,12886147157),(760,1876181),(765,125357748199465),(769,7969961824275611672678),(771,140754468823084),(772,12987079838376353071129),(778,8781695138458540515430),(785,8191322758109136601190),(796,1603343596932366437),(800,1603340298196131885),(803,8191327264457543041126),(805,314463369556517323109019361288),(811,4612194980716457140249),(820,29319661241959790596562969),(825,12581102844469347541017),(826,138554573095021),(834,5192841618348624176098336503431264),(837,348489191183069069428713506585020611100768),(842,7969961829224621981798),(849,15369691238),(859,115465402853047008081149983),(860,9445732883617581105248),(864,111225344864155832655675433),(870,15369429094),(906,38085258972482821205245968),(925,111225787599524400567001129),(942,141304224292960),(943,141303418986592),(949,216056316706820),(950,218255339962372),(951,47189135462065029008588937867175264260),(952,220459195646028),(957,2892119),(958,3481897),(962,3547417),(967,562999987106652220),(969,563009332888379417),(970,93696436957031684169343001),(971,3350797),(973,215507366297616),(974,4685981958111746170921),(975,220455168622608),(977,224853215133712),(978,15237393441090730926099),(979,15385025937727857934371),(983,15790854307349468069923),(985,1327132),(986,4685896365526550503462),(991,135803109433446),(993,1711436585461653564),(998,3416349),(999,135255299866726),(1000,8117540284311662231647),(1001,3547421),(1002,77379370009135229238321248),(1004,5192893616968799191242416038731944),(1008,17248952416),(1009,1837677563565875290),(1011,532372554610990411323010080871),(1012,1335340),(1019,3547433),(1024,3350827),(1029,3547437),(1030,1896080320886358066),(1033,2393542227604802178607948161531912),(1035,3449143),(1039,3383611),(1053,3547457),(1057,1139536613565079654),(1060,3252551),(1066,51510160858682525777925392121121079300),(1074,3481969),(1079,3318097),(1084,3449173),(1086,3514709),(1088,3383639),(1091,3800421132487614603289),(1092,216061149134924),(1097,12617996332616766644249),(1098,38387563989156953713926185),(1102,132507057733676),(1107,3514721),(1113,3416421),(1114,3449189),(1120,3449191),(1125,192967377928208),(1127,106114550341728),(1129,186922882998291),(1130,11437553315291949621286),(1133,90673421238057828771667985),(1134,130307900006554),(1135,1744924),(1140,327704),(1159,1572991),(1163,125732454532875654873292825),(1169,34155881083312061513179161),(1177,11437427216151650689062),(1179,16624242828369326241873924),(1184,38387564200828335559090201),(1202,12987016787981637361696),(1205,8154447287659701805158),(1209,3911115109376611991556),(1210,1153027620230996064),(1211,3416405),(1212,3481957),(1213,16624242828372074685399044),(1218,77379222417164391754752096),(1219,3383607),(1222,3383655),(1226,3416445),(1227,135255098630363),(1228,21542969404),(1235,9445602263283522601104),(1237,13135613061535890055173),(1238,7971754532725062739510226304835588),(1244,14093884494345341952047),(1247,7748194939520982107760326575636496),(1250,1876114),(1253,100065961246871),(1255,1744936),(1256,3383679),(1260,5192893612737263701714228334493792),(1263,4612122919274195419168),(1266,360488),(1268,141300197097568),(1269,3911115109377417396240),(1277,119310501748832),(1278,13134568225872584286281),(1281,855784546192654486),(1283,1876121),(1287,34155881083312061513310249),(1291,139102516682848),(1292,106115691405456),(1294,12986944725439259844633),(1299,5679292583396372769274654231887897),(1303,111225344855152481691631633),(1305,442408),(1306,1720444883154165822),(1307,83569393999945),(1309,1139516821348753504),(1313,132504104607788),(1315,11585127268431583174698),(1317,1744940),(1318,11437553315291949621270),(1319,3121493),(1330,132504104607902),(1334,84628054252205136379322373),(1342,89464311009555305910837273),(1346,38388006945223344514359351),(1348,93695551328666912121307177),(1353,107606942240636058320150605),(1355,93696104717478324525719593),(1361,84627943648310134728556569),(1362,693275741587213894793495289881),(1373,118209782268051),(1385,93694961032856553415655449),(1388,4612082381929344098333),(1391,16624427273292065200537604),(1395,4612172464368527048755),(1399,562998337637859388),(1411,767561209928672056132652630020),(1415,106115691372688),(1431,1153027619291398207),(1453,108203546837467422882455593),(1458,13134590742770135670829),(1465,360476),(1480,1531277205324840985),(1490,250093207523047756379608817689),(1491,33853834064321745101848592),(1495,141304223744096),(1496,1720480069539774574),(1498,139103993372892),(1507,8389140541),(1508,118790096367881736891875413),(1510,14093884494345543311407),(1512,15237582615369187237914),(1517,1531272257522507853),(1519,12987016787981636968465),(1521,1765480877145907216),(1523,139104127590618),(1524,84628054252205136177995793),(1535,89464347826477860678475781),(1540,89464347826481709439066147),(1543,1603340847951945763),(1544,208915598811213),(1547,14093884494345543704638),(1550,107606942200102011533959173),(1551,15385052987366256058373),(1555,1067482317055287450),(1556,3726688208735562776580),(1565,135255098613907),(1568,38387564200828335626313769),(1569,1896074823731028036),(1571,10478020882282341179417),(1573,186922815889433),(1574,563009332955488324),(1575,4612172460519162675225),(1577,232759024658453856363122933785),(1578,37783101295536165806776361),(1586,4612140935321771122748),(1593,2892057),(1594,37783101322573159686701104),(1595,10920936402533539455001),(1633,1589840494832918615),(1640,71335183677961896250147016),(1643,74356907868128918665347224),(1647,12986944728738331598873),(1648,562998337772101692),(1649,38387564236874176417480720),(1656,360472),(1661,1531339878292955161),(1665,27985420348),(1666,609121812370690471340079358000),(1668,10330901809199625478152),(1683,12987079847173117632585),(1684,12987079838376621965344),(1704,4686036006804967432230),(1709,13208440776058035019814),(1711,118488824206716455900004368),(1715,693320777689975230534252699656),(1716,1745058),(1719,4612194984565821710396),(1725,24764194924),(1749,140754468823269),(1764,563003285574426684),(1771,132507057823962),(1779,27985420396),(1783,4612140914978322751500),(1795,93696104703966974746763283),(1833,100609542119447),(1851,118210252169378),(1859,139103926198300),(1881,1253404),(1884,1384601),(1894,3137877),(1906,96718677547956825762406441),(1907,109958210052137),(1909,105565331456057),(1913,1253420),(1920,49183545353306575972219338839082270724),(1921,1876012),(1929,1531279404549447757),(1936,1603340847951962213),(1948,96718234826097957221408785),(1952,139104396026049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478605 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x106c0818bd108b9 0x1ffc3b6886f00ba 0x1904346823d0ffa 0x303c1638259052e) (w 0x50462a88db05ea 0x252400a82a30bf2 0x202c48083eb0c92 0x219448388b5121a)) (q (w 0x7c19987c31212 0x6c000801912a6 0xa72013c9cf002b 0x16fc14b868d0082) (w 0xb1c6f782590c82 0xa8c2fc8141181e 0x219400a8495004e 0x241c484880b116a))) (q (q (w 0x6c19987c3121a 0x254c00c86490002 0x128200ac01f07d6 0x21f41dd88e909ba) (w 0x251c4a489fd1172 0x254c00c8649002a 0x1af41f784a08037 0x239c2e5801b0546)) (q (w 0x22e445a898d10fa 0x1a242ca89fd1162 0x1ad40cd80010c92 0x251c4a483bb0032) (w 0x23a200dc953002a 0x644a983831246 0x7e4a48015128e 0x1e2013c44d0861)))) (q (q (q (w 0x5b4154802108b2 0xc4411780270136 0x208c16c832704b6 0x286419b8c431286) (w 0xe0c474826d12ea 0x24d4519801f0eba 0x400b89450c92 0xeec00c86b50336)) (q (w 0x254c00a89471292 0xdd451d401f92b6 0x2482010c75d0096 0x1ad4171802101da) (w 0x7f400b89450c92 0x544a38001141e 0x8600c82a312a6 0x24f42e380570159))) (q (q (w 0x283c30e875d0042 0x256c00d801f03fa 0x251400c86b512a6 0x544a38001002e) (w 0x4bc5b2401b9292 0x254c32489490036 0x6e00a89470032 0x2ac096401f939e)) (q (w 0x7c32482a30036 0x5400c86b50336 0x1c4c6b3402192a6 0x6bc01281711296) (w 0x35a44908a3705f6 0x8449e80ab11be 0x115436188ef0f0a 0x66c00089530c92))))) (q (q (q (q (w 0x6c00a89470d6a 0x285c00c801f0546 0x400b894512b6 0xc2c2cc40218036) (w 0x2ac4a38921004a 0x8400f82a30036 0x5600c8953002a 0x250c00a809d1279)) (q (w 0x8400f879d0282 0x251400c89530036 0x3bcc00ac001002e 0x6e00a89e48033) (w 0xbcc17682dd10a9 0x861578a2e803f 0x1aa013c0151495 0xb662382b502da))) (q (q (w 0xbe01284d70c95 0x305c29982af17c5 0x44a989730ed6 0x9040b189ea8077) (w 0xe9401c403d97d2 0x67c0a6403986ba 0x15a42d540478b02 0x11bc36f86e30d06)) (q (w 0x254c57382388097 0xcdc60b8bcd0656 0x400a82c30752 0x356c0ff8d0480af) (w 0x1c9a02cc00112a6 0x256c3ae86070a3e 0x5c4a2801500bb 0x73c11c406b8002)))) (q (q (q (w 0x261c40f8a9711aa 0x41a78701002a 0x1a0c1b2406f85b2 0x54436f8547026e) (w 0x14c3b884691136 0x291c18982250202 0xb641a78a4313d2 0x252c3e58c471162)) (q (w 0x24f403788751896 0x400b8945009e 0x14e00a8cf10656 0x7b45ff8be915bd) (w 0x12c0168005039e 0x230454b8a4d11aa 0x1fb40298823102e 0x1c0403787b90f96))) (q (q (w 0x290c027805f127a 0x18fc328867513d2 0x6c4a986370c8a 0x250c035832b0e2e) (w 0x33c40008017128a 0xf8c0154005802a 0x33c400087010f2a 0x1382016c987002a)) (q (w 0x13c4ac8d6f0c06 0x251c273802d127a 0x1c84063894b1202 0x5467880050646) (w 0x44a98017128a 0x250c035832b0036 0x251420b8674800b 0xb60008717002e)))))) (q (q (q (q (q (w 0x99407c80370249 0x15ac1af823f0636 0x540b0818f119e 0xde0008017128a) (w 0x155c238856b134d 0x14e273858b0b22 0x14d42b58b2f0e69 0x14c421a86b9130a)) (q (w 0x139c01b805312d6 0x22d45ad817b128e 0x26344e887d310f2 0x252c480890d120e) (w 0x254c4ac86570e32 0x9c00b8945002a 0x14e00087010e2e 0xf842db81d31265))) (q (q (w 0x58c2da833712f2 0x1704127887b17d2 0x1f6425088150f76 0xfc41dd84990dc6) (w 0x17ec4a381530892 0x1c5c4a9815503da 0x248400d81fd00d6 0x5c4a280151486)) (q (w 0x22cc790406f8002 0x1b8c45f85e90b56 0x290c037846f0096 0x251400a895300a6) (w 0x24840168001002e 0x12e002806b0036 0x286439a84710fa1 0x11ec27f4053866e)))) (q (q (q (w 0x191c34a803b0a6a 0xb8c07c89cb0f4a 0x2d6c4e885f90e02 0xee4a98001131a) (w 0x15e425f848f09c1 0xf8c01d831b00a6 0xdc2e8894709ce 0x26ac549817b181e)) (q (w 0x21e445a886516b6 0x24244c689d10fa6 0x252c480890d120e 0x27a43c987190bf2) (w 0x251400a89530096 0xb40008701002e 0x14035801b1242 0x11044678052806f))) (q (q (w 0x237418d867906be 0x303c4a384e70076 0x21944d58a9302f6 0x24244e88879116a) (w 0x1c644a58901120e 0x254c4ac85f90cae 0x1c0438b8017128a 0x342201dc9210002)) (q (w 0xfc424c86850f76 0x17ec4a381530892 0x1c5c4a9815503da 0x5c4a2875f03fa) (w 0x22740048001004e 0x6c490802d0076 0xdc00a800500d6 0x14d40b0858c8097))))) (q (q (q (q (w 0x22043c2889301d2 0x312c05e887510fe 0x11bc3ea82c11296 0x1d7c004889d0096) (w 0x5401680370076 0x140008017128a 0xb6490801b00d6 0x7344a58d51008d)) (q (w 0x27a433a833d0f26 0x544a98425009e 0x25141ae89210e2e 0x24f401bc001002e) (w 0x16016806b000a 0x14016c01516e5 0x2b62002c0151de6 0x15c3b786e701c6))) (q (q (w 0x11c58783a500ce 0x1644d58c0f1526 0x27443e98879116a 0xcac389881f131a) (w 0x252c480890d120e 0xdc3c987191286 0x256433a85f9005a 0xc2c49e804f06de)) (q (w 0x254c00b8945002a 0x1c5c00c8921000a 0x17400a89e50002 0x400b8945002a) (w 0x3c02002c0271292 0x1400a80770612 0x1fbc18580010e02 0x19441df8c4e806f)))) (q (q (q (w 0x7a01dc00512a6 0x10fc607897b15be 0x19d42fc824105ea 0x22d44c3871712b2) (w 0x21e4469890910ca 0x4ec3808953120e 0x242c453801b0616 0x6449084db0002)) (q (w 0x7e002890d1202 0x5c25083c5006d 0x21e446989d1132a 0x6c185813b120e) (w 0x240426d890b114e 0x44a9871d121a 0x1c6201bc6b5000a 0x7e38b8675003e))) (q (q (w 0x29b418489370425 0x1fbc5f4816301d2 0x136c00b80150f76 0xc2c000870102e2) (w 0x26e2023c01b000a 0x73c3d3823b04ea 0x30a437789731002 0x2e442e1824d0fc6)) (q (w 0x25dc4ca8c1f11a6 0x6c4a98015008e 0x1c0401d800509b6 0x2e9c18140478002) (w 0x229c5f485c3049a 0x24643c28977132a 0xec26d891b1226 0x254c00d8005174a))))))) (q (q (q (q (q (q (w 0x3bc31f81148097 0x42f485ef07c6 0x2e9401d817109b6 0x14e4a9801b000a) (w 0x14c01b832b008d 0x251c00f86b50096 0x6c49e830b174a 0x254c0b882711296)) (q (w 0x24840028001005a 0x338c5d8401f8032 0x244c35b8bdf03aa 0x379c373847f1146) (w 0x25642ae86750446 0x1c4c01d84db0e2e 0x5c4138894b003e 0x24840028001005a))) (q (q (w 0x47427040378032 0x252c195894306ba 0x4016817104e2 0x7c00c8921000a) (w 0xf14024401f802a 0x1b422f88710f2e 0x21e418181290942 0x243448388a30fa6)) (q (w 0x7c632871d1a06 0xb401d80370d6a 0x254c00a892109b6 0x642f38019000a) (w 0x7e00a8cf08033 0x25ec5e485390f69 0x1dc4698c1d0f36 0x1fb443a88a11162)))) (q (q (q (w 0xb6444a89530bf2 0x136c1a781690616 0xde0008701000a 0x42e1803110e9) (w 0x2c3d74031800a 0x1ffc44a83350476 0x106c37781cf1052 0x126c0ac8c290ee2)) (q (w 0x544d588d31e26 0x136c00c8001002e 0x17e431c830b000a 0xfc6af400b92a6) (w 0x21d443f82410f0a 0x136c0008bc90016 0x254c2fc830b000a 0x15c405880428077))) (q (q (w 0x21f445380e90936 0x136c45d88b90f0a 0xec766800a8087 0x17441f180428017) (w 0x4458898d16b6 0xee1858953000a 0x136c4a180310015 0x2e944a3803b0e02)) (q (w 0x254c138894b0616 0x7c01681710002 0xda005c0050036 0x2c62083e30056) (w 0x1c040b882711296 0xc2c5d289470002 0x254c002801b127a 0x2562005c02d003e))))) (q (q (q (q (w 0x54005802b8692 0x256c0008017128a 0xe4393400b8032 0xd9c311855b0a02) (w 0x2aec08e828b03f2 0x13843f48099012a 0x6c0fe8923128e 0x5c4a2801912b6)) (q (w 0x252c06e8015092a 0x5c4000895304e2 0x2c00f8005005a 0x5c4a280150056) (w 0x600c895b0002 0x2522002c01d07f5 0x16bc000c001004e 0x561c580008017))) (q (q (w 0x200bc5f10001 0x71c00040199e06 0x761e680008037 0x200fc0690001) (w 0x19c400040278b8a 0x2e00583c88057 0x2016c6110001 0x2f9c00040318382)) (q (w 0xe61318000806f 0x201dcbb50001 0x1a8c0004043938a 0x1266688000808f) (w 0x2025c1230001 0x12c400040538ac6 0x1662f1800080af 0x202ec5ad0001)))) (q (q (q (w 0x210c00040678a2a 0x1ae143800080d3 0x2037cf410001 0x36ac0004073840e) (w 0x1e63e7800080ef 0x203dca070001 0xba4000408182f2 0x2366eb8000810f)) (q (w 0x2038c0710001 0x82c000408f8d9a 0x2660f88000812b 0x621c80910001) (w 0x246192805d01ed 0x1ca401d802b0845 0x19c02e80d28057 0x43c099403b8ba2))) (q (q (w 0x252a02ac05500ca 0x5c4a482690076 0x1ec4904065927a 0xc43d9406580ca) (w 0x1cec3268d7a8137 0x24841858aa4813b 0x1e14032894700f6 0x26c199871d121a)) (q (w 0x25244ad893d0032 0x28600d8935002e 0xf44242828500b1 0x10cc00b806706c6) (w 0x16406a8dc880b3 0x256c00c803b1296 0x5c4a4801b0142 0x1544257808c80b3)))))) (q (q (q (q (q (w 0x15bc03983e50092 0x19c241805708a6 0x2562039c433002e 0x1644a38073013a) (w 0x6c49a80a10032 0x26640f3405992b6 0x24d4775829f1d66 0x2f1c4908cf10036)) (q (w 0x256c02c8945001a 0x19202cc0171292 0x1dec03040658036 0x11c4a5847d1a4e) (w 0x248426d803312b2 0x5c4a4890f00f6 0x16449e8065128e 0x1c9c03b8e868067))) (q (q (w 0x25240758047886e 0x1860198059002e 0x1c943938997006d 0x1962198067086e) (w 0x10a039c5030a59 0x19c015809d9876 0xcc219807900e6 0x5c030805900d2)) (q (w 0x136421689588057 0xa7c01589470002 0x3bac00c8177065a 0x6c49a8065128a) (w 0x252402c803300c2 0x66409f4001802e 0xae21980670906 0x11bc521801f0dc5)))) (q (q (q (w 0xef4002401f8ebe 0xf041ab88ca800b 0x18ec3438c170042 0x17404c40218832) (w 0x12c03585668067 0x15c0cc802b08de 0x22c242402b8906 0x10cc00b806706c6)) (q (w 0x144401b404b8a0e 0x2c1a02cc7250e4e 0x1626e800500ea 0x10a030c1130b61) (w 0x1e4a032c0190b3e 0x8401e40698102 0x1eec47289130482 0x31346f38901076e))) (q (q (w 0xc2c38087190f26 0x108a010c5fd09ba 0x27a4237803900d6 0xe6000806712b2) (w 0xe401d80691295 0x256c48780171292 0xf603289210036 0x1c421d88cf0d15)) (q (w 0x124013807f08d2 0x25644f48057011a 0x9e000801700ce 0x8438c8a4f0b85) (w 0x137404d80270102 0x4032803d128e 0x5c4a4890f127a 0x248400d893512b6))))) (q (q (q (q (w 0x304460b88888043 0xf7c4ca8915108e 0x2b4c0608815102e 0x5c4a4803b1296) (w 0x2484185895b0e02 0xd3c16c801b126a 0xfac49e80211286 0xcc049894a807b)) (q (w 0x427c803d12b2 0xc2c48780171292 0xb6400d89351242 0x24f40108943069e) (w 0x252c2a18c528067 0xcc01c803d0076 0xc2c48780171292 0xb6400d89351242))) (q (q (w 0x24f40108943069e 0x107414580548067 0x168c3df85a08073 0x1b5c36483af0072) (w 0x8429f868500be 0x2400c890f13d2 0x107400b80570092 0x44ac803300ce)) (q (w 0x441ec80048013 0x2c448684c91546 0x123440a87bb10a2 0x35c39085d10a9e) (w 0x2417c802f04a2 0x6402480d50c6e 0x4033895900ae 0x24d449e830b12b6)))) (q (q (q (w 0x137401089430036 0x25244908033128e 0x26fa002c41d002e 0x1164167868713a2) (w 0xd4c63a8901089a 0x1934151841518aa 0x250c1a782d901aa 0x64004c5fd12b6)) (q (w 0xcc4a384f9000a 0x24d4490830b0042 0xd4a002c93d0036 0x19340048a8509f6) (w 0x250c1a782d901aa 0x14013801912b6 0xc2c0108033128e 0x24d4487893d1242))) (q (q (w 0x1c92002c07b0036 0x1d74004c399006e 0x448780050023 0x166c2358422800b) (w 0x15442a5858d0966 0x1400085070866 0x166c04480f08043 0x76c289854b0b1a)) (q (w 0xeb2013c53f0a0e 0x2ec4a58167066e 0xc2c28380171292 0x14fc00d8935127a) (w 0x4002804b1286 0x4cc04b8042805f 0x141c015858d00fa 0xce00080050a7e)))))))) (q (q (q (q (q (q (w 0x164403e83470265 0x5c019818b09ea 0x12c29f85070056 0x7da019c001000a) (w 0x14403181b706d6 0x148421184b30122 0x5c013802f0066 0x1400d85070866)) (q (w 0x272013c9210002 0xbe002843300ce 0x233c2cd849f0a35 0x42838021033e) (w 0x19cc6254021800a 0xce29a818b1296 0x84298844100a5 0x24840138033005e))) (q (q (w 0x5c4a4893d000a 0x94448b40218002 0x251c04080190546 0x248418580270042) (w 0x256c0158959127a 0x4002801b126a 0x2524075802180f6 0x309c4a14027802e)) (q (w 0x7dc08686350516 0x27c00d8935050a 0x185407b81b70df2 0x1934219806700ba) (w 0x344ad8cf1054e 0x844a280171292 0x12cc000802b12b2 0xe6002802f0846)))) (q (q (q (w 0x3ce435d83430e29 0x3bac2fe8ee50106 0xa9c3268bc7126a 0x2424432890d1076) (w 0x3449e8cf104aa 0x5c4a4802712b2 0x140158021128a 0x108c30f895b0002)) (q (w 0x3ae401c8947005e 0x844a2800d1242 0x86a017c0171292 0x3bac209800f0026) (w 0x6c00e8465126a 0xa9c490805d13f6 0x33c412a890d0fee 0x25240138959001a))) (q (q (w 0xac0108945002e 0xbc4ad8001000a 0x133c173880c801f 0x1a6c4a586250e0e) (w 0x154c47085350316 0xcdc1a187a30d06 0x3b940418f390d76 0x11ec49a8eeb0bfa)) (q (w 0x10cc03386f90036 0x241c153864d178e 0x243441d89011102 0x33c412a890910ca) (w 0x9c4ac800d127a 0x844a280171292 0x256c00080050056 0x162006c00f128e))))) (q (q (q (q (w 0x4002800d175e 0x117c11b800a8003 0x60478000800b 0x7a005c42100c1) (w 0x139c014400d805a 0x11bc3f085910b1a 0x2a240858126801f 0x15041fb803f0fa6)) (q (w 0x1eec48686ef0902 0x2bbc3c789df102a 0x641998d030e3a 0x26c26d830b02e2) (w 0x9e42ea40138002 0x26b43cf83dd0b3a 0x225c44d88490eda 0x58c66f81451132))) (q (q (w 0x381c01f8a6d01d2 0x205445f87bb1146 0x641998d030f1e 0x5c425583eb0026) (w 0x136c0eb830b0e0a 0x4e000809b1292 0xc6c00184ad000d 0xd8c1be837f0632)) (q (w 0x4c49a400387ea 0x5c00d8921127a 0x1040368004800f 0x287409484a117b6) (w 0x241c45187d310f2 0xdc438e8d03121a 0x1600084db0666 0x141b4811d0085)))) (q (q (q (w 0x641718a331292 0xfac00380171242 0xc8a002c95b0136 0x250c23180fd0c86) (w 0x11407c845301ca 0x4a409389590082 0x64199820104aa 0x1f4c4838669127a)) (q (w 0x312c43a887f10f2 0x252449a894b02e2 0x26c00d80171242 0x1ec4ad8001000a) (w 0x2143ea808c800b 0x139c4c28a650dc6 0x24f2003c02d08de 0x3c0ad815d1406))) (q (q (w 0x107c210853113b2 0xafc53288cf09e2 0x21d404386d91102 0x252c1258c4b0c6e) (w 0xb400d8333000e 0x25644f4800d08de 0x252449080050136 0x52007c001002e)) (q (w 0x64000833306e2 0x1b62007c09b001e 0xd8c18c80310a5e 0x2b6422189430c6e) (w 0x1c4a582c108fa 0x2564006846f005a 0x1400785071292 0x2ea003c09b002e)))))) (q (q (q (q (q (w 0x24f2006c00f000a 0xd8c15b82d70066 0x134467040138a0e 0x250c195800d1296) (w 0x248400386b50026 0x26c00b800f1292 0x164ad807b000a 0x7442b98c73144d)) (q (w 0x5c44c680cd0482 0x252003c0010be6 0x3a1c12385370492 0x2dcc00580370e52) (w 0x25641c189411286 0x25ca005c00100de 0x259435d80b50c7a 0x29b40748c091a52))) (q (q (w 0x1ee43f688a111c6 0x17cc18580070546 0x5c400c801b126a 0x252426d893d0016) (w 0x1bc4ac8689002e 0x39da003c001000a 0x1822005c0010fce 0x5c4005894b1986)) (q (w 0xec404d80310086 0x1bc4ac8689000e 0x24d2003c001000a 0x24f400d8501014a) (w 0x1c9c15b8077006e 0x1c02384370e4a 0x1bc49080171292 0x140088001000a)))) (q (q (q (w 0x421080d0800b 0x1603d8004800f 0x134c25c8e531469 0x14f4440898d13a2) (w 0x251a006c00107b6 0x1fbc63b400f800a 0x13463b40138002 0x64199893d1242)) (q (w 0x404d8015001e 0x1bc4ac401d80f6 0x256a00fc01d12b6 0xa4436040118022) (w 0x248418580190546 0x3c00081d70d12 0x7c00e80150022 0x29f2008c07b127a))) (q (q (w 0x7600088190efa 0x7e28380b312e9 0x6415182910e75 0x24844a389590616) (w 0x75c008800508a6 0x7ba010c001002a 0x1fd423187cd0046 0x2a2463b87ed0fde)) (q (w 0x74001894305b2 0x84008894b0032 0x251c00a830b110e 0x237c4908171000a) (w 0x33ec66b40038002 0x252c1fa801312ee 0xf9c490888709ee 0x252400a8011000a))))) (q (q (q (q (w 0xe000800f0006 0x252c01b83f5000d 0x221c03787250e4e 0x14490895b128e) (w 0x6c49a8011020e 0x7c001c0030002 0x123c02140078022 0xb6440980b10992)) (q (w 0x25241be84dd1286 0x252c01a818b07ea 0x75c1858025110e 0x24844a38007126a) (w 0x141c382800507ce 0x24f400080110006 0x34450400380f6 0x10a003c94b0c12))) (q (q (w 0x28cc0fe80310016 0x1c005c00305c6 0x137c1718a330dfa 0x24840b88005128e) (w 0x1e00080030136 0x400c837112b1 0x1e03d8006801b 0x252c1c687b901cd)) (q (w 0x137c0b880250016 0x28cc49089471dce 0x73417180050136 0xda418080b105fe) (w 0x4001800707e6 0x13c001400180f6 0x3451940058002 0xccc002800305c6)))) (q (q (w 0x752002c0190136 0x141b483f30a0e 0x256a001c0010006 0x1600080030eba) (w 0x144ad80010011 0x16a000c9450006 0x3d8001002e 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h46 h58 h60 h61 h64 h89 h90 h92 h94 h122 h124 h125
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2478605 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,(R u1 Z6 1),(R u1 Z6 1)⟩,Z976,Z1845,(R Z2669 u60 60)⟩,⟨⟨(R u71 Z366 71),Z3716,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1163 71),(R u57 Z2074 57),Z2805⟩,⟨⟨Z609,Z3873,Z609,Z609⟩,(R (R Z1390 u89 89) u92 92),(R u101 Z2304 101),(R u57 Z3012 57)⟩,⟨Z779,Z1602,Z2473,Z3337⟩⟩,⟨⟨⟨Z159,Z3591,Z159,Z159⟩,(R u82 Z1000 82),(R u101 Z1901 101),(R u37 Z2703 37)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3758,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1194,(R (R (R Z2143 u10 10) u46 46) u58 58),Z2836⟩,⟨⟨Z654,(R (R Z3957 u60 60) u124 124),Z654,Z654⟩,Z1502,Z2370,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨Z805,(R Z1632 u64 64),(R u121 Z2516 121),Z3388⟩⟩,⟨⟨⟨Z264,Z3635,Z264,Z264⟩,Z1054,(R u101 Z1939 101),Z2760⟩,⟨⟨Z512,Z3787,Z512,Z512⟩,Z1219,Z2218,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z720 7),Z4057,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1558,Z2392,Z3257⟩,⟨(R u90 (R u82 Z899 82) 90),Z1730,Z2573,Z3437⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3668,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u82 Z1109 82),(R Z2035 u39 39),Z2786⟩,⟨⟨Z564,Z3825,Z564,Z564⟩,(R u57 Z1254 57),(R Z2248 u60 60),Z2910⟩,⟨Z758,Z1582,(R Z2432 u103 103),(R Z3311 u124 124)⟩,⟨(R Z938 u3 3),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2643,Z3483⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3531,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z980,Z1865,Z2677⟩,⟨⟨(R u71 Z370 71),Z3722,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1171 71),(R u121 Z2096 121),Z2811⟩,⟨⟨(R Z623 u5 5),Z3877,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1400,(R u101 Z2317 101),(R u121 Z3036 121)⟩,⟨Z788,Z1606,Z2483,Z3351⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3602,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1025,(R u37 Z1908 37),(R Z2722 u61 61)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z3763,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1198,(R Z2164 u122 122),Z2843⟩,⟨⟨(R (R Z678 u10 10) u46 46),Z3973,(R (R Z678 u10 10) u46 46),(R (R Z678 u10 10) u46 46)⟩,Z1509,Z2374,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z811,(R (R Z1653 u92 92) u94 94),(R u121 Z2529 121),Z3397⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3645,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1067,Z2011,Z2766⟩,⟨⟨Z523,Z3793,Z523,Z523⟩,Z1225,Z2222,Z2888⟩,⟨⟨Z728,(R (R Z4137 u60 60) u124 124),Z728,Z728⟩,Z1563,(R Z2406 u39 39),(R Z3261 u125 125)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z1735 u33 33),Z2600,Z3449⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3689,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1132 7),Z2051,Z2792⟩,⟨⟨(R Z569 u10 10),Z3829,(R Z569 u10 10),(R Z569 u10 10)⟩,Z1355,Z2256,(R u57 Z2922 57)⟩,⟨Z765,Z1586,Z2440,Z3318⟩,⟨Z947,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2647,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z3550,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,(R Z991 u18 18),Z1869,Z2685⟩,⟨⟨(R u1 Z402 1),Z3739,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1177,(R u121 Z2109 121),Z2821⟩,⟨⟨Z631,Z3881,Z631,Z631⟩,(R Z1469 u61 61),Z2358,(R u121 Z3040 121)⟩,⟨Z796,Z1612,Z2487,Z3372⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3614,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1034,(R Z1931 u46 46),(R u101 Z2738 101)⟩,⟨⟨Z493,Z3775,Z493,Z493⟩,Z1202,Z2188,(R Z2857 u103 103)⟩,⟨⟨(R u74 Z685 74),Z3994,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1516,Z2380,(R (R Z3232 u61 61) u64 64)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z1657 u92 92),Z2542,Z3424⟩⟩,⟨⟨⟨Z293,Z3653,Z293,Z293⟩,Z1079,Z2026,Z2770⟩,⟨⟨Z532,Z3806,Z532,Z532⟩,Z1229,Z2227,Z2894⟩,⟨⟨(R u71 Z740 71),Z4154,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1568,Z2411,Z3294⟩,⟨Z921,Z1755,Z2618,Z3456⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3696,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1141 7),Z2055,Z2796⟩,⟨⟨(R u74 Z573 74),Z3833,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1364,Z2267,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨Z771,Z1591,(R (R Z2458 u46 46) u64 64),Z3324⟩,⟨Z956,Z1825,Z2653,Z3510⟩⟩⟩,⟨⟨⟨⟨Z154,Z3577,Z154,Z154⟩,Z995,(R u37 Z1885 37),(R Z2695 u124 124)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3753,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1187,(R (R Z2138 u46 46) u58 58),(R Z2831 u39 39)⟩,⟨⟨(R Z646 u69 69),Z3885,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2366,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z801,(R Z1628 u64 64),(R u57 Z2497 57),Z3382⟩⟩,⟨⟨⟨Z259,Z3618,Z259,Z259⟩,(R Z1046 u5 5),(R u101 Z1935 101),Z2754⟩,⟨⟨Z499,Z3782,Z499,Z499⟩,Z1212,Z2195,(R Z2880 u64 64)⟩,⟨⟨(R u7 Z713 7),Z4005,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1554,Z2385,(R Z3237 u61 61)⟩,⟨(R u65 Z856 65),Z1724,(R (R Z2563 u18 18) u58 58),Z3432⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3661,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1098 u18 18),Z2030,Z2780⟩,⟨⟨(R Z541 u67 67),Z3821,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u57 Z1248 57),Z2234,Z2906⟩,⟨⟨(R u71 Z748 71),(R (R Z4162 u60 60) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1578,Z2418,Z3304⟩,⟨Z928,Z1765,Z2632,Z3472⟩⟩,⟨⟨⟨Z360,Z3710,Z360,Z360⟩,(R u7 Z1149 7),(R Z2060 u103 103),Z2800⟩,⟨⟨Z599,Z3854,Z599,Z599⟩,Z1384,Z2276,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨Z775,Z1597,Z2464,Z3332⟩,⟨(R Z966 u67 67),Z1839,Z2660,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3527,(R u1 Z15 1),(R u1 Z15 1)⟩,Z977,Z1849,(R Z2673 u60 60)⟩,⟨⟨(R u71 Z367 71),Z3718,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1165 71),(R u57 Z2076 57),Z2806⟩,⟨⟨Z612,Z3874,Z612,Z612⟩,(R (R Z1391 u89 89) u92 92),(R u101 Z2307 101),(R u57 Z3013 57)⟩,⟨Z782,Z1603,Z2476,Z3338⟩⟩,⟨⟨⟨Z160,Z3593,Z160,Z160⟩,(R Z1021 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2710 37)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3759,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1195,Z2144,Z2837⟩,⟨⟨Z655,Z3960,Z655,Z655⟩,Z1503,Z2371,(R (R Z3205 u122 122) u125 125)⟩,⟨Z806,Z1641,(R u121 Z2519 121),Z3390⟩⟩,⟨⟨⟨Z266,Z3641,Z266,Z266⟩,Z1058,(R u101 Z1940 101),Z2762⟩,⟨⟨(R Z515 u3 3),Z3789,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1222,Z2219,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z722 7),(R (R Z4062 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1559,Z2394,(R Z3258 u125 125)⟩,⟨(R u90 (R u82 Z901 82) 90),Z1731,(R u82 Z2574 82),Z3439⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3670,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u82 Z1115 82),(R Z2036 u39 39),Z2788⟩,⟨⟨Z565,Z3826,Z565,Z565⟩,Z1341,Z2250,Z2911⟩,⟨Z759,Z1583,(R Z2433 u103 103),(R Z3313 u124 124)⟩,⟨(R Z940 u3 3),Z1799,Z2644,Z3485⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3534,(R u1 Z36 1),(R u1 Z36 1)⟩,Z988,Z1866,Z2679⟩,⟨⟨Z386,Z3724,Z386,Z386⟩,(R u71 Z1172 71),(R u121 Z2100 121),Z2813⟩,⟨⟨(R Z625 u5 5),Z3878,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1402,(R u101 Z2320 101),(R u121 Z3037 121)⟩,⟨Z790,Z1607,Z2484,Z3352⟩⟩,⟨⟨⟨Z185,Z3610,Z185,Z185⟩,Z1028,(R u37 Z1909 37),(R u101 Z2729 101)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z3764,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1199,Z2170,Z2850⟩,⟨⟨(R u74 Z679 74),(R (R Z3977 u60 60) u124 124),(R u74 Z679 74),(R u74 Z679 74)⟩,Z1510,Z2375,Z3211⟩,⟨(R u1 Z823 1),(R (R Z1654 u92 92) u94 94),(R u121 Z2532 121),Z3401⟩⟩,⟨⟨⟨Z287,Z3647,Z287,Z287⟩,(R Z1072 u69 69),Z2022,Z2767⟩,⟨⟨Z525,Z3795,Z525,Z525⟩,Z1226,Z2223,Z2889⟩,⟨⟨(R u71 Z733 71),(R (R Z4144 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1564,(R Z2407 u39 39),(R Z3263 u125 125)⟩,⟨(R u82 (R Z913 u66 66) 82),Z1749,Z2615,Z3451⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3690,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1135 7),Z2052,Z2793⟩,⟨⟨(R Z570 u10 10),Z3830,(R Z570 u10 10),(R Z570 u10 10)⟩,Z1358,Z2258,(R u57 Z2926 57)⟩,⟨Z768,Z1588,Z2444,Z3319⟩,⟨Z948,Z1818,Z2648,Z3505⟩⟩⟩,⟨⟨⟨⟨Z141,Z3572,Z141,Z141⟩,(R Z992 u18 18),Z1870,Z2686⟩,⟨⟨(R Z410 u10 10),Z3741,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1182,(R Z2112 u97 97),Z2824⟩,⟨⟨Z635,Z3882,Z635,Z635⟩,(R Z1470 u61 61),Z2359,(R u121 Z3041 121)⟩,⟨Z798,Z1614,Z2488,Z3373⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3615,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1036,(R u101 Z1932 101),(R u101 Z2742 101)⟩,⟨⟨Z494,Z3776,Z494,Z494⟩,Z1205,Z2191,(R Z2858 u103 103)⟩,⟨⟨(R Z702 u94 94),Z3995,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1520,Z2381,(R (R Z3233 u61 61) u64 64)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z1658 u92 92) u94 94),Z2544,Z3425⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3654,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1080,Z2027,Z2771⟩,⟨⟨Z535,Z3809,Z535,Z535⟩,Z1230,Z2228,Z2897⟩,⟨⟨(R u71 Z742 71),(R (R Z4155 u60 60) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1569,Z2412,Z3298⟩,⟨Z922,(R (R Z1760 u66 66) u97 97),Z2619,Z3458⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3701,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1143 7),Z2056,Z2797⟩,⟨⟨(R u74 Z583 74),Z3835,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1365,(R Z2272 u124 124),(R u121 Z2936 121)⟩,⟨Z772,Z1592,(R (R Z2461 u46 46) u64 64),Z3327⟩,⟨Z958,Z1830,Z2654,Z3512⟩⟩⟩,⟨⟨⟨⟨Z155,Z3578,Z155,Z155⟩,(R Z996 u18 18),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2697 u124 124)⟩,⟨⟨(R u65 Z424 65),Z3754,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1189,(R (R (R Z2140 u10 10) u46 46) u58 58),(R Z2832 u39 39)⟩,⟨⟨(R Z647 u69 69),Z3886,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2367,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z802,(R Z1629 u64 64),(R u57 Z2499 57),Z3384⟩⟩,⟨⟨⟨Z261,Z3619,Z261,Z261⟩,(R Z1047 u5 5),(R u101 Z1936 101),Z2755⟩,⟨⟨Z500,Z3783,Z500,Z500⟩,Z1213,Z2196,(R Z2881 u64 64)⟩,⟨⟨(R u7 Z714 7),(R (R Z4014 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1555,Z2386,Z3245⟩,⟨(R u90 (R u82 Z892 82) 90),Z1726,(R (R Z2565 u18 18) u58 58),Z3433⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3663,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1100,Z2031,Z2781⟩,⟨⟨(R Z545 u67 67),Z3822,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u57 Z1250 57),Z2236,Z2907⟩,⟨⟨(R u71 Z749 71),(R (R Z4165 u60 60) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1579,Z2420,Z3305⟩,⟨Z930,Z1773,Z2639,Z3477⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3712,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1151,Z2064,Z2801⟩,⟨⟨Z602,Z3861,Z602,Z602⟩,Z1386,(R u37 Z2291 37),Z2999⟩,⟨Z776,Z1598,Z2465,Z3333⟩,⟨(R Z969 u67 67),Z1842,Z2663,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3528,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z978,Z1850,Z2674⟩,⟨⟨(R u71 Z368 71),Z3719,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1167 71),(R Z2086 u33 33),Z2807⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,(R Z1393 u89 89),(R u101 Z2311 101),(R u57 Z3014 57)⟩,⟨Z783,Z1604,Z2480,Z3339⟩⟩,⟨⟨⟨Z161,Z3594,Z161,Z161⟩,Z1023,Z1905,(R u37 Z2712 37)⟩,⟨⟨(R u74 Z473 74),Z3760,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1196,Z2148,Z2839⟩,⟨⟨(R (R Z674 u10 10) u46 46),Z3961,(R (R Z674 u10 10) u46 46),(R (R Z674 u10 10) u46 46)⟩,Z1504,Z2372,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z807,Z1642,(R u121 Z2523 121),Z3394⟩⟩,⟨⟨⟨Z267,Z3642,Z267,Z267⟩,Z1060,(R u101 Z1941 101),Z2764⟩,⟨⟨(R Z519 u3 3),Z3791,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1223,Z2220,Z2886⟩,⟨⟨(R u7 Z723 7),(R (R Z4076 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1560,Z2401,(R Z3259 u125 125)⟩,⟨(R u82 Z903 82),Z1732,(R Z2588 u122 122),Z3443⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3674,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1126 u94 94),Z2048,Z2790⟩,⟨⟨(R Z567 u10 10),Z3827,(R Z567 u10 10),(R Z567 u10 10)⟩,Z1346,Z2251,(R u57 Z2920 57)⟩,⟨Z761,Z1584,(R Z2434 u103 103),(R Z3315 u124 124)⟩,⟨(R Z943 u3 3),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2645,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3540,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,Z1867,Z2680⟩,⟨⟨Z387,Z3727,Z387,Z387⟩,(R u71 Z1174 71),(R u121 Z2102 121),Z2815⟩,⟨⟨Z628,Z3879,Z628,Z628⟩,Z1411,(R Z2325 u125 125),(R u121 Z3038 121)⟩,⟨Z791,Z1609,Z2485,Z3353⟩⟩,⟨⟨⟨Z186,Z3612,Z186,Z186⟩,Z1030,(R u37 Z1912 37),(R u101 Z2732 101)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z3769,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1200,Z2174,(R Z2855 u103 103)⟩,⟨⟨Z680,Z3980,Z680,Z680⟩,Z1514,Z2377,Z3230⟩,⟨(R Z833 u18 18),(R (R Z1655 u92 92) u94 94),(R Z2537 u97 97),Z3408⟩⟩,⟨⟨⟨Z288,Z3649,Z288,Z288⟩,(R Z1075 u69 69),Z2023,Z2768⟩,⟨⟨Z529,Z3800,Z529,Z529⟩,Z1227,Z2224,Z2890⟩,⟨⟨(R u71 Z736 71),(R (R Z4150 u60 60) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1565,(R Z2408 u39 39),Z3292⟩,⟨Z917,Z1750,Z2616,Z3452⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3691,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1137 7),Z2053,Z2794⟩,⟨⟨Z571,Z3831,Z571,Z571⟩,Z1362,Z2260,(R u57 Z2927 57)⟩,⟨Z769,Z1589,(R (R Z2456 u46 46) u64 64),Z3321⟩,⟨Z950,Z1819,Z2650,Z3508⟩⟩⟩,⟨⟨⟨⟨Z152,Z3574,Z152,Z152⟩,(R Z993 u18 18),(R u37 Z1875 37),Z2689⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3750,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1183,Z2117,(R Z2829 u39 39)⟩,⟨⟨Z637,Z3883,Z637,Z637⟩,(R Z1472 u61 61),Z2361,(R Z3050 u124 124)⟩,⟨Z799,Z1617,(R u57 Z2490 57),Z3375⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3616,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1038,(R u101 Z1933 101),(R Z2748 u125 125)⟩,⟨⟨Z496,Z3778,Z496,Z496⟩,Z1206,Z2193,Z2859⟩,⟨⟨Z705,(R (R Z3996 u60 60) u124 124),Z705,Z705⟩,(R Z1522 u26 26),Z2382,(R (R Z3234 u61 61) u64 64)⟩,⟨(R u65 Z849 65),Z1712,Z2553,Z3427⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3656,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1092,Z2028,Z2772⟩,⟨⟨Z538,Z3818,Z538,Z538⟩,Z1231,Z2230,Z2898⟩,⟨⟨(R u71 Z745 71),Z4158,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1571,Z2414,Z3299⟩,⟨Z924,(R (R Z1761 u66 66) u97 97),Z2620,Z3467⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3707,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1145 7),Z2057,Z2798⟩,⟨⟨(R u74 Z587 74),Z3837,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1366,(R Z2273 u124 124),(R u121 Z2937 121)⟩,⟨Z773,Z1594,Z2462,Z3328⟩,⟨Z961,Z1831,Z2657,Z3514⟩⟩⟩,⟨⟨⟨⟨Z157,Z3579,Z157,Z157⟩,(R u82 Z997 82),(R u101 Z1891 101),(R Z2699 u124 124)⟩,⟨⟨(R u65 Z428 65),Z3756,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1191,(R (R Z2141 u10 10) u58 58),Z2833⟩,⟨⟨(R Z651 u69 69),Z3940,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2368,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z803,(R Z1630 u64 64),(R u57 Z2503 57),Z3385⟩⟩,⟨⟨⟨Z262,Z3620,Z262,Z262⟩,(R Z1049 u5 5),(R u101 Z1937 101),Z2757⟩,⟨⟨Z503,Z3784,Z503,Z503⟩,Z1215,Z2211,Z2882⟩,⟨⟨(R u7 Z716 7),(R (R Z4047 u60 60) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1556,Z2388,Z3246⟩,⟨(R u90 (R u82 Z895 82) 90),Z1727,(R (R Z2566 u18 18) u58 58),Z3434⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3665,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1101 u18 18),(R Z2033 u39 39),Z2783⟩,⟨⟨Z546,Z3823,Z546,Z546⟩,(R u57 Z1251 57),Z2238,Z2908⟩,⟨⟨(R u71 Z751 71),(R (R Z4166 u60 60) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1580,Z2427,Z3306⟩,⟨Z932,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2641,Z3479⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3713,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1158 71),(R u57 Z2067 57),Z2802⟩,⟨⟨Z605,Z3866,Z605,Z605⟩,(R (R Z1388 u89 89) u92 92),(R u37 Z2294 37),(R u57 Z3010 57)⟩,⟨Z777,Z1600,Z2470,Z3335⟩,⟨Z970,Z1843,Z2666,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3530,(R u65 Z31 65),(R u65 Z31 65)⟩,Z979,Z1852,Z2676⟩,⟨⟨(R u71 Z369 71),Z3721,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1169 71),(R u121 Z2093 121),Z2808⟩,⟨⟨(R Z621 u5 5),Z3876,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1399,(R u101 Z2313 101),(R u57 Z3015 57)⟩,⟨Z787,Z1605,Z2482,Z3341⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3596,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1024,(R u37 Z1906 37),(R u37 Z2716 37)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3762,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1197,(R u74 Z2150 74),Z2841⟩,⟨⟨(R (R Z675 u10 10) u46 46),Z3964,(R (R Z675 u10 10) u46 46),(R (R Z675 u10 10) u46 46)⟩,Z1508,Z2373,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨Z810,Z1652,(R u121 Z2525 121),Z3395⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3644,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1064,Z1957,Z2765⟩,⟨⟨Z522,Z3792,Z522,Z522⟩,Z1224,Z2221,Z2887⟩,⟨⟨(R u7 Z725 7),(R (R Z4111 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1562,(R Z2404 u39 39),(R Z3260 u125 125)⟩,⟨(R u90 (R u82 Z905 82) 90),(R Z1734 u33 33),Z2594,Z3446⟩⟩,⟨⟨⟨Z334,Z3677,Z334,Z334⟩,Z1129,Z2049,Z2791⟩,⟨⟨(R Z568 u10 10),Z3828,(R Z568 u10 10),(R Z568 u10 10)⟩,Z1353,Z2254,(R u57 Z2921 57)⟩,⟨Z764,Z1585,Z2435,(R Z3316 u124 124)⟩,⟨Z945,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2646,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3545,(R u1 Z42 1),(R u1 Z42 1)⟩,Z990,Z1868,Z2683⟩,⟨⟨(R u1 Z398 1),Z3733,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1175 71),(R u121 Z2106 121),Z2817⟩,⟨⟨Z629,Z3880,Z629,Z629⟩,Z1447,Z2356,(R u121 Z3039 121)⟩,⟨Z794,Z1611,Z2486,Z3359⟩⟩,⟨⟨⟨Z187,Z3613,Z187,Z187⟩,Z1032,(R u37 Z1915 37),(R u101 Z2736 101)⟩,⟨⟨(R u74 (R Z488 u66 66) 74),Z3773,(R u74 (R Z488 u66 66) 74),(R u74 (R Z488 u66 66) 74)⟩,Z1201,Z2177,(R Z2856 u103 103)⟩,⟨⟨(R u74 Z683 74),Z3993,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1515,Z2378,Z3231⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z1656 u94 94),Z2541,Z3410⟩⟩,⟨⟨⟨Z289,Z3651,Z289,Z289⟩,Z1076,Z2025,Z2769⟩,⟨⟨Z531,Z3801,Z531,Z531⟩,Z1228,Z2225,Z2893⟩,⟨⟨(R u71 Z739 71),Z4153,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1566,Z2409,Z3293⟩,⟨Z919,Z1752,Z2617,Z3454⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3694,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1139 7),Z2054,Z2795⟩,⟨⟨(R Z572 u10 10),Z3832,(R Z572 u10 10),(R Z572 u10 10)⟩,Z1363,Z2262,(R u57 Z2928 57)⟩,⟨Z770,Z1590,(R Z2457 u46 46),Z3322⟩,⟨Z952,Z1823,Z2651,Z3509⟩⟩⟩,⟨⟨⟨⟨Z153,Z3575,Z153,Z153⟩,(R Z994 u18 18),(R u37 Z1876 37),Z2692⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3752,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1184,Z2119,(R Z2830 u39 39)⟩,⟨⟨Z644,Z3884,Z644,Z644⟩,(R (R Z1494 u89 89) u94 94),Z2365,Z3158⟩,⟨Z800,Z1627,(R u57 Z2493 57),Z3380⟩⟩,⟨⟨⟨Z247,Z3617,Z247,Z247⟩,Z1041,(R u101 Z1934 101),Z2753⟩,⟨⟨Z497,Z3780,Z497,Z497⟩,Z1210,Z2194,Z2862⟩,⟨⟨(R u7 Z710 7),Z4001,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1553,Z2383,(R (R Z3235 u61 61) u64 64)⟩,⟨(R u65 Z853 65),Z1723,(R Z2562 u58 58),Z3430⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3658,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1097 u18 18),Z2029,Z2773⟩,⟨⟨(R Z540 u67 67),Z3820,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1234,Z2232,Z2901⟩,⟨⟨(R u71 Z746 71),(R (R Z4159 u60 60) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1572,Z2415,Z3300⟩,⟨Z926,(R (R Z1763 u66 66) u97 97),Z2627,Z3469⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3708,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1148 7),(R Z2059 u103 103),Z2799⟩,⟨⟨(R Z597 u92 92),Z3841,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1367,(R Z2275 u124 124),(R u121 Z2942 121)⟩,⟨Z774,Z1595,Z2463,Z3330⟩,⟨(R Z964 u67 67),Z1837,Z2659,Z3515⟩⟩⟩,⟨⟨⟨⟨Z158,Z3589,Z158,Z158⟩,(R u82 Z999 82),(R u101 Z1892 101),Z2700⟩,⟨⟨(R u65 Z431 65),Z3757,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1193,(R (R (R Z2142 u10 10) u46 46) u58 58),Z2834⟩,⟨⟨Z652,Z3944,Z652,Z652⟩,(R (R Z1499 u89 89) u125 125),Z2369,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨Z804,(R Z1631 u64 64),(R Z2511 u33 33),Z3386⟩⟩,⟨⟨⟨Z263,Z3632,Z263,Z263⟩,Z1051,(R u101 Z1938 101),Z2758⟩,⟨⟨Z509,Z3786,Z509,Z509⟩,Z1217,Z2217,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z719 7),Z4053,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1557,Z2389,Z3255⟩,⟨(R u82 Z897 82),Z1729,(R (R Z2567 u18 18) u58 58),Z3436⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3666,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1102 u18 18),(R Z2034 u39 39),Z2784⟩,⟨⟨Z552,Z3824,Z552,Z552⟩,(R u57 Z1253 57),Z2241,Z2909⟩,⟨Z754,Z1581,(R Z2430 u103 103),Z3310⟩,⟨Z935,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2642,Z3481⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3715,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1161 71),(R u57 Z2070 57),Z2804⟩,⟨⟨Z606,Z3868,Z606,Z606⟩,(R (R Z1389 u89 89) u92 92),(R (R Z2299 u46 46) u61 61),(R u57 Z3011 57)⟩,⟨Z778,Z1601,Z2471,Z3336⟩,⟨Z975,Z1844,(R Z2668 u60 60),Z3524⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
