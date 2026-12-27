import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 105564391079976) (lf 286725) (lf 286725)) (lf 59926672416781) (lf 8043744303020015894674) (lf 1153060609606910172)) (node (node (lf 82209907429036952849055752) (lf 117660629778496) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12282388627) (lf 68725718556749) (lf 3277079)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 34638576148527) (lf 15839568068) (lf 3375445)) (node (lf 123708011454621) (lf 44535120437257) (lf 1957999) (lf 12214919222))) (node (node (node (lf 319495) (lf 105564659515436) (lf 319495) (lf 319495)) (lf 7449468967) (lf 121510330671253) (lf 1153061709118423230)) (node (node (lf 14161191059) (lf 15301640259) (lf 14161191059) (lf 14161191059)) (lf 855785096552431766) (lf 139103053717661) (lf 3424547)) (node (lf 85837127663781805736280084) (lf 140200551866527) (lf 62129454243881) (lf 3440993)) (node (lf 55528088969221) (lf 1794255) (lf 13577312605488510992464) (lf 15301640199))) (node (node (node (lf 92368641532038) (lf 13087719478) (lf 92368641532038) (lf 92368641532038)) (lf 35737416605737) (lf 123709622509781) (lf 17248821441)) (node (node (lf 10537345173) (lf 16912449608) (lf 10537345173) (lf 10537345173)) (lf 12953526441) (lf 123710025195735) (lf 3359031)) (node (lf 2080595991) (lf 1441187618913386528) (lf 68727060930667) (lf 3309935)) (node (lf 1384489) (lf 13758931085) (lf 16778936498) (lf 10201137176))) (node (node (node (lf 9961593105864873607174) (lf 12482895930) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766673) (lf 14832853147) (lf 3227913)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 68723570860077) (lf 1585320401457250336) (lf 3195205)) (node (lf 18144022470681) (lf 46734143692805) (lf 139104127639781) (lf 3441021)) (node (lf 32438613270563) (lf 53331750363153) (lf 16980598971) (lf 10469531676)))) (node (node (node (node (lf 1335443) (lf 11274936360) (lf 1335443) (lf 1335443)) (lf 90673421238057828838834188) (lf 186923151433748) (lf 140754468831452)) (node (node (lf 10805715081) (lf 131954281152576) (lf 10805715081) (lf 10805715081)) (lf 1507506) (lf 123709890977949) (lf 3473689)) (node (node (lf 10404369013426501156891) (lf 139653278580836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 96114251522628260181950494) (lf 7449944167) (lf 3490133)) (node (lf 8265006124671490523280) (lf 12101532530700077023240) (lf 69826572574823) (lf 12886007872))) (node (node (node (lf 1368199) (lf 13892943916) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 990909030104334484) (lf 141304359002353)) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639129) (lf 9298167940976811344028) (lf 3424553)) (node (lf 121506572230805) (lf 9371810785588751483038) (lf 57731139051561) (lf 3539297)) (node (lf 56628003282983) (lf 1053962173398220994) (lf 13577312605488242360368) (lf 16107233392))) (node (node (node (lf 9887797112474236461060) (lf 116560447045686) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62126769446957) (lf 15101272277) (lf 3195139)) (node (node (lf 1237015) (lf 14362001487) (lf 1237015) (lf 1237015)) (lf 1414164371881812010) (lf 140202833862815) (lf 3359035)) (node (lf 6375858207) (lf 1153027620231053472) (lf 68726792478765) (lf 3441009)) (node (lf 10920688686960707141640) (lf 8707854109071898083468) (lf 843863) (lf 117657945423896))) (node (node (node (lf 1695889) (lf 123157785346106) (lf 1695889) (lf 1695889)) (lf 7084346957107568115856) (lf 9224371956933029675162) (lf 3162383)) (node (node (lf 10330320810210796666888) (lf 138552693194836) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723839311901) (lf 8302034753247350751392) (lf 3408201)) (node (lf 35736342732825) (lf 97926090784102505085681668) (lf 132507057823949) (lf 3359103)) (node (lf 10994736881380318601250) (lf 101553901283135817486237712) (lf 16846250171) (lf 13892812828)))) (node (node (node (node (lf 872488965) (lf 123156577386536) (lf 872488965) (lf 872488965)) (lf 96768634470540) (lf 119311307530437) (lf 1720444884026638398)) (node (node (lf 14027202705) (lf 1597512) (lf 14027202705) (lf 14027202705)) (lf 1507476) (lf 123709890928845) (lf 3391773)) (node (node (lf 120407060603027) (lf 138554572243056) (lf 120407060603027) (lf 120407060603027)) (lf 140200686117051) (lf 130857387475110) (lf 3162463)) (node (lf 1306066984232058915) (lf 876621) (lf 140203907735787) (lf 1105999))) (node (node (node (lf 40133852209157) (lf 125355869110316) (lf 40133852209157) (lf 40133852209157)) (lf 12819226791) (lf 122610110882003) (lf 17249067201)) (node (node (lf 15944596496389) (lf 17047249022) (lf 15944596496389) (lf 15944596496389)) (lf 12416639145) (lf 1826911) (lf 3162411)) (node (lf 720662262378037388) (lf 35738356260913) (lf 1630363545496281130) (lf 3457381)) (node (lf 127004935774371) (lf 5436448781) (lf 1153054011731837136) (lf 17046757502))) (node (node (node (lf 112710479126669) (lf 126456051843126) (lf 112710479126669) (lf 112710479126669)) (lf 91882494582086001678942224) (lf 1794139) (lf 3350935)) (node (node (lf 47830836387863) (lf 15436734566) (lf 47830836387863) (lf 47830836387863)) (lf 1126004372998078618) (lf 9371954918371161129118) (lf 3375425)) (node (lf 14966595743) (lf 581699) (lf 68727060930605) (lf 3539313)) (node (lf 10920940892388331929608) (lf 909391) (lf 2097368) (lf 131951596797976))) (node (node (node (lf 1695903) (lf 138550948364346) (lf 1695903) (lf 1695903)) (lf 8855301943827497287824) (lf 68725718605909) (lf 3293455)) (node (node (lf 1261025489527685128) (lf 126458199326806) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738356244527) (lf 1876069) (lf 3162443)) (node (lf 35736342700049) (lf 125358017388738) (lf 132507057627309) (lf 10201653272)) (node (lf 129204227498147) (lf 1008921229322190992) (lf 208915598770268) (lf 125354795368476)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138549740404776) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228259887) (lf 117112149942421) (lf 141304358756543)) (node (node (lf 1234000593027235859) (lf 14362001475) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1396149973036613654) (lf 123709890863261) (lf 3244321)) (node (lf 981886983952621714) (lf 105015911309487) (lf 62129454243941) (lf 3318163)) (node (lf 24741763391523) (lf 1695949) (lf 8855513644349823500462) (lf 14362001415))) (node (node (node (lf 40134926082057) (lf 139649520484396) (lf 40134926082057) (lf 40134926082057)) (lf 26941189365801) (lf 999917878962176198) (lf 17249050817)) (node (node (lf 10268876947) (lf 15033172040) (lf 10268876947) (lf 10268876947)) (lf 1581241) (lf 69825498701855) (lf 3391789)) (node (lf 990879889489035404) (lf 1441187619047702576) (lf 16846282987) (lf 3457387)) (node (lf 127005875298467) (lf 14832771277) (lf 1153054011597390000) (lf 100065759117336))) (node (node (node (lf 385041) (lf 105565599039546) (lf 385041) (lf 385041)) (lf 132504104607919) (lf 1558297154291458074) (lf 3514795)) (node (node (lf 118209782161559) (lf 16913129596) (lf 118209782161559) (lf 118209782161559)) (lf 35738222026797) (lf 1585320401457348688) (lf 3506497)) (node (lf 12819095703) (lf 1613893) (lf 68726792233005) (lf 3219847)) (node (lf 101166882300040) (lf 1958095) (lf 17181638840) (lf 94568469331996))) (node (node (node (lf 2214731785) (lf 12885491776) (lf 2214731785) (lf 2214731785)) (lf 1466531) (lf 53332555767837) (lf 3424531)) (node (node (lf 119309428007061) (lf 125359358771296) (lf 119309428007061) (lf 119309428007061)) (lf 35738356211743) (lf 1603338648727093284) (lf 3178833)) (node (lf 87046200935750735069642768) (lf 963883583311200390) (lf 139104127393965) (lf 11275395112)) (node (lf 1053937981860438178) (lf 14295916691) (lf 1711436585126035516) (lf 139648446742556))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274838056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 90671650296583557193433100) (lf 1744981) (lf 140754468946156)) (node (node (lf 10805715085) (lf 123158187999296) (lf 10805715085) (lf 10805715085)) (lf 12550824099) (lf 68725718556701) (lf 3375385)) (node (node (lf 32437673631771) (lf 126459138850916) (lf 32437673631771) (lf 32437673631771)) (lf 69823216705591) (lf 1876164) (lf 3391829)) (node (lf 123708011454609) (lf 12101532530700077023300) (lf 62129856929895) (lf 12482723847))) (node (node (node (lf 581639) (lf 11543273516) (lf 581639) (lf 581639)) (lf 7449600047) (lf 990910679573217476) (lf 1153061708313116862)) (node (node (lf 10403111059) (lf 15302418532) (lf 10403111059) (lf 10403111059)) (lf 855784546461073558) (lf 139103053652125) (lf 3227943)) (node (lf 85837127663781805736230924) (lf 140200551833775) (lf 57731273269289) (lf 3473761)) (node (lf 1368103) (lf 1794243) (lf 13577312605488510992432) (lf 15301927012))) (node (node (node (lf 92369178402950) (lf 12214403126) (lf 92369178402950) (lf 92369178402950)) (lf 26941055115281) (lf 14564384981) (lf 9482770506746634698944)) (node (node (lf 14295441557) (lf 17046683720) (lf 14295441557) (lf 14295441557)) (lf 12953526425) (lf 140202833862875) (lf 3408183)) (node (lf 4228112411) (lf 141300197744817) (lf 62129722712109) (lf 3342703)) (node (lf 57727649128487) (lf 15906611405) (lf 1040487) (lf 10201194520))) (node (node (node (lf 1187975) (lf 13893058618) (lf 1187975) (lf 1187975)) (lf 132504104607917) (lf 14967070875) (lf 3178765)) (node (node (lf 18143619768341) (lf 125358553464916) (lf 18143619768341) (lf 18143619768341)) (lf 68723570860061) (lf 1585320401323032608) (lf 3227973)) (node (lf 35736342749209) (lf 55530236715013) (lf 130307900350637) (lf 3473789)) (node (lf 58827831877675) (lf 62127843385361) (lf 17114816747) (lf 13087506460)))) (node (node (node (node (lf 1597587) (lf 13892911144) (lf 1597587) (lf 1597587)) (lf 90673421238059478307602444) (lf 186922681532436) (lf 2089087)) (node (node (lf 11879456905) (lf 138551351017536) (lf 11879456905) (lf 11879456905)) (lf 12349489300) (lf 139103053766869) (lf 3490073)) (node (node (lf 102815008792731) (lf 131956831289446) (lf 102815008792731) (lf 102815008792731)) (lf 106115691405495) (lf 61029808136231) (lf 3539285)) (node (lf 1335331) (lf 12101532530700077006856) (lf 69826572574767) (lf 1597447))) (node (node (node (lf 1630343) (lf 116559775957036) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 1761367) (lf 141304359002337)) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (lf 1515703) (lf 9298167940976811278492) (lf 3457321)) (node (lf 88521223348365) (lf 9371810785588483047582) (lf 62129453998121) (lf 3375461)) (node (lf 56628540153895) (lf 1679437) (lf 13577312604388730732592) (lf 16912449543))) (node (node (node (lf 9887797121270329483268) (lf 117659958689846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416572945) (lf 14564368537) (lf 3227907)) (node (node (lf 30238247673875) (lf 15033172047) (lf 30238247673875) (lf 30238247673875)) (lf 1414164371881811994) (lf 140202699612375) (lf 3277119)) (node (lf 10805829787) (lf 9445602264933327044768) (lf 68727060930661) (lf 3457393)) (node (lf 10920940892388331929636) (lf 663631) (lf 843831) (lf 123155503644696))) (node (node (node (lf 1302663) (lf 125356808634426) (lf 1302663) (lf 1302663)) (lf 8855301943827497320616) (lf 1810525) (lf 3211535)) (node (node (lf 10330320810210796666888) (lf 139652204838996) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570745373) (lf 9445746397716005191840) (lf 3424585)) (node (lf 53328528777241) (lf 97926681079912863791333380) (lf 132507057823917) (lf 3383707)) (node (lf 96218878664867) (lf 101553901350691461298487312) (lf 16846119099) (lf 116558702215196)))) (node (node (node (node (lf 2483101701) (lf 125355600674856) (lf 2483101701) (lf 2483101701)) (lf 129754184655018) (lf 119311307530389) (lf 141304358985967)) (node (node (lf 7674638256168252833928) (lf 1597519) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 139103322218709) (lf 3440925)) (node (node (lf 120409073885339) (lf 139654083887216) (lf 120409073885339) (lf 120409073885339)) (lf 106115691372703) (lf 15503769766) (lf 3211615)) (node (lf 11476983971) (lf 745551) (lf 140203907735783) (lf 1695879))) (node (node (node (lf 22541666230281) (lf 126455380754476) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 122610110881991) (lf 141304358904033)) (node (node (lf 46731190542357) (lf 647240) (lf 46731190542357) (lf 46731190542357)) (lf 12416639129) (lf 69825498701915) (lf 3195179)) (node (lf 990879889489084564) (lf 35738356260897) (lf 16040960235) (lf 3506533)) (node (lf 100617059377319) (lf 6241755205) (lf 1153054011731837104) (lf 85772107743256))) (node (node (node (lf 112711552966797) (lf 131953610063926) (lf 112711552966797) (lf 112711552966797)) (lf 97318524526761) (lf 6376104027) (lf 3416479)) (node (node (lf 47832447000599) (lf 16107044943) (lf 47832447000599) (lf 47832447000599)) (lf 1126004372998013082) (lf 9371950412022486253726) (lf 3408193)) (node (lf 10671579287) (lf 1614019) (lf 68726792429645) (lf 3252619)) (node (lf 10920940892388331913224) (lf 1712335) (lf 2097336) (lf 138548666662936))) (node (node (node (lf 927837191354318982) (lf 139650460008506) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827363070096) (lf 68725718605853) (lf 3326223)) (node (node (lf 1261025489527668744) (lf 131955757547606) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738356244511) (lf 59930162274341) (lf 3195211)) (node (lf 53328528744465) (lf 1630279) (lf 139104127590605) (lf 10469212167)) (node (lf 129205167038635) (lf 1080978823360118928) (lf 208915598770236) (lf 126454307012636)))) (node (node (node (node (lf 1105927) (lf 139649252048936) (lf 1105927) (lf 1105927)) (lf 4228243499) (lf 121510599237829) (lf 140203773386943)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 855785096552530086) (lf 139103322218653) (lf 3326241)) (node (lf 1286173) (lf 105015911309471) (lf 57731273498697) (lf 3342687)) (node (lf 55528088969251) (lf 1679555) (lf 9372026984762365821102) (lf 14362402902))) (node (node (node (lf 79791760533807327459983364) (lf 102266795671606) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35737416622125) (lf 999917878962176150) (lf 141304224686305)) (node (node (lf 10537312403) (lf 15301640264) (lf 10537312403) (lf 10537312403)) (lf 12416524441) (lf 105785658228184424664121374) (lf 3440941)) (node (lf 1302559) (lf 1441187619047702560) (lf 16040943787) (lf 3162479)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 2056403) (lf 102264782405656))) (node (node (node (lf 647185) (lf 12482797626) (lf 647185) (lf 647185)) (lf 106114751766697) (lf 14967087323) (lf 3547567)) (node (node (lf 118209782145171) (lf 17046683727) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026781) (lf 12986944728738600452128) (lf 3522881)) (node (lf 14966579351) (lf 46734412161093) (lf 132507057873125) (lf 3375485)) (node (lf 1400875) (lf 1712209) (lf 17114833147) (lf 100066027552796))) (node (node (node (lf 3288473609) (lf 12885549120) (lf 3288473609) (lf 3288473609)) (lf 1466515) (lf 68725987057741) (lf 3490067)) (node (node (lf 7969822190145161576596) (lf 126458870415456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 69823350956087) (lf 13134568226422339960868) (lf 3211601)) (node (lf 123705863954589) (lf 1035941177349128326) (lf 9298240007368016167116) (lf 11543085063)) (node (lf 1053944579064422562) (lf 14698602707) (lf 1711436585126035516) (lf 94569274638376))))) (node (node (node (node (node (lf 1204359) (lf 13087604776) (lf 1204359) (lf 1204359)) (lf 90673421238059478307651620) (lf 51132995510293) (lf 140754468946140)) (node (node (lf 11879456909) (lf 125357211287616) (lf 11879456909) (lf 11879456909)) (lf 12550824083) (lf 123709890978005) (lf 3408153)) (node (node (lf 32437539397651) (lf 131956697071716) (lf 32437539397651) (lf 32437539397651)) (lf 69823216705567) (lf 15839568068) (lf 3424597)) (node (lf 7084274890716363292816) (lf 12101424440460528091144) (lf 69826572574827) (lf 12483354682))) (node (node (node (lf 1122439) (lf 13087637548) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 990910679573217428) (lf 1148555359906676926)) (node (node (lf 14161207443) (lf 15436636262) (lf 14161207443) (lf 14161207443)) (lf 12953526455) (lf 9298167940976811344076) (lf 3375401)) (node (lf 88521223397525) (lf 140200551833759) (lf 62129454227529) (lf 3490145)) (node (lf 30239321546787) (lf 1925315) (lf 111225344864161882050265136) (lf 15436144742))) (node (node (node (lf 24740957921293) (lf 12214460470) (lf 24740957921293) (lf 24740957921293)) (lf 62125695672361) (lf 15101272279) (lf 3162371)) (node (node (lf 14295474325) (lf 14227767375) (lf 14295474325) (lf 14295474325)) (lf 12416524441) (lf 140202833862871) (lf 3506487)) (node (lf 4228112407) (lf 1153027620231119024) (lf 68726792478821) (lf 3375473)) (node (lf 26940786647049) (lf 14832738445) (lf 1040471) (lf 13892780056))) (node (node (node (lf 1302673) (lf 116560715481146) (lf 1302673) (lf 1302673)) (lf 132503030833297) (lf 14698569883) (lf 3195149)) (node (node (lf 18143619768329) (lf 126458065109076) (lf 18143619768329) (lf 18143619768329)) (lf 35738221912093) (lf 123709890961569) (lf 3227975)) (node (lf 53328528793625) (lf 46734412128261) (lf 139104127639725) (lf 3506557)) (node (lf 58827831894059) (lf 62128917192721) (lf 17114816731) (lf 10469572636)))) (node (node (node (node (lf 1597603) (lf 116559507521576) (lf 1597603) (lf 1597603)) (lf 97318390292621) (lf 1531274456545656852) (lf 8523604031)) (node (node (lf 11879587985) (lf 139650862661696) (lf 11879587985) (lf 11879587985)) (lf 12349489300) (lf 121510733455517) (lf 3522841)) (node (node (lf 120407194837147) (lf 138553901154406) (lf 120407194837147) (lf 120407194837147)) (lf 106115691405487) (lf 15973802182) (lf 3359063)) (node (lf 2617548835) (lf 647245) (lf 110621361578709332299202606) (lf 1597575))) (node (node (node (lf 1122313) (lf 117659287601196) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 52232641372183) (lf 17249067249)) (node (node (lf 15944596496403) (lf 16913031292) (lf 15944596496403) (lf 15944596496403)) (lf 12953526455) (lf 9298154428528259072156) (lf 3506473)) (node (lf 121506840682645) (lf 9371806279240076607646) (lf 1925227) (lf 3391845)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 141303419363565) (lf 16912539772))) (node (node (node (lf 9887797121271134814221) (lf 123157516910646) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 62126769446953) (lf 15101272217) (lf 3252619)) (node (node (lf 47830433718291) (lf 15301640271) (lf 47830433718291) (lf 47830433718291)) (lf 855786745484361882) (lf 140202699612319) (lf 3326271)) (node (lf 10805829783) (lf 1153027619828400288) (lf 62129722662957) (lf 3482023)) (node (lf 89464347790445215167578120) (lf 647239) (lf 712759) (lf 125354526933016))) (node (node (node (lf 1433735) (lf 126456320278586) (lf 1433735) (lf 1433735)) (lf 8855234388183685070992) (lf 53332555817045) (lf 3244303)) (node (node (lf 1261025489527685140) (lf 123159664394326) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1564735) (lf 9445746397716005126304) (lf 3457353)) (node (lf 53328528777233) (lf 125908377247941) (lf 139104396091597) (lf 3473791)) (node (lf 102816082665643) (lf 132506252353741) (lf 9372081034554964132026) (lf 117658213859356)))) (node (node (node (node (lf 4630585349) (lf 126455112319016) (lf 4630585349) (lf 4630585349)) (lf 129753983303820) (lf 121510330785989) (lf 141304358985919)) (node (node (lf 1543675923) (lf 14227767363) (lf 1543675923) (lf 1543675923)) (lf 34638307581975) (lf 123709890928797) (lf 3522845)) (node (node (lf 120409073868947) (lf 139654889193596) (lf 120409073868947) (lf 120409073868947)) (lf 140200686117039) (lf 130857387475110) (lf 3244383)) (node (lf 12013854883) (lf 876623) (lf 140203907735727) (lf 14227767303))) (node (node (node (lf 40133852274697) (lf 131952938975276) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 122610110881943) (lf 17249050865)) (node (node (lf 46730922074117) (lf 14227767368) (lf 46730922074117) (lf 46730922074117)) (lf 12953526441) (lf 69825498701911) (lf 3309867)) (node (lf 990879889489084556) (lf 35738356162593) (lf 16846266603) (lf 3539301)) (node (lf 127005875314855) (lf 5167947789) (lf 9445818464107209818288) (lf 92369177608216))) (node (node (node (lf 112161729937549) (lf 138550679928886) (lf 112161729937549) (lf 112161729937549)) (lf 106114751783085) (lf 6241869851) (lf 3482023)) (node (node (lf 84023517438318590189256710) (lf 16107823216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1126002723126591642) (lf 1843297) (lf 3440961)) (node (lf 12819095707) (lf 1630403) (lf 68726792429613) (lf 3449251)) (node (lf 101166882300070) (lf 1695943) (lf 17181638840) (lf 139648178307096))) (node (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 1499315) (lf 53332555767885) (lf 3490065)) (node (node (lf 119307280507029) (lf 138552827412566) (lf 119307280507029) (lf 119307280507029)) (lf 69823350956091) (lf 1603340847951945796) (lf 3244363)) (node (lf 53330676293657) (lf 56630687899719) (lf 139104127590573) (lf 10470088732)) (node (lf 102816082649251) (lf 14430150867) (lf 208915598639164) (lf 131951865233436)))) (node (node (node (node (lf 73735) (lf 100067101294636) (lf 73735) (lf 73735)) (lf 7449468971) (lf 121510599237781) (lf 1153061709118554334)) (node (node (lf 10403094675) (lf 15033172035) (lf 10403094675) (lf 10403094675)) (lf 855785096552530070) (lf 139103053717709) (lf 3359011)) (node (lf 33537319477269) (lf 140200551866551) (lf 57731273498665) (lf 3375457)) (node (lf 24741763391493) (lf 1794253) (lf 1974385) (lf 15033171975))) (node (node (node (lf 79791760605864921497911300) (lf 105565330604086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416622121) (lf 972895731106496662) (lf 17248952545)) (node (node (lf 117108525670547) (lf 15435874376) (lf 117108525670547) (lf 117108525670547)) (lf 1515689) (lf 105785658228184424395685918) (lf 3522861)) (node (lf 2214846487) (lf 11806208975238779502624) (lf 1941613) (lf 3211631)) (node (lf 8486285992611741450374) (lf 14832738501) (lf 2056371) (lf 105563317338136))) (node (node (node (lf 647199) (lf 13087752250) (lf 647199) (lf 647199)) (lf 97318390276241) (lf 14832853203) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 17047347326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723839311931) (lf 1585320401457348640) (lf 3547567)) (node (lf 14966841503) (lf 55530505183301) (lf 139104396091627) (lf 3391869)) (node (lf 32438747504683) (lf 62128917192781) (lf 16980599019) (lf 102265050841116))) (node (node (node (lf 5436088337) (lf 13893107776) (lf 5436088337) (lf 5436088337)) (lf 12550856883) (lf 53332555702301) (lf 3195157)) (node (node (lf 7969822186296669536392) (lf 131956428636256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 69823350956079) (lf 15839568068) (lf 3244369)) (node (lf 123708011454623) (lf 57729796874311) (lf 8855504637150434525356) (lf 11543830572)) (node (lf 1417261) (lf 14430134419) (lf 141304224768237) (lf 100066832859176))))) (node (node (node (node (node (lf 1335431) (lf 11274879016) (lf 1335431) (lf 1335431)) (lf 90673421238059478307651596) (lf 186923151433796) (lf 139105000063196)) (node (node (lf 14026940557) (lf 126456722931776) (lf 14026940557) (lf 14026940557)) (lf 12416606357) (lf 139103322218715) (lf 3424537)) (node (node (lf 50031738724379) (lf 138553766936676) (lf 50031738724379) (lf 50031738724379)) (lf 69823216672815) (lf 1892455) (lf 3473749)) (node (lf 8265006124671624773784) (lf 12101532526851584983048) (lf 62129856929839) (lf 12885426183))) (node (node (node (lf 1237127) (lf 11543314476) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 972894631594852500) (lf 17249067261)) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (lf 12416639145) (lf 8265136760400524181660) (lf 3408169)) (node (lf 86322065875085) (lf 7084410014100092207262) (lf 62129454227497) (lf 3514795)) (node (lf 30239724216359) (lf 1925339) (lf 13577312605488510795824) (lf 16107044871))) (node (node (node (lf 24740957888517) (lf 13893025846) (lf 24740957888517) (lf 24740957888517)) (lf 35737416605713) (lf 14564384921) (lf 3187075)) (node (node (lf 954848893111279762) (lf 14228774996) (lf 954848893111279762) (lf 954848893111279762)) (lf 1531963) (lf 123710025162911) (lf 3522871)) (node (lf 6375596055) (lf 1153027620231119008) (lf 59930565189677) (lf 3408241)) (node (lf 57727649128457) (lf 15906480269) (lf 1040439) (lf 116558433779736))) (node (node (node (lf 1433745) (lf 117660227125306) (lf 1433745) (lf 1433745)) (lf 132504104607889) (lf 16846119067) (lf 3326221)) (node (node (lf 18143619751945) (lf 131955623329876) (lf 18143619751945) (lf 18143619751945)) (lf 68723839311917) (lf 9445746397716005191888) (lf 3342663)) (node (lf 53330676293663) (lf 55531042021381) (lf 139104396091621) (lf 3539325)) (node (lf 10994736881380318609451) (lf 101553310987325458780586000) (lf 17114816699) (lf 10469629980)))) (node (node (node (node (lf 106663500726406) (lf 117659019165736) (lf 106663500726406) (lf 106663500726406)) (lf 130304007577741) (lf 1531274456545656852) (lf 69826438225983)) (node (node (lf 14027071633) (lf 589891) (lf 14027071633) (lf 14027071633)) (lf 1458324) (lf 139103053766813) (lf 3195163)) (node (node (lf 102814874558611) (lf 139653412798566) (lf 102814874558611) (lf 102814874558611)) (lf 106115691405471) (lf 15973802150) (lf 3490139)) (node (lf 2886000675) (lf 745549) (lf 110621361574202983892762670) (lf 1105992))) (node (node (node (lf 22541666164741) (lf 123156845821996) (lf 22541666164741) (lf 22541666164741)) (lf 16040452267) (lf 1540282755446259734) (lf 17249067233)) (node (node (lf 46730922074131) (lf 17046683715) (lf 46730922074131) (lf 46730922074131)) (lf 101717107875993) (lf 9298167940976408625308) (lf 3522857)) (node (lf 121506572181645) (lf 1581121) (lf 7449960491) (lf 3424613)) (node (lf 100616656707747) (lf 6241787981) (lf 132507192107217) (lf 17046683655))) (node (node (node (lf 95118293082253) (lf 125356540198966) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 1008925627905638552) (lf 3326211)) (node (node (lf 30238650343447) (lf 15302516836) (lf 30238650343447) (lf 30238650343447)) (lf 1126004372998078634) (lf 8265145767599913156766) (lf 3350935)) (node (lf 12819112095) (lf 565315) (lf 68727060930637) (lf 3506545)) (node (lf 10920940888539839889416) (lf 778319) (lf 17248755897) (lf 126454038577176))) (node (node (node (lf 1433759) (lf 131953878499386) (lf 1433759) (lf 1433759)) (lf 8855301943827497320592) (lf 53332555816989) (lf 3260687)) (node (node (lf 1261021641035644936) (lf 125358687682646) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738356244535) (lf 9445746396616225063072) (lf 3539273)) (node (lf 53330676293661) (lf 116561924366530) (lf 139104396091565) (lf 10200743943)) (node (lf 102815948431523) (lf 123709085556881) (lf 2072701) (lf 123155772080156)))) (node (node (node (node (lf 2483134469) (lf 131952670539816) (lf 2483134469) (lf 2483134469)) (lf 129754184654988) (lf 121510330785941) (lf 141304358887615)) (node (node (lf 1812127763) (lf 14228676692) (lf 1812127763) (lf 1812127763)) (lf 4228309015) (lf 139103322218701) (lf 3178785)) (node (lf 981871590655615122) (lf 140200686117023) (lf 130857387475110) (lf 3277151)) (node (lf 97867944738979) (lf 12175328519692063703106) (lf 140203773485287) (lf 14228185172))) (node (node (node (lf 40134926016521) (lf 138550008840236) (lf 40134926016521) (lf 40134926016521)) (lf 1450033) (lf 119311441649815) (lf 17249050849)) (node (node (lf 10182981046450943836164) (lf 14362001480) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12953526425) (lf 53332690001951) (lf 3375405)) (node (lf 990878240020267148) (lf 11806208975238779502624) (lf 15906726059) (lf 3359083)) (node (lf 127005338427555) (lf 14027432133) (lf 1153054011731607728) (lf 94568200896536))) (node (node (node (lf 253969) (lf 139650191573046) (lf 253969) (lf 253969)) (lf 132503030849709) (lf 6376087579) (lf 3490053)) (node (node (lf 84023517546408279781031942) (lf 16912449615) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9224227823600260169882) (lf 53332689952801) (lf 3473729)) (node (lf 14966579355) (lf 1728707) (lf 59930162339885) (lf 3187075)) (node (lf 101166412513416) (lf 1827023) (lf 1769656) (lf 92369446043676))) (node (node (node (lf 1140957193) (lf 13087801408) (lf 1140957193) (lf 1140957193)) (lf 1532083) (lf 68725987057749) (lf 3358995)) (node (node (lf 119307280507017) (lf 139652339056726) (lf 119307280507017) (lf 119307280507017)) (lf 35738356211759) (lf 1603340847951945764) (lf 3342667)) (node (lf 53330676293649) (lf 98531217821735768159698950) (lf 130307497500845) (lf 11274616839)) (node (lf 129205167022243) (lf 14698586323) (lf 1711436585126035516) (lf 138548935098396)))) (node (node (node (node (lf 188423) (lf 102266124582956) (lf 188423) (lf 188423)) (lf 4228243495) (lf 119311307415701) (lf 1153061709118554302)) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (lf 828762948696850582) (lf 121510330736797) (lf 3391779)) (node (lf 51131384569877) (lf 140200551866543) (lf 62129454243913) (lf 3408225)) (node (lf 55528357437477) (lf 1925325) (lf 62129856913457) (lf 15033491552))) (node (node (node (lf 83572548509830) (lf 12214362166) (lf 83572548509830) (lf 83572548509830)) (lf 62126769446959) (lf 999917878962077846) (lf 17248952513)) (node (node (lf 14295408787) (lf 16107044936) (lf 14295408787) (lf 14295408787)) (lf 1515673) (lf 105785658223678075989245982) (lf 3178801)) (node (lf 4228128799) (lf 1441187619047604256) (lf 62129722712165) (lf 3285391)) (node (lf 8486322024707362447494) (lf 15906480325) (lf 1728691) (lf 13087473688))) (node (node (node (lf 647215) (lf 12482838586) (lf 647215) (lf 647215)) (lf 132503030833321) (lf 16846135515) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 117661971955796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33539064438813) (lf 12986944728738600452128) (lf 3178821)) (node (lf 1318945) (lf 55531042054213) (lf 132507057873069) (lf 3416479)) (node (lf 58827026571307) (lf 62128917192777) (lf 16980599003) (lf 105563585773596))) (node (node (node (lf 5436219409) (lf 116561118134336) (lf 5436219409) (lf 5436219409)) (lf 12282388643) (lf 68725987057693) (lf 3211543)) (node (node (lf 7969822190145161576584) (lf 138553498501216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 69823350956063) (lf 1933541) (lf 3342673)) (node (lf 123705863938193) (lf 57729796874309) (lf 9298240007368015970476) (lf 12214255623)) (node (lf 59926672416805) (lf 14698569875) (lf 141304224768221) (lf 102265856147496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245e24784a30751 0x219448cc35f080d 0x175a48dc85f10d6 0x5ec039491d857a) (w 0x1d5c35f491f82fe 0x94603082510cd2 0x193e00186510c9d 0x12b235fc53d09fd)) (q (w 0x1d4c37a44ad874e 0x248600183970c96 0xc9a491c0ab051d 0x13fa492c06500ce) (w 0x125c1d449278ace 0x1d7c3814929890e 0xea2496c6d31257 0x1b6a497c48b093a))) (q (q (w 0x1d3439846db8cb6 0xc326864a9263 0x19243ac866a8c97 0x40c326c00300c2) (w 0x48c0908047020a 0x24d615585d29267 0x1b0249bc7550da9 0x172c42146c18ed6)) (q (w 0x24ee15e85d29273 0xa3249ec2750b81 0x9d4154893f8186 0x250e22585d49283) (w 0x1b4c4a2c75f0eb9 0xcec4a4c5f5128f 0x25364a3833a9297 0x16e24a5c1751295)))) (q (q (q (w 0x1964384494f846e 0x1c260ba833a8cb3 0x13fa4a8c447116d 0xafc2e949538ad6) (w 0x255e1ac840a92ab 0x19ca4acc2b90ba5 0x1b9c328c0610ca2 0x1b9e15d82908ce7)) (q (w 0x19724adc0c5051d 0x18401e86690eae 0x257e24185f492bb 0x1a124b0c76b0eb5) (w 0xfd421c49638ebe 0x85c04385b892cb 0x1702043c56b04ca 0xdb427e496787ee))) (q (q (w 0x25ae0b4834092d3 0x25b60a980a301b9 0xa724b7c5e10b81 0x9d4144497184ea) (w 0x1da63b5876892e7 0x25d623c816f09b9 0x175a363c65b0d8d 0x2fc1454977888e)) (q (w 0x25143a3497984f6 0x25f6299850c92f7 0x1c7a4bfc3f50879 0x260e3ae89818ebe) (w 0x112c2eb498589ba 0x1c924c4c2bf130f 0x262e36c87258e4e 0x251c1a0498d89ba))))) (q (q (q (q (w 0x26462ed8602931f 0x10924c9c4a10c09 0x158c27f4995892a 0x26662088502932f) (w 0x37a4cdc359084d 0x267614d829f02b2 0x267e13a82ab0519 0xe5c33587590de5)) (q (w 0x9e414449a180c2 0x269622185d49347 0xa3a4d3c157022d 0xaac2ea49a984f2) (w 0x238431788ea9357 0x26be2de8288935b 0x217642e8785001d 0x1aec397c7550e5d))) (q (q (w 0x1e5c46380728d77 0x26ce31c85d89363 0x3a4dac6370bb1 0x9dc1444897912e) (w 0x1ace3ac86b2936f 0x1c0a4dcc5750c05 0x26ee27189819302 0x9ec4dec0b90515)) (q (w 0x1ae63af86b8937f 0x1d6434749c18da6 0x18242ee892e8d1f 0x11e44dd49c38c06) (w 0x271e1fb8424938b 0x13ea4e4c56f0c05 0x1aee2aa820b0d76 0x1cb2188c31105a1)))) (q (q (q (w 0x27363a389cb8ebe 0x1d1a4e7c5ab09f6 0x27462d587030ebe 0x1ca34ac65b0d29) (w 0x275611389d3829e 0x16aa4ebc7270ec9 0xc3c03949d98e8e 0x276e38f84e2861f)) (q (w 0x17ca4eec74d0ec5 0x179c16b49df8aaa 0x2786177833685af 0x75a4f1c5db0c01) (w 0x1d7c34849e5836a 0x279e2ba84fe8d23 0x84a4f4c22d00e5 0x189c2e849eb83de))) (q (q (w 0x27be23b84e293db 0xc5618a831700e5 0xc5e22b845509bd 0x17744f8c5df0751) (w 0x276e32989da93e7 0x1ca4fac31d0539 0x53c4f4425384a6 0xc3a4f4c2d105aa)) (q (w 0x179c48a430d861a 0xfd4212430f8bc2 0x7bc16a49f78942 0xc0e181888c93f3) (w 0x18ac4fdc4c50c41 0xc7c190807293fb 0x194c381840a93ff 0x23fc173882e9403)))))) (q (q (q (q (q (w 0x281616c88709407 0xb3a503c6270c09 0x1bcc1cb43198632 0x28264e685aa8de7) (w 0xc62505c5890b41 0xc6c168431983da 0xc6618c80730216 0x1d8418dc7550e09)) (q (w 0x17d44a3833c8e0b 0x18ec4704a0d85de 0x118c2684a0f91ce 0x1940c44a1182ae) (w 0x15b44f84187830e 0x62630486050aba 0x166c11a822f059d 0xf942d549f18a66))) (q (q (w 0x1d643244a13849e 0x191c3788396942b 0x99c12c80728de3 0x99e0da850e84b3) (w 0x170250bc55b09f9 0x25843644a198a72 0x286e17d833892c3 0x1b2a50ec3f70851)) (q (w 0x184184866f0e7e 0x5e401c83e68d97 0x19a432386970df2 0x72c0e9821f00c2) (w 0x118408b407d80fa 0x1dac3864647813a 0x28762458a1c8e1b 0x5d450fc98f0be5)))) (q (q (q (w 0x288e31f85d29443 0x289628e81ab0395 0xce2513c72d09ed 0x28ae2f98a29928e) (w 0xcb41a54a2d85de 0x24a21a5c06704c2 0x24a630486030bba 0xe22517c0d9053d)) (q (w 0x1a1a518c52b07be 0x1c9c3454a33926e 0x8ac0c981fa946b 0x28e60298216946f) (w 0x74a51dc2d90671 0x6bc14d4a3d833a 0x29062b984fe947f 0xd641af84fd1211))) (q (q (w 0x1434119859a9487 0x290c1c183730a26 0x290e2ed88dd0bba 0x3ca522c44d0ba9) (w 0x29260b58a478072 0x1822525c4470ba9 0xd7c2074917922e 0x293e2a684f6949b)) (q (w 0x13ea528c4791499 0x102a529c35f0a4a 0x13ec39886550e0e 0x1a9a52ac35f0a7a) (w 0x258c3814a579396 0x5d452680f30e07 0x24a4304890108d6 0x24a601c88dd1162))))) (q (q (q (q (w 0x258e355874d0d11 0x93401c81d301e6 0x13e252dc17514b3 0x5a419d472d8e5a) (w 0x1bd637a839694bb 0x248a52ec2db14b9 0xf7c2714a5f8b7a 0x298e15e828894c3)) (q (w 0x142c4874a658b7a 0x72c2d48a430706 0x244c480824d07be 0x18e431a8637111a) (w 0x17f62ed835f0bfa 0x29543ea89291119 0x17f42e982bf0572 0x1a9c2ed8a651036))) (q (q (w 0x1cb432987470dd2 0x24dc37545fd86be 0x5d41c5833f0ca7 0x2404126872d87be) (w 0x24a431a86371226 0x1f5444682ef0072 0xaac15f82b910ae 0x67c41c85790512)) (q (w 0x27cc2f088730b7a 0x176c1af88b111ba 0x298c40d45fd8bfa 0x17f62ed85bd0bfa) (w 0xcfc494c9370d51 0x2402521c1d3126f 0x297c2fe4a558c6e 0x297e31a893a8bfb)))) (q (q (q (w 0x149429489131036 0x138a2fec5db0bfa 0x29044f94a639316 0x17f448488b111ba) (w 0x2cc52445fd8bb6 0x29a61e0850494cf 0x74a354c7550d51 0xee43044a6b9252)) (q (w 0x18e42e943b98776 0x176c2fe88c294db 0x29be0da829a8bfb 0x19a2538c5cb10ad) (w 0x29ce03086f90eae 0x85232ac6550d55 0x55c08c46ab80a6 0x574136834894eb))) (q (q (w 0x13b4269806500de 0x5ac44689010882 0x9b60af88dd02d2 0x10a413680c50ff1) (w 0x6242bc83bf0846 0x177c2dd89c30772 0x17f4475892f13e6 0x176c46e85dd1162)) (q (w 0x13bc1db84228313 0x108c07c842884db 0xefc4e140f98b76 0x6243ea80f90693) (w 0x17f4475892f13e6 0x176c46e85dd1162 0x16ec13641898382 0x29de1a4842884db))))))) (q (q (q (q (q (q (w 0xad43fc81691119 0x10a407c87d5018a 0x17f4475892f0b76 0x206c46e85dd1162) (w 0x27cc1a485db0312 0x17f447588b111ba 0x27408c40f98bb6 0xf1c09a81550272)) (q (w 0x1fe44468917068e 0x2374458816b02ea 0x574269418982be 0x177c1dd834709da) (w 0x57c136844101f2 0x17f447585dd125e 0x176c45888dd13e6 0x3e40c489011386))) (q (q (w 0x27cc2fe88eb125e 0x177c2f088b111ba 0xa2a0c4c5db0bba 0x22340b487f9018a) (w 0x17f447585bd0312 0x1f520c4c0f90bb6 0x16f407c8189127e 0x3e62ed85fd11d6)) (q (w 0x27cc2dd80c314ed 0x22c42fe88eb125e 0x6262ed88dd0bba 0x14a4484857312d1) (w 0x27cc461893b1036 0x17f447588b111ba 0x23744e1426d8bb6 0x176c2fe88eb1162)))) (q (q (q (w 0x134e15c82888693 0x230c52c888d0b7a 0x20e4214819f0156 0x15e41df89131212) (w 0x16ec1a4856d0ae6 0x17f4475892f13e6 0x3e446e85dd1162 0x9b42ed81890faa)) (q (w 0x626335806081f3 0x176c07c893b1035 0x9b632d868c81f3 0x29221a4c7550d0d) (w 0xbbc461833b1466 0xaac15e88571036 0xb6c31b890102d6 0x21cc07c8639111a))) (q (q (w 0x1fe43ea82890bc2 0x17f447580c50186 0x17ca32dc5bd0156 0x275c345466b8a96) (w 0x1a2e4ee87308d0f 0x138a20fc41f0a05 0x954039468d82d6 0x25ec2d5473184c2)) (q (w 0x1752497c5f3122f 0x1c142044969888a 0x14124ebc5f91387 0x27ce1ac89dd8a7a) (w 0x28b252cc35f09e9 0x32c3264a2d85ba 0x11dc2044a77819e 0x29ee39084e294f3))))) (q (q (q (q (w 0x29f614685bf084d 0x29fe21385bf051d 0x29e4540c7050be9 0xa7411889d29507) (w 0xf841c4429d853e 0x26ce15c89b293a7 0x13da513c75f144d 0x289628e8a2514ae)) (q (w 0x2a160788a330681 0xa3a4b8c2ab12e1 0x1bdc1cb4a8784ee 0x1bde15a8290872f) (w 0x1d72544c47f0be9 0x215a3aec3df13b6 0x2a2e47b89db8b9a 0x1432546c2bd0521))) (q (q (w 0x1d4c3304a8f8b26 0x1b8e3a986e28cc3 0x19163ab86450005 0x842548c1ef032d) (w 0x14ec0fc4a9383de 0x324258843a952b 0x2a663c28072952f 0x12a254dc5930c39)) (q (w 0x143a254c4af073a 0xf7c2d544af8b26 0x15542a88904953b 0x12b61cf84ac953f) (w 0x2a86191832500e5 0x4c2551c3590a01 0x12d44334131809e 0xb42552c86910e6)))) (q (q (q (w 0xb32553c45f08c2 0x19ba166c2d30b7a 0x16042d442d38e7e 0x1cfe2cb861e8cdf) (w 0xcb603380650659 0x1a5a554c56b0a01 0x1a5e03086690eae 0x2a62555c1f3059d)) (q (w 0x270c2fa4a9990c6 0x9c01482a2955b 0x117c22d8620955f 0x2ace0f881969563) (w 0xb3a55ac5e9059d 0x95c0394ab783de 0x2344ea425784ca 0x1b263b586c884cb))) (q (q (w 0x84a4eac4b10c49 0x6ac0e74ab983e2 0x192632480029577 0x19fa55ec5e70c49) (w 0x182001c003142a 0x1a0634082d385a6 0x25b2275c4c509d5 0xf5c508496d804e)) (q (w 0x191e09486469423 0x2a5232dc5db0cb5 0x940214a15845e 0xdee1aa837a8087) (w 0x133a1bcc35506f1 0xf642cd44cf87ae 0xdc61a983708b37 0x1342200c3570801)))))) (q (q (q (q (q (w 0xa40dd43d787ae 0x13461ec85988377 0x6fa0dec0290379 0x9c06e41bf8052) (w 0x37e01380de81bb 0xfca1f8c3d307e1 0x9401f43d387a6 0x960128040807f)) (q (w 0x2af2020c35306dd 0x7c06a436f863a 0x35e00f80d681ab 0xfaa1f9c3cf0979) (w 0xf2c1f343eb8796 0xdde011837687cf 0xf201dc01d0075 0xd3c1b4403d803a))) (q (q (w 0x12ee1e784ba86d3 0x163a25ec3cf097d 0xd3c1b544bf87a2 0xfa61e583e886d7) (w 0x1632010c0210359 0x744ae41ad87a2 0x163e1ec89f08b1b 0x283218cc27d0631)) (q (w 0x1941a5459985ba 0x257600f8a768697 0x24ca4f8c52b14b5 0xf2c03e493385be) (w 0x6632b801880fb 0x18232bc66d00c1 0x19c403046698cd2 0x20633a808080c3)))) (q (q (q (w 0x262336c67b0131 0x19dc04c46718cf2 0x19d634f81908133 0x64233bc6a10321) (w 0x1c3c22c41918d3a 0x19e639c853088b3 0x262298c7370a61 0x1dac0c840998ed6)) (q (w 0x14c63b585308323 0x1d2a33dc74d0dd9 0x1d3433c469d8e9a 0x6639380188cf3) (w 0x19b2040c7270101 0x1c9c22c466d8e4e 0x19d63af867488b3 0x19c234fc7550dd5))) (q (q (w 0x1d5433b46718eaa 0x1a8636e86bc8cef 0x1c42357c6dd0d5d 0x1d5c35846bd8eae) (w 0x1b763ab873a8d63 0x1992334c7570cd1 0x1d6433e46658eb2 0x1b863ac86e08cfb)) (q (w 0x1bca324c7590c91 0x1d4c37246eb8eb2 0x1a8e3a986a28dcb 0x199a030c71900c1) (w 0x1b3c34d46678d9e 0x1b3636786cc8d37 0x3a1a9c353001d 0xd5c007439b8736))))) (q (q (q (q (w 0xe961d2800e86af 0x3a1aac355001d 0x1e2c00743a38746 0x1bb6449800e8d9f) (w 0x3a379c891001d 0x2014007470f904a 0x1c66458800e8e23 0x3a393c8a3001d)) (q (w 0x229400747378fc6 0x1cee44d800e8e73 0x3a3a5c877001d 0x1efc007474d9082) (w 0x1d56456800e8ea7 0x3a3abc89f001d 0x2c1d4400f9152 0x3600683a88017))) (q (q (w 0xdda1d4c78d0751 0xdea1a8c3cd06a2 0xf541bc437787aa 0xd56015835486f3) (w 0x1bb21bdc01b0d9d 0x1e4c1d446cf8f22 0x1bb63c786f28753 0x1c42379c77d0e1d)) (q (w 0x1ec438c470f8ef2 0x1c663d187268e23 0x1ce2393c7750e6d 0x1e6c39d47378f4a) (w 0x1cee3cb88968e73 0x1d323a5c7890e95 0x1dc43a9474d8f02 0x1d563d687548ea7)))) (q (q (q (w 0x3a3abc79f0ead 0x4fc03e400f8f52 0x1d66005874a80fb 0x15ac2af800d0e31) (w 0x1dae1a984288ebf 0xe8a3b8c00b0e75 0xa1416a4115822a 0x4562f583a3022a)) (q (w 0x4543bac28305a9 0xb3208ac4610bd6 0x98418680730216 0x179c188477d84aa) (w 0xc742f382ce8623 0xa0c1d1478984fa 0xc7416b478b850a 0x2ad400642d784fa))) (q (q (w 0x194438d478d83de 0x8fc2a089a08f1f 0x1e4e2cb850c8f23 0xf844708a0f09dd) (w 0x11404083db07c6 0x1e8e0ee82c88f2f 0x3c43cb80b112b9 0x231444a803901e6)) (q (w 0x6940cc81c88f2f 0x22d401c87970393 0x1b241a486a90f46 0x90436886d50db2) (w 0xb7c1778a5d02d2 0x1e5c4d9887e8f2f 0x20ac3f5880d0f8e 0x1ea60cf81d28f2f)))))))) (q (q (q (q (q (q (q (w 0x2023dfc6370ba1 0x2572040c04507c2 0x3c405880810392 0x22d447080391492) (w 0x1aa446f87a3088a 0x1b642e686c90692 0x5a412086d10daa 0x231444a82ef14ba)) (q (w 0xae453647e385be 0x1e5c3f1887f100b 0x23a442487eb1056 0x1e5e43287c7101a) (w 0x1f423f1c6350ba1 0x1f8c0b784e307be 0x1c943df87cb08f2 0x90417783390db2))) (q (q (w 0x20963db87bb0f82 0x6940cc81e10ce9 0x209c42f87a312ba 0xe4019888f1166) (w 0xd2407680f3005e 0x1b4436986d50d92 0x28cc07946758676 0x217c12080390682)) (q (w 0x19d633a82ef103e 0x1f4a420c0b302d2 0x2572412c841104a 0x78416448778f46) (w 0x3cc018803510ee 0x1b54364834901da 0x297405981690da2 0x200c40387b505de)))) (q (q (q (w 0x20943fd87ff1012 0xb6c172881e8063 0x102018c031104b 0x21de28184ff077e) (w 0x14ac0e9819f0fe2 0x1b5435487e30fea 0xb6417780390672 0x1f5c3f287f70482)) (q (w 0xc43ec87dd0f66 0x1f6416c87dc8063 0x9242d54825904a 0x224e0cf8a4e9123) (w 0x3cc44bc0391085 0xd0436a83490166 0x1f6c44dc24102d2 0xc440e87fd0f72))) (q (q (w 0xd42018c797104a 0x220a339c3cd0ce6 0x6640e7489f8572 0xae444441cf834a) (w 0x16ac35487489147 0x22a612285aa914b 0x22b61ef834914f5 0x22c623c816b1492)) (q (w 0x18d443c88831112 0x283605986390c6e 0x22c44884a4f8ba2 0x1754320863f11fe) (w 0x293c460888b0572 0xae42ea48b18166 0x1f7c4d987f6949f 0x171c07c48b19162))))) (q (q (q (q (w 0x13da53bc60514b7 0x6944ae4a7b833e 0x1f4c4d987bc952b 0x20044d98818957b) (w 0x1e5c0188abd1162 0x138423684bc8063 0x192c1f0871509c6 0x171c0e480cf12ba)) (q (w 0x3c40e4c0af016a 0x11143f781750cea 0x1c942e687a30fda 0x1b6436483490d52) (w 0xe419c86d10daa 0x1f9c3f087e505de 0x209442087dd0ee6 0x256444046758482))) (q (q (w 0x227e44f85d28e2b 0xc0649983010f45 0x138c022837f039e 0x19543908123081e) (w 0xd2436486911256 0x292434186850d12 0x21d443d88790072 0x5ac23c80b30f0e)) (q (w 0x1c54222889f12b2 0x1e1e2fe86048e2b 0xc0238ac5cd0e29 0x195409181cf008a) (w 0x1a1434486c90d22 0x11e40b58a490d06 0x244429580390166 0x222c320863f11fe)))) (q (q (q (w 0x23043d588ab11ae 0x21c2180c715141a 0x1f7a38ac859100a 0x1c541808875900a) (w 0x1c5418087f6913f 0x21d43fb4301913e 0xc0638a830105be 0xc0238ac1a71529)) (q (w 0x2a6a33ac7970cea 0x1f442e387d50bfa 0x138c26e83df0962 0x21d63e7847902de) (w 0x111444fc5cd0f91 0x1c943e088750f96 0x90419c85cb0db2 0x1f5243ac2ef05be))) (q (q (w 0x21d4458c6270b8e 0x21d440287bc90eb 0x19d43e987bb0f66 0x226a33ac0310f2e) (w 0x201441e487585be 0x20ec3ed88751137 0x1e5c33a88550f72 0x1f6441288408ceb)) (q (w 0x210440288209083 0x19d441b87b7103a 0xe0420746758f2e 0x201c408847909c6) (w 0x1734079880f088a 0x1b6449583490e4a 0x5a452e86d30daa 0x21063da80b305de)))))) (q (q (q (q (q (w 0x206442088051001 0x19d43ff87fd0fae 0x1dc2018c7970062 0x177c2bc8675801a) (w 0x1dc630286090bba 0xdcc3cbc0391461 0x21d62e388ea9083 0x1c9a4d9c4790811)) (q (w 0x1f92506c00d0016 0x2c42e48419082 0x177c2bc8a31801a 0x2a5630286090bba) (w 0x2a6e006800b0ea5 0x18242ee85df0af2 0xa2255ec8b10c0a 0x268c42e8abf84f6))) (q (q (w 0xd2452388c09583 0x22b45334ac38daa 0xc2456c16b08f2 0x90451d40318526) (w 0x2b1613c85c09477 0x20d40ba824d067d 0x138a563ca3b105e 0x2b2e1c58ac9880a)) (q (w 0xe429583df148e 0x1a7c392885f159b 0xcfc36a86d90692 0x172c28987a4959f) (w 0x1bca568c0290056 0x230a569c00b001a 0x244c0ba8ad5959a 0x2b3256bc8eb1202)))) (q (q (q (w 0x171c56b4ad982ea 0x1b641a4869f0e4a 0x189c31a8ac70daa 0x2b1e1778a770c6e) (w 0x29da56bc6350ba5 0x217a458cac71162 0x55c276886913e2 0x67c05580bb0232)) (q (w 0x21bc4358139026a 0x15b42b983bb078e 0x18242ee85df1462 0x5d456749f18c0a) (w 0x18dc31a886910de 0x281a4f8c24113e2 0x27c417d88730bfa 0x22c440f88650f76))) (q (q (w 0x4d405d81189163 0x1c41d080550272 0xc4458839900d2 0x1a7c3928acc8063) (w 0x1a7c3928ad480d3 0xcfc36a86d90692 0x244c038c175049a 0x171c47589010733)) (q (w 0x18d4313863705de 0x9ec05d828a8743 0x29da4f8c7571163 0x1f1455e43a18742) (w 0x93456743a18742 0x21cc437817505f6 0x18dc313863510d2 0x218c43287bb152a))))) (q (q (q (q (w 0x2302018c0310742 0xd2434f8725159a 0x93419f86d50db2 0x29de48883a182ea) (w 0x2454317862d11fe 0x2af617787d30b8e 0x2ec563c9a30ea9 0x2cc5618a5c959f)) (q (w 0x1742561c7f702d2 0x173447a4ad5957a 0xd7c281890695b7 0x14ac3964add86b2) (w 0x16c256fc039049a 0x14c1f885b7041e 0x14a41c343f1809e 0x254c547890706e6))) (q (q (w 0x2ac52386890cf6 0x24442c983f10272 0x171c48a8add15be 0x230447f803902ea) (w 0x172c47a890d088a 0xbbc3e98ad50b9a 0x23a456188e9157a 0x244255ec2ef0fa6)) (q (w 0x171c56689150c5a 0xd2447481751182 0x1b6439286d50d3e 0x2452561c2ef1476) (w 0x23fc3178ad58b8e 0x15345294ac39586 0x1f4c56185d095bb 0x3c40e480f29587)))) (q (q (q (w 0x230447f803902ea 0x1eac4748ac3088a 0xd2412088d71156 0x1b6439286d50d52) (w 0x23d436482d90f46 0xbbc51d86d10b9a 0x21c455e88370fa6 0x218c54a40318062)) (q (w 0x1e8e2e688668393 0x189c54ac5c71119 0x343ac4abd8c72 0x15e42b2875990fa) (w 0x2b0e295887890fb 0x1814570c5bd051d 0x2af42e3878695c7 0x11142e84abd90fe))) (q (q (w 0x2af2573c88115cb 0x189c4464abd900a 0x2c38c4ae98c72 0x20d42b68ad295d7) (w 0x231c3b84aed9052 0x90c022820a8ee3 0x2660658098808b 0x170255ec0311579)) (q (w 0x14ac0e94aef87f6 0x5cc0794af18072 0x12e44d04af38066 0x15bc3044af58966) (w 0x222c3188ad495ef 0xc04567813895f3 0xc541308085106e 0x1eb446c834d068e))))))) (q (q (q (q (q (q (w 0xae42e389150baa 0x1a7c3a440859116 0x1f4c57c80848603 0xc60188abd11d2) (w 0x14341ac83730705 0x16a429e858109fa 0x21633d869d0b56 0x1f2255ec2ab12e5)) (q (w 0x2af43dc4acf8b8a 0x14f42c085a295f3 0x15341ef89ce95f7 0x8cc2cd49cf848a) (w 0x212a57ec50d0a26 0x2b344214aff8b8a 0x1b641a4869f0e4a 0x5d417a833f0daa))) (q (q (w 0x189c31b884d10ae 0xd2456c4b01849a 0x1b6439286d50d3e 0x2c0e00480c695b3) (w 0x2c02582c2ab0bad 0x26ca580caf9157a 0x1c943a749b38166 0x27364e685a2960f)) (q (w 0x2c04584cabd1079 0x1a2580c6390062 0x1d443a4874f04da 0x103a034c3df0b52) (w 0x24ac4d94b0b9256 0x2af441d4b0d8da6 0x2c060188b01161f 0x2c04588cabd10a5)))) (q (q (q (w 0xcfa580c0310c6a 0x2c4e126817515b2 0x211c006800b0e99 0x272c5298842962b) (w 0x213c51d819f0da6 0x2c542bc8573103a 0x17742ef80f905ea 0x28ee30486050a7a)) (q (w 0x2c5e0ba81690fdd 0x56458cc09b01bd 0x3ba58dc29b053e 0xa3414f80ab0192) (w 0x2c7613a81d10346 0x20ea51dc9351475 0x28ee51d8b1f926a 0xc451d89351135))) (q (q (w 0x177c58a489b9602 0x1824302855d0ada 0x24ac5264a3b90a6 0x24d451d4b218d0a) (w 0x11e45908a669477 0x226c51d4b238166 0x3ba44dc0311602 0x3a51dc01f003a)) (q (w 0x174a580c00b001a 0x14ac58e42ad855a 0xd2435488b50072 0xbd4126833f0daa) (w 0x238447588e702ea 0x18dc313863510fe 0xaac2e982ab0c72 0x2972592c7c710ca))))) (q (q (q (q (w 0x2c944244b2785ea 0x181a44dc0311136 0x9c2592c5dd0ac2 0xa22037c06f00ca) (w 0x14ac54e4b29854a 0x32417689709657 0x5d456c8340965b 0x2af442a4ad9849a)) (q (w 0xc6018889b165f 0x226e006800b0e1d 0x1c3a598c5c31029 0x9ec1474b3384f6) (w 0x2cde2e3881a966b 0x202c44d4b398c4e 0x226e2e387fc9017 0x2af43fe8b390f0e))) (q (q (w 0xc6018880d1032 0x3b2001c00301ad 0xce259cc163028e 0x102a59dc23d05e2) (w 0x9d45944b3d869e 0x10241d9840a9653 0xf7423a84d88767 0x2d061ab85c0967f)) (q (w 0x103a5a1c5751209 0x16a21d7c3af075a 0x23f25a2c3cb07a2 0x24025a3c62b0c52) (w 0x2d1e5a389130c76 0x2d2613a82a50515 0x2d2e4d48b350e21 0x2d3600f801d01e1)))) (q (q (q (w 0x192c0c485870de9 0x2ec3a94b4f8c92 0x72c00981d096a3 0x2d5651c800c96a7) (w 0x2d5e16d816f0675 0x1f142ee85df1535 0x860c680208f8b 0x2a6e019817101e5)) (q (w 0x20820cdc19b09ed 0x18725acc245049a 0x2d7626e8b5b8962 0x2d7e41a85671061) (w 0x2baa5a1c56f1685 0x2414467856d001a 0x235646a8b00919f 0x2352575c5670ae6))) (q (q (w 0x2222580c56f0af2 0x233a5b0c7590ada 0x177c3ac48cf95d6 0x159c3004b638bba) (w 0x19d646386748c03 0x2364006800b0ea9 0x236653983e6918f 0x742539c0af0815)) (q (w 0x74a0c6c1d3031a 0x14125b2c02f0342 0x5c432b4b678082 0x6640d281ca96d3) (w 0x28f60178a3c96d7 0x1fea5b5cb6b0c96 0x2c3419d4b6d8492 0x22843d089a0961b)))))) (q (q (q (q (q (w 0x2cf44d047a1919a 0xf3c26c48a19476 0xe41c448cd8796 0x1fbc05d87569477) (w 0x59406780f096df 0x92c0b8834082cb 0x1e9c45389a096e3 0x1ebc45789a096e7)) (q (w 0x2dde495840896eb 0x2de613d82790e21 0x217613d827910b9 0xd0248dc92b1235) (w 0x2df61208b7b82ea 0x26825bfc29503a1 0x18723f0c7730fc2 0x257a5c0c5910bc6))) (q (q (w 0x2ec39d4b8385c6 0x4f40a384dc970b 0xd341308314828f 0x1e8c41d4b87868e) (w 0x2e2e1ac85029713 0x2e363f980bb0e6d 0x101a5c7c2411441 0x17ca5c8c7610636)) (q (w 0xc6c2074b938d7e 0x270c5c14b958ec2 0x17d24e1c0b30906 0x9ec2e04b97928a) (w 0x93451043ff87fe 0x17d25ccc2dd1443 0xb740ba824d131e 0x252e23b894a9737)))) (q (q (q (w 0x17c41c5869f0ec1 0x174a5cec47707be 0xd7c5ce4b9f8c62 0x2e762a585270072) (w 0x27ba5d0c4771735 0x4825d1c3df02d6 0x27ba0b0c10302c2 0x2e8a0b9c3e502e6)) (q (w 0x25aa4f7cb831306 0xc041c4496b849a 0x2d161e583cd168a 0x2e5623b8b950be1) (w 0x1bca5d1c0bb051d 0x13aa5d2c7d91162 0x17d25d3c62f088a 0x291a5d4c4711722))) (q (q (w 0x13d25d5c0b302d2 0x3ba5d6c35f0a52 0x6ea5d7c40b0e06 0x2ec6289850d0466) (w 0xd325d9c55514f5 0xc6c48c426384c6 0x2ed623b85f50ec2 0x3cc5dbc0ab133d)) (q (w 0x2e662a58b989773 0x155449887630be5 0xf7c4e84bbb9766 0x2ef61a4872093a3) (w 0x2efe2f9897b0b45 0x2b025e0c2b9170d 0x263c2fd4bc38572 0x2f1e2628964978b))))) (q (q (q (q (w 0x33606880cd0c99 0x34613a82a9053d 0x13ba326c54714f5 0x1b9437a44ef87da) (w 0x12c33281889793 0x50e09081230286 0x7e25e5c63d0ba1 0x43c16841f98326)) (q (w 0xa0c55b4bcd850a 0x2f3e5e68755156f 0x26da0fcc22b03f1 0x110c4b2422b857a) (w 0x2f4e4a385f297a3 0x16ac5eac69d0dad 0xb745604bd7867a 0x2f6624e8a309583))) (q (q (w 0xd025edc0f90c01 0x21741464a6b94d6 0x9ec13c835290bb 0x2f7e49481d097bb) (w 0x28c24bec97d09fd 0x2f8643185610ae6 0xdc621283bd06e1 0x1c8a5f1c24d15e1)) (q (w 0x189c2ea4be58cf6 0x138c58385aa97cf 0x74c4b180f0960f 0x18125f4c5290072) (w 0xcda5f5c4930c6e 0xafc5224bed8daa 0x2fbe313861e948b 0x3b25f8c87710d5)))) (q (q (q (w 0x176c2e04bf382d6 0x218c2458bd897eb 0x2fde1fa85c097b3 0x24d25fcc63715c9) (w 0x183c2704bfb8c4e 0x1b5439085a9067e 0x3cc34483490d3a 0x93401c83df0a56)) (q (w 0x17745ec4bfd82ea 0x2f625ffc6030c12 0x7265ff81c90aca 0x11e41ef816f160d) (w 0x2f665ea85a2960f 0x3b2600c4490ba9 0x1c0e0b484090e06 0x2194601c4490ba1))) (q (q (w 0x301e3578af0980b 0xaf43ff4c098e6a 0x303649d87fe9817 0x2b8a607c40310ed) (w 0x2ac05987dd0936 0xaf43ff8039175e 0x217c22687bb0ba6 0x21ac1af86370ba2)) (q (w 0x2b9443380d3181e 0x174442f844d0f76 0x301431b8b1f0c6e 0x112c3dd4ae38c6e) (w 0x17743014b1f90ca 0x123c2518be11462 0x177c5f04c0590c6 0x301660286050c12))))))))) (q (q (q (q (q (q (q (q (w 0x17f2608c175067d 0x24d441d86030b8e 0x272c5d6886a9827 0x16ac3ee8747180a) (w 0x21a41ef852b160e 0x201442c824d15c6 0x2eb642f8c130a7a 0x1eec4a1c2bf1285)) (q (w 0x16ac3a886af17c6 0x149c0cf885f07be 0x1812602c81f049a 0x21ac5f085df0916) (w 0x7245ff853d180a 0x2b8c4348bad10ca 0x168a0e4c80510b2 0x14ac2d44bad8a9a))) (q (q (w 0x262c19f4bff87be 0x12c417684e1180b 0x3032609c61d0c3e 0x249c43741c98392) (w 0x296c3014c0d8392 0x187426587a294b7 0x21b42e388730b26 0x177c120819f144a)) (q (w 0x15b42b78a31103e 0x218c52d853d0aba 0x201442c81c910de 0x1ffc606886b1076) (w 0x7262e982bd0556 0x3ca512c3f50845 0x9b434f87251596 0x296e3a887490e9e)))) (q (q (q (w 0x1b5c1af808510d5 0x183c436833f0e5a 0xd452d85a90b12 0x2161ef8175049e) (w 0xd6c2718be50705 0x16143398af508ea 0x12e425a85890b16 0x8fc339460f87be)) (q (w 0x19ec34e83830b52 0xbf411f833e8e5b 0x2b2e27f886a94b7 0x1d242d0853d0a7e) (w 0x19cc57a83830d3e 0x1c8c271847514b6 0x12e425a872d0dae 0x216c3c1860f07be))) (q (q (w 0x5d404285c310c2 0x201442c84470f76 0x2a9442f844310ca 0x21bc31388730bae) (w 0x2b8c43481c90c6a 0x16864ee85a0810b 0xd641af850310d5 0x110c42f8865010a)) (q (w 0x175c5718627154a 0x168443540858392 0x219a2d0c35906be 0x2194221860f8b8a) (w 0xb442f838b0b42 0x8dc12687ff03b2 0x1a74390869f0b52 0x20ea2d0c4e10e46))))) (q (q (q (q (w 0x2c3a391c1b50b8e 0x1ffc126833f05f6 0x1624436850f0e46 0x1ca436d85a10b02) (w 0xf7c42f45a189c2 0x101a2d0c5a10e5b 0xd6c59f8b0f9302 0x111c307435b88ea)) (q (w 0x2142d081750f76 0x189c439886f10d2 0x2b8c40288590c6a 0x169a042c1c90bae) (w 0x1db42d0c69d0d7e 0xbf42c5823f0c22 0x10dc150476d90d6 0xbb417d83791076))) (q (q (w 0x1b6c391833f0a26 0x5dc12784e10e52 0x1e0c430876d0312 0x10dc289476d8f0a) (w 0x20ec0da82a1167f 0xe12150c2ed05f6 0x1a7c39280f31592 0xcfc36a86d90692)) (q (w 0x5d41ef824f006a 0x296c2d086d69593 0x2b2457a858b047e 0x1eec43281750542) (w 0x12d4223844306a2 0x1bac372876d154a 0x1e0c42d88610dea 0x21ac43483df10e6)))) (q (q (q (w 0x2f542d3423f90da 0xa843dd8175067e 0x9242e28867088e 0x161435f89e7103e) (w 0x21ac43687ff047e 0xf7c292851f0a56 0x189c439886f10d2 0x2b8c40288590c6a)) (q (w 0x217c04281c90bae 0x5d42368b1e847f 0x2a8a25ac4e109b2 0x11b4435840717c2) (w 0x110c42f88650a4a 0x1c7c2e2892b10ce 0x1144259872d096a 0x189c439886f10d2))) (q (q (w 0x2b8c40288590c6a 0x114604281c90bae 0x21bc434835b10bd 0xd6e0e48ae30c6a) (w 0x21b43ff87230a25 0x217c1bc851f0a56 0x1e141ad88650886 0x18d4313887310de)) (q (w 0xd6e04281c90bae 0x207c36d8249067d 0x138c4f387290542 0x11d4435886d0ffe) (w 0x5d4292851f0a56 0x110c3dd885f10ca 0xf741ad8aa5088e 0x189c439886f10d2)))))) (q (q (q (q (q (w 0x2b8c40288590c6a 0xa8604281c90bae 0x1b6c308859f067d 0xd6e38e87290ed2) (w 0x59c1ad872d09c1 0xa8411f82ff0972 0x2b8c434808508a2 0x18d4437880510b2)) (q (w 0x2160e4862710e6 0x8fe33486630091 0xa8657e856109fd 0x21ca1adc98b09c1) (w 0xaac04244518c1e 0x56c04d80dc896b 0x109a2cfc43d0872 0xd645fe83f50156))) (q (q (w 0x1eec5898adf10ca 0xbec15e82bf0ffe 0x217c22884b51076 0x21bc43980850b9e) (w 0x21640e486350c4e 0x2165718869100a 0x1020e4c3df09c1 0x10628184ff0ae6)) (q (w 0x13d2228c2e70671 0x30c53e44b586b2 0x14f42a58aca8b43 0x1c7631885d08c1f) (w 0x136230cc6190875 0x175a391c5f11306 0x260c2fd472d889a 0x260e5cb871e8edb)))) (q (q (q (w 0x296e2a58525125d 0x175a53ecb770e3d 0x183426e4aa38886 0x252c2fa87650e4a) (w 0x8d41944aa588ee 0x26c4cf4ac98c2e 0xf7c28f8a0a9597 0xcec51980f09417)) (q (w 0x26164c285f495c7 0x2682541c4771505 0x17ca2c2c58b0b0a 0x1724436458b8a82) (w 0xbf417f89a095eb 0xbfe2248b0485fb 0x17ea58fc2b10ba5 0x173441d4917922e))) (q (q (w 0x25dc4334b77957a 0x101a5f0c7bb16ee 0xafc5f04c0d9256 0xb142e94be18f76) (w 0x305e2e38872982b 0x24ea522c62f1489 0x18b42e94c198c5a 0x307616289769837)) (q (w 0x307e55e85cb1075 0x9b43578b7f01e1 0xf7c2d5875116ff 0x3086126803902ea) (w 0x308e2d583010715 0x309605780b50c91 0xa540c48c2781de 0x2dfc0e8818d02e2))))) (q (q (q (q (w 0xbe417b826d0d5e 0x115424181089853 0x2fc2084c0990812 0x2f8c08486490342) (w 0x3bc34186890caa 0x21c40d28295184a 0x1c2c17c8403010a 0x20ec5f080391852)) (q (w 0x218442d8783157a 0xd8420541098d1e 0x17421b0cbe1016a 0x115622284098c5e) (w 0x1a26433865590d2 0x3bc52380d302ea 0x2f8401c8abd1076 0x219c56686548d1f))) (q (q (w 0x2af441d80d301c6 0x1734344465597c2 0x1a3c32a80f102ea 0x4240e886ad146a) (w 0x1ca437782fb10e6 0x20ec5f080391852 0x218442d8783157a 0x188c26288668213)) (q (w 0x160425f83750c5e 0x16a41c488690a82 0x6241f181730b56 0x1ca43a881090e7a) (w 0xbe44398c290dde 0x218417682f705f6 0x214438878310b6 0x2f8401c8abd1076)))) (q (q (q (w 0x174422287a28213 0x5ce55e883b0c5e 0x4245898869182e 0x4265f08abd1076) (w 0x109c1a480ab01e5 0x2b7c60883590daa 0x1744317886902ea 0x219c43983f50886)) (q (w 0x2af441d85cd0b8e 0x4244328be10072 0x21a43078c2087c7 0x21c42e8862f0c1f) (w 0xbec4398be1010a 0x195655e883b07c6 0xf8c32a84490c1d 0x214438810910ca))) (q (q (w 0x4265f08abd1076 0x305a1f1c0c51329 0x183e22185d10c5a 0x2b9232acabd1076) (w 0xf8438a46898c7a 0xd8407881d109c6 0x24ac1a486a90e4a 0x304436986d50db2)) (q (w 0x1a24434817508ee 0x216c430865510ca 0x2af441d808510e2 0x4244378be10072) (w 0xd8655e883b0f46 0xf861c38373151d 0xe460f835f10da 0x20ec17d887317c2))))))) (q (q (q (q (q (q (w 0x30a43778bf1157a 0x1e0c42d886110ca 0x2f84084886f0072 0x1a3e55e883b06c2) (w 0x219c1bc8a8f15e9 0x18b42e8868f0886 0x21bc1b082fb10e6 0x2af441d87850212)) (q (w 0xd8655e8b888213 0x424295886f0caa 0x424294886b10ee 0x219423b891a8213) (w 0x19ca32ac08510e2 0x1ba40788387019e 0x21a40ba86550d0a 0x21ac294835f0d12))) (q (q (w 0x20ec3c1850712a6 0x21942158039157a 0x172c43640cf97c2 0x8f455e883b019e) (w 0x207c126886f0496 0xf5a067c1090482 0x167c0ad842508b6 0xfd42218bd112fe)) (q (w 0x20ec30780ce8cab 0x424126886f157a 0x42611881ba819f 0x2af441d80cf0f45) (w 0x183e23b84dc819f 0x33c42f468f82ea 0x3740ac8620819f 0x10e421f85bb07fa)))) (q (q (q (w 0xae45114715898a 0x1e0e15c8b9e8e7b 0x2f0c42c478590b2 0x56c06e40cf819e) (w 0x1e8e5de80f082b7 0x1e4242dc0cf1815 0x2a8c1b047918a9e 0xb042e9436190b6)) (q (w 0x217e1b0886490b7 0x1a14430c92b14f1 0x246e22285d690d7 0x21c4430899590d2) (w 0x33c3ff82bd010a 0x3cc0ba8994959b 0x2f0c42c8acd0d0a 0x219c06787ff057a))) (q (q (w 0x217e5f0885f16ee 0x21724cac2bd1235 0x1ffc15e885f0156 0xaf4560485d819e) (w 0x2b361608b9e90bf 0x251457ac4770be9 0x2e26221891c96ef 0x21a25e1c62f1805)) (q (w 0x2f465f08b7b02e6 0x21a41b08af510c9 0x2f44369894502e6 0x17ca0b9c08510e2) (w 0x110c21243618a92 0xaf40ec486987ea 0x217411b802d0ffe 0x21cc3c280cf02e6))))) (q (q (q (q (w 0x217c566885882e7 0x214438887302e6 0x20ec2e380cf0ffe 0x4342344085957a) (w 0x18740ae861e819f 0x15b4303410d8b26 0xabc4f241738946 0x191436f836883b3)) (q (w 0x47408f84e2855f 0x47e23985f4823b 0x11a623784b309b9 0xb2a239c5450be5) (w 0xadc4de478585be 0xf1c53447ff84f6 0x26f62f28aee90bb 0x8b61168231032d))) (q (q (w 0x27962f085eb118d 0x13624bec97d15f9 0x1fa45064a69961e 0x283613b82d08fd3) (w 0x6d413a8acb053d 0x267407b81d89597 0x9d414f80270bae 0xa7c5658b3f036a)) (q (w 0x3de2eb81b504ea 0xa7c0528a190b35 0xa0414d82350c2e 0x76623f8984814b) (w 0x22e0ea808b03ad 0x3fa30bc27f06a9 0x17943104025804a 0x54c06f40ff8986)))) (q (q (q (w 0x28660ba8a4681bf 0x4842fb81070f21 0x1a1c0754107849e 0x17de13d874a81d7) (w 0x1e46441863f11f9 0x244a565c0ab1505 0x1372566c6310c7e 0x146427b4a7d94fa)) (q (w 0x2bbe2ca861e8a33 0x174a587c54b0f99 0x2fc1a94b3f8c4e 0x3a5e8c4250846) (w 0x23a25f0c74b0c7e 0x22225f8c87f0c72 0x2222605c63d0c82 0x305e566888d0c5a))) (q (q (w 0x307e44486351115 0x307c31f86391221 0x221c1248832983f 0x21fc124882a9843) (w 0x20dc31388389853 0x924574888a9857 0x189c4894c2d9856 0xb9c4ef4c2f9222)) (q (w 0x30ce23586049863 0xa2461ac2790e99 0x1f6c61cc8b1186f 0x30f62f08a0c9877) (w 0x30fe38c80bb0fe1 0x310605984831559 0x275e059848313ad 0x1ce2621c5810b4d)))))) (q (q (q (q (q (w 0x2b02622c8b11346 0x11e453e4c47936e 0x25ec2f84a7d82de 0x2b260ac8ac89893) (w 0x6d4287829b053e 0x28e05180de9897 0xa7a06fc5510be5 0x9fc51f4c4d836a)) (q (w 0x6cc191829a947f 0x754045826e8367 0xb5e05182d684df 0x5ac23f876d09c5) (w 0x1db613d8c348647 0xa7a61ac2e30fbd 0x109a14fc0270052 0x1a2c2fd437186e2))) (q (q (w 0x296227ac4f50d17 0xc8a345c4770d16 0xf7c5eb432387be 0x10042e04bd782ea) (w 0x13442998602989f 0x176c310861d046a 0x136e39084da98a3 0x314e2f3831d0c3d)) (q (w 0x248201fc03f03ad 0x2a320ebc35d06c6 0x43c09b4c55818a 0xfe045803e98af) (w 0x17ea045c2e903b1 0x2cc52841d9928a 0x26ee0b584791376 0x26721bcc02b06f1)))) (q (q (q (w 0x1584301499d853e 0x316e4a285f098b3 0x317645889a30e21 0x17144774c5f857a) (w 0x34005871098c3 0x124400648dd91ba 0x34c5f94c63890a 0x31962b2860297e7)) (q (w 0x266a633c1f305a9 0x3034374499b8156 0x303605c87108dd3 0x1c0a634c6351391) (w 0x43c38847038906 0xac1bb4c6b8266 0x27962f489e486ef 0x2b4a431c8631461))) (q (q (w 0x2d0c5af48299052 0x2b4e2b08aea9463 0x2d42575c5651601 0x3145c24b018182) (w 0x1e4660587909687 0x19ca576caeb15d9 0x9ec5d140238046 0x3de15880f68ce7)) (q (w 0x2ae25a8c51b14b1 0xb8c5444ab98ac6 0xa7614f829c96bf 0x1d7a3c6c2830f19) (w 0x5b4040475f8ae2 0x5b60e080308103 0x2dca3f0c7e70fc1 0x236c5ba4b7391a6))))) (q (q (q (q (w 0x2e163188bc096eb 0x332157c34f055d 0xf442c240cd803e 0x1a2e28d868a8b0b) (w 0x273a0ebc34f03ad 0xf445a749cf8a56 0x1a62958068969f 0x9ca083c2db020d)) (q (w 0x218a135c26b00ce 0x9ce2f385e30bca 0x273a04cc0af0131 0x2cc3814863833e) (w 0x1db613a876c8e07 0x273e2b8855f118d 0x2e8e38589230815 0x2f061fa859f06e1))) (q (q (w 0x1ea249bc93703a1 0xa0c54847a98a52 0x172c547890c9523 0x18842f380849817) (w 0x2152636c2ed05de 0x31c647a8c6f8b9a 0x24d2639ca5714a5 0x2ac5434c758c5e)) (q (w 0x2b9463a8c7098ef 0x22c45634c798c5e 0x2fb63548bec98f7 0x22b43fb82ab18f5) (w 0x179c4ea81c898fb 0x2dfc48a80850e52 0x31f442a82fb05de 0x2c4c03482ed0b02)))) (q (q (q (w 0x14ac126803902ea 0x21dc48349d59222 0x215463c8ad498fb 0x275646089d511fe) (w 0x231a34bc69702f1 0x17b256ac5690ab6 0x31e65a083a50746 0x31fe48482fb109d)) (q (w 0xa2a640c27712b5 0x15743014c8384f2 0x123c2ae8b14990b 0x321e302860302e6) (w 0xb4255ac5371569 0x29e2644c5eb0226 0x322e2f887610636 0x213a3bac5e90ee9))) (q (q (w 0x11dc2074c8d89fe 0x32462b68b14991f 0x85a021c0430125 0xeec2d94c93824e) (w 0xd7c43145b78b6e 0x1e1e24d878690c7 0x2c524e6c5891399 0x178459286070ae6)) (q (w 0x2aae13b8aaa992b 0x44c2f5878b13f1 0x27e62ef86068f17 0x15264bc2770515) (w 0x15609981370106 0x21324e9c03713a5 0x220a64cc8570c5e 0x1e7264dc88d0c5e)))))))) (q (q (q (q (q (q (q (w 0x20e264ec7af0c5e 0xf0c3024c9f8c5e 0x189c2ed8ca18c06 0x329622383789947) (w 0x22fa653c54b09f5 0x22ea654c9050a52 0x32a665485270a56 0x8b4108877d0655)) (q (w 0x32ae0f78283000e 0x32656c5770019 0xcaa657c5790aca 0x17a40aa8319045a) (w 0x3418689ff0eea 0x1e2c1418053009e 0x32b218cc1ef000e 0x14944094cad8ac6))) (q (q (w 0x23f2658c59d1952 0x296a659c811049a 0x32b410a4a5b87be 0x2cc6598881a996b) (w 0x1c549825d04a5 0x9760d88a9084a7 0x1e2c02983190f19 0xa0c4ad4319800e)) (q (w 0x32de3be82109523 0x32e600381ef0632 0x32ee0f783190429 0x32f610a8caf139d) (w 0x204a159c2b3145d 0x22ec47188f91626 0x8a42cd4a2f8f9a 0x3044ea87d28453)))) (q (q (q (w 0x222c4748abd150e 0x32fe1e1813493ab 0xb3416a826513ca 0x275440c82530216) (w 0x32ec65782830efa 0x1e2c0f783191522 0x7bc18c8211000e 0x7bc003878b197a)) (q (w 0x6e40cb49d58632 0x17ca4f2c28303de 0x8dc5154cbd928a 0x2e9c5174a2b8422) (w 0x170415f86470802 0x245158c47150e 0x241410a853d04ba 0x179c16782ed05aa))) (q (q (w 0x1c3c5828303de 0x28ac2e389089457 0x8940378271011a 0x84410a81970ebe) (w 0x32d41418009109e 0x1c3c581ef0632 0x32e412e89d51522 0x1abc0e8475f93ca)) (q (w 0x230c1af80391746 0x149c2e380c10faa 0x3ba43ac875049a 0x258e01c81d112c6) (w 0x1a9a515c6db1821 0xd7c517c1d11402 0x330e4218cc18072 0x21d442480c10f72))))) (q (q (q (q (w 0x65c09c81a30156 0x8441268527011a 0x194195878d0786 0x279465c828300ce) (w 0x7bc18c8a910ebe 0x9c2032c0070f16 0x19e1088197044a 0xc640f7828300ca)) (q (w 0x2132032ccb904ba 0x2e9c3dc8843173a 0x2a1c20082bf0c8e 0xb5400485c1186e) (w 0x7bc2f382cf0642 0x84404688490506 0x2a444ea875f13ca 0xb3c4ff878b0632))) (q (q (w 0x1c14181ef0bce 0xec06582988657 0x7437e86610c96 0x198434c817890eb) (w 0x264338803b027a 0xec07282988ce3 0x1d2433886450cba 0x21d41f385ab0e8a)) (q (w 0x7436d86c7067e 0xec065866c81cb 0x21d4330864b0d8a 0x1d442d583e70dfa) (w 0x329a065c01d01ca 0x39629381a106ce 0x1bfc04c869b02f1 0x7c09e83e7169e)))) (q (q (q (w 0x1d2414c85ab0b46 0x74435286a90d82 0x149c07280cb126e 0x11c4240854b049a) (w 0x21d41f340cb88ee 0x1d240e88b530b56 0x1cd439786c10d5e 0x93429380cb0e56)) (q (w 0x223c23b84810a96 0x84404681390156 0x1d40c5811b0346 0xe451740cb88d6) (w 0x17042008ba70f96 0x39605580090182 0x11dc065813906be 0x68c126852708d6))) (q (q (w 0x30444968a788197 0x93445a87c11172 0x3944e8840c827b 0x93429380cb06be) (w 0x32e05581a30a96 0x1f1c50c8a331821 0x2e9c09e80cb11c2 0x100405586470182)) (q (w 0x93400485c1150e 0xb5408083211522 0xcac108808d032e 0xc643af878b13aa) (w 0x7bc2f382cf13fe 0x19600380650506 0x342af878d05da 0x6fa065c0070f16)))))) (q (q (q (q (q (w 0x32c0cb822d157a 0x42c129878d0506 0x3418c81ef0eea 0x2cc2065c0070f16) (w 0x65c11681bf0f12 0x203a072c1ef0506 0x316c4ec413d8b9a 0x201c23b8cb107be)) (q (w 0x17042008ba71022 0x5e640680090c8e 0x32ac11b8265051e 0x32c07289e50422) (w 0x32d454889d50506 0x42c129878d0bd2 0x14f418c81ef0eea 0x32e003878b001a))) (q (q (w 0x22fc0ba8039126d 0x17042008ba711fa 0x191c06087d11952 0x2a440048cab051e) (w 0x32c40b82ed0bd2 0x8441328237196a 0x157c0cb81a30f1a 0x343ba810b04a6)) (q (w 0x7bc18c80070f16 0x2222065cabd0506 0x157c18c81ef196e 0x32c003878b001a) (w 0x22342e1888681cb 0x21e2116c7890372 0x10045d38883173a 0x2a1c2e087bd0c8e)))) (q (q (q (w 0x21fc1418009057e 0x22141168cab0512 0x17a465a8a9113aa 0x1dd408580cb01ca) (w 0x1e3418c821104ca 0x1c3c5800d032e 0x8443be828303de 0x39618c81ef000e)) (q (w 0x32c0728cb71001 0x343ba810b04a6 0xc640f780070f16 0x32e0f78319042a) (w 0x65c072c225037d 0x7bc18c82830422 0x2cc2116c1c1037f 0xb342f3810b04a6))) (q (q (w 0x8b40f78319156e 0x8540858cbe845b 0x2a4c13281bf04a6 0x1c0f78319045a) (w 0x14620dfcabd0196 0x1d7c442422d939a 0x1e2c0f78319196a 0x94e0df8cb9000e)) (q (w 0xd9c01780190d59 0x230a00cc1a116a6 0x13400c895d12c6 0x236c47581890cca) (w 0x179c3ea88af0f5e 0xbec17b82f9156e 0x46c293806505da 0x2a441d581fd0316))))) (q (q (q (q (w 0x1d40cb81a3046e 0x2a1c0558289057e 0x97465c857100ce 0x32ec0f782110506) (w 0xc6406581bf04a6 0x32a466088be8033 0x2a4400c88e70fa2 0x8dc003878b196a)) (q (w 0x32ec2b881970346 0xc6410880cb04a6 0xa0c14482bf03de 0x330a00cca870156) (w 0x212442987b90a4e 0x8dc54889e50032 0x32ec2b881970346 0x8440df80cb04a6))) (q (q (w 0xa2415f81ef0632 0x6654380ab0506 0x1ef42938cc110f1 0x2ac00c887f1112) (w 0x2a1c11b81a3057e 0x32e410881970512 0x7bc18c8a910506 0x32c1298cbb0ae2)) (q (w 0xa0c2f381788033 0x1bc0468135166e 0xf0c2b8881700ce 0x85454382370a7a) (w 0x279400c87fd0422 0x32c0df825d1972 0xc6465a8a9113aa 0xa0c003878b03de)))) (q (q (q (w 0x13615e89a28033 0xde2032c44506f1 0xf7c50440cb9546 0x126c30241798a4a) (w 0x123c00641a18c6e 0xf5428642538946 0x211a12ec8d107b2 0x2f4c50d4319957a)) (q (w 0x75615881d48657 0xd9e0b7847f1789 0x26821eac2a712e5 0xa9c4db43d9848e) (w 0x14661778b56881b 0xa22322c09d051d 0x2eea330c2750552 0x2f542d4466d85ce))) (q (q (w 0x101c38285f08ce3 0x21234cc35f0a96 0x172c12e469b936e 0x1784303425d8632) (w 0x154417385f28633 0x1b06174896a8d4b 0xade06082b70521 0x17ea363c24d0671)) (q (w 0x93c1a0454f8a9e 0x542c6470582ee 0x19c6338833e802b 0x261a395c2b10bad) (w 0x21a44744745858a 0x12743f4475f91ea 0x231a3bac4a10916 0x23a43fb849f091a))))))) (q (q (q (q (q (q (w 0x1b7636e86f88efb 0x26142fa860d1299 0x20dc2b589108f13 0x295c5f1478b9462) (w 0x211e2c08bd88f1b 0x21d62a6852714f5 0x25fa468c52709ed 0x2a5c0e4492d86e6)) (q (w 0xea45a0493781da 0x258e12e8aa70016 0x25fe3ed85cd0fd9 0x2736247856511b9) (w 0x20f44e8c5cd1101 0x276623b869893ab 0x20744f2c5cd1059 0x247e12e891e9413))) (q (q (w 0xc32039c25d00e5 0x9744f4430d84ba 0x96612e825893d3 0x95a14ec25d0539) (w 0x97418a425784ba 0x27fe12e89fe862b 0x99250dc25d1541 0x974006426584ba)) (q (w 0x1cc612e8730801b 0x2d52005c25d0015 0x9745c24a2f84ba 0x295e12e8b869463) (w 0x318a53dc25d1969 0x9746564a9184ba 0x2a8612e8cae9527 0x620dfc25d037d)))) (q (q (q (w 0x974129401984ba 0x56e0ad843884a7 0x264a12ec0e70709 0x173442643858bb6) (w 0x112459bc8ed1663 0x17244254b4f8886 0x2d562e688f096a7 0x172c5a94b8590a2)) (q (w 0x5d41ad833a96a7 0x2e1e2e488ec86b7 0x14025cec5c911e5 0x147445e4bbb8836) (w 0x146c40a4c378a52 0x22da28dcc37100e 0x5ac26d4c378b9a 0x136e1ef87970d3e))) (q (q (w 0x316e44085c9110d 0x1d625c2cb531709 0x172c42a4c63893a 0x2dea655c90d194f) (w 0x8dc19b4cad8492 0x32d62e5884c995f 0x32de475862711d1 0x32e6313862f11fd)) (q (w 0x295665c8a551229 0xe2a65cc5c911ed 0x18c44804cbb86b2 0x32e44874cbf8c82) (w 0x330e0a280f09973 0x202a64dccbf1935 0x1882662c48f0aca 0x123c33a4cc785da))))) (q (q (q (q (w 0x1fe2664c6050aca 0x1faa665c9010936 0x264a666c8e10936 0x1734424499381f2) (w 0xac21e4ccf91be 0x11dc6454cd1804e 0x180631486009917 0x2d86444855d16c1)) (q (w 0x2442669c1b91339 0x27d266ac62b0c66 0x15dc28049f584fa 0x3439b450186da) (w 0x341a94cd78016 0x33661b683a90016 0x336e005800d0ead 0x3376005800d0e71))) (q (q (w 0x2a44005835512c9 0x185a248c4910882 0xff42e046178502 0x127424588dc9523) (w 0x338666c850299bf 0x185c2894ce38bca 0x9f41514617836a 0x127466d4ce5863a)) (q (w 0x33a6314860499cf 0x3364675c5e30b81 0x123c2518b1499db 0x33c60a486ca99df) (w 0x124228bc5970a2d 0x18ac30e4485890a 0x171447844918bb6 0x32e665c85c30b2f)))) (q (q (q (w 0x180c3fc89cd1071 0x22024e6c6051942 0x33d64468cf38b8a 0x1ee267bccd909f9) (w 0x33ee3ea8cf98b8e 0x2a2c67ec5c715fd 0x33fe24788dc9517 0x2234680c5c71079)) (q (w 0x170c2e388509a07 0x2ffe1268bfe9a0b 0x1f3a683c98b0681 0x2a3a3e4c7c90b92) (w 0x2442d94d0986f2 0x176c5f740918b62 0x342e09e87fc97df 0x3436417856519b5))) (q (q (w 0x33163eb8cc50ff5 0x343e005800d0e31 0x3446316862f11f9 0x1d4a44fc89f0f71) (w 0x132c30e4d138016 0x10cc2864d158bca 0x171447a4d178c3a 0x346e2e288ec9a33)) (q (w 0x347648985c511e5 0x245468fc5c710a9 0x348e2f38bcc9a43 0x141239fc5e30e7d) (w 0x11ac26e4d258ac6 0x178c2f2800c89bb 0x344e0068d129a4f 0x43c0544d29893a)))))) (q (q (q (q (q (w 0x34ae05f8b408153 0x1fb2696c6351269 0x22da697c7f90b8a 0x246694d318b8a) (w 0x23ac2e288de99a7 0x27de06289f69a67 0xce2552c1751549 0x17144074d358db6)) (q (w 0x16b62d684fe9a6f 0x180a045c16f0115 0xba45444d398bc2 0xa8c0c982ce9a77) (w 0x1e603c86969a7b 0x33fa34bc44b11bd 0xd5c3b54cff8aba 0x1dd63ba87ea8ed7))) (q (q (w 0x3f407d80890539 0x14745d9408981b2 0x3ee2c0861081b3 0x318a07ec4650801) (w 0xf7c45a429d8916 0x147643b88ee8803 0x20ea054c3fd0151 0x34e2308c2fb05ea)) (q (w 0x159440e483b8aea 0x159400586ec98c7 0x350613b896e9a7f 0xa426a1c24108a1) (w 0x325c5604d458182 0x341d483569a8f 0x352e4d187269a93 0xa226a6c8771109)))) (q (q (q (w 0x7226a7c277057e 0x339a602c24d180a 0x2a1c0424ce78916 0x354e13c87389aa3) (w 0x321a6aac9471511 0xafc1484c878c6a 0x175a6acc0c11aaf 0x319c0054d5b857e)) (q (w 0x1752633c285021e 0x26dc3084d5d857e 0x5560aa81169abf 0x35561748d550675) (w 0x14941af86e90705 0x9ec13c87188dd3 0x358e13c870e9ac3 0x359641b82dd103d))) (q (q (w 0xcea6aac16f1aa9 0x25ba6b3c16f05d2 0x31a4429496f8506 0xb3c0aa82d49ad3) (w 0x9342a5832a82ab 0x6c60d885129ad7 0x1534124817915b9 0x1b9e06086e682f3)) (q (w 0x35b6530898b0679 0x35be4d189bf0e75 0x1a0406a4d718576 0x15341ef889081ab) (w 0x3046a546818a4a 0x213a448c2910172 0x21dc4714d4b90ee 0x268c4df87569ae7))))) (q (q (q (q (w 0x9ec13c87569aeb 0x268c4df87109aef 0x35e26bdc2bb1af3 0x26244754d7d857e) (w 0x128c2bc86069aff 0x128c2478d129b03 0x11d41ee84e29b07 0x328455384a688eb)) (q (w 0xbc0794d858c0a 0xf661b083d8805f 0x181a6c3c5e10c09 0x185c6254d898ae6) (w 0x5b62ff816c9897 0xb3a2ffc2410f51 0x4411f4d8b84ee 0x35a66b4881c9b1b))) (q (q (w 0x214c67786350c11 0x298c19f4d8f8fb6 0x1c3a127c24f07ca 0x1f5c3fd80190176) (w 0x1c3e05d800e87cb 0x191c3ed815312e1 0x2adc3a641538252 0x2a1c04e8abd103a)) (q (w 0x1f6a531c5e1187a 0x210a6c8c853190e 0x32446c74d939626 0x364442985df0bba) (w 0x149c11688509923 0x1ff464a884f0a1e 0x64c29e858f0226 0x1d3418c87db009a)))) (q (q (q (w 0x2a1c04e8153157a 0xb3c61e859d0492 0x2af464882770bc2 0x8b61ef89ba82a7) (w 0x21322c7c4a31b11 0xaf44f849bb957a 0x9ec06349f1809a 0x363e00c8b009b13)) (q (w 0x1d526c8c0bb0ea9 0x1eda06dca3f01b6 0xb9c5608d471b1e 0xba560c2e90f66) (w 0x6461f402f816a 0x2e926cac7f11062 0x19cc3a64ba59346 0x36663ed80191b2f))) (q (q (w 0x67c63f4d9b903a 0x27420180c69b3b 0x298c64a8d9c9b3f 0xbb461e81130252) (w 0xa3c6cf8277051e 0xaac42a87fd187a 0x21413b89b7057a 0xbec17a82ed0c16)) (q (w 0x367663d87f6992b 0x94c55081f10429 0x1a126cfc12f091e 0x1c945304b0b9616) (w 0x368e5b78a869b43 0x2a44764da58032 0xcaa054c0c901a6 0x5c40c4432b8d7e)))))))))) (q (q (q (q (q (w 0x36a61af88f89b4f 0x17d26d5c63d1269 0x185c4ce4dad88e2 0x11140328515014a) (w 0x1baa28ac1b50e56 0xba44af46178902 0x36be1248bac92bf 0x257a6d8c94512bd)) (q (w 0xba44b58db3928e 0x2eac519896a9b6b 0x1a1e34380ec9b6f 0x1f6a6b1cd630511) (w 0x2e345434d979b2e 0x17a400541bf837e 0x122424c8b8d98ce 0xcc01c88d898cf))) (q (q (w 0xf961f28a8691b3 0x7426dcc3e70b4d 0xaac1444dbb8072 0x43c63381329b7b) (w 0x39c1d788d8821f 0x1944be43af803a 0x319e295884291b3 0x2f8a6cbc0191b2d)) (q (w 0xebc2d54c7398e6 0x1abc18d869d03a2 0xebe3b387610ec6 0x2bee27f8afb0a1d) (w 0x2c761a486a91639 0x2da26c8cd910fed 0x2c7436a4b6982c6 0x1fcc0df88329b7f)))) (q (q (q (w 0x6240668c26837f 0x9b43578b71031a 0x248c5d74c278db6 0x28d463b80ee9b83) (w 0x8dc2d946c58d8a 0x371624d8d869b87 0x121c3f482e51051 0x180c3028ca10ac2)) (q (w 0x159424387e89b8f 0x236646c85d09b93 0x328423085371629 0x30f416786050c06) (w 0xbb430885e104ee 0x2c541728c6288c3 0x180c65087db090e 0x318e2f08dc50c0a))) (q (q (w 0x2c9e5d58a33164d 0x372e24b85790c11 0x37263028dc90c05 0x34fe4138aa11a7d) (w 0x1fca6e6cabd1085 0x36dc3f44dcf8b86 0x32842b0848715a6 0x17846e286030c0a)) (q (w 0x15d46e58b669ba3 0x342e1873696cf 0x18242ef85730016 0x373c24d81a1164a) (w 0x23646e88085164e 0x371a6e7c60b0c6e 0x20a26e2c5e11b8a 0x18242ef8dc78ae6))))) (q (q (q (w 0xb6424d81a1164a 0x2d9c6e28085104a 0x24d44214b678c6e 0x23646e788bd0b96) (w 0x182c2018b67124e 0x19140aa4b678c6e 0x15f429b827705aa 0x373e69687fc8c8b)) (q (w 0x2c7a6d3c1631b4d 0x2c7a28ac2b10a2a 0x18f449d4dd18c7a 0xfe15e803e9ba7) (w 0x1a9203cc01d00f1 0x1a9617382491452 0x28a60b480b301d9 0x256a032c0651795))) (q (q (w 0x159c56a4dd584f2 0x273e2b789ce95ab 0x339a3c5c4f10f15 0x176c6744ce78926) (w 0x33161e18cc499d3 0x31ea669c27f19a5 0x646354c7b857a 0x34f613f8d3c98d7)) (w 0x371203bc0771b19 0x374428a483b9076 0x2a614280a88a2b 0x660c5291981)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1744450650320982405170890815881220),(5,128657491853459),(6,128657491853475),(7,131952268165232),(10,193140409339130255956431208457),(12,102815948365981),(16,10847144912193109418021),(17,3763523139640452431888),(18,65288783417701809146478736),(23,10330559509787811454981),(24,66498742336053757865033852),(29,9740205143287027277828),(30,9740205152083120300036),(31,11342758040),(32,16980418772),(33,62870636630567371377090700),(34,742796666782169733297973993489),(38,1384611),(42,8117486221324723634324),(48,14942214005766452543494),(50,16175079623),(51,4868253727655068799777709921271948),(52,2292184661340868942502969141887001),(55,1080969475564830879),(56,5152044034373157658817156859895833),(57,95668115996806),(59,193141617416327579002717937670),(60,237708063293524588113074257929),(62,3300651862799550348130901652447504217611141126),(64,1062181872851422762905601449992),(66,1523770),(67,1153054011127341201),(68,65289927187904619238072468),(69,563003286044024861),(72,1153054011731837073),(76,15237393441090730926099),(81,117658147291287),(82,77682339423856783353233555),(84,4543722788248466225388935167811607),(101,14295818424),(102,1764762774112797123438590556241924),(103,75566055071195379098968221),(104,100616455266454),(106,1744480358463926014094042604896262),(107,10256777044239291965458),(108,13134644787066249257001),(109,623986766573227455825021427836),(110,819742003801809042),(111,1711436585461317677),(114,1035927981732987047),(117,14056563113100126093320),(123,15503646889),(124,140754468954238),(125,1720506457818644542),(126,963886882651070610),(127,1153061707440677054),(131,2329605747565473735624486010010651455923950755715811016710),(132,860287595661549730),(134,9445881521099398504607),(135,68008977214817165452148883),(138,995415926722871430),(142,12986944721039938265109),(143,1711436583984922653),(152,6383294111765882896529),(158,117659018911784),(161,212522434585259103273066868442397856799337966311882756),(163,1585320401322631191),(169,42208120786274539733590379581900357660),(170,75565907348601459046580370),(173,534855084482612888824553070738),(176,703177749821822150881258446868),(178,10330613560679854186504),(182,5213205741666275139436277922758697),(185,1139548160853123229),(188,279804977834492407918379769892),(195,1008911880453062808),(196,14462598659850004201478),(198,10920940892388331905032),(200,1860009738398629923),(205,13134568226422339739683),(208,139104999973021),(214,13503584177088541540398),(216,127006881947811),(217,9408668240540568248489),(221,819750800968704162),(222,1035923583082487970),(223,1035930725477875740),(228,12987016787982039982112),(231,89464347821972611783745544),(234,100617126486182),(235,2150185509078721673959301611405318),(236,1878069771338743868),(252,128654404575399),(276,1144046262788374705),(277,1532073),(278,34155881083312061513179161),(287,1582216129874555527191914881269764),(295,34155733486830477845463057),(296,2271823009066154195719340926566406),(297,1139539363417579677),(299,1085464828586475654),(300,1085473624947933318),(302,812112846981141677038440226837),(305,9445818439364708245664),(306,105015240040582),(307,130857387352233),(309,1080969475564863656),(310,3547417),(311,72542633555360055442088102),(313,140204578537530),(334,9335106465120168443968),(335,101167352135815),(336,9372085532107076313286),(342,17181450423),(343,207996898847158477818741964804),(345,968374537145335961),(347,12953297049),(358,104466155389082),(361,14794640053176776130566),(363,77076917049169904617586839),(382,21103644591356310488466182758950109190),(383,15101239479),(384,3023177),(385,9371810715761507786807),(390,869299743993495686),(391,138001259675772),(392,1148524020402372762),(394,1148524020670529670),(395,12986944727088527310875),(396,139104060407995),(397,3449173),(401,309519165960682791220285775897),(405,69215689208917934054236208),(406,1144019321196298385),(420,3449113),(421,5192925790412318415673821322543249),(424,179227241136199),(425,108312768168070),(426,13355991186),(427,116009349562502),(429,29319919473864323361112089),(432,1711436585058664493),(435,37782916796561984982482973),(436,11953868503918762827780),(437,11953940561512800755716),(439,1148548761762881719),(440,1026939476592181396),(443,1884359),(444,1753287),(445,10872832007),(450,1153061709319676061),(459,15053020595190753755202),(460,5152326288631123639267378678013977),(461,112710814679174),(464,5111474263405697176448162760826905),(465,120407396073606),(466,129203489095814),(468,128657491853447),(471,285108370457109357699441928623947172990393462965911577),(473,186922681606164),(476,140754468610253),(489,131955422757008),(490,1499305),(491,1144037465621479582),(492,34712057805698466077407168145950454178217357197318),(496,812165743684580925165143621640),(497,1013428677710069917),(498,842265492248133660),(499,12396644407632368042000),(500,12396716465226405969936),(501,12396716473473078755344),(504,77380144857959663412682893),(505,12913288357932668993566),(511,16779010195),(512,954825249919762513),(516,17114603736),(518,12550856873),(527,125908645748885),(552,11806479192865823391789),(554,17114603735),(556,1932095923363209242),(560,77380587327562519746699318),(564,12987079838376621506589),(569,1711436585059000380),(570,12987016787981436035104),(578,8634089658472852021461),(584,1148557009174143198),(596,1135030266232471708),(598,1135036313546424476),(599,140203907670182),(602,1603389776487841893),(605,12913288357932669026334),(606,12913288357382577635358),(607,13503584176538450182190),(615,1008928926708973726),(616,1080995317913796782),(617,1581234),(621,2292152473993411412333976445231129),(622,1585388571379613728),(629,77380661308244735987212448),(631,77380144799410672119685280),(634,37782916828106975731023932),(640,125908377247917),(650,1040455221263016088),(651,1148547113099509926),(652,11806353092076055748637),(653,126455112343653),(654,117661972070486),(664,1860047126492176426),(679,14020088508101262155836),(706,2576145827663652890332513010057222),(709,1711436585461702716),(710,193140408490553001469529890820),(711,1139548160047816861),(715,126458199531622),(716,37782326356633139330547744),(717,1144046262788374702),(719,65289927305006456155340949),(720,972894630655230105),(726,141303419363557),(731,1153054011731583152),(763,105565130080320),(766,139105066270805),(767,89464237222583958203867144),(768,9408979025752724644060),(775,12987070831177568526368),(776,837769594772398143),(779,973058653721300481107919749186),(780,77682892722613247452635286),(802,5071196683769042097880036061577372),(803,121506639339669),(804,14499438098204019703812),(805,14647012050793696116740),(806,13134563722822712401961),(807,15089733908562725355524),(808,15089787958356128956422),(809,2695489),(810,76775054655265005635027096),(811,14610172612439680614406),(812,3514709),(813,139105066459262),(816,1499289),(818,3219725),(819,3350797),(820,14351918195407746891782),(821,1711436585461653564),(822,4612154448318334083113),(823,13577880060690558484528),(824,279807698175818435469571915808),(825,1286291),(826,1053962173800874068),(827,1896038535417593891),(828,1914090322020622378),(829,3481929),(830,3219733),(832,111225344823623436009480237),(835,1715889051892105236),(836,16175079639),(837,309517654618958859791048974396),(838,12986944727638283100185),(839,106390084249006641368277017),(840,3416349),(842,3547421),(843,977398777151930452),(844,4612194980716792684617),(845,1507386),(846,3481969),(847,3449161),(848,3547437),(849,3252519),(850,563012080190865453),(852,3449129),(853,1062962223612510365),(855,3547433),(856,3186987),(857,3219755),(860,3416365),(861,2535558722512516134796365530431500),(862,3187039),(863,1876077),(864,96718677764131256136867865),(866,1400722290127323144),(867,11806425149670295044137),(868,3383611),(869,2555776747748960717202868393869318),(870,3350847),(871,10872832079),(877,3547457),(878,3006801),(880,3219781),(881,3252549),(882,3252551),(883,11342684313),(884,34155881060794063846449222),(885,14499618272979467206722),(886,10872832072),(888,14352044320389790793794),(889,94568872820780),(890,14610298737421724516418),(891,12953395348),(897,4612068860131788660758),(898,11806425167262682415121),(900,11806353092076257116185),(902,3383639),(903,1080952981548081264),(904,139648849559678),(906,633902377437122862257838407832),(908,125355198398564),(910,17114529985),(913,4612172460519766851664),(914,3514721),(915,89070912028700),(917,14497013929),(918,15101001881),(919,3449189),(920,869292046472691846),(923,126454710026342),(924,117658617004118),(925,116559105376340),(926,1974465),(927,1153061708111863998),(930,14295572633),(933,105563989098560),(934,100066430959670),(937,89070643593240),(938,138549337931900),(939,123156175143008),(940,1053962173263904832),(942,14056927944257059758112),(943,9298149886439818182740),(948,3383679),(949,8117526748223207784582),(950,1466422),(952,9445872497405522714708),(954,9335106465116342353948),(958,9298212976966775767068),(961,2089153),(962,11584834533905108541466),(963,9445872500150610411605),(964,38388006895682649437208608),(965,1067479014090604588),(966,107900798693564821878898713),(967,12949965645805820968966),(968,141294761148480),(969,140203505017030),(971,99136086609449551411879961),(976,564532698138107373520033136656),(977,1589788262325731336),(980,89464237222574612355031048),(991,16980386008),(994,1139548708125474840),(996,126458199736344),(1008,386269332112014665571836854288),(1009,16980517080),(1012,1053962173263609884),(1023,12953264275),(1026,2072769),(1029,1053962173263708200),(1042,837764099160416317),(1044,1053962173263740972),(1053,77380587539285586490171453),(1056,812148815586628399219605733401),(1059,11843886117762129264688),(1069,17181450409),(1070,15369609357),(1071,837762447812599869),(1072,1878069770600488980),(1073,34155881083312061513310249),(1076,120960709206164),(1077,1265580221278101524),(1082,1603343596529229865),(1083,1876180),(1086,9335119974268373672000),(1096,12349284380),(1097,13134590744420476624937),(1099,819684821747048457),(1101,100066833457192),(1103,117659959230488),(1104,3791507817615253956627998588333557120564887568),(1105,131953811390528),(1106,10957874945921974403120),(1108,111225344855152482161369129),(1110,34155733455309677091069977),(1112,12349317267),(1123,1135035763589218428),(1126,193520556802127),(1127,9335119983066211024996),(1128,13134590746619499847716),(1130,1080992568060772464),(1132,9445877012001541890273),(1134,1144042962843959422),(1163,309519165960714326864380264496),(1164,1531279404817883209),(1165,15101255864),(1166,1769641),(1167,1013405584475791494),(1168,2150158270771006118228631549427716),(1169,1458197),(1170,864796144299327633),(1171,16980517093),(1172,2629929),(1173,3416405),(1174,972895731307429959),(1175,37783101313563759798091824),(1176,3481957),(1177,25942680003081725013854013281011702741382419578886),(1178,2097335),(1179,479164099986066680690411536419840562765844),(1180,12214657096),(1181,2097321),(1182,16778936503),(1183,117110337847449),(1184,14295687321),(1185,17181614233),(1186,3416445),(1187,3121473),(1188,176480005619772),(1189,37782510914149167978217497),(1190,1715907196317302816),(1191,1153054011597389873),(1192,119307279974472),(1193,16175112365),(1194,2097305),(1195,186930197864468),(1196,2097345),(1197,14295646365),(1198,1582191373794443236556237485244420),(1199,1711436583582310429),(1200,3121467),(1201,619040749957517312626043273378),(1202,999917878962200774),(1203,137453652058290),(1204,140752589611192),(1205,96718234826097956214775833),(1206,100065961246871),(1207,139102315307171),(1208,12752183446),(1209,1507511),(1210,12986944728738130567197),(1211,14429913241),(1212,14295695507),(1213,3121521),(1214,1144046262251462854),(1215,117659959263260),(1216,2892117),(1217,194072191664188),(1218,4612122919274463854624),(1219,14295695513),(1220,1745049),(1221,2892097),(1222,1445708813008863264),(1223,1715907196182986784),(1224,140754603188460),(1225,1153060607123234942),(1226,15101255849),(1227,15772459181),(1228,125908645748947),(1229,972894631593811989),(1230,64684320575458385446764690),(1231,1499284),(1232,2150158270771006118235229424582662),(1233,1507491),(1234,140751918506168),(1235,1004422574141300882),(1236,1335444),(1237,17181638839),(1238,1157541660923265108),(1239,2056376),(1240,954858789118541908),(1241,1531277205324406809),(1242,139103322177720),(1243,1532088),(1244,1153060609606852781),(1245,15033172022),(1246,140202431144114),(1247,12349284499),(1248,2629933),(1249,562996686625153049),(1250,12581116354168382291997),(1251,990912329042010260),(1252,1153060609606951085),(1253,3416421),(1254,77380624540873864767701020),(1255,1085497816955330684),(1256,117660629598263),(1257,99135754568056224639950865),(1258,117660630564928),(1259,4612172453920414867481),(1260,4612194980717128228937),(1261,139650191573079),(1262,15369535597),(1263,1711436584656011309),(1264,96716463916148333144834080),(1265,1153061709319864540),(1266,117659287347244),(1267,16980418733),(1268,75564763609927145485369478),(1269,1062952328209211555),(1270,17114833112),(1271,309519165554800378403080085529),(1272,123156644995168),(1273,15368822853),(1274,1148520721666203798),(1275,1139529467410686109),(1276,139104060408027),(1277,9445881521098324631742),(1278,9408979025751650787518),(1279,1148522920890466438),(1280,229253879201812),(1281,9298167914030587977789),(1282,9297996750854388424749),(1283,140204713132252),(1284,117659959394348),(1285,111225861386506744732852297),(1286,137451705688218),(1287,9482765981148183789652),(1288,139653010940059),(1289,111225344855152483302383633),(1290,131403183644834),(1291,132506923606212),(1292,84628386370172851560062996),(1293,1148522920622030982),(1294,1139531116543770772),(1295,4612172442925298745376),(1296,309519165960682786822239363097),(1297,16174817464),(1298,990910679707459780),(1299,1878060425221546020),(1300,10330559522981749661718),(1301,15975317252734615683097),(1302,4612172442925231693872),(1303,71335257415371104779002013),(1304,1148524019462701190),(1305,2629913),(1306,3514649),(1307,128655344099495),(1308,1062962223813861533),(1309,99135754491495030974652441),(1310,89464347790447414392070149),(1311,855785096552456355),(1312,16980418765),(1313,257511175503540295367609548808),(1314,17114603673),(1315,10330505466592283009044),(1316,84628386370159656615223316),(1317,140751918268569),(1318,12544240884268099248148),(1319,17181638849),(1320,102762421346442267177754644),(1321,107598567396306945705582628),(1322,141295700901984),(1323,77380661164109753815924870),(1324,13134568226422340100169),(1325,37783101282034713646039088),(1326,11806208975238712238105),(1327,16980517033),(1328,12987016787981905764384),(1329,1139515171879174188),(1330,2056361),(1331,84628386424220445135052825),(1332,3579091739247865626692),(1333,257511175429753319072771342344),(1334,16980123832),(1335,8523251547150365376681),(1336,139650191573095),(1337,1531270607113756691),(1338,1004422576154566802),(1339,5111761468819357388612169588088857),(1340,1531292599292960788),(1341,8449590665596907053196),(1342,3579091735398232334356),(1343,118761551593620),(1344,187475121897532),(1345,563003285440004116),(1346,19647258394216945212899336),(1347,1532052),(1348,1711436584387575837),(1349,17047404726),(1350,1384596),(1351,140203907670214),(1352,137453383336083),(1353,1067479020399337635),(1354,139650862153783),(1355,972895731105652759),(1356,837765198806908986),(1357,10330469437794794242065),(1358,111225344855152483302449200),(1359,1080989263283986477),(1360,1139541012483776675),(1361,14430150840),(1362,38388006895678801146511385),(1363,995415926924337330),(1364,132506520682669),(1365,1126029112211103917),(1366,563000536660934676),(1367,104465887019143),(1368,1153061707172241598),(1369,1058443780578132131),(1370,1067482317055287474),(1371,1126004372998037667),(1372,1058471818326024355),(1373,89464348038150891455676424),(1374,183),(1375,1507475),(1376,6789086434992314621976),(1377,864753257909059625),(1378,16778936483),(1379,138550814326908),(1380,9482702919763586662551),(1381,671105070465196092),(1382,141300197212272),(1383,117657945759768),(1384,1105975),(1385,1139541013222342768),(1386,1085497817693896828),(1387,16980517048),(1388,279803768465896887926265290777),(1389,138552827412535),(1390,107598567364772951415431204),(1391,279803768023152512159233417241),(1392,2056340),(1393,19647332235236435579551752),(1394,17181712599),(1395,1153045212550578240),(1396,141304223744064),(1397,1139541012483776624),(1398,9335119983066211024940),(1399,9445881521099398168751),(1400,89464679944432381115793433),(1401,10330613552982870097937),(1402,1711436584387780668),(1403,1153060609002799277),(1404,10200989720),(1405,111229698831723519602917424),(1406,1144046262452805830),(1407,117659959025718),(1408,89070979162136),(1409,954852741670437013),(1410,1769655),(1411,2292179711696774761222180664901661),(1412,12885426230),(1413,1265562078530797588),(1414,240186059693386569947027841049),(1415,8412399913481976782872),(1416,16107044918),(1417,279803768465896887926399508505),(1418,1053962173263822902),(1419,1008892082800304153),(1420,963857191877664917),(1421,64684320575458385446764693),(1422,1042401130417969196137072238600),(1423,17181368489),(1424,10367525083570372157460),(1425,30528955996465789566951449),(1426,139103993372892),(1427,314462462345670801870058397721),(1428,1581239),(1429,111225344855148633400934441),(1430,12281438231),(1431,16912449590),(1432,123157516910679),(1433,98417566302248),(1434,1212563),(1435,123159665098848),(1436,10330604558978157584404),(1437,11806208974139200757801),(1438,186922681524244),(1439,17114833080),(1440,1125997774250328198),(1441,89070979162196),(1442,4169432578455213834248),(1443,1157564200911765600),(1444,12953510036),(1445,17046863998),(1446,153933775577095),(1447,119311307292768),(1448,13134568225872584286281),(1449,14362787943),(1450,126458199326775),(1451,11806353092076257107997),(1452,864785694038827049),(1453,1153061709118554207),(1454,871587168318328558143272615968),(1455,1711436584387567645),(1456,9335119974268373172288),(1457,1139548708125802560),(1458,89464348029139843910148101),(1459,626466879183182193674789658649),(1460,119686534126683053747281926),(1461,540417582215828345356596821566431277760518),(1462,6346436628220253446184),(1463,1008895386972848156),(1464,11806208974137992618001),(1465,594245072691046850945888796688),(1466,628911625031406149845175746576),(1467,1878069770600489020),(1468,17047117950),(1469,11806353092076122800153),(1470,96717644530287597777657881),(1471,8782540868951955669640180626825224),(1472,1153061708514549982),(1473,1711436583582261277),(1474,15436791990),(1475,123159664451680),(1476,14430150825),(1477,1876037),(1478,8043699253277296402579),(1479,309517654397435780976299286553),(1480,209463139803204),(1481,208922578231356),(1482,4612172460519162675220),(1483,229256563753020),(1484,309519165702428369790238531609),(1485,309519165554831899202425266201),(1486,131955757547623),(1487,17114341560),(1488,309519165554800374005033672729),(1489,237506457673796),(1490,101166612840476),(1491,1148541614803312800),(1492,562999986905186364),(1493,84627943648315082530856985),(1494,111225344864159682825420845),(1495,3136252751050656874504),(1496,1040440377788924066),(1497,13134644787616005070889),(1498,4612140935321771122748),(1499,1499157),(1500,1261108503125368840),(1501,1062975420973654229),(1502,2892057),(1503,37783101322573159686701104),(1504,68916741679864736646611096),(1505,17114603733),(1506,37782916774043986845630496),(1507,9408852906269715636422),(1508,12064648055249806393410),(1509,16175079640),(1510,1126004372997906579),(1511,76171550863545237931008124),(1512,8117540287063797284998),(1513,176480005750844),(1514,3023169),(1515,18777536198219978401174215792364224537),(1516,11843318662559813140528),(1517,9445872508951536042110),(1518,13221912710),(1519,11843278096073809510408),(1520,1157514174474879040),(1521,89464679944441726964629529),(1522,2892105),(1523,140204712853688),(1524,250085952602926880966257614870),(1525,139104999973077),(1526,10957658747848140128288),(1527,140204713033918),(1528,1157541660788949056),(1529,84628386433217747979804692),(1530,140204712804530),(1531,137453383622834),(1532,16980386007),(1533,17114833079),(1534,314470925711887851907893633044),(1535,111225344864155832655814697),(1536,140752589594808),(1537,17181712597),(1538,279803768797938281253171437600),(1539,130870389266233430349479961),(1540,107900798693555476030062617),(1541,9408974517202408407095),(1542,1144003376062832766),(1543,1876053),(1544,11806353092076257017881),(1545,5192928283521507985457252730798112),(1546,17181253785),(1547,141295700803648),(1548,17114734761),(1549,17114734776),(1550,14429790361),(1551,141295566585920),(1552,8486367059600433004593),(1553,279807093712908632553433726984),(1554,118780098020886115820675078),(1555,21744517994633356406227219733328504717242702924921713924816900),(1556,7822284272946888998961),(1557,1157519670690938924),(1558,77680568234652642405392433),(1559,1157557054086283376),(1560,1711436584656052269),(1561,140754468946013),(1562,7084252354570109820987),(1563,14361886775),(1564,101167284854838),(1565,101167284011036),(1566,139100973129882),(1567,1026909785482362908),(1568,562996686692261913),(1569,13577880060690826919984),(1570,117660093489238),(1571,101163458895933),(1572,202868284817500),(1573,77682007170795373673767081),(1574,8523224525002509721750),(1575,9224353939235515285650),(1576,9445881522748598829278),(1577,1153061708312830135),(1578,14295572637),(1579,8117409651884117090444),(1580,1153060609606901989),(1581,126458200064064),(1582,139650326044798),(1583,139649319411838),(1584,125358687903844),(1585,633901772974082432403188981814),(1586,1153060609606901933),(1587,819717261635272745),(1588,139105000104109),(1589,628940037776913478527738871934),(1590,9445881505694423179319),(1591,138550679928919),(1592,138552827887740),(1593,2292179710789637620605844568965145),(1594,17114603703),(1595,1531925),(1596,76776087542309500306473094),(1597,138549807784060),(1598,138552693194852),(1599,9371972910221762240575),(1600,14295720093),(1601,12349366420),(1602,1153060609606951147),(1603,9335178533707241988150),(1604,986392784549593245),(1605,563009333559468052),(1606,129754586710070),(1607,12544348973407935168532),(1608,1139510768799498268),(1609,8707655931443618734229),(1610,45943867176843718265659429),(1611,12550865044),(1612,1157525168248848438),(1613,141295700672576),(1614,141295700672519),(1615,1157548810836099116),(1616,140754468946125),(1617,17114833101),(1618,14564253849),(1619,138550679928935),(1620,131956697014313),(1621,138553901629564),(1622,96718234970215894344900633),(1623,11806713380046446755872),(1624,1026913081601368137),(1625,8855446054062535483441),(1626,123157516968032),(1627,1157541660923494484),(1628,17047535830),(1629,12101951378660031799304),(1630,229256563884092),(1631,141300197212256),(1632,250089580302754456485832630292),(1633,10330460425648139870216),(1634,76473302842704113206362140),(1635,1153061709118423103),(1636,5192923331761314468430139832377428),(1637,9372085521654668328988),(1638,9335047913369357680668),(1639,117661972742228),(1640,118761685926023),(1641,8523359633541422145688),(1642,1157565307067269232),(1643,1053968771273293926),(1644,1053968221517553861),(1645,1053965472738410592),(1646,1053962173935091798),(1647,9372085528807870210174),(1648,128658230165717),(1649,1148555909394112725),(1650,1148520721598955670),(1651,1139539363417989216),(1652,140204713058524),(1653,140203504844978),(1654,77077470591120199711760562),(1655,9335106465118087782454),(1656,2555818842243952729146609094492166),(1657,117660630114368),(1658,139652339597376),(1659,1062978170289602773),(1660,100065759715352),(1661,139650191786008),(1662,14362787967),(1663,628950013407461923093472321662),(1664,105565331120192),(1665,139650863120448),(1666,15436529791),(1667,1589806406616612896),(1668,140203907670230),(1669,117659959361576),(1670,76473302856242410617045036),(1671,1053967671761666148),(1672,141304357847136),(1673,1053962173263577112),(1674,1153061708313092311),(1675,77380661420844623282774231),(1676,138552827437180),(1677,123159664648288),(1678,139654084608112),(1679,138550679953532),(1680,139654889652348),(1681,1148522371134759059),(1682,129207985799341),(1683,140204578537635),(1684,76473192162267170082062360),(1685,9224331401442813452422),(1686,16980517047),(1687,139652339302428),(1688,14362337352),(1689,139652339761236),(1690,1950094376940568624),(1691,117659019501608),(1692,140754468831419),(1693,1711436584387616797),(1694,9224227823600595656854),(1695,9335119974269178150956),(1696,16980263099),(1697,11806479192865823367209),(1698,12349317273),(1699,828743703685767229),(1700,1053962173733765266),(1701,116560447176758),(1702,116561118265408),(1703,1532057),(1704,1212474),(1705,117659757854806),(1706,563003284097843229),(1707,1253524),(1708,1286297),(1709,1769625),(1710,17181638809),(1711,828762395517657151),(1712,15302287460),(1713,101166345240616),(1714,9297996777242667491372),(1715,11806479210458210877469),(1716,9335178501266950504492),(1717,314474553079768606944965091369),(1718,2292152473388247490218667104665632),(1719,116560581828692),(1720,116559575195732),(1721,14227898452),(1722,123157651595360),(1723,15033852000),(1724,139650326012030),(1725,139649319379070),(1726,17046904958),(1727,139648245416020),(1728,1139548158436941981),(1729,9335106465116410019864),(1730,5192923331760834853076527742337180),(1731,140754468700347),(1732,954861537763459221),(1733,137451705688234),(1735,842268248611397656),(1736,1134996176539451420),(1737,3691678351633069878015879310286873),(1738,8412557552662201335836),(1739,6899902033817846071324),(1740,842273197486686236),(1741,842273189500649500),(1742,138550814146588),(1743,9335047891933377831061),(1744,15827815375333176713248),(1745,1008909131740610588),(1746,8264983613270490087452),(1747,118477608307068424572575750),(1748,8412724156710349512773),(1749,16175079607),(1750,1711436583985127484),(1751,111225344864159682825560109),(1752,1878069769795018781),(1753,1445724205567451165),(1754,37783101209959525274329113),(1755,279800141245680154722638733337),(1756,61151302975540655438302022750599249936),(1757,89464347903039054343880729),(1758,1499314),(1759,794813122560893141157247393800),(1760,6567423733594000113672),(1761,1153054011731836977),(1763,76473302901284455144849452),(1764,633901773896590784976383082524),(1765,1153060607928934573),(1766,589878),(1767,1139543208150614056),(1769,16175079593),(1770,14295523485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da1ecc2e707b1 0x5dc1274077803a 0x8ee11d83d882ef 0x1bca127c24d1a69) (w 0x7bc0aa43d99346 0xd961b2840e9a6b 0x2c126c6c9771515 0x262c5304dc5888e)) (q (w 0x11e40b78d6c9ba3 0x26d622289b49adb 0x198457cc5c715f1 0x2a2c2238d5a9baf) (w 0x2be657c860b1bae 0x36d4293866d1b35 0x31fa336caf90b8e 0x182c201866d10ee))) (q (q (w 0x19b43528d9a8cdb 0x171c55e88551b6a 0x14f4646466d95f2 0x1b4c4a285f30cd6) (w 0x184404282dd0672 0x171c42a824d0cda 0x246c321466d957a 0x19b43fe893b057a)) (q (w 0x182c1978abd1516 0x2d02336c59d0b8e 0x29c07e46a5801a 0x1a1207ec5c1014f) (w 0x2cc1af8bab1402 0x28060cf8c729237 0x19b43058bf91515 0x18345154c73957a)))) (q (q (q (w 0x2cc4d98a7d0e16 0x298a306caf9049a 0xbb43088c9502a6 0x2be42f780e10c16) (w 0x31cc2e3884d0c1a 0x21346c9866d157a 0x2af457c8c730b8e 0xf7c4e289b282a7)) (q (w 0x2fe40b48843109a 0x2a2c3fe82bd1876 0x19b457c860b0b8e 0x35020a9cabd02a6) (w 0xa9c62640a7814e 0x18461538a6e8c1b 0x5a44b58b6d0681 0x27166c68cfa8cdb))) (q (q (w 0x7fe5a881ff09f1 0x13e63e88dc511e5 0x2b0423b8bb71559 0x36ac33087d30f96) (w 0x54c30589c509f2 0xaac3dc46618b8a 0x171c3308a2b857e 0x271456b84f88cc3)) (q (w 0x54c30586611456 0xa4227cc5c70b8a 0x2a8c56746619602 0x1a5a4e2c4f90f8e) (w 0x27142e28b05088e 0x2fc3a9469789f2 0x2392531c28d1457 0x172c3dc4a6f8b86))))) (q (q (q (q (w 0x2b3e2e388489583 0x27144c384f90d2e 0x74c1c085aa89f3 0x272c354869d09f6) (w 0x67c36986d50dae 0x2a1c3dd46978a9a 0x12345c649c585ba 0x1afc2fd4af9893e)) (q (w 0x2d4636989451603 0x2db615582bf19f1 0x256a626c56d0f89 0x2db427c4c738b7e) (w 0x2db666c842289f3 0x31fe2dd85e90bd6 0x182c69981531a39 0x152c3c688d0992b))) (q (q (w 0x22d447488e3101a 0x1e362e38b1102a6 0x2d0a468cbd312d5 0x33e65438bd38032) (w 0x28b417488650fd6 0x20ac55e88491ad6 0x239c0cf854b049a 0x33ee47488e3101a)) (q (w 0x54c588c5c71621 0x1e363c68cfb1a3b 0x18f46d58ae51515 0x13e4305878d19f7) (w 0x1e344ca8c948f1b 0x2e3a3c6c78d1ba6 0x2d0a5c7c2e70aaa 0x3256148828904f2)))) (q (q (q (w 0x20743ed8d970109 0x2a945c78b2305ba 0x213c3fe8843109a 0x2cbc2e384f9157a) (w 0x2af44244aa58b8e 0x1e342e38aa5165f 0xaf43b682888f1b 0xbf23c6c78d0b8e)) (q (w 0x17cc239811f0aa6 0x3c41258685128a 0x47e0b48ae3150a 0x2f0217ec5cb1089) (w 0x152c46845538886 0x2a962248bca91a3 0x2c125e0c0c5133d 0x2a5c08f4bcb8886))) (q (q (w 0x2a5e2e38852823f 0xf8c3fa4d4191a2 0x35ac1f187da9b1b 0xfd40328d411b1a) (w 0x47c0454d418886 0x211441f877f109a 0xdc208fc5c70072 0x47c2e387db018a)) (q (w 0x110c1fa85531a82 0x1e340708abd19fa 0x2f2c698411f89f2 0x171c42145538f1a) (w 0x47e08f85531a63 0x34da2a9c0bf001d 0x47c2e1859701ee 0x213207bc78d1796)))))) (q (q (q (q (q (w 0x3dc67e45978b8e 0x175c15e889a9a83 0x47c07b8d410886 0x2f41a940f78f1a) (w 0x194c60840bd8846 0x1f6a08fc24d0f2e 0x2af413b895b0b8e 0xb7404282e90f1a)) (q (w 0xaf41f240f781ee 0xb9c329c2770512 0x171c4274d4185d2 0x3dc3c68c611796) (w 0x35ae1208a6a81ef 0xe1a68cc0f71a31 0xd2434f8a191336 0x15c410b499b8072))) (q (q (w 0x3dc5e58d1e9b1b 0x206207bc78d1a32 0x15c42dc478d923a 0x34661ac8a248b73) (w 0x2a5a05ec0bd0849 0x21dc07b4d1f82a6 0x170217fc2ff1b27 0x140c20c842118fe)) (q (w 0x31fe2248277150e 0x3da0dfc5cb037d 0x2bea63fcd9318fe 0xe429581d10346) (w 0xcac4214afb849a 0x1b5c354869d15f6 0x2a5c12683390daa 0xb7417a8d05154a)))) (q (q (q (w 0x31fc04282ff1136 0xbfe6c980f709f2 0x364c17f84491239 0x147c290880685ff) (w 0x205429588bc8657 0xe45dc4a978656 0x17042f58cd898ff 0x172c47d4d978a66)) (q (w 0x26641418d969b6b 0x14345d884ff0a06 0x110c1bc8abd1a0a 0x2ede5db8a189b2f) (w 0xd242e28c7f116d 0x346c0ba87090daa 0x2a2c69b82dd05ea 0x182c2218d97010a))) (q (q (w 0xbfc6c980f709f2 0x14342d686429a37 0xcbc1bc8d050ba2 0x33822d6cb050c16) (w 0x9dc2e085e90bd6 0x1e222d6c5ad07ea 0x2864055842508d6 0x171c1a487fd1086)) (q (w 0x165c0ba87090daa 0xb745828cfd07ea 0x346c2d6808505ea 0xbfc6c980f709f2) (w 0x16b605f875685ff 0x1cae395841f133d 0x33f23c4c41f0519 0x364c17f872b1712))))) (q (q (q (q (w 0x2af469040f781ee 0xfaa07bc0f70c16 0x35aa17fc6690df2 0x31414843eb833e) (w 0x33862388aac8e57 0x15262ac8549072d 0x291c01780af0c9d 0xbec55e8afe8c9f)) (q (w 0xbec55e846095ff 0x10ec1fa884888c3 0x18d42e78a111a3e 0x11846af896d0c6e) (w 0xbb43058abd187a 0x2140708aff05f6 0xbd627c80f705ea 0xbee3058abd1515))) (q (q (w 0x11861208bed0f51 0x2a2e3ed85cb0fe5 0x2bfe42784611039 0x16ec2ee85df16d9) (w 0x22d40a988be96db 0xbec5fc80f697db 0x12cc509858497f3 0xd74279869d0972)) (q (w 0x1b5c5218c050ce2 0x30440ba83df15be 0x238c3ca889511c2 0xd7601c8153049a) (w 0x2e8c055826d148d 0x5d468f835f133e 0xd7448288fd11ce 0x34aa259cca917da)))) (q (q (q (w 0x9dc2f0828f12de 0x12e622183f519a2 0x12ca2c2c2770966 0xd744738d1f04ea) (w 0x26ea1aecca917da 0xdcc32a44b38b8e 0xd24259811f1772 0x182c126833f0daa)) (q (w 0x110c4fb8b1701c2 0x24b44cd44b38072 0x2d5c57186d50192 0x12cc47e87f505b6) (w 0x27dc58b83f50072 0x2f2c69844b38886 0x214654835d0966 0xbd407b8bf90b0a))) (q (q (w 0x21321aec4f905f6 0xb9464844b39a5a 0x5d449a8d6915fe 0x18d42ce85c70966) (w 0x12ce01c85e118d2 0x16162e38d2d1085 0x2c9c2e38d2d1921 0xb64230492d8b3a)) (q (w 0x171c4cf884892df 0x1b541a48a190156 0x19d425187eb16ae 0x2bdc634845f0bba) (w 0x23840ba896f1056 0xe431a892d11c6 0x161425980850b0a 0xd7417a80f709f2))))))) (q (q (q (q (q (q (w 0x110c3f144b397f2 0x3dc1ae82fb0966 0x26d4155889a86bb 0x205c2e38dce8967) (w 0x9245eb458582a6 0x11ac68c8382925b 0x1c944b28a6106e6 0x1b5436c84b10d3e)) (q (w 0x32c41ef8a5d06b6 0x201c4088175102e 0x110c4fb87d705b6 0x110c25c80850fc6) (w 0xbec2598585101a 0xd7427c80f705ea 0x23645b38a6e86bb 0x12ce30586370d12))) (q (q (w 0x239c470892317f9 0x1c3a46cc2771a3a 0xaac3fa899f1346 0x1c3e0a98d1f164e) (w 0xdcc2c4897d11c9 0xf7c08f81750ce2 0x239c470824d0a56 0x2fb446c80850e1e)) (q (w 0xd7425982f50c16 0x249c27c80f705f6 0x181208fc35d01ee 0x110c31b849316da) (w 0x210c57d88528967 0x1b5c2e386a90d3a 0x165c41287090daa 0x2f2c32a837713ce)))) (q (q (q (w 0x182c4fb84b30972 0x1f8c27c82f501c2 0xd7407b811f0886 0x2f2c44d411f85f6) (w 0x3dc08f8585101a 0x14dc16a411f85f6 0x24ec564860c85eb 0x9d448582670c22)) (q (w 0xcbc0a98d1f0b86 0x24ec15e8c4a82a7 0x22c4026873a84cf 0x99c56742fb857a) (w 0x8ac0a985c311ca 0x47c07b832f14be 0x47c1ea8cfc81ef 0x99e20e860482a7))) (q (q (w 0x2a8c0a9435d992e 0x3de07b811f057a 0x102a08fc3df06b5 0x25ba0a9c35f0166) (w 0x40c3c2435b8072 0x12e625884dc8967 0x81226ec249102d 0x267227ccb7b1382)) (q (w 0x29f22c2c2751162 0x143a945898166 0x19c662686088b2f 0x1eea387c9bf001d) (w 0xb743d987b71b1e 0x1f4c4e282e905ce 0x35941738a048f0b 0x315c0298b8c9137))))) (q (q (q (q (w 0xbd62f482f491b3 0x27ea2a7c4810a9d 0x20b42f389658c66 0x25be41c882f106a) (w 0x32743cc85e713f5 0x1dfa4cdc7af0f3a 0x366a4dac6cb133e 0x28cc5b849c1933e)) (q (w 0x15140f349c59536 0x7140e381910336 0x162c2a788a0838f 0x24ac4a283491b5a) (w 0x9341a086d30daa 0xe3c1f441e7938a 0x1a3c27180d3097a 0x1a1438f80ed148e))) (q (q (w 0x271407b847710c2 0x11cc5c98c3e8a8b 0x12042fa468f8316 0x257434788a19342) (w 0xbc523888f0d1f 0x13fc61f488f9b5a 0x11cc2f9853d13d6 0x24ac59e84739142)) (q (w 0x34c4b7888f0d0a 0x36b4176822b07ca 0x11cc4b7488f846e 0x1a1449585cd167a) (w 0xbb411b888f01da 0xbc34744739b5a 0x24ac1a48b3d01da 0x11cc1a086d30daa)))) (q (q (q (w 0x1be42a28a871b5a 0x271416987170cd2 0x3dc11583e503ce 0x179c489447398ee) (w 0x19dc0ed82cf12a6 0xecc4d0467784ee 0x19dc61f43b399c2 0x25744b7818b038e)) (q (w 0x2cf414a80d3038a 0xd0407680f3005e 0x1b6c136831b0e5e 0x11cc3ad87670ec2) (w 0x1ad437c8545150e 0xb4c03086690e2e 0xf940f389c5058e 0x31dc07b82ed0456))) (q (q (w 0x21842e6899a838b 0xbb40e28b4d0d0a 0xdea0e2cc7701ee 0x1dec3b980190176) (w 0x27140e289b50d96 0x8ac1f28c77058e 0x11c422c41c581ee 0xa5631789fa838f)) (q (w 0x1c7c307437b9132 0x2af46cc445990c2 0x2a3c429447392de 0x25c41b9885110ae) (w 0x10ac58c842f0b92 0x1b541a0824d08e6 0x3b434183490e1a 0x11644e080f701c2)))))) (q (q (q (q (q (w 0x4ec17c81450292 0x31dc11583e5038a 0x291c6e6414985da 0x8ac1f289c10156) (w 0xbdc1a086d50692 0xd020a4c1490432 0xed40a141c59b66 0x48c207807b0022)) (q (w 0x9b434a831b01e6 0x2cc4af87670ec2 0x714381801f0906 0x20b464f89fa80f7) (w 0x1ec0a44143905e 0x11cc10c834088e7 0x5260a48db10da6 0x22bc44c8965114d))) (q (q (w 0x18cc30f4473913a 0x18ce20688528a8b 0x18cc2a2840d1099 0x20442a288168c67) (w 0x103442b45458c66 0x203a206c5e71036 0x306440146339832 0x8ec60c87768cef)) (q (w 0xd845ba8b730cee 0x8ee12082470492 0x6b633c85cb0359 0xa3c5b7862f0c3d) (w 0x19e401f881a8cf3 0x4c4ae818b142a 0x3b407980770412 0x4e0ed81fd01c2)))) (q (q (q (w 0x27ea01fc9f11021 0x76c0d642099a22 0x11cc16783970a92 0x11c423b827705da) (w 0x6b632887430902 0x206c4808dd31225 0x6b2347c5e70d07 0x11dc34782ed1336)) (q (w 0x8ec3b185cd035b 0x92407b84710902 0x5241208219048e 0x248c009447185f2) (w 0x7f41cb852d03f2 0x4e32886a104da 0x62c296ca150cf1 0x62423981fd0c92))) (q (q (w 0x40404c82cf1336 0x9dc176868f05a2 0x2d41b246798eb6 0xc6c3b380130cf2) (w 0xb3c239899b0ec2 0x1a0c13b82ed0d1e 0xd96688861e8027 0xfcc0e385490025)) (q (w 0x1944168871b0202 0xbb4347899b08e6 0x3c2009c76504ee 0x2ea41f48381052e) (w 0x1c6c37f84bd071e 0x2d3430784e30ca2 0x1d9c3b2826d0e4a 0x8ec2ac85fa852f))))) (q (q (q (q (w 0xa5c009423b9b5a 0xbe4238823b0b9a 0x864123824901ee 0xb3a009c1490482) (w 0xa5e13b868f0a5a 0xe0654380ab0d0d 0x341f789570791 0x1cc0638c89024e)) (q (w 0x2854117853b000e 0x24ac2f9853d0a8a 0x100c07080ed0d0a 0x27405582cf03fa) (w 0xe044dd827705a2 0x1b2c09d8145150e 0x11dc347899b0d06 0x86416382ed08d6))) (q (q (w 0xe3e50a83648703 0xb40748b970d09 0x49400683ef0126 0x31c0398113024e) (w 0xe3c00381f503ee 0x4ec0a280ab013a 0xb4416786cb150e 0x1a3c4cd86831376)) (q (w 0xb1c176840301c2 0x33c4307402d84ee 0x1d941368725169a 0xb4049caf50ece) (w 0x7f416380f70702 0x8641238249046e 0xb600981490482 0x1ff2074cabd10ad)))) (q (q (q (w 0xe3c0c98ce5009a 0xb4416780a301d2 0x24c093c2770d1e 0x904009802d0856) (w 0x38412482470432 0x7f416382ed01ee 0x2e9c3f640138292 0x1cc085814b0fde)) (q (w 0xb4423581ad00ea 0x1a0c14b81f5000e 0xbb434782cf03fa 0x251436b85f504ee) (w 0x52400983410da6 0x2ddc17c82f701ee 0xb600983410da6 0x3a44dd8209024d))) (q (q (w 0xb42068b770127 0x7f417680f701c2 0x4c1a086d30292 0x3842e68126805b) (w 0x49e21582ed01ee 0x49c09dc92310c1 0x1b4c0fe8277005a 0xb60a480130682)) (q (w 0x49e4d089231389 0x9dc17680f708e6 0x244a0a5c2f905ee 0x179c47b89010d12) (w 0x36b4240814a835b 0xbb44cd802d06c2 0xd043698945035a 0x52e07b81490026)))))))) (q (q (q (q (q (q (q (w 0x52c5e28559024d 0xd846d682f705f2 0x6b4239899b005a 0x4c1a086d3128a) (w 0x9dc17680f70292 0x192c1b58a72824f 0x80c2aa81990c9e 0x199c0178049040e)) (q (w 0x824425414b8dc6 0x3a4101cabd03ef 0x3dc0d681271376 0xd043698b7705da) (w 0x52c37a41278026 0x20fa0a5cb4d072e 0x15c18441ad92e2 0xe5c0a586cd00b2))) (q (q (w 0xb3c05181db035a 0xb1c17680e105a2 0x15645e2405784ee 0x36ac489414b8902) (w 0x26ec02b85e710ae 0x24ac35c80f70b9a 0xd846d686d50692 0x52c1a086d3128a)) (q (w 0x10ac01681490026 0xd043698b77024e 0xdec457402d8026 0x37c0164057913a) (w 0x4c1a086d3128a 0x8044eb40138292 0x2cc3b386950246 0x514381402d8906)))) (q (q (q (w 0x120c07b802d0476 0x7140a482190026 0xdfc1f340138026 0x16411185a70b46) (w 0x1641118db8805b 0x49e29d81f880b3 0x5164578677114d 0x192c10380170409)) (q (w 0x1d6c3b380990d42 0xd8430b85fa8293 0x1d920a4c1491b5a 0x52e2a48dad038e) (w 0x4040ed818b0292 0x1a0c16882cf052e 0x7f413b868f028a 0x142425f41459336))) (q (q (w 0x12041d889170b4e 0x1a74103823f0722 0x1d043b387630d42 0x6000855100c2) (w 0x36b41b0854f0dd5 0x4040ed81490002 0x9dc02b82d1059e 0x1c5c1f981450aa2)) (q (w 0x64cd865105a6 0x206c030cc5f0ff1 0x46d341458bce 0x5c40b1899b16d2) (w 0x3dc0b4814502ea 0xcd417682f70b9a 0x14c437840018026 0x198c35e83f3038e))))) (q (q (q (q (w 0x169c00b83b10092 0x1a8434e8207040a 0x1d6c3b387630eca 0x6b610d82230aa2) (w 0x81c10280170091 0x4040d685f2838b 0x266c02b86cb05a2 0x24c2a88277058e)) (q (w 0x38417681fd028a 0xaac51f8b40835b 0x1dcc3bf8777179a 0x6e0a282770036) (w 0xdf425d80e3085d 0xb402c8ba90816 0x198c33286bd0df6 0x168c00b83b10092))) (q (q (w 0x1a7410382050b4e 0x1d8c38686a10636 0x15443ad87670ec2 0x1b2c2f9821b0446) (w 0x24c2a881ad0036 0x3dc07081450002 0x58c0b482c705da 0x4c19a817502e2)) (q (w 0x64435b400183fa 0x5240cc81a5040a 0xb3c08081db0296 0x266c13b805705a2) (w 0x6e31e84ee802f 0x2645b5852b1185 0x7140ed82cd0202 0x1d6c3b386a10d5e)))) (q (q (q (w 0x6c48985510be6 0x237422283ab0932 0x22bc48087f911ee 0x5c2f385e90bd6) (w 0x62438b866307e6 0xb4c33486570ca2 0x2f3462740179336 0x5a00dc5e71912)) (q (w 0xbb407b82f70b9a 0x5c40b1816902be 0x4009833502ea 0xb610189ba802f) (w 0xf9c0e286670dfd 0x168c2d3852b0762 0x1d9c3508207005a 0xd92016c7630d3a))) (q (q (w 0x7dc155829b024e 0x168c29580588093 0x199c0e286b90e8e 0x153c37583970df6) (w 0x15440168dad06c2 0xb3c4dd80e90092 0x7f413b82ed00ae 0x3a2016c21b0446)) (q (w 0xb436540498bce 0xbb402482c71336 0x12041da8406805b 0x25c400d87da80af) (w 0x100c16880a301d2 0x10ac176804904ee 0x400b80e1005a 0x5c40b1816901ee)))))) (q (q (q (q (q (w 0x6009833502ea 0x1fbc3cf8bcd1681 0x5e55b8277052a 0x5c3f68bcd0e71) (w 0x1c4200bc143156e 0x20e43fc8ab7179a 0x1c4200bc017005b 0x14c6358135013a)) (q (w 0x1fe446e80190932 0x17a42f589011072 0x28c4b840498bce 0xa4c4dd80e9052a) (w 0x3f202cc27705a2 0x12416880170856 0x407b815f02ea 0x9dc176801302d2))) (q (q (w 0x1e644d040018806 0x9ac02140139132 0x20a415383ef00a2 0x1cc093853b0536) (w 0x16742628aaf0c4a 0x20bc4b7882d103a 0x2d02021c10b04ee 0x14655b874d155e)) (q (w 0x2f3440e8d3d0de5 0xba407b80168127 0xbb400085cd05ce 0x2854003891e802f) (w 0x20b42628625045e 0x49414740e39406 0x1f6455b8726824b 0x8bc1b7412785ce)))) (q (q (q (w 0x38c4168043098a 0x322416782d1065e 0x24a021c81d04ee 0xb44021842b0146) (w 0x3dc070805104ee 0x2f3413b82e70bde 0x20bc55b87568087 0x10e1738bcd0086)) (q (w 0x5c02180590fb5 0x417480f701c2 0xbb407b802d05da 0x5e00082e705d2) (w 0x247c0f681250599 0x1ec448088390ff2 0x3dc00b85e70092 0xb9c174827705da))) (q (q (w 0x7d437940178002 0x9dc5e682cf05ce 0x9b40178648805b 0x29e4380870b0132) (w 0x208c3bd8c250ca6 0x62c03980750312 0xb4379877b000e 0xba419982f705f2)) (q (w 0x2f34080801705ce 0xbb400082d10216 0x2af440e402d84ee 0xb600082e7005a) (w 0x1bb41ac8b0b1431 0x15dc64982711552 0x2862017c0ab065e 0xbc6ca86ed1642))))) (q (q (q (q (w 0x2d0403183a90156 0x194c115847704ee 0x5c17382e9150e 0x7cc55b8bcd1912) (w 0xb44167802d03da 0x5e13b82ed0002 0xb617682e9024d 0xb44016809d150d)) (q (w 0x400b827705da 0x643398710802f 0x179c41c87f9005b 0x417482e7002e) (w 0x10c42e8400181ee 0x118c4d340178b82 0x10e65e8746805f 0x3102024c2770035))) (q (q (w 0xa5402487e705d2 0x3dc46d85e70806 0xf3c49184588093 0x124465827702ea) (w 0xeca000c2ed0002 0x1260f181e1184a 0x12410380570389 0x1a840b88da70cca)) (q (w 0x17cc3b0831b0ece 0x1262f9898f05ba 0x1464e28ce11341 0x164c02bc5c910a1) (w 0x214c2a8804880eb 0x20fc422824100ea 0x24ec3fe89c30efe 0x3632024c2dd0c5e)))) (q (q (q (w 0x95c0398b15009e 0x1d63c085950b22 0x3232049cc670ff9 0x24c5df853d0a96) (w 0x207403a8853049a 0x1f6c49d87fd0092 0x18bc16e884b1386 0x3fc26489350b02)) (q (w 0xa5431786210c3e 0x1f6c15e8c388093 0x9245d0807b0ffa 0x1b6c316834110a6) (w 0x17d425887670c42 0x21340ba8477130a 0xbbc02482dd108a 0x12617682f105e6))) (q (q (w 0x25c431084351355 0x21455e804880eb 0x3dc07440498002 0x404282ef0092) (w 0x2dc417f83888093 0x1d9c3b086db0d3e 0x10141c3407b8072 0x1b541a4869f148e)) (q (w 0x17cc29e894f0682 0x148c1ba807b0bea 0x210c547803910a2 0x2114429806507da) (w 0x18bc26a83ab0efe 0xcc0c6407b8ffa 0x36b42c589211342 0x1b4c36a89450d52))))))) (q (q (q (q (q (q (w 0x79c1a080af016a 0x211403d8093049a 0x1ff41d5877f107e 0x19454780568067) (w 0x8403e405790a6 0x2efc49783af0b06 0x863b386af0a82 0x14405a80e7184d)) (q (w 0xbcc16e87670042 0x1a8c19a89c305de 0x2682010c2f116d2 0x24c0108dad0b16) (w 0x212c019817100ae 0x18bc49d87fd08aa 0xbcc17882dd09aa 0xeac3bf883f108a))) (q (q (w 0x178c17785e5162a 0x299402440218092 0x207431685b88067 0x1ff45d08b7d10a6) (w 0x138c11b83db0066 0x1d9436d87250682 0x5d423b85f50ece 0x179458a8021109a)) (q (w 0xbbc16e80490bc6 0x25a2010c001010a 0x82019c2ab0c5e 0x111438a4021957a) (w 0xbbc6de885680a3 0x1242de802110e6 0x4a000c0f70002 0x179c43840139192)))) (q (q (q (w 0x121c66e40218bb6 0x180c674855d0093 0x27ec47a88f31942 0x129a02bc02119aa) (w 0x157466e407b84a6 0x33a46508603154e 0x23d4433862904ee 0x344b140938042)) (q (w 0x188413b80168133 0x24c04280178c5a 0x28e17680010042 0x14ec4b184cb00f5) (w 0x2fbc6518c6d0c0a 0x21bc13b82cf185e 0x28c488885311e6 0x15c01080f70806))) (q (q (w 0x1d202bc2ed0002 0x8417680930c5a 0x14ec04c407b8002 0x187c65086050996) (w 0x482049c2cf0c42 0x189c049409988f2 0x23cc43782770127 0x8402b807b1222)) (q (w 0x12202bc2ed0002 0x180c30282cf0a6e 0x9dc47a862b1942 0x401082ed052a) (w 0x206456c88c08093 0x447f822b00f7 0x298400a40498092 0xbb40498048802b))))) (q (q (q (q (w 0x15c13b80010042 0x14ec5538cdc8093 0x189c5f78ca30c0a 0xbb402488f5059e) (w 0x21413b80010042 0x23d414a88fe8093 0xaac06d897080af 0x28e31689348127)) (q (w 0x28c488809300f5 0x4176803311fe 0xbbc00088f510aa 0x189c03a40338092) (w 0x180c2998b1480f7 0x18842658ca30127 0x3dc2fe862717de 0x149c0cf81ca8147))) (q (q (w 0x3dc2fe807a815f 0x2c352407b8146 0xbb4177807a8147 0x212a03dc0330092) (w 0xbbc019807b17f6 0x172c48640338092 0x2af40008c6e8093 0x24627407b8066)) (q (w 0x180c2998cee816b 0x328404940db8c0a 0xbb45f7809381fe 0x34c07b85fd0c4e) (w 0x38c2c4884c81c7 0x188425880db0fb6 0xbb4069862717de 0x28a071c0f70bfa)))) (q (q (q (w 0x328429d80a38752 0x9dc61e82cf08c6 0x26cc049884c81cf 0x1f6c51486851256) (w 0x39c04282ef01b6 0x17f417686210c3e 0x2fec31380e301ee 0x29e0538c3c8127)) (q (w 0x123c06dc5330145 0x187c3028ca10c06 0x328406d860281c7 0x187c3028ab101b7) (w 0x15b425189e281cf 0xcc049807a81d3 0x206403488c08067 0x21c400b893b1222))) (q (q (w 0x187c42a858105de 0xcc199833100ea 0x230200bc2ed0002 0xefc281406990c6) (w 0x13fc3aa8ab5001a 0x241a03dc2771912 0x2f3c41b807b00d2 0x21c46918c7b1032)) (q (w 0x2444176885505de 0x2302034cabd0c5a 0x21c41158819115a 0x244403487f705b6) (w 0xbb402b80170c5a 0x5e00088f50066 0x15e55e82ef10a9 0x400b80698042)))))) (q (q (q (q (q (w 0x1ee3c784bc802f 0x21c413b80fd05a1 0x4176840300ae 0x403480170856) (w 0x15e31380e2802f 0xbb400b85fd04ee 0x15a034c08501ee 0x1db417680f70bfa)) (q (w 0x15e00b806905de 0x1a616d82ef0fb5 0x17f4049c62701cd 0x5e00b82ed01ee) (w 0x9dc13a80690109 0x5e0198057002e 0xce0e4803500f5 0x121c01acab511b9))) (q (q (w 0x9dc3028ca10c06 0x448a85fd05da 0x5c42b82ef10e6 0xd4301405781ee) (w 0x30f46c281131942 0xbb4201805704ee 0x21cc00089150bfa 0x3dc00b885705de)) (q (w 0xb6416d89cc806b 0xd649a803480af 0x1a60b480b30241 0x181a03dc129051d) (w 0x1ec61e40e39996 0x3fe13b891501fb 0x103c382896b0029 0xc6c369871f01e6)))) (q (q (q (w 0x1a434986910692 0x3fc3fc80b3002b 0x30f418c810108d6 0xbbc17b82f9010a) (w 0x30bc46d82ed10ae 0x5d400b89150c6a 0x3dc000803514aa 0x2aac41c4069957a)) (q (w 0xb6c17288dd10e6 0x24040718487092e 0x9dc07e40e38c0e 0x206c45688c281fb) (w 0x21cc07e87f90456 0x38c303885705de 0x30bc17685fd00d2 0x3dc00b89150c6a))) (q (q (w 0x1a655e8001006a 0x26dc071c2bd1035 0x20e461684f9033e 0x76c2c785791212) (w 0x32241678ab511ba 0x215c177808504ee 0x14f42fe82ed065e 0x5c48a8635185e)) (q (w 0x3dc000803514aa 0x5c03487f9157a 0x40400a40fd81ee 0xbdc17c8085187a) (w 0x236c176885705de 0x3dc0008017122a 0x2af423c80b302ea 0x295431a8c2f01fa))))) (q (q (q (q (w 0x400b8915006a 0x2804461401581ee 0x242441c822b1036 0x2ad446e858f0af2) (w 0xbbc43982771912 0x24542fe82ed10ae 0x14f407b8001002e 0x3dc00b87f9157a)) (q (w 0xfec2e7843a81fb 0x28444b688dd136e 0x9dc55a8abd0af2 0xb944398839187a) (w 0x18d461780fd05b6 0xbb407080150c6e 0x5c48a806911ee 0x5601a80f70002))) (q (q (w 0x215c17780a710e5 0x2af448a82ed0806 0x10ac07b8001002e 0x252c4264001802a) (w 0x5e000894a802b 0x17ca01ac24f0ecd 0x1940284069929a 0x203c15e8c44814f)) (q (w 0xfe00b803e81fb 0x204207ec0fd08aa 0x18b460c8633014e 0x24ec2e687fc814f) (w 0x2af407e803f0c5e 0x115400b87ee807f 0x173401f80fd8fda 0xa6a07fc03f0fb6)))) (q (q (q (w 0x252c3f74101863a 0x401f80ff18ea 0x348c18f891e807f 0x6439c80bb021e) (w 0x172c47840ff8f36 0x1940288a8f1096 0x1472028c62f01c2 0xce436989450cd6)) (q (w 0x14422a88f3049a 0x14601f80010806 0x36d2085c5931a2d 0x42c2e8410f802e) (w 0x43c00a410b8c5a 0x179c08580158002 0x9a42b886aa821f 0x336c49282310b6e))) (q (q (w 0x178c311850f146e 0x2a3c0858d150866 0x5431685d10b26 0x4197810f1296) (w 0x5c47640158382 0x2bec6d48386821f 0xd4445c80390a56 0x153c6d686f50dca)) (q (w 0x1aa434f869d0b16 0x1b4c36a86d7128a 0x32cc6da83390a0e 0x5c44e88cb11fa) (w 0x1b4a092c1c10002 0x21419c82770276 0x214c4268ba1049a 0x540008125024f))))))))) (q (q (q (q (q (q (q (q (w 0x3f401f8051021e 0x1465478b84802b 0x352a07ec42b00ca 0x1b1c36989450cd6) (w 0x100c07e85cd10a6 0x3f600a803f0002 0x384087c44f0ba1 0x18b42158403024b)) (q (w 0x4a42e681268253 0x5401f800101fa 0x1945478a8a802b 0x179c18e8074807f) (w 0x5655e801480eb 0x302a07ec45515b5 0x3702093c85500ca 0xe443b890706be))) (q (q (w 0x34c40c84031182 0x3f442a412990aa 0x14fc5e4835081fb 0x14941af8a590706) (w 0x32ac2838877120e 0x23041ef8a6108da 0x1a7c39285cd08ea 0x1b4c36a86d91396)) (q (w 0x206460c89110676 0x22ac46b80010806 0x3f447f817510aa 0x2f7c19b413b802a) (w 0x1744085844e8287 0x3f420180e11956 0x3dc00a830f0c5a 0xfc44e78214828b)))) (q (q (q (w 0x231c11885b704d2 0x178c492850f146e 0x3454219810b0c46 0x17442c98a8f089e) (w 0x100c19780e11956 0x5140a4c62d0382 0x4ec00a87f701fa 0x3f447f813b14ee)) (q (w 0x280200ac0150002 0x148444940fd8a9a 0x5655e80148277 0x101a032c065151d) (w 0x34b401f41459866 0xfe07b862b0f0e 0x37220a5c62b1275 0x57e31587d91946))) (q (q (w 0x21dc3f880fd0fc9 0x1fd4201814b0fae 0x18ac3c3815f007e 0x5401fc0f70bfa) (w 0x1cdc1aa8a8e8297 0x1574005800d0b96 0x3a46748603091e 0x2d72074c629190e)) (q (w 0xcec0c5c6d90e4a 0x202c56c86ec834b 0x158466d800d0016 0x123c650860315a6) (w 0x6b607b85fd0c0a 0x343c0ba85330349 0x449d81ad11f2 0x123c2358ca10c06))))) (q (q (q (q (w 0x69607b85fd0c0a 0x5d401c84611069 0x71647e881715d6 0x14f4408892d1989) (w 0x2b6407e8d0c838f 0x40e28cb1038e 0x62c65640fd89e2 0x202c66281750a66)) (q (w 0x11ac07b85fd1022 0x5d44c68b7a8317 0x14cc30e84b11172 0x3dc2fe81fd0afa) (w 0x2d720e2c24d09e2 0x1a7439285a30b02 0x5d45bd86d70db2 0x93429381c51a1a))) (q (q (w 0x24ec07e88bf0316 0x11ac247853d034a 0x3a430286031942 0x3a600a80f70bfa) (w 0x52c07486270029 0x133c21889aa81d3 0xc9406d861d0b82 0x17f430280e7091e)) (q (w 0x3a4313827501ee 0x2412074c0150296 0x3f656988cf0aba 0x62e66d855d11f9) (w 0x17343f9810b0fd9 0x3dc00a85fd0b96 0x1f920d2c7db0fea 0x69449d87d715b2)))) (q (q (q (w 0x3a431389350fde 0xf4a00ac0150296 0x124427685af0776 0x3a64fe84c5124a) (w 0x53c2488235064d 0x3a64fe84c501d2 0x21540a5cdb30675 0x3a607489e2829f)) (q (w 0x20620d2c45d0b81 0x246c47741c58296 0x213a0e3c8b7101e 0x173442187fd1236) (w 0x24ec43b8455038e 0x31d431780150806 0x42e5814e8393 0x24320a7c01502d2))) (q (q (w 0x23020f1c8fb002e 0x78a0f3c8b9002e 0x50a0a7c1c9029e 0xe429181ab0482) (w 0xcda0a1c8131062 0x1c1c36d893103fe 0x146c1af87fb0e16 0x5a40008b2314a2)) (q (w 0x50c42741e38166 0x5a40008cb503c6 0x240c59188fa8287 0x22f20a1c143102a) (w 0x249c63481431272 0x5407b814f0bfa 0x36820a1cc190392 0x23fc36c8c2f08f2)))))) (q (q (q (q (q (w 0x189c19d814b03ce 0x540b4800101ee 0x263419d414f8392 0x50c0a7893a83c7) (w 0x23fc589891083e7 0x5a40a581c503ce 0x36dc47e41c58002 0x78a0f3c8b91022)) (q (w 0x314425881e708f2 0x5a4000814f038a 0x7cc0a181c9002a 0x2fcc519833a8287) (w 0x7160b4885511ea 0x336c36a8caf0b6d 0x42c5d585e30692 0x164c0538d151172))) (q (q (w 0x5a400080e10c5a 0x10ac0a181c9002a 0x53c49d81e6814f 0x29e0e48015014e) (w 0x50e0b480011619 0x2cda053c015014e 0x72405380150286 0x50e3168935014f)) (q (w 0x40a58a550ba5 0xaac07b801502d2 0x152c5e2414f814e 0x78e6e888c08393) (w 0x24d43138c2f0676 0x52c23c80a701ee 0x540b48143029e 0x113c4d540158002)))) (q (q (q (w 0x251c2fd40a78c5a 0x1cc4ff8aee8287 0x7440d480cc8297 0x5467d414f831a) (w 0x1fe40d6890883cf 0x230c53380390f52 0xcdc36a83490d52 0x31a440d88390482)) (q (w 0x24542fe863514be 0x79c4808175002e 0x5e07b80150002 0x69e0d38da70c9d) (w 0x372c2b2848711b9 0x69c0e841ad8c0a 0x1ebc2958039031a 0x93407b88af11b6))) (q (q (w 0x36b437583971186 0xd24354854f0b16 0x1b1c36986d5128a 0x2b9452a89951036) (w 0x22bc46d800110ae 0x5407b80171226 0xe458e418d89aa 0x1114582818c834f)) (q (w 0x215c28a8cb8831b 0x63447b80e10b9a 0x69a0f3c01501ee 0x215c15588c30a56) (w 0x436386d50b9a 0x206c126818d11ee 0x3dc00b891303ce 0x161c298418d802a))))) (q (q (q (q (w 0x12c1b5854703be 0x197c33286e10dd6 0x115c008803d0b1a 0x2ce40bb8a61081e) (w 0x264091897501e6 0x22bc46d80b308f2 0x1a4436880f7002a 0x1b541a486d31256)) (q (w 0xcec36c872508ea 0x70403081750002 0x63448080171226 0x230a008c0f7002a) (w 0x244c008881b15b2 0x3dc0c68901002e 0xb441c4011802a 0x1940df8d9a802b))) (q (q (w 0x5d44358a46802f 0x16201ec923005b 0x2142f38017063a 0x38417482e705ba) (w 0x5e26a801101ee 0x5e00b8dab024d 0xb9c501803d104d 0x1b1414c404b8022)) (q (w 0x1d5c01c81ab0152 0x6445c88fb16de 0xf454886ec80b3 0xba4000801900b2) (w 0x1f9202cc2770022 0xba402c87ef007a 0x12c6cc82770022 0xba400b810b07ca)))) (q (q (q (w 0x21413b85e705ce 0xf60088c1905ba 0x3843168403021d 0x29a01ec017007a) (w 0x214316803d00ea 0x4420180e105ba 0x42c024403d802e 0x100c09285e710aa)) (q (w 0x5243fb40498c5a 0x2064024808505b6 0x5c01e80111832 0x2c4c4134017957a) (w 0x440008a03106a 0x2ec01686ec807b 0x3504008402d8156 0x12e6d287ee8093))) (q (q (w 0x64016c02d150d 0x1fd458987e480b3 0x12c02c80618002 0xba422a8049007a) (w 0x3fa025c01105ce 0x25fc6cd8a090b9a 0x16600882e705d2 0x4400c82e91b45)) (q (w 0xb9c01e8019005a 0x1843f7402d8022 0x441748049005a 0xb74042804b00b2) (w 0xb655e80170022 0x115447a893b0251 0x206201ec2770c5e 0xf447f822b0742))))))) (q (q (q (q (q (q (w 0x367201ec9110002 0xe8447f4049857a 0x244440c800108aa 0x21416d804918e2) (w 0xb400b8011007a 0x18a44e44017957a 0xf64de84a6805b 0x5c024c6271275)) (q (w 0x28c03d82f48097 0x123c3018ca304ee 0x189c07b85fd0c0a 0x157441a4059802e) (w 0x34fa030caeb15da 0x331468680611626 0x402c808505b2 0x46c3018ca30096))) (q (q (w 0x189c302848f0342 0x5c07b85fd0022 0x328c22a803c80b3 0xf613b86270c0a) (w 0xfc63185cd038d 0xf418e86271076 0x12c02c82770126 0x4400b80f70bfa)) (q (w 0x113c4f6403f8806 0x100c070803d007e 0x3dc00b85fd00b2 0xcfc423861c807b) (w 0x2c5c126852708b6 0x1f5c3fa87f10fd2 0x31a44dc856502be 0x21441282d905b6)))) (q (q (q (w 0x1814651804b0002 0x4431386030a7a 0x16407b80170bfa 0x20c0994017807a) (w 0xb743ee403d826e 0x1334067403f85d2 0x85c02780728097 0x2454173801480b3)) (q (w 0x5600b80f70022 0x5cc3028cff0c05 0xe64041c63500f7 0x317c0d0881b1202) (w 0x5c00080150bfa 0x2ec388401581ee 0x18dc0d68d388133 0x24541728839061e))) (q (q (w 0x4400a87f905d2 0x206a053c0f7002e 0x8ac489807180e2 0xc3c48a800118d2) (w 0x44172883905d2 0x543fc80a71202 0x30ba00ac01701ee 0x317c0418a5500e2)) (q (w 0x15c16d87f90002 0x21cc16e89150bfa 0x3dc00b8011002a 0x46640880c8003) (w 0x400ac2bd1929 0x15e5e18810802f 0x2f1a038c62f1801 0x15c40640838882))))) (q (q (q (q (w 0x4200bc001002e 0x461778085002a 0x203460c80df11cd 0x22c46a9828c814f) (w 0x2a606282bd1546 0x33642f18bdd0b81 0xfd44348427091a 0x2a43bc880f0886)) (q (w 0x306440940a9818a 0x2a42f98555153e 0x1b4c4a280a70b9a 0x440ba82e70676) (w 0x31ec40c40118002 0x543fd40118022 0x4600b80010022 0x31415e876d0519))) (q (q (w 0x4400088490ffa 0x5e2ed86008023 0x181425082fb1019 0x400885db0c4e) (w 0xf7c28f85aa8023 0x9bc0d78b42814f 0x306c13a81b3133e 0x44000832f0562)) (q (w 0x45e0880c819f 0x287a008c011019e 0x33e17281690492 0x3fe470844311d9) (w 0x1702087cc0311fd 0xa42091c5e704ee 0x239c15e804d0aa6 0x1fba092c0011832)))) (q (q (q (w 0x33a093c7eb1786 0x1c441740cf8aa2 0x415e80cf1056 0x23a452a810e819f) (w 0x182c0008127019e 0x32c28687f2819f 0x16ac2d3851f0b02 0xaf434e87e507be)) (q (w 0x15441248cad0dae 0x1fac3fb87d905ce 0x50c656410f8002 0x13fc41841278aa2) (w 0x209c191853d0a96 0x4a6174847f024e 0x23a415e8aa318e1 0xf0c2bf41378002))) (q (q (w 0x43c09481368287 0x33e0088125019e 0x5a087c44313d9 0x33a00bc5671776) (w 0x110c2e840cf8092 0x205c3168d0b024b 0x15a094c001101a 0x1b4c4a285fb08fe)) (q (w 0x203409485510cda 0x1f5c3fd82e50002 0x304a02bc011019e 0x2032094c3df0cde) (w 0x1872087c001021e 0x122c19084cf01b6 0x9dc5f586050126 0x342a049c6270bb6)))))) (q (q (q (q (q (w 0x33c02b8819021e 0x23e047818480af 0x49a067c3d500ad 0xc8a06dc2e508fe) (w 0x24d402b410f8a96 0x204406d881680af 0x33c3eb87fb1032 0x15c313862f0c5a)) (q (w 0x251c6b340118022 0x34aa02bc2ef16be 0x179c13b8a87156e 0x33e17682ef010a) (w 0x1baa06dc44109d5 0x11ec019871303ca 0x2ce42718317097a 0x1c9416582c901e6))) (q (q (w 0x1b5436c86c90692 0xf7c08f833b0da2 0x22d42e989ad02ea 0x22543ca88c50856) (w 0x237a019c2ef0002 0x401980f38b9a 0x41e08383408067 0x41a08fc54b11c5)) (q (w 0xd2434889450daa 0x25c406480ed0d0a 0x3b60b482ed05e6 0x311c0428033165d) (w 0xaf460c822b11ce 0x23a440680010c16 0x2a3440640338002 0x401980ab020f)))) (q (q (q (w 0x210c087884e8067 0xc8a09bc7db10a6 0x214c42181370d7e 0x11fc53041378fb6) (w 0x17343f688f3116e 0xbbc19d86d90e4a 0x2c5c2eb8b4f026e 0x2f0c15e8c19002a)) (q (w 0x8ac042885f1712 0x71209bc0330002 0x1fdc47f82db1546 0x5403880cf010a) (w 0x1eb442a82bd0456 0xcc00881370002 0x540558a8c802b 0x1a7c1c44015957a))) (q (q (w 0x259c69a41378daa 0x2a1c64080bf1a56 0xcc008814984ee 0x57e00a85e70ef2) (w 0x1f5a0b9c62d0ba1 0x1b4c05489451a76 0x102440881750676 0x110c215881905ba)) (q (w 0x543fe82ef0066 0x492054c15f010a 0xf8c40841778c5a 0x297419d87d702ea) (w 0x205c33587670db6 0xbbc054881302ee 0x57c04282dd0ffa 0xfd422180151032))))) (q (q (q (q (w 0xcc2218b050066 0x543fe813d0153 0x3c4058858c827b 0x94406480ed14c2) (w 0xbb4178807f12e2 0x1c943848b7b09c6 0x1d9425b86db04da 0x11fc5af89850ece)) (q (w 0x1c43eb8811162e 0x440fe82ab1782 0x1ddc40188090066 0x20640af808505ba) (w 0x4f400a80a9101e 0x36046648602802b 0x12602480148067 0xaf45f382671519))) (q (q (w 0x202a03fc6270bb6 0x180c30285650916 0x2a631385db1946 0x4400a8049101a) (w 0x53404740118002 0xfd421d80db09ce 0x1ca024c441098a 0x18744928159046a)) (q (w 0x12424285e313f6 0x10ec66883e30246 0x12622084c507ea 0xa7a047c13f1985) (w 0x36e13a8b410556 0x222c41082e110b1 0x90426e40ed9136 0x5362ed86068247)))) (q (q (q (w 0x2214410819f1001 0x6162aa84f682bf 0x63607b86391041 0x2ba0d0c0bf150d) (w 0x177c5b040af848a 0x8120d3c6090c0a 0x24cc0d6c1dd0472 0x1d9c34a86a1008a)) (q (w 0x11fc16f85550bf2 0x110c51241af82d6 0x6fe39788748367 0x2a820e2c44306f1) (w 0x71e30486050bbe 0x1f520efc44b17cd 0x79607b88eb0002 0xd020f3c2bf167d))) (q (q (w 0x34a20f9c16f05ca 0x5d409441f58916 0xd7c28188848253 0x1bf20fbc35910f2) (w 0x7dc20741f98dc6 0x120c54080b30906 0x154417585fa83ef 0xb8c6a287de83ff)) (q (w 0x17cc100c9b710b2 0xafc1004203857e 0x81e15f893e8403 0x2222104c2bf0e59) (w 0x80454442199836 0x86e59f888c8403 0x340c44381b90565 0x86c30585c319ea)))))))) (q (q (q (q (q (q (w 0xc6c3b082011116 0x9e4104888314a2 0x30405c87df0e96 0x80644282bf0156) (w 0x340c22382750111 0x79c044c2bf19ea 0x80c2a582188437 0x11dc203831b0ec2)) (q (w 0x220c044821b1116 0x82443c835f057e 0x303c44288790402 0x2244c4887e8113) (w 0x145c084873e8113 0x8062e28c168213 0x2af4444862d1a05 0x8264b38cd88407))) (q (q (w 0xb4210cc47f1601 0xb8c0fb421b813a 0x24ec40041f78fbe 0x34c5d780390447) (w 0x2243de883d06be 0x303c552887e845f 0x2a9444442319112 0x80c55e822e8477)) (q (w 0x21fc11888850156 0x8be1018ae70476 0x11ac23b8ce91115 0x19ec1f088868463) (w 0x8c452687070b96 0x2ac0bb887f06be 0x14a41178883107a 0x222449d88010072)))) (q (q (q (w 0x8c604487bd0406 0x8c286830701f5 0xe2c1c384d706e6 0x221c5238af302ca) (w 0x172c3b4826d0cf6 0x14a4380870b0e0e 0x222a011c35f0072 0x29342358477034e)) (q (w 0x8bc44180ab0046 0x10ac04487bd107a 0x2234101893b1002 0x80c092887f0462) (w 0x80c49a402393aa 0x3ee6a680238046 0x3ec2e8841f1109 0x8e43c82030046))) (q (q (w 0xb4207dc2030ba1 0x27fc0a5862102ae 0x5964d485f68297 0x24d40d3c5cb1079) (w 0x148c6dd422f8406 0x113c0858d028463 0x222420184d50112 0x8bc443802315c2)) (q (w 0x8e07d8203126a 0x170207dc43306f1 0x174211dc5d10822 0x8bc4434017802e) (w 0x91e2c98c52845f 0x2a52011c0231105 0x174c155883d00ca 0x8e011822f1112))))) (q (q (q (q (w 0x8c43f812513a9 0x1d2a011c5d30556 0xd6461140658ce6 0x1964207422f8a06) (w 0x120c2f887650166 0x8e1018022849f 0x80e2bb85630eb1 0x94654a8bcb1079)) (q (w 0xddc2e286551101 0xde2129c089111a 0x8c2ce82a104a2 0x27b43df8b0504a6) (w 0x82c1da84fa84a3 0xd5c21142538aae 0xea4006800b06a6 0x9a62ed8a0684cf))) (q (q (w 0x175a135c2c30bb1 0xa56225826f8586 0x7fa14bc2c31445 0x118c53a41ff88fe) (w 0x6640ce89208543 0xb4e4e58bb28567 0x74c09f821f00f1 0x1abc36d83390396)) (q (w 0x4fe00887ce80f3 0x72e16589610be5 0x13d216fc27b0e6d 0x242c1af85250a96) (w 0x240c23b8c1b117a 0xbd618284b285e3 0x5b20d7c19f035d 0x40c165416d8bde)))) (q (q (q (w 0xb2e2b28cd68207 0xb7e4d182df0511 0x22a206fc2e101bd 0xae416f42f78aa2) (w 0xb7443b82f085bf 0x291447d82bf10da 0x3dc48780010f9e 0xbc647282df110e)) (q (w 0xafc1788b3f1219 0x243c47280010f9e 0xbc616f888701ee 0x22f454b824d17ad) (w 0x24ec4c488150f9e 0xbc455e885105de 0xb7c443886d05b6 0xbe429e860285f3))) (q (q (w 0x189c17880171216 0x221c07b890f0bb6 0x1a0445e42f985be 0x308419e86d70d3a) (w 0x2af442882ef1066 0x240c43682db02de 0xbe616f888705f2 0x180c651848b0595)) (q (w 0x176c31382f10c0a 0xb7c44380f7121e 0x27dc17c87f28597 0x23c40bb84431216) (w 0xbc455e88510b9a 0xb7c44380f7121e 0x3a45aa42cb8596 0x176c16588fb0926)))))) (q (q (q (w 0x243c55e88510c4e 0xbc416f888701ee 0x3754339873681d3 0x34ec3f942cb85e2) (w 0x1c2436989450596 0x3a448682dd05de 0xb7c44387cf10da 0x122074cabd10a2)) (q (w 0x3a447d8b550c5e 0x3dc4878abd10a2 0x262416f888705e2 0x9dc5fb404985e2) (w 0x221c07b890f0bce 0x2a12074c04905be 0x5a412082cb8072 0x1f3c09f88bd01a6))) (q (q (w 0x243c55e8851148a 0x23c416f888701ee 0x90416588bc827f 0x2af4428813d01a6) (w 0x4fc47d816f11e2 0x524419890d05ce 0x3a407b890f0bce 0x32043f982df110e)) (w 0x26243e780490f4a 0x243c02480e90126 0x24e16f888701ee 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,1744450650320982405170890815881220),(5,128657491853459),(6,128657491853475),(7,131952268165232),(8,140192094945305),(9,529870376669163829950157144080),(10,1148556447806980121),(11,9445881522748665929941),(12,102815948365981),(13,77076917161763744733610141),(16,140204577882170),(17,12885819456),(18,65288783417701809146478736),(22,1148557009979580589),(23,122606016749714),(24,66498742336053757865033852),(25,77380587633854030900600916),(26,14056927926662860341289),(29,9740205143287027277828),(30,990878240020267153),(31,837755300987019325),(32,16980418772),(33,202868284817468),(34,742796666782169733297973993489),(36,15436562534),(37,77078245363381793302241437),(38,1384611),(40,1148550410493542582),(42,8117486221324723634324),(43,4612122903329330618397),(44,71333117394898520592588934),(48,1139541012483276844),(50,105563989188672),(51,4868253727655068799777709921271948),(52,4612172442925433061408),(55,1080969475564830879),(56,140202833780920),(57,95668115996806),(58,1153061706769326263),(59,23576857594766550171230217),(60,4828252908898837158861699840469568119355179032),(61,77380624540873872486146174),(62,3300651862799550348130901652447504217611141126),(63,140204712829097),(64,1062181872851422762905601449992),(65,1148541614467752134),(66,1523770),(67,1153054011127341201),(68,12886155328),(69,563003286044024861),(71,1261042532360593416),(72,1153054011731837073),(73,15436783718),(76,1144003376331268222),(81,1126028564334477490),(82,77682339423856783353233555),(83,111225344855151933546635312),(84,9408979005407195627560),(87,10920981453922304860198),(90,9224353939235515285667),(94,66498890031626627358892166),(101,14295818424),(102,1764762774112797123438590556241924),(103,77076880092604417333256247),(104,100616455266454),(106,1744480358463926014094042604896262),(107,10256777044239291965458),(108,13134644787066249257001),(109,137451235721362),(110,819742003801809042),(111,1711436585461309485),(113,139650392899624),(114,1035927981732987047),(115,9445881522749269590194),(117,14056563113100126093320),(118,1135012671697289277),(121,117661971939383),(123,1040449),(124,140754468954238),(125,14967054535),(126,1139541012483276900),(127,1008925619985760340),(128,9408681751889541742758),(129,11584834534455803895837),(131,116558165344296),(132,633902377806125288379517304994),(133,1148555360108077271),(134,9445881521099398504607),(135,309519165702428374188352053273),(138,995415926722871430),(142,12986944721039938265109),(143,8412670129459619012692),(145,1080956273908129837),(146,17181630677),(147,309519165554831899202492407833),(148,500938184576119988632830755979396582342681),(152,6383294111765882896529),(155,11843278113668143300616),(157,13134590743870720811049),(161,9298240007368016109740),(162,12544939030732100771908),(163,1585320401322631191),(164,1126017017381757062),(165,633902378359572640539494973574),(166,140204713017564),(167,27038940069582819687243708848268124998504821096452),(169,12544240880419002884121),(170,75565907348601459046580370),(173,534855084482612888824553070738),(175,8412580083309285474341),(176,703177749821822150881258446868),(178,105565129965632),(182,636377654011996476981967519785),(185,17114734808),(187,140203907539157),(188,279804977834492407918379769892),(194,13134644787616005070884),(195,1008911880453062808),(196,14462598659850004201478),(197,76473302856242410617176160),(198,1157564203998896172),(200,1860009738398629923),(205,13134568226422339739683),(208,14295720083),(210,137453786325170),(211,105565330923584),(214,742796666782232786991896141860),(215,11419107861322724522003086430493069305592831705094),(216,127006881947811),(217,120960709206212),(221,819750800968704162),(222,1035923583082487970),(223,1896077572308312105),(226,14564368583),(227,1153060607593128099),(228,309519165702405851792168845344),(229,4612172441276031393818),(231,89464347821972611783745544),(234,100617126486182),(235,2150185509078721673959301611405318),(236,1878069771338743868),(239,1148557007496085657),(241,97025594741595623595409440),(242,139652205051969),(243,17114833049),(249,11806353092075317469213),(250,9335106465120168116248),(251,58034195288649884726943769),(252,2761029),(255,14020088508101597437981),(256,141294761074752),(257,8744788135112649056320),(259,14295646361),(260,9224426005075957686450),(268,14020556889059913859101),(269,9224227823600259997843),(273,140750373781544),(276,1144046262788374705),(277,1532073),(278,34155881083312061513179161),(279,567010694132073417445858476040),(280,89464311009550906924777497),(285,1153058957856121010),(287,1582216129874555527191914881269764),(291,9445881516150924730551),(295,4612172453920951738393),(296,9335083944373252522048),(297,7221280614359363798183568682098724),(299,1085464828586475654),(300,1085473624947933318),(302,812112846981141677038440226837),(305,9445818439364708245664),(306,105015240040582),(307,8634067138275356352716),(308,17114833116),(309,140751985451161),(310,3547417),(311,14497095833),(313,140204578537530),(330,14295769241),(331,16174817433),(334,9335106465120168443968),(335,101167352135815),(336,122608030015634),(342,17181450423),(343,207996898847158477818741964804),(345,17614096554156082120578501895277133830),(347,12953297049),(358,104466155389082),(361,15385147564608570368041),(363,77076917049169904617586839),(367,15436619878),(378,11585127267880887640093),(379,111225787599528249327460393),(382,12214657103),(384,3023177),(385,9371810715761507786807),(390,869299743993495686),(392,1148524020402372762),(394,1148524020670529670),(397,3449173),(401,309519165960682791220285775897),(405,92366560895079),(406,1144019321196298385),(420,3449113),(421,5192925790412318415673821322543249),(425,108312768168070),(426,13355991186),(427,116009349562502),(429,2048704128861886609078791503609881),(430,77380587633856782364270776),(435,37782916796561984982482973),(436,11953868503918762827780),(440,1026939476592181396),(443,1884359),(444,1753287),(450,1153061709319676061),(461,112710814679174),(465,120407396073606),(466,129203489095814),(476,140754468610253),(489,131955422757008),(490,1499305),(491,1144037465621479582),(492,101166613676076),(499,12396644407632368042000),(501,257522055946651336867326459912),(511,16779010195),(512,954825249919762513),(527,125908645748885),(552,11806479192865823391789),(564,12987079838376621506589),(596,1135030266232471708),(598,1135036313546424476),(599,140203907670182),(602,1603389776487841893),(604,1585389679212765216),(607,13503584176538450182190),(615,1008928926708973726),(616,1080995317913796782),(617,1581234),(621,2292152473993411412333976445231129),(640,125908377247917),(652,11806353092076055748637),(706,7896035226495579562136),(711,1139548160047816861),(715,89070643503128),(716,37782326356633139330547744),(717,1144046262788374702),(719,65289927305006456155340949),(720,972894630655230105),(726,1008923425392205920),(763,105565130080320),(766,139105066270805),(767,89464237222583958203867144),(774,1040432131183288470),(776,1040435979809603753),(780,77682892722613247452635286),(802,5071196683769042097880036061577372),(803,121506639339669),(804,14499438098204019703812),(806,13134563722822712401961),(812,3514709),(813,139105066459262),(816,101165942677528),(820,14351918195407746891782),(821,1711436585461653564),(824,77380587638373576600649752),(825,1286291),(826,1053962173800874068),(830,3219733),(832,111225344823623436009480237),(837,309517654618958859791048974396),(838,12986944727638283100185),(840,3416349),(842,3547421),(843,794791661212995920788770365481),(844,4612194980716792684617),(845,1507386),(846,3481969),(847,3449161),(848,3547437),(852,3449129),(853,1062962223612510365),(855,3547433),(856,3186987),(857,3219755),(860,3416365),(861,2535558722512516134796365530431500),(863,1876077),(864,96718677764131256136867865),(867,11806425149670295044137),(868,3383611),(871,10872832079),(877,3547457),(878,3006801),(881,3252549),(883,11342684313),(884,34155881060794063846449222),(886,10872832072),(889,94568872820780),(890,14610298737421724516418),(891,12953395348),(900,11806353092076257116185),(903,1080965076511563888),(904,139648849559678),(908,125355198398564),(910,17114529985),(913,4612172460519766851664),(914,3514721),(915,89070912028700),(917,14295695517),(919,3449189),(920,869292046472691846),(924,117658617004118),(925,116559105376340),(926,1974465),(930,14295572633),(933,105563989098560),(934,100066430959670),(937,89070643593240),(938,138549337931900),(939,123156175143008),(940,1053962173263904832),(942,14056927944257059758112),(943,9298149886439818182740),(949,8117526748223207784582),(950,1466422),(952,9445872497405522714708),(954,9335106465116342353948),(958,9298212976966775767068),(961,2089153),(962,1134990673343651864),(964,1031443625975152818),(965,1067479014090604588),(966,138552961630248),(968,141294761148480),(969,140203505017030),(971,99136086609449551411879961),(976,564532698138107373520033136656),(977,1589788262325731336),(980,89464237222574612355031048),(994,1139548708125474840),(996,126458199736344),(1008,386269332112014665571836854288),(1009,16980517080),(1023,12953264275),(1026,2072769),(1042,837764099160416317),(1044,1053962173263740972),(1056,812148815586628399219605733401),(1069,17181450409),(1070,15369609357),(1073,34155881083312061513310249),(1076,120960709206164),(1082,1603343596529229865),(1083,1876180),(1086,9335119974268373672000),(1096,12349284380),(1099,819684821747048457),(1103,117659959230488),(1105,131953811390528),(1106,10957874945921974403120),(1108,111225344855152482161369129),(1110,34155733455309677091069977),(1112,12349317267),(1126,193520556802127),(1128,309519165702284251852175548441),(1130,1080992568060772464),(1132,66498963701488990584733843),(1134,1144042962843959422),(1163,309519165960714326864380264496),(1164,1531279404817883209),(1166,1769641),(1169,1458197),(1172,2629929),(1173,3416405),(1178,2097335),(1179,479164099986066680690411536419840562765844),(1180,12214657096),(1181,2097321),(1182,16778936503),(1184,14295687321),(1185,17181614233),(1186,3416445),(1188,176480005619772),(1192,119307279974472),(1193,16175112365),(1194,2097305),(1196,2097345),(1197,14295646365),(1198,1582191373794443236556237485244420),(1203,137453652058290),(1205,96718234826097956214775833),(1208,12752183446),(1209,1507511),(1211,14429913241),(1212,14295695507),(1213,3121521),(1214,1144046262251462854),(1216,2892117),(1217,194072191664188),(1219,14295695513),(1220,1745049),(1221,2892097),(1224,140754603188460),(1225,1153060607123234942),(1227,15772459181),(1228,125908645748947),(1230,64684320575458385446764690),(1231,1499284),(1233,1507491),(1234,140751918506168),(1236,1335444),(1237,17181638839),(1238,1157541660923265108),(1239,2056376),(1240,954858789118541908),(1243,1532088),(1244,1153060609606852781),(1246,140202431144114),(1247,12349284499),(1251,990912329042010260),(1253,3416421),(1256,117660629598263),(1257,99135754568056224639950865),(1258,117660630564928),(1259,4612172453920414867481),(1260,4612194980717128228937),(1261,139650191573079),(1262,15369535597),(1263,1711436584656011309),(1264,96716463916148333144834080),(1266,117659287347244),(1268,75564763609927145485369478),(1271,309519165554800378403080085529),(1273,15368822853),(1274,1148520721666203798),(1276,139104060408027),(1279,1148522920890466438),(1281,9298167914030587977789),(1285,111225861386506744732852297),(1286,137451705688218),(1287,9482765981148183789652),(1290,131403183644834),(1291,132506923606212),(1292,84628386370172851560062996),(1293,1148522920622030982),(1294,1139531116543770772),(1296,309519165960682786822239363097),(1297,16174817464),(1299,1878060425221546020),(1301,959355791273533464),(1302,4612172442925231693872),(1303,71335257415371104779002013),(1304,1148524019462701190),(1306,3514649),(1308,1062962223813861533),(1309,99135754491495030974652441),(1310,89464347790447414392070149),(1311,855785096552456355),(1312,16980418765),(1315,10330505466592283009044),(1316,84628386370159656615223316),(1317,140751918268569),(1318,12544240884268099248148),(1319,17181638849),(1320,102762421346442267177754644),(1321,107598567396306945705582628),(1322,141295700901984),(1323,77380661164109753815924870),(1325,37783101282034713646039088),(1328,12987016787981905764384),(1329,7859141735599112912920),(1332,3579091739247865626692),(1333,257511175429753319072771342344),(1334,16980123832),(1336,139650191573095),(1341,8449590665596907053196),(1343,118761551593620),(1345,563003285440004116),(1346,19647258394216945212899336),(1347,1532052),(1348,1711436584387575837),(1349,126456052285468),(1350,1384596),(1351,140203907670214),(1352,137453383336083),(1353,1067479020399337635),(1354,139650862153783),(1356,837765198806908986),(1358,111225344855152483302449200),(1359,1080989263283986477),(1361,14430150840),(1363,995415926924337330),(1366,563000536660934676),(1369,1058443780578132131),(1370,1067482317055287474),(1372,1058471818326024355),(1373,89464348038150891455676424),(1374,183),(1375,1507475),(1376,100065759518744),(1377,864753257909059625),(1378,16778936483),(1379,138550814326908),(1381,671105070465196092),(1382,141300197212272),(1383,116560447397972),(1384,1105975),(1386,1085497817693896828),(1387,16980517048),(1390,107598567364772951415431204),(1391,279803768023152512159233417241),(1396,141304223744064),(1400,89464679944432381115793433),(1404,8154420250116200046739),(1406,1144046262452805830),(1409,954852741670437013),(1410,1769655),(1411,2292179711696774761222180664901661),(1412,12885426230),(1415,8412399913481976782872),(1416,16107167856),(1418,1053962173263822902),(1419,1008892082800304153),(1421,64684320575458385446764693),(1422,1042401130417969196137072238600),(1423,17181368489),(1426,139103993372892),(1428,1581239),(1429,111225344855148633400934441),(1430,12281438231),(1432,123157516910679),(1433,98417566302248),(1434,1212563),(1437,11806208974139200757801),(1439,17114833080),(1440,1125997774250328198),(1441,89070979162196),(1442,4169432578455213834248),(1443,1157564200911765600),(1444,12953510036),(1445,17046863998),(1448,1445781382856671292),(1449,14362787943),(1452,864785694038827049),(1453,1153061709118554207),(1455,1711436584387567645),(1457,1139548708125802560),(1458,89464348029139843910148101),(1463,1008895386972848156),(1464,11806208974137992618001),(1468,17047117950),(1469,11806353092076122800153),(1470,96717644530287597777657881),(1471,8782540868951955669640180626825224),(1472,1153061708514549982),(1473,1711436583582261277),(1475,123159664451680),(1476,14430150825),(1477,1876037),(1479,37782658542144952042070041),(1480,209463139803204),(1481,208922578231356),(1482,4612172460519162675220),(1484,309519165702428369790238531609),(1485,309519165554831899202425266201),(1486,131955757547623),(1487,17114341560),(1490,101166612840476),(1494,111225344864159682825420845),(1496,1040440377788924066),(1498,4612140935321771122748),(1499,84631559318244320317087769),(1502,2892057),(1504,14295687325),(1506,37782916774043986845630496),(1512,8117540287063797284998),(1513,842268248611397716),(1514,3023169),(1515,18777536198219978401174215792364224537),(1516,11843318662559813140528),(1517,9445872508951536042110),(1520,1157514174474879040),(1521,89464679944441726964629529),(1522,2892105),(1524,250085952602926880966257614870),(1527,140204713033918),(1528,1157541660788949056),(1530,140204712804530),(1531,137453383622834),(1535,111225344864155832655814697),(1539,130870389266233430349479961),(1540,107900798693555476030062617),(1542,1144003376062832766),(1543,1876053),(1544,11806353092076257017881),(1546,17181253785),(1547,141295700803648),(1548,17114734761),(1549,17114734776),(1550,14429790361),(1551,141295566585920),(1556,7822284272946888998961),(1557,1157519670690938924),(1559,1157557054086283376),(1560,1711436584656052269),(1562,7084252354570109820987),(1563,14361886775),(1565,101167284011036),(1569,13577880060690826919984),(1571,101163458895933),(1572,202868284817500),(1577,1153061708312830135),(1578,14295572637),(1580,1153060609606901989),(1581,126458200064064),(1582,139650326044798),(1584,125358687903844),(1586,1153060609606901933),(1588,139105000104109),(1590,9445881505694423179319),(1592,138552827887740),(1593,14295916701),(1596,76776087542309500306473094),(1598,138552693194852),(1599,10331000880144083845145),(1600,14295720093),(1601,12349366420),(1602,1153060609606951147),(1605,563009333559468052),(1607,12544348973407935168532),(1610,12349317204),(1611,12550865044),(1612,1157525168248848438),(1613,141295700672576),(1616,140754468946125),(1617,17114833101),(1618,14564253849),(1619,138550679928935),(1620,131956697014313),(1625,8855446054062535483441),(1626,123157516968032),(1627,1157541660923494484),(1629,12101951378660031799304),(1630,229256563884092),(1631,141300197212256),(1632,250089580302754456485832630292),(1635,1153061709118423103),(1638,9335047913369357680668),(1639,117661972742228),(1641,8523359633541422145688),(1644,1053968221517553861),(1645,1053965472738410592),(1647,9372085528807870210174),(1649,1148555909394112725),(1650,1148520721598955670),(1651,1139539363417989216),(1652,140204713058524),(1653,140203504844978),(1654,77077470591120199711760562),(1657,117660630114368),(1659,1062978170289602773),(1660,102815948316756),(1664,105565331120192),(1667,1589806406616612896),(1668,140203907670230),(1670,76473302856242410617045036),(1671,1053967671761666148),(1672,141304357847136),(1673,1053962173263577112),(1674,1153061708313092311),(1682,129207985799341),(1683,140204578537635),(1685,9224331401442813452422),(1687,139652339302428),(1689,139652339761236),(1692,140754468831419),(1695,9335119974269178150956),(1697,11806479192865823367209),(1698,12349317273),(1699,828743703685767229),(1700,1053962173733765266),(1703,1532057),(1704,1212474),(1706,563003284097843229),(1707,1253524),(1708,1286297),(1709,1769625),(1710,17181638809),(1712,15302287460),(1713,101166345240616),(1715,11806479210458210877469),(1718,2292152471272627305893066048929821),(1719,116560581828692),(1720,116559575195732),(1721,14227898452),(1722,123157651595360),(1723,15033852000),(1724,139650326012030),(1725,139649319379070),(1726,17046904958),(1727,139648245416020),(1729,9335106465116410019864),(1731,140754468700347),(1732,954861537763459221),(1733,137451705688234),(1736,1134996176539451420),(1743,9335047891933377831061),(1751,111225344864159682825560109),(1759,794813122560893141157247393800),(1761,1153054011731836977),(1763,76473302901284455144849452),(1770,14295523485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43e78d4f0091 0xb7c443809311ca 0x178431c86048093 0x3a61268b7a8127) (w 0xd341a382610619 0x4fe6838a60827b 0x24141802f05a1 0xb34142802e84c3)) (q (w 0x18841308a15059e 0x7ea130c5e70c3e 0xa406841fb801a 0x3dc3a54283804e) (w 0x33943d882a30616 0x9c0028a9904fa 0x1ac0318029000e 0x1c9a142c78100da))) (q (q (w 0x20c5e087571aaa 0x1d2c19480011362 0xa7c2cb82ed054a 0x143b680d10546) (w 0xac0148007004e 0x1e04036806b00c6 0xae3d68285058e 0x2672031c2830f01)) (q (w 0xac3c0802904ea 0x1e04155800500c6 0x1db4152829e8057 0x2f545bd40638f02) (w 0x176c06d87808107 0xac00380050e22 0xca413a82a2800b 0xa401380050c16)))) (q (q (q (w 0xb1c3c0806d00d6 0x2aea002c063050a 0x9dc18840078072 0x165688004804f) (w 0x122014c50706ed 0x1434024402b8b26 0x1ae289804880c7 0x122036c50f0091)) (q (w 0x141c26840d18a22 0x6f628381bc8507 0x1220dac1b50091 0x6dc02441b98372) (w 0xa165478048836f 0x12214fc7930091 0x43402442a39762 0xa9657e8048821b))) (q (q (w 0x122072c50701c9 0x141c3e442c79a12 0xb3e2838c5a8597 0x12216fccd30091) (w 0x6c402442f192fa 0xbe630880488363 0x2a2a17dc60d0091 0x42c02442ff8a0e)) (q (w 0xc1625780488217 0x122084c1090091 0x173439c4049848e 0x56e0ad843c848f) (w 0x2ac1368a190dd9 0x12ac5af876b0ece 0x9cc03887270eae 0xe8c06d82ab1782))))) (q (q (q (q (w 0x439d85ef0736 0x1c600280f70e22 0xa8a0adc44302b5 0x1c4400a81c10b96) (w 0x1d341aa80f70bde 0x3dc388801500e2 0x56c12340718bde 0x3841aa80db0eda)) (q (w 0x2fd42ed80010e76 0x1c441ab80710eaa 0xa92038c00501ee 0x7c00140db8c7e) (w 0x7e08f88e68007 0x1ca08fc27709a5 0x144f44073800a 0x9660028258848f))) (q (q (w 0xc5212bc00504ad 0x144ff4273800a 0xc1e0028a1a854b 0xe6a132c00504c9) (w 0x1408a4309800a 0xc360028356822b 0xe8a187c0050749 0x141a94311800a)) (q (w 0xc5e0028730862b 0x28c218cc0051681 0x1452b431f800a 0xc960028bd08643) (w 0x34aa194c00518f1 0x143b54331800a 0x2f600280bc8667 0x522067c005019d)))) (q (q (q (w 0x1402c4149800a 0x52e002814a80b3 0x2352002c0050279 0x55209ec49d0916) (w 0x55600481ef0032 0x1f4407b80111225 0x70416082c51112 0x1e5a1a8caa3066b)) (q (w 0x2dba1a9ca6117ca 0xae414884d304f2 0x93e2a5835f049e 0xa941138307064d) (w 0x18742d9809102ba 0x9fc2e040918c3e 0x3284245818a84ff 0x24045a38ce90c06))) (q (q (w 0x1b520c5c8fd11fe 0xd6c45c4307837e 0xd5e015861c864f 0x23fa1b0cc0914a5) (w 0x2b721b2c2b914da 0xafc6ba436b833e 0x2384000836f8f96 0x328c3018d0d0916)) (q (w 0x3e448081fd04d2 0x220c07b8a5511fe 0x19640a2437786ca 0x20bc07c836b0e66) (w 0xd7c47f88fd06ee 0x220c07b8a551172 0x24ec408414586ca 0x3dc52a88e1028a)))))) (q (q (q (q (q (w 0x51647c83651106 0xc9a1bdc1c10021 0x191430f808505da 0x180c673848b0a66) (w 0x23e407c82691946 0xdec4088377105e 0x23fc4c98b171202 0x29540a289430f96)) (q (w 0x5161b2888301ee 0xc9e1ad8b2d17d1 0x1674000818b11c1 0x295447f80f9028a) (w 0x5161b2888301ee 0x24040a281e70f95 0xd9444180f711fe 0x24040ef8040828b))) (q (q (w 0x3dc47f8145057e 0x21320a2c3651106 0x407f85cd126a 0x3dc52a81450f96) (w 0x29542e883651106 0x5161b2888301ee 0x2c5c36a82e90681 0xaac5e08b1d0fde)) (q (w 0x148445c8cb50072 0x5cc659814511fa 0x1c74441837b1022 0x140c0ca82088317) (w 0xa7c03582a30c26 0x26f4676420980c6 0xfd4143850306cb 0x26f46758cda86ef)))) (q (q (q (w 0xddc213836d1aee 0x2c14104837907ea 0xdec0c585d10bae 0x175a1bbc71d1106) (w 0x240407b88830572 0x110c5c3437786ee 0x17021bfc37706fb 0x9e4480853319c6)) (q (w 0xa8c07b84ff1332 0xae415582bd1106 0xe06221837900c6 0x240406d80f71105) (w 0x17021c1c6130a72 0x174c1c189991aee 0xde41bf80630702 0xa321bbc3770886))) (q (q (w 0xb4c353437f8b5a 0x5141c1c7a90703 0x22e440885290072 0xe1e417837711f2) (w 0x904441879112b1 0x20444178387048a 0xe264d1837e870f 0x3dc65982851201)) (q (w 0xde41c482b91106 0x5521c4cd770886 0x179c151838f92ce 0x23f42a58a2d010a) (w 0x213407b8901050a 0x51415c82ab1106 0x23e46bb844306f2 0xe1e1c4838706ee))))) (q (q (q (q (w 0xe1c1bf82df1661 0x100c07f844301c2 0x6c41bf40ff9aee 0xde46bb80ff057a) (w 0xdfe2eb80ff8886 0x19aa1c3cd110ba1 0xba419d86d3128a 0x37543f78b17019e)) (q (w 0x33e07b8901028a 0x21406785ad150d 0x152c441824d145a 0xeb435d40cf828a) (w 0x25ac2d5807d0762 0x1a9c3a383411a86 0x280c0cf82d30da6 0x152c12680cf105e))) (q (q (w 0x3dc48083870a4e 0xae41558883109a 0x3fc48e881106fe 0x23e40a285ef0f3a) (w 0x3fe0c580cf86ee 0x33c07f85c31201 0x23f2067c0cf06fa 0x51445c8a23049e)) (q (w 0xae447080011106 0x33c47080011106 0x23e4067887681ff 0x47c04240cf81fe) (w 0x33e067836e81ff 0x5161978c9b10b5 0x62e2eb8ca505e1 0x17ca080c27d0201)))) (q (q (q (w 0x6fe2a881bf0ec2 0xeb41b481f907cd 0xf4123813283f3 0x29605280d0807b) (w 0x122c20d8a1711b9 0x4ce3f18bdb093a 0x239a0e2c1c50ba1 0x3dc43d42479852)) (q (w 0x32942ec424f91b6 0x1b3a13ec62d050a 0x33a19dc00d0016 0x18dc067436f8c5e) (w 0x6060c080ce86ef 0x33a1bec449019d 0x1904067437f888a 0xe2631580ce870f))) (q (q (w 0x33a1c8c63b019d 0x124c0674397889a 0xe6e31e80ce8733 0x33a1d0c49b019d) (w 0x1254067417f82fe 0xe9624b80ce8747 0x33a1d4c499019d 0x130c06743ab898a)) (q (w 0xebe26380ce875b 0x33a1d9c441019d 0x121c06743b589ca 0xf8624480ce8793) (w 0x33a1f1c4c1019d 0x5ec067417d82fa 0x60e0c180ce82f7 0x33a1f2c4ed019d))))))) (q (q (q (q (q (q (w 0x135425440cf89d2 0xfb626a84ce87d3 0x61a1ebc4d507ad 0x1354227418789aa) (w 0xfc626a84a487df 0x12aa1f9c4d5094d 0x1354321440589aa 0x102e1cc8ccc8813)) (q (w 0x2df200bc635002d 0x5c099440d85ce 0x4ce1558584802f 0x1a093c2e7024d) (w 0x149434b40078a46 0x36e31880da881f 0x181200dc01b04c1 0x201443d44118732))) (q (q (w 0x1574469442781ee 0x1f0c19d87e109b6 0x26241cc848b0942 0x17402d83cf079a) (w 0xe541c9838d00be 0x42c163433b88d6 0xf2c374410b8bb6 0x1043d04399879a)) (q (w 0x231408588d30732 0x24ec30188090676 0x328c134862708d6 0xe3402f805d00b6) (w 0x176c45983950726 0x1f0a020c42711b6 0x232219dc87b0002 0x17621ccc0410b92)))) (q (q (q (w 0x28ec3e14427872e 0xf341e58a4b1166 0x22ca1e6c6270732 0x2312217c0410a46) (w 0x21ec3e18001024a 0x18d456b82b9057e 0xaac17e44318732 0x16a418083cc85fb)) (q (w 0xf2c07b824d11b6 0x10c446982fd07a2 0x21ea180c041085e 0x10417e830114da) (w 0x262c28c40419012 0xdec52587c285fb 0x3dc15e88db0c4e 0x29b2180c0410732))) (q (q (w 0xc0443d8399856a 0xdfc2ea40418082 0x17421e6c2b90603 0xdf42e843d186ee) (w 0x10c64bc86ce885f 0x93e1c3836f049d 0x10ba1b2c3f506c9 0x22c43d4433849e)) (q (w 0x110c5e0871d0fc2 0x170c422801311b6 0x16c1e785cb0b92 0xe4c1c6805f00ba) (w 0x10cc02088d7072a 0xaac16f84308117 0x262421585cd108a 0x14ac1268b448857))))) (q (q (q (q (w 0x5dc38e88d310f6 0x2c1442285c711b6 0x110c48e88090072 0x1f0c045842b0026) (w 0x17c02e805b1312 0x22cc1ca8393071a 0xae415f833a8027 0x22e2e98013118a)) (q (w 0x1c8c53489f30f41 0x233438f892b1232 0xf2c045824f08ee 0x17c02e805b079e) (w 0x23141ca8393071a 0x22cc02088d70026 0x1edc00088208027 0x1b1c18287d08083))) (q (q (w 0xb2436486d10b96 0x4cc3dc82ef00b7 0x1f4c16e804d0f6a 0x16402583fb0c0e) (w 0x7c409781fb1a4e 0x28e40ed819303d6 0x3dc3ea8213042e 0x2ec3a980190f76)) (q (w 0x432025c0c10002 0x6dc13880730c5a 0x13c693819701ca 0x16a02cc20d00a6) (w 0xb7417781db0326 0x16c02c821480b7 0x1ee43da80f70faa 0x16600080190f76)))) (q (q (q (w 0x176c3138d9f0c09 0x2af402c805d8fa6 0x1d4c13c80f70faa 0x12c05d80c10002) (w 0x17e0f5807280b3 0x28b2045cd9f0299 0xf543dc84ff161e 0x16412f87d1046e)) (q (w 0x1f54025808b0fa6 0x1d4c00c87bb01ee 0x12e06080010176 0x25c125823d01a9) (w 0xb740e58a2d0282 0xa642e6801305de 0xbbc3b781970346 0x32f436140598f72))) (q (q (w 0x1f543dc805b00b2 0x1ed416e853d04f2 0x1eec07b804d157a 0x405d87530032) (w 0x1f5402e804b0182 0x2ec00080f70ea6 0x1d2a025c0c10082 0x16602580bb009a)) (q (w 0x16e037808d00bd 0x5b45b18a2f0d56 0x71c30385dd0bbe 0x1d2c00c80c11b3e) (w 0x9c202ec8010176 0x7c41128215009e 0x16c09a405f9566 0x22e006885d0d56)))))) (q (q (q (q (q (w 0x22a046cab9145d 0x234037805f0232 0x8a045c01904f2 0xef400640d58b3a) (w 0x1414046808b00be 0x174445854b110a 0x9e420180d51112 0x17629e80bb0e96)) (q (w 0x8a045c45f0349 0x27e4445408d8a96 0x22c27f8885011a 0x1d2c13c853d00ba) (w 0x16c10a405d8176 0x170202dc12b042e 0x20f2045c46508ce 0x19a046cabd0b9a))) (q (q (w 0x5ec0bf807303d6 0x13c1e940678256 0x22c1bf8135019e 0x9e41f183e1073a) (w 0x22e44080bb0e96 0x22a018c5ef0061 0x367c018408b81aa 0x322c44540318032)) (q (w 0x2ac201808b0062 0x17405d874b0182 0x2e2c2bd408b811a 0x8c2ce805b172a) (w 0x1702072c0ab1116 0xe9c1ce80e50bbe 0x95c10840e587f6 0x5fc03981eb00ce)))) (q (q (q (w 0x4ac072806782f6 0x9e404688810116 0x22e02e80bb0e96 0x2ec3a5827900cd) (w 0x276443c40678256 0x21f4101888b110a 0x19c06a888900b6 0x16e04580bb0e96)) (q (w 0x8dc0d18cc110f1 0x29ec1088197110a 0x4bc1d4875903e2 0x4d2033c8010156) (w 0x83c037c06f0232 0xf4c1d780ce811b 0x13c0d381b700e6 0x65c05a837f0422))) (q (q (w 0x13e1cf81f10a6a 0xa841f285cf019d 0x341e383bb026a 0x13e00c808d009e) (w 0x34517805300dd 0x17c10940538032 0x19c027805303e2 0x22c06a8abd04f2)) (q (w 0x3043de805b0806 0x222c64580bb0e96 0x100c02e805b0062 0x2ec3a580c10156) (w 0x1d2c13c80590512 0x2ec06080410096 0xd3418983168063 0xc54281404b868e))))) (q (q (q (q (w 0x177c2ee800b001a 0x4c4ae404f9482 0x16600986f480a7 0x62202dc0130cd1) (w 0x4c066405d8026 0x19e009823e80bf 0x1da037c01303ad 0x4c0a740778026)) (q (w 0x23600982b28117 0x1e205ac013035d 0xb0c21340138026 0x924008883880f3) (w 0x3572066c0f7049a 0x26b421340cf872e 0x1b8c02c40d581ee 0x3dc400405986d2))) (q (q (w 0x2c942c7800a81cb 0x262443b4119809e 0x15545c885fa8257 0xe6c31a8479122a) (w 0xe5c2eb412f86be 0x14942a68b070267 0xb9409789130492 0x4bc6a287f8825f)) (q (w 0x4be46189091afe 0x2b4090412b8256 0xf2433a4105820a 0x17ac089803c8283) (w 0x44e2058604807b 0x2d0c01e88d90e75 0xde200cc01904ee 0x32dc69c403d86fe)))) (q (q (q (w 0xeac310414d91d2 0x15c42af8674829f 0x8e4121805282db 0x1c11881cf033a) (w 0x1faa003c1ab0072 0xe24089405382de 0x32842ae81408227 0x239c50786030c0a)) (q (w 0x2a1c04e802e8283 0x159433a402f99f2 0x5ee47486031942 0x179c13b802f05a1) (w 0x6408b402f8c36 0x55c5438647013a 0x17840bd409d88c6 0xc2c567411791d2))) (q (q (w 0x55e04e802711d6 0x23a408b845b0ee1 0x5fe15c800482f7 0x5fc0be818300e5) (w 0x2740ab82cd03da 0xf5c0a8817e8313 0x55c16885eb0312 0x9e04e8277004e)) (q (w 0x23aa0a8c0f710fd 0xb442f3815781ee 0x5fe43f827702ba 0x4c20a8c15111d5) (w 0x95c2da41319686 0x62420088e68313 0x17ec26f853d07b6 0x1b4c36c89450e4a)))))))) (q (q (q (q (q (q (q (w 0x359c174816f08fe 0xbb415281310fd6 0xbc16a8a0d03de 0x12c413b81510bce) (w 0x274013817f10fe 0xfa41e18a388263 0x9942f7845b07e2 0x54409885e7141a)) (q (w 0x5fe013809d02f6 0x61c39d80b9150d 0x7bc098817f0032 0x5442f3827705aa) (w 0x66013809d02f6 0xbc1d58c53199d 0x9c43f81570032 0x152c2938bd88033))) (q (q (w 0x3042013c24d0d8e 0x9a429e83c917b2 0x182c4748117029a 0x1884176861d0b02) (w 0xafc3e380190bce 0x21fc12682770512 0xbe115880d023e 0x149c01782e9004d)) (q (w 0x1884176861d0b02 0x8ac40680190bce 0x2f4c3f5811f10fe 0xd5a013c277051e) (w 0x9c473802f8b96 0x179c310831d1092 0x660ab8d730032 0x6600c811f10fd)))) (q (q (q (w 0x1f1c15f85cb04f9 0xbbc16e806902ea 0x1cf443f80f711d6 0x9c1d6802e804f) (w 0x21fc07b88eb0bca 0x5b400c88650e7a 0xbe49a8848804f 0x24ec4064027804e)) (q (w 0x24d442482ef0d8e 0x239c2f987670db6 0x6443282dd004e 0x2763ff873a804f) (w 0x21fc08bc2b9157d 0xae44d1873b004e 0x21fa013c02710fe 0x22d415c8a6105fa))) (q (q (w 0x5ac49a88490ba6 0x1f1c15f8d6e8263 0x239c00c88650262 0x18141e4846b0ade) (w 0x19d42ef80330fd6 0x9c47485790aca 0xce40158dc2804f 0x17cc3b386db0b96)) (q (w 0x9c4c888e905ba 0x219449a884905de 0x93451640338032 0x1a2098c01910ca) (w 0x1f1c37380d500a6 0x4c44068015057a 0x2124177803311ce 0x264447482dd126a))))) (q (q (q (q (w 0x9e00c8865004e 0x9e013878310fd 0x3dc019c95910fd 0xd12013c02711d6) (w 0x5f40c1831704e6 0x2d0c6c4828880a7 0xae44d18291013a 0x7a04ec0f710fe)) (q (w 0x23ac4c888e909fe 0x276013853d013a 0x1c242948039026d 0xf43e383db116a) (w 0xafc47185b106e6 0x254c2e8802b050a 0x212417785cb0ba6 0x23a440682dd126a))) (q (q (w 0x3dc47589911832 0x219404e873d10fe 0x66013853d0032 0x23ac1bd8d710f8d) (w 0x2f5419e402781ee 0xb94176816f0d02 0x1fac1308397116a 0x20ac1248d591aba)) (q (w 0x27607b88eb0032 0xcda06ac9cb10e9 0x5a413082ed060e 0x20ac124811b05ca) (w 0x4de18386c68263 0x2dec0a6c40f1169 0x4dc176801b029e 0x179c13b882b0492)))) (q (q (q (w 0xcfa00dc01911ce 0x39c0ba82ed029a 0x6c17388e90226 0x203404e87c70262) (w 0x644158249004e 0x23ac2f3827711ce 0x14cc5ad401b81ee 0x3284235857d09b2)) (q (w 0x23a407c82690c06 0x1d3c4a2872501be 0x22d434083df0e8e 0x644158d5d072e) (w 0x219407b88eb11ce 0xba013c8e30036 0x238c00d886505de 0x5a40b18066805f))) (q (q (w 0xd8c017835b02e2 0x82c12984fb03ba 0x1a9c35c89cb040a 0x15343ca88b517c6) (w 0x6c43282d90492 0x149c00c882b033e 0xdec40688e311ce 0x9c3e380f711d6)) (q (w 0x9e17081be8037 0x23a200dc01b0065 0x64415810b171e 0xa1401e880d11c6) (w 0x21fc07b88eb1832 0xbe00d85d10e7a 0x502019c7c70b96 0x212440687c7176e)))))) (q (q (q (q (q (w 0x36447480f90066 0x1a9c35689cb146a 0xbc45a80390bfe 0x2034471859d0f8e) (w 0x21fc07b88eb1832 0x64415801b0e7a 0xbe15f8c1a8033 0x21fc07b88eb0032)) (q (w 0x17ca00cc01b0e7a 0x21dc00c401b85c2 0xce49482308033 0x19e27e83b70b61) (w 0x26fa04ec37f0871 0xad462e40e78576 0x442d888c8227 0x230a098cd7b0faa))) (q (q (w 0x18e4566891513de 0x1fe44398131028a 0x223415a8113136e 0x44e6bd87d50002) (w 0x215c2e68b8911ed 0x23da089c11311d6 0x15542fd41318b9a 0x50619188c2826f)) (q (w 0x1ea089c3d50225 0x215a03dc63501f2 0x10845a54145933e 0x15d43038cdf1a4a) (w 0xfe4388414d809e 0x2f61be8dd5017a 0x5bc3ea8d590ff1 0xafc099414f82ea)))) (q (q (q (w 0x2f20abc14f02a3 0x7940b487f90746 0x2f60a781570faa 0x3e46328cdf0c09) (w 0x2da0abcae9029f 0x25406b867f0cfa 0x35e13d8a90816f 0x2dfc08e842d016d)) (q (w 0x2d943cb84e1011e 0x30441a08a1901e2 0x9b4357869f0e4a 0x1d443a4874f0db6) (w 0xe412683df0a4a 0x2dfc0558144811f 0x1b6c1368c111432 0x23da05bc039049a))) (q (q (w 0x11ac0d98be9085a 0x2984270835909e6 0x1bbc39487970716 0xe404785ab016e) (w 0x149420189890faa 0x2de05e824d07be 0x2dc078cd7d03c9 0x2de31a891315d2)) (q (w 0x295405b81131035 0x26fc38c40b7922a 0x27e04f821a823b 0x37540a2cb350665) (w 0x3dc2fe4163818a 0x5c622d83ec82db 0x23a42a5847f0bf5 0x5ee47388e30fd6))))) (q (q (q (q (w 0xc44184840504cd 0x9d417d417d861e 0x1b62c0806c82ff 0x3420c1c2a91af1) (w 0x3ac544418786f2 0xb5c4fa40eb82d6 0x20e407b88208313 0x696316863f032f)) (q (w 0x69e07b837b1071 0x65e1b78387032d 0x6ae41589d9104d 0x63641b818d1855) (w 0x27920d7c9890f6d 0x6de3db85d1088e 0x6dc0dfc9351039 0x6ae0d781aa836f))) (q (q (w 0x5c20e3c16f14c1 0x6ac41a417182ba 0x6ae0db818d034a 0x6ac41881af10ed) (w 0x17420cbc1b7032e 0x20e41be81ab86de 0x208402080f71056 0x21da0d7c19701c2)) (q (w 0xb042ec41b786fa 0x73e15c81ae8397 0x174a0ebc3871275 0x73c0d781dd870e) (w 0x73e2b08dc6835f 0x13c3018605091e 0x20ac456882683d7 0x180c3c581cf0916)))) (q (q (q (w 0x6bc0cb87fb0c0a 0x6340f587d9009e 0xa420f5c3990bde 0x22c41ec41ed8572) (w 0x288c41a41f18572 0x320c37941fb8572 0xe9c1f98979083a 0x180c3028ca10afa)) (q (w 0x7ec2ce8a4f135e 0x7ac2f7818d035e 0x209a0f5c1f10572 0x2fbc41282ed17ae) (w 0x14cc5ac85270c8a 0x20a403088310aba 0x180c245853d039e 0x20e40d782691946))) (q (q (w 0x264c0d387fb01f2 0x65c07080411056 0x6340f5882101ee 0x71414240618bde) (w 0x152c0478a9c831b 0x5d40008061106e 0x1fec295824d035e 0x20720e7c197034e)) (q (w 0x1b6c49a8c1116fe 0x1fec0d781750ea2 0x33da0f5c197034e 0x4a429e85e30bca) (w 0x7ac295824d153a 0xe429581cf1062 0x20ac3fd824d104e 0x3dc00081a71072))))))) (q (q (q (q (q (q (w 0x20820f5c1af032e 0x6fa0f5c1eb12b2 0x3dc41c818d0b96 0x7ac41a89591042) (w 0x1cf402041bf9056 0x7ac41a819701c2 0x298441341bf837e 0xae45af869a83d7)) (q (w 0x20dc0df81a50812 0x7aa0f8c1af00c2 0x20d43b281eb8e4a 0x20dc23f81bf034a) (w 0x65c0d7816b00c2 0x102415c8ba503e2 0x1840df81a5035e 0x1b040f586d883e3))) (q (q (w 0x5d4030883708fe 0x1fec0d28835035e 0x7c43188821034e 0x2f5a0f5c197037e) (w 0x3b417784ff0a7a 0x209c2958c81103e 0x3340d7881d00c2 0x1fec0d28835157a)) (q (w 0x7ac3ec8821034e 0x7c431880411056 0x1060cb80e1037e 0x10441881cf104d) (w 0x20d40f886311042 0x2ffa020c1bf034a 0x5741f640618a16 0xfd41d98424819b)))) (q (q (q (w 0x57623f868c81db 0x287421481191a91 0x2bc208cc4a1164a 0xcca0cbc54d114a) (w 0x3364088895b04f2 0x163c062811900aa 0x15602784a1164a 0x3162088cbf10031)) (q (w 0x24d43fe41198bba 0x96404841a59276 0x246086802b0b66 0x436271845309c1) (w 0xa9c13a8a3f14c5 0x6be1be85d4834f 0x1fac0dfc9d90fc9 0x2a8c3f641cf8fe2))) (q (q (w 0x2e7c3fc41eb8b8a 0xb040e781eb83d6 0x73e0eb83990fee 0xcb40ac822700e5) (w 0x17ea039c347069a 0x23c0944035806a 0x6a40198b3a811f 0x152c54e4033847a)) (q (w 0x5ac3d1815c8253 0x7c623b85f08353 0x18a0fdc25d191d 0xdfc2e8420d8a66) (w 0x84617589d6841f 0x61a012c3970049 0x61e25682290b96 0xf344d182550376))))) (q (q (q (q (w 0xc841a6825b04c6 0xc3c68942138572 0x84c1f083a91162 0xd2c03989a3004a) (w 0xd3412d80050642 0x268c33042138572 0x9410987b8842f 0xd2c039821707d2)) (q (w 0xd3412d80050642 0x2cc55640258572 0x1ce42a8c3b05c6 0xd542e5822901a1) (w 0x1cc0c388b1061e 0xc84131846b079a 0x9540dd8005010a 0x644d1834d04b6))) (q (q (w 0x1615c804b004a 0x22c4184831107e1 0x268c002802587d2 0x10740be40058572) (w 0x25e44d182910097 0xae4002872b035e 0x7b420e85d8800b 0x4b414840738572)) (q (w 0xfa41da85d481a3 0xae4002807301a2 0x964d18024800b 0x100c1488c950095) (w 0x141c3802512f2 0x1d2a002c2b91346 0x26244bc875300e2 0xc241888404804b)))) (q (q (q (w 0x1fb402b88f48097 0x225c3fe40738b9a 0x4b6126813e81a3 0x1f4209fc0890f79) (w 0x1f542fa862d0eba 0x1ecc3e080f702de 0x21e20c3c13f0fa6 0x1cc42a410f821e)) (q (w 0x1966ea80648377 0x1943ef82e3021d 0x222c01180890f7a 0x80c27f4065800a) (w 0xc8c43c4213800a 0x1f7c17184ff0a7a 0x1944428213091a 0x8c04487bd1116))) (q (q (w 0x4540aa4065800a 0x2a1c2f3833103de 0x194042421384ee 0x8c2ce84090426) (w 0xbb40d34065800a 0x152c02b80690f72 0xb6c0b787d30f9a 0x175c20d850280d3)) (q (w 0x1a43d941a7857a 0x31544c481a70fa2 0x84c042862d06f6 0x26243da406980ca) (w 0x1a60328069002a 0x2b7a0d3c0110f69 0x85e42788bb05de 0x32542e7831514fd)))))) (q (q (q (q (q (w 0x100c0628dd50ce6 0x89616e83668437 0x8943d982bf0b41 0x19ac3b0872f096a) (w 0xb74126854b0a4e 0x168420a8370844b 0x8943e682bf0186 0xa3413c804a844b)) (q (w 0x1f4c15f80c3137e 0x1f4a025c085044a 0x10742e781871a8e 0x214a0c3c46b0896) (w 0x1fd4061899f00ae 0x61c02587d1185e 0x12e042862d01ee 0xd617786bf0069))) (q (q (w 0x105c13f85011a4d 0xd43dc899f1456 0x26243c287d30fa2 0x18b4002846b0096) (w 0x1a40328213010a 0x11ac5cd40058436 0xb6c0f1896a8097 0x5d4235804b0fee)) (q (w 0xb745a885188097 0x267c20e8b04830f 0x30bc3fa805710a6 0x1a410d80050096) (w 0x3dc3168213010a 0xf1410a400580ca 0x7bc08a84050786 0x2a1c0d0841d02fa)))) (q (q (q (w 0x1960ba812c8097 0x149c3e08c490251 0xb2a034c24d0a96 0x1a43e8818d024a) (w 0x4562e5818c80d3 0x154417b897b0bf5 0x84c01a80848253 0xf7c29581290082)) (q (w 0x4543e8403588d6 0x1ee43c287c1006a 0xd607b87d50fa6 0x11ac01a80690f99) (w 0xd607b87d50fa6 0xd601a893b0f69 0x2452034c04f1371 0x4561608b9f0b8a))) (q (q (w 0x14a412283df032d 0x43e6412d833e 0x65e0c68ca882fb 0x1fd2002c0050081) (w 0x2a120f1c7e50a56 0x175a109c17501a6 0x3dc442421b994a 0x3dc01142259212)) (q (w 0x1cf447342279226 0x8de64b80848453 0x2f1412682bd0f69 0x86211cc2e90a96) (w 0x9341a086d3128a 0x8663de82e902de 0xba4120894903e5 0x21c0a5423d88fe))))) (q (q (q (q (w 0x179c13b823d0082 0x24d43dc8057010a 0x1f4407b87d50c5a 0x1f52043c7bd0432) (w 0x71a0a5c0f71832 0x1ed40a587d11306 0x11fc17487c1010e 0x15ac02040878f7a)) (q (w 0x71e1d28d128297 0x71a033c56900cd 0x1f1464241c78792 0x8661c883a5038e) (w 0xe4410c86710c09 0x101c23582688433 0x1ed41b587330cb2 0x1f543e6835f1276))) (q (q (w 0x20143de80f706ee 0x100c43b82190fa2 0x10bc3e342198f82 0x71a10cc3770432) (w 0xddc4c882690aca 0x20143de80f70faa 0x1ef20e3c2190082 0x22a210cc7d501ee)) (q (w 0x9145d6423f8a9a 0x8cc0c981bc8497 0x4060808c530312 0x62631386390431) (w 0x32841f94193926a 0x2ad468741bd8c0a 0x361c6508603154e 0x2cd43a5421984ee)))) (q (q (q (w 0x9561778302849f 0x2412034c0690081 0x100c45f8a5110ee 0x2cc0008889070e) (w 0x8ac04240b38fa2 0x2cc18d87611706 0x2ce3e88001183e 0xcd445889a3001d)) (q (w 0x171c60b85d284af 0x2b3212cc32f066a 0xd4447982ad0b8a 0x8a6114825910a6) (w 0x95c3fa80b31275 0x1f42059c22901c2 0x23ca114c0b3182a 0xcbc48e84470402))) (q (q (w 0x2ce11480b30fa2 0xdec3e889771739 0x2cc11383351112 0x6c4073800e8403) (w 0x1f4410085d7194a 0x2cc113888906f6 0x268c387400f866a 0x39e11a82828167)) (q (w 0x244a03cc38700f1 0xab442941b18b8e 0x6c611383870362 0x222400080cf0fa1) (w 0x239c0d8836f0f06 0x1f4415f80b28363 0x1e0c44488e70002 0x2cc58889128167))))))))) (q (q (q (q (q (q (q (q (w 0x8062bb80408167 0x10210ac2150081 0x7f42be41ef83de 0x8d62b280408453) (w 0x2d6212bc1fd0afd 0xc7c020425983fa 0x976280804084b7 0x10212fca930081)) (q (w 0x2a4020426198d2 0x5260a480408153 0x102131c9970081 0x2be4020402d805a) (w 0x57e0fe815e84cb 0x50a101c2030081 0x7f4123414383fa 0x5560aa8040848f))) (q (q (w 0x102136c38f0081 0x53c020414d829a 0x9c65e98040829f 0x1020abc1570081) (w 0x7f402a405380a6 0x106025804080ab 0x89c07b88a314d9 0x244a025c9110c16)) (q (w 0x79e025891103ce 0x44518b9f1111 0x12c48981e70fa2 0x7f61558d0083cf) (w 0x9ce07b837d0bae 0xefc1e081ef0429 0x108c19282670bda 0x267c68041ef8b76)))) (q (q (q (w 0x3dc139887e842b 0x2e4c4844267870e 0x1b0436989450cd6 0x326c3ea82e91036) (w 0x9ce13387f90226 0xe8c062837d0849 0x9fe0f2887e84fb 0x13fa13ecc7304f9)) (q (w 0xb7461a425f84be 0x79423589c68507 0x80415f85fb11ba 0xf42eb82630a7a) (w 0x19ac11282f109fe 0x172c4f086d3128a 0x206c64c82dd049a 0x3dc05e89150226))) (q (q (w 0xe6c1c3822706ee 0x8544464299933e 0xa661c38299042b 0x2a52036c1a300d9) (w 0xa961c38b09070e 0x60c24185991931 0x100c01881e50ff2 0x206c12680bd0532)) (q (w 0xddc07b89150226 0xe6c1c38227054a 0x30c13e8272817b 0x3dc48a80bd11d6) (w 0x89c1bb8299054a 0x9ca05ec39b070e 0x2454475827d1312 0xe1c11380f706ee))))) (q (q (q (q (w 0x100c07842738736 0x21e2139c0f704e6 0x17c43b0831b149a 0x9f624180ab0a96) (w 0x80a14cc0a10619 0xa642e084ff0bd6 0x1f7c581827d044a 0x100c04482770062)) (q (w 0x2141cd8227150e 0xe1c139888b017a 0x9cc446826706ee 0x80e2e880bd870e) (w 0x20f4101837f13a1 0x792101c2b90556 0xafc1018227885e 0xe5c0f24203817a))) (q (q (w 0x174a133c1af0baa 0x96a05ec203017a 0x2f41b782b900a6 0x5f60be888480a7) (w 0x80e05e836f0ba5 0x227a0d5c1ab0179 0xafc15581ab06fe 0x83c44041ab8406)) (q (w 0x20f405e836f0b9a 0x14c00082030556 0x179c13640538356 0x14c21780188357) (w 0x213a029c0bd06de 0x1ee43ed885311a2 0x180c11a813c817b 0x4f648880f90c0a)))) (q (q (q (w 0xfd405589371181 0x23d43af83490e4a 0x3a42e686d50db2 0x21543e9891102ea) (w 0x1744313862d000a 0x31c2074c40300a6 0x1940fa42038c4e 0x122c23582351a7e)) (q (w 0x3e43028ca10c06 0xa14101813d18e2 0x14c074844306f2 0x262440c80e981ee) (w 0x1fc07480a883eb 0xdec0fa407f9312 0x1fe4c4807f0fa6 0x8601081490109))) (q (q (w 0xe1413482350ee9 0x2a620186271322 0x424460837306a5 0x143be818d027a) (w 0x14c0ba840308d6 0x26243e9837b0022 0x2a43fb8dd501ee 0x46010807f05b6)) (q (w 0x31400885cd0ebd 0xb6c05488550fee 0x46201802100fe 0x8604285e70291) (w 0x1fe03880bf1669 0x1fc0a280c31455 0x2a613c81aa80ff 0xd641b28b99042d)))))) (q (q (q (q (q (w 0x1fb40bb81b30fea 0x5405480850b9a 0x37543ed82070f66 0x442f7807f04f2) (w 0x15c05e407f80a6 0x46c0bb81b306ca 0x3a62f7801505d2 0x1ce08d85ef00e5)) (q (w 0xba408d82c70179 0x259a09ec5ef002a 0x140c1318cd919c6 0x3a4039813c828b) (w 0x1cc02b87b880e7 0x9e41038073828a 0x3a603f801100a6 0x44029807300fd))) (q (q (w 0x1c43a94073840e 0x9ec192844b00ff 0x1ce07480730b7e 0x3a645d80651209) (w 0x722010c0730041 0x1040424073849a 0x3a4039885300ae 0x634235811b05d2)) (q (w 0x250c01a801502ea 0x17bc0298021000a 0x71408440e98022 0x3754246849f11aa) (w 0x1449d818d0fea 0x14c01080110bde 0x23c3f2413d81d2 0x179c054831904ca)))) (q (q (q (w 0x100c5cc808504ee 0x934074819702ea 0x250c01a8015027a 0x17bc0298021000a) (w 0xdcc084408f8022 0x123424f83531a1e 0x23c3f888bb1baa 0x24ec23580e9027a)) (q (w 0x250c01a801502ea 0x17bc0298021000a 0x106c2e840158022 0x8400280150a06) (w 0x4602980110bde 0xa6c5fb86151349 0x2fc03f81b905be 0xaac13a8207133e))) (q (q (w 0x863098062802b 0x2f2008c0150021 0x2140dd803f0b96 0x122c11a80a2802b) (w 0x189c4c882691946 0x2c03f40358bb6 0x54014815a8017 0x3142f3801100a6)) (q (w 0x69c693825d157a 0x2fc4a1807f009a 0x540bb8b52802b 0xd41478011157a) (w 0x104c14640158b82 0xfd45a982ab1356 0x4200ac011002a 0xa42cf403f96a6))))) (q (q (q (q (w 0xfc1fa88690886 0xd400a80050022 0x461038abd00a6 0x9e413d898900fd) (w 0x2dc46140118022 0x5340a78225002b 0x4407b832f0bde 0x23dc55e89da806b)) (q (w 0xfe00880f707ea 0xd2446189231431 0xcbc12a87090daa 0x206c4c487d500a6) (w 0xd448a82dd0226 0x7ba047c0f70022 0x10438881550bd2 0x23c0428c810342))) (q (q (w 0x2af442b803500a6 0x2de2020c01101ee 0x117c2e0408f81ee 0xfc0478041064a) (w 0x17ac136403f8022 0x2a402b80848153 0x10401f8dd50ff2 0x14c01a8915011e)) (q (w 0x4407b8abd10ae 0xd42218130806b 0x3dc0088abd10ae 0xd605f83288023) (w 0x1c844ee869f1975 0x2984295832307be 0x4fc0b588790072 0x89201fc47f0046)))) (q (q (q (w 0x8c09f803f021e 0x10243ef82830446 0x134c44580230b3a 0x4402982791baa) (w 0x17dc01a8214807f 0xd6042803f0022 0x25e438885c70ed9 0xfc01a82b909a6)) (q (w 0x110c6794035810a 0x10242e8888d007f 0x9dc26980230b3a 0xd60088053006a) (w 0x268c0124041900a 0x171c0ab40258082 0xd401282ab107a 0x1d2a012c0110082))) (q (q (w 0x4413c8287173e 0x291a01ac0bf004a 0x5744008041977a 0x21e41ef804d02d6) (w 0x4fc445874b0fbe 0x4402984d30046 0x23e06280bf0156 0x10643c804114c1)) (q (w 0x941348035011d 0x6a40b187de806b 0x21e406983df0072 0x222c400883d1102) (w 0x440298023027e 0x21a44cf8a8d04d2 0xd40f68035004a 0x264411a829c806b))))))) (q (q (q (q (q (q (w 0x23e01280110c4e 0x1e0c147801102c9 0x142e84011804a 0x4420e871d011e) (w 0x160128053006a 0x3c2008c9a9049d 0xcfa012c0f7000a 0x5bc2c0803597b2)) (q (w 0x116c3d9861d18da 0x9342938d131b06 0x180c3e8853d046a 0x6241348ca3005a) (w 0x14c6ab87d302da 0x8e2016c0250002 0x2ed43e0408f82de 0x354400082dd0153))) (q (q (w 0x1bb205bc053005a 0xafc4df8d47176a 0x14c4d4802d016e 0x2a346ab87b4805b) (w 0xb60088001005a 0x355c000899f0f71 0x8da016c011005a 0xafc4cf8849145a)) (q (w 0x9342788cb7003e 0x23ac00c862d0166 0x354200fc0f7000a 0x14c00f87c71732) (w 0x643168cb70166 0x41c07b800511d6 0x7e0088005005a 0x22ea016c00510ed)))) (q (q (q (w 0x21c3d940b78eba 0x11fc0c340878fa6 0x442488e90fd6 0x26a403f40bd810e) (w 0x1402980bd0ce6 0x2a1c042899f0022 0x2f43138068817b 0x2f6008800503ca)) (q (w 0x2f4074c17d11c5 0x47205ec01f000a 0x2f415f802d1352 0x1c6200fc1ed003e) (w 0x11dc28186ed0d32 0xc45f086390eaa 0x268c5a1807f062a 0x7c0028053018e))) (q (q (w 0x18e4460402d81c2 0xba403940bd90f2 0x69c65b80b308fe 0x9fc07b837b0c5a) (w 0x3c60b580e110fe 0xb2083c00103ed 0x45c3a9402d957e 0x171c60641099346)) (q (w 0x7c31889a30212 0x1463e4109805a 0x29844c08a50821f 0x11e40b7810f1182) (w 0x30405580530fee 0x2b2c00f410f803e 0x43c060828300a6 0x189c002862d0166))))) (q (q (q (q (w 0xb4084813f004a 0x298445a4117803e 0x251443b817a823b 0x5bc059811d0e3e) (w 0xb6c3f588e908fe 0x14c06081170fd6 0x189c002862d003e 0xb4084813f004a)) (q (w 0xc402b87b2822f 0x189c08b87c70fa6 0x14c084813f004a 0x1a6c016801f000a) (w 0x943b684d2804b 0x3dc0c18856805b 0x4261748a8280af 0x4fc4b988490fb6))) (q (q (w 0x2ac0028053005a 0x9400f80c101c2 0x45e00f80b9158e 0x18e43138057027d) (w 0x45e0708025022e 0x20f442480010f71 0x45c0168973023b 0x21e2012c005004a)) (q (w 0xc4016c7df115a 0x9fc400813f0046 0xaf400f805303ca 0x1401282bf0572) (w 0x28430c809e822f 0x200204dc5e70136 0x14c0008031005a 0x9415c801f057a)))) (q (q (q (w 0x45c002862d0166 0x61c04d8084805b 0x3c423f80c711c6 0x189c474811d0236) (w 0x26f412f409b90fe 0x9c40428b9911c6 0xa1c04d87eb1686 0x203443f82bf0b9e)) (q (w 0x2cc01688e9057a 0xae408b86270c5a 0x1400f80250556 0x47401680f300a6) (w 0x9415582bf0572 0x23c3e6402d800a 0xc423b87b3010e 0xb43e3813f0fa6))) (q (q (w 0x45c313862d0166 0x14c01282bf0572 0x422012c01f000a 0x9400c801f0156) (w 0x2ab2016c053000a 0x2ac3d982bf188e 0x14c23b8001003e 0xb400280250032)) (q (w 0x9400c801f0062 0x149c01a402d800a 0x160449d87b5049a 0x344c22d861d18da) (w 0x14f411a87cd023a 0x64c65185db04d2 0x1f4c4c8816f00d2 0x7c01881e50f66)))))) (q (q (q (q (q (w 0x1401280190002 0xfca01ac02d00a6 0x268c65182690622 0x2e415f800500a6) (w 0x43c15f8d79003e 0x7c018802d006a 0x3dc00280250032 0xd60128954805b)) (q (w 0xba404380a90f99 0xd402987b30fa6 0x64000801f0062 0x982043c005004a) (w 0xd43e8808701f2 0x6407b8001005a 0x21e2016c005004a 0x7c01887df045a))) (q (q (w 0x8c09f8069110a 0x9400c802d00a6 0x2ac0204035800a 0x20043ef816b08f2) (w 0x8c08380850456 0x9400c801f0062 0xd4445813f000a 0x944ac802d00a6)) (q (w 0x2e006800a800b 0x142006c00f102d 0xaac0b9803d06fe 0x445a401f9836) (w 0x447440258f82 0x24d408e402d8fa6 0x1d9c36d8d4305de 0x69c07485550036)))) (q (q (q (w 0x15b4265800a8037 0x2441ab83ef0aba 0x1cf4011862d0fc6 0x172c2ed801f0b3a) (w 0x42a018c73d023a 0x18b4018812516a6 0x632018c62d126a 0xd6316812516a6)) (q (w 0x12415580750201 0xd63168035163e 0x67434f89d300bd 0x2a1453586d50332) (w 0x5d4206803306ea 0x20fc42580d10a46 0x9042e588430f72 0x63416c81a7194e))) (q (q (w 0x1cf40118c19000a 0x214018801f0b3a 0x18b455e8125006a 0x6c033800a8067) (w 0xa1407d80051702 0x17441f78d151832 0xcc016862d010a 0x1cf4011801f0062)) (q (w 0x174200dc02b0b3a 0x179c1ab828501f6 0x174200dc62d0036 0xcc00f862d07de) (w 0x52c34580e88057 0x132c66340358a7a 0x1b6c00583390bca 0x3a43b385690ab6))))) (q (q (q (q (w 0xd434585fb0482 0x11dc00d80250c5a 0xc4019802d003e 0x8c00087b50056) (w 0x14f460c859d0e7a 0xd617380048057 0x364020c4ff01d1 0x1401587610e5e)) (q (w 0x306400087b50036 0xc4019802d006a 0x6e39e859d0046 0x6c2fd85550081) (w 0xd423b80050056 0x7c0188033005a 0x6439e859d0046 0x6e017862d0066))) (q (q (w 0x1200fc2e10009 0x3dc4aa82bf0256 0x6c2ce82970046 0xd2463f88568057) (w 0x103412086d50426 0x3dc089881b0072 0x23dc46182e702ea 0x2b5c48a81e51546)) (q (w 0x3dc3ea85d30736 0xbe002801b0056 0x16740178a230045 0xc615c8022805f) (w 0xe6c015801b044d 0xc6017859d0062 0x110c43484b90875 0x84c06488f707ea)))) (q (q (q (w 0x1b6401c8725150a 0xb9c42b840d1186 0xaac062881b0482 0x1ec48a8113000a) (w 0x1f540ba81e5005e 0x8c00d802b01ee 0xce018859d0e7a 0x2fa201ac23d0009)) (q (w 0x230c47b819f01a6 0x18d400b8125044a 0x90442b8035122a 0x79401780050556) (w 0xc401587d502ea 0x8c07b80330ff2 0x38c00d859d0e7a 0xbc39e802301ee))) (q (q (w 0x23200bc59d0036 0x196c147401b815a 0xbac0ec402b8b7a 0x1494403402f8aaa) (w 0x1a7462180628063 0x17ec48b87630a3e 0xce17382490aa2 0x1fdc1ef8477000a)) (q (w 0x2cfc3f283790fd6 0x30741628133130e 0x3dc3fc837b0f66 0xd600b87f50fbe) (w 0x140c1b9835903f5 0x1c9453085c305e2 0x1ecc1ef869f0636 0x30743f287610eca)))))))) (q (q (q (q (q (q (w 0x1fd423b8d2f0bea 0xb045cf87f9002e 0x83427f4041806a 0x7aa024c5d301b6) (w 0x1f72028c0350582 0x1fac020801f023e 0x72a00fc03500a2 0x1fda020c387036e)) (q (w 0xd4020801f0732 0x5c0e787f4803f 0xdbc0674035803e 0x1fe41bd87b30083) (w 0x14601a87df01ee 0x2cfc3f581bf0fed 0xdec3d980510e8a 0xd43ef80f70ff2))) (q (q (w 0x7c3f880170fea 0xdec07b87f8803f 0xb1416087b30fbe 0xae43ef401f803e) (w 0x1463fc80f7006b 0x1b54104869f1081 0x4002840d0fd6 0xdbc31387df0fee)) (q (w 0x1f5c00b87f50c62 0xbfc02887b3003e 0x338c0ca823a80a7 0xa8c14f806b0a06) (w 0x401a405f838a 0x14c02f8876806b 0x14e17f8051003e 0x104201ac0350f65)))) (q (q (q (w 0xb4c3fb405f8bb6 0x1aa43a4868100be 0x67c3ef8af10d4e 0x1f9400282b9048a) (w 0x1443d980350fd6 0x1fd402987f10a4e 0xd600f87d7002e 0x17e173854b1441)) (q (w 0x189c3ef87f7000a 0x1fc401a863106de 0x1f5c00b87f500a6 0xaac02887b3003e) (w 0xe1c2ec4035857e 0xd42e94051872e 0x9141c08af080a7 0x67c00b87f50a4e))) (q (q (w 0x1f9400f87d7000a 0x27644c487ea80cf 0x14c00b87f5070e 0x19e03387b30fca) (w 0xb4c1b787471539 0x19c3ef80f70ff2 0x154412280530fca 0x5c3fa8527000a)) (q (w 0xca033c01f0fae 0x1f94014847707be 0x18c44c487df0fd6 0x1a600280170fea) (w 0x1a603485c30ff1 0x1b5c34e8a9d0fc9 0x1fe431887df081a 0x91403487b30b86))))) (q (q (q (q (w 0x1f5c29080050aa2 0x1a600b87f5003e 0x1d63fc80f70fbd 0x14c034836f070e) (w 0xdbc01e82f080a7 0x32c178403d802e 0x78c54e4069802e 0x1ee3b1869d0fca)) (q (w 0x91403487eb03e2 0x142a8801f0fae 0x174c01e80170fea 0x1fc402980350bae) (w 0x1ec2fd406980ce 0x7c3eb824508ee 0xf400b87f50aa2 0x18c43ef82e70bae))) (q (q (w 0x1fc402985d300d2 0xf6002803500ce 0x32c10480211279 0x1a401e87eb1332) (w 0x1fc402985d70ba6 0x7e01a801f00ce 0x1fdc31c862700e9 0x7e01a85d3003e)) (q (w 0x30c05f80711455 0xd617381368043 0x230a01ec3870799 0x7fc3b1869d1656) (w 0x5c48982450aa2 0x14e00281131036 0xae40298a6d1229 0x14c15b801e80a7)))) (q (q (q (w 0x268c04c405380f2 0x19e15c801f03da 0x1a62a882eb0645 0x24542a882eb0281) (w 0x244c00289590c72 0x7a2033c067002e 0x16c056846f02c2 0x1b7c15780590d62)) (q (w 0xda4110818f0a5e 0x2bc1258205008a 0x1a045b2825309f6 0x40cf85270a9a) (w 0x272c35c869105ca 0x1a7436a86a90da6 0x16612281f30dae 0x43423e85430035))) (q (q (w 0x19454e8a4917c6 0x1c94461852b07be 0x1b641a486a90d3a 0xb940f986d50dae) (w 0x1412288af0f5e 0x44c40d80171226 0x6e033888d02ea 0x15442068bd51539)) (q (w 0x230c2958055122a 0x206c00b8913048a 0x264a02ac0050226 0x242402f8915002a) (w 0x79400d801f00aa 0x44c40d8067111a 0x38400b8913000a 0x6e1be83d0802b)))))) (q (q (q (q (q (w 0x1f40fc83b10d75 0x1b045f18a3d05ee 0x1d1c5b886c70682 0xb4c17386d30d4e) (w 0x40f2801b122a 0x5407082450f5e 0x206c2938005033e 0x6e00b89130226)) (q (w 0x23ac4618c0906d5 0x223464d82b9035e 0x244c122819f0036 0x14089881b002e) (w 0x326c4ac401b802a 0x29c41784055911a 0xe8c0768379133e 0x168a02fc017018a))) (q (q (w 0x1aa434e81d100da 0x25ac2a886d50dae 0xdf412285d114aa 0x19601c852b05ca) (w 0x29c41558dbf12d5 0x230c295803900ca 0x206c00b8913048a 0x7c00282e50226)) (q (w 0x1540f2805500be 0x38400a801b1212 0x5c2e5818a802b 0x14c0448057057e) (w 0x23aa00dc0150faa 0x4bc133894302f2 0xafc00b89131186 0x543ea80530112)))) (q (q (q (w 0x1400d8909033e 0x7a00ac1131036 0x1544595401b8302 0x9bc2044053848a) (w 0x1566ae85ef002e 0x22402a838704d5 0x34ca02ac01501ee 0x15602a844b088e)) (q (w 0x15400a80f70221 0x3dc04440559312 0x9bc0444057802a 0x62a02fc01501ee) (w 0x5400b82c30b86 0x542238c6100ae 0x218c3c6405780be 0x1447a84471182))) (q (q (w 0x25446ad405f8b8a 0x14402f85c513b2 0x3dc07082bf027e 0x14602b8055002a) (w 0x16f413c83110379 0x18e43ff8289056e 0x3dc07082bf027e 0x5402880550806)) (q (w 0x14403c813e80a3 0x14600a80f701c2 0x14402a84030165 0x11dc2fd4051802e) (w 0xcc15f821a80ab 0x11dc00280010f6a 0xce00b800d07be 0x400a80410f69))))) (q (w 0x2b1418a404181ee 0x17e0d3801480af 0x19615c89791ac5 0x19e00a80f71002) (w 0x19c03281a71001 0x659312 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,212945636025510547506212257796),(2,44),(3,49183545469678380495379195807093956631),(5,1053962173263577153),(6,16107044904),(7,16107511920),(8,12886114368),(9,589386341418282894916238396016171080187928),(10,2080894),(11,241),(12,17181605972),(13,106113677393948),(15,1277980),(16,117108861214785),(17,12885819456),(18,116558433681473),(19,4612194980714577764393),(20,1630311),(21,16980598910),(22,1135023664531472449),(23,15385147562958698946589),(24,756666866852470824),(25,50779496546728750724161576),(26,14020088501504192290861),(29,9740205143287027277828),(30,14429986912),(31,977398230013698112),(32,756657519661162536),(33,202868284817468),(34,742796666782169733297973993489),(36,1031433179272511590),(37,131949919174768),(38,1384611),(39,16980599013),(40,2080921),(41,111225787599524400567001129),(42,14020088505352818696252),(43,137453047947410),(44,18777394204012222819145922218060619782),(45,1751925545827958790),(46,1765436344710070278),(47,756688308738203688),(48,7464206539726112064183526400270375),(49,15973531750),(50,14295564328),(52,37783101264007119117721625),(53,13288915046),(55,262473817026188621641226010630),(57,309519165702405851792168788000),(59,2804112281281264459785),(63,89070643593281),(64,1062181872851422762905601449992),(65,13614134011299658858521),(66,1523770),(68,12886155328),(69,3300651863962746514136990435403236947538280452),(73,139102986444987),(78,999917328870719584),(81,1126028564334477490),(82,636373723047601755185506050150),(83,111225344855151933546635312),(87,10920981453922304860198),(89,16107864176),(90,1393934065102628239501694128520255545387679750),(91,115158596542552780430868512),(94,141295566258240),(101,14295818424),(102,1004422578033909857),(106,1878063173798830121),(107,16778977427),(110,819742003801809042),(111,1711436585461309485),(114,105564391596072),(115,1080995317913477223),(116,1026937276159164516),(117,309514328486210630461979525128),(123,1040449),(126,1139541012483276900),(127,1581114),(129,11584834534455803895837),(130,703177749821822151431014260755),(138,1135013220311859287),(140,140754468823269),(142,954868686333870134),(145,1080956273908129837),(146,17181630677),(147,37783101264017565820493849),(148,309519165813086324480763338793),(150,34155881083305462564462617),(153,12349284448),(157,13134590743870720811049),(159,12885426200),(161,9298240007368016109613),(163,1585320401322631191),(168,1253472),(169,12544240880419002884121),(174,12987070831176628543513),(175,8412580081103282741285),(184,1004424227301351521),(191,100616656568422),(194,13134644787616005070884),(200,1860009738398629923),(201,139100503080984),(205,13134568226422339739683),(210,17180311592),(214,742796666782232786991896141860),(215,140751784050784),(216,131955623329888),(218,100616656707686),(227,139098422247448),(234,100617126486182),(235,12953395296),(238,12953518176),(239,1148557007496085657),(243,131949717749845),(248,1711436585126076501),(249,11806353092075317469213),(254,105565532446784),(255,14020088508101597437981),(256,130307497500716),(264,4612172453919408234521),(268,77380587633862828134719588),(276,8855504637150434525229),(278,34155881083312061513179161),(279,567010694132073417445858476040),(280,89464311009550906924777497),(283,12349243450),(287,111225344837136434384445481),(291,8855392024060341133357),(296,9335083944373252522048),(297,7221280614359363798183568682098724),(299,9298240007368015970349),(300,864753254150807593),(330,14295769241),(336,122608030015634),(337,891812793053102182),(357,117657945563160),(359,117660629917760),(361,15385147564608570368041),(378,11585127267880887640093),(380,855784546461098086),(384,140751918268512),(403,249103475570350590923191593019458680258585),(405,92366560895079),(420,3449113),(430,77380587633856782364270776),(432,2292179710789637620596498720129049),(435,37782916796561984982482973),(437,107598567364772951415431209),(439,17249067104),(443,17249050720),(444,1753287),(446,14564368480),(447,14564384864),(449,309516445619226141136750190600),(451,17248559200),(452,141304359002208),(464,139103053258848),(469,140202699579488),(476,140754468610253),(498,9445732885816805687392),(499,12396644407632368042000),(501,257522055946651336867326459912),(511,16779010195),(518,96718677692073662367473689),(519,97020466443138347389263913),(527,125908645748885),(535,17181614176),(552,11806479192865823391789),(564,12987079838376621506589),(607,13503584176538450182190),(617,1581234),(717,1144046262788374702),(804,14499438098204019703812),(806,13134563722822712401961),(812,3514709),(832,111225344823623436009480237),(842,3547421),(846,3481969),(847,3449161),(848,3547437),(852,3449129),(855,3547433),(857,3219755),(860,3416365),(868,3383611),(877,3547457),(878,3006801),(891,12953395348),(908,125355198398564),(914,3514721),(919,3449189),(933,105563989098560),(940,1053962173263904832),(964,1031443625975152818),(971,99136086609449551411879961),(1026,2072769),(1069,17181450409),(1073,34155881083312061513310249),(1083,1876180),(1096,12349284380),(1166,1769641),(1178,2097335),(1180,12214657096),(1181,2097321),(1184,14295687321),(1185,17181614233),(1186,3416445),(1196,2097345),(1197,14295646365),(1203,137453652058290),(1205,96718234826097956214775833),(1208,12752183446),(1212,14295695507),(1220,1745049),(1228,125908645748947),(1230,64684320575458385446764690),(1231,1499284),(1233,1507491),(1237,17181638839),(1253,3416421),(1258,117660630564928),(1260,4612194980717128228937),(1263,1711436584656011309),(1285,111225861386506744732852297),(1292,84628386370172851560062996),(1294,1139531116543770772),(1299,1878060425221546020),(1302,4612172442925231693872),(1306,3514649),(1316,84628386370159656615223316),(1317,140751918268569),(1319,17181638849),(1325,37783101282034713646039088),(1328,12987016787981905764384),(1333,257511175429753319072771342344),(1346,19647258394216945212899336),(1348,1711436584387575837),(1350,1384596),(1358,111225344855152483302449200),(1359,1080989263283986477),(1361,14430150840),(1376,100065759518744),(1377,864753257909059625),(1378,16778936483),(1386,1085497817693896828),(1396,141304223744064),(1400,89464679944432381115793433),(1410,1769655),(1411,2292179711696774761222180664901661),(1418,1053962173263822902),(1421,64684320575458385446764693),(1428,1581239),(1433,98417566302248),(1439,17114833080),(1444,12953510036),(1449,14362787943),(1479,37782658542144952042070041),(1524,250085952602926880966257614870),(1528,1157541660788949056),(1531,137453383622834),(1539,130870389266233430349479961),(1543,1876053),(1560,1711436584656052269),(1563,14361886775),(1565,101167284011036),(1611,12550865044),(1613,141295700672576),(1616,140754468946125),(1620,131956697014313),(1627,1157541660923494484),(1631,141300197212256),(1644,1053968221517553861),(1657,117660630114368),(1697,11806479192865823367209),(1712,15302287460),(1718,2292152471272627305893066048929821),(1733,137451705688234),(1736,1134996176539451420),(1751,111225344864159682825560109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xae4072805f1001 0x268c59984d280bf 0x1b659f801480cf 0x1c6033880101ee) (w 0x1c440c8033100d 0x203403388010082 0xafc02f403380ca 0x256c00f40338066)) (q (w 0x17e062801e8083 0x2222032c0531111 0x222a033c24104b2 0x21e2032c87900ca) (w 0x44064071804a 0x151c27b40759002 0x1ee0da899c80f3 0x244203ec02d1115))) (q (q (w 0x22fa043c0fd15aa 0x2360e085230656 0x2222047c0171951 0x149c3e840919586) (w 0x4e400f40998f9a 0x90420781f28137 0xb4c3698450813f 0x70c10240a18482)) (q (w 0x67c0f0819b0322 0x2e402687188153 0xeac00a40ad8dee 0x149451387468173) (w 0x22d205fc54d0d02 0x32dc1b782e714b6 0x5c47382470032 0x5419788e3000a)))) (q (q (q (w 0x52061c87701ee 0x5c45340c58712 0x33e00b87d08193 0x1e9a068c4190a09) (w 0xbcc08140d9802e 0x38e00b88be81b7 0x3a072c0c310fd 0x30c5f840ed802e)) (q (w 0x3ce13a82f881e3 0x21a028c1df00a1 0x149c11f408789e2 0x36e16d80da81f3) (w 0x1a07dc2e906cd 0x179c00a40078a46 0x4062f1801481fb 0x52081c5e50029))) (q (q (w 0x189c00a41078c62 0x42e1b780148213 0x52086c61f0029 0x187400a410f8c42) (w 0x446305859a802b 0x7a060c0c1003d 0x128400f40bb8176 0x45e1d0801e8227)) (q (w 0x31a00fc135003d 0x326c18040c78236 0x47e49a883c8237 0x43a04ec0b90139) (w 0x1d2a073c01501ce 0xd8443c412b8176 0x303c442815f0a9a 0x8c00b880100ce))))) (q (q (q (q (w 0x31a097c13f000a 0x134144812b04f6 0x224201812f057a 0xddc0d740118022) (w 0x31e574893a8113 0x172c4cc8ac50545 0x394128844306f2 0xa4c063802b0022)) (q (w 0x43450e80cc8257 0x3bc2c080ab002a 0x22041ef80d30b4a 0x44072844306fa) (w 0x28d401c802b15d2 0xd6435487490d5a 0x2bc435389cb09f6 0x153400b8067027e))) (q (q (w 0x57c40080230a4e 0x4ac4428005018e 0x47c43c8ae90ba2 0x4b404440c795d2) (w 0x1400880e50046 0x200406381fd027e 0x22643c88851276 0x110c48e812d1001)) (q (w 0x2214002801101ca 0x2241bb88790046 0x29403d4089827e 0x1ee00b8275036a) (w 0x226063808919e5 0x394044803f04a1 0xb3a01fc0c70022 0x22600880e50886)))) (q (q (q (w 0x17340d282b100f5 0x22041bc844b13aa 0x70400880e50886 0x14cc0a140a58112) (w 0x80400b84fd0852 0x40c66c875909fa 0xa042e085390222 0x5c00483f90546)) (q (w 0x18c0358233007e 0x44072844306f2 0x40c3ac40098112 0xdb429985c10b8a) (w 0x65428184ff1332 0x22403580631102 0x44072844306f2 0x1d2c20f80088113))) (q (q (w 0x4407280a50112 0x22602f82368013 0x19c0cf8c070ea1 0x8c00b800500ca) (w 0xdf422587bd10f2 0x24442801101ca 0x7fc0444009807e 0x294400401181be)) (q (w 0x19658280098012 0x242e885c71935 0xe0a032c065107a 0x222c09f88790072) (w 0x1400b8067007e 0xe41ef822e8113 0x8c2a8813f10f2 0x5c033803f1116)))))) (q (q (q (q (q (w 0x1940448885000a 0x247201fc0170122 0x2601f88010012 0xde01b82430101) (w 0x1fa01fc0010185 0x196070827b04f2 0x3a2033c0b9021d 0x20614780c100be)) (q (w 0x14e34e80531175 0x202044c5cd109d 0x2c12040c32f1ac2 0xbb44b8899f01ea) (w 0xb94099816f067a 0x5c48282490102 0x22ea048c2ab000a 0x144061847914c2))) (q (q (w 0x251439281ff120e 0x2440b786d30db2 0x241404080050266 0x24d2048c2ab002e) (w 0x3dc0ff89070212 0x2040028017120a 0x29408581ae814b 0x5a41a086d3128a)) (q (w 0xcbc04887cd01d2 0x92407b808105ca 0xaac0028017120a 0x11fc05b81fe8123) (w 0x5bc00b8905120e 0xbbc10c8084814b 0x30c45d8d6d05da 0x294028802b0212)))) (q (q (q (w 0x20417282bf0266 0x5c482824901ee 0x146048884f000a 0x241a044c0910111) (w 0x2414084810b03fe 0x4944774091802e 0x1b4c4a280910112 0x1f3407481690682)) (q (w 0x204172832f00a2 0x5c482824901ee 0xa8400f4051800a 0x221200fc0bb07ca) (w 0x2ea040c051100a 0x25e414588e30422 0x241c54f82b904f6 0x2b43e680050102))) (q (q (w 0x1c6400b8051110a 0x14c3b14089809a 0x22440981ff00a7 0x241c00b8905000a) (w 0x14c0f840918102 0x5c0028a9f120a 0x20448380891026 0x17c148405391c6)) (q (w 0x221415c809100a6 0x221415c81dd00a2 0x45c304405180a2 0x23c018800c80a7) (w 0x4c1a0403180a2 0x1cd40c240138db6 0xb9c0cf82410026 0x31408b86048027))))) (q (q (q (q (w 0x19402040818056 0x23e0e387d28113 0x4009c0990025 0x4c028409180a2) (w 0x1404880e50112 0x4e00b81510012 0xb4048c10b085d 0x54400480810026)) (q (w 0x19402080748027 0x54400988010f6a 0xf9c36e84be8027 0x19341b5813b043a) (w 0x1cbc022820504a6 0xd43b387610d42 0xbc09487471b5e 0xb94120819f0906))) (q (q (w 0x23c002854d0a4e 0x14400980cf0002 0x24072800102a2 0x2a009c10b085e) (w 0xca005c1030202 0x42c49d40138026 0xd8461b40138026 0xbe15c8c3a805b)) (q (w 0x2562020c2b9035d 0x362a009c013197e 0x14cc114407581fa 0x26a040c6031942) (w 0x82a00fc117003e 0x74c350821f00ee 0x1d9c0b383dd015e 0x1cc07d81290d4e)))) (q (q (q (w 0x11dc16980a1006a 0x67c2a6852705ce 0x2cc09188631182 0x39400b8033000a) (w 0xd602880130012 0x1d2039c01710a5 0x350c10282ed03b6 0x30c43b386db0d42)) (q (w 0x9042aa82e7033e 0x214c05f884280eb 0x1d40428a2d002e 0x14120819f0aaa) (w 0x1d6004801300a2 0x1d603a89410069 0x33c0cf80bf0f81 0x4c0288075000a))) (q (q (w 0x262401a40758012 0xd601980750fa6 0x4c0288b8f0009 0x1f203ac0350012) (w 0xd444580e10112 0x5c488407780ea 0x22ac03b800500b2 0x14403a888b0f56)) (q (w 0xd601980350026 0x5c203ac0bb00fd 0xafc08680151496 0x204012802b0c0a) (w 0x4242ce802b0026 0x1402880e510c6 0x560048013006a 0x9608981090c09))))))) (q (q (q (q (q (q (w 0x5601a802b002a 0x1de00b81e701c9 0x17bc08486050226 0x5601a80150056) (w 0x1acc02d80db03d1 0x63c01d865f0cba 0x168c10e852f008e 0x114102820b015e)) (q (w 0x1b2435c86a90d3a 0x1b4c36a86d7003a 0xd0404f8a6b0da2 0xb940b7819f0482) (w 0x4c028854d0a4e 0x560048005002a 0xd400a85ef00ed 0x5408480cf1286))) (q (q (w 0xac0124015806a 0x96004800101ca 0x272c02c834f09f5 0x7cc1f586d3003a) (w 0x67c2a6802505ca 0x144293824d000a 0x240098175006a 0x2fdc479401d802a)) (q (w 0x1440718be901a6 0x4c0ba8065002e 0xac002819f0482 0xc9c042402580a2) (w 0x26ac155835d01c6 0x5d400b802510a6 0x140cf82410026 0x74028802b0212)))) (q (q (q (w 0xd4004800101ca 0x2242000c033002a 0x13403a4015857e 0x40048015151a) (w 0x762928b06802b 0x9600082bd00d9 0x2302015c98901c9 0x9242a6801d01f6)) (q (w 0x20c340401d8056 0x92417287d31182 0x1534124801d01f6 0x4028802501da) (w 0x2400a80050026 0x408389590003 0x4e22d80e68003 0x2ca00ac5c70001))) (q (q (w 0x3dc0118017052a 0x170c000401d8002 0x19240d6805c804b 0xbd408280b50162) (w 0x1b2423f816b0152 0x1d8439786950eb6 0x1a842aa819f008a 0x417589df0ece)) (q (w 0x171c039402b80a2 0x8c059805f1692 0xd600b800101ee 0xee00b804b0001) (w 0x3ac234809700dd 0x1e40cd84fb0242 0x38c01880ab0072 0x325c34a872f0e4a))))) (q (q (q (q (w 0x2143b387610eca 0xbac23f802b1512 0xd40b5803b0aaa 0x3400782b9033e) (w 0x36400e80cf002e 0x14407b80230192 0xe1c020400d8002 0x6c400080f70012)) (q (w 0x7a006c017001a 0x3c400c400f878e 0x8a41dc800e803b 0x14c04986050bba) (w 0x342ce801b022e 0x407b8009070e 0x3dc05e893a801f 0xa4200dc0330002))) (q (q (w 0x1f4c116804d1b22 0x18e408a88f5088e 0xae4028893b0bae 0x3401980f70012) (w 0x6e00e801b0002 0x110c065807b10a9 0x9449d85d70c72 0xae400d82950b8e)) (q (w 0xcc00080f70012 0x407b800903ae 0x54c007401b8066 0x6d421b806a801f) (w 0x22dc2e185d702fe 0xae400a88430b8a 0x401980f70012 0x6d41a181d4803f)))) (q (q (q (w 0x54424802501e6 0x14400f89d90032 0x407b8009001a 0x22da00cc01b0066) (w 0x7e00085c51546 0x1ec3dc815d005d 0x24ec2eb84430196 0x5400f83df1416)) (q (w 0x1d8c3b2869d0e4a 0x153400c82950022 0xcc07b80090572 0x34000801b00a2) (w 0x3dc004803303ae 0x201446040118002 0x5600080f70012 0xf7c07c80d50e8d))) (q (q (w 0x340288011002a 0xdf4016801c8033 0xf40a88a4f011e 0x914028819f0a9a) (w 0x641c3800d0022 0x6e00080f70012 0x19640a8800f011d 0x14400a836b0e66)) (q (w 0x293c1be801d001a 0x3dc00483870022 0x267a007c0190002 0x3c42a82751636) (w 0x1cd435781cd0346 0x7400a803906d6 0x544527808f06fa 0xe1c00d82b9007a)))))) (q (q (q (q (q (w 0x407b80090032 0x442938245033e 0x3fa007c00d00a2 0x34028800f004e) (w 0x407b80090022 0x3607b80088003 0x1ee2000c0010009 0x2007c849052a)) (q (w 0xffc02b401189fe 0xdb4000401587ee 0x6e2b980008033 0x200ec5030001) (w 0x3364000401f8ac2 0x9643b80008047 0x2013c04f0001 0x124000402b8232))) (q (q (w 0xc63c48000805b 0x201ac0870001 0x32c016400181a2 0x35c02b402d8572) (w 0x2c031837907ea 0x4400c82570a66 0x240068017003a 0x2e4c4802d000a)) (q (w 0x7400f80150045 0x28a006c0270022 0x2a008c01b003e 0x9c008400b801a) (w 0x2e0058024801b 0x170c00540118b96 0x2c1d38012802b 0x6617581288027)))) (q (q (q (w 0xac65080131629 0x41c00b80270c0a 0x46c5a94013802a 0xae4009885500d2) (w 0x1cc42187b9000a 0x541978011005e 0x6442a401b8016 0xcc23c851f07be)) (q (w 0x3c009810710b6 0x4401780731086 0x6c00280e1002a 0x2ca400d81510016) (w 0x224004c009001f 0x22c04a80028023 0xdc5248007028e 0x6741a486a90e4a))) (q (q (w 0x29ac36a86d90332 0x5d423f840d150a 0x24002824105ca 0x1e5a001c00b0072) (w 0x175a003c23100c2 0x38a009c2bd0062 0x49c064808d0006 0x4400b800508fe)) (q (w 0x2403280130066 0x267c42940038016 0x6600580170b96 0x1c005899f1271) (w 0x1b5c354869f0d3a 0xb9400c896b0daa 0x5c00281230022 0x2403280130066))))) (q (q (q (w 0xd400040078016 0x24440138ac512ce 0x340004017802e 0x23040138ac512ce) (w 0x25ac36a83491432 0x1c0558021002e 0xb9400980330006 0x2403280050022)) (q (w 0x15440218a9c8003 0x24002824905ce 0x406787c10a3e 0x64c56040038016) (w 0xc3e940078016 0x1c2000c001000e 0x1543b1869d014e 0x92407282e70aa2))) (q (q (w 0x14000803f019e 0xe007800b0012 0xfc0c985cb0239 0x3c00580090002) (w 0x14001807c800b 0x242000c00f0002 0x19a001c001002a 0x16ec1fe80dd02b2)) (q (w 0x2e404e843f1356 0x54085802906fe 0xfc165800b0002 0x262400580090006) (w 0x4a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h28 h44 h58 h59 h64 h66 h82 h90 h94 h100 h113 h116 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3984,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1092,Z2112,(R Z3205 u122 122)⟩,⟨⟨Z360,Z4071,Z360,Z360⟩,(R u121 Z1277 121),Z2346,Z3427⟩,⟨⟨Z599,Z4152,Z599,Z599⟩,Z1564,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3707⟩,⟨Z800,Z1831,Z2806,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4002,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1148 7),Z2161,(R Z3260 u123 123)⟩,⟨⟨(R u65 Z422 65),Z4091,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1392 u123 123),Z2374,Z3481⟩,⟨Z675,Z1595,Z2654,Z3760⟩,⟨Z880,(R u101 Z1895 101),(R Z2880 u64 64),Z3927⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4037,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1193,Z2250,(R u124 Z3309 124)⟩,⟨⟨(R u90 Z478 90),(R Z4112 u100 100),(R u90 Z478 90),(R u90 Z478 90)⟩,(R u124 Z1438 124),Z2409,Z3572⟩,⟨(R u7 Z716 7),(R (R Z1632 u28 28) u64 64),Z2755,Z3824⟩,⟨Z970,(R u101 Z1938 101),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4054,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1222,(R u101 Z2311 101),Z3353⟩,⟨⟨Z546,Z4133,Z546,Z546⟩,Z1509,(R (R Z2460 u44 44) u64 64),Z3633⟩,⟨Z759,Z1727,Z2784,Z3876⟩,⟨Z1028,Z2029,(R u121 Z3138 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1101,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u71 Z365 71),Z4075,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2359,Z3436⟩,⟨⟨(R Z623 u5 5),Z4157,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1579,(R u59 Z2599 59),Z3713⟩,⟨Z810,(R Z1843 u44 44),Z2811,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4007,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1165 71),(R Z2168 u122 122),Z3292⟩,⟨⟨Z436,Z4096,Z436,Z436⟩,(R u90 Z1423 90),Z2378,Z3510⟩,⟨Z685,Z1603,Z2663,Z3764⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),(R Z2884 u64 64),Z3932⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4041,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1197,(R u124 Z2261 124),Z3319⟩,⟨⟨Z493,Z4116,Z493,Z493⟩,(R (R Z1469 u25 25) u61 61),Z2418,Z3589⟩,⟨(R u7 Z725 7),(R Z1656 u94 94),Z2762,Z3828⟩,⟨(R Z991 u28 28),Z1957,(R u59 (R u57 Z3013 57) 59),Z3952⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4058,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1229,Z2325,Z3382⟩,⟨⟨(R Z567 u28 28),Z4138,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1516,Z2483,Z3653⟩,⟨Z770,Z1734,Z2791,Z3880⟩,⟨(R Z1049 u5 5),Z2034,(R u121 Z3149 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3992,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1123 u82 82) u94 94),Z2145,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4080 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2366,Z3452⟩,⟨⟨Z632,Z4163,Z632,Z632⟩,Z1583,(R (R Z2643 u113 113) u116 116),Z3750⟩,⟨(R (R Z833 u25 25) u49 49),(R u37 Z1876 37),Z2834,Z3919⟩⟩,⟨⟨⟨Z156,Z4011,Z156,Z156⟩,(R u71 Z1172 71),Z2197,(R u124 Z3297 124)⟩,⟨⟨Z451,Z4102,Z451,Z451⟩,(R u124 Z1429 124),Z2382,Z3517⟩,⟨(R Z699 u94 94),Z1608,(R (R Z2722 u49 49) u61 61),Z3780⟩,⟨Z947,(R u37 Z1909 37),(R Z2906 u116 116),Z3938⟩⟩,⟨⟨⟨Z288,Z4045,Z288,Z288⟩,Z1205,Z2276,Z3328⟩,⟨⟨Z500,Z4123,Z500,Z500⟩,(R Z1496 u94 94),Z2432,Z3614⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1672 1) 37),Z2768,Z3832⟩,⟨(R Z995 u28 28),(R u37 (R u7 Z1974 7) 37),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z3956⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4063,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1233,Z2335,Z3388⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4142,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1555,Z2541,Z3661⟩,⟨Z775,(R (R Z1761 u66 66) u100 100),Z2795,Z3896⟩,⟨Z1056,(R Z2059 u100 100),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨Z61,Z3997,Z61,Z61⟩,(R u7 Z1137 7),Z2152,Z3247⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4087,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R (R Z1362 u25 25) u28 28),Z2370,Z3471⟩,⟨(R Z651 u69 69),Z1590,Z2648,Z3756⟩,⟨Z865,(R u101 Z1889 101),Z2855,Z3923⟩⟩,⟨⟨⟨Z161,Z4016,Z161,Z161⟩,Z1183,(R Z2217 u123 123),(R u124 Z3303 124)⟩,⟨⟨(R u90 Z469 90),(R Z4107 u100 100),(R u90 Z469 90),(R u90 Z469 90)⟩,(R u124 (R u90 Z1433 90) 124),Z2392,Z3528⟩,⟨(R Z704 u94 94),(R (R Z1628 u28 28) u64 64),(R u101 Z2740 101),Z3806⟩,⟨Z958,(R u101 Z1933 101),(R Z2911 u116 116),Z3943⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4050,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1217,(R (R Z2299 u41 41) u61 61),Z3337⟩,⟨⟨Z529,Z4129,Z529,Z529⟩,Z1502,(R (R Z2456 u44 44) u64 64),Z3618⟩,⟨(R u71 Z748 71),Z1712,Z2773,Z3868⟩,⟨(R (R Z1022 u82 82) u116 116),(R u101 (R u71 Z2000 71) 101),(R u124 (R (R Z3104 u116 116) u122 122) 124),Z3961⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4067 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 (R u90 Z1270 90) 121),Z2342,Z3405⟩,⟨⟨Z588,Z4147,Z588,Z588⟩,Z1559,(R (R Z2565 u49 49) u58 58),Z3689⟩,⟨Z780,(R Z1813 u100 100),Z2799,Z3900⟩,⟨(R Z1072 u69 69),(R u121 Z2100 121),(R (R Z3183 u58 58) u61 61),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3985,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1097,Z2117,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u71 Z362 71),Z4072,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1279 121),Z2348,Z3432⟩,⟨⟨Z602,Z4153,Z602,Z602⟩,Z1566,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3708⟩,⟨Z804,(R Z1839 u44 44),Z2807,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4003,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1149 7),(R Z2164 u122 122),(R Z3262 u123 123)⟩,⟨⟨(R u65 Z424 65),Z4092,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1393 u123 123),Z2375,Z3501⟩,⟨Z678,Z1597,Z2657,Z3761⟩,⟨Z917,(R u101 Z1898 101),(R Z2881 u64 64),Z3928⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4038 u100 100),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1194,(R u124 Z2252 124),Z3314⟩,⟨⟨(R u90 Z482 90),(R Z4113 u100 100),(R u90 Z482 90),(R u90 Z482 90)⟩,(R u124 Z1439 124),Z2411,Z3574⟩,⟨(R u7 Z719 7),Z1641,Z2757,Z3825⟩,⟨Z977,(R u101 Z1939 101),(R u59 (R u57 Z3010 57) 59),Z3949⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4055,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1223,(R u101 Z2317 101),Z3372⟩,⟨⟨Z547,Z4134,Z547,Z547⟩,Z1510,(R (R Z2461 u44 44) u64 64),Z3635⟩,⟨Z764,Z1728,Z2786,Z3877⟩,⟨Z1032,Z2030,(R u121 Z3142 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3989,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1102,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3211⟩,⟨⟨(R u71 Z366 71),Z4077,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2361,Z3437⟩,⟨⟨Z628,Z4158,Z628,Z628⟩,Z1580,Z2613,Z3715⟩,⟨Z811,(R Z1844 u44 44),Z2815,Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4008,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1167 71),Z2170,Z3293⟩,⟨⟨Z440,Z4099,Z440,Z440⟩,(R u124 (R u90 Z1424 90) 124),Z2379,Z3512⟩,⟨Z689,Z1604,Z2666,Z3775⟩,⟨Z926,Z1905,(R Z2885 u64 64),Z3935⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4042,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1199,(R u124 Z2265 124),Z3321⟩,⟨⟨Z496,Z4118,Z496,Z496⟩,(R (R Z1470 u25 25) u61 61),Z2420,Z3610⟩,⟨(R u71 Z733 71),Z1657,Z2764,Z3829⟩,⟨(R Z992 u28 28),(R u37 (R u7 Z1962 7) 37),(R u59 (R u57 Z3014 57) 59),Z3953⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4059,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1230,Z2329,Z3384⟩,⟨⟨(R Z568 u44 44),Z4139,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1520,Z2484,Z3654⟩,⟨Z771,Z1735,Z2792,Z3881⟩,⟨Z1050,Z2035,(R u121 Z3150 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3993,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1124 u82 82) u94 94),Z2147,Z3239⟩,⟨⟨Z386,Z4083,Z386,Z386⟩,Z1341,Z2367,Z3454⟩,⟨⟨Z635,Z4164,Z635,Z635⟩,Z1585,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3752⟩,⟨(R u65 Z849 65),(R u37 Z1879 37),Z2837,Z3920⟩⟩,⟨⟨⟨Z158,Z4012,Z158,Z158⟩,(R u71 Z1174 71),Z2201,Z3298⟩,⟨⟨Z453,(R Z4103 u100 100),Z453,Z453⟩,(R u124 Z1430 124),Z2385,Z3519⟩,⟨(R Z701 u94 94),Z1609,(R u101 Z2729 101),Z3782⟩,⟨Z948,(R u37 Z1910 37),(R Z2907 u116 116),Z3939⟩⟩,⟨⟨⟨Z293,Z4046,Z293,Z293⟩,Z1209,(R u37 Z2278 37),Z3331⟩,⟨⟨Z503,Z4124,Z503,Z503⟩,(R Z1497 u94 94),Z2434,Z3615⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1692 65) 101),Z2770,Z3854⟩,⟨(R Z996 u28 28),(R u101 (R u71 Z1988 71) 101),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z3958⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4064,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1234,Z2339,Z3390⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4143,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1556,Z2560,Z3663⟩,⟨Z776,Z1765,Z2796,Z3897⟩,⟨Z1058,(R Z2060 u100 100),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨Z88,Z3998,Z88,Z88⟩,(R u7 Z1143 7),Z2154,Z3257⟩,⟨⟨(R u65 Z415 65),Z4088,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1389 u123 123),Z2371,Z3475⟩,⟨Z652,Z1591,Z2650,Z3757⟩,⟨Z868,(R u101 Z1890 101),Z2856,Z3924⟩⟩,⟨⟨⟨Z163,Z4034,Z163,Z163⟩,Z1184,(R Z2219 u123 123),Z3304⟩,⟨⟨(R u90 Z472 90),(R Z4108 u100 100),(R u90 Z472 90),(R u90 Z472 90)⟩,(R u90 Z1434 90),Z2406,Z3530⟩,⟨Z705,(R (R Z1629 u28 28) u64 64),(R u101 Z2742 101),Z3818⟩,⟨Z964,(R u101 Z1934 101),(R u121 Z2940 121),Z3944⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4051,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1219,(R u101 Z2304 101),Z3339⟩,⟨⟨Z535,Z4130,Z535,Z535⟩,Z1503,(R Z2457 u44 44),Z3619⟩,⟨(R u71 Z749 71),Z1723,Z2780,Z3873⟩,⟨Z1023,Z2011,(R u121 Z3132 121),Z3963⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4068,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 (R u90 Z1271 90) 121),Z2343,Z3408⟩,⟨⟨Z595,Z4148,Z595,Z595⟩,Z1560,(R Z2567 u58 58),Z3690⟩,⟨Z788,(R Z1814 u100 100),Z2800,Z3901⟩,⟨(R Z1075 u69 69),(R u121 Z2102 121),(R (R Z3184 u58 58) u64 64),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1098,Z2135,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u71 Z363 71),Z4073,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1280 121),Z2356,Z3433⟩,⟨⟨Z605,Z4154,Z605,Z605⟩,Z1569,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3710⟩,⟨Z805,(R Z1840 u44 44),Z2808,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4004,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1161 71),(R Z2166 u122 122),(R Z3263 u123 123)⟩,⟨⟨(R u65 Z428 65),Z4094,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u90 Z1421 90),Z2376,Z3508⟩,⟨Z679,Z1598,Z2659,Z3762⟩,⟨Z919,(R u101 Z1899 101),Z2882,Z3930⟩⟩,⟨⟨⟨Z261,Z4039,Z261,Z261⟩,Z1195,(R u124 Z2255 124),Z3317⟩,⟨⟨(R u90 Z485 90),Z4114,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u124 Z1440 124),Z2414,Z3578⟩,⟨(R u7 Z722 7),(R Z1654 u94 94),Z2758,Z3826⟩,⟨Z982,(R u101 Z1940 101),(R u59 (R u57 Z3011 57) 59),Z3950⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4056,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1224,(R u101 Z2320 101),Z3373⟩,⟨⟨Z551,Z4135,Z551,Z551⟩,Z1514,Z2474,Z3645⟩,⟨Z765,Z1730,Z2788,Z3878⟩,⟨Z1038,Z2031,(R u121 Z3143 121),(R Z3968 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3990,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1105,(R (R Z2142 u41 41) u58 58),(R u59 Z3230 59)⟩,⟨⟨(R u71 Z368 71),Z4078,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2362,Z3439⟩,⟨⟨Z629,Z4160,Z629,Z629⟩,Z1581,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3716⟩,⟨(R u1 Z814 1),(R u37 Z1873 37),Z2831,Z3914⟩⟩,⟨⟨⟨Z141,Z4009,Z141,Z141⟩,(R u71 Z1169 71),Z2188,(R u124 Z3295 124)⟩,⟨⟨Z441,Z4100,Z441,Z441⟩,(R u124 Z1427 124),Z2380,Z3514⟩,⟨Z691,Z1605,Z2700,Z3776⟩,⟨Z943,(R u37 Z1906 37),Z2887,Z3936⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4043,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1200,(R u124 Z2268 124),Z3322⟩,⟨⟨Z497,Z4120,Z497,Z497⟩,(R Z1494 u94 94),Z2424,Z3612⟩,⟨(R u71 Z736 71),(R Z1658 u94 94),Z2766,Z3830⟩,⟨Z993,(R u37 (R u7 Z1971 7) 37),(R u59 (R u57 Z3015 57) 59),Z3954⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4060,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1231,Z2330,Z3385⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4140,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1553,Z2485,Z3656⟩,⟨Z773,Z1755,Z2793,Z3884⟩,⟨Z1051,Z2051,Z3155,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3994,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1127 u82 82) u94 94),Z2148,Z3241⟩,⟨⟨(R u1 Z389 1),Z4085,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1358,Z2368,Z3458⟩,⟨⟨Z644,Z4167,Z644,Z644⟩,Z1588,(R (R Z2645 u116 116) u123 123),Z3753⟩,⟨(R u65 Z851 65),(R u37 Z1880 37),Z2841,Z3921⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,(R u71 Z1175 71),Z2203,(R u124 Z3301 124)⟩,⟨⟨Z455,(R Z4105 u100 100),Z455,Z455⟩,(R u90 Z1431 90),Z2388,Z3524⟩,⟨(R Z702 u94 94),Z1614,(R u101 Z2734 101),Z3783⟩,⟨Z952,(R u37 Z1912 37),Z2909,Z3940⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4048,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1210,(R u37 Z2285 37),Z3335⟩,⟨⟨Z515,Z4125,Z515,Z515⟩,(R Z1498 u94 94),Z2435,Z3616⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1698 65) 101),Z2771,Z3861⟩,⟨(R (R Z1018 u82 82) u116 116),(R u101 (R u71 Z1997 71) 101),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z3959⟩⟩,⟨⟨⟨Z334,Z4065,Z334,Z334⟩,(R u121 (R u90 Z1265 90) 121),Z2340,Z3397⟩,⟨⟨Z576,Z4145,Z576,Z576⟩,Z1557,(R (R Z2562 u49 49) u58 58),Z3665⟩,⟨Z777,Z1773,Z2797,Z3898⟩,⟨Z1060,(R u121 Z2093 121),(R (R (R Z3181 u58 58) u61 61) u64 64),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4000,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1145 7),Z2156,(R Z3258 u123 123)⟩,⟨⟨(R u65 Z418 65),Z4089,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1390 u123 123),Z2372,Z3477⟩,⟨Z664,Z1592,Z2651,Z3758⟩,⟨Z876,(R u101 Z1891 101),Z2859,Z3925⟩⟩,⟨⟨⟨Z164,Z4035,Z164,Z164⟩,Z1187,(R Z2220 u123 123),(R u124 Z3307 124)⟩,⟨⟨Z473,(R Z4109 u100 100),Z473,Z473⟩,(R u124 (R u90 Z1435 90) 124),Z2407,Z3534⟩,⟨(R u7 Z710 7),(R Z1630 u64 64),Z2753,Z3820⟩,⟨Z966,(R u101 Z1936 101),(R u121 Z2941 121),Z3945⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4052,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1220,(R u101 Z2307 101),Z3351⟩,⟨⟨Z540,Z4131,Z540,Z540⟩,Z1504,(R (R Z2458 u44 44) u64 64),Z3620⟩,⟨(R u71 Z751 71),Z1724,Z2781,Z3874⟩,⟨Z1025,Z2025,(R u121 Z3136 121),Z3964⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4069,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1274 121),Z2344,Z3413⟩,⟨⟨Z596,Z4149,Z596,Z596⟩,Z1562,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3691⟩,⟨Z794,Z1824,Z2802,Z3902⟩,⟨Z1076,(R u121 Z2106 121),Z3186,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3987 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1100,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u71 Z364 71),Z4074,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u90 Z1317 90),Z2358,Z3434⟩,⟨⟨Z609,Z4156,Z609,Z609⟩,Z1571,Z2594,Z3712⟩,⟨Z807,(R Z1842 u44 44),Z2810,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4005 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1163 71),(R Z2167 u122 122),(R u124 Z3291 124)⟩,⟨⟨(R u65 Z431 65),Z4095,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u90 Z1422 90),Z2377,Z3509⟩,⟨Z683,Z1600,Z2660,Z3763⟩,⟨Z922,(R u101 Z1901 101),(R Z2883 u64 64),Z3931⟩⟩,⟨⟨⟨Z264,Z4040,Z264,Z264⟩,Z1196,(R u124 Z2259 124),Z3318⟩,⟨⟨(R Z488 u66 66),Z4115,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1447,Z2415,Z3579⟩,⟨(R u7 Z723 7),(R Z1655 u94 94),Z2760,Z3827⟩,⟨Z989,(R u101 Z1941 101),(R u59 (R u57 Z3012 57) 59),Z3951⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4057,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1228,(R u101 Z2322 101),Z3380⟩,⟨⟨Z557,Z4136,Z557,Z557⟩,Z1515,Z2482,Z3651⟩,⟨Z768,Z1732,Z2790,Z3879⟩,⟨(R Z1047 u5 5),Z2033,(R u121 Z3144 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3991,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1118,(R (R Z2143 u44 44) u58 58),Z3231⟩,⟨⟨(R u71 Z369 71),(R Z4079 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2365,Z3443⟩,⟨⟨Z631,Z4161,Z631,Z631⟩,Z1582,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3739⟩,⟨(R u1 Z823 1),(R u37 Z1875 37),Z2832,(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z155,Z4010,Z155,Z155⟩,(R u71 Z1171 71),(R (R Z2192 u41 41) u44 44),(R u124 Z3296 124)⟩,⟨⟨Z444,Z4101,Z444,Z444⟩,Z1428,Z2381,Z3515⟩,⟨Z696,Z1606,(R u37 Z2716 37),Z3778⟩,⟨Z945,(R u37 Z1907 37),Z2888,Z3937⟩⟩,⟨⟨⟨Z287,Z4044,Z287,Z287⟩,Z1202,(R Z2271 u100 100),Z3327⟩,⟨⟨Z499,Z4121,Z499,Z499⟩,(R Z1495 u94 94),Z2430,Z3613⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1666 1) 37),Z2767,Z3831⟩,⟨(R Z994 u28 28),(R u37 (R u7 Z1973 7) 37),(R u124 Z3097 124),Z3955⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4061,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1232,Z2333,Z3386⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4141,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1554,Z2487,Z3660⟩,⟨Z774,(R (R Z1760 u66 66) u100 100),Z2794,Z3895⟩,⟨Z1054,Z2052,Z3158,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3995,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1128 u82 82) u94 94),Z2150,Z3246⟩,⟨⟨(R u1 Z398 1),Z4086,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u59 Z1360 59),Z2369,Z3469⟩,⟨(R Z647 u69 69),Z1589,(R (R Z2646 u113 113) u123 123),Z3754⟩,⟨(R (R Z859 u82 82) u113 113),(R u37 (R Z1888 u5 5) 37),Z2843,Z3922⟩⟩,⟨⟨⟨Z160,Z4015,Z160,Z160⟩,Z1182,Z2205,(R u124 Z3302 124)⟩,⟨⟨(R Z465 u26 26),(R Z4106 u100 100),(R Z465 u26 26),(R Z465 u26 26)⟩,(R u90 Z1432 90),Z2389,Z3527⟩,⟨(R Z703 u94 94),(R Z1627 u28 28),(R u101 Z2736 101),Z3801⟩,⟨Z956,(R u101 Z1932 101),(R Z2910 u116 116),Z3941⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4049,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1212,(R u37 Z2291 37),Z3336⟩,⟨⟨Z519,Z4128,Z519,Z519⟩,Z1499,Z2444,Z3617⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1703 65) 101),Z2772,Z3866⟩,⟨(R (R Z1020 u82 82) u116 116),(R u101 (R u71 Z1999 71) 101),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z3960⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4066,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 (R u90 Z1268 90) 121),Z2341,Z3401⟩,⟨⟨Z581,Z4146,Z581,Z581⟩,Z1558,(R (R Z2563 u49 49) u58 58),Z3670⟩,⟨Z778,Z1791,Z2798,Z3899⟩,⟨Z1067,(R u121 Z2096 121),(R (R Z3182 u61 61) u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4001,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1146 7),Z2158,(R Z3259 u123 123)⟩,⟨⟨(R u65 Z421 65),Z4090,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1391 u123 123),Z2373,Z3479⟩,⟨Z671,Z1594,Z2653,Z3759⟩,⟨Z877,(R u101 Z1892 101),Z2866,Z3926⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4036,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1191,(R Z2221 u123 123),(R u124 Z3308 124)⟩,⟨⟨(R u90 Z476 90),(R Z4110 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,(R u124 (R u90 Z1436 90) 124),Z2408,Z3545⟩,⟨(R u7 Z713 7),(R (R Z1631 u28 28) u64 64),Z2754,Z3823⟩,⟨Z968,(R u101 Z1937 101),(R u121 Z2944 121),Z3947⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4053 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1221,(R u101 Z2310 101),Z3352⟩,⟨⟨Z541,Z4132,Z541,Z541⟩,Z1508,(R Z2459 u64 64),Z3632⟩,⟨Z758,Z1726,Z2783,Z3875⟩,⟨Z1027,Z2028,(R u121 Z3137 121),Z3965⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4070,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1276 121),Z2345,Z3424⟩,⟨⟨Z597,Z4151,Z597,Z597⟩,Z1563,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3696⟩,⟨Z799,Z1830,Z2803,Z3905⟩,⟨Z1089,(R u121 Z2109 121),Z3187,Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
