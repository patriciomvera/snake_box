import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2401355 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277089) (lf 155653) (lf 155653)) (lf 8264866511433774596240) (lf 1564859) (lf 15772475619)) (node (node (lf 1433759) (lf 3359063) (lf 1433759) (lf 1433759)) (lf 127005875314855) (lf 5436448781) (lf 15772442795)) (node (node (lf 99516339626117) (lf 92369177608216) (lf 99516339626117) (lf 99516339626117)) (lf 4228259887) (lf 103367511432038939215151174) (lf 132507192107217)) (node (lf 981886983952621714) (lf 33538930286629) (lf 123709890977949) (lf 16980590812))) (node (node (node (lf 4630683653) (lf 3440941) (lf 4630683653) (lf 4630683653)) (lf 29139809902627) (lf 12752126112) (lf 1062977070777794724)) (node (node (lf 11879587985) (lf 3490145) (lf 11879587985) (lf 11879587985)) (lf 89462576903014139050622984) (lf 62128917192781) (lf 68726792429613)) (node (node (lf 47832446984211) (lf 1736788) (lf 47832446984211) (lf 47832446984211)) (lf 8781505959783715651750) (lf 1777753) (lf 811059)) (node (lf 720662262378037388) (lf 1499191) (lf 9298154428528259072156) (lf 3195139))) (node (node (node (lf 1188972292932182020) (lf 3359035) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 99517145063587) (lf 125908377182341) (lf 8781695141208057757862)) (node (node (lf 14161240211) (lf 3162479) (lf 14161240211) (lf 14161240211)) (lf 25841543503907) (lf 6107603027) (lf 139104127590573)) (node (lf 963870386419851410) (lf 11879686313) (lf 6376104027) (lf 7986798647)) (node (lf 10805829783) (lf 31339772813353) (lf 1008928926708973726) (lf 3293449))) (node (node (node (lf 9887797112474236461060) (lf 3260743) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8412490009117514285188) (lf 15638143113) (lf 15638257833)) (node (node (lf 46731190509573) (lf 3506547) (lf 46731190509573) (lf 46731190509573)) (lf 1053944579064422562) (lf 12544200349672429731860) (lf 16040943847)) (node (lf 972865490711134344) (lf 3959873587) (lf 68725987057755) (lf 16980599003)) (node (lf 53328528744465) (lf 68723570860085) (lf 123710025212065) (lf 3326231)))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (lf 87650737709102135901454371) (lf 1564847) (lf 1876069)) (node (node (lf 2214731785) (lf 3490135) (lf 2214731785) (lf 2214731785)) (lf 819750800968704162) (lf 7315496973) (lf 68727060930667)) (node (node (lf 6641530511650192507012) (lf 94569274638376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243495) (lf 103367511432038389123694614) (lf 1085498367919587504)) (node (lf 51129505521691) (lf 93089501971846011145191444) (lf 123709890928845) (lf 16846151871))) (node (node (node (lf 11074084997) (lf 3375413) (lf 11074084997) (lf 11074084997)) (lf 55528894275619) (lf 55531042021381) (lf 61029808365639)) (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (lf 89464347826477860678582280) (lf 16174948557) (lf 139104396091627)) (node (node (lf 87421443301523) (lf 1884262) (lf 87421443301523) (lf 87421443301523)) (lf 62125695688745) (lf 53332287332377) (lf 2023651)) (node (lf 990879889489035404) (lf 93694038668630720082395158) (lf 53332690001951) (lf 3285391))) (node (node (node (lf 92919001325701) (lf 3277119) (lf 92919001325701) (lf 92919001325701)) (lf 125906229436579) (lf 21878325319) (lf 1908841)) (node (node (lf 29138736029715) (lf 3309935) (lf 29138736029715) (lf 29138736029715)) (lf 32438747488291) (lf 12470404365078758055954) (lf 9298240007368015970476)) (node (lf 84628054252200188107210772) (lf 16174686381) (lf 14967087323) (lf 2023607)) (node (lf 12819095707) (lf 1531963) (lf 70925010329633) (lf 3162383))) (node (node (node (lf 95118293082253) (lf 3244363) (lf 95118293082253) (lf 95118293082253)) (lf 30239724216359) (lf 1044953874094915720) (lf 16175145129)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (lf 59926672416781) (lf 119311307530437) (lf 1974385)) (node (lf 32437539397651) (lf 3959840787) (lf 53332555767885) (lf 2056379)) (node (lf 10805829789) (lf 33538661785629) (lf 1013431976446263456) (lf 3473689)))) (node (node (node (node (lf 1089541) (lf 3408169) (lf 1089541) (lf 1089541)) (lf 15235063971) (lf 12819325111) (lf 13134550210374361710628)) (node (node (lf 5436088337) (lf 3162463) (lf 5436088337) (lf 5436088337)) (lf 1384489) (lf 14832738501) (lf 68726792478765)) (node (node (lf 7822230220957683957892) (lf 138550008840236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819243183) (lf 119311441649815) (lf 1007735)) (node (lf 51129237020685) (lf 11363464594523139899412) (lf 123709890863261) (lf 137455464071358))) (node (node (node (lf 11074183301) (lf 3506485) (lf 11074183301) (lf 11074183301)) (lf 29139809902597) (lf 15369609413) (lf 108202919607636519910162470)) (node (node (lf 82814444134824463330082835) (lf 3539301) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318121824393) (lf 132505178579089) (lf 139104127639725)) (node (lf 118208171548823) (lf 62125695639569) (lf 119311441764505) (lf 2056403)) (node (lf 6375612447) (lf 93696104730989123407757334) (lf 15101321435) (lf 3449251))) (node (node (node (lf 10268844169) (lf 3178821) (lf 10268844169) (lf 10268844169)) (lf 99517145063557) (lf 14564253893) (lf 62129454227497)) (node (node (lf 46732801122323) (lf 3441009) (lf 46732801122323) (lf 46732801122323)) (lf 102815948431523) (lf 14698602707) (lf 62129856897071)) (node (lf 88520954929301) (lf 132503030800529) (lf 14967070931) (lf 2056315)) (node (lf 14966841503) (lf 855786745484361882) (lf 70925010280529) (lf 3293455))) (node (node (node (lf 112711552966797) (lf 3178833) (lf 112711552966797) (lf 112711552966797)) (lf 56628540137507) (lf 876635) (lf 7449960491)) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (lf 97318390292645) (lf 990910679573217428) (lf 62129856913489)) (node (lf 87421711769747) (lf 12148170899) (lf 53332555702301) (lf 14020102025499227553884)) (node (lf 15100813471) (lf 1564735) (lf 7181475939) (lf 3195163)))) (node (node (node (node (lf 4630585349) (lf 3522857) (lf 4630585349) (lf 4630585349)) (lf 15235113123) (lf 12752126112) (lf 1062977070778040516)) (node (node (lf 14026940557) (lf 3318163) (lf 14026940557) (lf 14026940557)) (lf 57728185999399) (lf 14832738445) (lf 68727060930637)) (node (node (lf 47830433718291) (lf 102266795671606) (lf 47830433718291) (lf 47830433718291)) (lf 16040452267) (lf 9076798002144061571222) (lf 1007715)) (node (lf 85837127663781805736230924) (lf 12148162708) (lf 139103053652125) (lf 70926889525345))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (lf 55528894341157) (lf 15369543813) (lf 131407277777095)) (node (node (lf 14161191059) (lf 3539303) (lf 14161191059) (lf 14161191059)) (lf 1044928033423917192) (lf 132506252353681) (lf 139104396091597)) (node (lf 118209782210711) (lf 132503030849709) (lf 123709622493337) (lf 1728691)) (node (lf 4228112407) (lf 1107989974220161174) (lf 15101321375) (lf 3547567))) (node (node (node (lf 1155085) (lf 3342661) (lf 1155085) (lf 1155085)) (lf 125906229502117) (lf 14027366537) (lf 15638257893)) (node (node (lf 29138736029701) (lf 3359091) (lf 29138736029701) (lf 29138736029701)) (lf 129205167055019) (lf 1744981) (lf 16175194347)) (node (lf 720660063086346376) (lf 3691421747) (lf 16846119067) (lf 8255266875)) (node (lf 53328528793625) (lf 1126002723126591642) (lf 106390194929471084095471648) (lf 3178773))) (node (node (node (lf 385041) (lf 3424597) (lf 385041) (lf 385041)) (lf 100616656707747) (lf 1925339) (lf 15906726115)) (node (node (lf 117108525703317) (lf 3539325) (lf 117108525703317) (lf 117108525703317)) (lf 1062946280693907620) (lf 1761367) (lf 111225344864161882050265136)) (node (lf 102815008776339) (lf 12550824099) (lf 68725718556701) (lf 14020088513050138345532)) (node (lf 10805780625) (lf 1432179319744348190) (lf 13060772241828668530722) (lf 3440925))))) (node (node (node (node (node (lf 286725) (lf 3359011) (lf 286725) (lf 286725)) (lf 1335331) (lf 12819292335) (lf 15504007331)) (node (node (lf 11678236816) (lf 3408215) (lf 11678236816) (lf 11678236816)) (lf 127005338427555) (lf 6241755205) (lf 9224444023324234498218)) (node (node (lf 117108525670533) (lf 116558433779736) (lf 117108525670533) (lf 117108525670533)) (lf 7449485359) (lf 103367511432038939215151126) (lf 132507192107185)) (node (lf 1286173) (lf 33538930286613) (lf 139103053766869) (lf 16980476124))) (node (node (node (lf 4630814725) (lf 3457325) (lf 4630814725) (lf 4630814725)) (lf 55528088969251) (lf 1441952) (lf 1892455)) (node (node (lf 14027071633) (lf 3514795) (lf 14027071633) (lf 14027071633)) (lf 89464347826477860678582308) (lf 62128917192721) (lf 59930162339885)) (node (node (lf 47832447049751) (lf 1753174) (lf 47832447049751) (lf 47832447049751)) (lf 1450033) (lf 53332287348821) (lf 679987)) (node (lf 8117288054694580748428) (lf 34638441930791) (lf 1826911) (lf 3227907))) (node (node (node (lf 84122371432581) (lf 3391803) (lf 84122371432581) (lf 84122371432581)) (lf 125905424130211) (lf 1026937276964839556) (lf 9076843046387410583718)) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32438747504683) (lf 5704933395) (lf 130307497500845)) (node (lf 1253401) (lf 97318390276241) (lf 6241869907) (lf 7986667575)) (node (lf 12819112095) (lf 31339772813337) (lf 1843297) (lf 3178765))) (node (node (node (lf 9887797121270329483268) (lf 3342663) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1368103) (lf 1044953874766020804) (lf 16175145189)) (node (node (lf 46732801187861) (lf 3539315) (lf 46732801187861) (lf 46732801187861)) (lf 1417261) (lf 12544182333624451366932) (lf 16040943791)) (node (lf 972865490711117960) (lf 3691405347) (lf 53332555816989) (lf 16980598971)) (node (lf 10625473221738958618640) (lf 33539064438813) (lf 1013431976714764496) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (lf 11208532131) (lf 1564831) (lf 59930162274341)) (node (node (lf 3288473609) (lf 3539287) (lf 3288473609) (lf 3288473609)) (lf 1035923583082487970) (lf 14027432133) (lf 62129722712109)) (node (node (lf 7822122132367603810436) (lf 1376296) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449600047) (lf 119311441748119) (lf 1085498367919390896)) (node (lf 15944730714125) (lf 11363464596172608782372) (lf 139103322218709) (lf 16040845503))) (node (node (node (lf 13221568645) (lf 3391797) (lf 13221568645) (lf 13221568645)) (lf 29140078370853) (lf 1459212463857246212) (lf 56631493189671)) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (lf 89464347826477860678565896) (lf 14027432081) (lf 132507057873069)) (node (node (lf 100615582834835) (lf 1966192) (lf 100615582834835) (lf 100615582834835)) (lf 26941055115281) (lf 1549291054346960920) (lf 2023635)) (node (lf 1302559) (lf 93696104730989123407855654) (lf 1576312652513886238) (lf 3293443))) (node (node (node (lf 10268778629) (lf 3326271) (lf 10268778629) (lf 10268778629)) (lf 99517413531813) (lf 15503909063) (lf 62129454243941)) (node (node (lf 46730922074131) (lf 3342703) (lf 46730922074131) (lf 46730922074131)) (lf 10994736874783114616866) (lf 14430150867) (lf 9298226494919463764140)) (node (lf 84628054252196339615170568) (lf 132503030833297) (lf 14832853203) (lf 16577781975)) (node (lf 14966579355) (lf 94905178124558541550665770) (lf 70925010313305) (lf 3211535))) (node (node (node (lf 112710479126669) (lf 3260747) (lf 112710479126669) (lf 112710479126669)) (lf 56628003282983) (lf 1044953874766020744) (lf 1080992019110461608)) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (lf 90673421238059478307651620) (lf 119311307530389) (lf 70926084202605)) (node (lf 50031738724379) (lf 12282405043) (lf 68725987057749) (lf 16846250171)) (node (lf 123705863954589) (lf 68723570810925) (lf 1013430876934635680) (lf 3490073)))) (node (node (node (node (lf 872488965) (lf 3424553) (lf 872488965) (lf 872488965)) (lf 11476983971) (lf 12819325103) (lf 13134568224772871192612)) (node (node (lf 5436219409) (lf 3211615) (lf 5436219409) (lf 5436219409)) (lf 22542605918217) (lf 15906480325) (lf 68727060930661)) (node (node (lf 7822230220957885309060) (lf 116560312827956) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040468655) (lf 122609976533143) (lf 974947)) (node (lf 51131384569877) (lf 11363464596172608667668) (lf 139103053717709) (lf 137454927200446))) (node (node (node (lf 13221666949) (lf 3522869) (lf 13221666949) (lf 13221666949)) (lf 55528894308389) (lf 13758931077) (lf 108203214755541699262988326)) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (lf 128104984289447) (lf 16175079633) (lf 139104396091621)) (node (lf 118209782161559) (lf 11216124826914795126800) (lf 15101272279) (lf 2056371)) (node (lf 2080595991) (lf 93696104730988573316399126) (lf 123710025195679) (lf 3482023))) (node (node (node (lf 11342585993) (lf 3195205) (lf 11342585993) (lf 11342585993)) (lf 125906229469349) (lf 14564335815) (lf 1621353597059760168)) (node (node (lf 15944596496389) (lf 3457393) (lf 15944596496389) (lf 15944596496389)) (lf 129204227498147) (lf 14430134419) (lf 1648379043718709294)) (node (lf 84122774184073) (lf 16174686353) (lf 16846151899) (lf 8389615723)) (node (lf 1318945) (lf 1126004372998078634) (lf 106390194929471084095537232) (lf 3326223))) (node (node (node (lf 918820095555379332) (lf 3277139) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628540203047) (lf 181426532859980) (lf 7181459499)) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (lf 130303739125925) (lf 972894631594852500) (lf 62129722695761)) (node (lf 102815008792731) (lf 12550856883) (lf 68725987057693) (lf 14020102025499227553852)) (node (lf 10805813401) (lf 34638576148527) (lf 6778806307) (lf 3244315)))) (node (node (node (node (lf 1409392645) (lf 3195179) (lf 1409392645) (lf 1409392645)) (lf 8338730055520019054755) (lf 1556656) (lf 1062977070778040484)) (node (node (lf 10805715081) (lf 3375457) (lf 10805715081) (lf 10805715081)) (lf 57727112241161) (lf 15906480269) (lf 68727060930605)) (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (lf 12819226791) (lf 9076770979996205891734) (lf 1007699)) (node (lf 88521223397525) (lf 99517749035156) (lf 9298167940976811344076) (lf 211114890494048))) (node (node (node (lf 22541666164741) (lf 3473719) (lf 22541666164741) (lf 22541666164741)) (lf 55528357404677) (lf 125908377247941) (lf 131407143297191)) (node (node (lf 10403111059) (lf 3178857) (lf 10403111059) (lf 10403111059)) (lf 1044931881915957384) (lf 1080987069898653840) (lf 139104396091565)) (node (lf 819742003801809042) (lf 11879702697) (lf 14564368537) (lf 1126035161941164210)) (node (lf 6375596055) (lf 1107986125593821334) (lf 14967070935) (lf 3178761))) (node (node (node (lf 24740957921293) (lf 3162439) (lf 24740957921293) (lf 24740957921293)) (lf 125905692565637) (lf 15638143173) (lf 128108608659625)) (node (node (lf 46730922074117) (lf 3391859) (lf 46730922074117) (lf 46730922074117)) (lf 129205167022243) (lf 46734814781461) (lf 16175194343)) (node (lf 7969714099905612644488) (lf 3959857203) (lf 9224371956933029675162) (lf 8255135803)) (node (lf 18143888220177) (lf 9224227823600260169882) (lf 106390194929469984315408416) (lf 3211543))) (node (node (node (lf 148437157003280) (lf 3473749) (lf 148437157003280) (lf 148437157003280)) (lf 127004935774371) (lf 15705260236) (lf 15906726059)) (node (node (lf 99516071190661) (lf 3383707) (lf 99516071190661) (lf 99516071190661)) (lf 1062946280693907596) (lf 52232775720983) (lf 111225898279995991998988336)) (node (lf 120407194820755) (lf 12550824083) (lf 68725718491165) (lf 14020102025498287898684)) (node (lf 123705863905425) (lf 12819325111) (lf 15504023779) (lf 3490077))))) (node (node (node (node (node (lf 286739) (lf 3457315) (lf 286739) (lf 286739)) (lf 2617548835) (lf 12819292319) (lf 15772442787)) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (lf 127005875298467) (lf 7315497029) (lf 1941613)) (node (node (lf 117110136348821) (lf 1245208) (lf 117110136348821) (lf 117110136348821)) (lf 3154468903) (lf 103367511405016791359471638) (lf 132507057856689)) (node (lf 18143888236565) (lf 31339638464533) (lf 121510733455517) (lf 16846282975))) (node (node (node (lf 78582687194285503361908741) (lf 3522861) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 29140078338083) (lf 1613893) (lf 61029942616163)) (node (node (lf 14027202705) (lf 3342691) (lf 14027202705) (lf 14027202705)) (lf 89464347790445215167578120) (lf 1513262256791060496) (lf 68726792233005)) (node (node (lf 10256777031044749778962) (lf 1835104) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 26941189365801) (lf 48934106603545) (lf 13651140118577370775602)) (node (lf 990879889489084564) (lf 65425170178103) (lf 53332690034775) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 3440955) (lf 92918464454789) (lf 92918464454789)) (lf 99517413499043) (lf 1630279) (lf 9076870068535266164902)) (node (node (lf 1220629) (lf 3244399) (lf 1220629) (lf 1220629)) (lf 32438613270563) (lf 6107619411) (lf 139104127393965)) (node (lf 48930482233353) (lf 132503030833321) (lf 6376087579) (lf 2023655)) (node (lf 14966595743) (lf 31339772715033) (lf 53332690051105) (lf 3195149))) (node (node (node (lf 86321394720901) (lf 3162443) (lf 86321394720901) (lf 86321394720901)) (lf 30239321546787) (lf 972891882010476680) (lf 132506789388457)) (node (node (lf 46732801122309) (lf 3252619) (lf 46732801122309) (lf 46732801122309)) (lf 59926672416811) (lf 12544200348022960848916) (lf 16040911023)) (node (lf 1269787) (lf 3691405331) (lf 68725718605909) (lf 2056427)) (node (lf 10625756950164884652048) (lf 68723570860077) (lf 1013431976714764448) (lf 3408153)))) (node (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (lf 11476967587) (lf 105015911309487) (lf 13134568226422340206660)) (node (node (lf 5435957257) (lf 3211609) (lf 5435957257) (lf 5435957257)) (lf 1035927981531660455) (lf 14832771277) (lf 68726792478821)) (node (node (lf 7822230220957885309074) (lf 98967589650476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11879702699) (lf 122610110881991) (lf 1085498367650955440)) (node (lf 51129237069837) (lf 11363464596172608782356) (lf 123709890928797) (lf 137455464202462))) (node (node (node (lf 10000375941) (lf 3424565) (lf 10000375941) (lf 10000375941)) (lf 24741763391493) (lf 1459221259950268420) (lf 108203214782563847118798918)) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (lf 97318121824421) (lf 132506252353741) (lf 139104127639781)) (node (node (lf 118207768879251) (lf 2064508) (lf 118207768879251) (lf 118207768879251)) (lf 62125695672361) (lf 123709622509781) (lf 2023603)) (node (lf 2214846487) (lf 93696104730989123407855638) (lf 1576312102422495262) (lf 3326211))) (node (node (node (lf 11342520453) (lf 3350935) (lf 11342520453) (lf 11342520453)) (lf 95119098552453) (lf 15436792007) (lf 57731273498665)) (node (node (lf 29139004465171) (lf 3375473) (lf 29139004465171) (lf 29139004465171)) (lf 10994736881380318601250) (lf 14698586323) (lf 1957999)) (node (lf 84628054252200188107210760) (lf 11879653521) (lf 16846135515) (lf 16577781943)) (node (lf 12819095703) (lf 94905178124558541550665754) (lf 53332555735073) (lf 3244303))) (node (node (node (lf 112711552868493) (lf 3293515) (lf 112711552868493) (lf 112711552868493)) (lf 56628540153895) (lf 1044953874766004360) (lf 1925227)) (node (node (lf 117108257235091) (lf 3375485) (lf 117108257235091) (lf 117108257235091)) (lf 90673421238057828838834188) (lf 121510330785941) (lf 62129856946257)) (node (lf 10404368998033204142098) (lf 12550840499) (lf 53332555767837) (lf 16846119099)) (node (lf 10805829785) (lf 68723570810909) (lf 1859683) (lf 3522841)))) (node (node (node (node (lf 1409359877) (lf 3457321) (lf 1409359877) (lf 1409359877)) (lf 12013854883) (lf 12819292335) (lf 13134568226422339960868)) (node (node (lf 10805715085) (lf 3244383) (lf 10805715085) (lf 10805715085)) (lf 57727112241189) (lf 13758931085) (lf 62129722662989)) (node (node (lf 1237015) (lf 1474612) (lf 1237015) (lf 1237015)) (lf 11745452199) (lf 9076798002144061571270) (lf 974931)) (node (lf 85837127663781805736280084) (lf 99517816152213) (lf 121510330736797) (lf 135255903944894))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13221798021) (lf 13221798021)) (lf 55528088969221) (lf 15369674949) (lf 108203214782563847118569510)) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (lf 792726454291169416) (lf 15101206673) (lf 132507057823949)) (node (lf 100615985488019) (lf 97318524526761) (lf 14564384921) (lf 1859795)) (node (lf 4228112411) (lf 855784546461073558) (lf 15101321431) (lf 3490053))) (node (node (node (lf 11342651529) (lf 3227973) (lf 11342651529) (lf 11342651529)) (lf 125905424130181) (lf 15637995657) (lf 1621357445551783976)) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 129205167038635) (lf 14698569875) (lf 1648378493627318318)) (node (lf 88520954929289) (lf 8855234388183685070992) (lf 14967070875) (lf 8389615707)) (node (lf 18144022470681) (lf 1126004372998078618) (lf 106389051217826615441096736) (lf 3358995))) (node (node (node (lf 918828891648401540) (lf 3375445) (lf 918828891648401540) (lf 918828891648401540)) (lf 10847144907794660253730) (lf 1794253) (lf 109412288176133265261609002)) (node (node (lf 86321931657349) (lf 3473789) (lf 86321931657349) (lf 86321931657349)) (lf 130303739125901) (lf 990909030104334484) (lf 111225898279995991999184976)) (node (lf 102814874558611) (lf 12282388643) (lf 68725718556749) (lf 14020102025499227422780)) (node (lf 10805813393) (lf 34638576148511) (lf 7181492323) (lf 3326235)))) (node (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (lf 1351717) (lf 1556640) (lf 1044961022799544484)) (node (node (lf 11879456905) (lf 3408225) (lf 11879456905) (lf 11879456905)) (lf 26940786647049) (lf 8707854109071898083468) (lf 62129722466349)) (node (node (lf 47830836387863) (lf 1490998) (lf 47830836387863) (lf 47830836387863)) (lf 16040452263) (lf 9076798002144061472918) (lf 1007667)) (node (lf 88521223397517) (lf 99517749035156) (lf 8265136760400524181660) (lf 3162371))) (node (node (node (lf 22541666230281) (lf 3506487) (lf 22541666230281) (lf 22541666230281)) (lf 55528894275589) (lf 117111747289221) (lf 9076870068535266394310)) (node (node (lf 12013723795) (lf 3359083) (lf 12013723795) (lf 12013723795)) (lf 1044931881915941000) (lf 1728595) (lf 132507057627309)) (node (lf 963857191877664914) (lf 132503030849705) (lf 15101272217) (lf 2023543)) (node (lf 6375858207) (lf 1107989974220062870) (lf 14967070879) (lf 3211529))) (node (node (node (lf 24740957888517) (lf 3211591) (lf 24740957888517) (lf 24740957888517)) (lf 125906229436549) (lf 15638143185) (lf 16175145191)) (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (lf 1053937981860438178) (lf 51132995510293) (lf 132507192058031)) (node (lf 972865490711134356) (lf 3557187619) (lf 1810525) (lf 2072827)) (node (lf 53328528777241) (lf 33539064504365) (lf 123710025212121) (lf 3227927))) (node (node (node (lf 1302673) (lf 3490133) (lf 1302673) (lf 1302673)) (lf 100617059377319) (lf 1679437) (lf 16846282987)) (node (node (lf 117108257235077) (lf 3211649) (lf 117108257235077) (lf 117108257235077)) (lf 1062946280693858444) (lf 48934106488855) (lf 111225898279994892218925104)) (node (lf 120409073868947) (lf 6863008549520194945170) (lf 123709890978005) (lf 139105000063196)) (node (lf 15100813465) (lf 12819325103) (lf 15772459235) (lf 3522845))))) (node (node (node (node (node (lf 141839281831940) (lf 3162407) (lf 141839281831940) (lf 141839281831940)) (lf 6644129827) (lf 1564855) (lf 1053968771944571042)) (node (node (lf 1140957193) (lf 3473751) (lf 1140957193) (lf 1140957193)) (lf 127005875364007) (lf 6241755149) (lf 62129722712165)) (node (node (lf 117110136283269) (lf 1277980) (lf 117110136283269) (lf 117110136283269)) (lf 7449468971) (lf 103367511432038939215052822) (lf 1085498367919587536)) (node (lf 18143888236557) (lf 33538661720085) (lf 139103053766813) (lf 16846282943))) (node (node (node (lf 10000343173) (lf 3309873) (lf 10000343173) (lf 10000343173)) (lf 55528357404707) (lf 55531042086981) (lf 57731273482311)) (node (node (lf 7674638256168252833928) (lf 3375461) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 89464347826474012186542088) (lf 15101206733) (lf 132507057873125)) (node (node (lf 10256777044239291965458) (lf 1867876) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 62125695688749) (lf 53332287348761) (lf 2056439)) (node (lf 990879889489084556) (lf 34638307680295) (lf 53332690034719) (lf 3260675))) (node (node (node (lf 9731907717) (lf 3211583) (lf 9731907717) (lf 9731907717)) (lf 125905692565667) (lf 21878194247) (lf 9076870067985174806694)) (node (node (lf 15944596496403) (lf 3285391) (lf 15944596496403) (lf 15944596496403)) (lf 58827831877675) (lf 5839151123) (lf 8855504637150434525356)) (node (lf 84628054144109948558278664) (lf 11879686289) (lf 104576584825608357357961242) (lf 2023639)) (node (lf 10671579287) (lf 31339638497305) (lf 53332689952801) (lf 3244301))) (node (node (node (lf 95117487743109) (lf 3195211) (lf 95117487743109) (lf 95117487743109)) (lf 56627600613411) (lf 1044949476048404616) (lf 15638241449)) (node (node (lf 83418980732527781374738436) (lf 3449251) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 59926403964965) (lf 12544200349672429617172) (lf 1080995317913796782)) (node (lf 32437673631771) (lf 3959840803) (lf 68725718605853) (lf 2056411)) (node (lf 10625756950164884619280) (lf 68723570860061) (lf 1013431976714698912) (lf 3424537)))) (node (node (node (node (lf 10872832132) (lf 3375401) (lf 10872832132) (lf 10872832132)) (lf 12013838499) (lf 105015911309471) (lf 13134568226422340206628)) (node (node (lf 3288604689) (lf 3359067) (lf 3288604689) (lf 3288604689)) (lf 1035927981531652258) (lf 15906513101) (lf 59930565189677)) (node (node (lf 7822230218758660702340) (lf 1409068) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879702695) (lf 122610110881943) (lf 1085497268139327664)) (node (lf 33537319477269) (lf 11363446580124630417428) (lf 139103322218701) (lf 137455464202430))) (node (node (node (lf 11074117765) (lf 3473717) (lf 11074117765) (lf 11074117765)) (lf 55528357437477) (lf 14295867589) (lf 108203214782563847118798886)) (node (node (lf 1812127763) (lf 3506533) (lf 1812127763) (lf 1812127763)) (lf 92919941079177) (lf 123709085556881) (lf 130307900350637)) (node (lf 100615985504407) (lf 62125695672337) (lf 14564384981) (lf 2056419)) (node (lf 4228128799) (lf 93696104703966975552176150) (lf 123710025195735) (lf 3350935))) (node (node (node (lf 92919001391241) (lf 3547567) (lf 92919001391241) (lf 92919001391241)) (lf 125905692598437) (lf 14027382981) (lf 62129454243881)) (node (node (lf 46731190509587) (lf 3408241) (lf 46731190509587) (lf 46731190509587)) (lf 102816082665643) (lf 14295916691) (lf 62129856929895)) (node (lf 84628054252200188107194376) (lf 16174686377) (lf 14832853147) (lf 16577650871)) (node (lf 14966579351) (lf 94905178115550791936065562) (lf 70925010313249) (lf 3260687))) (node (node (node (lf 95118293049477) (lf 3342667) (lf 95118293049477) (lf 95118293049477)) (lf 30239724199971) (lf 876621) (lf 7315742763)) (node (node (lf 99516339626131) (lf 3391869) (lf 99516339626131) (lf 99516339626131)) (lf 90673421238059478307602444) (lf 990910679573217476) (lf 62129856946225)) (node (lf 10404369013426501148690) (lf 12148170915) (lf 68725987057741) (lf 2072701)) (node (lf 123705863954585) (lf 68723570745373) (lf 6913040483) (lf 3162395)))) (node (node (node (node (lf 2483101701) (lf 3506473) (lf 2483101701) (lf 2483101701)) (lf 15235080355) (lf 12819292319) (lf 130307497681061)) (node (node (lf 11879456909) (lf 3277151) (lf 11879456909) (lf 11879456909)) (lf 57727649128487) (lf 15906611405) (lf 62129722662957)) (node (node (lf 30238247673875) (lf 138550545711156) (lf 30238247673875) (lf 30238247673875)) (lf 12819226795) (lf 8191327264458147414166) (lf 974899)) (node (lf 85837127663781805736280076) (lf 12148162724) (lf 139103053717661) (lf 1126035162746568894))) (node (node (node (lf 7231862348606289805445) (lf 3408183) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29140078338053) (lf 14295801989) (lf 108203214782563297027211302)) (node (node (lf 12013707411) (lf 3457383) (lf 12013707411) (lf 12013707411)) (lf 1044931881915957412) (lf 16174948497) (lf 132507057823917)) (node (lf 118209782145171) (lf 11879702701) (lf 15101272277) (lf 1859763)) (node (lf 6375596059) (lf 1107989974220161190) (lf 123710025162911) (lf 3514795))) (node (node (node (lf 756688309946753156) (lf 3260741) (lf 756688309946753156) (lf 756688309946753156)) (lf 99517413499013) (lf 14564335813) (lf 132506789404901)) (node (node (lf 46731190542357) (lf 3539313) (lf 46731190542357) (lf 46731190542357)) (lf 102816082649251) (lf 981902380739747986) (lf 132507192090855)) (node (lf 88520954912905) (lf 1466419) (lf 14698569883) (lf 8389615675)) (node (lf 53328528793629) (lf 1126004372998013082) (lf 106390194929471084095537184) (lf 3522835))) (node (node (node (lf 918828892453707908) (lf 3391829) (lf 918828892453707908) (lf 918828892453707908)) (lf 10847144912193109418018) (lf 1925325) (lf 16040960235)) (node (node (lf 99516339658901) (lf 3506557) (lf 99516339658901) (lf 99516339658901)) (lf 792728653582860428) (lf 990910679573102740) (lf 111225898279995991999184944)) (node (lf 120409073885339) (lf 12282388627) (lf 51132995575837) (lf 114852675792889672121417788)) (node (lf 15100813469) (lf 1432179320012783646) (lf 6913024035) (lf 3391773)))) (node (node (node (node (lf 2483200005) (lf 3326251) (lf 2483200005) (lf 2483200005)) (lf 24741763391523) (lf 12752126112) (lf 1062975421309026468)) (node (node (lf 14026940553) (lf 3440993) (lf 14026940553) (lf 14026940553)) (lf 57727112224777) (lf 1712209) (lf 68726792429645)) (node (node (lf 47832447000599) (lf 1523770) (lf 47832447000599) (lf 47832447000599)) (lf 16040583343) (lf 9076798001593970114710) (lf 811091)) (node (lf 121506840682651) (lf 12148048020) (lf 9298167940976811278492) (lf 3187075))) (node (node (node (lf 1188963496839159812) (lf 3522871) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 95119098552483) (lf 125907840311429) (lf 9076870068535266394278)) (node (node (lf 14161207443) (lf 3441003) (lf 14161207443) (lf 14161207443)) (lf 1400875) (lf 5839167571) (lf 139104127590605)) (node (lf 963870386419859607) (lf 16174686383) (lf 1794139) (lf 7986798679)) (node (lf 10805829787) (lf 9076653868811560468630) (lf 14967038111) (lf 3227913))) (node (node (node (lf 42334217805837) (lf 3227975) (lf 42334217805837) (lf 42334217805837)) (lf 6641602578041397330052) (lf 15638077577) (lf 132506789404841)) (node (node (lf 29139004465157) (lf 3473779) (lf 29139004465157) (lf 29139004465157)) (lf 1053944578930204834) (lf 12544200349672429731908) (lf 16175194287)) (node (lf 972861642219094152) (lf 3557187603) (lf 53332555817045) (lf 16980599019)) (node (lf 53328528777233) (lf 33539064504349) (lf 123710025212113) (lf 3277079))) (node (node (node (lf 1433745) (lf 3539285) (lf 1433745) (lf 1433745)) (lf 127005338443943) (lf 5436448837) (lf 16040943787)) (node (node (lf 117110136316053) (lf 3244417) (lf 117110136316053) (lf 117110136316053)) (lf 3288719399) (lf 52232641470487) (lf 132507192107241)) (node (lf 981871590655615122) (lf 1482805) (lf 139103322218715) (lf 16980590828)) (node (lf 15100813457) (lf 12819325087) (lf 15369789603) (lf 3178785))))))
set_option maxRecDepth 524288 in
private def p2401355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bee5778a030ee928161f08a0495f30e6c39c84f295ef1c74390877915eb22b43074af380aa11a2578c5f50bee24fa577c56b09c12bb638d84e095d70d645434ae98236045c4a64ae784662b961ac838e92bb0f844ae4ae3871e279639184e0902b279440a4ae18ef22b7e50184e095bb1dcc56dc9970df92b6608f874307592b5e0fa8a3295ab1064569c347066e020a4fdc1dd0bb522b64fd88ac8fdb1a4c3b947e791ce1f9a3dcc7b90fd91f2e3e5807a87130d6c11983c707122b46415814e959f251c1c84acd8e6214e42f5848b09dd2b2e1aa841e9593072c0c047b38f662052563c281076d2b16247848d0f052b0e1f8841c9027239c4094ac184a60e5a55fc25907392af632b861a90d321a42394abb915220422e2c5c502912ae601c82aa953f02ec54f4ab78bde1a5c3074ab58c221c7c2714ab38b461752558c13307712abe32d861a955b03742714aab86461062554c15505692a9e334870e90d709e41db422d845a0aaa3d4c4730f5221aa552c2630c652a8e13483f307552a8618a821305c12a7e0e381808fd7228c3f54a9d887218723d8c82d105e1ec43d988f3115a2a6e3bc87190c1d2a661ee835b12e52a5e2fd874b089619643214a958e8209b41d54a938c1e1c643b94a918c9a09b41514a8f87a60f443b681c702fd2a36514877f092228aa432c4a1094611cc030886511d21f0a53ec58314f92a2e06e8392910323ec4404a8986e60fec1ea4a8787d60e2a542c1f915070d3421048498f9e231c4244a8184aa0ae253fc1c50fb3028404140e7800e039c3ce88e90fb129f626684f494f717ec21a86590c3929e612a84410c3929de2d78a7589a21452539c12f0105260e4c1884094e313342774a6f92a623b219ec33d010529b63538a6b8bfa1862534c0fd09e5299e025843708d128363ae8a0c94cb0d4c19f808294c712dc041431381420c4c041479f8f3e21942394a618bde183a52fc8eb0f41297625186fc94b719842264a5986b60f841c88a5792c21dca52ac8e711e528a63c187810d521ae45144a53897e140a528c9470715293e48a8233124d280e479887991ce21e23dbc82d10621ec43db88f310fa280a51dc3411475293638e8774881f29040418173081e0f52520c2cf1481292e19d841914930c6c15d4a47886a1862522c44b0a3d290e2ff861a90cf219c2394a41881a0f4a3fdc7b70ff528fe3a483b8947b16d43a38790947708fc15a4a398e62146251bc2d107b128d62cb84cb09e128ce1fe83fe946306fc1ea83d9142f070c50b4335866a020a517c73509e128b625385ea94571d7c514c76108f5289e204840b0105289615d820b0579288e3cc856b0bb528861fd83b8943f09f40414a1d9302138a50dc981072128661bd8379001d285e18b8082942b17ec30c4a13848a0e72508c245072d1fde47887f6941f1d743be4a0d8db61e3a430c8c710c1282e3b483da9413112c3a5851a940f133c2794a058eae1dd2501c4e50e361dd2500c7290c3527fe1dc89fd8e4e0f524f1c2ef13c61dca4fdc8d511e927e621a861c93ef101c3a4878e93eb0e3c4a3861087ff0ffc04149f384fa279e4f3840313e31cb41de49ef84f20dd41da49ed914623da4f5c31113d3070c04149e788060ed24f2c7b3105d1ff63dc87fc93c723d4411c8d51045278619d808293bf233c454c8f111512776120839693b710041ea49d98d761dfa4ebc4cd09e1275623584690916110a4e9c7b1113d27461f68573033126ee39a85ff137613ca4e7c4bf09c527363a3851893970fb42bc87789393112c32147f191d61fc24dcc0f31371271e1b880eb073127161a0824b0569270e360877e938314ec076815e903723ac40d49bf86da0e5a29ec53d124926f629d8920937703b400749b9899e030a455c8e7115526de07f84f6936b14d449149b38cce094c15c49b1869e1c324d7c4910f0526b61b8839893571cdc30e49a9839605fa4d3c0ff0e5a0e624d2c149134720d447d87e293431b44367899f80f611cc3e588eb10cd13a639a84e90c3926762cb878093371d743bf48a191462282477c5d711de23c444e49998996146a4cbc959119d26561b880f30731264e09583b8907f1ee441f49918bf6196c31f498f8996146241cc8e71071263635b834b05fa0264387498b871a20ce3dc88329313132c28a4987829620ae41588f10fc92616203879091b31c943ba88d9130723ec476498192be20c24bfc0ed099e13c24bec5790ee925ee46c872492f301ec02087c911d21eea4bbc7410c5e1c841d747d380d20bf23d7c07b0f5e1f4a4bac5730bad25ce115838a92e30fac4b7c239071525b6109828e92d707c40ff808292d31adc12c861a92cf03141cc496584660e2a4b1c35b0ef20e344b0c93d11e5257e3db887c92bb0d6c1c6495b85fa0bec10682e092b323c4477495789aa1cea4aac7410bde08bc136860f0c5e229c459c8fb1165254e47d883492a30024006826084230844303494f8332065402e816902ce2536003807b0f4223ac3e5494b8332065403181690f8e1e9600387a38f4a1e8a4a4c60f128f20bc4a2c8d51159250e1ac838c928323c443b493f800e11cc3d188e510d124f63d8882c92771d5c3b9493991e220aa49bc24b072d24d63a1811f0a4e1412499c2730da218ba2b8c4a10ae2176a498c5630b4a175a497c43509dd) (q (ReplayFast.packedGroup 6 0x130c3edc7db024d07965ab81e4979f1a1c30a842710cd2f3612b839e979710145324bc9880e107255dcabb0549202e4058276821f02d408746878d0e17c43074bc78982157c2704b2188622c825e2c4310cb218625e1c60f054617b4131863e9783184445888af1066257c1c7872315592efe0b483ce977b0bbc1758061058e2eee3cf87c2830306040d14bb9884610742028ad2976f10b45dac8550f8d2ece436882e976317bc326860e975f1afc356847a975b08bc3074bab8cee1b9a5d4c8810fc5277e4ef86f6974f14a406b856d09c102fe05f873a974b0c6c14547ff86d60e5a0d8c11f097e14941e28837107a25043f5888909c2052c0a4884d0a8200f40d881e50b56216c3ff4ba38f56217c2244ba18e8209b43268ba08b8b047c25f8529105220c444087eb12be17125d0c5ef0c65171642685c509c12e7e35d8782973b239c1c74b899712243a5cdc03d03c2053a5ccc2c50bee08225cbc03b054d2e5636689548f93130c08b87c897270cac02d82ee9723130c2704b8f820203bc0074b8d81ba0e325c5c4a1133d2e263c087830ebe1d845c3c6c508f52ade1348ab696f71d743c04ab784ca2ba252cc83d11121412505c32d0df927f61178ab693b71a14307494f80fa0d5247dc7450dc218f2478c73109e123ae1fd88f108320cdc569812f11d523c61a0841891d70dcc1da83b90e4e1d341e982d1051523a616887f308f5239e49c883691cb17f439d48e386e61044505449582ee1db4544435d86ba0d7c3d242fb91c22d9c17d849509e9238624b849309e9237e1b9841111bb1da41e948db8ed2276a460c337068e230246ac5f11149234e39689fc918f17cc45248c19466020c0b983d0917f0de41ec48bd8e6213ca45bc73909e9228e1ac83ac8c8b0d641d546418c821ca4322417d82fa003a44cc6ab08f522463ab8a58909b1d0c5bd47ad909a1eb2425c84d1095207e426881e8feb21343fa47e1909a1f82239c89908e501ee44c807a800f226400347c191321f023d3c8c70f4d215e46388569017239440547dd91ca1f7242fc8e510bd219e47588668f4323ac3d0485391d6214a3e2c8eb0f891ed647487b4911f23a4460480791d2201a3f7c8e90fdd216e4748890909f23a442d40b1909e02c240cc84f1031209642788248faf239c3eb47d591e21f52421c8f11085009645180249113228c44447cd91aa1f32439c8d511a521b646a88b68fa323ec3e8454791f6151a104c8fb04111f2647d87c88e4b237c392480591c21c92401c8e30e491f5e46e87248fab236c3924675917e19d23e8c8bd0ce9151e4478546899321cc264447390da11ca104c80304111f36402820881631f5c05847c98faa02c203dc7d100f51ed63e4807a8f571f3403d40258f6a0092003c7ab000d1e9e3d380068f5b1eb4003438787c6253a1c1c383070d103e1b9840e92ab19344aa4b7b8a4a2dea566c589159927fe1b989fe92671d044994b198cd22c62533c53b14cd29061b98a40936701544d94b7988222de2508c36f142125b618a896c963b0c6458e4b858bde18ba5c1caed0ee92e06203842096ff16d42f24b7d8e96112c31e4b7b897e047c2814a5f88962bca1ebc3d700f51f6e0038a5f0fb514762bc851c96f31d243b4879696ef0d7c1ae82310f492dd6394861e96e709fc19047a18f42001a4f5c04f14750b4e16982f8908323ec42040a1814227aa5b8c5ff04352dbe390860e92f704dc1dc48a591f625ea19cc34b0672020a2fcc0070bf21eb442688a496db0b441e947f38ed60f4a094c12909aa030a3d1c16d000e1e8c3f941398e9e04e41dc4b6b8e661e425b4c54d0a921e424f2c9e507192d9e24b849905f52d9639983b695732b7c3ba4387818a0e1c55c816296c701540b14b6186e61dac16a83d296bf123424b870a96bb1adc3104b5b86a612e43854b59842a1cea5abcb5700f5078e03d81e316af1f2447487fe96ab1b843c7451d87da038c41645178a2e1cac28e4b538e96112c28e4b518f3e2142424c32906621f3e1fb884900f50f5e46387ce87a30f5c39983d0969f0d6454a4b4d8a9e2d2c0d0806f14312d2e2a6854f07a92d2635e870a968f100420f4b458cba1b6c38645a1830616825a1ca2701060cdc20f4b418252057259fc38f102b20541514b3d825a146259dc425018a139259cc4bf09c12cde015861c943f0ee41db812f143d2cd613e83b696671c343878497166319dc23d4b2f839a020a596c491091a118a595c3f115292ca657b87b107152c9e1ac897293c30d344f0467d8e921e4c3c887330cfa0edc14086e6964b105420b80828f2b04cc0b047938f2a1c9c3c949ed86e60f5243ec87d13da1dea591c4bf0a092c863318618950301345404a558e2e1c54586482d871a20b452a8774963f1d3c39d4b1d8cfe0b7258dc2d104352c661a8805305752c5e1ad83e107212c5626285a50a011e76474879d000d215647288549627015415d487791e2109443b84de8f7f23943df49d38e8a1b6c31e488593a62212588c6b90ef9055e04d802702ae015a587c34108352c361c68b0b93021382584c7570ae61dd2437c86f08e52c0629480dd16012c1e1b6839c960b08cc32882aa960717bc3268a911576183a41ac8fb106a0eba580c14f10560e3257fc359075d2bf639584ee93d30eec1dc831b13d10abe1da82af0735) (ReplayFast.packedGroup 6 0x344e02982bc9a23071c09e4d0f81f214ec27b4d0d8b621d9c3c843bb86ea0a141dd444382ba009c0b0402b8056110a685c5791841342615b809d0571240e07180d5120527c61b683d48d7324e44ac838b0e3a1de21dac9f107690c6e35c86a908f50c5e18b831b04352fce3b3874717e5341e1f183cc85a71aac1694cdf99be0eba682caed0ee1340e203841a9a031d4c346877299ff1c7c3064c038be2300a1dec34d06762c94041812f0779270609589c099f71d1467d4cc98ace332262cc74d18b128363ae8ce90e8a2834532840914c533f63ce8851085533ee37284090f1d33e6097816099ef058c0e0815e99eb1844307848508550bfe18182ff0c5d33ce066838c99e308cc30a49698cae25a2675c1f519d533be36b860116f933b61a782b699d707a40414b458bf62a5c3fa8b7c94c72d146748a62997b101c3a4841d083632f41894c5588963152674c6db0e8a1e340e8878e99cf1c643bc4345868a1c22672c7530d221dca4c3c525023e0d6406e89871719338e44985aa99c3047c3dc883f029a06bc56c494d84d209944a64cdf8526052a66ec1cf0275336e4a988b3075e18cc08a84450a35145e2da85150a2e1cc4269813b039a1e4255bc3c5156d3366294856b0bad335e62687ca99ab1c8c2824cd38196036c3d04cd1818e1e92662c755162a33143ba4ccf8bf617fc1474ccd8e5613ca665c56119931d543ba4cc7839e0502662c9591105221644285d2998716a42d2899e99830cb456d4cbf8d2608cc5828811127222a45b7cb6f07152986349823314c132f60e081c516d52b6e56d877a9977183465cc7190ee12c2e06e8b0b11f223cc419887913c92c2e06e8a4d0eea2e3438d8b0a996f194411982a2943b17ec5fb8619043a109450e8392996b1a243a9877296ef0e4c5bb838c95f712fc2b58afa91df23bc3ba4cb3804e00c415c4cb1805600d415c42e1849a01bc17e82f70cf60b82657c1dd12e932b62128cab8aba13ba442c8850a0132a62248b14994f1194652c4250c192dae5b583b899470dd43a68285077d182e40188a5106621d4476839109ca182c3bc49a5934a228a650c51b0a2a073c64fc0b302751ed63da87c300c132760b180b30281326e25f85009933132c2774a69886e29a25c5c4a31715325e38f8612976308cc5d84ab78e461c5455b4c958f5a21624b2c6970ded044e1ac8964821b0434004811299270d342114c918ebe1dfa647c3af1346052a646c94111052f0606e8bc0991722944144c89888200c4310439786de09241cb4c878bfe09244fc4c8583ba0522546c6b30efe2a343978618990712443104c818b161e0263fc24704b6003a63eca6f075d31ee2fd864298f31ce427849978a7613ca3bbc777132e1bea3d3c3af07561e9c0dc87df024931de294835901ba0f0c577898107192b7e06b857915be25f263ac31b18e70c743c74c718e2a12fc26186330f4221742234c6b862a31aa637c23d071d319e00b801918cd2db61bc8b6c98db0dec0ba83d498572b64615884c98d7084c16e433d86a20cf2634c36b076d28861b98a2097830f1c1198bc10e421c7c633ca1d071d2f061198bc098cb070409d4c6390da20ea630c0bd0281317e39687370c7a191c3308215051131762be85b10bc922f645e849111e1316e01d80d3029d316659283b707720a1c5394c0f8d1e303a62bc36b0775131626284c7127d31563a781331331314e1ba8c5186ee003a08ec11d02322532627c22f065a1a5c5814c4d86c60d943d04c4b8dbe16d44b585e8989308bc5814b49869612c45a44c47886a1874622c73509e5310e398851498831f9c44f4c3f8692107a61ecc2f0d4230ee4a288f50ee530e63b989970de930de3498233186b1dcc4b0838a9827035c2bc8c1312f9306e1f08c1b186725845024c318692108a617c6a117591fd618e82888cdf09645ae416d87960f34337816d0fea21ba616c69b065a2b72615c889107926ae12c89ab17fd30a609b84d31411273e29289ce984f14a42b58c130ee130961b5839a98470dc41b7800e9843149459c4c1f8a52128c0f08a22983b059c0ea819493431bf437b84a30942268260dc3c717b130662948aee982f0fd41f987aa982b13541b8873a982723cc43c84e6982323cc43c84de92d317ec4b447d3868e1f4a607c5f11759303620e8423068e289a605c031001d06b60d681bb0bad302601d814a980f06bc1d6497d8eae0f9c4be4aa386c22a8a5efc36102362f7a602c263076d300e43485f30f492fd62da8bf498031d3430182850c7d2ffe12c8396956b22a44a08429046a2ad2413c2210f410cce413833297fb076408d814c947f101c51f4bfb86e2003a5fcc5f91149008e011842c97af17cc5eb4bf78bf6196430d4bf58a6617925f9c4d10e7529163a58a4497e31b3c3164bef910214125e5c423179610725f6cbeb0f4a08b601d822c97d7087c13282a2956f0eac55b83ac97d316d42f34be7888e18ca5f2c5ff0c3d2f8e01d823505552f86428885b0b592f7e1fa83ac979f1a1c5e7869510cd129623f84a497bb1acc3be4bdb86560aaa0edc03d03b6053a5ecc35b17192f5e111860e97ab077c2ed4bd38546005c154455f8abe175a5e8c36b0731231e437879f0f5a21441b388c70859008e01d80230555138e433848389c2120c2714541898215042704b57897e))) (q (q (ReplayFast.packedGroup 6 0x337428a4e21899638524a4c9490715349602684331a49387e11986930c1d10fe361843e808f011c21984ab08d910f6081843d09ed10fe12d843f0c4138761f08d51123d28d606280d5146a241a4c4ccef0cba112c4c48b2d0a9211ea70dc43708c5386627884ef006610bc629800f08f6180c2a9c5530e7527d6389871709de27d42784d898c021dac6c449f5818a10944fa4e1787c230da70ac52f125d384e3898717046619443498949071d384608a8a209c1f26041c74e098e263822706c6510c1d382e49389231252380c22585330cb20a1453b8c29001e2ebc21c8a149c131a5c3288bac9c0f026c02b4e0586e6247a701c92912462a5c4934e01886a13da6ffc921120e165c4964cf58e2633d25eac4a317a937f63d688629bf7032406c87ac961715ac5854df98d321dea6fbc6990af61dea6fac94d075d064e34d8772831f064c0c785d69be707cc20c4dbf9b7e0e4a6f8c24904ba37be267800e9bdb084c1444deb84560e4a558c74f156137a601f87bf0f55379e12c8b0688b713d422d84f09bcb09b41d44de3820a2f4228bc7470a2d378611983c1054d2d3e1e08b4e9bbf02ac1d74ddd87822c9a6edc365022e0eba6ecc23314a22ec24efc6971a86192c4ef4dd5837205226e7c26d167d0ec632882350852372a1d4c3b10e2e0ea269cc82f127a25144798a929637112c69c4ae3850a0eda56bc3c112392376168837911b928de06e856b0a521dc447c88f3106621e4571482b905605223b1c7630efd23a606887a0918300fc3ce87ba917f0374482434384f62c6a17dc3430669072616881c916da002c51b88e90e6222fc46082fa917f0b441e8817303362b520e4cdcf15ae22fc0e48dd49baf249c4958693125937565698422917f0b440058a37034e22fc6e9c59508f537363578dcc9ba30d6456c4dcf80d228ca6e6c6c308f5372e34986149b9310bc2ca84ee9b8f1dfc24b87809b8b1c443b94a4d92722564526838c9b870db41cc4dc18b0635326dfc0df06b936f64158392946f05dc3b68a19146d2d0e0d38069168536ee06e84e0956b036c55a4db981962e4246ec40111b936de2b58c1a9b6b1ccc68f4db38ed2347a6d8c70d091e1c226d7c56b1b4136b62b584e69b571a8411789e283c3078401e814c87fb01ec46442d98ed60ff416c83d29b53108c20e8da786a6289a682c94112b234126d2c6490e11368e4a08ae29b430fac35082391b3922fe3b588be9b3f1a9c30d4d9d8eae2c5c4b087789b3709140074d998eda05dc1ea47f38cf61fca032c1f500ca06a26cbc6a90efd36561b78398965f108c20e8311013a2cba6c9c5b50bd2027c5134b3d8b6a134c59e4d9187ae1f7c0934d8f8d3e15bc3bd4d8d846208843d246418e8a190431e872f0c0627dc67d828896370de4301823f1635362e32685ef0e8209b45738bb30c65362616a86ab0dae1a0a6c3c56d01c612fc2918b0c9b0b1dac33d83da988b311430c4d83948e10d429d8c449b03160c3be4d7f809e056265fc651197d044e1e081128f93032c3e44a1d8cb2287266fc3c519bd31c638f8c7097db0f145f649a587862692633c0e518cd2e761e18b9c95f7148c57d4a618c9e2982170c00b05c123a61bc88e896130f9c58449878786261a5a2c65916892b9e1e08ae697330d9c5cc47c986ca1f22488c6671221280e3338a029a231d246884abd8bf62af25e2c5fb17892c8635a8b20946301f45184d4b9a96242a677c65d19dd2e1e3588b8691f7180447d4bf18982130c3d68bf09afb084c1454bf190c621bc2238bf099af00f401d8cd6973b0d6406e8b9d075d35ee56c8d79907e200a6bbc08912f135d640c82a29ae733dc0a043d985aa0f626b8c7990ef535be08f85271909209e1c6838b01be209a6b6c71b126935ae45687789ad31a143bd4d6792c21dea6b2c07d009e358e0a081609ac310d42794d5f9242132c49145138a26143c2324d5d87c235741fd891e9abb0fac6adc4191ab30d044874c5181e2241a540ca8118a20eda6abc74f0cce344c68b8d45001e1cdc54e4d13869a344a6aac6670579354e081800e9aa30fec1b983b69a8f2c94029834d05752726330874d0502112c4e48643069a0cec6a34d4f922e0adc11f800e93930a043308d4f13912a063338a809a9f1cdc39482810cc234b26a6c59308f529ae21a866714d531ee32d8c7a9a970f1c48a4d498ebe1ab43bf4d478e6e35165928139010510361b9827d081a0eda6a1c2390d2e346a022c34d008a0af26a0c9150786247269fc00b004e32cc01982bd0c3a0c3c2fd828e9a7b0b1c3e846758d9e0b1c33a4d3b897e15e406b8ae09a73135c39d4acf8d2e08e45678d1a9a6f0ddc09e4d3587d608e41c84d338b461762698c4f309e210942ae860d115a1dea697c0bb11c5344613e8415076d30ee3498c3b1a39245e15b8029057521ae1ba886a9223013421c8466921b243448b83dd122124361f083e5121902ee05d8d109a5b0edc15d8053164934ae342877e940701341c2c25505790e062b58381070a1dec5018aee93bb0dbc4ee487d81ae15e443e84e09a5309441cf4d278aba1e02692c44b08d1348e27880f3001d34861fd841a9a3f102436f878e9a3b1a4c68d44db8ee223cc455861309b6236268dc5ef0c96183a68bc377164a345c0414d198bde192c3174d17826a0ee268ac0550579) (ReplayFast.packedGroup 6 0x132c2978dc880d7134c39d4065921601945c4806b093615743b7837f0e221c5c4938a4f0302101c2008a27123a247c3a083e112520e2c49e88f30ef21a146eb86db16b506062ae873d1a1a060449185b5147a1e4c3b48765123e11ec1f08589091a248406e8a551c261484625892a8937019424d8407081224744b5874317ea248a24dc0650e7a34340358b8906fe249c5278181124616d451e876508f614cc24d41818e7a343439f8743125224740c080d5120e07dc24e847b01ba28b224ec76511bd06063a1891d0e7e24a439e8d0d0e261c5c709838f125620bc36d89f5128a1e4c3b285b908f629942568db10e1619244ed406b80ca2e2438a8717139a037403587690eca1d9c48f847b07c206043c48409144e25ac25785e70bd215742908b0c83032e24032806b0eca1d9c23d87330e5e1cf40c089290e821cfc48e89230b6a1e4c59086e7063a0eda24dc4a70bc506065c48065139a03740358769123e0f843b2876708f61c5438b81810b6a1e4c372896b093615742468b0d0a4217a224dc5b50f261b944b58bf483032e2403289cd01ba01ac3b4891f12ba20c44af83e10eca1d9c23d872f06fe1c5449187430a4a30844e7891d186a1574212890703ee19642538a1d0c3a179c361849b0b721e14600825f001200c40c0406b939a03740a187150e221c5c39e806b07e2101c2008409144e247448f896b0e821d0c1f0895d1252248c41485b510821e341e686e102ca12742ae8b0d0a42145a24ec5b517d212bc23d84d10ab501ae4e680dd0c121c5438b873d147a34343c8878f124616e439f8525125230d467d86db0dc2241c041892b08f61644042806b095e11f4218849d0d0a1b0c48783eb04562a1c1968831105e257c4118aad05de00745db8060939b050c39e89211902248c6af852d139a1d943b3847b0876162464c49cd8a5a16d44e68a3d080e102c204813b12d602f45bf8c5d11ca162423d4c8192421cf43a1891d080e343464087310eca11ec21d85890a6e13ba640c73d0e8624742038d0d0e7e24a44fb8cfb0dc211ec4b58a2d9242162429b8a2c986b1c5438b8c3497130194640814306fe24b44938a4f0eba2e244918a3d080e24743a085331252145e225851697131d7438b873d0e7e1d0c494891d080e27dc4fa8d0d0dc224ac23d858f1c6e248406e838f105e25147048b88990318240a1873d125a1d74640892119ea14842928e0b124624a451e8741080e247267ac0dd0eba01b261ac57907da2c3221dc43b08f527d636d89f691bf1b844fb440f8e26387a032c92500ca0374294840f0fa71c5438b875d0ed224b448f856b07c22c32207c52901ba0dfc38a8717081e293c1c7883112be30646dd8d271259103e29480dd0e2a1c5c39e806d125a15ac60c8b0d10fe21e41f5883311e6243c1c7821d081e0fb41f08799120e247c49584011b66237a207c7110e2e306c28e891f120e10045b68c6d0ee2003c34284390c421f4c32c840f186901b60368d2714a901b63c0899b13862ebc487858707d2241a032c925124201b403248df99d630fa179c5ff0e75072621d86c30c4101b649084cb06fe1c4c38b852f11be24b40e4892b16c2249c52786411252193403687690eca1d9c4fa891f08f615742ca83e108fa22f44838dd9071603140ee868d106220bc3fd894513a20654711861080db1d0448e84071242132c297873d11be07244958b61124e19341bf8a4f125a1c4c38b89f71c5a0bcc3c886d9010a12dc6ec838b0b7611ec342869f0d4220c4417842f121e1fec4a2806d0c2212742ca890701aa07744e8801d00c62ed467a464188961b6c32e864096c31cf4265852f0cc638544c489290e8224742038b69141a38b43978765164211ea506c353096e2cca0e4c92d06fe1c4c38886e90f3228344938a4f1bae384c3288e2b018a035430783e107d6241c455891f121e23cc20081c90ee2157427b876918da28d621b800e941b20b421a83ed07c20fac2798907123e243c08180f10392003a46fc4cb0a5e0dfc38b875d1c6228d44938a4f071e20bc4a284951256283449487410c9a24744fa89f70b26160c36c847a892b1c4c3288d310c1d01964918e3700c910f62c28dd285e70fb41f083eb120e247c48781c9092a2d84636847b001e165421e406592461d0c48e84070e7e24a4492873d00ca24ac36d89f70f261ccc3b385c1039e0ee2032c92d080e0dfc38987110e2e1ba43cc82f3124e293c6eb8c371c26194430783ed07c20fac06288ab120e247c48788f30ed207245448c6d14821dc40b9800f0aba019404142f3905a17ec53d865907c20fac523891f121e0bcc46f4e378e86247439f89290eba27dc3708e358f02371c2c1847a9a7334e41c54e338db619743834e0b9246188c2258e0b0a2d32063ae8c80986b24743a0892893a719744e9482d89b21c4438b8435186a24a439f89231abe14bc70a84f30aba03144164c358e221c5c32c85fb14f6291c10e8685186938c639e84cb0a5e10d470a8e2f09e6164c2c1892908f62ebc3a085fd11ca247430f837506ee302a717c6590bf6291c5d784cd0b0624ba716cb250f221e3c2df86df010532f665e89f69c571c4438b8799186d38a62a4878c9c4f082c1444e258db618fa711c01d02d62d4467a4d318d0a266a4c5cdc51a6223e4062898a92371d0439f891a99bb)) (q (ReplayFast.packedGroup 6 0x82c268861d086211ea036c76516a9010e0238905030224743a189b5008e24143ae8cfb15060df42058043121627842114043808e24143ae8cfb1506010c4938181123a0dfc1be8a27081e1c5c56b8a4f00da0e3c0628b2f02c501b61488743124620bc4a2806c881f011c52d890486fb011c482875d19f60856541841c80db1254320892a808717ec3ae8047120a0dfc39e8181123a1d0c4918043025a1434207850f0a1614443c8873b08020df410a8c7b00d914363ae8cfb008e24140c0891d0e86248c02181310106013c036440f830224743a18923008e2414021812d0262058c036865b13c2289460582bc80db24743a189af1245010e0c087d30e7a011c482891d0e86248c2fd875d19f628ec29089990816289c207806d0782242c32d804f13c2143415d8a250f1618ec021851e933324743a189230eba011c482873d08421e444cc85bf02b2278406289eb121528ee0c0873d008e241448e874312461d7467d81611332102c1d249eb95ae01b24ccc4210f2202742df80828fa7011c48287d312411a7634e805f05dd237e1a9870e881f03140ac809d08450ef614083bd05750e962fd8659152e2df4028831d0105054e39e8047120a14c45a1891d0996249c38887170706242c46f877311da23e44208833081e031407e80ed071a34d400783a5121e09ec1a18a3b0682353c4f5891f02a6289c1e589990a320afc31c85bf16e6020a207c53116c50e0e02389050e221c5c56b8651081e30dc70988b107c2206448f838308022aaa57acaf50ee52d0e203813316852b8e6298ae3001d2d6e2208b4784b6187a021c4d109a6003c5d7804302b200cc018861e96870ee41da8c53050e110c541c1f903da020a540c7991875296e028816094ab04cc510450d8f1a143431e43458cbe0d1244cc90f0d7a2262517c6b50d4e11ea50ec599120d283e12a89f58486003a4edc4310c3926be2fd8b45152e08541058bf3175e2fda4b5c15d02c604c40278082800f1b5400388c8922f03d4074800e814b1c1c052870890b70a1432147d38a7638ba39fcb25143d145e42d87c2821f010c0b140f980a2020a032c0f9120d011e1bf80651a82352c203810f093a011c51e87331a2235144b58a82808f1cf4032837f1a82352c28b84070e2a1c4449287d3008e248406e8529135e24b42b58ae11bae18c61a7841a8a2f1cfc0c0892c808f1f4c03289250e7a0dfc6a08d4b021e12744948917135e1cf4203886b0a2e14bc21b80470e6634446a2834d0835011e39e840710d6145c026879113ee16ec2df86cd13c218c471686d90cd2011c23d4631925a249c38987111256375c3cc864b1872371461d849f11da087423288b3056a111431849af80ca0dfc0c08d408fa7019439e837f1a82101c6a5810f0fa612724c5c5bb0f21245e39f89f512591f4e435851704aa2a0413e8d568a2f314c4bd800e821f01941bf8d411a96272408744ab850221ac540410f80ca1cf41bf8d4b1a82101c14083b502860edc1bb813d039e12aa032c10f00ca1cf428b849d125216d43a0891d080e1e443998d111a8a25ac1a68b808a2f043c03281430e7a1f4c2da84ab0a2d20b63c687930eca1d9c51384af08f5145e29985168fa71cf44918743123a0a0420384ab076a0edc2dc8d3689570a042038b650f210b863238a5b0c7d03c60788d5283031d7465e410f8302249449080dd0a521f4c08789290e8232f448e410f8302248406e89250a521f4c0878a550aba15ac3c0892c821f060449080dd124a14a43e980650e2a1c5c087892d186a30641f083eb120e21fc48f890f106610041a18c6d06820e3c007821d00de0bdc1678ceb168d043e39e80650302248406e89250a521f4c65e891d0e86248c0a18cfb06fe198422588fb09561e442058401144e278448f83df07ba241c4878ceb0b320b840348b43021e06a2255c5bf0b76020c23d80530956119c24989ae8b33161c2cc847a895b1ab430f4181830212744928929095a20b448b463184c618c248bc0650e82247448b834f1a05245e29789270e7a01943a0891d125a1cfc26587130e2e24ac6eb87990c96262a416c73d00ca06044948741123a12b4496873f124a12745b0882d0f3224aa39fc3ed1aba3874483827d19d512b603289290e822474203849d0e2e1cf43ae899d13ea2c3c4fb8791120e243c2dd80d5071a20bc4a284ad124e350c495831b0db2353450744ad8eba38c424ec9230e7e24a224dc281122e314a0c0c9db124a2874032849b125a237c24e891d02861cf40c0865f0db6132c297844b194212b20c0c92d00ca24ac6eb87991b8a23e44198943018a035448384cb0a5e112c330818109e223ec516c58508f5287639e8143093a132c297844b086a328427948df87da0f841f58907123e243c3b48401068631b41a0800f0206093403782f705aa0b3c675843d03511276032873d11bd126e03281430e7a126c24e49f58eba267448383e9133738d4358c99b0d62243a4edc06502861cf44918743123a0a0420383b7076a1ccc1bb813d139b073c3c849898eca239246fc281099614bc614844b0cc2145432188fb0b76180c0078d2508f51146278845109e91e262088373077d12b62978b7d131228ba24ec4cb0a5e112c3308515194223ec2dd8d4d09e1126e265852f08961984614851511f616ec6a68e188303) (ReplayFast.packedGroup 6 0x2e822d5c411076d06de3ab8525097e047c1b083ad185634c441b884312820f2c0db83cc89c71ad43318706840f11ec355890e836f15140db8673040e16ac4498cd309c519fe1ad8b0c863319fc18c86e69b8b130427046bd8ca208bc151421f843e099c5cc44b18ada06521a5c4b106961af20d7c1af1ba936fe06e8b8d0a4a36ee08f882a9b4720a4440884c9aeb1934320822f1aea22c26cfcdcd121d0f660628afa867b0cf41ec49a98aaa26a26cdc5751b35367633f8c6a9b371a943bd4c8b8aea37e2637c75518dd0f6602980a683131dac1ec418583120614270423786b6322c4ae4225844a039411b8392844b1e941ae8225150d354e2188d529b270dac5584d9187560eb4139827115d1360e079898a9aff290c4c58b39001d35f625f887c9af713bc6bcc42f08f5359e21a846908c6027c02b8029004e311a6aec0d515a32b441c94d538d6a18826a7c6a50d2221ba6a6c56509822ae269fc6b50c3134de3b6873a99ab047c4a9888119a91af635e870e99ab335456c4c998bfa367a3e9c0ed0fa531ee21a866716ff27e45bf8c4697e317ec32b8abd0c320554473c035001d1c5e08988e7169d043e07e810e8d0317bc6bc8a9481f703ec12e839a815f06cc0578d9084331a0410c86068183030438b4b43922e326234ac4270d2a31ea474c90b120a2d0c48a474d897e2fc2345c0e511d10ef63a683bc8ceb1a2c33a4a3d8e8228f21ddc52307751cfe3a4873e94bf198452f4d3586da2ffa52ac74f14a926763ae899c97e31c545f8460b8086182a698c7431af533162b08cc489571d34255497187d625c2614c087185114361f6850c95c71d3457146758eb219d2693c2551a7d269602189a4947b193451e4a5f8a6a297a5cec043173934961f08d9c9a1b14ec5344c558a5e315267fc1f91afd228e02188a28c8b010c32241378e9e04da3c4c7490f1133d63a48a2082ab1d340aa4315862a37b2679c71f09c933ae3a6892886bf03441af838c997b31341d64c99835201bc0074c978d761d8a5c6c35917192fbe41484bf0a4a2fba583c257160d32064b0839298f733fc27241318262058263ac04f02c515de2bb842709bd2a962228aa498df15943ba4c5d8482242a563c74d158d2426120890918af095c6cd4a438492290a625c361123d2e3e5c78906986f243c61b89069803036c600413789a604dc28c4c3791ba2e3a61ac2bf05d52d7e5b3849916be0c644ad4ba996462ea40a54c2980261ed260cc36d07a5302e184862e980300ec0a74bf590fe20cc5724bf3884e139a5f4c5690942176a5e6c5fd0c352ede49c8da294b70d7c52d4ba586ba0e2a4b8c9710d42359a4f2c7310eda1dac4f24b9181f609741cf4b85886a2e1453d4b89886a2be45c2cdf109e52dfe07e89ba96e72c8c42e844896cb0dc4075839a895b17f42564275915621e464b84de840b081413a4b5581ca10a45aa8b619302139a52dc0d114b52d560728c6e968727741be8b3d873e0e641b88240967310e43104acd81a22e4253bc0fb1799255e1bd895694eb03dc6e14a5b89862c3251ec26d170928ee4ea803508d1266611a899893d7262c1ce49e781c6250a4f2c43b09e904966fe84488003000409249af8c8618f410587f4933310a4308498b84ba0924007496b84720e4a4a4c5231241216e02a882d886a199c23447d381fa003a392c7cd0e491cf638e871912911c5e2ab84d6874b0e941af8cf28e2315cc52646418bde19346174513886a198c23145058cc6360a109c373042502ae26380ab0a0914465d28c568a1b038c6c3871d15f5142e49c894113c912561b983d3076e10ce18a8d7c842710cc1df821307a510ce1df83d3062a0a2a1ddc56d01c62ce21d2cd8d1b7e0e2a1c1c74d07750df607580fb001d09464c0839284830904128800e82ab180c42d415381e6041c007406d8eca1d9c23d404795060a1c4f34043808e1cf44828043093a24a43a0891d080e04cc1dc83b50e660dd43c88c75051616fc54280828087011c482873d008624b40a981f903e607f40f68a83144e241c49286e519f601b43c983ed0e5e1cc43b4876708f6170448f81551256299432e8db082ab168c2b981d30e221cf43cc8b0911de23dc29088a10bb2127c2258a090c8e04b40aa82830a2610cc0074153808e241428684f9136a054c6d4892a82a70df4493850d008624b4023890506fe1cf434981530802289c48f83e1070624942da8b3d16fe364c2f4855d02c620b425780c50dc211ec6ce8a7718ba1604527863b0c720444659890a8707010c49681530802247c1f08a2708120df449386930e7a011c482850d16861c4438b879907061dcc48588f912d620cc06283910cc2087468941538a1a1cf4036840f08f6054c49285b516fe12342f4415382a61cf4036850d081e11ec023890516860df44938043125a1e641c1890b0896198402a8d2513a9054e39e806d0a1a103c23d8043125a0df44938693008e24140a98799124a2b3451e437d8a1a13e40238905136a1cf402389050a1a0df4205850a86fb143427c8047120a26d439e806d0a1a103c23d8421008e24145a1860909f2188c701849505620e94098837c8a1b248c3a18bc91239142e2fd865908960e945be88fb092a1e2c53a847a892b1964225843108d1103e3b3898a86fb17ec30489230c46380c32c8a09168a)))) (q (q (ReplayFast.packedGroup 6 0x20a50fc72b0e722a0c0fc8403143d181629d86049d070d6c1ef838a9d0328cc1ea4e7f9796106c2018a82870b101c1c2496b87d225aa73eca270f2138f61968e3c9cf704bc1da4e7987be0e426f4c3c1189d362e13f8082967f00c408447d9883a0c3c0e087d8860309b41e0835900860ebc5a781b915223784180808b1bd10bfe13685ef07820d6402180dd173a2b946c58b3f023e046c414882f088e22cc3d9886305fe378401e87ae9cef39646b581ed15a539d6265874b0e7539ce24b847a85130c3c1444e7198a604cc2214e6f8782250a6f5c3e91bd514562978514990b03546424e6d81aa0fb44a14cdd99ba146a735c57901c60fb43918391106224f44af88f3155f2bb43bc47238e3a1c8c5704623865a2052288c6230a21086631182188633188c18c4929955e24a23c4c6230f11366e6cd89289c87390c4944b1b963624a2704ce091251385670a89289757188c5d54d3f9a7e24a25f8cbf112512b1e5638928970b2e1449444958c461252109c623042526be4d7892898ab31544944383870624a224ec623093926464c88928895712ac494449b893624a21a2c3451251011e02389289c6738cc4944ae395c624a24e9c9d3125105560aa892894bf297c49443bd877a24a2170c2e1125110ce311843296a72d4c49449c9939224a26c4cd8912512916522892886870d0c4944cfb99f624a24b4c9691251298e531892896fb2df44944a15942a24a2651cca312512d165a2892899df33bc4944abd957a24a2674cce91251317e62f892898b331644944bc5978a24a25fbcbf712512f0e5e1892891f723ec4944a7b94f624a254bca9712512826504892885070a0c4944287850e24a213fc27f125118ee31d892884f709ec4944285850a24a2225c44b12511b7636e89288dcb1b9449446e18dc224a236bc6d71251180e301892885030a0449446398c7224a23a2c74512511d2e3a589288cbf197c494465b8cb624a2330c6611251196632c89288cbb1974494496d8c4625b2146c62305190a2e311828a8dcf188c373428f8c460a3a323c647125118fe31f89288c87190c494463d8c7a24a236dc6db1251084631182108c0f188c30346018c0224a22fdc5fb12511136311844c8cd7188c33546578cae24a246dc36d11b525be1f4894792de251c6a14e698d4e1c1a6e2c5651b8927661ef89e68e4f1c9c4ec4e67816a2b22732cd6b083a398e1a68a3292e71a843d88af712e5064e3ab81929cc30154099879513e62a0a72fc7490eba261272ec3fb06e60f4a698c8f7115e34c272dc95f15d9216e29d885a8f2b14d43ca4e59884610741a38a329a9b1d546a64e5787d6330634d8cc09cab0fec4ff4db586b60f841c54b1793022c5a542c41d08461cfe1a98a32870b0d3c5c08749150a2a0c6da873e809301241c24531899614c42784e5386b60f3a6b4c0c501fa0e4c4dd893d0c3223cc6b44b7f886a14ec5bf4e518cc6291a4dcc3711371393e3aa85610ee1282e34d8a0a9c9b0cb411640a78052029a0c9c3e503251f260b487c883ab046c0ea81489ac701f404e8d629c9717cc13282c5041127ee2b689fa85e30bc418682dc9c93108c20e840513c132461178c908a230dac006812b0a220ee24c1c3cd13061dca723ca7d08f539166e68be495272564454822f152504962818501023204926aec1dd1ab92a6e45489591535343e010842c885f16542178d0e9b37015433082b8955f17ec5574ce599ca366c63788689673199c59c4d7782322dca564c5551591337e08f80dd06b2010c43a887f12a620cc3dc8dd1075e0e3c0a58149035e0c2466f80171aed011612a80449c87197c24d8ac6825b134c096851a9c8315cc3cc8e2c9b2f101c4c94c6598ca19026bdca291b2e1d7c6e04d6b8846106c0fc8a3294df2d3c5378a049a7307e42114c658d4235aa53cc0ff02b905460a880b318c927d648c838a8c0b31ec3338a7913e90a4e39a86051af50816149820495eb34e439e872115e938fe368826b0c690cc619882a89c7b08ac15148038bde09b44014e3b8eae229271cc0d51add2a363318a8c9beb0d845ef8df49c6f12fc70e87e512822e9a401c803107e0eba66accd51c39284e1b78a129c6302d41ea4e2f86620ca44cf4e2d8d360fbc3bd4e2b8ea61a343b84b83928225645c14e25896e1c32711c76b0e7516ae3a485aa902b08ac1ac83c104da20545434e1f99ca1dec2b7886891c70d6c11c83dd07151e2647184330f112c2e2948b0a9c3b035c6b742db85b60f4a58dc00d0c062c6a70cc08b1bc138563a28e249c2711d423c86c6992307742b983e30d421d5c3bc88f90ffa20945c9838705860c9417546a98d523242705c47508f21b2a5d1c5030a02048c5d146bd865a1af2549c6a1152535ce6b9815e9c13262c53d48a38376228a6fec23305550ff61fe86d29a7f0a0456387370c852f363578bcc9a131d5c48f497b86ee25ea415c82b12850cd66848335056d10ee21d8d3e9bf328144b0895c9bdb12345994d979b2e38d26eac4970d9136ee6dd89429ba732e43074dc989a216ec28c4d318ee21c647064d0b8d9a28f266ac7e512822fce06b8d0a954f12dc5534489833212243bc45698ad22fca48cc35906b62462631c74319a91f36578862f0ce21f3211bc757046d27f62de87908d57193c4fe41b78e8606da339ca9518c6) (q (ReplayFast.packedGroup 6 0x29ce5418c7514e60572783c5490b813c163e98920970715e45c14acf87ba2b3a781cc5318b13c0648a891f125a375c44844e98cce13a2672c589125d07be0fd81ef010508964ac822519c93bfe25a80829dfb07ec25a85e8946b133c51a4ead8c0609ec7564b539d5a2d4c77dc26302b7045457f40fd81fa012c0ad4ef98966179a77bc537096617aa77ac6dd0bcd2d8e29e8b629de712cc383418f86762a0a048c56b10ea226c57780910bae063c0f14ef18a7624ba718c0b71c613a7e12a8e9e812302442eb4ea7944a3a9a2e9c0550a76058a048c0910ba53bbe0fe842083cb05240f2814a9dcb1a847724eed85023a92035c37100d533ce36a86f8997b313465e83ab022e09943d0417986f63a040bc8082933303842148cf31331396e7158bd70ee21c643068999084e24fa707ca8302c51ec63d8811295db1e6472d4a378a5215ac06e8a370e3a383c5764e5b878e14a42b580dd04661a4c6988e5b146d3bae1e38ee987d62c2a773c235172d3b9611c8af495ff010c57f4cd7837a335a198c03d06613b8e39c837119b9386633389f8966b1d3c5928b351a8932661298c98994f0c3c14746ed893e1bb465345c38b8627a2157c0eb02560aba112c35f044934861fe8e19152133ee3cc8ba4835f06bc3e74b91938e2e44007448b8c32122c38341c3979634840e18a6496a316c45a84a6399f6298a74dce9b010516de0f885b70bd13b861f2893a9dbf02146c84a318bca12342f442f186da106c20e89e1146206fc3b583d1137e27741784503898a140a76ec16902d624fa76dc25917ed342e4368d0b0e15285e0f881ff15a6289c20d42f985fa0be404a8a169db3254c459897686730ce43854bdd83e207fc0414bc38eba2f72409c81317853b5e259846a9dab12e42f449638eae258a74bc6691d2d3b4e1f68dba9b13396420d81ff14651b5e2fd86d7193229b4353876b0d063624766820d11cd3b460288b2515613b3e3ab8c64805712cc32e853308961b7476085eb08d62cb401546dd83fe07c436e4cef899a15f4497451589961d2c22585150cba33ba742c169018e0652734c36b19d61cea723c6d71cd136fe0ff8d7386a6107a5a8c7451d09261e21a8eb31c8d25fe5a8842a8a6314c44bf8d728027004c2408062871b010c1ad838d1052254c5ef85c515b236fc4c383f303cb02240f242518c32186c212821d04a2139a45fc8bf12413b36004800d04bd3b2e59283b89d9307fc5924ec7877204ac5714e7f94ca10824a7c081129d04260c181088ab339fc5e54553896a11922a8c5510aa5155e2ab85590e753b160f880829d8712d40ff85e89d83112c29984629d7f094c5b24ebd8b1217aa677c4b30a6e16bc2258cef1af2118a75dc4b301fe07f40ae85eb039e15f4599ca6516653ae62a4855109dd3ade29b8e089d6b19642fd8a468b1f163c3c14e9789661c3a2c5c58b0f01392e2f185eb038a07fc36ec08314ca1b7438647cd8a7a07f42f54005800a1f326fac3c51be90bfe32682fe9b231d046c84ba38e862e8a66fc3c319bd200e3a088028d031d043404973845625ca698c6931a61260e3ab89829b770f0c6dd4e178eae385a415c3c3105538fe1f68e969c73089c725443b88ea10ea11bc043046d216e29d885a9c670f0c71c4dd18c9e38fa6dfc3c31b7d0cf603e833c93ff19a471941c3838627fa096c53502592e361e18dd089c712a4271492587862e322e1c07f150508062e182008b3f170c2cf459d8b8616722cdc5c30b3512ee2e184ba8b83170c2e045e98bd224922f3c5e7124917962f289248bc7178c49245eb8bd624920fdc1fb124907fe0ff892483d707ac49241ef83de24920f8c1f1124916be2d789248b031604492457f8afe24922bec57d124907f60fe89248a5b14b449245338a662492257c4af124912e625c8924896b12d449244b3896624922f0c5e11249177e2ef89248b6f16dc49245b98b7224922d9c5b3124916c62d889248b6b16d449245898b1224922c8c5911249163e2c78924894f129c492458d8b1a24922eec5dd124914e629c89248b17162c49241f783ee249229bc5371249320e24b8c829d671ab45234eb18d7e2f12757c34f083d3ab63a5844b0c853aae12789289767044c5d98a3c94af0fac52b4e33869e2c4a049c5db0bae024c6614835823e20d2227c453089e13ca552c4a91c65146e21a853b13750efe3a780b3016e0efc552851a960f041c5834ba58d2619441198af496ef2ddc6c680e517492f0e4558bc29d3b0d2474e4e8d95ee3a32554ca8304fa2aa44f949fd8ece27f24ffc1c1037e27fa754c74b08963282753c31d051d3a966758d5097db2fb4154803d0f553a8e33189f89d4309ec6cd4e9f8cce2a7271dc3611c7531d60fc8c749d3b36a420d81f9144d298e5328a629d37013c15e4cff83f23162157c36b13e633fc5418b25055e05621dec66100aa0ef22d5c3730b55390e140834f16322c947214e9986161b4a63dc491091a11b242dc43518f6216c1218255089a003c26580ed09e53a5e071857916193a562ff800e988f195c2fd8e1489d310d462384e909e93a4e2fd873a9d230fb42bc877a9d1f0f8449d4e8d8f620e42745c8e709e53a26267898b09d1382670480f3170939fe73f8e8783da2992096c44b025903ee1b580fa9d0b1b6c3c64a098a5e28224feca2713fa) (ReplayFast.packedGroup 6 0x2564439814d029607843e587cf03ba334c4838921133a3ad44fc892d0d0a1e646da86fb122a173412c8cef1ae1141e2e382631a5a18241368e03023e1d0c32487450bf618fc3708643088a0a6c14c826504d2168c3c285c90a4e318c28387e311162ff40a581e1107e1f2c0628b8d15b2334c48a835712422e14744873a8b93168c27c85fb0e8a16c423d85c9111620fc5c68ad9122a0d5c1b08eb70e76247c06088da8b93047c3a1884d0a0e14244908521097a33922e3c26d05320a5c14d8d2d0c921d1413185fb0c7e190c2228c471256182470185c7023e1d0c37286e10f221d443b4875d0ece247c496847b06c211f45e2848f092e1b0c1d6890f106e20f41f288430fd622241e582c70d7e047c3a1829b053209a42938bfd162a07844cf45c7823e1d0c36687450f161e1c200891f06c20eb441d883d10e61fac4448d2f0a4e141c0a68b230b92171c49086fb0d0a3ad2697cd170a4214dc591892089e713cc23d4d2d84da249c13186490ca224ac70a8cdb8e5e298e6748a629773047c06e8525175121c671980d51b7912961368651078a3b9c19885ef022e1a4c5eb860d15d21e7419486d110e21bdc37c879909492d763a08cda944b0d6c1ef8d8693871d744e14861849e243a31cca25051d12462488c7b0c7211923efc3ef10f919d62fa867483df07bc2f447db824e1f6c3ef85f704ce21845f34b4796ba243a588cb47121d27565dc890e8b2715ac3b844698692243a051c593162100ce23589d508d2028c019434b8696243a188c6df0e1a0c443c7443f8e721cc426884d307a62db400782d5087e11ea68bcec31cf934462b58941115225646dc8e4f1cb5340e29184de99f324544838921123e248c1ef89c099c7338c54184090676106a67ac4b30cba3b02677c3e5121d338e20e84231883102c4f0496b81aa25aa605c7a502461eaa52ec30b18150cbe1978a5c8ab7090c2ad4c1f933a24825f7cbef05222e8a5f7c10d0f452e8e1bf8d4b12091e8e1bf84719a8224120dac35b08e20b1c3ac8e53079606d43d14b39821a2472567c2390c290de65e3893e85b71dac1bc82da92130a441cf839906e22422565c72f0c021dfc6e386c6831f063c73245d98946077c2ec4ac784fe2c4a55dc53d03fa058a554c0ff00a2383a279c58909dd10de21b810709e515562aa81cb0b812a3e5ee85e50bd616e477f4a81899614b42784a738a6e33ba538ccc3174528fe21580210032053a51ac0551aa9287e37087969437289c5654a018bfe0de439d401f8ea61d544344015802a007c153436586ca377a4f9c75d1d2527be54180f90f29243620e890d083527260fe8bc88fb31f6420d49178382020a486c1f114c921ae265874f12f63a2a3bbc37505e50e966fb83ed19920e9465a88688d7f2f742f346ad886a132c71084f30aba03146fc467d946a13da2d9c6611d59156e2ff8e18895733ac3008e2289372e6c6208c1e889f09b457f44058afe1e021a0c58314e10cf64b08d7085c30f943ab860f114e22c44558841104a23cc1e782ed031a1de2159c90b132a277462e82b182a60e7a156cd2f19e90a06236852f089909e625b833c838f071c7628420838f07fc210410d821a340a09ac5250d4234ea086c28110d6242c1a7834113c20cec1a6892b121e0b84227826304f20ac415682b30ffe24542028927122e071c0078d17026a1ca43958a011c321afc5d786ad00ea05ec061810d0b3207a40d344058086350c453875d116627dc3668d18838f10146ab89170eba10e459c8e9f089a119c35f8baf0e521cd425d85b3077215fc0e3855a889f242c14082e113c210141da81cf1cbd0b864f08405067624b41a0890f069e24ac227892705c228fc67a836b123e245448687570cfa08e454085b885c31014170444f880a1d2448b83b905c3073c33e428193de242c43589f3121e3bb448f8ceb0502272433089231a8e31a456383b51a7e245439b83570e720ddc629849b022a0b8409e8011009a32cc65883230d9a073c22784ab124d113e1ee8043088a241411c844f117e24845f78390889f1114227845108da157429085370eee397c496477784721a5c1ee80430eae36846b8879901aa23e43bb8cc5104a128c2508bbc93e719841a08ceb0502126c69649ef9216390c49549c18776038c50d440d8cd2103248bc7371d3e314a019c03302c521ae05a890a8d571934355822f15751506241854110ce338a206c0550a7a3b5a1dec16b02ce267a1c2c4051cf50abe0fe853902c502d620380b5055e245c3a4886a855f02d402a89f3025e27842038df2816b0a4455480b518ba2454730892300aa087448382af123e0e1449080e31cf220c44af83bb080e27021c2c291155202d462e891506b6283c49383bd09b20e140628f05041608fc4ff890f159e24aa1c2c53b0ba629cc50f8d0d18a63442157c0b515520abc473800f070a00c429d8a73199a10321c2caa9016a0abc007824d121e0fec4838a0f124e0a4462e89151cc2248c1de892113de0eec43d8385128a350c49549f393e62a0c0ac49ef80aa27060fe853d19f10abe1b983fb155202d41068a8f13dd02d6730892300aa2aa410e82af138204ac48a892113e62a0c7248159018a03a405a8907077621fc4198e791caa247a73cc35b1cf1392602a853d02c12aa6724818f155133e62108cf913c1))) (q (q (ReplayFast.packedGroup 6 0x243a127c24f121d2db661f890e85c70b8c7094acb85c62b2a21fc43f121d285e50b890e86730ce44874b699b12243a5adcb5b121d2d9e64b890e85f30be4487494f85c6253a5afce77121d29de53b890e960f2c1c48748dd91ba243a17dc2fb121d2d3674e890e96930b8c7664b439d56243a1a1c343121d1c9e393890e92d325a44874345868a243a58ece59121d2c3e1718dd495f30b8c705495185c62542509ca13121d2b4e5c3890e866b0cd44874abf979a243a0c4c189121d2ade1718d9c953b315c4874a8f9a6a243a0e4c1c9121d2a1e6f3890e94cf2afc4874a5996da243a169c2d3121d295e587890e926f24dc4874a4185c631aa516cc7f121d286e606890e8cdf19bc48749ab9356243a508cbff121d27e6569890e93b72d9c48748eb91d6243a4e2c2e31639270e520890e933b2714487406980d2243a033c067121d0bd617a890e866f0cdc487407785c601da16ac2d5121d1b2617186c88d5f1abc48746cb85c61b2a363c2e30d8d01be037890e85a30b44487426185c6098212fc2e304bd01d6171807486ab0b8c1aa42dd85c60b724adc95b121d01c6038890e8d871b0c48742df85c60b7a17ec2fd121d1aee35d890e8d831b04487424d849a243a11fc23f121d0916122890e84af095c487425b84b6243a125c24b121d0d1e1a3890e931b0fec6a887d91441259660b8d06928f250445484e10e3e2eb2423cab7174d0fde01e8bda86c709b46ed83af06c60fdc6698c090f410fde185884710ba1c841b08633088e21340de83f6926b35ac73182f091b720a44a98afe919b0c7c37348a39386243a167c2cf121d063e0c78d6a85ef06f445141e385ee243a047c74b025a112c33085b314ce003a044c1e30112023c15442e7865a0cac1fe42e587ca1d5c1b0826d152a20dc41d884312b21ecc1e5877905ce0b94151436586b20d94110838a913705840598162910b30c4487436586b20e2c4a1823106c91e9e25986630e1d146e39a8d0d0a3500561368a3d046622e4419883f10322b9c00a83008d8b3914487433381fe262c57c407b80f60cca1d2c95907490d961b287a686931b141a48b5f173d200619689648f172c9420d478787ba251a36ec4b30cba1b723c2c25313b5122e35a848a8dfb2d2448746f38cba2df235fc6850d36187c12cc259121d1ade12e865915391a2629b892e8baf284448745458d6e243a240c98d121d09be1f9826f0c89004e0ee87eb0ff622840a78199032a175c2ed8087002612042a28bba8c8f0fbc54945cd8dfa0c0c37a45c9896e014423641ef896607ba127c667049e34520f3c3d71002079a1c1cceb12461e54099812d00960e0c00745c78c021d2c33b844b0c8d14fe08f8cd316e5141e21785490bd1124608f85250295114625f811f15b2149452c442f89661f320fbc1f7120d0e5e34d8a57150d0a6612e8c22852b133449742479db6243a0f0c247121d036e6b08e01099a39ca055c9611d1d02461f48d86803f09b4324874504c634b42fd863f0dca1b843668643088a311c3048297052a0a641348e0309f2036c4828a8303c2007c048892d053602ac2668dc11de10a6e1cb8b908247262c1cf40ab8ece24541ac87810b0e2da42008cf881231d9c49585fb0e8a19243b78799012212fc291856b024602ac2178915067a243c14d80c517ea1382217cc151afd0cf634d83eb067a2baa14dc56b1db60a6c48a891f074f30cc6da40ab8ad6148c25f892b0f321dbc29f84750d0a1b2405580c50536247c3ab877111f223cc41988791b6a137c48a842513550a6e3b384011bce2db448a850d120e2d346368b42815715ac3cc84e11a0a21e446788f30df61dc43a98b8a812311d42fd8921137a3ad44fc84cd0d9235841238f04803f09b4324874504c634b42fd863f188e24ac06d890503c2182470186e10d9a190c14b829505320994134847b08623ac449687990156007c4908eb5085e382424b8907122a38042b983ed1ad1007e758892d0f3211f43a184450c12136425f85230ad6048c048829b1d6224b42b585230f3211f4222801e81573ac4496879908fa24143a184450c1214844de856b02460e9c00fc4a3003e1a145e2401f897e1bec46688cf110225044ac8d0509be1dc405580210f4a007a091c56b097e1e643a181230b522c8c442888b11062204379883f12b2226c3b885d70e3a301a1d3c905137a15ac25f853b0a421e64048829b8f96330c42987530d121dc4479887915de343c26f40918f3224844a484bf0ad6326c442888311021bcc4ac80911ae107863728a830dc21d1429e8a8f03c211ec25384910bd216e407c41e18ece16c468b40db84c634b4304826d188e380c3a186490e8a17ec31f86e50dc2190c222829b053209941348291023e141c1d381e117ba11444908bb90a4a2ea459180db0196245444587a519c21eac04289fd1436373476d44519d6a14dc5398e73151d07861318d2d0c1209b4623892b1c06047c3a186490e8a17ec31f86e10c86111414d82950532149c0f08935164612f438d89211d6a27e434285c70fca24e44ac85c908a203145728d83122917262ae8dc1125a1e643b845c7829a052c0ee80c5120e11444708a2c83c3098c696860904da311c4958e030a4e141c1d3811f0c921d142fd863f0d9a0a6c14b829505320994134888b1106221c41987b919c2) (ReplayFast.packedGroup 6 0x24144cb8ef1018a3c142ae854f12c6083466941cd8ece133439d820f039a308c12f41cd8ece13340148031050213d43808e28827f19241488987039a394409f8a2e839b261c32482910e6e17fc0a9839b0e5e1ca468f84350bfa17ec12e861711be27f402b847b09520a0209fcc8702a610d426684f50a9e15243b38c6f1ca23a8c4c5825d182a26e43a48745027e01f40e6805705021c043c949878c9224ac3278a7b190e17ec3a286b71d6a09646f78153184623844c389890d9131fe32484d9137a31fa21dc47708752fe627c8055136a34544f081ed02612efe24986c8849b01f417d8067049a0bf20e7c1cf02c12dde5398537086a198c536847b08761cd46724b4d81aa37aa593c3eb164d0ab63b484110e920ab2531c915123a35044a14a5f9ab2078a50bcee11d1e29dc48a49d3924616cc225874b0cc20df402a89b514be33dc0198b771b1632c214bc22f0be60b141b38bd704120a5c17548fb8f56267c3d282c706d22efa3e2c7c500c119f639c867c8faf3664483458f9256163c44c412d8c9a04b2229c92b0f32285a188c53d062106a60d48906862301440fd81628513010c3ab835b0fad0a0e3a183610fad04b6096828319b6274a141c8fb050604b4324829108a61b6c38683530db61c34188872f0e66385462c828886231d146748311010523ee096864905220a0c47d85c9154a1b6c531872f0e661d9470a8c5908f60a246d84aa58ece298a47dca630eca1d9c23d849315490a0e09686490c0638541418a831b5104b64958651124e17ec35b8c23169a1dbc3a2864919fe0ccc508891f12420cb434d87570af21de447688f9104a04b41248a430c3a10c4364806d08f22c6c47d412d924e0ccc4908cff123e17ec35b8c2314221d141be800f073602a46cb812d043a247449182ef05d61d0c1b084bf00ba0b1c1628bf8969b0fbc1f3891f169a33fc6774d0787de29de53b89c70bae003a2ccc56d0ad6241c2cc892c8d531a3c69e45998d5216645144b719846262c5b84cff937e271c4c540ab815625725b8cb71001d2c5e4908905117e2c5c4e741a5834a241a14fc359003e0f1c06e811f0a4a2e7414f8c8e8b5f14cc2d785e897972f2c764890c91bf12dc46f4bc3920a2e8c2948c8485030a04233443d887a241a2c1c583178533e648a8d4b12d533be4958651124d339e5178eb499c3156448e4cd387b6247a59fcde3120d0e5610780f1016e0e5459f4cc78d5e2d6a341c3150d0532e61f2891e8b0f161c4834aa186e634da484c585120d00b612b8909004e00b44cec99d1ab22a840f14cb787d63772652c2870c7d2c4621c8b109947196422588fa903b003409e8ca285970f2c1e682cb02d62072489c1f71cfd163e3b38b50880b163c190c76108090b7e14382df064118ee06b80d5122510361e38ca48577197c259840d00aa1c3431d82ba95030b14163893e922f0edc1dc8287122d05460e08151150204fa392c367058a099c39248c7884e10a44634cab869e3a5a2c7c6a90636163c23d4ca5821a350264bc5f10d1e183a1dec3cb1a0e0b0c1de422592720892646c0dd0a4a12fc3918b0c8a1f058c0ac850f198d2cde39b8029166d322e3498799105e24f44a288f31c1a1c642c94105820a241a63fc0ff1ac237c45bf4c6f899614bc6b04c6d886a29cc36247af8eae211447983cb079a1de4161816b02ce1eba635c56b1ae12eee11c8bba98c7226c6b1481d88e62072597cb2f02b929d653a891e98af00e410e82a4988f013c44d8d6494eb29d44834c1f84da307c71e88111272377200ac3c1002931162ae857300ca13da34cc6990ade35c21b2c8ed11f2254c4198364987f10e452f4605886a181407684cf132d30ce3a58b76983f0fa460f89068b1b16344834c3186b61d5c1cb435f92b20d7a5b3c3ed0af2038c74643a587da24e41d2469d865a08ac34e434996ce0d22617c94f0831303648f82331d0524ee1f3893a98130ca413b4b7997ba2db2542c6691c49281e542890c85e70dbc1794333886a14ec07f8a0706652aa66f78996935301fc55444338c1e183411d822719f90ab62d58433055a0f6c265897b0eee26a414586df16f128262658a08849f35641274b778b6604b4007435f86be31bc6458cb516ee21a2603c959115230bc3508cb8929b253465b4a2b84d229c246ac75911a923ae2fd875d0ffe2f4473480b91315157e2d2855e915b100420e440393aa2a0c201833708351fb634987ed115a38323afc8eb06e633fa1a4c6bb0efe1d7c1a48a2a97ff08bc35083ef15351b160f086c4924b368c4924bfd8a6616da5edc37101e6299a0ddc1bb0b59268e08f8e331346113a5e6c3591239260606e857907da139c4c089248f5f1ebc6a748db823e377413688da871b03741e1838c950b28cc0ff8a84826b0fbc09a4ba9991a21324ddc545168e1864622803113751a7e34f84270aea339c309473f97521cfc6b54bbb8d4239aa5d4c41d1d0e35aa5cfc30707f91c4606a8710802b193400a4b918c720aea17fc23305fd2e362938b8b81aa3b4a270c4c3019e13825c3c3c519a92dce58388dd1bdd19f65098b73073913c633e84f0970b256445485ef0d2632941b0875707ce1f543bc84bd19552dce12b8dee894b12941d74a17942e286a5b2cd9f0c3513be249849709dd2b564a88b64921f2b5448743498692)) (q (ReplayFast.packedGroup 6 0x1d143ae86db0f1e102c5328409164e020a094c47b02f604a25acc60316b128964908923123e289448a4b6586b22b941c883dd16c92dfe0f9842296cb247c39f8bee969b15743c14b278cba3892553c7470b6a263a552c069034d2a1632e8ef294a308cc5288cf08f6308cc3d849d79212275a52fc4110f1d28d6032858d09ed287e208890713fb0c641e949fb8aba2ffc2c649078ed210443cb45978b2e1e020c4c17503110306060873a902f12fc68140c181820f52407c04b01ea058a1d4c5a30f210cd629280dd046619440218829106220bc440895f128a37145d88e0d179e35dc60142fb843a08e419a82fb04fe3a6a0d7c933035d0806136880f102e254c44088b30fd60ea41008976919b1e34466879086c716e404142018e820d8a0c1c183040116760c1859c8b3f060c2cf410b8306042a088c183022101de0c1807680e7060c039417f830605fa0d0c1a1120d069e0d389068347068c48341eb83d6241a2c8c591120d16062c0890683d307a4483406980d2241a037c06f120d03d607a89068207040c48341018202241a0cdc19b120d07d60fa890683e707cc48345978b2e241a074c0e9120d03be077890681ef03dc483407180e2241a2cac595120d05de0bb8906833f067c483417382e6241a0b8c171120d06760ce890682eb05d4483498f8a5e263a4ddc3c517d90ef61f183bc8f5f0f943d7474d8c962e1229fc7430a7d0c0611983008de31c7c3a6434b87820d2a376c6f10dd90efe05c83be90e30f0460f42e18d420b82388c53b1d7508961f582248067014401943c387da1c42181c3c310e10b9e18182e688a31d0c22849b780862ee2355c32d0d55258e1f089628daf195c36b497387d625ca4d1c5251a7526262928cde8f0f0d6c70b475986b61e1a28ac3c31cd904fe2b6813e8057145401546a98eb21aa214fc743053d245e67589168abf148c2af469d87d21a72400c651100107be29e81ee930f07845b2497b8e7227aa4abc72d1dc5236e1f58ee486cf0d9c71c480b8a5227ea3ecc76d12ad1e261e38b4c8f0b092c52f444f8782113a1a8c35115091ade2fd86b68d73094c51a44ab86e612aa07ec53b01f9199629e8efc8c2f195c72342f98cca3262050c0a105f118162fe8eb28b570d4455345859bde348a2c1c5fd198d141e3318d5289ff0dfc20644eb8e9e25ea244c6670f090e560a988e086cb14e44db40bf8282318405f41cd8c9e2474490891501c607321afc51b0c090d2e0218364860b24e41af42dd8af61222150c3e1124222fc2b5896284bb06540cc805d1db9083e1b58c690fb20ee2106cc5d073d07361ac8ad704560cb46e7413f81ae07740cc410f8a7a12cc0fe850681e30a4409f8915039a24ac32784350bf61d1475a8a7b021e11e4266876714e61cec10780f1120e055c27a8a7d132e1574587892d120a2e8c12d879901aa37e450c891e82af083c26c8f050729043e0e6892b0c9e29ec75a87450bf610d43248291175e367c087820b0c7e1b843648b0f091e083429b846d1c02055c2f5420d839a24ac3278eb51b3e2ebc32485fb0e8a29ec087820b0c7e1b84364848f161e08341078203027e0cb448a892d043a1a1421a879904ba0314448891f0ed22804275846d00720a842d58ad685430fac1c9882f127a1ecc41188f305420bac6658e1f003e0c14405425d92562ebc49687991b3e1364148825d1c021cc44de8ba31862247c156c40107a5043e0e6892b0c9e3ad46cf8a7b043a1d1409f891509b21924148825f005200c412e87390e620b741568ad7174631644de81f9021d0b7675a8745086a14dc06d846d1c021b842ef878c855b0a4409f8915039a24ac32787451d6a29ec10e8d9f04be00c412e87310e7231bc5d7892d125608743cc8c31123e193c3a28401055a0b743cb89c507a50b762e0855501020b741ed42ad8e8a0a5650f85551b0909765d7892d1b3e10d449589971ac213d45d185370aba2c3c3cc833d131230c4702891c839b04fc3248291086a29b412e81cd0bf617fc14a847b0952354c140802904be0d2c02b4295839a17fc2fd87370e6a1ca42f6813f122a0974482840d086a2ddc32482910b0624b414a8621043a185c12d800f01e2241c0ee83ed0ae603542c28393124620c429389a30fd622846ae891d190a00e41568281123e127c11b84ff0ba91616637852f01663722078c0f10b0a13d230bc4350c920a54310821d027e24542c1892d039a17fc39a872f0e520974482840d16ee0a4412f83eb191231bc27a89230b0a185c483887112390a5609f89150b0624b40e685fb04ba2414206854507d60a5429789230d72236c48e46b9839a17ec14a8521027e24542c1892d0a8a0fac11586850bfe1cd4397872904ba2414206843516ee0a4430b84f5018a03c41c98907106207742b987eb0ff606544b18c8502ca247c08a87888c2f15244c24295827e24542c1892d0a8a0fac1158685039a17ec397872904ba241420684350c920a446b38eb9052a11342ae8dc90d72045441b844f130a24720e6c649086a29b4148843b1ca23a8c23d8685039a151212ec649086a29b426c82910a3626f45bf843b1ca226ec23d8685039b1acc496825d039a2a9212ec7670e5a1d243a3891d1246007c12e813f98fe04fa12ec91d099a10d426c891507d62b5c593882912a6191457f83f1023e) (ReplayFast.packedGroup 6 0x79649089230a4a12fc08f83c5125a1a841178651189e249448f8bb90eae06dc1f983f50a82325c30a8bd7084e137457081e50aca1fa44cf87b307ed137629284dd0a7e2a6c441454186c2149425f8743114e22bc440836711aa257c29f8541109924963a2876908020db41568d0f138a180c06042f781ee2cba14fccdb124e245411c890b125a24841e08cb707d620a4418882f12a6257c4a28bed124612fc5e7829f0a4a249406e82f6979f0f041ac83eb0d423764482853d179e33ce4958a398db628e25e7ccb7105e21cc4a283c106b20fac3508dd90472194419683b10f62325c65f8565179e01e217bcc9705ee1502631c09d18c5336e0fb8a1a97db16d43a381f70a663b0c2f485e5144e129c2c08bed0f21327653b8904982330443bc441780aa14f464e8e4883f707ec76a4139882e04e20f5c1eb0b723be218fc5b50e8e1da4235831f0f210d1636d83448da719c436948078cba18fa3e0c58919b504b6096892688231f0401f43db8e921da40e88411100e0f6a03cc7bd118600fc03c808d19e507be04081ee882b020c37184149a7b3014152419b8336020a0e8c76903a10ffe15582a304d230a218fc31f07fd34ee32e8b271a7336c45634a858e322d7251cc4b30cba2a140158e4a943328e43c849db80ca174a45bc34f0cbe12e224dc1f708023aba209ca270f1d078e0d083d500de28620cec17702e6166c04182cf13b5066e3b48a59059e104c1e8837b033e06740cd88b711ce078a168c5290935019e03481a9034205dc0ba859b13b6019c168800e9a6f07d40f48a331a6b27e420d4d2f83e6286a696c791083e348e2dc89f88eb71d6c4cf4d17891e11b217ac177154a069c51982f507a12e6653f841a96a714cc2da8b5284e309c45cc4d0f88021e3a681c0dd1a05343620087909a0726246104cef9d4e1c22674c49905f91d863b08d8099bf16c44c24cdd83e606a40ac81a10b0e2a7a669ca651a712cbe0fe853d165e2aea4d4c53b135133460f98da8922705cc4894cc78ed21e4c1e9879106321d1265cc36d082532ce3b487930f1e1d1c2aa4cb18b2a01c40d44ca78072051a649c1750341319e7408173010531862978cdc89731b6c3868db109722b1a107c4070e92083a3c5c9d503d207d44fc878a987f07d40414c338836107419b8bdc983f07fc649459d8f021dfc6e382e30b39201e55b83b688271da42098806979707f42f44b6f8eca1e42563c745144e01b44db4293899614bc21b82930b092aae33184350cdd12361f98c1719a20e1a053c5b50f21019e0338497091a029c17e4a5f936e1e3c21086e506a926de36d878e922f108439981f9122d201e16783d28093002c6598ca7009111462698e9f001d0c2661f8c32840b037425f811f08a22c8c4db888b18ce20cc41f842d15ca0ebc4288309100e0812504c17507a927ae5638a82921b11fc4bf4711822a2822382c93d11562dba36ec7930b72299220ac749082a1e3a353cbdd08122432235c5b505771d1c3c6420784722ca20e8c74914bd071e1b684010fe5043e4a18deb167100ae202892d03a21a142ae81c7122a00ac2a28a2f16ee0fac2a4810f124222fc4828963191a247c49185331d8628cc382402b880a24b40e3891503a21a142ae802b0afa2be408788bf08d2258c5b4891e8057249c202892d038e245425981d1092e1a142ae889908f608e41f58677165226c4324890b0e1a1934532802b0dba248c1038905191a248429b85b90bd1081e259849708f619dc2ae868503a2101449681c7122a22641f58239165219243868a65067e07be2dc81ee838f101449681d1092e0aec38881c7040e26c4353890b124e2f2c48e826d08d622642d08d7503ee2aaa486c5e1198e2f72382c55d0a9215342be879112421d1c64689228d4f0aec3538497080a071c66985a108d715243c9420789660aec10386631b4e1c32103c2bb13621c445e5820712161934493420787e2081c2048cee840f281c15d89b10e220744202855d13d5071e15d8711038e14dc4d884b30e1a0cfc5328bdd0b6e113470d846a838f281c15d89b10e2207442ae84050c921c14103888508420fc40e389ea840f15f415d89b10e22074424b855d03fe081c3248a07080a24341f88c1e963f0dac58f4c1f964a27ae630891c8e230aec259865d183e1c32381c7450f1d11ae2be84b30a6e28342f4846b0e22015a2d7c94112b22aba15dc4970cee11ec2be89210b02152415d85af196224122d7c685080a24b41f78a07123e1d5c33b847b0e02268c49186df17ba16ba15dccef063e24320e8cce90dfe1c0c0e88405092e19dc15d8cdf056e0c7465c847b0afa160436d828f001a002c1b78cef0d9627ac35c810a99df2f7444242bb99d21c0c37f8cb903a211c4777831f057518e60278a26857727fc02a8639057533a64d881d099bf094c365824a99b715f423d49b18cd212cc4d84cd38b0211ea5a8c06d16a211ea0e3c4070842071c2f08cc78dbe1e4a65cc1d119330a4408641d1993207f44868423067e07445324cb183fa125c202810f0b4214e425985e8930b1d244c24c99920a242c1e28bcb123907460e881ee98ff248c292890498c324b448f82e51215307e36d874514ca102c3c787670eca11ec25484970e0d2fbe4a98ddb154626ea5f6c76508f52ee665c892c970b247c1ee891482f7))))) (q (q (q (ReplayFast.packedGroup 6 0x10844a881e7027a253c2dc86db0f25079e296886a82d300cc09a892d01160504063891d080e1d240a189270d42242c26c891519f220bc4a28bb1066a24ac36d89b703a21e4c3b285b90b6a36fc532881d05be020a063c3ef124e242c26c83c506ce079c06385ef0e82313c320826d0c9a229c458895310320ebc773871d189a30f447e879a818f249c29b8cf30a6e050c1d0815112460d9c1f786a1045e19440638615084a05a418887310ece1d9427943118a6e1d143c787910dca1b842dc85b117ba0afe041847b096a3af20b4c537078a289c0fd81ff096a20dc4fd85ea818f0cb43a183c5114e22c44a9882510322e4c1758e4d057e07ec17b891f06c237d406384c702d202c217bc769183107ee1f8840118962b620f3c90b078a0fbc350891519f2010c1ac8829105e254c3d98945075e007c56787b103ce303c2b3857b05ed0506045892d026a00cc4828141139224720a0c9050a7207f4493890b045e13641d08311122a29e407f8ad5025a058c01c831f1022050415281fb135209b43a28a2714bd07ee07f85390eca1f04478414183fa0c8c19684211256102c51381410b6a07ea18fc6a1045e22a44fd8615084a0d92188c3ef124e1a84485822f06b20f0418f8dd919e5022e496813509b200cc045831106ba1a146eb84690a6e12cc38586df0db22f743e085ea86bb242c48e820f149e24541f68d4b01aa0e4c4178945124e2ec419a892b0b1e11a436d84b30e150cd648589270ca224545278d4b07da035459483930ace15ec41787b3128a33c45eb868710ce20244bf8ee718122f8a188c08b125a242c09a8033124e0f1419a89150622247c1b0836706ba1a143498dd7090e11a43a0826d075e12cc685883a86bb0d9c188891f0eae0f9c1b0890b078a249c1ae84870bde1d04136864d10060ebc29b84bd106e22a44ac860d195a1de2243c92b08b311a436d8d3a86bb0d9c188891f06c2242c1e2892706ba1d0413683af0a6e1d3441b4367822a047c553892286bb242c3748311123e0d741e28143074205444918311123e0d84476895315b20fc4619435d88a624ea0a8c52d02a216242be847b0eca1b8423543359216022c1e28927125a04d4019804304660fb428a8829105e254c3d983350d261a346eb846916d2247c5ef8aa306ba2ecc136864d1a410d7629b8a38866b249c28a882f128a0d641f6890b078a376419a890b078a249c1f68515105e25143d9882912a608cc02184d90ca2372c34387b10ace15ec4bf8be3064638bc5b48bdf123d022e48281fd011624743a48407170227e42dc812f16d5022e019892d193a24541f68043026a241429c890b149e136449383c1022620a4417895311661ecc1ae86931bae28e42f7826d0e2e19342278a9114ba37840dc807b811601ea1aec90b193a245449383ed022620bc4a283c1149e2ec418f83359256079c2c784690db6369218fc90b124e0fb4089882f128a2ec44148881008624140fe86511c1a1a1c3d8871f0aba159c2bd85e510ce168c2da885d111a248c224852b0a0105462da8aa702a2179217bce4d12fd079e11983ed15ea1ec4307879b0ace15ec2f8886711f904d60198927121624b4490857905ee079c1ae83ef063e24743a4840706d62634634891f0eae04d46328923050e16d42998ec31a890c7e1f786a1045e248406b81430af20f1419a891f08020db41b38dbf063e248c63f813517e6047c3a185af0e461c6443d8837128a0ebc00f860e86cf24ac66386510b4616d454d8923110621321aec033121624b449082f703ce249c107891d078a0c4448f8361066a1a146eb846909661c3c385865d0d9a1b7c51e8bdd1172107c41f8b2a866b1d5c1f389210af2268c3bc892311da23cc2da88b30f9222ac19a892b0a6612cc1ae4335924616d43a3865107622f5c3d6853310c63b0c2238a2717421e442258c42862310041b68cb917ba2de420f8d23198d079e2bc8927193a241411786a107de07f40968af7115a247c3ab877918ca23b447c88f30e8a21043fe882510f222ac5c98999192e185421383bd07e2079c48e836b18d23164142837d0621079e1b383f5182e0fcc0f387a5019e0e1a17bc90b124e245452783ed03d6038c495833505ee352c1c988310966257c5f989230b6a14cc1aec5e30d4e17a219ac9270d422eec5b385210c9a28e217bc90503fa24ac23482f71702247217bc927085e12cc0f7802b06721b3400a86da853f24ac0f5c2330ca21a4c5b340358ed23432019c1f719b600cc2c681eb020a06a429b85eb18f213dc25a84a7073a00d403a41eb8066163426c8cdb03ee249c48a890b125a0a7c4828ba303d60abe35083eb0472194419682070e0a32fc410803d00760bbc24380610f8e21541ae842b14a10a7e2c681f70a72019451a85eb08b20aba0f5cef71255079661a82ac80670794019812b841e2472019c1e519b6249c48a8239121624b4490891d07d61a840198905117e2e8c5458831105e24f45f6895f128a23cc4918c210c821a7c4e7855d08520cd4495865d03d6299425c4033880e1d240fb8b8117da14f44078c5307720edc097812b061e299457180830cd6113401941e599b607dc493829f1242242c49682f7120a0f145f68923023e12fc0f2892b09ba247c5dc83610eae06dc40183f10db61b7420f44dd8ed210041b6891307a9) (q (ReplayFast.packedGroup 6 0x14b420f872d11a607d41e98cb318ce0b5c4e2418d8ada035c2708378819300540198927122a0324326818d03320a444968ba30ae625ca138c19f123d06663268291125a2e8c35083eb11b637643cc835706b62f34495891f0e921da42968db306a6319a0c6c0c9122a00540198927031a0fa43ae864d052208e402185ef120a2e8c3c481dd01aa20a4418882f12a622cc3fd87b3128a0fdc6078bad1a861a14351892b0332247420389f70d9a18bc1338271123e27b46bd816509622482138c9050f1220c43fd80d503ba0fa45a6825c83331c5c5d9844f061606e41fe418d8192245400a89270eba0a445d1818d0dd237a43ac891d123e27dc1b98319055906363ae8413125503264858927002a00cc13980c9122a0fa411c85ef125a241406c86a10ae6077406a8831105e24f43fd895f128a23cc0cc852b0c261de402e805f09b206320cfc7690802343c3c8841d0836071418940c9922a08e4064892b1a8622c441980d9922a2ce4496810d08e22baa064c915047217bc1a78905167224b408684710d420fac5758829106220bc49e87eb12be25144798613084a14ac26c853f018a032406c8271123e1004296841f0e56234c0cf84f484e31d5c3bc856f04e233f229fc53f0a82247c200852d083e1d1c0e98dbb124515060218e8f1c7634942a1856f0b9e20ac6dd8a3f022e215c264453f8a4e248c3a3852d123e3a3c3ab85cb0ef114b63b484011b66107c3c881c5187d14ae45f89210a5215ac5574273802a00cc493891504e624ac59c83590a560434238896e8a5724546a188b110661d7411c81810b2e245459c8471117e2b92139c915167204342388d7b06b224143ae8239008617bc45f892116ca14a441488310b8a254c4af89230ad22f1c3a38503080a1e343c886cd07e2100451383ab075a247c042827302361aa44cf45038eba347a209c77f1452161c18d43878e92101c0b482e70f1e364c29641c78a56106c743841c812f0cfc2104015924e140c34b8015070e00cc485822f012e24b43cc8d1d115623cc7208ee114e9025e1c380151216140c3748033124e1d743bf8dc705be1b1c0e380970b3a26a44d38412812f083c48e826d03e603dc20e84230d56289c04b803919b914b63c980810ece1702281c3870a0600cc493890b12561cfc48f8531125a14b4670453187c615cc767452d870e242c493875d0efe1e04342831b12aa152436687930a57102c6698a268a0733444954015870e00cc49380150a550b9e36f8168802b2454021823907d2005434b864b1a86229c45888ab110222cc41288f311a23904485832d1bd21a74177805d123a1d24203892d0eba27dc4c286cd0b46277c68c86f904c6099c2e88d51076a247c08a81330cea140c4914015922a0fa40a1890b002a24742ac892a82d3101c3a48a831ae605a4041401584720d6408983c1002a1c5c414882f1bb2254c3d9868f089e2a440dc82e68a570e1c49381f3179224740f9841d121624541f88401170a1c5a1dcc1150771147e05a81f9188d14063a3875d069a2784513849a870f249c1488501125600cc0a188e9016a2474279805504720fa46a18359116222ac41988f30722390406280e3125a24844de875d0ba631d42988cf71506289c6e086e3070d140602a80b5069e19a4235863089ef0fac63544f383e610746208b7e89bb0d3c334846b0841131e08a8ca689730bb40c583ce811b1ef444980410b5a02342ea449b8b7e1e42235ca49172110162dd85bf063616ac04143b984c60eca1c3c78f0f261d1c78343858e8a180c39d43758e8e248a1b4c74509a216ec225851e81d303d4074800e835b06b42d48a5286cf01bc007436585222ce21aec745136d0cd636d86f2830f393c2ed8e2b121a32ea04ec6cd0db6200449540338066027460f8a27030d0a163728702813b00cc3ae8405030e289c0ff8423068e0b7c235877f1b8e1b1c33c809d0b162484205840708020fc4493891f121624ac48e892306c20a141e289050a7a318a142c75d08d61e0462787450f1a02fc2d185dd1856058448241878eba10740c387930bc21e020a2c28502890c7e48f8923122a24744908b8507190c464918915123a340c49042df8efe371c16f42e18b72178448742df8cee1b1a143c17f001a27120f8c7631b8e1b1a053c747014d06460348aa51cce06a2019c03303221e4c0c3c41d083607c418941458ed2126c3c8872d198d04d63ab88371072210c3d783cb0af604d2012c6a106c21d5c06b85790f5e1de443c88ed11f223dc42087c90ffa0f2c1e68c1d058a0b1c1618387077a1f2c0c384270f42139c11d8145004900ce01985b913c2064420d42858b7227840a041e78dbe26c20c8c033183e289a0c6c7550ea625fa0b4c12f070a0a2c1ba83b8828307dc20f413d8d2e08bc382873d108a20841e5869d026b0b1c1de40c78e8a1d94370878e816307f450d407b8c8a0a8c15383f500f5022e25a87cc8067249c0198135121624b4045822f0d420fbc0a08143018e24743a4840702d20dac4c68c690772247c13181150eae04f42f786410c9a319461e88a7116222ac2b3857b1166087c41280b10f3623fc47e8867058e0b84176836900ba1e92058c825065a19d4177886900ba06440c6885f0f4a0da40588715098a2f9a09ec36b080e1d241dc8c69050a0a1c0a98bdd184a) (ReplayFast.packedGroup 6 0x194404789051746077406a8cf90e0a20c441787f91042257c3d989450d3a39345eb8e0d159e303c38f805b174e247c4bf856304b9023e00a875d004a24540a1808f15ae101c06cc2850429023e0128927002a05ec4958651065a1a5c3ae891500f20fa411c874500661c144108b9305de0bac02e805b123e303416282c3011e20bc3d986bd160a09dc208880c80b700540bd875d00b5023e34b823907d2377441789451c1a1c7c3d986bd04d21944607832d17d620a41ac870510420bbc02e869d1726211439e813d1dba0fc41fa879111f6168c2b1854680f3249c0198015122a009403c808f05221d1449689051746036448f8769080226dc4958aed055d03661f586a105222e8c482823905421d5c47184d9105220bc49e82af10462514479892b052e3b843bc86db0ac215bc2e785cb1a760c8c53282ef05d606ac16182c7185221bc6fd838881931ccc3b38ab10b81023e00a8745011e09c2056c5c1156e241a047c91500f224b41f589270d4207cc0a180250472005401983c90eae023c0e3892b065a19443cc8787142e3c0461e89e315ba2b5c476871f0be217cc00d88650706039c2b085a5015a151a047c75707d61a840f98239008613642b5808f1b5e1de465b80d101ca23b447c88f3123a2104440882510f222ac1c18297129212fc40b868b036a231c42e8ca8811f24f44798745191615ac49587790db61d443ab818e80f300540bd875d004a0a44493891504721d14019892b0d2e0cb4328808f09b2067c48f8b8506b601e44828ba3117e14a4545870514a220c4410842708521fac4af8b9b178e2ef203cc35b028607cc03c841d080e2b5a047c76f011d01e6328832d0d2e08e41ee88e30e0a294441788d11042109c21487b3128a0bbc6fe8c0f010e1f1403c40259216245401280d90192249c019892d021a2ce4238857306b2073c4b840c987d2249c11c80150e8a00cc4968b3906b203244908211123e1da420089b71256390447c883303e20e42003c5f3000d084649085730d4208e469281f1818a058e02a8661137a174c67b89e113d503664858025124e245411c8033125a043435083eb02c603644828471105e24f4411894511e6073c77087731b1e34047278a3703e1058e0f9816313b624820b1c1f302c622b448f4163925a00cc2b58b3906b20fac49386a10472010c00a87571b5e1de406280d101ca23b44798879042224ac3cc84db0e3e17c42f980550cc2070426f87ad02c6231c43189b508923312108c015038507c638c891f10de184c139881f125625fc001801d05de0bb419382cc839f24b400a80330f3224ac0e1c6db069e34ea0c7cd0f123d016e20080c703e1009648a8b3906b206641f489270472009448280d5072220a44a98033021a11c402d89210606357c49180150eba1d140c780c70f2237042dd877d08f614bc277418f86b2010c00a83f10e220eb202dc96b106222844af87fb0fd620a44a983e904720c0c1ac80d503ba15b4294813f09622c0452d8b5503aa2f1c02d808d12f21fc43d0826f02dd023e6ff8780804b00540bd875d0e8a009448f8401031e35ac687841d129e0c4a012c025121624541ad8015019224844de808e81930fa44938239002a00cc26c89c1124626d402a86610191023e3ae874500aa023c28f8a27050a1e4454181cf0105070602a85210066136429189230193112c51d8bf8804b13cc4854015924e00cc00a80c9057600940e0892b065a083c48e826d120a0f146ba892c838324ac48581c1033224141f181dd0c961a5c2f7892d16721e6472085730eae0d8447688f911ea30ec45987fd10e6089c11d89331d0a0cbc24687a11306059c3e5419992160c6c1a689e1144e07a420e40258576032400a8033124e241449686a1004a190445388b110320664298891f0ed210040e1836d07aa24745ca8cb28333254c326822f041e24743a083c504da2c0c1fb8ddb1dce0c8c0cc891f043e1e941bc40258192242c01281c1923e051e20082f0804b0aec49680330192242c1a7831b0ae6005448281dd07de2ce43a089270d4217bc3ab877911da23e471d87fd097a009449081470ece1d9423d847d0cd212a46d882930e1d051e0648927006617bc00a8905057624b44858b39069e0c6c012892107de15cc35087570ef223e43a088ed1c7612f447b88a10f72085c0a341bf88f2167a0a3c03312160d3c18d81dd1672043433483510dbe1b645c88211007201340298c23144e020c39d8421038206fc3a389b91246317408f839b018a051a012c3ef0ae6077435087570ef223e43fe8e8511ee2284479887911da14a406b8dc51b5a04fc2b48c1d0852016c1a88a81004a1b343e883f3133d0d461a7866906a21c34513849f15661e4a1bcc361182e3642149c39511c21b3410180c50d52097210bc34f063600cc2908527124619a421b874718461cec108847708f2167c14942118422181c10b8cec8637106c21181f5144d0aee064820f0eba1dfc3428015124e24141bc82bb12560cb448e83c518910aee493803301921d741078015120a0de41fe877f0d0a1e046bd831b123a24842a483c512aa38dc36682bb12450ff6209892b123a0f1462743798eba0324019890b06ae0de4159859c86f303244ee820f069e106c5138409051e2c621abc9dd171e0e646948bfa84e70d3c0ccc4010ed2))) (q (q (ReplayFast.packedGroup 6 0x18b40a785d5088a00e424f84670cd61bfc3bf407d923a0bfc482406b80d6036403e892081b31d74069c40713aa26141428b9880fb242c238891d1ab215b43a2891512061d74482831100fa087411480d3018e1e442dd8ad308f633a43c140d386b215b42948b5503ba0fc42008a27134a247c042811707be1e7458087bb008101f61ac856d0a522d5468181dd15ca2edc41887e5113a257c0a7814903aa139c2b48bc70072023408a842510ce198422583690cda119c562847a80d724840c0890b167215b403e8471122a240c069823d14ae0d64200891f13b220a44a9806b1209034e3ae8ae5105e25146958d1a80fb24ac48286bb0e4e0c44281875d0b56101473e4079802a01640198927122a01e403e8921080624740bd892b0ca215b407182330eba2b9c4148831105e254c42087fb12be25144cc86950d0e03641ac83c10ada038c1f88401144e191448f808504ca09a41ef894b0596075c3ad407d80f2050c019892701a624842b6807c81a70054201891c80fb038c3268ae7105220c4417895312be1ecc4a28999060101e6671890a80d70fc476f8a2680b324b43ae8015005100fe00a8d2e80531ac4012ca1d0f01005603e8059065a249c3288697045e0054019806b0f3200941f785731c82191c57b8adb1a6223b447c88f31022233c25184a112be210441288ab10020bac1778e0d0d0e18545eb830700ba1c6438f86d5118a230c46588550f7e206c433884b08560b340b58ba7079a151c01f85a705560a941d183f8804b01640358033124e01f41488025002a01e4014810517a2247426c80d2825b1cc43b3876508f635e42ca84f481ff165423d40d38f321dbc1968651045e1d1448283c501a6282c40084a10d9a023c48f8bb90eae1fb45498dab0e2620dc4088bdf07fd034e3cc832d0ca21a5c11788d7119e20644548959180e08b434386151c9e15bc4bf409d88321e5c4a785551e0e069203cc059006601ac3cc892700fa0cb43288697045e00543a289210ad6301c4678a0b065e200404e84a1011e247c1f2875703261fb46d588f911e617c441288ab05d60ec416180610daa223c3e1406b81a601e401280590dd200543a28033125a1d7456580ff05be1e04107878f0f1a102c78384cb00d6112c63040ff80b21ba4019875d0b39034e06984d91bfe2dec49640d3804a01e41078921123a24b4012820f00fa016419689270ca21a5c374822f052200543a280330eba1dfc3c089051b8e0b7c171855d0a520f14363878f0f1a102c20485c10896171c62f82631c4e0a8c1ce8811018a251a014c1f301ee0e646e1839f06de0984014802f02b206a40d0854f153d01e6012807d05222b5402c86e9002a1d14019892d0eba083c16f878f0f1a102c513840901f226a40fc850f0b3a03da02cc92b124e04b4350876f01fe241403e822f002a1d1401986db011e247c5dc8757027a24840b180590ae607743bc8af711da23e447988410ffa20944558e8517260a5c5d68c910e3e034c25c87a505861eac0b383cd032e06f402f85471805016607f8905025a00543a286db011e247c4938033004a01f409e892102c61dbc5dc8105041e24741e286db0d4208bc32e8d3b031601e4191835310420bbc56380590b2a06a20c5c6db0e8a197469d83231025058e01280150db601f43a28033124e192469d8a6506a6102c56389b709521cc438388e1072a03140828203192104f63a286db011e247c3ab876f17721a8411785990a521de432e8d3b11da23e4479832314ca0d4c19f882510f222ac13a82ef05d6102c56382970852109c02c82c70f2612a40c681cb14fe1c1c24b81a6825b005409e892c81ff058c496892b124e01f401280150066334439f812d123e062c49080ff00b5062e35083ef0ae61d5c3bc88f311562eb438985ed045e18545eb8c0f11f220945c9887911da21045ff888315ee1b6c3a28999084e3b7432e8335079e18f449182c3088a148c6618c9a82c7005409ec17b1255027e33085d315060cec4f5407d827a009400a8033124e01f44958199013e242c0b18697125a24141f78e4111f223cc47b87b910f22284330818b056624820c5c1dd0ae6035c294887d14462fcc66c84e7097a127c49185a3084a112c52284c708cd027e019813d00fa24ac04f81638f3224b204fc19900fa24ac012890b027a005449a8b39125a247c04f892101fe058a04fc0331c8223dc45088f310f223b4440884106c21d5c2b98927004a005426c866113a607043a184bf17aa15dc46a8a7107e60ef203ec025121604f400a874500661b6c32f834f0e1236c43868af900da1b2c563809f0f1a180403e82bd0b8201ac62e413d804a1d7400a817b15961d14019878105be1e3c205878d1e0e01ac485835713ba0904158859c81cf07a461f408f8ed2343a02dc6db1a7614ec53283530816016c56340798db607a40fa8a651a71016e45e835c804b01e40128291122a016c496808f17462454012807900b624b40478ad7006615cc49386a107d208e400a81c712560a7c19686511c821e644908e8d11da23e44798e5718aa037c066882511561284491843318060bbc2d287190e3e062c2a3408f806615cc49386a107d200543a282070ca224ac36d8d3b14ca102c4db87510ed21de44b08c0c80b7245403c83e9004a0a444938239002a00cc0bd892b0d2e) (ReplayFast.packedGroup 6 0xa200ac04b002900a65c789ad041900560288f02800f107c1ea817314c9000e003812b0066010405080290006249c00a800700f6018c490804f00fa0f141d081dd0ae619443cc86930286031404985271ade1f943f388a912b200fc44f8235030d024e49089231abe14bc754404f800e005449380330052010403d80030142018c49083c503ba15cc32887990d26013c48f876916e6033420082f706da27c4583839b14260b5410c821d02fa1cec68e8b031a6211ec3a388ab0652228423e892311e6149c7158092819b1da406281530406033452c404f878a1e641b0804f161103361f88401144e247c04280cc80c70f140ee85730ca21e6434986e901ae14a466a82d11a22248c3f2889d119e1d1c0a4814f12ea15c408a85a300c6247c3b4840105ee1e5c36683190dee291414e84bd1a62257c5d34099820a01f61cf89951539013e136874111da23e447988f512a6206445588730949000e00a8007125611a449380330052010403d807d009e000c490841b03ba15cc495820f123a0f14234876f07e210042058a270812247c04283e70eae036433e80df0e8a1b6c04c868511321de43b388ed0f1a254c2dd81fb1245026637e80a5067202644ad81bf08b5037e1b08a95106e20ec421886d07960f3451e867102ce2e7a06cc085018a054c101836f048a0b4c06686db0dfa11ec3b384cd070903361b0875707ce0f141368a95106e20ec3fb89590f660b74773894a8007013c03d8041000e0054495820f123a01f423480290066249c22c8003083500163a3840e800709b43a083c519aa14a41f88401123e0f9c3ab8361152a1a0433980cd106e20ec26084470006088c454895910da217434f800510cd013e00a804f125503361e2826d152a1a0441b883b156a21b4638407b802a001c016890a80c715ac2948d05113a32bc1f387571612304c6a689a311f210a43fe8c1d027e16b428b80628083005464e8007922a001c01480150066249c05083ed00820f1c67d80070142035401483ed006615cc0ee8927002a010411983c7072620c43fd819502ca01ec20380d9006600a41f6892704660e4c41887fb13a215cc0ca893d11e620bc4a288290ede00543ab896305ba375c346807d08b217bc308801d019901ee00389270066005401480a100820f1c03d404187da15cc02086931ae223e441985151671036648f876913d9010608684ff00810336459804306b605ac76e886704ce082416488c30da618ba020c0d507da07742b9892b121624745318829106224f43f587fb11e638cc0ca892302ca1d1c020891f0ed2100452c8b6d1b660f543c881c506f616ec041800f11320932020c0d503ba27441f68573032a0d6402187571d0a258c0b582dd0d0a1a341a288670f5217bc3de8e3b099214a45808b55010e0102064c103001d028600a809f813e10740f48d34813f102c4fc831a809f11a418d403f92b222a46e94007809e241448a803f013e249c32880290d2608cc01987990ae60fb43bd88f31156183c38c8bd71b96298474680cd01be2a6c4678ba503d6005456b87ad0ebe216448f842b094230e42e68006813f245401f8015125611a404f86db01422b5c03d40a1880e245c4fb409f9256245401f82910066027c56b840702d20b9c04089f701921e4a04fc92b00fa0054234891500520fb40198573124e08cc1488b2900f61a1417389f70e161d9c3b284a908f501ee48e8915002a24ac234807b123e100420d407b925601f400a892700520fb4089882f0f6620a44a9823300862a8c03d826d08b101f600a89270c9a116202cc34713f20cdc0b9817906ce0682027c059122a241405081171216005406c802907da010c1ad804e800f1a4c69280cd0d263494343860f01be001a027c029002a00cc2b989270d2635c447b88a111e622ac47688b312a62ce4490807d1242356402a89bd009e074c0fc8a83144e027c33089ea813f1e642f78d1d043a0ad4131831d0c6618bc3c984450dda34ca027cd590ba604f4027407d802a3564493864b00fa027c09ec23f0fa5045e0e3892a8143241400a80a101b32d7c48f40a1805200cc49380151216071c4958d5901c61e643498891043a0d941f68c6b11e622ac43c88ed1166254c3ab8afb136a08a411e835b008615cc02781ed01421a5403e85ef0de2182a050c6490c960bea027c42107e2289c02782b50772058204dc6df0e1102562008419080207a40fa819a80b30054697831b1ab22402014c059005224b2016c24b1ab2295c2118401144e028404a809b0f0a19ec4ce4029805a1d7400a8dc70f021ac410783490066249c4cd847b193a00a4495891d124215241e286510a52034c3a2879107e2289c04280d90fc61f944a98941156a211a06cc0d70a52077470e8149124604541b440d3878a233471b8374805b0054358890b049624dc4df802d184501f63308d1480f31d1430086e10c7d016602c892d002a1d744cd405980b224b2035c5bf02fd016603c801500b200cc493891500d6248400a875d00fa034c03e817b124e240c019856d04660a444828ba312562474294865106b22b9c5db8bc116aa20c441787e51022109c4af894503aa076c6dc8bc70d0e38bc4a6407d806615b449382330522240c021875d0bde19344828ba300fa07742948bc113ee26145db84250d9a168c45a87e5113a)) (q (ReplayFast.packedGroup 6 0xdfc0a8891f00b624ac3cc819311f220cc09e892d196e0794485405b8e8a024c16986db0cba18fc0a782bb00b6082c018825e82a303b4496813d07d60dfc0a8892b03ca1e644858ad708020a4a0a8c74501260b4c0f281510a760122149c74501260b4c0be853b06ba0b2415d8c45043a26bc149844b075a036c39c8294853f07f414b4049899a1f640248a69001d0a5e3b484011a5907ee16986430fea18f2076c0930a760b2415d848103c2096c266800f01da0eb20a8c2d30cba10ec0a841e5829e024a00ac53b05920054236412d853e2d2414b4093812633ac0968093074204f41bf892d167224141488407060607940b380c703f60d720f2c3a1167208ac1f58407078e03c467582d306ba1a14199892b065a1e64618891f05920dcc3b48e75052a079446b86f70d9a0ab4520863e83cb1da4115882503c90a563b48294866710b43b389b68607024c155cceb05a60d7413984cd0ece1cec629825b057507ee15d812b0a6e2d2423d8b0f0566123c018810903ee17aa0edc21d03690546199847a8127024c3a2892d025b05f41ae82bb0446133453e815706bd044e3ae83571c69024e3b782bb012604b409e821d0f4624744828aeb105220bc0a889530f66248c0fd80c703b6242c08980f112560cb4155803902fa0d7416485371a2e1b220edc2d303d6076c33088b71bde08d458783b8825b0aec04982c9068e1202049c91d027a0d643d1874506fe0b4c48282bb043a04b4062803102ae0e3c414882f127a22043d988f301260c0c031825f1bde3904330873b125610ec036430387d6087410181eb0416242c08980f107ee24ac1218e4d1c7a1e6434c8cb50a4e13145154093843a241426c81e100c60fb41818092825b087448287a30e8a0b4c1c483eb15d624f4479812d06063904491892b0cba10ec36d842d00da16ec3c6412d8712087448287a302590e5e14e8300825b2bac414888112a60d643a282d30592104c0968923023e07ec57f89b704c624ac3218799088a35b41cb4389843a24141c483ed0606104c4914481881e0b4c13981bf1af21d94370868300f10e2612d81e11bde0e2223ec1b5040e11ea1c4c17d06ba13d4484827280931db41c440038092000a23bcccf0005116e74a800288a3114400143099556000a102c3090005040608082048883141c00142998532000a21dc43b000510fe67280028873160c0014435966e000a219ccff000510c65888002885b339c001442b96e2000a214cca3000503c60788002884f321c001442397b6000a20dc8eb0005106608085f8882731bc001441198da000a179c2f30005096e12d8002881f2184001424f849e000a202c51b0005100e533800287ff28b400143fd8d82000a12cc25900050fe6451800285370a6c00143e59686000a1f1c7a700050f765ad80028393072400143cf8912000a1e6ca8f00050f2e4c3800283c3078400140db81b6000a1dec6bf00050ee634480028763284400143ad9ac2000a1d1c6b700050e7e5078002872b1ddc00143899402000a1c2c43f00050dd64bd800286cf156c00143658d72000a1afc9f300050d7675a800286af352400143518d5a000a1a4c48b00050d1e5398002868b386400143398c2e000a17cc2f900050cde2748002866b3afc001425184a2000a123c24700050cce36b8002864f1814001431b9d3e000a18cc85b00050c4e536800281f703ec00143019ca2000a17fcea300050bee641800285e32a3400142ed9d62000a171cd8300050b7e4c8800285ab24a400142d38bf6000a167ca1500050b365fb8002859725a400142c98cb2000a15dca7b00050ad65a280028567380400142b1952e000a157c6c500050a7e55e8002853b28bc001429797e2000a149cd69000509de5e2800284eb279400142739b3e000a022c045000509c6271800284df2f940014269957e000a133cd67000509866bf800284bb262c00142579486000a12acb890005094e4168002849b144c001424b8a0a000a124c4ad000509167108002848704047014241950e000a11fca6b000508f648880028477280c00142399a4e000a11aca47000508ce3378002845f26ac00142299912000a113cb210005008e080802284472ebc0014219968e000a10bcb75000508564728002842324bc001420d9582000a104c9b30005081e357800283e3187400141eb8486000a0edc2550005075e124800283a7198c00141cf8872000a0e5c1010859071e35a8002838b1b0c00141c18882000a0dfc619000506f630d8002836b187c00141a98c42000a0d3c1010ca5066e0808654833317fc00141978bfa000a0c6c5450005062e2408002830f1acc001418184a6000a0bfc431000505f621a800282d7199c00141678ece337a0b1c4cd1541058619980028247000c4e38122829f0d7c00141458006196c4308d59057a18e4210413d922a000c3a285fb1d6a29ec32c8c870d6e0a646f7873b072a01b2095cb770005044e00185fb0cae10ec36d8ac706a62c9a081c40102890406304800281bf34dc58e406980d228ca06ccc1d0fb503360f985211292203c4918c531da21e52064c25702020e72050c585020e13c203ecbd10bae054a03dc121181501d646e81a9034a01bc0ba800e80c73144064404f9a262cd2020c083059e0f4201fc49900e900ce485890503e6276a014c90b13ba) (ReplayFast.packedGroup 6 0x1d1400a892105a61d9c2d88c150f220fc4200840b123e04ec1f381b706d2248a02dc9050092005c05e891f03ee00b4485891d078a24b400a892117da024c4918bb9158606da00bc92d00b6012400b8745002a0b4c16480c7011616840bf8497037d031e3b385b10cca39f203ac0490e8a1e343c881010bcd016e024801703fa245405c892b0e8a247429e805b1216051403a869b07d632dc49e88f3011615742c8877900da11ec3ab86e1031d022e024808b0f9a289c25380c708f501d602481fd0a7a051402d8745053e01d40978090828b16c42c085e482031b8451384af08f5005e2388905122a247402482d30592005c5a98bed106e24e428a40178592245400a88bf08e2241448e8359008624843a282d312460c4425f8525023e26242ba8aad02021114224864310ba098c4298b9d191e005c0e541418782242a091c75d0642088c3bf40f781ee048a097c59108f503a644d8110817b1d1400a82d30ed20db420080a7018102b61b880ef0805024e16481f70e8a0b4c049836f0796155c3b385b10b022a9473e4093848e071416482d304b209a41d18745001e11ec3b38c14805b02b433082d3030207c424980b9005a344c04986c881731b6c259827106722d4205bcbdd052d024e51380c680eb0b4c3708765040e01d2048c1f70bca01e60fb85b9032227e4513814080eb1a0c03c407184ca08841514067896611a40c6870e80b707dc29e80551136203c00781eb1d41012602d80490e8a1d74169877f0f02088c2a58c1505e604ba024c9150e8a016c3ae891d002a0b4c16482ed00ce02e4038890b078228945be80490dc211ea038c91500ce247c05c83df002a2484071856d123a0d6402d809100ea088c0388a25016e11c2038c2d306360da403885b3017a003a048c0151242148c29481e480930b2422584d10091019e48e891506b21d1402d875d002a248405c806712160f04049822307fa02444918243056a13445ac4093922a2474033890b0782005449080b901c6024c1668923043a2fd41dd4067802a248405c856d00b6019c18880b7120902e6012805a80eb198416a82cf043a10945b0839080e31d2c268835e80cf0b4c18d874b0b6611440b1800e80b70054490805b00ce24b403881f50172248c49587990746308c03a891f17721d5c4b38afa81730b2416982b516fa024c0eb86e1177e07c203ac745002a0b4c3b48401055a030418a82b080e30b2c495879904b232743a2801512420b4c16483a3048e07c4611868504e610941cd8767182a03140078c2711ba3422034cc370481019e02d890b002a2484496856b123a0b4c48a83c10e8a019c1158cb7067a20a449589530db6197405c82630c8a0fc44db834900d9019e496805b00e2242c48e891507820d6400a89210ad61164495879900d2038c286851d1bf2248c3a8891f0802296415a405983e61da420088dd01d2016403a806703c501a6496845912561e640a183c1002a24842b582c900d2247c3ab83e1074e28146fc8231044223cc06887ad10f221640a28923097e0a0c40b841908de072a0a2c4f90562098c1a5406983e62374074806880e3242c48e891507820054490856b120a0c44038822b067a04f60fa892a80e3005449089051216116449587991b6e04f2034c07500d2069c2cd81e104b601c4649800e80d31db40bb81e300d2068209ec91f11ba0ad202dc015124224b42b582d30522198402d8147030202b401481f1123e04f434284250eae0f9c48287790a52035c47988791b59016e00a8921125a2454021874500b6070c495815b08e22a0c0a281c10d3623b447988f5110221e4439819c834f0bec2cd419d8f3219841488015124215ac169820500aa248c25f8523102e2bbc21280c502b204545918445089218f4233884f0d9a127c45d81a70de9051602d8a830289056e48a891d02b606720f2c923040a24120adc1c312561e6402d8015124215ac1f581c1067a089458588f9043a20dc48288331506250c0628d9b00aa098c0ad8158833b016c3308015124215ac22c892b0f32067454181e4833b103c6ac8745122a198400a82d3120a22fc1888df9123e1da420083e506860e1413987d90e76003c21a82bc817f10940f840b98e8a0b4c36d8806816f02dc012c75d06ae009205bc05b15061d1400a82d30636081402a80bf02b2044405b80b906bd02fe3ae80bf08162732033c067033907ee0bf81a883eb1b6c69d827106a62b1a0f2cd59081e356c31c82bc80b71d14372805a83831a6c27b416386f60d7a0a8c20d13ba2cf41b88239001d04f6104833504f604be1d1800e815b060416a404182ee0bd40fa81e914660102049c74b05a60b2422589af05990126169864316b207ea00ac015012605f429d82c905da0c9c1a0847a802b012404989c9125a01240a880ad027a101c097874501260fac086892b123e03b407887990eae0704616849f002904be3a28332815b101c0498c550e8a0b4c1b981630ed23a94510812f015a0f4a0a8c2ab009103b66298ec680b709fc16f404980b6012409e80ed03ca24b44858bb915ae054203cc2c900f105461ae82bb0d0a08744fa893d11e605442ae8d090ef1054604981fd0a720ee404585e50e62289c2dc82850105012602d82d301261d1429c80490ed207f420080c70f220a142dc82be80b703b4496891d027a)))) (q (q (q (ReplayFast.packedGroup 6 0xb643f98e5d18ce2714052402f805e2482020c40f02d607140fd402f802205f40178b3f020a104c48d804109ea15742ca89091bfe11ec4828029123a02644918197078a09b408f805b123e2ee43ab8361075e20dc4ac80758eea1de43cc809c80b704141b6876b073a09742008a088083133c1ba402f805e02544968905122a04346a5805b0332010411580ab0152247c1fd802d00ea0b6c07f40ab83321e64495822706020a743a4806d099a0e52054cdb5127a23cc3ab83eb18621dcc04ec92b0d0a0c0203ac245021a016c020822b07d60664078890502fa00b4054809d018a11ec1c98227105e24f449587b3104621cc479869b0f320cb45058e4d196a332c43282ee80b70434031841300b608ac03a855d0b2a242423d8197013a247c1d38799072e24aa04ec3fb0ed61d2404e4075821a016c1158063082605f405484f5123e1cd42668db5072e24f449588f30f32064a02dc06302fa01d42ae8595121209cc23d81970872003c0da830100b6062410e892b123e1e641d340a987f613d413a872b013b004454480bb042502564968011005e11c44828915123a242c078826d012a080c0208cb704562054414882f064a0cac4a987b3089e0a9c01d8ae8808306640be81e1055e0bfc0da84cd121224ac342804109ea1e6448f80c501550256008826d01e205f403184131246047c2278837107624e43d98cb700ea1654484827308f6065c0da821d1b6a0a8c48f83230129022e0cb847a80eb13d439a84cd1bde0f7421c81c508f500be148810d125a11c4017816b02fa245403a808b062624aa045c36705222ce40318075008e065c2ae8345043a0cf203ac36700c610f4023c17d066e13d4267839e805f0d9c0b5840f039209a423d890900c60cda00bc37101de0e6200ac56b1bf1004600b8011083600441d1802f125a005c1b58015124233ac00e83b107de011c48f8757080e02e40768ae312562414275869b1346248a023c011002e33ac1fd8a21017a2b8a017c92d00220e8c00b836b002a248467583b1003a0fbc20381f501da2b8c495890509d61e6434d85291afa248a00ec7ff17a203bc12e4011802e0044017801d02ce088a00ec017021a0a4400e801102020b24017875d19d6005416982cd0efa06fc2bf81cf11ce314c58d8154805f245400b810d003a08ac0088015124201d4097891f170a0d6c01789c1008d01d600e8017021a00440bd892b065a24541158015052224841d082d3120a22fc5d18529005e0fa43c4856d03ba35741648831105e094401e803b0fd61fec4af88230d0a2f0c2588ba707760bac0d98b57058202ba017c025002100761fc8011803a24b401780111392005a008c015124215ac48a83eb002e043411582c9052233ac02384f9097e148c203808b03ea03b4541892b0022070434d832d11f223cc735882510f20bac566807501ea027448f4075858a0b1c20c8288808f005c4918047070500be00e82c905a6058c00b8ceb080e03b200ec92d122a005c0868291002a24844828ba3005e1d44054822b07d62a2c418893d12be23cc00e8bf31396248c342869b089604b4495401d922a02a41f58905002a248400b810d05222e8c1158a8b127a23cc41788231062257c41488810ea21ccc09e88bf008607dc0ad86e90d360cb43bc82eb05de01d40368bed0aba247c2538923003a179a054c13d002e059c036827304ed00762d182c5097e14944e7801d0249001e1fd8006805f24b409e8915002e04341488ba3002a22fc164892105a602a4629837706e604ec0e7855d0af207c40fb802f0062068c5648984815324b448a80c107d6241400a8921002e04341488ba304562a2c418895f027a22fc1648ceb05a61cec25e80a90af22fcc2728923084a33d40df84291d82129c36440a9897a24541f58905002a248400b810d05222e8c1158a8b105e208c09e88bf02b61ba434d832d05d60bbc0b3807517da247c49184d7046e2c5c16282c70152007420c415b8592005c67582d3125612cc113833908f616042a88ef4818304f448a8017021a0a445d18015117e2414164892119d60b4c0b18c530e7612f40ad83ed0af2030448f867f0a4a101c053892282b7005c67582c9027a056c203879105c201e20b1c1cf04b607c20adc02d11ba2a24139817500930124007413d922a04f40ad873102c504f64828017021a00544908eeb0f3204f20b1c905002e043400a892102c6247c6db8799090d058e00b8ceb05a62a84255827304ee11ea0adc2d3002e245400a82c9117e04341488ba3124215ac09d89050a5233ac39d84bd15de21fc419895d123e03061fd82d319d61cec16480151cba03045be82b1156e0e1209dcc5306e6073c48f81bf0d0a258a023c133008d04be3ae8ceb002a0b4c1b98a5507f60302080cceb06ee2d241af82cd09aa088a05ec0b317a102762038ceb06e61da475283d3156e0272045cceb05a61b946524075880e1da40e88cc71cba029c2dc881d1389016e1bb83ff036901260e7825b035100b61b983fb0fad005e024812300b6005c01680f7002a02f4045405b805a01243a280c6805b012400a8921123a24b4482805b012600b403a80bd8b42125c13b40938b4616d44918ba917e501d6024807503fe2f7451386e50f2501d602480750bce129c036402d80b6012400b802d1216247448283c5125a) (ReplayFast.packedGroup 6 0x3c44148b5d0bda08d2004c413018a14bc122817d08e2001c2b9816b001208e4495874702121e64059898f1d72167c02082fb07de38b448a821d190100260b58413048a001c1a78747001200142dd840b193e263a004cded0b3d001e00380f70012001c29e81f7125a24545f68145003624ac69780111392247400e864f0c4500764e4890b082e102c20e401b885e12cc0e981ef1665001e0088009000e007c490801d125a2414014891d0e820f14136801b004624ac196864f17da248c08f852504020cc4151821d005a247c5dc8361036e0ebc1fa83f30362032c4dd402d8022149408f864f04da0f143a083c906da1004663839d0b46031442681b11116221c1d78de50f7221b439081ae804700440048007125a241400d8029003a247413683c50e82007c49081f7140e247c5dc83610eae2fb463f8923023e12fc0db83af07e20fd41f98837107620f40d8841f0faa1ecc44480cb06462c8c31389ba80370044014801d123a09b41e28741003e248412c80690132247c1b08bed0036248c2ae8581023e12fc2928273075e06d443b8836803f14dc2c681050565006e0fb80790122179c22e845703e1001e008800903ee24b4482891519b60fac00d83c70456001c495869b065a193c5f68815124624740b3801f124222fc5458c8d106220bc2ba895f0f66208c4e7822d07ee0bbc0118bb500c1007e29b858d042217942f587310b72129c25a841508f5001e66d8915120a006c11583c707d6010c0fb812b0966248445f8a8b105220c4417895312be1ecc0178007123e0d6c3ab802d0aba00ac610801f07c500b600888810bd6179c29085330b4637144918c9b14a612fc08c88a509062bc4313862b172d001e0e9802d06e6016c003809508f500be00884b3122a241448e8b4f089e0fc408f8421003f248c5fe8a648037242c086801b02062fb418f401b8b1a011c1b38062802b074c0334009801203dc008800903e624b448a8043002a0fac00f84d90ad600bc01b810d019a248c11584bf007e24ac3cc864f065a1a6c0e08e5711da23e447988f511ee12842518881104a21e443988a105de0bac57786f7035a006c18387b4805f007c2b5891d005e08ac56b833d022d00ce49189b50e8e16fc50c402f802207cc00f856b123a242c0b58055005e24ac0e088ed12a623e4419805114962e4419189e1035600cc48f80650a4600440e088f30eae12fc14185f70f320fac57d88790ad6205c01088f510e61a6c56680590dee0cbc3d286d10f55019649189b5026101660088757038223d443988f310f223e441288ed11021a6c3cc856b07d6010c25f881715f60a0c1c080210bea189c31282ef162a219437d405187d60cf40288942806700445c889e108160d343b4817302f20f441cf896d057100be008890b00aa137200fc01107d6050c4de892102fa0194209802f0066265c6228ccd089a24ac078822b0e721e64196869b1cae20543bd849f123a23e42328407103200e469e401580222454021892d001207cc0a1824f003e1e2c4858921123a2b5c136856b06b2221449587990c9e016448f83e10eae28145378015060a0d2c1f983f501a20394408889d097e148c04488d917d2157c5784051818a08740ac8efb057100fe0088407016a025c0b440378e9e04cc3ca853500a239c4765401f83e6007a017c1d302fa14ec032824b0626036a00fc17d0a76019420283ad1962275c267801787fe11f2004c02f003e00744968905005224742b58037001224ac3cc803f002e247a01fc0110c9e0cb43a083c504da064c17288ed11f20fd440c8bee801300bc00f801d125a00a448e8037120a074c00b891f17720024476895300de1cdc6118299039e07c2004c75703a615ac3bc868504c2237c00480ef009207a40b881a1007e0692037c011003a24741b081d30e8200a41e2826d075e0eac08a811f07e2248c002829d04c2237c07784d3018605c4024ca650136020a00bc9bf002e097201bc0110e8224141e2826d04b201a40568099123e01243ab836112561e6404e809f1b2a0e7400781cf00de00dc1de845508c2164c4ab88ed106a248a04fc0110f3201a448f864f06c21d5c3a083c504da15ac0628b8f05a2080c04f887510fe21e44a988b3103223cc5518bdf075e1dc43d5811f15d2217c5e984470dde18d204fc5290ad636b45778c21084a12f449182af0e8e1d9c179409d84b207c40de8163084a1a146118c27018a100a04cc0ad0e6e0664064800e809306340e982570091007e008802f0132007c1d0809d125a241448a891f177204342b580dd0a520f1c54c867f14b6142c4b18829098212fc3f286910d4a353c10f893f0fc200ec600814b03b2049a04ec01f013200bc26c809d121624b44828915123e0f1c2b582a118361a143cc892b08d2074c04f40a5992a072a04fc4070e12107c36f80e6813b05ac6ac840f056e344c13e8b2501ce356a00fc011013200bc26c8471013e24b44828915123e2ee448e856b01ba14a402189191dd21d5c1508bd9071a31dc2858a5b0f321a4435288290e3e130441b88b50f3e11cc433884117be22ec464885d02da111c74c862d0c6e007c0cd4099805e037c4968905122a02641b9810d1dd61e643b482ad03a224ac4e282d701ce001a04cc56b120a13641888747033d0256397822680b70fec1b982db0ed6)) (q (ReplayFast.packedGroup 6 0x125200fc915003a03c40a1891d15ae008c495879900220d6413683ed0ae60e9400f8837116a22742278b4f0372048427d84fd1ba218cc38c877511f220cc41385d90f95008e202853b02fa074c180824d0b920a743808a271d721e4a00fc0110ae60e9441b8811113a113c5a78bd50372048400f832910921eac6c683a6803f0044136807117a62304154401d87da242c59c814f02d6093c1ac892113820eec10e88791a2a23cc1a78e411255000649680090536001c004801d124215cc29a891501c6007c4858001123a00dc52a874f026607e448f89e90e6e1ce46298519039e012c0af8031036a1a14692822b0b7609ca000c011003a248407183ed0ae613e40a1826d1cde0d2c4148953089e2d3c08a81b907e200043cc8005006624ac14e81d311be0122000c0e307da3a443ba8cc90f6e1d4c242886910aa1f7400081ca803f001c004801d1242245407183ed052205ac1278bf9167208741ac8391127a23cc7208116803b004429a81430632058420284cb12162454534801d006e1d3c0998c530b85007600883ed01e2104c06284cb0ae613e448e8ad704da0d2c1ac8e6f00ea20a43a38a848037237c513849b009100264968011003600240038573003a007c48289211216248c0ee80d717e621d443f87fd170e24741b583b107de04fc0ca805d00be05941ed891f0eae087c76e86911345007e008801d0036002424e8007120a242c4918023123a0dac014879912561d24203801f076d00a600889051216008c48e807d06d6149c0ee80f10e92101c1db801f1256390434d832d11ea23dc43988a1126232bc2d489a0803f00440e98427051601fc040801e8047004429381dd02fa15cc1e2826d023e00a43cc892b03a6008c48f8361075e20f43f588a1029a00e4140849f095212dc2ea806d144e168c3c887930e521c0418040298022047c13683c50a4e00b4014891e805b004413683c503ba03c42b987690802008c495802d1c5a23b447c88f712a622cc3dc88a112ee37941d7814d195e1b4466b402d88462c1c52c800e80470c240e98427004500a6584836118f9008e1b6876908020f4c1ea89c519650076008801b00121274003829102d606040a38019120a24844918b39123e2fcc25f836107ce1d5c43a88a5134617b434281bc803306041b380190e6e054c1cd401b925a002400385730036007448283111a9628943a48769006a1554544401d802215cc0be8905122a242c49181dd1a960fb406a8527171624743a48407003a1e6449581d3004608ac3c48ad1106200e44508281093e12a42ea806d0751008e0e9817d062611a40c682350e1e1c2446f872f09521b7c04187910b7a11ea00ec74901aa15cc1e18df90fca247c7088c848037001c0048291120a245459c892303ba2e32004c0091259004e260813f09ce017402f808d10a6072a004c0070012004c00d801d00220dac3a78407027231a4275825d184a042c005828b00fe007e1878183084100761b5816b0302013a00dc17d09960914209852f086e03cc22d8b1f0a9a167c0a9849705c609ba009c009000e006c00f8905123a242c1e280130f3224ac3a381d3004600a448f802d000a0a7446f80490b7e00743c8402d80220d841f783f1144e2a54042813480531d1c1b684010ed200d404782f707aa00142df828680270044003892101ae14a413683c50e82077427c801307de2e0c6a68837116a1f9444e8ddb1736316c0a481d5195e06ec44a8893112e217c3d28cbd07ae111c2fb830b0c6d004e00880231256193c00983cd123d004e00880d70a5215cc1f3897d15be2e0c47b871f116a004c367862e804709640e9846904660634220818b05fa073c039401f8036002427c800702d606040a38d13120a248448f801f0f3224ac513800505f2110423d401f8eae0f9c06b852903ba15cc4be8c1311de35345c188f9084a22743fe822f101604fc60e847f00ba2f840e5401b8012001c0be84cb048a104c297843701e6116c0a98c2304ba09bc24b859f0a9a1d1c39d401983020d12004c0070012006400d891507da2e8c482892116161e64203800512560a740e988df009216fc4c2801d812a01b200dcc990011006600483a1000e0914209852f018a006448a8ba31672006c6f5893d11e6101c720892b03a600142cf829d141a31ec1148056803700440038413001200643a7891517460e8459c80f10a5e091400d892b0f320d4448f837307f62d2c3b48a1f07aa38c4035401b80220fb40218413018a14bc0be81d3031a08641148235043a04242f683931052101c45983be80330044209824502fa05ac00c81090452013411d8045092e0a041a784ba8033101c27540098022001c2b98471001224541f68903120a247449081dd18ee298c1ac85291302142c580871b09861304418893d105620dc00c87fb11e6046c09f82dd032a072c043885110aa1fbc1bc816e8013004423880070ae6132c209852f018a00243a3801d00360fbc48a8905123a043c48581dd06b209b44148831127a03c45ae87fb11e6205438c89d105d21de200ec0110a5e104c26587471942111406284710ae61e6448a804307da0d445268905123a242c41b88b510220d6413680f1152a113c6e8833102361f3a00dc0110e8e104c062852f099611c448a83ed120a2474495890b14c60d6413681d3031a) (ReplayFast.packedGroup 6 0x2c40b08019089a003c49581fd1242001c2bc8923097e1a6c1f788ad123e1d5c3bc88f310f20054485832d0c9e23e440c826d002e10940e784e51846031455d8c570735005e0088003000200240fe88ad02c2006448f892301621134007892b0d36001c1f789210af21d5c3bc88f3097e0a0c2f68879002a242c136832d0c9e23e440c853d002e007c3e684650b4200e424b81db0549007e008800100060024058816100321134007892b093a07f449080070af2248c25f869b07de22b448f87570ef223cc43c801512160cb432788f510e623b4440853d093e129c25a86f90b42289c31485e50842168c1aa830f061a142408a815d088603ac2154017802200240018161003211340078001016207f429e847508f2031c2d886c9042e17a40df825d08be226a00ac53d16c62cec00b40038012000448a801f1392247400181410022002400f89210032248c25f8015000e24541f68043123a000c1ac89e7121638fc414893d0c9e09b44a988b311e6113c27e86350c661c6428e86eb1395007e0088007001224541f6800103fa05f418c8347080a242c4e4891d15ae0d6400f8939196e0e2c13981da803f004418c890b04da04ac495864f02fa20dc408844f1c7a045420880fd0fa62aa2001c011000207f429e800702d6000a00cc00103fa14f400385b50e8e179451880c70b41005e0b58af2802b0044000892b001e0064226400380aa2d8c00180e8801f000429e8007085e12cc0e98b2d179615242d040098002001c004800f124215e448280d7002a1ba4010891f07ce1d5c00b89230a4a12fc4d18ab90d36114a00bc011002a1ba40078905000214cc2da8747002e3b0c51380a70f261cbc3b2806d0dce0f3c18e890b18d2007a010c36d0802083c66380931239005e00880150dd200240078007000224842bc85330b6a1d1c7618035144e247c053879307ce1d5c39787310eca01b436685190dce0f3c0bf8115063a242c1de8c690c9e1de448e88ed04da3b6200ac011000e003c00480011242241406b892b002a12cc0e98019093a11344918c7f002e2fcc25f890b10ea21fc4a987b900461e6c47e8021123a0f140134021880e1d240b38c69053a0082013c01104da047c24883af00763132011cadf0fbe247c342840105ee095c4e28706804300440e983e304ae0cfc1454017800232ac0158016803f0f1448e401d82d6054200cc1d309660062007c0090002001c4828915124218ec1f68579003a24ac2068921122a003c49183110a4a12fc64687490cfe1a6c48f80b70ed2270a007c0110a6616d43a380351d86247c513895d12c6001405388290d0a1a6c397873100da254c218851902fe010408a82af1216113c007813712390076003891507da0024482863b1242000400a84b303a613fc087883112be2fcc49180198a6616d42db8ec30bc600ac0244017800212cc00a800703ce32ac11e8bdd038e01dc2f3827906c50026008800102fa0d1c29b8009089a005c00c801d0b1201b423d819704aa041c07984ed02a6308c12e82f3036a1d2433d867708560a3403f831700ae1e4c2ef8464803b006429b834702fa0ee457e82b301421cd439c8731099e0974083826f003a007c253847a803f119470385ea803b004433d8677043627dc3c784090519005e0088009089a000429b812b068e05f4003801d0522099c324801f0aba162448a83ed174624ac482806d08f6248c06a8197002e13b401081b5040e19dc19689f7102a2472010c011043a055c1c9821510521d244a9891d023e113a00bc0110a6e04ac1a3817d075a333439c84cf002e1a6c4b1891f080227f40474017832e005a00fc0010a6e0d1c0be800707722bf415987350e62133c08480270062154c23281b5144e129c598878e803b0044004844d0002001c00e890b0002162429b834702fa05ac129846300a6177c513879308f619dc11f401d8a6e0ee41598735099e042418d890a8013000429b84cb087e0d1c2da87471d8611ec5138b6e800324b40088001089a12740048007124600740b084331a0e248448f8757003e02d43a483870a2224ac12e879907b2309200fc0110012001c000849d089a248c00e8433123e1d5c6838161124212fc4a48a770ae624741b0801f1216008c3cc892b005217b439b8199100a38ec1be895f11da0e6c40b84e115de1de410e80210d4a1c9405240298022074c1368433123e0d843ab8161124212fc53b80290d0a30445708779084a008406788ed11f207c44a98841043e209410e87a5172612e460b82c300f60eca014c1d304c2237c01480eb009207b45a04029844e074c13081bf11be0dc4075845700921c1c36c8128804700441b08757097e15cc57d897d11b2038406788ed11e623dc2fb87ad0f4a210443c88a110b2205c0e5847f0bb6077c0c28964803f10cc48f875702c224840b58181066a08241b2826106761a1423b80bf18210076008891507da0074148801f12420eec071887f106639bc48e80230f3224ac17389f704e201b2011c3bb10f223cc1488573140a00a448f401f922a00741f6857302fa14ec078801f0e92101c011892b0f3200b41158e41065a330447c849f1032119401c804b054a314c602402d8e9214ec01681c5040e09cc03680db099a0e543e9402d880a05f40da843103c2314c4c9800e8053004420387490ed2))) (q (q (ReplayFast.packedGroup 4 0x4cc4f7831d0769004e0f68c2e801f24ac00881d30002061c02a834f19de27fa002c005000f048c0004005802200043ae800505e224140038921004a1dfc3c0820f06ae088c48e801d0a92034c485400782260002002c00107f200940038905122a248431d856d000a248c1888c21021a21fc4198788800b00440008025000e24842b689050a520fe448a83e90086077431d84f9001224ac00783a1080e043400283c70c9e08ac3c4822314b6142c56888310ec622d43f2803b0ff6247c06c8c84801f0044490856d120a14a448a83e903ba18ec238891d14c607342858359105620c444e8b0d1602046c3fd895f002500263a380010eba061c0e9801a800f0044000802507f21d740018905122a24ac0ee83e901aa001c49185270012247459c8407130a03c41e3822b0f1215545688829106220bc4f6803b007a1fac3d9891f029238f410f826b0239002629380d507d207746dd400782fa1d74265824508261d1c6e0824902ae0852001c17d0002074c3ae8187014606fc3b0808a800324b40088001000e002429e81fd0006058405888ad00320fbc490844d0af2003c495869b123e248c3ab84bf0ef223cc43c8015002e24741b580fb080e1d240b38b8118d214444a7830f08b6135c07c80830e76154c0bf806c802f004400080030012) (ReplayFast.packedGroup 2 0x13cc1f4800f1246270410e8d151a260ae44f0833b144e0a3c23b81ed001a002c0de81111756143c3c9400f802201540b580010eba1d1c2808b1308d631cc5c84009802200041fc891d000a136418c890b01e221c2001c00107f2245448e8359000a24ac00780250006002448583e91242248c56b8d86802b)) (q (ReplayFast.packedGroup 1 0x547838b7a8013000c2ac80048007004448a800107f2000c004800b12160734012400b80222454001800912421ba400083f9123a0d64002816b00aa) (ReplayFast.packedGroup 0 0x7000a0a6c00280010eba000c05a800907f2101c4fb89850026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401355 : (runProg 6 (evenMask 217) (s2401355,get4 s2401355 0) p2401355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h58 h60 h63 h92 h94 h100 h122 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u127 := (R (R (R Z4166 u60 60) u63 63) u124 124)
  have good : Claims4 f s2401355 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R u1 Z5 1),(R u1 Z5 1)⟩,Z806,(R u127 (R u96 Z1583 96) 127),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z330 71),Z3716,(R u71 Z330 71),(R u71 Z330 71)⟩,Z952,(R u37 Z1909 37),(R u101 Z2745 101)⟩,⟨⟨Z483,Z3940,Z483,Z483⟩,(R u7 Z1137 7),Z2191,Z2888⟩,⟨(R Z651 u69 69),Z1299,Z2359,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3530,(R u1 Z44 1),(R u1 Z44 1)⟩,Z866,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z368 71),Z3762,(R u71 Z368 71),(R u71 Z368 71)⟩,Z991,Z2025,Z2771⟩,⟨⟨Z509,(R (R Z4137 u60 60) u124 124),Z509,Z509⟩,Z1177,Z2223,(R u57 Z2927 57)⟩,⟨(R Z699 u94 94),Z1341,Z2380,Z3319⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3589,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z892,Z1758,Z2643⟩,⟨⟨(R u65 Z431 65),Z3818,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1024,(R u57 Z2070 57),Z2797⟩,⟨(R Z545 u67 67),(R u96 Z1219 96),(R u37 Z2278 37),(R u57 Z3014 57)⟩,⟨(R u71 Z736 71),Z1396,(R Z2430 u103 103),Z3357⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3647,(R Z269 u5 5),(R Z269 u5 5)⟩,Z913,(R u100 Z1864 100),(R u100 Z2683 100)⟩,⟨⟨Z458,Z3840,Z458,Z458⟩,(R Z1075 u69 69),(R Z2140 u58 58),(R u127 Z2843 127)⟩,⟨(R Z597 u92 92),(R u57 Z1248 57),Z2332,(R u121 Z3137 121)⟩,⟨Z776,Z1507,Z2465,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,Z833,(R u127 (R u96 Z1588 96) 127),Z2541⟩,⟨⟨(R u7 Z339 7),Z3722,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z964 u67 67),(R u37 Z1915 37),Z2755⟩,⟨⟨Z487,Z3980,Z487,Z487⟩,(R u7 Z1146 7),Z2196,(R Z2907 u128 128)⟩,⟨Z656,Z1309,Z2366,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3563,(R u65 Z64 65),(R u65 Z64 65)⟩,Z873,Z1732,Z2606⟩,⟨⟨Z387,Z3776,Z387,Z387⟩,Z995,(R u100 Z2049 100),Z2781⟩,⟨⟨Z520,(R (R Z4159 u60 60) u124 124),Z520,Z520⟩,Z1189,Z2236,(R u121 Z2936 121)⟩,⟨(R Z704 u94 94),Z1362,Z2389,Z3324⟩⟩,⟨⟨⟨Z181,Z3610,Z181,Z181⟩,Z899,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2647⟩,⟨⟨Z443,Z3824,Z443,Z443⟩,Z1034,(R Z2086 u33 33),Z2803⟩,⟨Z569,(R u96 Z1223 96),(R u101 Z2304 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨(R u71 Z745 71),Z1447,Z2445,Z3382⟩⟩,⟨⟨⟨Z287,Z3665,Z287,Z287⟩,Z922,(R u100 Z1868 100),(R u100 Z2692 100)⟩,⟨⟨Z467,Z3866,Z467,Z467⟩,Z1092,Z2145,Z2859⟩,⟨Z605,(R u57 Z1254 57),Z2340,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u96 Z787 96),Z1517,(R Z2486 u128 128),Z3436⟩⟩⟩,⟨⟨⟨⟨Z35,Z3509,Z35,Z35⟩,(R u65 Z847 65),(R u127 Z1592 127),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z343 7),Z3750,(R u7 Z343 7),(R u7 Z343 7)⟩,Z970,(R u101 Z1936 101),Z2762⟩,⟨⟨Z491,Z4015,Z491,Z491⟩,(R u71 Z1163 71),Z2205,(R u57 Z2919 57)⟩,⟨Z670,(R Z1313 u58 58),Z2370,(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3569,(R u65 Z69 65),(R u65 Z69 65)⟩,Z878,(R u100 Z1750 100),Z2617⟩,⟨⟨Z410,Z3783,Z410,Z410⟩,Z1002,Z2053,Z2788⟩,⟨Z526,Z1201,Z2253,(R u121 Z2940 121)⟩,⟨(R u7 Z714 7),Z1366,(R u127 Z2411 127),Z3333⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3632,(R u100 Z185 100),(R u100 Z185 100)⟩,Z904,(R u100 Z1846 100),Z2660⟩,⟨⟨Z450,Z3828,Z450,Z450⟩,Z1054,(R u121 Z2102 121),Z2813⟩,⟨Z573,Z1227,(R u101 Z2313 101),Z3105⟩,⟨(R u71 Z751 71),(R Z1494 u94 94),Z2452,Z3388⟩⟩,⟨⟨⟨Z293,Z3689,Z293,Z293⟩,Z932,(R u37 Z1885 37),(R u37 Z2716 37)⟩,⟨⟨Z473,Z3875,Z473,Z473⟩,Z1103,(R Z2166 u122 122),Z2865⟩,⟨Z626,(R u121 Z1271 121),Z2344,(R Z3179 u58 58)⟩,⟨(R u96 Z794 96),Z1553,(R u57 Z2493 57),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3515,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z856 65),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z364 71),Z3756,(R u71 Z364 71),(R u71 Z364 71)⟩,Z979,(R u101 Z1940 101),Z2767⟩,⟨⟨Z497,Z4034,Z497,Z497⟩,(R u71 Z1171 71),Z2219,(R u57 Z2923 57)⟩,⟨Z678,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2375,Z3278⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,Z882,(R u100 Z1754 100),Z2626⟩,⟨⟨(R u65 Z422 65),Z3792,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1020 u92 92),Z2057,Z2793⟩,⟨Z538,Z1212,Z2262,(R u121 Z2944 121)⟩,⟨(R u7 Z722 7),(R Z1390 u92 92),(R u127 Z2418 127),Z3339⟩⟩,⟨⟨⟨Z247,Z3641,Z247,Z247⟩,Z908,(R u100 Z1857 100),(R u100 Z2676 100)⟩,⟨⟨Z454,Z3833,Z454,Z454⟩,Z1064,Z2117,(R u127 Z2834 127)⟩,⟨(R Z593 u92 92),(R u57 Z1239 57),(R u101 Z2322 101),(R u57 Z3123 57)⟩,⟨Z765,(R Z1498 u94 94),Z2459,Z3412⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3710,(R u7 Z305 7),(R u7 Z305 7)⟩,Z945,(R u101 Z1901 101),(R u101 Z2732 101)⟩,⟨⟨Z479,Z3879,Z479,Z479⟩,(R Z1124 u94 94),Z2170,Z2882⟩,⟨Z637,(R u121 Z1279 121),Z2348,(R Z3183 u58 58)⟩,⟨(R u96 Z801 96),(R (R Z1578 u32 32) u63 63),(R Z2511 u33 33),Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3477,(R u1 Z6 1),(R u1 Z6 1)⟩,Z811,(R u96 Z1584 96),(R u121 Z2529 121)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3718,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z956,(R u37 Z1910 37),Z2748⟩,⟨⟨Z484,Z3951,Z484,Z484⟩,(R u7 Z1139 7),Z2193,Z2889⟩,⟨Z652,Z1300,Z2361,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R u1 Z45 1),(R u1 Z45 1)⟩,Z868,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z2594⟩,⟨⟨(R u71 Z369 71),Z3763,(R u71 Z369 71),(R u71 Z369 71)⟩,Z992,Z2031,Z2772⟩,⟨⟨Z512,(R (R Z4144 u60 60) u124 124),Z512,Z512⟩,Z1182,Z2224,(R u57 Z2928 57)⟩,⟨Z700,Z1346,Z2382,Z3321⟩⟩,⟨⟨⟨Z178,Z3591,Z178,Z178⟩,Z894,(R Z1763 u97 97),Z2644⟩,⟨⟨Z436,Z3820,Z436,Z436⟩,Z1025,(R u57 Z2074 57),Z2798⟩,⟨Z546,Z1220,(R u37 Z2281 37),(R u57 Z3015 57)⟩,⟨(R u71 Z739 71),Z1397,Z2435,Z3372⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3651,(R Z270 u5 5),(R Z270 u5 5)⟩,Z917,(R u100 Z1865 100),(R u100 Z2685 100)⟩,⟨⟨Z459,Z3841,Z459,Z459⟩,Z1076,(R Z2141 u58 58),(R u127 Z2847 127)⟩,⟨(R Z598 u92 92),(R u57 Z1250 57),Z2333,(R u121 Z3138 121)⟩,⟨(R Z779 u32 32),Z1508,(R Z2482 u128 128),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z840 65),(R u127 (R u96 Z1589 96) 127),Z2560⟩,⟨⟨(R u7 Z340 7),Z3724,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z966 u67 67),(R u101 Z1932 101),Z2757⟩,⟨⟨Z488,(R (R Z3996 u60 60) u124 124),Z488,Z488⟩,(R u7 Z1149 7),Z2200,(R Z2909 u128 128)⟩,⟨Z657,(R Z1310 u58 58),Z2367,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R u65 Z65 65),(R u65 Z65 65)⟩,Z875,(R (R Z1734 u33 33) u36 36),Z2610⟩,⟨⟨(R u1 Z389 1),Z3778,(R u1 Z389 1),(R u1 Z389 1)⟩,Z996,(R u100 Z2050 100),Z2783⟩,⟨⟨Z522,(R (R Z4162 u60 60) u124 124),Z522,Z522⟩,Z1194,(R (R Z2249 u36 36) u60 60),(R u121 Z2937 121)⟩,⟨Z705,Z1363,(R (R Z2406 u39 39) u63 63),Z3325⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3612,(R u100 Z182 100),(R u100 Z182 100)⟩,Z901,(R u100 Z1799 100),Z2648⟩,⟨⟨Z444,Z3825,Z444,Z444⟩,(R Z1046 u5 5),(R u121 Z2093 121),Z2804⟩,⟨Z570,Z1224,(R u101 Z2307 101),(R u121 Z3039 121)⟩,⟨(R u71 Z746 71),Z1469,Z2447,Z3384⟩⟩,⟨⟨⟨Z288,Z3666,Z288,Z288⟩,Z924,(R u100 Z1869 100),(R Z2695 u124 124)⟩,⟨⟨Z469,Z3868,Z469,Z469⟩,Z1098,Z2147,Z2861⟩,⟨Z609,(R u121 Z1265 121),Z2341,(R u121 Z3149 121)⟩,⟨Z788,Z1518,(R Z2487 u128 128),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3510,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z849 65),(R u127 Z1594 127),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z344 7),Z3752,(R u7 Z344 7),(R u7 Z344 7)⟩,Z973,(R u101 Z1937 101),Z2764⟩,⟨⟨Z492,Z4025,Z492,Z492⟩,(R u71 Z1165 71),Z2214,(R u57 Z2920 57)⟩,⟨Z671,(R Z1314 u58 58),Z2372,(R (R u127 Z3261 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,(R u65 Z70 65),(R u65 Z70 65)⟩,Z879,(R u100 Z1751 100),Z2618⟩,⟨⟨(R u65 Z415 65),Z3784,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1003,(R u100 Z2054 100),Z2790⟩,⟨Z529,(R Z1206 u32 32),(R u100 Z2254 100),(R u121 Z2941 121)⟩,⟨(R u7 Z716 7),Z1367,Z2412,Z3335⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3633,(R u100 Z186 100),(R u100 Z186 100)⟩,Z905,(R u100 Z1849 100),(R (R Z2671 u36 36) u60 60)⟩,⟨⟨Z451,Z3829,Z451,Z451⟩,Z1056,(R u121 Z2106 121),(R (R Z2830 u39 39) u63 63)⟩,⟨Z574,(R u96 Z1228 96),(R u101 Z2316 101),(R u57 Z3110 57)⟩,⟨Z758,(R Z1495 u94 94),Z2456,Z3390⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3703,(R Z295 u69 69),(R Z295 u69 69)⟩,Z935,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2719 37)⟩,⟨⟨Z476,Z3876,Z476,Z476⟩,Z1109,(R Z2167 u122 122),Z2871⟩,⟨Z628,(R u121 Z1274 121),Z2345,(R Z3180 u58 58)⟩,⟨(R u96 Z796 96),Z1564,(R u57 Z2497 57),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3519,(R u1 Z40 1),(R u1 Z40 1)⟩,Z859,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z365 71),Z3758,(R u71 Z365 71),(R u71 Z365 71)⟩,Z980,(R u101 Z1941 101),Z2768⟩,⟨⟨Z499,Z4042,Z499,Z499⟩,(R u71 Z1172 71),Z2220,(R u57 Z2924 57)⟩,⟨Z679,(R (R Z1338 u92 92) u122 122),Z2376,(R (R (R Z3289 u32 32) u60 60) u63 63)⟩⟩,⟨⟨⟨Z155,Z3577,Z155,Z155⟩,Z883,Z1755,Z2639⟩,⟨⟨(R u65 Z424 65),Z3793,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1021 u92 92),(R Z2061 u103 103),Z2794⟩,⟨(R Z540 u67 67),(R u96 Z1213 96),(R u100 Z2264 100),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u7 Z723 7),(R Z1391 u92 92),(R u127 Z2420 127),Z3351⟩⟩,⟨⟨⟨Z261,Z3642,Z261,Z261⟩,Z909,(R u100 Z1858 100),Z2677⟩,⟨⟨Z455,Z3835,Z455,Z455⟩,Z1067,Z2126,(R u127 Z2837 127)⟩,⟨Z594,(R u57 Z1242 57),Z2325,(R u57 Z3124 57)⟩,⟨Z769,Z1499,Z2461,Z3424⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3712,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z947,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2736 101)⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,(R Z1126 u94 94),Z2177,Z2883⟩,⟨Z638,(R u121 Z1280 121),Z2349,(R Z3184 u58 58)⟩,⟨Z802,(R u96 Z1580 96),(R u121 Z2516 121),Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3483,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z814 1),(R u96 Z1585 96),(R u121 Z2532 121)⟩,⟨⟨Z334,Z3719,Z334,Z334⟩,Z958,(R u37 Z1911 37),Z2753⟩,⟨⟨Z485,(R (R Z3957 u60 60) u124 124),Z485,Z485⟩,(R u7 Z1141 7),Z2194,Z2898⟩,⟨Z653,Z1302,Z2362,(R u127 Z3251 127)⟩⟩,⟨⟨⟨Z61,Z3534,Z61,Z61⟩,Z869,Z1712,Z2595⟩,⟨⟨(R u71 Z370 71),Z3774,(R u71 Z370 71),(R u71 Z370 71)⟩,Z993,(R (R Z2033 u36 36) u39 39),Z2773⟩,⟨⟨(R Z515 u3 3),(R (R Z4150 u60 60) u124 124),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1183,Z2227,(R (R u57 Z2929 57) u58 58)⟩,⟨(R Z701 u94 94),Z1348,Z2383,Z3322⟩⟩,⟨⟨⟨Z179,Z3593,Z179,Z179⟩,Z895,Z1765,Z2645⟩,⟨⟨Z440,Z3821,Z440,Z440⟩,Z1028,(R u57 Z2076 57),Z2799⟩,⟨Z564,Z1221,(R u37 Z2291 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u71 Z740 71),Z1402,Z2439,Z3373⟩⟩,⟨⟨⟨Z284,Z3661,Z284,Z284⟩,Z919,(R u100 Z1866 100),Z2686⟩,⟨⟨Z460,Z3854,Z460,Z460⟩,Z1080,(R Z2142 u58 58),(R u127 Z2850 127)⟩,⟨Z599,(R u57 Z1251 57),Z2335,(R u127 (R u121 Z3142 121) 127)⟩,⟨(R Z782 u32 32),Z1509,(R Z2484 u128 128),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z843 65),Z1590,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z341 7),Z3726,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z968 u67 67),(R u101 Z1933 101),Z2758⟩,⟨⟨Z489,Z3999,Z489,Z489⟩,(R u71 Z1158 71),Z2201,(R Z2910 u128 128)⟩,⟨Z661,(R Z1311 u58 58),Z2368,(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R u65 Z66 65),(R u65 Z66 65)⟩,Z876,(R (R Z1735 u33 33) u36 36),Z2615⟩,⟨⟨(R u1 Z392 1),Z3780,(R u1 Z392 1),(R u1 Z392 1)⟩,Z997,Z2051,Z2784⟩,⟨⟨Z523,(R (R Z4165 u60 60) u124 124),Z523,Z523⟩,Z1195,Z2250,(R u121 Z2938 121)⟩,⟨(R u7 Z710 7),Z1364,(R (R Z2408 u39 39) u63 63),Z3327⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3613,(R u100 Z183 100),(R u100 Z183 100)⟩,Z902,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2651⟩,⟨⟨Z446,Z3826,Z446,Z446⟩,(R Z1049 u5 5),(R u121 Z2096 121),Z2806⟩,⟨Z571,(R u96 Z1225 96),(R u101 Z2310 101),(R u121 Z3040 121)⟩,⟨(R u71 Z748 71),Z1470,Z2450,Z3385⟩⟩,⟨⟨⟨Z289,Z3668,Z289,Z289⟩,Z926,(R u100 Z1870 100),Z2700⟩,⟨⟨Z470,Z3873,Z470,Z470⟩,Z1101,Z2150,Z2862⟩,⟨(R Z621 u5 5),(R u121 Z1268 121),Z2342,(R u121 Z3150 121)⟩,⟨(R u96 Z790 96),Z1519,Z2488,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3512,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z851 65),(R u127 Z1597 127),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z362 71),Z3753,(R u71 Z362 71),(R u71 Z362 71)⟩,Z974,(R u101 Z1938 101),Z2765⟩,⟨⟨Z493,(R (R Z4031 u60 60) u124 124),Z493,Z493⟩,(R u71 Z1167 71),Z2217,(R u57 Z2921 57)⟩,⟨Z675,Z1322,Z2373,(R (R u127 Z3262 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R u65 Z71 65),(R u65 Z71 65)⟩,Z880,(R u100 Z1752 100),Z2619⟩,⟨⟨(R u65 Z418 65),Z3786,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1017 u92 92),(R u100 Z2055 100),Z2791⟩,⟨Z531,Z1209,(R u100 Z2258 100),(R u121 Z2942 121)⟩,⟨(R u7 Z719 7),(R Z1388 u92 92),(R u127 Z2414 127),Z3336⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3635,(R u100 Z187 100),(R u100 Z187 100)⟩,Z906,(R u100 Z1854 100),(R (R Z2673 u36 36) u60 60)⟩,⟨⟨Z452,Z3830,Z452,Z452⟩,Z1058,(R u121 Z2109 121),(R (R Z2832 u39 39) u63 63)⟩,⟨Z577,Z1231,(R u101 Z2317 101),(R u57 Z3111 57)⟩,⟨Z759,(R Z1496 u94 94),Z2457,Z3401⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3707,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z940 u3 3),(R u101 Z1891 101),Z2722⟩,⟨⟨Z477,Z3877,Z477,Z477⟩,Z1112,(R Z2168 u122 122),Z2880⟩,⟨Z631,(R u121 Z1276 121),Z2346,(R Z3181 u58 58)⟩,⟨(R u96 Z798 96),Z1565,(R u57 Z2499 57),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,Z864,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z366 71),Z3759,(R u71 Z366 71),(R u71 Z366 71)⟩,Z982,Z1957,Z2769⟩,⟨⟨Z500,(R (R Z4047 u60 60) u124 124),Z500,Z500⟩,(R u71 Z1174 71),Z2221,(R u57 Z2925 57)⟩,⟨Z680,(R (R Z1339 u94 94) u122 122),Z2377,Z3317⟩⟩,⟨⟨⟨Z158,Z3578,Z158,Z158⟩,Z884,Z1756,Z2641⟩,⟨⟨(R u65 Z427 65),Z3801,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1022 u92 92),Z2064,Z2795⟩,⟨(R Z541 u67 67),Z1215,(R u100 Z2267 100),Z2999⟩,⟨(R u7 Z725 7),(R Z1392 u92 92),(R u127 Z2424 127),Z3352⟩⟩,⟨⟨⟨Z264,Z3644,Z264,Z264⟩,Z910,(R u100 Z1861 100),(R u100 Z2679 100)⟩,⟨⟨Z456,Z3837,Z456,Z456⟩,(R Z1072 u69 69),Z2135,Z2839⟩,⟨(R Z595 u92 92),(R u57 Z1244 57),Z2329,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z771,Z1505,Z2462,Z3425⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3713,(R u71 Z320 71),(R u71 Z320 71)⟩,Z948,Z1905,(R u101 Z2740 101)⟩,⟨⟨Z481,Z3888,Z481,Z481⟩,(R Z1128 u94 94),Z2179,Z2885⟩,⟨Z644,Z1282,Z2356,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u96 Z803 96),(R u96 Z1581 96),(R u121 Z2519 121),Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3498,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z830 1),(R u127 (R u96 Z1586 96) 127),(R Z2537 u97 97)⟩,⟨⟨(R u7 Z335 7),Z3721,(R u7 Z335 7),(R u7 Z335 7)⟩,Z961,(R u37 Z1914 37),Z2754⟩,⟨⟨Z486,(R (R Z3977 u60 60) u124 124),Z486,Z486⟩,(R u7 Z1145 7),Z2195,(R Z2906 u128 128)⟩,⟨Z654,Z1305,Z2365,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,(R u65 Z63 65),(R u65 Z63 65)⟩,Z871,Z1729,Z2597⟩,⟨⟨Z386,Z3775,Z386,Z386⟩,Z994,(R u100 Z2048 100),Z2780⟩,⟨⟨(R Z519 u3 3),(R (R Z4155 u60 60) u124 124),(R Z519 u3 3),(R Z519 u3 3)⟩,Z1186,Z2230,(R u121 Z2935 121)⟩,⟨(R Z702 u94 94),Z1352,Z2386,Z3323⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3608,(R u100 Z180 100),(R u100 Z180 100)⟩,Z897,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2646⟩,⟨⟨Z441,Z3823,Z441,Z441⟩,Z1032,(R u57 Z2080 57),Z2802⟩,⟨Z568,(R u96 Z1222 96),Z2299,(R u127 (R u121 Z3037 121) 127)⟩,⟨(R u71 Z742 71),Z1408,Z2444,Z3375⟩⟩,⟨⟨⟨Z285,Z3663,Z285,Z285⟩,Z921,(R u100 Z1867 100),(R u100 Z2689 100)⟩,⟨⟨Z462,Z3861,Z462,Z462⟩,Z1083,(R Z2143 u58 58),(R Z2855 u103 103)⟩,⟨Z602,(R u57 Z1253 57),Z2339,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R Z783 u32 32),Z1510,(R Z2485 u128 128),Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3508,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u65 Z845 65),Z1591,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z342 7),Z3733,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z969 u67 67),(R u101 Z1934 101),Z2760⟩,⟨⟨Z490,(R (R Z4014 u60 60) u124 124),Z490,Z490⟩,(R u71 Z1161 71),Z2203,(R Z2911 u128 128)⟩,⟨Z664,(R Z1312 u58 58),Z2369,(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R u65 Z67 65),(R u65 Z67 65)⟩,Z877,(R u100 Z1749 100),Z2616⟩,⟨⟨(R u1 Z398 1),Z3782,(R u1 Z398 1),(R u1 Z398 1)⟩,Z999,Z2052,Z2786⟩,⟨Z525,Z1198,(R u100 Z2251 100),(R u121 Z2939 121)⟩,⟨(R u7 Z713 7),Z1365,Z2409,Z3328⟩⟩,⟨⟨⟨Z184,Z3620,Z184,Z184⟩,Z903,(R u100 Z1845 100),Z2654⟩,⟨⟨Z447,Z3827,Z447,Z447⟩,Z1051,(R u121 Z2100 121),Z2807⟩,⟨Z572,(R u96 Z1226 96),(R u101 Z2311 101),(R u121 Z3041 121)⟩,⟨(R u71 Z749 71),Z1472,Z2451,Z3386⟩⟩,⟨⟨⟨Z290,Z3670,Z290,Z290⟩,Z928,(R u37 Z1876 37),(R u37 Z2710 37)⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,Z1102,(R Z2164 u122 122),Z2863⟩,⟨(R Z625 u5 5),(R u121 Z1270 121),Z2343,Z3158⟩,⟨Z791,Z1520,(R u57 Z2490 57),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3514,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z853 65),(R u127 Z1598 127),Z2574⟩,⟨⟨(R u71 Z363 71),Z3754,(R u71 Z363 71),(R u71 Z363 71)⟩,Z977,(R u101 Z1939 101),Z2766⟩,⟨⟨Z496,Z4032,Z496,Z496⟩,(R u71 Z1169 71),Z2218,(R u57 Z2922 57)⟩,⟨Z676,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2374,(R u127 Z3263 127)⟩⟩,⟨⟨⟨Z87,Z3574,Z87,Z87⟩,Z881,(R u100 Z1753 100),Z2620⟩,⟨⟨(R u65 Z421 65),Z3789,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1018 u92 92),(R u100 Z2056 100),Z2792⟩,⟨Z535,(R u96 Z1210 96),(R u100 Z2260 100),(R u121 Z2943 121)⟩,⟨(R u7 Z720 7),(R Z1389 u92 92),Z2415,Z3337⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3637,(R Z188 u67 67),(R Z188 u67 67)⟩,Z907,(R u100 Z1855 100),Z2674⟩,⟨⟨Z453,Z3832,Z453,Z453⟩,Z1060,(R Z2112 u97 97),Z2833⟩,⟨Z583,Z1235,(R u101 Z2320 101),(R u57 Z3112 57)⟩,⟨Z762,(R Z1497 u94 94),Z2458,Z3410⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3708,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z943 u3 3),(R u101 Z1892 101),(R u101 Z2729 101)⟩,⟨⟨Z478,Z3878,Z478,Z478⟩,(R Z1123 u94 94),(R Z2169 u122 122),Z2881⟩,⟨Z635,(R u121 Z1277 121),Z2347,Z3182⟩,⟨(R u96 Z800 96),(R (R Z1577 u32 32) u63 63),(R u57 Z2503 57),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3525,(R u1 Z43 1),(R u1 Z43 1)⟩,Z865,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z367 71),Z3760,(R u71 Z367 71),(R u71 Z367 71)⟩,Z986,Z2011,Z2770⟩,⟨⟨Z503,(R (R Z4062 u60 60) u124 124),Z503,Z503⟩,(R u71 Z1175 71),Z2222,(R u57 Z2926 57)⟩,⟨Z682,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2379,Z3318⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3579,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z891,Z1757,Z2642⟩,⟨⟨(R u65 Z428 65),Z3805,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1023,(R u57 Z2067 57),Z2796⟩,⟨(R Z544 u67 67),(R u96 Z1217 96),Z2276,(R u57 Z3013 57)⟩,⟨(R u71 Z733 71),Z1393,(R u127 Z2427 127),Z3353⟩⟩,⟨⟨⟨Z267,Z3645,Z267,Z267⟩,Z911,(R u100 Z1863 100),Z2680⟩,⟨⟨Z457,Z3839,Z457,Z457⟩,(R Z1074 u69 69),(R Z2138 u58 58),(R u127 Z2841 127)⟩,⟨(R Z596 u92 92),(R u57 Z1245 57),Z2330,(R u121 Z3136 121)⟩,⟨Z773,Z1506,Z2463,Z3427⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3715,(R u71 Z321 71),(R u71 Z321 71)⟩,Z950,(R u37 Z1906 37),(R u101 Z2742 101)⟩,⟨⟨Z482,Z3889,Z482,Z482⟩,(R u7 Z1135 7),Z2183,Z2886⟩,⟨(R Z647 u69 69),Z1288,Z2358,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨(R u96 Z804 96),(R u96 Z1582 96),(R u121 Z2523 121),Z3469⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401355 ok2401355)
