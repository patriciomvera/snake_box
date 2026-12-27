import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 98967321215016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 6107586579) (lf 17114587327)) (node (node (lf 46730922074131) (lf 105565599039546) (lf 46730922074131) (lf 46730922074131)) (lf 3557072917) (lf 139103322218653) (lf 3244321)) (node (node (lf 990879889489084564) (lf 17047347326) (lf 990879889489084564) (lf 990879889489084564)) (lf 4362510381) (lf 1071984270166769830) (lf 3244383)) (node (lf 55528088969221) (lf 125908377247941) (lf 9298240007368016167116) (lf 12886007872))) (node (node (node (lf 1630343) (lf 139649252048936) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 103367511432038389123694614) (lf 16980385985)) (node (node (lf 17044108140563) (lf 12885549120) (lf 17044108140563) (lf 17044108140563)) (lf 101717107859607) (lf 123710025195735) (lf 3391797)) (node (node (lf 14966579351) (lf 125359358771296) (lf 14966579351) (lf 14966579351)) (lf 69823350956079) (lf 136904835915945) (lf 3539303)) (node (lf 1368103) (lf 128106595147973) (lf 1974385) (lf 15436144742))) (node (node (node (lf 95118293082253) (lf 139649520484396) (lf 95118293082253) (lf 95118293082253)) (lf 62125695672361) (lf 1794139) (lf 3326211)) (node (node (lf 18143619768329) (lf 15435874371) (lf 18143619768329) (lf 18143619768329)) (lf 136901614297257) (lf 15101321425) (lf 3277119)) (node (node (lf 123705863954589) (lf 138554572243056) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117047) (lf 15906726059) (lf 3449251)) (node (lf 6715398561535624495238) (lf 128657491869900) (lf 1666398940255895602) (lf 109961363914776))) (node (node (node (lf 3288473609) (lf 139650057355316) (lf 3288473609) (lf 3288473609)) (lf 132504104607917) (lf 68725987057693) (lf 3457297)) (node (node (lf 10404368998033204142098) (lf 14228774996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124557991190806554) (lf 1603340847750348836) (lf 3195211)) (node (lf 11208532131) (lf 12953575585) (lf 110016824868412175078228012) (lf 3539327)) (node (lf 8560118009301034123428) (lf 909391) (lf 2072701) (lf 102265050841116)))) (node (node (node (node (lf 2483101701) (lf 11274838056) (lf 2483101701) (lf 2483101701)) (lf 97318390292621) (lf 51132995624981) (lf 17114833121)) (node (node (lf 46730922074117) (lf 13893058618) (lf 46730922074117) (lf 46730922074117)) (lf 12349513892) (lf 139103053652125) (lf 3309863)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (lf 8389140525) (lf 57731273498665) (lf 3408225)) (node (lf 95119098552483) (lf 56630687899719) (lf 62129856929895) (lf 1695751))) (node (node (node (lf 22541666230281) (lf 105564659515436) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 14430027926) (lf 16175079617)) (node (node (lf 47832446984211) (lf 123158187999296) (lf 47832446984211) (lf 47832446984211)) (lf 104465954168982) (lf 9371954918371161129118) (lf 3359031)) (node (node (lf 53328528793625) (lf 138553498501216) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705591) (lf 136904835899561) (lf 3285391)) (node (lf 56628003282983) (lf 936859236700815496) (lf 62129722499121) (lf 2031751))) (node (node (node (lf 9961593105864873607174) (lf 12080144436) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446953) (lf 14967087323) (lf 3482023)) (node (node (lf 10330320810210796666888) (lf 13422420040) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136902151184565) (lf 1925349) (lf 3440961)) (node (node (lf 106113677893785) (lf 139654889193596) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866543) (lf 1941613) (lf 3391869)) (node (lf 26940786663461) (lf 7315497029) (lf 7986798679) (lf 117657945423896))) (node (node (node (lf 10805715085) (lf 109963377180726) (lf 10805715085) (lf 10805715085)) (lf 8855301943827497320592) (lf 105181121531399715726917660) (lf 3490067)) (node (node (lf 120409073901723) (lf 15034081376) (lf 120409073901723) (lf 120409073901723)) (lf 104466155389082) (lf 128108474179749) (lf 3178833)) (node (lf 1368227) (lf 581699) (lf 130307900350637) (lf 10470088732)) (node (lf 8560118009301034107016) (lf 1958095) (lf 16980484317) (lf 10469629980)))) (node (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (lf 1062946280693907620) (lf 12544200348022960848916) (lf 17114800321)) (node (node (lf 117108525703317) (lf 125356808634426) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 53332690034775) (lf 3424553)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 8389042205) (lf 62129454227529) (lf 3391845)) (node (lf 125905692565667) (lf 1035941177416278150) (lf 62129856897071) (lf 14228185172))) (node (node (node (lf 92919001391241) (lf 116559775957036) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 5839167513) (lf 1144052859925168320)) (node (node (lf 118208171548823) (lf 16644571200) (lf 118208171548823) (lf 118208171548823)) (lf 106115288719541) (lf 6510338129) (lf 3506487)) (node (node (lf 53328528777241) (lf 16644866148) (lf 53328528777241) (lf 53328528777241)) (lf 69823216672799) (lf 136904835670185) (lf 3441009)) (node (lf 88859811120685952352403462) (lf 745549) (lf 13577312605488242360368) (lf 85772107743256))) (node (node (node (lf 1695889) (lf 116560312827956) (lf 1695889) (lf 1695889)) (lf 97318524526761) (lf 1810525) (lf 3326217)) (node (node (lf 101715094462601) (lf 123158724870216) (lf 101715094462601) (lf 101715094462601)) (lf 106115288604825) (lf 1925283) (lf 3547567)) (node (lf 123708011454621) (lf 9371810785588751483038) (lf 68726792478821) (lf 3506557)) (node (lf 10920940888539839889416) (lf 15906480325) (lf 16712007864) (lf 131951596797976))) (node (node (node (lf 14026940553) (lf 117659958689846) (lf 14026940553) (lf 14026940553)) (lf 3557187619) (lf 139103053766869) (lf 3375385)) (node (node (lf 1286173) (lf 15436734566) (lf 1286173) (lf 1286173)) (lf 4362559533) (lf 13208400242012188368966) (lf 3375445)) (node (lf 29139809902627) (lf 55531042054213) (lf 132507057823917) (lf 11543830572)) (node (lf 96218878664867) (lf 62128917192777) (lf 69827243663423) (lf 123155772080156)))) (node (node (node (node (lf 581639) (lf 126455112319016) (lf 581639) (lf 581639)) (lf 1062946280693858444) (lf 14295793812) (lf 16980582625)) (node (node (lf 116558702772373) (lf 138550948364346) (lf 116558702772373) (lf 116558702772373)) (lf 11437512784544503578646) (lf 69825498701855) (lf 3309867)) (node (node (lf 10671579287) (lf 131955757547606) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 136904835916005) (lf 3359079)) (node (lf 125906229469349) (lf 44535120437257) (lf 110621361578709332567638062) (lf 15033491552))) (node (node (node (lf 900812294115631238) (lf 126455380754476) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695688745) (lf 6510256201) (lf 3195139)) (node (node (lf 963857191877664902) (lf 1695811) (lf 963857191877664902) (lf 963857191877664902)) (lf 106115288719529) (lf 53332555735073) (lf 3522875)) (node (node (lf 53330676293657) (lf 16644882534) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 1925227) (lf 3359091)) (node (lf 127005875314855) (lf 1925325) (lf 974899) (lf 100065759117336))) (node (node (node (lf 1695903) (lf 126455917625396) (lf 1695903) (lf 1695903)) (lf 106114751766697) (lf 68725987057749) (lf 3244303)) (node (node (lf 828750302635278472) (lf 16644636744) (lf 828750302635278472) (lf 828750302635278472)) (lf 7084382990303170461848) (lf 1603340847951945796) (lf 3227975)) (node (lf 8265006124671624773776) (lf 4362592289) (lf 68727060930637) (lf 3408255)) (node (lf 128104447402149) (lf 15906480269) (lf 8389615675) (lf 92369446043676))) (node (node (node (lf 1812127763) (lf 131953610063926) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 139103322218709) (lf 3391773)) (node (node (lf 86322065875085) (lf 2031823) (lf 86322065875085) (lf 86322065875085)) (lf 3959857181) (lf 15638257863) (lf 3473755)) (node (lf 24741763391493) (lf 97926090784102505085681668) (lf 139104127590605) (lf 12214919222)) (node (lf 129205167038635) (lf 8855446076609906966672) (lf 14093884496544902398014) (lf 16644276252))))) (node (node (node (node (node (lf 1335431) (lf 100066832859176) (lf 1335431) (lf 1335431)) (lf 26941055131685) (lf 1744981) (lf 140203706269886)) (node (node (lf 29139004497941) (lf 12482797626) (lf 29139004497941) (lf 29139004497941)) (lf 1387137825643986964) (lf 139103053717709) (lf 3326241)) (node (node (lf 990879889489084556) (lf 117661971955796) (lf 990879889489084556) (lf 990879889489084556)) (lf 4362510365) (lf 1908841) (lf 3277151)) (node (lf 55528894341157) (lf 125358017413317) (lf 8855504637150434525356) (lf 1105987))) (node (node (node (lf 1122313) (lf 98967589650476) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 14899929286) (lf 16712081633)) (node (node (lf 30238247673875) (lf 13893107776) (lf 30238247673875) (lf 30238247673875)) (lf 105015642742935) (lf 123710025195679) (lf 3424565)) (node (node (lf 14966841503) (lf 126458870415456) (lf 14966841503) (lf 14966841503)) (lf 69823350956063) (lf 128108608430249) (lf 3359083)) (node (lf 30239321546787) (lf 128106595147913) (lf 62129856946225) (lf 16107044871))) (node (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446957) (lf 6376104027) (lf 3350935)) (node (node (lf 2214797335) (lf 16107044931) (lf 2214797335) (lf 2214797335)) (lf 136901614297241) (lf 15101321377) (lf 3350935)) (node (node (lf 106113677910169) (lf 139654083887216) (lf 106113677910169) (lf 106113677910169)) (lf 105015911309487) (lf 1958123) (lf 3187075)) (node (lf 8486285992611741450374) (lf 1679437) (lf 8523800679) (lf 10201194520))) (node (node (node (lf 5436219409) (lf 102266795671606) (lf 5436219409) (lf 5436219409)) (lf 132503030833297) (lf 68725718556749) (lf 3490065)) (node (node (lf 10404369013426501156891) (lf 14362001487) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104466155389082) (lf 13134568226422339960868) (lf 3244363)) (node (lf 11476967587) (lf 12953526433) (lf 132507057873125) (lf 10200743943)) (node (lf 8560081976655523119240) (lf 1712335) (lf 8389615709) (lf 105563585773596)))) (node (node (node (node (lf 4630585349) (lf 109962437656616) (lf 4630585349) (lf 4630585349)) (lf 130304007577765) (lf 46734814781461) (lf 17114833089)) (node (node (lf 46732801155093) (lf 116560715481146) (lf 46732801155093) (lf 46732801155093)) (lf 12349513876) (lf 9298167940976811344076) (lf 3326247)) (node (node (lf 2080595991) (lf 131955623329876) (lf 2080595991) (lf 2080595991)) (lf 8389140509) (lf 62129454243913) (lf 3490145)) (node (lf 99517145063587) (lf 98530627489893313900199942) (lf 69826572574827) (lf 1105999))) (node (node (node (lf 40134926016521) (lf 11543273516) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 122060220711062) (lf 1144052860462170336)) (node (node (lf 47832447049751) (lf 125357211287616) (lf 47832447049751) (lf 47832447049751)) (lf 101167352037526) (lf 1843297) (lf 3408183)) (node (node (lf 53330676293663) (lf 139653010145376) (lf 53330676293663) (lf 53330676293663)) (lf 69823216705583) (lf 136905372803273) (lf 3309935)) (node (lf 56628540153895) (lf 1044945627757707400) (lf 13577312605488510992464) (lf 16912449543))) (node (node (node (lf 1187975) (lf 109963242962996) (lf 1187975) (lf 1187975)) (lf 62125695639569) (lf 14832853147) (lf 3547567)) (node (node (lf 88520954929301) (lf 13893173320) (lf 88520954929301) (lf 88520954929301)) (lf 101716973658265) (lf 1876131) (lf 3473729)) (node (lf 123705863938201) (lf 140200551866527) (lf 62129722712165) (lf 3416479)) (node (lf 26940786647049) (lf 14027432133) (lf 7986798647) (lf 123155503644696))) (node (node (node (lf 11879456909) (lf 12214460470) (lf 11879456909) (lf 11879456909)) (lf 8855301943827497287824) (lf 123709890978005) (lf 3522835)) (node (node (lf 102265185861787) (lf 15301640271) (lf 102265185861787) (lf 102265185861787)) (lf 12550750362) (lf 130307497435301) (lf 3211601)) (node (lf 1400995) (lf 680003) (lf 139104127639725) (lf 11274616839)) (node (lf 1400875) (lf 1712209) (lf 16980476124) (lf 13892812828)))) (node (node (node (node (lf 73735) (lf 117659019165736) (lf 73735) (lf 73735)) (lf 8707655931444491223180) (lf 14765695172) (lf 17114734785)) (node (node (lf 117110136316053) (lf 126456320278586) (lf 117110136316053) (lf 117110136316053)) (lf 34638307581975) (lf 69825498701915) (lf 3457321)) (node (node (lf 86441664369572614550798358) (lf 123159664394326) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8388976669) (lf 62129454227497) (lf 3424613)) (node (lf 125906229436579) (lf 1035945575865442438) (lf 69826572574767) (lf 14362001415))) (node (node (node (lf 110511187435657) (lf 117659287601196) (lf 110511187435657) (lf 110511187435657)) (lf 8781505959783715651750) (lf 6510272585) (lf 1144050660901912768)) (node (node (lf 118209782161559) (lf 138551351017536) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974313) (lf 6510338081) (lf 3522871)) (node (node (lf 53330676293661) (lf 138553766936676) (lf 53330676293661) (lf 53330676293661)) (lf 96111964126363120197550110) (lf 9150666052579048063176) (lf 3457393)) (node (lf 100616656707747) (lf 12175328519692063703106) (lf 13577312604388730732592) (lf 92369177608216))) (node (node (node (lf 1302663) (lf 117659824472116) (lf 1302663) (lf 1302663)) (lf 106114751783085) (lf 68725987057755) (lf 3326221)) (node (node (lf 101715094446217) (lf 125357748158536) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184553) (lf 128658297356450) (lf 3178821)) (node (lf 106113677861009) (lf 9371810785588483047582) (lf 68727060930661) (lf 3539325)) (node (lf 10920940892388331929608) (lf 13758931085) (lf 8523849851) (lf 16644243480))) (node (node (node (lf 11879587985) (lf 123157516910646) (lf 11879587985) (lf 11879587985)) (lf 3557187603) (lf 121510733455517) (lf 3522841)) (node (node (lf 85837127537679366701088780) (lf 16107044943) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 4362559517) (lf 13208400242012188368934) (lf 3391829)) (node (lf 55528088969251) (lf 55530236715013) (lf 139104396091597) (lf 12080021511)) (node (lf 102816082665643) (lf 62128917192721) (lf 69826438225983) (lf 125354795368476)))) (node (node (node (node (lf 1122439) (lf 131952670539816) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 120960574849172) (lf 16980582593)) (node (node (lf 116560313385109) (lf 139650460008506) (lf 116560313385109) (lf 116560313385109)) (lf 11437512780695877238806) (lf 69825364451415) (lf 3522861)) (node (node (lf 12819095707) (lf 16644751446) (lf 12819095707) (lf 12819095707)) (lf 35738356244535) (lf 136905372803303) (lf 3408231)) (node (lf 125906229502117) (lf 4899512329) (lf 9372026984762366017742) (lf 15301640199))) (node (node (node (lf 1155085) (lf 131952938975276) (lf 1155085) (lf 1155085)) (lf 62126769446959) (lf 6510256153) (lf 3227907)) (node (node (lf 963870386419851398) (lf 14227767363) (lf 963870386419851398) (lf 963870386419851398)) (lf 106115288719513) (lf 6510223393) (lf 3195197)) (node (node (lf 53330676293649) (lf 138553901154406) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117051) (lf 7315742763) (lf 3391859)) (node (lf 100617059360931) (lf 1794255) (lf 1007699) (lf 102264782405656))) (node (node (node (lf 1695919) (lf 131953475846196) (lf 1695919) (lf 1695919)) (lf 97318390276241) (lf 53332555767837) (lf 3260687)) (node (node (lf 828750302635262088) (lf 138551887888456) (lf 828750302635262088) (lf 828750302635262088)) (lf 9150449853405433495704) (lf 1603340847951945764) (lf 3342663)) (node (lf 8265006124671624741008) (lf 1441187619047604256) (lf 68727060930605) (lf 3441023)) (node (lf 101716168335497) (lf 663631) (lf 8523833451) (lf 94568469331996))) (node (node (node (lf 82814444134824463330082835) (lf 16644489270) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840787) (lf 123709890928797) (lf 3522845)) (node (node (lf 121506572230805) (lf 16912449615) (lf 121506572230805) (lf 121506572230805)) (lf 8389091381) (lf 15638257831) (lf 3178845)) (node (lf 55528357437477) (lf 117111747322053) (lf 139104127590573) (lf 12482723847)) (node (lf 102816082649251) (lf 5839167571) (lf 14093884496544365527102) (lf 138548935098396))))) (node (node (node (node (node (lf 1327238) (lf 102265856147496) (lf 1327238) (lf 1327238)) (lf 3288703019) (lf 6241820755) (lf 17114833145)) (node (node (lf 46731190542357) (lf 109963645616186) (lf 46731190542357) (lf 46731190542357)) (lf 101716973625493) (lf 121510330736797) (lf 3326245)) (node (node (lf 990878240020267148) (lf 123159530176596) (lf 990878240020267148) (lf 990878240020267148)) (lf 8389140533) (lf 62129454243941) (lf 3318163)) (node (lf 55528894275589) (lf 125358554316997) (lf 9298226494919463764140) (lf 13422362631))) (node (node (node (lf 22541129293829) (lf 100067101294636) (lf 22541129293829) (lf 22541129293829)) (lf 7449600047) (lf 122060220711062) (lf 16712081601)) (node (node (lf 30238650343447) (lf 116561118134336) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552431766) (lf 140202699612375) (lf 3473717)) (node (node (lf 1318945) (lf 131956428636256) (lf 1318945) (lf 1318945)) (lf 34638576148527) (lf 136905372803301) (lf 3178861)) (node (lf 56627600613411) (lf 128106595131529) (lf 62129856913489) (lf 16107233392))) (node (node (node (lf 112160656195725) (lf 102266661453876) (lf 112160656195725) (lf 112160656195725)) (lf 62125695672337) (lf 6376087579) (lf 3416479)) (node (node (lf 1677910025) (lf 2031683) (lf 1677910025) (lf 1677910025)) (lf 106115288703145) (lf 1013431976714698912) (lf 3375425)) (node (node (lf 123708011454623) (lf 16913465468) (lf 123708011454623) (lf 123708011454623)) (lf 105015911309471) (lf 16040943787) (lf 3219847)) (node (lf 8486322024707295297670) (lf 7315529805) (lf 8523800663) (lf 13892780056))) (node (node (node (lf 82209907429036952849055752) (lf 105565330604086) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751733905) (lf 68725718556701) (lf 3358995)) (node (node (lf 102815008792731) (lf 14362992726) (lf 102815008792731) (lf 102815008792731)) (lf 12752216234) (lf 15638241477) (lf 3260747)) (node (lf 1351843) (lf 869299194036617376) (lf 132507057873069) (lf 10201653272)) (node (lf 8560118005452542083208) (lf 1695943) (lf 8389501021) (lf 10469531676)))) (node (node (node (node (lf 4630618117) (lf 11274936360) (lf 4630618117) (lf 4630618117)) (lf 130303739076749) (lf 6241820741) (lf 17114800369)) (node (node (lf 46732801187861) (lf 117660227125306) (lf 46732801187861) (lf 46732801187861)) (lf 101167217803412) (lf 9298167940976811278492) (lf 3375401)) (node (node (lf 6375596059) (lf 16644735060) (lf 6375596059) (lf 6375596059)) (lf 3557138461) (lf 62129454243881) (lf 3514795)) (node (lf 125905424130211) (lf 98531217821735768159698950) (lf 62129856929839) (lf 1695879))) (node (node (node (lf 40134926082057) (lf 109962706092076) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 6510272597) (lf 1144052860462170304)) (node (node (lf 84023517438318590189256710) (lf 126456722931776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 855785096552431766) (lf 6510338141) (lf 3424567)) (node (node (lf 18143888220177) (lf 126459138850916) (lf 18143888220177) (lf 18143888220177)) (lf 69823216705567) (lf 136905372803241) (lf 3375473)) (node (lf 56628540137507) (lf 1044949476249747592) (lf 13577312605488510992432) (lf 16912539772))) (node (node (node (lf 1302673) (lf 12080242740) (lf 1302673) (lf 1302673)) (lf 62126769446929) (lf 14967070875) (lf 3178761)) (node (node (lf 84122774184073) (lf 116561655005256) (lf 84122774184073) (lf 84122774184073)) (lf 136901614280873) (lf 1925351) (lf 3506497)) (node (lf 106113677893777) (lf 140200551833775) (lf 68727060930667) (lf 3441021)) (node (lf 10920688686960707141640) (lf 15906513101) (lf 7986667575) (lf 125354526933016))) (node (node (node (lf 10805715081) (lf 13893025846) (lf 10805715081) (lf 10805715081)) (lf 3691421747) (lf 139103322218715) (lf 3211543)) (node (node (lf 119857371906203) (lf 15302516836) (lf 119857371906203) (lf 119857371906203)) (lf 104466155389082) (lf 1062977070777794724) (lf 3244369)) (node (lf 1351717) (lf 1613893) (lf 139104396091621) (lf 11275395112)) (node (lf 10994520702001000833058) (lf 62128917192781) (lf 2089087) (lf 116558702215196)))) (node (node (node (node (lf 188423) (lf 123156577386536) (lf 188423) (lf 188423)) (lf 1062946280693907596) (lf 120960574849172) (lf 17114603713)) (node (node (lf 117110136348821) (lf 131953878499386) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579116744491030) (lf 53332690034719) (lf 3522857)) (node (node (lf 10805829783) (lf 125358687682646) (lf 10805829783) (lf 10805829783)) (lf 11658630516849915559964) (lf 57731139051561) (lf 3457381)) (node (lf 99517413531813) (lf 1646665) (lf 69826438324327) (lf 14362402902))) (node (node (node (lf 110512261243017) (lf 123156845821996) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 6510272537) (lf 3162371)) (node (node (lf 118209782210711) (lf 139650862661696) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974297) (lf 53332689952801) (lf 3359035)) (node (node (lf 35736342700049) (lf 139653278580836) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405495) (lf 9150666052579048063144) (lf 3482023)) (node (lf 127004935774371) (lf 1695949) (lf 8892402629997261095088) (lf 94568200896536))) (node (node (node (lf 1433735) (lf 123157382692916) (lf 1433735) (lf 1433735)) (lf 132503030849709) (lf 53332555816989) (lf 3162383)) (node (node (lf 828750302635278484) (lf 126457259802696) (lf 828750302635278484) (lf 828750302635278484)) (lf 136902151184537) (lf 1876069) (lf 3162439)) (node (lf 123705863905425) (lf 9371806279240076607646) (lf 62129722662989) (lf 3359103)) (node (lf 10920940892388331913224) (lf 15906611405) (lf 8389615723) (lf 138548666662936))) (node (node (node (lf 14027202705) (lf 125356540198966) (lf 14027202705) (lf 14027202705)) (lf 3959873587) (lf 139103053766813) (lf 3195163)) (node (node (lf 88521223397525) (lf 16107823216) (lf 88521223397525) (lf 88521223397525)) (lf 8389140539) (lf 13208400238713586106406) (lf 3424597)) (node (lf 55528894275619) (lf 55531042086981) (lf 139104396091565) (lf 12080701492)) (node (lf 102815948431523) (lf 101553310987325458780586000) (lf 14093884496544902529118) (lf 126454307012636)))) (node (node (node (node (lf 1237127) (lf 16644374568) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 1761367) (lf 16980517089)) (node (node (lf 116560313417877) (lf 12885450816) (lf 116560313417877) (lf 116560313417877)) (lf 11437512784544503480342) (lf 69825364418591) (lf 3178801)) (node (node (lf 14966579355) (lf 138552827412566) (lf 14966579355) (lf 14966579355)) (lf 69823350956091) (lf 132506789404873) (lf 3424615)) (node (lf 1026915284316102818) (lf 99135754491495030974873608) (lf 8855513644349823500462) (lf 15301927012))) (node (node (node (lf 15944059559941) (lf 16644407340) (lf 15944059559941) (lf 15944059559941)) (lf 35737416605737) (lf 5704851481) (lf 3252619)) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (lf 136902151184567) (lf 12986944728738600452128) (lf 3277117)) (node (node (lf 87046200935750735069642768) (lf 139653412798566) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691372719) (lf 13355992209000642732074) (lf 3539315)) (node (lf 127005875298467) (lf 1925327) (lf 1007667) (lf 105563317338136))) (node (node (node (lf 927837191354318982) (lf 16644472884) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 68725987057741) (lf 3293455)) (node (node (lf 1269787) (lf 139651399532616) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 13134568226422339960868) (lf 3424585)) (node (lf 1335331) (lf 12953575609) (lf 62129722466349) (lf 3473791)) (node (lf 128104447402121) (lf 647239) (lf 8523833435) (lf 98966515908636))) (node (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 139103322218701) (lf 3359007)) (node (node (lf 88521223348365) (lf 16913129596) (lf 88521223348365) (lf 88521223348365)) (lf 8389091373) (lf 131407277777095) (lf 3277149)) (node (lf 29139809902597) (lf 125907840344261) (lf 130307497500845) (lf 12483354682)) (node (lf 129205167022243) (lf 6107603027) (lf 14093884494345342271550) (lf 139648446742556))))) (node (node (node (node (node (lf 1409359877) (lf 105564391079976) (lf 1409359877) (lf 1409359877)) (lf 90673421184014633310388236) (lf 51132995625029) (lf 17114833137)) (node (node (lf 29138736029701) (lf 12482895930) (lf 29138736029701) (lf 29138736029701)) (lf 101167217803412) (lf 139103053717661) (lf 3211559)) (node (node (lf 990879889489035404) (lf 125358553464916) (lf 990879889489035404) (lf 990879889489035404)) (lf 4362444829) (lf 57731273498697) (lf 3342687)) (node (lf 88253503491431971867082756) (lf 1630279) (lf 1957999) (lf 13422878792))) (node (node (node (lf 22541666164741) (lf 102266124582956) (lf 22541666164741) (lf 22541666164741)) (lf 11879702699) (lf 14899929238) (lf 16711950529)) (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (lf 104465954168998) (lf 8265145767599913156766) (lf 3522869)) (node (node (lf 35736342749209) (lf 16644833376) (lf 35736342749209) (lf 35736342749209)) (lf 34638576148511) (lf 136904835899593) (lf 3195245)) (node (lf 30239724216359) (lf 1044949476249747652) (lf 62129856716849) (lf 2031623))) (node (node (node (lf 112161729937549) (lf 105565196386356) (lf 112161729937549) (lf 112161729937549)) (lf 35737416572945) (lf 104576584825608357357961242) (lf 3449251)) (node (node (lf 2214797321) (lf 16912449603) (lf 2214797321) (lf 2214797321)) (lf 106115288703129) (lf 1892581) (lf 3408193)) (node (node (lf 88521223381137) (lf 17047683198) (lf 88521223381137) (lf 88521223381137)) (lf 140200551866551) (lf 1925291) (lf 3375485)) (node (lf 1384489) (lf 6241755205) (lf 8523800631) (lf 116558433779736))) (node (node (node (lf 9731940489) (lf 12214362166) (lf 9731940489) (lf 9731940489)) (lf 132504104607913) (lf 105180088500219139439820828) (lf 3424531)) (node (node (lf 120409073885339) (lf 15033172047) (lf 120409073885339) (lf 120409073885339)) (lf 12752216218) (lf 130307766132933) (lf 3342667)) (node (lf 11476983971) (lf 565315) (lf 139104127639781) (lf 10469212167)) (node (lf 8560118009301034123400) (lf 1827023) (lf 1711436586065690716) (lf 109961632350236)))) (node (node (node (node (lf 2483200005) (lf 13892911144) (lf 2483200005) (lf 2483200005)) (lf 792728653582860428) (lf 5704818709) (lf 17114800353)) (node (node (lf 99516339658901) (lf 123157785346106) (lf 99516339658901) (lf 99516339658901)) (lf 12148048020) (lf 1826911) (lf 3408169)) (node (node (lf 4228112407) (lf 138552693194836) (lf 4228112407) (lf 4228112407)) (lf 8389042221) (lf 57731273269289) (lf 3375461)) (node (lf 99517413499043) (lf 127008023060679) (lf 69826572574823) (lf 14227767303))) (node (node (node (lf 79791760533807327459983364) (lf 13892943916) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452267) (lf 5839167561) (lf 1144052860462039232)) (node (node (lf 100615985504407) (lf 131954281152576) (lf 100615985504407) (lf 100615985504407)) (lf 104465886920854) (lf 53332690051153) (lf 3473719)) (node (node (lf 35736342732825) (lf 131956697071716) (lf 35736342732825) (lf 35736342732825)) (lf 69823216672815) (lf 132506789159081) (lf 3408241)) (node (lf 56628540203047) (lf 1044949476249731208) (lf 13577312605488510795824) (lf 17046757502))) (node (node (node (lf 1433745) (lf 13893009460) (lf 1433745) (lf 1433745)) (lf 91880723694654925561987088) (lf 122060556427418) (lf 3227913)) (node (node (lf 101715094462613) (lf 117661166649416) (lf 101715094462613) (lf 101715094462613)) (lf 136901614280857) (lf 1892515) (lf 3522881)) (node (lf 123705863938193) (lf 140200551833759) (lf 62129722712109) (lf 3473789)) (node (lf 10920940892388331929636) (lf 14832738501) (lf 16712016057) (lf 126454038577176))) (node (node (node (lf 11879456905) (lf 116560447045686) (lf 11879456905) (lf 11879456905)) (lf 3959857203) (lf 123709890977949) (lf 3277079)) (node (node (lf 119859250970779) (lf 15435874383) (lf 119859250970779) (lf 119859250970779)) (lf 4362559541) (lf 1892455) (lf 3342673)) (node (lf 24741763391523) (lf 55530505183301) (lf 132507057823949) (lf 11543085063)) (node (lf 10994736874783114616866) (lf 62127843418129) (lf 69827243663455) (lf 117658213859356)))) (node (node (node (node (lf 319495) (lf 125355600674856) (lf 319495) (lf 319495)) (lf 1062944631225090188) (lf 14765695124) (lf 16980582641)) (node (node (lf 98966516727957) (lf 16644522042) (lf 98966516727957) (lf 98966516727957)) (lf 11437512784544503578662) (lf 69825498701911) (lf 3195179)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (lf 11658900732827557789724) (lf 62129453998121) (lf 3539301)) (node (lf 125905692598437) (lf 40136939708425) (lf 69826438291503) (lf 15033171975))) (node (node (node (lf 756688309946753158) (lf 125355869110316) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695688749) (lf 5839069209) (lf 3187075)) (node (node (lf 819742003801809030) (lf 13422362691) (lf 819742003801809030) (lf 819742003801809030)) (lf 136901614297269) (lf 6510321745) (lf 3391803)) (node (node (lf 53328528744465) (lf 131956831289446) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405487) (lf 8855486620552901755048) (lf 3539313)) (node (lf 100617059377319) (lf 1794253) (lf 1007735) (lf 98966247473176))) (node (node (node (lf 1433759) (lf 125356405981236) (lf 1433759) (lf 1433759)) (lf 106114751783081) (lf 68725718605909) (lf 3211535)) (node (node (lf 828746454143238280) (lf 131954818023496) (lf 828746454143238280) (lf 828746454143238280)) (lf 136901614182553) (lf 59930162274341) (lf 3211591)) (node (lf 123708011454609) (lf 1581121) (lf 62129722662957) (lf 3383707)) (node (lf 92919941079177) (lf 14832738445) (lf 8389615707) (lf 139648178307096))) (node (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405347) (lf 123709890928845) (lf 3277083)) (node (node (lf 88521223397517) (lf 2031695) (lf 88521223397517) (lf 88521223397517)) (lf 3959857197) (lf 108203214782563847118569510) (lf 3490135)) (node (lf 29140078370853) (lf 55531042021381) (lf 132507057627309) (lf 12214255623)) (node (lf 129204227498147) (lf 123709085524113) (lf 14093884496544902529086) (lf 131951865233436)))) (node (node (node (node (lf 1368199) (lf 138549740404776) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 47834326425623) (lf 16980517057)) (node (node (lf 1237015) (lf 109964048269376) (lf 1237015) (lf 1237015)) (lf 105015777091735) (lf 105784551419033653416149022) (lf 3375413)) (node (node (lf 12819095703) (lf 139652339056726) (lf 12819095703) (lf 12819095703)) (lf 69823350956087) (lf 136904835915977) (lf 3457383)) (node (lf 1026919682362613922) (lf 114912455614661) (lf 9372026984762365821102) (lf 15435874311))) (node (node (node (lf 9887797112474236461060) (lf 138550008840236) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26941055115281) (lf 6510157849) (lf 3285391)) (node (node (lf 13745439023113) (lf 15033172035) (lf 13745439023113) (lf 13745439023113)) (lf 101717107875993) (lf 15101321437) (lf 3326269)) (node (node (lf 106113677910173) (lf 16644964464) (lf 106113677910173) (lf 106113677910173)) (lf 106115691372703) (lf 1941739) (lf 3252619)) (node (lf 127005875364007) (lf 1925339) (lf 679987) (lf 10201096216))) (node (node (node (lf 1187857) (lf 138550545711156) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 53332555702301) (lf 3326223)) (node (node (lf 50029859676187) (lf 14227767375) (lf 50029859676187) (lf 50029859676187)) (lf 4228341803) (lf 1603338648727093284) (lf 3162443)) (node (lf 2885984291) (lf 12953575601) (lf 68726792429613) (lf 3506559)) (node (lf 6789194545579406164104) (lf 778319) (lf 8523833403) (lf 100066027552796))) (node (node (node (lf 29138736029715) (lf 139650191573046) (lf 29138736029715) (lf 29138736029715)) (lf 3557187621) (lf 123709890863261) (lf 3522847)) (node (node (lf 720662262378037388) (lf 17046683727) (lf 720662262378037388) (lf 720662262378037388)) (lf 8389091357) (lf 128108608413863) (lf 3211615)) (node (lf 55528894308389) (lf 125908377215173) (lf 139104127393965) (lf 12885426183)) (node (lf 1053937981860438178) (lf 5704933395) (lf 17114718431) (lf 94569274638376))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x259c1414b0985061a4c0e7440b8816137a583c4c7102d2c161f483e50a012c0e3d08004960311242114aff83fa0baa19ec33f067a017257ec18302ee205a57dc01f0042140212bc26504ad0d3e50582a6869b0d341a7805c95f302cc06c4af78abe156c4974af5803a0012579c3f10b652bc6263892295df0a9c0db805d15db02bc1544aeb898e2482574c0b303720aaa573c09f084d2b963be805c95c7131c4564ae1813e2b7e247842695bb06240fa820e95b71d342f34ad98ba617e256bc041028e041a31ac7430c6a000256ac03503cd193e39f864e875f14c401a83ae93ff0ae44ff4ad3927a172c43f4ad1859a0a1a567c91f0b9a21fa566c9710d191b9e18288b487671b9c1d9429385260322565c5d1159314ac3184ac782fe144c0ea4ac5856e0aa2561c509151a2b0654f84da957f09b414d411785560aa41188116957b14c401a83aa95770294051863c957305fc5064ab786e213624fec48f08551a4e4fe8692956b029c2e6829885c703941714ab3871213d234ec25f04a60172127c24f0d3a0122508c67309b11c562f3867394221c52325c64b0ce5195e32b804895630e242784aaf812a0a2a556c11d01dd2aae02182168c9319243494aa980921ba43a18654954f06e415346918e821a42552c19b051d2a8e30c892a954307544b4c35b12d21a42371c6e307652a7e388868e953b02cc2144a9b86e214442714a998046075237ec0b305511b960d982a682f305e40ea463f8dfa0ecc31f86e4952f027c5094325834e0c9414b4a95835613d2549c0b305552a462e581ab052d2a3e28184d8951b14240d581ce951706ac28781d095130cd41734a87889603b2360c65b0e521b02542c4a108452a0e057805c95031da44b64a7f8ed229f626780048ae715cc1e04a7b8fce1b7e1c78422845701cc115805c8c6f18dc36f83b294f302cc5094a778b1e125c2fd4a75849a29ce1f985b294e30b9c226860294df171c2c7850d12a517f608e844d095117ee2fe85b70bf529b62dc85bd0bf129ae42e817f12611bd63a086f494d309645264a678b8e0ca414c4a6583ea0b92531ca0f00ba294e072834505cd283e0f98a5286fb0df45074a618462079a1fec3fd08ae104252fc58f0b5529762a485ea94b70e3c2154a5981320a2a52bc19501320a3a370c6e10765295604a8a2694a70d0c1724a5185e22262527c929061220d21a5c2cb05150d261a4834b00b929360c481de949703941754a4983ea0baa523c091144d0ce619b8338948b125c2fc497f92fe0b92521c97f05d52906128805c947f0b2c51ec08f051526763b2899c947714c44ab4a3986020bbc4134a3783ce05840f449b993721c6251ac53105a61742519c335055128c621387c8945f0c143ea4a2d8122035a515c1f5042128a61808305107d289e2438416944b13441e04a2386320b9a510c61b103d287e1e78384943b063c1474a1b831e0a2233cc74b0cf1286612e81e8942f0b5c2e8437d93f60eac1d6837d07f12856078809c94270e3c2144a0f941e27b2508c7350e9d283e1d683ab06f60fe2506c26d0505282e0d9800492cb0a0c4b284de9413083c10883d900890ce619c805c940f007c00249ff836e27fa502c229022f045c02e4a038f0225b2500c1b3055527fe19e82a493fb192435249fb87c60f941d6467b8c9619ea12bc25700b927e639787118e961c424fbc77512d927d60c5828893e7138c322c7110c8a1cbc2d949f1859627be29885d093db0eb41d583cb070927ae16a85d093d3100c04e49e7898e1f3a33ac7450ce927963d2800493c71ea400249e18eea00124efc5270ba127763b8800493b7062400246978e8a1a5a251c4a3089d27662bd85ea93af0b5c165885c93ab0b5c16888b093a71e44470805c93a31e0400249cf8f0e2562389c7410e2527363be80049397099c0f349c9908e217c30d885c938f2414488860f1219271616782cb103926162b3898493871aa434649c1823a03b24dfc3cf070526f600289bb82ca0a224dcc7570e5926de19485f8936b01241d986570e8a1b824d9c36d083126c623d84168e171c3438544e989d210624d7c2cf0ba126b63a4872e935716b42fa898d93421cb24c1c19b05111d561ad89830ea91b3e367898d0bf126a64cd84f28e3b1d0438e49a781260a2a4d2c479082d1ace32586b293471c3c4d0c7570ea9267e20b841909060e0a4cec9590511266e38e87410eb526660b58004932f1c642794995823202da4c9c0e7089d26462c785ac931f123c2fa498d8c961d824c5c57b1313121c2f549878eb61ab63a086ac930b15e41e049838eae1b12353c64b0d4d1ce639c85c093030254147497f83ea00124bec0410431197e36d86438092190c32f497b82ce07124bcc6af0c921c7c279497788d611dc1e047498e961d224bac5cb02f606ac26d84f312e71c3c4b8c7570e3125be36286a98eae1aa24b6c4cb000925ae0b284d292d31d04364463d8002012431c87450cad18ee000863d0c75259e26d89658d4a258e39a871492c3192c367495f88e2120c1e0495d8856027c14c46f38e961bca351c001076618ec39f86e28c8f191c35146418002190c32046a18e961a8234ec6550e861a724adc195051125660c5800492af0b342e8495582c600124a9c1ab09e525460d7859109e5253e1bf8412929b225c4a5c2f11079) (ReplayFast.packedGroup 6 0x2dde03c885d05220d5c5bb415f8862223203cc0791132057c178883e96e710ec487415f82be243a5b5c93b1463133c3a24771898e24ca337c4311239057e10087d502be19bc3b1c9490c1e1ade21d89288cdf0c6c13a8a9112762ad448e8a67013e284c29dc43d11b5057e18d87d50d521b140af89490c1e18344948b8b1281057e356875b0d521b1435786490d561adc18d87d511f61eac2e385df0bee17e429d89290c46057c4a0453b88761f5203cc77100f2222c5b987ba80f32dac3e386050fae177c2e3831b00f21ab43ad86170fa218143eb85f70b1e1f3c267874280f3185c3e882490c0a1f5c2ef85c70c321f2c3e18763063609d41008a9114ce0a5c3e7809f034e068c51887610eba258435c867d06b604ec09580490c721a64337842d013e1f240568a1300f21f04170851707e207bc29d85b2946318143eb86190f9617e4247849714612e7650d89e4973721545ccca1b0e952e4650d873e96d7185c302861904022dac18d86ab0d5e1aa435686b70c921b143ad8b91173224ac5c5894297330c6c2e385df0bee17e421d83e10bbe0c6c3cb892502bf09242c9858b06b6049c09a80490c721a64381815f088b10c424f415f84ea111417081ef0346057c06381cc972324145c5890a96d7181430c8b91063609d45488ab50c32299c04f8b6b087609d418d8a67013e2a4455a89131246284c21e88d097130fb44da4b6b920a240c5b58908970b0e1c212477197122e143b882f10ef92e5e0b6828897131ed417887ba970b18643028617170a2e225cac851172710ec42a4b8996e2222a5c2c31b171a1b143548b8517122e464888b8f887624aa5c4c31b04ea2a4455a8a67013e0bc44198a1310712e1618d8b8d0d9619f436286a9170a2e24420892b11ba250c2f5823d07e2145c2a485b2971b0bc441a883b171704e4124835a97130c6c13a8a67156a027c5c4843d119d2e262148b878722133c3824b8596d224125c1c9a10bed2e064e181ce96ff0ca42e3827514ce2d8c14b4b7d94361d0a5bdca1b13992de650d873a96ef0b6c5baca1b13c52dce30c8b718876223a5b7c43b0fe12db621d88d096d7284c5b4c43f11992d8e0d38b6296cf186c5b2c61911512d8e0d18aba96c305ec26d4b5f82f62b0a5aec2410b652d6e2d986910e610e361ee865f07192d6612185b296af284c4914b5582f607525a9c5c7052d2d46164828a969f18042624b4d831206cc15582a7015e0d0c02e803104b6077a576c33505760d94576869c96970964168836492f71a84355479d84e209cc31d479981ca0d1417444a3868e0b92074c0e908d6128a129c25304be0b8a3cac8170aa6206a171c33905c601723c8c44b05d51e2e3ec817f0fe51e1e13682988f0709b414b476983e607d4361805c8ecb08542b283c08eaf07d44e8474b8f3200123a2c7ad00091d0e3b280048e831de4002473f8f22001239ec79500091cee3b480048e6b1e7400247338f5e0012393c76d00091c8e3c380048e3f1e341e0470d8f160012382c02100091be63c180048def007c4bd439387ca0e4a1c8c3e507211b0e3c68004871b0f741c6438b87ba0e2a1c6c36907190e2e1b4838a8d7f1b0c35f468b8d861a2a342c6c30d091a0e36186828ca71b0c32946518d861942024c70500911b6639f86d88dc31d1437040018e8a000236ac7450e4d1aee3a286ba8cab1d0c32a46d18e861b52089c6d1022501ee368807a8d2b1b4434a469b8da21a6a331c7410cc51b763a086dc8cd31d2c33446b78e961ada330c70d0cc11976386865c8cff1c3437b40658e6a019233ec7350e6519ae39a871e8a7b1d5c29e46678eae199a332c7570cc9170639e85c08cd31cec2e0453d8e4614f2223c6f9088d044e33f81128ccf19f4089407b8cd601ea332c66500f5198e333807a8cc319a403d40658cc2019232ec66300c9012632e80488cab195402446598cb2012255dc015157525d6284897492a3172c4a84a6784ea299a0d8c017036116661f08598893f0f7c24f437986ce0de2017c013005d0e3600c838c871700641c543f587b60fd2056c015015926561a3860284570fa41154039803600e201bc01b006d0fe61f183f88173007405c40bb803a02ea05bc01d016d25ee116897a8387007c0e1459d87d216720e0c01f0381071600f81c489530f9c254459b87d2166a2cfc3e90b3d129e1f384a68d8303ec54345fd87ce17f232dc01d132918e632d8048866717dc2d682390bea16b4088824b0d820cca000c63900012c562d585b30b16092c4da4a0582fe2c5235cc6d10d711ad63ab86b480e701cc502425584c6095402e47398eae1ce25a4c78112fd2d1e3c08b4582ca00125a1c57d0ad20f025a0c48f08452cfe05a82a8967b0aec1544b3b87aa0f5c10a4b39803a007c1574aef857e2bba59bc781069d1c663ab871909e12a660598424850301f41408a9901b52cd600e801f05492b964448ae4966700d406d4b3193b60842597c17f125d2cb62b884ec96570c4417d87e096530bec4424b2786760b92592c38708512c8e18887da96430c443fb4b1f8356163c27b4b1d8b1e13ca58dc42511c92c6658a8892962f18dc36947298356131c41c46c18d82012232dc7290cb52c562638890962705fc41b4b1184da2a42587c44b05cd2c36447889b092e22324cbc757132d2c2e0fc82e492cf)) (q (ReplayFast.packedGroup 6 0x197c1c54caf822a02da656c091082d32ae0d58a91195313dc653c66b0d5d32961c18412994716f42fb4a8385760cf415382a9037e2a0a650c2b50555327e0bd82410aae2b0a64ec27704f2000264dc37f083132662f385d50bae0eca64bc2c9130532562fa898d0b55324e2e985030a4e147c44888930aa6179c3a3874d0e9e25c43898c7f8cfa31fc26d4c918632306a647c43b11152dee1828309108a2dec4134c8d97ae063c39f4c8b8b8a125c2fa4b2d8abe2d820cdc19b165932261b8851509b1321e2938bd8990b189c4914b8d865209d45c689871569320e5eb8c81831e274263fc58f0b8616b40e484f298fb212c28f885898f72f5c63cc18f13c931de13a83291522261c5f04c7591a20e3c4894c73898e132c5814c71988a2d8a192c27506490c9e13a80a5064d31be3b387e513691c36265870c970b027c5c24c6d8dc61b644da849d071531ae3888c6986ee060426f4c6785ea0bec4234c65865217da631cbfd09a22742630c4cb0e65317e26589e498bb132c3a54b3f8b1617da31fc365167e1a72233c63f08cd316e23185590bcd31660cd8c578326277262ac6e907e9314e1ed83e10b5505be0b7863b02f3009c0bc416f82de068c0e74b63852e2d8c14c4c51826a1962627c02703020752554c0290362074a193c3270531088e2d685b304461bee55483f488d31bec2344c4b91fa0f022b9cc4b0ae531362ba857f1891312e2b68579189323d41e04573925e23b42b94c47848209244144c4586620cbc32b4c4382fe136a620c17309b530fe1588288987b03c404c4c3b82da073a13dc27b07fe19a2004c1cf0012074a2c6c0010c76195c2c686e2987305b41474c3785620a2a61ac3db07c216c2618c247026a0d6a09bc137186130ce1f083df0be90dae1b58738986300a412583f30cb9302e2ef8499181530be2ef832b0b2617da03cc079103e20744088619102a30b621d87b298571d7433584f087570eac1d38071006d30a62aa86e2929710f440541ef863a2f8203cc07903de252c4a24ba18a5617424a5c87d1132243c4a58ba0984f24cc612c4cb0e89252e4a58c211165308e5e2853a98430bc460fcbd7183b20fc0c787449297252c3ea4c1b83420a9a5d0c85f11322e8460cc2ef11652e863138b7312511b3e28b8af283df01e43678897174207ba60bc2f7107930562c785c30be9304e21d87d283df21743e9890d05de07ba608c54b09b5303e2d884b50bf530362c5854b0b59302e19685f89813088c0d84c078a262d825d0c87b174222c41588c07051126ae286858f1355301e0b289e297431f4c4868ba1127e18745c54c058b8a246a5d0cbc9112e2ffc5d04c0380ae01341354ba1926224e4289890d04921f4c2f5854917420c742c78be1180326342d64bff899e278a2b3c5670bd52f2626589e28d9f01e4367888b10de2f24428861b05de22925e4c88b17921f1a58bcb1706f12f2615b861b0c32181430b88a5120a24444858139063a09241ad86c513422f844848ba3978a2da2367c07917922e8c3674bfd91460f025fdc0c703a92fe621e88d6962705dc5894ba397f22e8a5eecbdd08512fe630c82ef16e12fde36289a10bf51e7636c879d07160a0c2788bf58cd61a925f9c50909b52e6e0ea8b9b0d1d2fc64b184de97df177c18e8a4497db213c1e04beb854e0aac08f80b897d304e409787f097cf21b41e046cf80f22f2430c86170d9e10ec49246cf8c3201e45e486cf16e12f960b081c28d9f01e45e486cf17452f7e4fc85ac97bb02d4254842297ab064c4e84b9b8e22137a367cbc917aa1b3c5cd4bdb8462070a367c61917ba1b3a5c6c5df14891b3e5ed8249171a0adc5ef8bc50c0a186446788d10d9e23725c6c6050c32215443088530d9f177c18e85c5092e1b3c5c64bdb97b62e6a5f1c43b12452e6e3028619173609243028619171a1b1421d89a11256248c5f0c5df17752f6e30c8bdb17bb10ec0b68bd710a90a86150842897b7131c302861917be2f6c28f8b6c97b72f745ed4bdf8492181430c802d0a2e075432486cb171a2e6e18e8b8e971b185c30c8b8d06b604e442a82b717352f761248bc5071e0adc42a886110ae04e418e851306b61b1c36487110d222f425edc84b17b30adc2e84bd7856e0a225eac61917a710ec4394bd183aa2f3e01183ab179b0db426f4bc98f762f345e449f38482155c1f889f2979b186c17787bc97931edc3dc87bb0c3618143de87d70bbe0c745e44bcb885a1f225e4c61b0c2e18145e487bd0fa209243eb858f0a1a2eec3ae867d14ba16b25e4c6190f960adc3e78bc508721f025e3c02b177129162e28a44978b147c2e84bbb8b86163c2fb4b7d96fa1ed233bc18f0e8501e603c8677121e2eec3ea4bc38b9606ac28484f496e72dcc3ea4bc182fe1dc25dfc1a103a12ef61b884de97772514459894b8c4e1ada33bc079129619da34cc431123519de3e9890d03df22c43108b8a81c3012431c86990cee07bc07082e09773124c24c89b4976f00b428b81d4976b131c49c4bb3943a278a5d2c51309b5252e03c8ba512952ec601381d08ccb0ffc0518664975f185c4924bad8c362eae30288b4975310f44254ba7887622925d2c61b114a2e8e21d8b6696ef171c0d38593052e261c2fb494b8c361ef203cc079112e0bbc03c889716ee252a5d0c947173f18245c5c43b124d) (ReplayFast.packedGroup 6 0x339c4cf84b5100a0b0416b82a1110a185c44a8197112214144498539871e34420cbc61b1102267c25a88050c32223c16b87bb110a173c30b8895098e224c29c8243104e15ec0cb84ed06fe323a29cc617112a181444d858f0c3622044cf82c110c60c7c2e38619111e0b5c3dd8139059a21144b7835b013e1b144d08adf0bf512d630b889519e20a86442899f0c0a226c30b88950c36220430c888f19d20a8442282cd059e0adc40287bb10c6092409c85c7063e0d6c36289711a1a3442150cce9110a267c2e786051136185c44a861b110230ac12484b5063e218c4c5873106061f8429c8893071e131c32a85870542140232ac5b10b5a0fac2a483a70bd6121c50f45398c36220430b8895110a33a46158249133e18644478605113612d418f886305861eec09c898b0d9233443988321064610743bd8883110e163c2e185b10b5a0fcc1f689a90caa196439087250d2a14e40e781d5034a009c31d807f0f3914e62a4861b11020c0c3f08a39133e173c2f0888902da05fc448856113b213b429c83cf19c5262e302889b110a33a4615861b110212d418f88630e261a4450288930b86185c44a858f0e3a1864447899f05861eec1918249083a1dec4438a3906061f846588029158e10ec448898b111526a62e1858f07e632c225ac61b1102185c44a888519d230ac124841d133e173c302889b0c32223c3bd888713520b0c3dd8cef0d8a1b1c36486cb13421c44348867d140a224c2c785c30bf616c424c84b4940b186c4408617112a09244cf85cf071e28142638bd1112126a644a8249110a226c3bd888710c6171c1368d13025604ec6558d010e621d6c4d48893098e22440bf8c0f0b0e14040d08b81052d26a62e3841d0b1e26a46584cab8b8e0e1c1c788930b1e32aa689c26d049233541ad88930d920e3c6804c2b900a181444d861b1102267c1608863063e171c16b8617112a34441c3838f1126163c615838f1126163c2e38d0d0e421acc2fd8ae10f0d344621480b78846048405b4d0d870e0e3c4498d098b1e13c2674c77d110a33a41c98d09111928164cf82b7108a0b0450288049a131864447842d086a222c3dd895f8c362204266895f1a12105a685c48714b933a6302889b111a18644cf85cf0c2e225430d8881111e33a416b82cf05862014422886304920c7c68086c906b610b4099888b148e1f82680c2490d221c4c38e8a6f1126131c448817f17a133f604984169837176c60d423b864208ec1ad4c298a9630a267dc0b3111907b662081ec996f163c5dd85fb0bb62ee260dc5dd136912d612483f3096a32dc65849a98b1e171c390871d0d661d6c5dd85fb0b7a123c4ae499f8c32186c44086170c0a226c44a888f0ba226a460d8d0110c6171c4cf88930b1e33ec6858885087e10e43dd8cfd1115342e2c785c70a0614c44028249035632e427984bb12e21cb42d84cfd8c0a226c2e386190852108c04f80b1091e12a42fd84710ec2105c359809319f9267e30c861b0ba2220444785190a3e221421f84390f76222c4cf8d098126024442283030fc1340630c861b1102181430b88950ba226a460d889b111e340428f8885087e342c3dd84ff1525341623884169a03140c449858f0b8633ec2118d0b091e22142fd85310ec21d7440289610cfa09246804cfb9126140c3be8387072234242988721100a2584124835b097633ea60dc89b111e0c6418f88631a0a224c2c7889b111e0c6418f88631a0a224c2e183210646140c3be877b1106221c60d872d1a1a0e1c1c88d090a4e14c438e8891100a1d6c1248cfb181a12c45c48d0f8bba17d2686c5c3083a140c3bd8883110e108c2478d0b110a149c2988891100a09242d88c0d07e62e2465885dd0e3a1d6c2fa4d0b887e2a743dd4c1b9136223c18c831f10c6341444985c30a0625c44d08d090846123c60d85f49a13224c2818d07870e13c2682c51f110a10fc3dd80b3153a13fc1564c1b8b6e306a4d4c5031136223c3bd8883110e22342e28433110a147c2988893100a163c12489a910c6340c18c8323064234143ae8c8b0bb617745c485b10e5a25c460d4b8987e62e22682c58f0b8a19ac60dcc1b09e5340e2c78a770ec21d744b0867d1a030d6c25d85b09353163c2e2831f035626a453b4cff8e321c3a5f9c17f17e533f63c3884499f733ac2d8496f86b625bc3c34cf987e2145c2d84cf78aae16b267accad0fc133ce2d9872f0e222d82678c5130a1a2c62677c13906b533b621f87ba99d726e42784ce9911e10d43dd4ce7886a2232672c43f111d338e23a83c099c308f45af4cd186b60c0418f8cd11089337e1b6841299bb15ac1e04cdb83260a224bcc50d0356163c4bc829a99b3254455d495f9112257a66bc9a114893356548896f06b532e628682490b1e32e2669c9871775334615b8862999f0adc1454ccd84922eda4dfc9bf082d332e1db8382999325c427a44eb883613ac2f54cc7860a0bd44224b7b85ea2dea04ec0d901ae051c04e4cc58cfa1b2a610cc2105de217a661c88118ce0bf4641882899830b344ad4cbf800232f636b838a830b06141414cbb94ca1d1252cc26d063e0a6235bc6b70b9e189c4598a590606217a52cc40301e202f452c4cb98b8606ac18f8cb8996f32dc1ad4cb986b613cc65bc66b0d9532d618188b299670e2c36c86e2996313cc27881a90cbf))) (q (q (ReplayFast.packedGroup 6 0x12642498cef0b0e16542cb89b5046a0c2c22e87e10bce02542a48419073e16d20cdc33f10c6171c0cb88990ba633941c38b19110a0e342fc87610ebe1acc33f8421111a0e3c0cd88928843029c55a85bf08413326247833f038e0e3405e835719ca2c644428c970ba20b640cb88990336224c1c7888d1a5212fc20b8827812a34720cdc33f19ca0e341c388630b9606ac0cd889b0c1e18344478895049214346778cc90d89066e19f88630356172c0e3838d017a0d5c6728b19110a325c2e882d9070e065c44c85d30bf21d743358a6f112a13d4284889106fe0c240cd882699cb0e3405e833f19ca34444464d2b8aa6144c26c4ce5871a34ac44d860f19c934b664e86569a570cfc1c681971132174c4318d290c4622542e680a7096a349e0d58d27177534a61c68ce5886a223a58ccb1904923392692c44909512c6658c8d249a4f261c14e4ce5912a0e343118ce49a4b0e34016833f10c610fc447860f1136171c18f8d25035612d625a88929a4b0e3419f8863032e22640e98d210d1a027c05389a1111a2b7c56c4c01980217da691c7590e221362690c1d313860a72044c0810112000268fcd171a3b0c2c3f04d17812a26c2689cc9d0535325e0cb88990b9e2dea502cbbb0b1e30021c6c33f10c6065c44c838d110a325c4028a051102344c44d85d3063e345c281852b0a4e147c44a8891112609245dd858f0aa6300268dc67d0b59345e5028881032e226468b87ba9a27281444087bb071a22140cb88991a2622442938d169a27344c0cb88990aa6346a689cd131a37183444a4d13940a22043dd81971132344c68bc9af198d345604884149a27281444081971132325c4028249067e218c1c688850f76149c28f889111262b0c0bf8845059e2dea502ca05192e20141c68885067e218c0cb88990b8e344c281852b0a4e147c44a88911126154c0d5858f192613cc38d871109b605fc5e888449a2727ac3dd4c97871a22143dd8531142d31fe4d08bba871b1eec1c6880518fe344c308888098ff226c68a82d7032e22645bd88811a2e31fc64b8d198c4a225263fc1971132174c63f85e69a2f1d3c33e8d1698ff065c44c82d716f6220463f8627111d31fe0cb8c7f113134561ce888105ae174444d81971132140c290852d0a52224c44a88910aa6189c44783f118fe345268bc5d11a2e14844494d178c4a189c44a888f07e2142c64b8a5e9a27065c44c82d716f5340629485d0978f14842e8496f8292024406a4525895a179a1cec197198e22621c6c7bb032e22641c682d5059e331c440438d8f763424447896f032e22642e88c7f0a4a224428181c7072a0cfc431819711321dec441888716f6220430886251136225429b85d30b8e0fc42a984ef0bce1d1c3a6874f0ea2268436e87130cfa1c2c2d985ab046a092c11c858b178e12645dc838d06de072e1ce81cb09c52f1e56c84bd0632156609283648a4b065c44c8d09111e31fc2e88503067e218c3bd8883110e14642928893112a172c0d583f11a022204308889b0ba6163c68a854d0ab2325c689884519f21cb439b86a913421a543c185f503a60cbc5e34d158ba6179c4d68a5e9a2708e41258235032e22642e9833f10c61dec44188870a9a156464b8bb9108a17d4595876102921acc1b283190f0531fe22c8c7f111534263138d089a1b14642e84d09910234060cb8b7b113125be0cb889912de2dec4404b198a1e145458c4c438aa6310a67dc52b112933d6289817f039d33c61908323136933b61b6841a99d3184444d8b0d0ba6163c2fa4ce78b26162c4da4ce387e2142c52f4c97832e22642ad8553104e325c4484cd18a421402655c5131885323e4cd84f698ff11442308cf49563146c2e849a38a0a170c684499f8a0a2c724c5c5c50b1e2ac219fc1971132287c19f495f884e1804154433f9102262c313888f0c4a2254308899f0f76268c44284390866222c44680b318fe1744213895f067e12a428c89a9876e1124652498b9102189444a899f0f76268c2e888810a3e224c4c589a919f5267e4d181971132323c44a8a1f11021844313889b111e174c21f888513be174444885030a62147c2a988051126324c2e1858f095a267a547c36d151d323e311888f087e2e8444249a3832e226415e8a1f1101267e4cf89a30be931fe16186fc98570b0c2e84bd188a2065c44c8627111e1164230888b0fc22e0604a841694730db426c4a1f998e0adc5bd49a98522065c44c85c90a4e22442a98531100a140c3bd88871102267c387871313421cc44d48a058c22226a4d4c58f0ba60cca4cfc4db02da05fc61f88449317065c44c84ef0a06257c44685c9131614c429388051122154c313861111362c342c785d30bea1d643ae87110cd631fa4c5c4ef12be2234442896f8c4e10cc447495f857a065c44c877d0c4e1844447842911360e441d1853101b220140a48c9308c21f823cec1bd055d12d626789cc854314244a941978c32223c4cf8197054221141678cec8543181444d861b110212d4431831f0b8e186430b8895133e065c447879d0f760b5c40282490542027c067896f02661f84513843911150a860cb879d0f7618641508395111e1df421c888b0852257c1c8479d8c3233940cb46558afe17aa25ac619133e065c44782c319d90a8644784331119065e4cf8619111e12d440282d70f76) (ReplayFast.packedGroup 6 0x2d5628a8b5492d325a40e94dcf856e34426e6c43f1251372e03681e297eb14245fa4cb38d661c5a52cc5c714b12fd62e581ab15722fd427a45658aee15946254223802e088a636c36918d930c62e18c3093e705ec4f94b4d86d232ca332c003169902060408664866730cc1994b1598a62c522d3c3db0b4d088e61a822298db0f7c636458d87c216324f9c51713e5009e00980269aeb0d9c6ba4dc9858a256a19fc2d3067d339e1f08ce697130f6c5c4419b802e066a6e3c5cb12a525e62e389789357170c4d54bb987be2ee21bec9fb06f932ce1ef8cb284cb0ae41324dc58a1a310a10fc367043d31be3f48c6e9b87071c03c4b4d857e2d3208bcd69022d370616085d0931714144c5466584f2199255bc507156d36fe1608bc6992f0b5c64b4cc3943e330a610c2f5184133b669d8cec9b7b025439f4dbb811e1d0a626c56b189936e641783c09b6f23e41e0439380420e4a1c8c021072136d60b381c29a5b143412481ce804f00a40138d2c9b672ad435985c09b631c3c26f4daf83f20baa6d6c18f0e6502ee0268031017603626d5c901078136a64258da78866214a6d2c8d3086624522d3c5a90b4d368e364835a9b4327d43994d9f82c607fa6cec43f08661f4c54e891a9b371b944f14d99979224c26cbcbff1271365617281f513c5363658584d28cbf163c2828d7f1b0a1c3c38983f312e21cc44d18d8d0cbd364e0d989e29b2307840c489e29967125c2498cb29b1f1d242f34d8d8aae08dc2d64d8b89ca104a665cccb0825362600e80210851361e38e875b17c136162ab8d7f13f2297a6c1c335054d06de0db8343054d3606209845910a135fe0c185571a3935f64b889a11992324453b4d7b8ba214a429083911af3108c4d48bdc9aef35a40024d7586de0dcc3514d738556047c1534d718faa1edc18287bc9adf174c2fa4d6d94160aaa6b5c9f50e8933ae67585aa937f26fc20c4d69803a007c1554d6785fe1f8a134c4cb115507960f081e504d135964dc85ac9ac7163c6ad4d618082040a6afca8910be0bdc41f4a8985f60bf44114a0b803e282a132c33505520a9c0db8d4104ca017408c8a889abb170c2c785530a0a0e742d683190e5a0a9c4b881a1199126b64d685e69ab719a43ac8c8a9ab3170c19085970bed0e762e985530739355e4fa874a9aab27e426d4d538512062c4ee44e18e9a1c4c2704ce999d20a9a6a8cbaf1251353e4a0860512850e161e883849a9b243c6a5c6171215352645382431065351e41f86051081351645282431061350e45682431071350641383649a7f34fc312861b128134fe4578617116534f667d88b50c1a22ba69dc6230c4e22ba69cc9370c4a22b269bc8a70c4a246269ac3650466209a699c8a51a63186c4874d2f93a218944f24b6796ce24a2695c54103fd34a62a98d1c9a3f171c6228657093217e268ec50509b5346651b81c499cb154c2e98ce49a13170c4cf4cfb8c2218944a14ced915218944924ce983661d12672c5e70b86163c3a38971199314142794bcb979632d665a8905086a240a65ac43b0862244a5e5c7c717961f2a64bc53103d300d40f445a79712169c29e4c93823202e2618c74f0cfa1d1c4d085050b1e297c25885f497a306f41554039807203625e6cc750f962dc621e890483cb078403781e496330c4465a4b0d8872244251cc7eb0781263e23c8ca4930b23e44c2471f8a460e3c280442b800a1cf4382801d085509ce38f800480ff05fc139807f0505225e0af8896910f28e4209488580fa33b2156c0af05591b4e5e6841286f326cc26f421f8c6a1b4c1bc421b843e086c279488382fe138a413c14d104d1b4636886e8904f04fc02e44b58e222cb21cec50514090e365bd82cd198d057e0af888f073a34220afc39d02be20144f78885087e0e321cec15f100a0b4c44082cd07390cfe4f785d10a420e44688419b834e068c31e419788a233b20afc4b502be22040cb850d1a31065e0cd815f11020cfc42286111136209c67d819b032e22640af888117a2324a413c15f11021dee16485d0867f209c3bd8895067e218c136815f1102065c44c86111136174c2c781ab0b9625e4279809f0e3a109c3ad898e904f1dec44a833f10c609b40d585cb02be22041c6888d014e0a6c356875b067e218c2e581971132189c674477d88f6253a3bdc15f0c4a22023afc09f16490e7e164828883370e3419f8885086e2234277877d072202f4688415f867e218c0af831f1136071c64b838d017a0d5c58c88850336222c30688950492174416c819711322224413841708320dfc1bd88910aa60c2c3f0847307820a3c266816d1586224a0cdc38d067e218c0af831f1136183c5b8415f871a066c445815f112a188c5b8415f82be226c307839f111d057e0cd888b19ca2c64442838d067e218c0cb88990ba619fc449838f02bd19fe5dd8421933629ba1cfc19b111610ec1c6419b9632221464b8357071a0cfc0e380bd032e22642e882d90336226c307860d111e225409c824906b61b1c388882708320db41bf8d2b1121066e19f838d073e065c44c8c97038e02f41ab85d105b217b40cd8d1f16190e7e0cd833f10c6171c0cb88990ba633240e3838d017a0d5c6728b19110a325c2e882d90ef6220c443838f1126109c0d5809f1a4e0a7444a86ab0d521ab431187490d8a1d6c4478c310bee)) (q (ReplayFast.packedGroup 6 0xc52481f50086064411a807301ea041410b854907aa15dc083892f126e21e40478b2f1585041611a8319010229240fa8043032205b40c787650dd903d60018073046a0c6404086ef1be629240fa8043032203d410b816d031e026c37680ff01ca095207ac073038e0f542bb83cd1216300c3e88df508762d3c49240c1886e235a040c1c70dde0f0c1058df3000629240fa80430322057407885a10182063c1078217046a300c2a483d5079a0a3c17282eb00fa03d40478df50692037402f80810f7a22945a780a1887622a2040c319038e16846fb80a10102136c38b871312c21a54398835b039e0424677810482131f3c56187b8820b3334093822281431f34483843b169e2482040c0810f9e24245a78be28103060418c80810f7221bc21d8b4f10e502060d580810d8a1b1c36486cb0d521c443a486910cfa2a4414a84d903a630d42d98279002a0e6425d40818b9606ac1ce835b01021aac38d868f15220a546e384f512a209e400a81090b120da4082408186b606ac38884d906ce0204354897115220a546e3895104f2005408483e10c79020638884d906ce1d241ad85cb03560e74346872d03a630d42d685b300260e642c48591027a1ac435983850976028425c80810bc6119c20085c08143004c2f38c990b7619443218661014200ba25dc367043e19040408c98870b0d9c2de82790bce020410f413d83562a4414a82791c4903061058003149207d402181910d061a04203824912d205fc42180c110c20c7c1ce40c1800629240fa804303221a0c203820b0d0225a40bf88430b9606ac6f986ef02da085c1e683d5070a15240e385a1041e300c1248df70bc20b94175831900e60d24083806f10ba0304704813d10960ea41c384f50e4225c44b0872d06b612ec2d94969860a215a341ca4903ea010c0c8820b12d20924182868292d338d465946ef94922892376c93710f224bc4e1885a8d07215c42c88430aa62b0a340c16d041e094c455817f108d198e43b887f1a52174c63f870e8c9b26843548b111c2e21fa31ac08f050d1636203830510ae0e744304407925a05fc42c437786ae38841828858827b21442a982490a26183c42a83f10b661cbc3888c8881831b045a7408188b2118c2a982490a26020438787170e261aa434a873103a600242d98e2d07e9020622c845708c6154c1248513053a03044b481d30d1a1a443548731052a16cc2d6801502120fd42c686ef01021a0c09e429d8a2606041bb8dee8183004c06087370b660fd437686eb1c5a193c31d8c9d0d6200bc1ff80a30cc1030600989610d660d6c26c84071c5a0fd42d9872d0e62198c31a864d005e030414ac29d0b720a52331c2790102198c01781090c9e1a0409e4e2d80261bb4375864f0c76327401780a3052938a63ac85f69c2317144294cbd88a21c52105c04303ea29241058e2d1c21082e0fa804304163812525c2bd1b051d8e2898de917e5082e52481f5008606446f98e2b19ba25142a4820b0ec6292a4c8c3d502051d8e11a8933121e25040e3899110be2f5c147887d011e1f5429d8e350ec632f403780368ec7217c5eb887d099e24ec0d58762997b17342e5891d12760e3c28f89ec8ec7217c5eb887d0a7632f44a08513046a074c71486af0cd6133c49d8cc90b1e1d8a718c60f125138a6062829c997b08d44a085131c5206041ca88c70f561a343548971099e24ec0d585cb152213d414e8c9d014e32f2714cac31c51264628981f502fe136c3898731099e24ec7188991129138d618c8a649c6725c44d089a3182a0e1c5a04e3189460b9443e8319138538be1618a92981f1b243988c0f06b5270e54689c3162138b666e85649c5707d40218e1098ab18dc62a4a4b903e292c5204e29899e24ea713c30510c929060018add04b62902712c10902092cbe40d8b2f10b5388e498893f0aa62512710ce21116a0c144304e218ba62eec502875904921c4469488aa9c3f200470ec81f1c370c144034cb3915a211c45588651966371270cc30510b52d0e40b881b10420e7440c419183222d0c10b4e178ba62eea70ac85b049220023b2c1f505ca0bac08d80430006292412a87649c27205412489249c23059410b4e0f887e1f5a706c5d31489382e2d08df10a22205a704c92910aa381e18288a89c0b059410740439492010a701c8a91c0310cc44f4cdd8afe3372021c04314491d9610a85770ec937fe0c789809bfb20544058433102537ce5248df30e5628926fdc85b177621626fac2291be937de6fb8df9125a14344974df98a12144c49b4df7902e206c2828818996709b46598a909beb094c1a940fb882603ec20c4df3899607d44df8df3082603ec1754df383ea0e0c1e88165155537c66f885130a2e234a6f8c92f0a2a235a6f7c55309c51cae1bd84850825166645a860f115104161f0865700920004395800904921662034c101020a01a40234b5386522d4a6f6c0030e4529260738a489bd7092c11c8bb89bc7378c1444de98b1e2f7a5f3c37113e507f60fe8be69bcf0e442144de5887e21a20fec2e503fa1d026f1c1650e81378607382e69bbf10a4211801d0bfa26641764ddd856e376e6b48a7c8adf05f40b8863a8ac715bc2b18c4a9bb310dc48e4dd7953e2a6a44cc2f31131375648e843711b5374e2e381ab0a1213d4390871d0d661d6c6e8ca6d1521) (ReplayFast.packedGroup 6 0x9ac3c68059077a0ed447685810aa60bd444b85e30b9e0ebc4788ac302da166a2b1c16503390b8e171886d0c3623f40e38bd70cc620bc2b182fd033a225c0b08a4a8cc70b8c43685718ae22f5a171c2e30cc620ba171c1c705220b8c47883af0a3e232c26388ed0c4e23a430d88fd059200dc1dd83bd076a0c4c5f38a39155e2382171c6111202171c30d88fd006e14342c781ab0cc620bc120855b0b5a1cb44b882e3199223b2331c571073d16d666285b082b70b943b4882e806f23e434180370f8a0b3c42786b10dca228a01bc3e507ce056c01b88f507c60fa447c86830b9e16d411a860d1202185c47e85d30c4623a435888a30cc6213c15b886d063e1a0467746e591ea185c18288fc8d6323e431288f48d0b189c474468391f223d43418ba111951a0e47c88f50c4623a41f283e7084610cc472468199ae1b12331c8f511f2189430b8661897223f232fc08f051d193e2bb88e48c83228c1dd83bd076a20bc1808307109e190451c464d832a08422b9cab50ae62392322ca650d85190602d8059077a023c51e828f056a0d4c6cf82e48c7b00bc32786588bc7286c36145c18276190a2cdc769042116460d582948b1b0ad451e458584ea2d4a2bbc3e507ce108a2b9c3e507ce25722b8c18f0d85159604f8b1a806f00dc47c4563861e213c15884bb99b61b0a01bc8f507760ef401b88ed0ae615c42b1882f06121642171c2e30d8500de47a83bd076a135401b86170b090ebe02d8b05099e070201bc3af11ea0eec6268565006e12ea1c4c17f03a100de0e38577109e0e24465852b135e014401b89fa8713163431288a30aee213c27784d507ca0f9c21188e50712188c47484970b3621b418f8dd28b370ef44b58bd68b231894451458d8c1a24021d7c8f50776203c1d78c4d0aca23e42c68cc1109d163647c85778c4a12e2271c305109d12ee47884cf0d8512e618288a2881300d44fd43af875e0ef41da85850787132c36143af91ea185c47c42e3861e213c1648cda844709e4051829a836f13640c8c40d0bcd056e21188e4827b16b42d385aa820b0b144fa40f5899e06440ad80f50c36228a07ac61b17560204001861b108e2274450877f00ee20a44568619115216842c78223058206cc0db80f50dca04f402f8319115614146bf81871b0a1c3c11b81048447186c456858f0c3222a40408847113a22843bf807710522194111841d09a20b8c1e184890bd615e445585051afe061c6c2870f048a08dc1f889a10cbe0cc465b410593420412111c61b0c320e4c4538e03075e14c424485eb07a20f341d3415b8322133c0ad8222880311d44c9415b82b618644748081109e016c02c85ed06ae10041a98a65060220ba200c3e507ce0b0421188e5086627bc465415b82b60ebe26882e282b701dc2f68081091218642f585490af20f641e883cd02d205940b582e505d603942fe841306ae056c1c8840108460dda0adc0030a620ebc04d810702b601cc6e5440186ae1004282858f0812090c6a2882d156e1c4c398883507e2297a204c5050b5a1cbc3888409030e20c455b882c8813214455b884a880320e442c8d431212248c46a8183153614441f886448733163c1cc8855106a0ee612181868733163c6d48399030e0e161c2883287330d5c1218d49070b10cc41643779b4a2482171c3c101ce05ac175422383220b8c03b822285c71814480422986022162111c1910102181443081e5860221020c3c557030d0646040885f11fa01dc41f84cf1276231c3d58003099605ac268893305ca0bac6bf85050632039c38783c112e226841e1830111662c9c19a8339129221f402f86270b1e2eec2fd89511252176c5dc41879afe14145ef413d831a14a40f2410587da32da07acd73036e0172040c2cd13e901de2678010808737a468e4011800607d402186ef00221e640408e3500ed020612a8577042901de02181f500221e6452084a30dde0ee410585e1000629240c8859b010201dc0c78bd70c5901de07a80770a92085411a8105115622b445a839d115d041670c855312d103d60b68b2f041e08d407a858d0d0101de6fb85e11c3e01dc1bb8e1881030cd40824077915a388445740118dde0ee41058df3000629240fa8043032200441298b2715ba08541078b3b0a9215dc1e6816d031e166c08283190672053403b810700fa026c019808110f2198c43a4081810237dc09e8857125e24b413682830c9a1a7a09ec13d10b62164430858f1a3a172c2e98b830e1d04f655c869f0d4a1aa44b18b1109c624241b888d4820b07d4021800304a6083c0c781610dde08541e68b3b1be634d411982e3104e01dc08380d301350206410881710222064401881b1002174c2e18d1d04da1c3c38b87130e721a9c3a685e708122832008c6ef000607d40218a65020a01cc00881891482085c07289908023000c5328043149207d40c8820b0dde020408280731be6204440380110aee085c0c783051001004640b8819100e0414114823506320f0c0fa820102ba37dc40d8795168609ac03a8165042e0f5408383051002023c14487b305b60044363835b0272042630788148023202440687110e92347426c8011030e2d3c342881508b23262082c1f51c0903d611a82551685020604080f514c9020604086ef041607d40218215041e15dc0c78e19115d03d604081c70dde)))) (q (q (q (ReplayFast.packedGroup 6 0x229a3b4c5c30ed22ed23ccc36306c20aa23b4c29f0b862b8c05085c50b8617b43b48627057a131c48b85d113be0e442118bdd0892362a3b4c5c30b8e171405e887710e2189c358c8731a220e3c6f240a18b861ac43b480a1121210ec642478d8c3624ea050c7690d6202843c6862712091e363b486b10b8e028443782bd17451e260bf855309b60bec38b88970d2a2efc52540a1898e022c3b480a10d62171421d87890c361e343ca83c312291e562dc817f0a26154c4b3478d878624723c4c7690d6210f431388d08ed30a7c2e285c3115a229c452843d0ecb0f0c44f40a18d620a7c3b288a5115e188c05047658d620a7c2e18d390b8a1d9448c890b087a0f0c46b47658c4a1ac2377c43d16d91bb631288788d6324345c586b1128a0a7c31088b08dcb155c60346c38aae24fa358c2fb06220c3c349c8970d0b1fe4331c83d0c9f00dc03b89e289c706f44f1429f860a0a7a1f1c4cf13c90a7e14f85c50b8616e4271864f128a24a448e893b0c4625041248bc107c60a0c33186a511b619244b1838f098e147c4998513179e2b1a1f1c07d01160f8a327c29f0b861904327861912451a0e03e808b0ae1198e2dc82830d263332330ca9f1999193e14f86190c8b133c3a546418b86365a2dac30113b220f2271c5c309c616d449d83030ff611fc23784cd189516d623e846d0b69178e21e88d88b6b170c30c8939099a36da2cdc6170a3e235a2b2c43d1215138e14f85c50b8e170c2f680bd124624a443984e30aca0c0c3f8848712262f345ee456588e22dc2271c29f0b8e21cc2e289130b86248c2f68c7516022f7214fc03708760c1414f830305de0c043f688971062082c39f429f860a10ec21f84ab0b8a171c2e185ed053e0c0c27183bf08e21022271c5650b36121c48e893b09c6236a2cdc5650fea1fbc3f384e3871e2f7214fc5c30b8a12ac21f830509c602f4209829f11aa236c2bbc4c7070615ce1e885ea853f17142e185ed0b72253c209841706da01f417788970ae60a7c48a891d02fe185c14189190d4a144c5f8429f94260e3c5e28d11053e377a2b9c27d0b72101c49d892d05061a944b184df0c2e37e22b8c4171211159643e886f090e1f7a271c93912360f0c46c44b9921a1fe424389448813243c3fd848508e6312a1f2c48708e2120c51c43e3882e243a1e1c4cf15ea284a02dc9390a5a24da01bc8f9006e23f402d861911d10ed62908a1680b7193c21988cb0b36016c2988408874f2adc4fc85aa86a316d41ad405982922d2a028c2b9054d00de47c80511146016401b868480b3014402c88a2806f00dc1da805b07ca0f8c2e9858f0aee23942198c8b11961d64298871106a223841d3836d06fe23b42a983bd8a0a13621a8c57706a10ed602d805111460b4c5e388f080b318444804051878600dc2d083bd076a17842c082f5060a0c241858889109e20bc3f5805b032a1e3402c8051051e1da417580f981f2085a02dc05b101d0fa61f785b280b7016c47c43e7858e269a1e3c1ab133d0ebe15d82e382920d920adc0f101d9016e3c6805b00b20144171884f07d20ebc47e861b0c0a228c1a982ef0602056c44b43af85c6213c1d784b8877701f455c43af875e0c64171884f05f6225c1878645105d0ebe1f4886d0c2224042e383e711e2071c1d7851f0b9e0b8c427826d077601441e387870ae6027c3e2814900710f1e2e983e910da171c01b857111d20f9c47881c7075e147c46583f1098e23b42a982e3109e05fc28188b90f121aac35786ad0e221d2433e875b1bde30442f385b315b20f1c6f543e787d221b4171884f006e138c45186111202174c1f384e999a62c421f3c4e90d1a138c451803705c6213c1f4886d0c2224040d5850d04da25e418c88a307d221b41f283e7013e15943e280a7163515961dd82d502920d9411a81d300460362274c03709c6228c30889010b1e174c1f4886d0356172c2b888e905c6213c13683e507ce1aa44d0829b19161592271c2e309c50fa62bb88e505c6213c1f484e911d10fa61f4859b886a1f122b8c2e3109e13a630c86270cc10fa61f383e909d224043028611132a330c47e44e98586166c47e85d10c3223a42b888ed006e186c451824907760b8c42784e9085a1d8c68588e089d3186447488f10a3e13a22cdc2c307760b8c4278037060a0bec45188970c4e052419a8a4b11d20d9411a859b11da357447881bd0d85166e2e885718a4e13a621988ca87770b8c42783b507760ef451c84e9062223f2274c3b507760ef451c82e3109e186c18188a28977024c16789af09d20a321a8c42d11c90b8e17188a30ae220bc1a8830911f90d461a8859b056e12ea2cdc03706a2131c478860512021864474857105c6228c4368c77112e19043e2813919710d4630289010c3223a42b8882f006e0b8c4518249038e0f941f388ed0a26155c1a8886d063e2d7c47883af0a3e232c1f885b30e5a1cdc21189a112c223945f78cef112e19043e24351877a0ed401b85a10b06016c02c82b717ae0a2c0ce816302c20a9c1a882eb0d8217aa2b8c5710b3623f430289010c3223a401b82e31146092402d805910da0d4c18f85c70bc623c428681ab18ee163c44b82e70cc623b4664871d0d031d6c607466393b21b0455245e3838e0ebc2e785e28b370f0c17188a30ae221b42f08037049201440e385a100b6) (ReplayFast.packedGroup 6 0x18145b88bc5132913ee0508aa3094623b4272c87f0b9624f45e28b06894702845dc84a3176a128c3ca88ed014224ac46e862716321ff44bf882109ca1742251cbc10c222ee44768bab0bc20c14187896510520d1c2518a0f054e13ec6da4bc18f2a02845834bbf8b92247a478c8f1112d2ee63ca80a115462ee4302899492970c644a54bb981422a8c583879581421e545518ba397462ed630883050b312e8e55185e11256189c3734aa397462a8c4a44ba38c0a38c23cac43b11da02845d18bab0a4e147c29587950c220c1469e88a5109e201a3cac0a10b6e20844888943126a24f42a987951b8a01f44134bab91da17425d1c0a11706174428185271746181430888b3103e24cc181817f145225943418347161610225d1c0a11042252449a8bad02fe0c0c3fe84870d052e0e4888605121d2dc649d85cb10f92d962418bfc96bf229c2e488ac96a7025c20c4b13923a172449d4afd95fa2c4c3ff40b791a231d405b4b4f917a14e446040b7816e284a5a1c0370e812ce664d843f113d2c9e01b87269637121c2f584130afe0e0a58cc0a1060622d2272c50308f6104c272893502fe1a0a583c43f11b92c162648daa80ef1ccc01bc03700ed004601b801084af00dc12b4af5806e33724bbc03712ed2bbe01b8e2a841700dc1054aed806e37ca571c0371a81099601b8264950700dc541463f806e18fa34ec0370d39199601b866484a700dc12943c1806e0f0254fc03715d90cf601b833c80e700dc039434d806e0d321a4c03706912a6e01b8aee84ab00dc12a4117806e045a531c03714c50ce601b833880bb00dc02e4a25806e01dc002497f887a2442476c8ed05a625fc512860512cd28964bf88ed05a609f43028a251493225c1778c671165290601b807713a11bb6376893a944b00dc4bf88ed05a618144808077144a28e601b80770e89289618289d0933f389c43e499193220c144cf49fb90ca172c456499f90ca1734453497f91da0b04050899e92bb133c39948ed814202f413e88ed12ba0b644bf861113872104187894892ff2574476897f112e0bec05e827d13860b62077c0ff020e112c07749c3814218444a4497f817a09f44ae82d9014225fc19d899f8f5e21fc2e58a7d127925fe05e827d12ba0b64308897e932b10fc46d499190fa173448e497f94ca0284399495d91da0af44b2895d12cf28a4459830f1051259644b8cc31831257601b88ed057a240405086e7068e01dc59c800492970c1465d490196321fec18287e28dcf1b9c4a448ed817a09f4476861b05b123f621d891084e72c3c13948ed814223b45d648f985ee225a47ac2f9112d23b62f080a10602351c05082ef112e0c0c476834711e300dc3fe80770e6523b61778897167225fa465c48707ca07e43ed48a39b2220f23b4c89706020c0c41e87f9090217ac2b5857f1b6e12844c940a181421902358c471090636da27cca4b112d02862e380a109f2189c465886489f3171c27c80a117a621ba050c5c301421ac430c893b0c4e170c376c30511591ac62e180a1124613e421d890880e301c403a81e68143170c2e385c501421bb41e184f91b7e252c40844f98b8e170c27c88770aef133c3a044f989f202842e185771032016c6e045778b8602842e385c50dda1da427c8dbf1036188c2bb44f98b86171c05084f9114621dc40185210ba20b4c43286b108f623a618187de8d63228c2e380a10b8617143768877017a1ac2451c4f90b86171c2e280a10dda17b43b4839511460e442118449097e2f72451c4f9014236fc451862708f6201c472c3030fb1228e6df85c30142171c2e286ed0ed202842bbc43f102913e62e185c70b8a028437680bd0826228c27c8877100614842e882d310ca15dc465c619060a21f22bbc5c70142200c2e188770a42174416983950b4217b42bb863089f3170c27c8627119622b430c83051275232e27c86270142186446585211c39232e6e086191c3922e6182881e89f302f42f685c30b8e02842e286ed11460e5427c881907220b04214801d1af513e62e185c70b8a028437684130bda02f445183950b4222e426a8383076e2f741e884f90bda174415e85eb0c6122e605088b90a42146440b48b98142370458348a38ed2232c43b47698ed2206446a886d858227ba3b4c7651b820f0c40547658a42147c40546ed9026245c6df8870880f0c4417d87f9053f193c44b40a18c821da4050829f0b861d94203886d1a72171c37685c51a6e17b431388a290db17142e188ad114e22ac0bf83c3113e1454341882f86221f8c3c4c473090a13345fe46838b72105c209807d06da2592203c7650ed2071c2e1827d0b6e16843c48407125a37dc3ca85530d0632f426d478990da0a7c05087690eca213c0e385c7017a16dc45c83951c161e2443a817f105d1e260e380bd01421da43b2829f109e21b445c83951c1600b4313878911c310fc49048b98c4e171c45c88cb8a7221a245cc5ed11470af42e8880f11130bec44b486d8b8a0a7c05087690eca213c2e385c3122e21c448a82bd0a261e240168bc5119d213e2db88ab02fe144c417c7950aa601f426d8827997a105a3b2c29f0eca209c3138b66904f2d9445947658b8e171414f85c30fd610fc3b2480f94960cd427f8dde8fd71e3445647658f8a147c2e887650c360af443e47c5913e186c46d47658eca)) (q (ReplayFast.packedGroup 6 0x70405085210b321ef44ea85d093f7035406d80b1006201724c8c2d71a0116660e0852104c602841828605142e1f520e0c8ed0b32070469c49658c1a183c492484f809600120e0c1c104c60c144b286050bda2a8c263830511b6240421c8cdd0bff02444df41c191da07042ccc2630a0327ec302830516e1070613188ed132217b42db86050c1a140426381c1100e22ac45988af0b32144c427855318863374389845915b514061c7851f0a0217fc21141c184c623b430281c095af03444f641c19202259c524830504160704116823105c92646302899092cb181456b48ed814223b43e98b5f057e25940598d9305550d3615f834c949b096c52689e29bcb121c68a4b5f91da22c41318b5f1bca02843e980b31bcd37a62648b189bcf0c0c18082ef0ff220f444b8011141e070c6694de591da2ffa5afc8ed12cb2ffc2e4495f887227bc3e0434d9ad20d3454d495d806a27b2476c2630c1e098c4ae88ed0c0a2b5c05982c312bd23b65af860511d92576050895d12ca1ef46efc2c31af5372e28f897f8872227a4aec95d0a3e25944548e01114d25966e5826312ca259c182897e9b9718141314da59b4a36ae2168439119d36964818433119930ae0198c2a9b3f00cc02e4c2b828e036a4aec2630c0a30ac56b426384c62574569cad30b86171c43b4ae9916a171c432495d92ba171c2bb4acf88a21164230886f195a1f7a3b4cacf0b8e171443842818fae171c3dc42638142098c14089470fa6170c2e282bf12722ba448d428185021da46cdc0b3085237044bec5210a620e423b4c0a11b7e350a140cdbf160d098e14088b104c62f344a385c512360bbc3b44263850222c41318bcc8b6b0e3c21c88d884c70a04458819f8c6617843d4827d06060c0417787f9107a225c105857514c6098c020897d042a07e458c85b5033d0a0614088b50b8635164568d39899e2742140c2811a7135061c88a9c9a7325944808967060a28e256bc0a10b711f263eb85c50f910a0630c80a11a820a043188ad71a862c1c059842917420e4256bcd41050228be55886308b7328bc3de42819a82028430b8d450502350c58380b30ba210a429b83a3004203640508d4315ae170c45a830306020bbc3fe88410b72226a56bc8ad06060c0417787f51072057c2dcc14714c50a066a286171a8234e456b85b9050235ee05985d11af610a22dccd411a722b5c2f085c5125610b45c142819206204c453891506060c0417787ef1066057c6b48a63028e2464289817f114e09242dc85d10a3e233c1b884df0e2e1a9c34a828105052b5e2e88ad70b8a35246c8ca9d1af713fc7174ad78f5e22d4181830105de1ff4420889b0122121c56b8a629a93229c181830105de1fbc419815f0122121c56b8d6914c534e60508d389a8b350405084c71a862c1c05989df1bcd2c1e58385c30b8a245a6a1c7d70b861f3a6a0c0a1058634e63de8c7f86060c1418082ef0f621ed43dd84a384161d0a050c0a118fe128a69ac56b1b6d128e2518cb2949309f45244cb391620c146594bf197e20c0c17787e0996732cc458488d923a0bec4464d0b921e0bec4454ce98c8a248a66ec8a5060a243a4e6c2ef1399335e45282ef11152fc644082f90fc502860508bf099670c0c18082ef0ff220f444b8c858416278a58cc475091236da132c2b904ca007c6c140a189462c646598c85014224e42e5887b05720d046cd45c99236172449c4afb95f629f21c0c4c907010b8617081eb041d334e1a382ae8813100c1f28408997b0dec1e04cb3894622c41828cb2997310d448d4cb389462c6464289390b92246c20188b1128a0c0c18082ef0ff212e441e88970bd632662bf856b1b6e12944c94c8589462ffa203c40710791a0e1c08412814302843418c7f8c2a2c62633c2f90ff531364a3860b12890e061c083c08143128c493843b0d06128c4868c4d0142128c3058946989b251418882fb061e2f063fc8897178220f260cc4c707212d4e34481b08d07128c458868317991df61bf877d16a5303e0de8bea8d071a0c3048b18966f2cdc4404c07806e35da341c68317e3128c5f7c92717bf10ec4864bdd9b1200125e7caed0e891a0e34184a311622f36182894497832bb44f1480585de2012341c6830946249c5dfc43f11b11a0e251868310392ee618187f0976b121c04b46839632128c13e88b1175624c453586830c0e24fa5d5c94f1747120c23884c91b6d1a0e2f084030946144c18184b90d052c6625180a1128d2c4e1c8842291db0c1458941db83b60eb23cac43d121d13ee4908ab71245128e05084fb0f2a128c47645198a321662476c9fb0c222b4a251c8ed178e128a27dc4a311da13ec3ca8b18966f29044144b198c2227bc6df839116be108c3008b3691fb01f40cb44fb894623b40508795116a189c28c88fd0f5e27bc27d4b07977e24f23cac30501422a8c3ca843b170525fe1a38cba8f2b128c47680a10f2a25fc3028bc716e125fe43f85cb178e24f23cac0a111da128c3ca86051b7e24ec2e4891d13de0e44211860119d11e564f78aa309561ebc27dcd7b123e17246df893c8947028427d84a31745146631384e58c2224aa251c4fb09ca1844251843b060a2292251c4e50c2213ec25188ed1c3602841828d3d10ca172c2e888ad0a32213a272c4a311da028427244fb894623b40508aa309f6) (ReplayFast.packedGroup 6 0x67c15f83a31a02096c01a88e50ba2077415580cd137d23960cf825b006a239212dc19f057e0e8c6b48d010ba227bc6b6852d06ee28040578c590866235446b839904b61c8a62cc2bf1a0227bc2e8852d122e38f439e825b8366096a500c2bf14021cf42198722980f25f42e843a3924e22c41d18bcd979a21721d1c3a311610ee62c783b887472174722819f1ada291c727419f833e1b041d14adf973220d21d1c3a3115221540cf82c306061fc41778301111e301c41a4a87812626fa529c093199d0e8e0cf86c1074523961c88a9d1b491d5662c8bd68d8335dc0b28bd68747067c16183a30d821744318851b17420e4444f8a9d0866229a360c3a3033e0b0c2e88755114e1b0428f8e008d830e8c0cf88e50eaa229c24b82c30ba2140c2f08d3f108e201c4568a430a4e22ac0bf86c11102177c60a87590e2234742a4898917e11b06456880702fe2a1c3878d1d1afe137c2a4882906da36d42f583450eae0bac360841891cb067c16185d10746211c45288e51102177c1378dcb0586178469f85d1115a163c52185271156294c45383fb1ab5294e0598a9d070e268c38e875b15be3052521c3911c062a7445348e5874622940cf82c30ba2372c45282c3013a139e21688a68747067c16183a30ba2139c318851b17420e4454e8da91be62394521830317b5290e6fa8305179d23961c88a9d123a0c0c1848e3889cf139c472819f0eaa204c16185d108661d92472c3a309ce2004402819f05861d546fe8a5311c9139e0cf83a30eaa0b0c2e884e709de290c429843318f9290e0cf83a30eaa290c2734ac986061fda521c19f0eaa0b0c2e8851f15920c0c5238bda89cf185c273885910a6385442d84971486057c2ef89ab0a92262471f4a878b1e35f2521c2c30c2e21646d48a530fba174442d858f1c2a214c3ba8503060e36d44118319068a29dc3ae867d0b5a15242f58a871485139e6a482c30ba2139c30b85031592294c16183031b6a1fd43fb83190492340a529cd690122294c6158db506860172273c6170586174429b84e715913526177815e89cf0c0c2738bdb88661f9a273c4871bca139c2f54ac9858635223aac2c317b50e8e0cf82c30eaa0e8c5174755833e0b0c2e8819f07462b243aa4e5d849235723aac19f07461d546d24e5b8872212a3aac2c30ba22a7456483908747067c3aa83a29bb728943ee47558586376a1d1c3a31cba1d5472d8e2d085a397e18187ec9cbb057c1778e5a8eab1d5472dc8511cb310b4429475585860c046038833085a20c21d1c2c30c2e1744059809d153a057c1c883a30bbe0c7406c812505de38543aa8dfa9caf0c144944e55899a105c5b2c47116c9067e0cf8d969c4f0c0c185885e994320e4317c011160506ee7138858833f249c45881bb033e024c0488e4510b9067e317819f128a0a2c6504e538a122cb2650c30510b9067e317828b033d06ee0dd8ca11ca3225c17a89449943243472680b3033e278c0b48ca097b702cc21480b30e0a05a415541bb8c5e13bc727809d816610a46b48bdb05560aa41c881bb02c20d1402e8d9f05120272727c90d1c9b10b448d406d8166035c06a806d022d18be458862f056a067e0cf885c9c0b0c1c2f58e051045392e3ee801113c1392618088309c8f0c0441e4e4586061fe2721c2ef10b9390626587048e33163c38c425b8312077c128825b00b9262e294852d1242262c4924e3f85e60bbc3ee4e3d922a0e6448c46658cca1d2a71dc18b0e7d07ee0fd89e28bdf17bc2794d6d81660afc6b64e398fde20cc008873c9c5316543348e2897b70aac5ed82a89c6f0bbc44b4db585ca0a9c116c22d1b6938d602f8a629c6300443a24e2b89922ff22b6c5eb0ada18ca0b3c1671c5538b642983030fdd367e00d8d9e82cf0abc0b382e4908b0bcc5f888449c570abc172822d038535de15a8d769c4f133c4f04e258602388641a8e1d806e1d2a70dc7af113628944204e179062384601b873e9c1317ac702c5750c6537e6048873e9beb28a442f8309104522e645c8800939b27344f04df3998e292442f4805900a2002271c0b309c632826f3c19313c535ee51c883e99f720cc64cc0370e79310e216890c980b062c4f14b7197b2146c3184b5f93ea278a58cc7330b8a1cf2586cc05128d2b6e0508e1110c1172618187f48b3336244b641c184161d2a050c0a10b321f4c0e08adb0b9224e42e185cb128e21ec1a080b316792b6e2cc8bfe8f93054c0a1805c8b33070405086110b321f246a18b0715a602cc214802107221e6659e8799067a00cc06c480f9292170c49d47c98382028430885990c4a1f244078cfb0fa2171c6bd8878959f10e446b480f8c4e184430d80a10b321f2456d82fb02be203c49587cb0b8e28cc439480f8c22186c0508599098e1f2456d82fb02be0c442e885210a062f144078a33159e171c46e87fd0bfe2c32567c5b710ea2b3c40185530e2a310a519c0b31465203e3088627101e0a0256dc0a112921f542e38d7b10f91f26308861b11da02843e4876905f60c3c0af8a4b003e2a0c0a98a9f1386171441948ed9292171448e459985aa0af4140426396321fe20e0c263038223b443d85cb127217342cc891a8b6b16d421149d58d6217aa2ccc8b1060a0c0c18082ef128a1fe441e88970b3214042f545998bd23262280c4cd1631070647682630a02))) (q (q (ReplayFast.packedGroup 6 0x103e0568501081e1fb4394867f0ff60c143ee82cf159628aa33fc31f14f61f7416786170fee17bc3fa8d0d178a1fcc3f38be7187117be2f7867f0b7a2a4253dc48f092e1fbc56b87f5087229ea56bc56d0c2e1fda394c40f0fda140405687290fba0b3c56b87fb061230e65bc87da9627063c39d4ad7859e185c3fb84210fea2f14515c4390fcd1ca63f68729085a1fba394c7ed060a1fec30b87f708421fd421c83c30fcd103e056840f0e52243c1828ad68e53103c0568c39092e28ac3948a2b162631b41678a2f159610e446a4c6d891e216421c86df10952c4e2478b1305ea3742589c4ef10be0b3c5658b129337266c6e34a2b860a0c04515883e987314042078c39015a35646f2830905ea31b26f2c85f12760b3c5174d59863e06ac6ac8dd182be13ec6bec85f0b830c242e04d598bbe16144c385f898db057c62cc4fb0b8130e61828301107e02b4515c2ef1472057a207c0ad081e28ac0af82ef15af13ec4284a2b881e02b427d88510602385a394c4fb10a51a064ef84c7059e2162207c681081e02b4280831f09f6185c42d87290bde06ea394c4fb0c2e1ca40dd45ef8d5a1d6c357866b035614342f78bba8e53216c18f84ef152229bc2de871d0eb637ea340c40f0a0202b46a480ad0d020c04394478789de2c4a394c6170d8720ec35dc03713c91a06180849719f6123c34086df060210e41cc46818ada0c04650456d84920c7c588858f0a1a1ab4340440f815a1404207815f0ada0bbc27d86688cdb147c4d746698c2e216a2b6c31f0bbe17e43b086b314ce027c13a8a9112c20924177835b024a15b472c866390b2284c72d456d811e0b3c06a440f8a0202b420784fb0c2e15b442d45c1904616d601b89e08adb06ec210c31f0b1e10842fd440f815a0c04207842d19f5103e18f83010ada10e420780370c2e279418f851d006e16d401b84390e45103e57e8837105a35f441c8617142620ec04f85130f0e1aac356875b081d16d63828b03178a147c56b8a128aeb00dc39a456d8c2e0c7c2b6803713ca131c581851d8a3a2c422b6c31f060220ec263872910721e0c28ec58f0d5a1d6c2fd4501815a02743ef809d09f61404421440f8e221a84536840f0505140618082ef104a2d0c0af44fb811e2862205c6df113d02b605688b08793102c334429f83561612056c0ad103903466518296815b24342168bc91262034462c831f121a1e9c46280bd123610e446c829f0d8a1aa41e4848f0932372c056893887932684354837714da24e454b8298853f0c7c099830b128a04ec179830706b6225c41e8235049224fc2ba829593c601960c78a2a804b0094032413b86062172068c7f9121a393440e80d10275091e331889682772514095c309107a0bd414f40d198b224342b6808f017a13ec068848f0b6a1264249848f126224343d388c5063e24e40d58509087202b435586af0d5a1c44324866b0eb617bc27984f51ab2165461c84db09be073c1e4824718d902b628481ab083a2a442c88279013e02b4212866d070e327427a897318d10346498890d0f4e231447b841d011e170449c843911b20e3c09586ab0e221404509828b107a03444f685030a3a1b0c5b0412b871e24c418f890d118a23dc047850114260a2c41e809f01a208f414c8c81052a09e43b0875912c21c441ad812b0276066c634850313d917062f0827d063e06ac28483771ba61c3c21c838b0dae1b6c35d8c69193a2a4435786ad0cd61d6c27985f90b2e177c2e0819f047a0c5a27dc08f09f5372e4d086a9071e296c04f8c809b372b84533456d8ada2f326a5ca39149115b640e8c59063e243442e8d5b0ada24c45358d4b1afb142458886ab1aef1a843888ab9081f103c26f4d5b9c8e21726a5c5011271340e1c78a9719030a645a08a6c98b3027443d4c3b88e2120c7154a7994360012521c2cf05120b940b189d094330b3c1454a0182660d6c1248d4a9317185c70a45c1825617024acc015002e0a52472cb270ffd14062808e0890c7174c62d8ce68adb37a42b64399873220b2332c82919020a3a023c1070bd60f6402344fb9bce0a3a1d2cb4310490e8e0c789e2873300dc39143778d5226846e841dd863e0c74431419383261c9a0cfc1ab06b61b243488c3b051d027604e819f03ba294c4a341dd833e218445a81dd06ed0796219891e83bb077404e82c30ba207941cc8acb074a37921ccc19f03ba0b0c04e809100da247c495843311b9079604e8091033e22d4161886103ca036a1bbc3030ff902760cf8911013a07746cd891f085a24aa04ec19f12220274495842d0872247c53c88dc813b0774360819f1222218445a81dd058624ac216891f013a0dda0f2c14703ca1ebc531837785de226a0eec947033f067c15f81dd07460e6451d8d011b7e2f641c8852d153a18c41bb85e112b63694491890511a2244c41a8d511316155c38d871109f50e8e15f80d78cca035a1ccc1dd033e0afc1cc801b0cca29f41d14665806a024c1468199137d0e8e0cf8399006a0e4454e8927006a36921ccc1dd033e0afc1cc80d78126035c146801d12b10e660cf8d6d1c9e249a0acc15901b107760cf83a303ba0afc4f78dbf148507760cf83a31b7e07746cd8913057e340449089230ba227bc29688d1124a262c1cc871d0eb607bc332888e855714b450c425b857e366c4f78da883bb) (ReplayFast.packedGroup 6 0x17846424269990a1fe20e0c3e107be17ea0c3c67d0b61051e2c78186804b051c05d400b801622a401281c104d221541678b99149d09a67038928815b0c7c05641c1804a002c45481c110aa0b3c56f82cf060e28f43f841c18bc20c0441a82ef0606223c0e087f0815b17bc2104025924e002e00580250ada09a445980ad145e0b3c423840b105e105a1b5c5530a26179c3398882815b009413488b3001615b4403809d10ca22b40d5840f108e024c167841708320f3c05688a706d6383420f8acb113d0dae18c8329110213ec587848c815b0b3c049836b01590a365ea828c883f1d74335851c881f0094403809d10ca22b413488b30016103c453841f065222044b3819f1201103e04e8865115a102c20c845b06da22ac0bf850909be1c3c207890088b7105c20c837f0722108c21481211a49107e7068987162109a6005856d004a09a450c884684d3009469c8025013a21942b6845b0b3609b44538807115a06ac2f8807d13a209a455c8bf50d3e1aa4258841f053517c60128807013a219445681ab001615b422d859b04da229c20c836d0be222ac0bf850909be1c3c354897109620a6c20f8a948be330ec20b459b900e219469c88a70bc222b42cd8d3e8a3b143c55944b18a1225c439c85f112a5116e005856d004a201c04e88651432211c22d83190652220428e807d13a2133c265816b115a22ac1768bf50bfa12c228ec41708e2120c631445b804a201c04e800b0ada286442388650a3a01f44e884cf099622b4455837708b514760128807001615b404e8a19108e219430b88af0a3a3954456498b93a21f8c1868bf1105238240fa84710e5115b601288b0881f22cc20783291102067c4b3440f84da28020cfcaed13a102b620b8419145e2b2c1e7839116021232055c30b0fb1009601280ad001602ac0cf840f1432217a207c30b14321f720cfc0ad004a02ac005840f0612067c22fc2f502bd067e27d819f1045103e27d885e86d70b3c56584bb0bfd02ae01289010016009405541bb918e174c1b540ab860a103a012c025001602b45238a190fb20c0c4004025837602b4005809d0ada0092054c2cf147a1f7a012ca1910a6210c3b98849109a125c18f8a4713161f7436286cb0d9a04cc35489a10e1629b452285fb0cd20a5c14c85db0bba164c12481a3015202ac5c484bd08be339c371863b007a0092394c2e50e520baa521c3d10b0506ee056800b037628660498a188377002c52380ad013a15b4421831f13161b140dd83778d520ddc570859093171f74099898b06b515b604e800b015a290c523856d0606291c53f87f48adb15b430b8ac89487291c4744a2b82ca1c9a056c0ad1335280635489a105322b8456c499b928a04ae185812b0ff1139e1848a50833f2bb44f040ad903a002c056809d148e217404984170d62139c498819f099a24e20cfc7f90266024c43d831f0a12067c2d2c83d01262eca27bc04f06a5139e0498ba3082d067e11e819e815b002c056827d060a389c3fd840f860209f441f8bcf1be5102e0488900815b002c5238e448017002c45280ad081e266c005809d10ca103c45983110fc6102c19488811482259a207c00b114a139c00580ad08160c6404e88650652201c3c085a5081e17cc53e88ad0a1a21940d5848f1102290c4238a01096213da500c48f04da1c843598ae70535103e20e800b114a102c18c809d10ca0ca44408807065e0cc43c0840f0efe227445081ab0b1e143421c89970e5a28042d88b49188d28062c783f307da196460d86d9182a0e2c64749978b1e265a205c00b114a102c05686811337211c1678acb12fd1a0645983110fc6259c5208a488a3b17bc28e440b815a002c205867f908e198e16786518f0226f22cdc58f14ee14344cd445b8d3e2ae2205c09d015a002c22d880710ca123c24b88a70b4a17bc2cd840b115916962f08d3e8b3710e4452445b815a17840058d3f0016027443288070f021474207ca7d1159002e056800b081e0c0c40082cf08b512c61c3842288b726f40018726881f02b400587d9081e13ec400440f8016103c3ec4425952e2962207c00b06021ffc13e8b27100900be21c880a801702b4207867f001600bc185890e805f0c0c185885f059e0c2c21c8acb11b5002e18f800b084a2804365867d0606214416786170ba2242c01785030492242428f8d0d119a241c1f885b30aae2e4441844258016125c24781330606185c0178425059e174422d89370872166a22dc303087204cc18f824906b61b2c33e82cf0ba2140c22d851f1bda26f222dc2cf11aa1a0449684b10b66155c41c8a1b1605109618f885910a638541ad86c51b96396a017c497091e0c7c2f7885b12320b3c0178425004226f2017c2cf003a26f2005c31f0016280436286c70d920ddc38886911212185c48582490606214416785d11a1a0a24281851f120e05b446684df07360752005c3030c2e28ac005885b126e0b3c21c859b0ba1002e181845b063e04cc05e824906b61b1436386c90d9a1aa44d086f30d221c2c53685fb0bf210b425e829907c2162c2d285bb0bba10e41f983ed013e198c167828b051201f40b6841103aa0d9c00583b30ca200ba331c66310a528ae210885b060e0b3c5ce883a8cff103c33f80ac8e53046c076467f813a0c0c42182cf0ef20c1c53c88248a0309242c78bf706b5)) (q (ReplayFast.packedGroup 6 0x100c1f2885502da2f5c439830912522ebc0568af0816f232c4aa89290bda0d5c20183e510aa07340b68bd710e6185c49280ad1246232c2f6835708060f9442a81cd02da2f5c00587cb086210f405b891292ab232c3a588cb0b7220d401b845e839b232c2f6835708060734494845f06ae17b44658403039a24a418485ed06ae100c46581cd125238842dc48cb8bda0d5c20183e50016232c21d83570bda002c3e9843b06ae17b40058955059a2acc3ea82b70806185c3e884391796276c3e04955972e25525a1c5b5198d2cc62638db4956710ec2f6835700161f4c2f083570bda2aca58bcc1d05112c3e184830b16f62bac4724aed863a289444b49558bda0d5c201843b12a92bae4ad8d5295cf1fcc56bc575106d1be601b86f895a3132c4ee49e78616279c3d84955839a2acc4aa49e786122dec14589e70f692ace00587d506161ec43ea830905ea1ed454bc15f152b00dc3a14a7f9bea29ee18585b58b6a1f72528ca390ff5279e01b8dba89c30dc427085e692ab002c60948cb88761eda0e6ca5113ce232c33b8075039919de18c831f063a21cc0af895505c907364f388cb14a219dc0058a7b14fe21cc40a823d179610f421881cd06b6030c0638a95175e1a3405681d51246144c57541cd91a21b143648691152a027c06281cd03562d5a54ac9a10d5216444918c75190115e6346868f0d5231ac5004489891215e253fcbd702ca1d2a53dc815106a185c5cc89251c260adc43980ad12462f2c21e843118ea131c490851314f60d6c06180c703aa1a3435489a1190129ee36286c90d5226843488c81018a075253bc1cf03aa2d8c0d3802694a3279c4934a4583822d8c50085bd1a3d255615b8bd71ad2255251fc82516861f7a472c8e50fb128be5a28bd6940332745b142b38566256a4fac2b316bd279e21d867693af177c2ed85dd062e1afc1d948cb8cee0f945c94677801619dc3e886171195261e3dc80ad099e1f3a33bc3e51196002c3e587b7179610e43e08a3b0f66261c3e689d70cee2f5c4edc7b30f7202b429c87ce93af275c1b68a3b0f66333c3dc80ad0f9e147c1c783aa93af28ec3d987cd0a26092466787b9015a1f3c28f838f13da008c5cd49878f66277c15b8986931702b43e746778a2609240058285178a1f3c02185570cee1ed24c3c7b9015a279a465c00b0fa5088611084f28947128c403484588761ef2417c57f17f915e62bc85ea87cb002c1f288a9174e1ef231ac881094703d44e843e587ca128c66e45b986161fc2251c3e5001616e421d8e5687cb0f9472f83e519ae128c1f28e108be3177426f84db0aaa2c5a251c3e51c9110862b581f904210f9621083e5060220d418182ef02be38743f843e58876108400582ef02be0c0c3d8830107c910860058bef0fa50f963da85e109450f3e2ee84930bf1082e18587fc83c736b4144419f86160a2c04787fc8017002c45a819f12920c2c18482f51c361ff20dac00b033e1b9a03bc0771081067e00588b5033e21840da82cf09f61ff43998a1b060e21020cfc00b116a1784181830105de1ff40cf8840836b002c4a3419f9136082c399409d831206d40f1402581ea1d2a005c0250016027442a82cb1aad027601288a9013a0bbc447409d804a22a45dc80251c4a22a203ac0810e95009600580250696009403a8847013a259c480819f1491027603a8025001602741e788a708420b5c1da8617180e0f9470143cf804a002c21082d7079d108603a8025148e262a03ac02500160d2c03a84210bdf217c18587dd1afa331a210c075060a035e4808d4b12cd01d6012800b013a01d421082d7076a185c60383cf07ca035c6d4459b97b61fba210c00b004a01d4210834b81260d2a210c775148e1f74422830710463814238848317da15ac0fc863304ba2cc203ac0250016027403a82d7076a185c60383cf07ca09f41818a4717b638b21f2c2d700e300d42988abd075a0dec03843cf980e27bc21184291a02048425482ab876e11c46524075804a002c1818301148e1f6c5f88e0911960f942b5863304ba08440c4873a804b01d445280250016243c18587ed060a0c2442883cf106101d6155800b0b3601d21e5c90112ce289452442ab801601d4012843905560f2c185800b05ae17c42f786350eea212c01a84210c6117be2f785f0855710e4005830505ae236c01a863112ce0aac0c487448c6b023c0ca8ad08be31f74040873a8bdf13ec6fa442193b60aaa205cc0708450f2e42f80810e8901d6012800b116201d4185894480eb25143fc8309107a01d44eb87f9079621721e7c2cb0797065431a40758c9e2922012c00b0796102c1e588a510a20c0c00583cf05ae185c5e383cb013a1fb401283cb0fda002c1e782d70c2e2f1c484890b10a227bc2e88d01119a140c48383f11b0a20c42108cd680e30fe402780751a3201c21e5c3cb00160f3c2cdc2d713de25fa2b6c5110aae0fc45ac43cb879e002c16b809d08722f1c1e583030a3a02044f787228a3b27bc42543cb88720b5c2588a3f079512c64f787e687970b5c30b8439004a27bc1e5884a804b0b5c6d2839300490f2e16b89ef060220b42108d48804b00d42988abd075a0f2c01283f888430b5c2e8897d085200742f0841f841600121e7c8b1079e002c207c2cb16bd0f3e42e813b1c8e1fe41e78e3688170b2c4fa873e879f) (q (ReplayFast.packedGroup 6 0xc5c0af832516fe195c2bc8c4e862f144c47d88c70f560b7413f83210d1a1a3c4d08711174a15542ab89d7062e17dc35e85930c710c866278a7684ff1fec0bd8d7a83db10f446d86c513421aa42188d03123906c642f831f10fa031e15b8c228113004c1ab87d5011209f45148901147237ca061cb5b158d0226009885f059e13ec3fd8307162d004e008801307c501ee35d87f680930adc5e28bf88027117c2e980110492004c5ac8513098e23aa009c30501860044277807b06120bd40af8089098e0c2c57385530ba60c2c12485131802162c2c9827f0092316c2f38457018e0d6c093813518de1be443180150026005c6908776818f144c36286c70d521c4414e80c712b21dda063c2490a261b2c33e85b30d8e1c4462086c90d22174c60085930092179c22b8c5b0b1602dc255843d07661b84371868b0dd607b455483f48093144c12487530e9a258434a871306b631040938135018e074c00b80490d1206c40c3829d86ce136213fc51304922094415876f030e316c2f384570dc60ecc0f6835b024e04d432141ed8a261b1436386a90e220a74620863b014609e414c41878e8e1d4c35489610d2a0d6c6278127026a280432b40898022030c03d84c70612061c2a98857011220da0c3c29105ea057c18485d30616092427780b70956061c42487731bea1f7442b85131802162c2c981ed18b6179c22b843d109218dc37487730eea092471a89b507ea049c2d98cc506b507b628982490ea61d344b0871306b63104093813500922d4c13f4187856e2f5c5e2816d15ce061c1cc87e6830f375c666408997ae063c39a407b81860c2c008831d063e057c1848a3f00f6154c0c3407b830e0c740af835906120c8c190831f0632174c185824909de02dc255851303da21243ba87731bea1f740448c5b0bce115c71a807a8113144c3a9874d04fe192c38981a118820abc0d8809f0d0e1a2404480490052032213fc5130ea61d343a786950dea1c4c33e8c4f03a631042d980290df6195c2318375011200041ff841083db0adc1538bc5037a10f43914187898e0c6442b82b7054e06f439a40c381860c1418482f50616057c62c80e38fba1f6c1678b7881870c2417a830b0f6a2a5c3d8407b86420c8c32b8697063a09246788ce7181a1cb4397853d0e2207b2008c0b709560d5c4f48011103e1eac46388fb0f5a250449d8249015a14342c7887d056e0b0c610885f0faa057c6fa83031202252c13f8a6300be030c0d4807b024e0d6c1a886cb078a346a061c4f30e42258434a835b018e074a03dc2490a1a061c2dd85bd0762022c2c786570c86196433a870701c61114141856f0116163c218849f0a0217ec3b080c300f5111634f89a1088a17ea0c3c58f177628143ae83c5030d09fe180858f0a1a092405b84ab04fe176c2ee8a630c6e1b8402f86e90e4a15840d48657024e1d041a845618a1a2b3427985611ac909fe180858f0a1a092405b84ab177628143b0875d12c21a5433e835b0b62049c09a8baf02fe05f40b8827f0daa1bac32b83f5035200b40e946d58daa00042b083ff1c51252e00889e91282207c49d80ad10fa0adc42f8c2102be252c6fa40118022117e185830905ea23940af401188be27a4008899f18422ea46fa4baf8a1a092469681d503521bea5d4c15f060a0c2c7254b7b8432085c0f9826a8df700a401686fa96b330cc4c68c348e8310f41fa4011856e004418587f506120bd441c862f02bd00460568309061620943ef82f502be00443a049e993d22d6440f8941127602b443e4b5996b227a45bd8e19133f0d5c5ea8357015a267c4214b7b96f6117e18587f7061220ec22f801113c92e5e3e884fb17952dee5cb830b0fea0c2441c862f16f52e9e18584fb0fe92e5e12480ad0a1a0c244128b97130621d25cbc553172e010a4f4c9e9103e2d6658788b893d30d5c4f4893b17aa2d265eb8b03031e0c2441c49e993d2250470c8c7b061220ea577ccdb13c927a64f482491842057c5a48b5910be2bbc4ef853a95df0924610815f06ae24cc1dc8763107e15244808aef0e892d6658b89db1266321c29d49db8a1a276a5a4c2491aba0c2c1848b49174e277c1828ba896931d543f9883700221cd24f4cbaf16b22fbc3ea85d11842149c0af88db13d201b45a449e990be27a43a2803714512fde1ab8d7097df30840af8b5917db37d41828a7a97b732643f74baf96b222e45ac8baf10be250449d893305de2f6c0af4acd99922b3467a4bdb877220fc1ab8a3912012ebe5ac8357175e2f563768858975f2d6470c8ba7849235744b44b5996b2333a5cecc7910752d665d38b59190e1f0446d808f06161f9a5accb590f66207c04780aa96b337dc5ce808f175e0a9c18c8b59128224ec499824913b6307a5accb59179609241ce8bcf86161fca5e5c30b0fed2ebe5d7874502c22f5a5d7c30b0512058439d4ba7816e0e545c48ba3011e336c39d830b0e892e8e4f387d4973b1f543e887cf1cba1f325cdc03101b52e461218cf697131744311853696b30a2c0478b5786161fd25a4c42f12392bc61b484f09567058c17249db82f6155c0214199980a20720c9c199032525562848b60919705844f143a3904a286c3a041cd874620f205bc8cb124e17b41ab840307ca232c42a80b700eb01d440a40b79196249c46581cd016e05ec49085ed06ae) (ReplayFast.packedGroup 6 0xd6c1218a5710790d660d381fb0d2d0d162e386a91342328c55a41fb81da17b400885c703f62b4a0d3c1a701da04364fa881c81db03b4023810d016e171c5e943438876011a086c0ed00da04342e3861910f504360768011021a21ea076c0ed034e1902076c5c1016e069c023806d0bc202f420180ed112e0bcc3fc84811b8503b60d389390f52159c05b806d0d6e10741ac8345068601741e280ed0ff212042f5898509421002076c7a901e211a42f5847d08da36dc0768aff00090f1602f84ab049224c44ed86850a1a163c0238249025e10f41ad86c50d9618b433e838b0da20f121acc1a704920d642b046b7834e1a5e34c80468acf159c2e0c1a717fd1636649879d140e0aba2b3c31d112e0c6405b81a706b20c640d382490ac324e449889db107a12265328d8c86b301b41ac87f908d217ac23e846d060e36dc585883c88d315ec1d1c30710790d662408de10912159c6db41a7808e01b400882b70b860d6430c8bc5034e2db21acc61917c50c962a9835880db01b429e806d0b420c94050885f061617043ee41fb900614844ab406d80da168419285c710fa10442d083250b8e01b443e830b061228fa036c5a1064a170c6cb82b71ad201b45e281a711b629e4184882c834f10f4023406d8b420c942e185ed1692203a023c5ed008e02842e185c7034e01b442e80a9908621646ef8ada80db01b40d380470b8e17b40548ad310f60b3c30c8bc71a1a2f14439880310ea21a45f383a28153069c02385c30bda11a436081a680db069c02385c70b8602842f6806d10ba163443d406d834e011c2e385c3014217b4054885f1086216456d82c301662f44036856106161f72054c1a7008e171c0fd887d061602a20fdc1a7008e170c2f681fa834f011c2e387b901421edc3e982b70bda1a5c30c87cb0872069a34bc04701421edc2e387b90fa60adc5d144e39272138c43d458d83f611a658684e3127107ee6ee81fa841b0c1c60f41fb974e203a0d3cd430fa62f143e0414b8c9e391a023c047034e00443e987f9112e2534177885d011e2eca023c1a708d202dc2d08325002217b41ab87d30ff2011c3278d5a808f12040a5808f008e0b942f5828f0c9e07ec0b18d2a808f023c2f58107051e040410680e509ee011a26bc2f3112d069e181801108d221ec207810d815a365a068c9a10d52164c0d380d082172684354810d021629b414c440f903a1f4c207885c89831fe42c6885c88d3135c26084690022225c3fc858d1c85135e2d084d68d1709044ed40ad8b8602b2150c5cb05410ffe2e183fe8d1317346d9467785761e6233ac5c31a4d010e28280428cdf19dc49543a78a160e9a31fcb350c7d195e1978b768c6f170c4cb462d8b861c622ddc5051b0916d615a8288878f170c1e34579857628ca23ac47513b115be05087828ac3023c4f0453d86ae37ca29dc3951c150f4e1e9838289af1304192801108d217843fc858d10ba321472344c188d200441818307107a217415a8b7488d300443e943f5894213121e2c5ad0b620f141fa44639b2a20f209ac135049a0d6a22fc30b0d09115e6918bba888b0c2c1848684884b0b2c51e895b0fb5107e17a87ba88230bd444b43e3857e2cd454d432186160c2419087f68763031c4494399802204aa190c2f5064220ea192c5ed00220d5c31643218d762252044cb130fb5004605b8619011200441828c248023004404485290ba20b344fb41758a7e134a044c0b70c3202240ba41db8ebe268a0bac32102ea38644a0417586420d5c6f9832102ea25a44994175802202dc1928bed10be0e640ba893b0a4236fc43e843d11b62f140ed83b1086217ec48e87610d6610920edc587086224741c786df0e3e13040ed43b1891e1b7c33741758732022c46387ab0022163c1dc883f076221f413683e3082210c42fd87610eba10f435386b30cd60a0c0c28299134605d40518cbe882317742ed85bb04da14142c7808b11f6231c05b84ab091e10c448e853b072a0ffc34f86f10e1e1cb4141841f0606155426b863708d2104220fc4d90b5a16ac1ba824d18a90ffe3548719170a0a621f1c26d17761d843ae86b30cd60a6455a89a3013e2c9448e43b189de370435b8e310ff50e66008831f10fa21b429d435986e20d4628884d8864b004419282d717ed0c96008835717da217c5e3893b077220fc7188900864702044f243218642004218bc2cd062d0c861668d6b062f0c24575427f861620fa008c0110c3202da13dc7d113161ee20f6c68f03a105ce2da8df4824f1acc04f8590818f32843fa40118022022631180b680270c24411830b168500460088013103e250404480c703da131c0458301107e09243d688fb118e1eac05b840306ae24cc3ca851311b60bbc0af8901024e2b1c6278023005205cc13d887d04da2ae44bd8b62824f05fc289808b04921a34347869113421a84388807f050616f413885f718d218ec2c98da3024e314213dc3f714c507b60638013063a057c0d8c7ad06ae28a420f890082e7147c1d6838f0cdd031e00880130ee2004c008881f0112217c0d880c710fa2504124817303da0d6a0b9c0131282207c28980110112217c0d880c710fa092447d88c70f5604bc0938135062e1aac35786ad0c921d6c627832102e609fc0af85df185e195c13d80008643144c1248bfa862f144c47d88c70f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x111421f8bb910a90e0e05e8d89168a36245eb8382862f16bc2b2803d062d16d630c80488b5f233401e88d68ac301242b0806c87cb17b41f288508acf0bbc42d4437886e1fba222c4451095158630c83f48a7736242438b1b000a17ac20984d11485111618187e682e7345c3fc40a993021fe202dc43f124d01260248e51009211144a2404980da016c044805b0886243c024806d1baa306454280a902e5110e01e86231281016e02d804900da16641fa405b860a016a0b9ca8509921a0a02dc04900b60e3453f82cd1a01016e208805b009205cc184830b0885146e0568858888728fc26380c711ca02b4311844282e70124184830b0eaa05ca236c0a107c9016e236805a89eb336c3a5446d80921044182846d0c4611f44288309061620c43f680371b7a2a9223ec03d0022171c43c446d8c4611b442882b70612260c418446d807a216c15b8aee8113373446d4049811201240d8c1b11c6d11a607a800488cf06846844383970e34420c3c7ff144a1f62044c305009301b405e8049030e022442f83831a2228c41c843838bda0d5c2338d17041b08343fd41878112236c6ec806c8113022442b804911a601b44708d17179d022617a889701120c2c0b9830b06122c3c16688e481130bd444b830b06120124036808908da362423e818708d21f9c21f87f0830f174c3118a3f1a2e37c4221831f0b8e1d9c3f287db0fd2154c1248c010b26061c2f3845108260f4c1c1873b07a2063c0fa821688db0c2c0b9830b061211b4271c4e309ea10d470e8a4e89eb10d43f844e397b620ca236c30b07fe10dc23643ff9a2e1fba044c2f5112e0c2c02485ed07fe022424fcdf508021f72240c9a90951100601b8bdc81130c2c184835708ce2f5c68b808887ff0bd444b806d0616012405e83ff090210d42004481861612040b9830b06120adc0638c0f155e1cea240c1c7061613bc5c482b702e511f66ed8df488db345c3f34469812a26fa221c44310b5119e6bc8b710721110e68b87f687ff214c1ff87ee87eb0fd44688435119d100642a87f107ff0adc55743f5887e10dc489404986ae01241f7c0a100223372024c04900b70fbc02d890487df1bbc0364317887e241202dcb6900d901263118049062e170c02d8851007a216a02dc2cd0ba22f1c484803d00b50c5e0088851062e243a024c06d0c4601241f7803d17f10fbe0b68851121e241c408817b10620bd4185888b0fda0a3c1e2c0371b79012625583c50b86171c1f7890b10b624dc024887887df00f4466890f120e20442a9866117490f16008885111be22ec466890f120e2044485853b0ba6154c666868d0d1e26843888749182237bc18485e706de0c2c41884670886323456c831f10dd09a63d483b901c729f449c406d80da038c42e8e37078a01b4071885d0bc20c04181826910790f16071806d179909364a78930815311dc2648c4a80db0f14071824d00da02a41ab80a10bda06d418186190ff602444d843c581c6093418280a98bda0d5c054800b0026186442f40a98bda170c2e380a886872fb4663406d849a01b4050801106ae17b40da830506850e6641883599c221fb2036c0e300da2142126c0e304990a0657085fa84f725f4688424d98fe1eda0fdca950f75038e13e806d01c609343e982b5121a17b41ab887b0b8e002c04981fb06120bd41858bc0849b0b3c3e382cf049a1f5416687b3056e1d0c13d86170fa109ee2f68281130d0936167830906161ed43d88dff0e8507ee4d2894481c7038c13d827d00da0932071c27b134e09f4036827b03f617b41ab886f0b8e002c07183438c32243a071c27d06120c2c51e80e284f707ec13e806d0f8e1f4c13d899d0f6509ee3dc831f13ce1f5413d87cf0c2e1f441248d0d0ba218643e685030a3e1f2c3e083f114aa1ec4099835b0d9619f42d9855716f909ee4f387d50bda0a04277861704f509364d3890c83f735a44de41ef8e9a1c4c5d241a785ea1f8205bc019002e13d2036c5ed016e170c2e3806d10ba1f4c2718b0c80db02dc2e385c3007a01b43db885b108621641618ab080db02dc2e3806d059e0adc3dc406d816e171c2e285c3007a17b403681a703de146c5ec41ef9a862c1c5ec852b1a81069e3e88919126e36445ec40b780220e644a28011016e00f40a5c61d127d03b60e685b480db21ec5698ab110f1011e48e80b30fa900f601e80ed1c6d00f601e8047029601b2076c06d007a011c07680a10297217430c8b9281db03b401e801110ba052c3fc40ed807a01b409d801101420d0c30c8854818b151c0b584d2807b00f40d381fb17fd00f61ac841d034e07ec43d85c7016e0c7c02388f70f4e01b449c803d0ff2120421e80c5112e07bc3b0875d12c21acc3358135129a0c9c2c281af0c861b6c1c589d9134624c2062c7f90902163c18f86850bd6090c52e80ed0ec21d744b0867d06b616b42d781250a0a0fac062893081db163c18f8bbb0bf616f42478401130a24c42828b9107fe1cb2062c3f5130900f6023812f01e2069c0fd893910f60c7c076881d017a100c01e876112c20f1201ec047025e03c42c78359083a069c0fd887b0b8e02dc255831f01da207447b88c50f4e02f45dd85fb0b7a176c2ee846905320a5c05280a3018a06b40d7849f0e021bfc381863b0dc218e401e83ef049a04d432e86cc88d3100c35486c5078b) (ReplayFast.packedGroup 6 0x23a4421412780f636244b6806d018e029c008804900f629545f48617015a02f42f68d11071e059c56983871bee0774068824900be33bc44b86c50bbe1aa44d0862d0bf2366c43b40d1925e21e4093893680bf37dc2f68ad306ae092467786c50d921b2c36686a9134218b4348867d11821e7c43b892d189e0344522805f005204dc53a8561154200ec2a4883902da2dea0b3c321124902b6008807b0092029c30b83c3015a059c4008599009201b405e81c11c6d059e5158bd6815b01ec2cc806d018e0124053807b0c2e004405e80ad030e059c0e088970bbe159c1248cef0d8a26841778dfa838336240e084870e5617ac002853f006e160a0e0c1c109a605ac04b8d050e5107061df85470e51061e03d8d89145d02e60b28b02815b0c6418e820d112d01ee024806d017a0d5c056807b05b22f1402480a7002201b405e80ad00f6185c063849b07260eac0e0831f07d101ee056807b100a20043b683010606061a03dc0b9098e029c30b80ad00f601b411383ff044e01b421a8513044e029c008821900da092467786c70e2202b44298e2d02fe121c36942278172031c322421980da02e405e8319063a225c2c682e68173031c02480a70022185c03680ad017a0e4c1d580b903821db440088171032206c1dc87ff06061f645128804838337dc2018167038201ee42d85670602225c41d830300f50706024839500da092467786c50d8e1b2436589a10e221a4433e8435038222f448b8853122a2eec0bf8c4f181a17c20b3c9251c26248c42a89210ec6152418189890fe102e603680bd06320c7444b82e71926059a056c049018e029c03680bd0bda02e43b4849b015a185c13c8345073a10d448c84c7086a092467786cb0cfa1b2434886c501a2268435486cd122a1e4c45e824902720d5c2898c4f148a017c014813714ea1584550803b0a9220cc0b682170432089c135439d8c7201b21a2c06d018e126c32280ac84f30c7c2bb40ad814e185c00880a714aa01b405e804900220e4c1d585ed01721da40638be9068a07741ce80ad086a2462056c249015a33bc477891711821e7c13c892c873b21c443c8877092e14021a2c5ed0ed2244c3cb88bf11ce19bc4928e13124221cc13c835a8643248c056887283bb0c640ee820d818a0b92008c0c7014e0d5c106801107060f92106c0c70092029c106861700da11142f0847d0a7624144378d4d063e171c1248cef0d8a1aa44d08d028023012405384450bc20adc30b89df178a00446a68907121232343458830802300f400885c3126d08360368cb5018f1864053c357018e1eb405383cb10bd029e03680c7103e012405380bd0bda0d5c106834510fa0c7c6888387071e390449d8127126508360638049014e188c221890f0786345c1068572818f029c0638305198e0c2c24f41fd89a2001206bc06d06ae0f9400880a11729031e0638049014e01b405e85ed06ae0d1406b8d111c820bd4184830b112e2394024806d017a34441c78387064202543958981082e10640b6847306da07f41d28ca115ae0dde28483771b610c863f987df0fea0c84093cdd31786123c3908127084d07f618c831f03fa0772190c31903ba12242da40d786ae17b402480a7018e0d1403680bd0a720bd444b830b061217b402480c706ae0d1456980110731031e02480a700da02f406380d70c4636243be83c3060a0c2c6fa885b1c2a216442b87dd15da0e7206bc0c7060a016a063c049014e01b405e862305ea0c241858321112e035c24e8d170fe61f6412484e3147e02b429c80c689c70adc6ae8bc51691035e3118321007a0c244188c8d01ae21ba24ec94f099225da1a1c22d05c9035e2e3865c814f035c05385dd1251029e05383428937171440a43ff886a245206bc06d014e012405e83570c46035c16c8bc50ae622e4182885b0a36210a06bc0a706ae0ffc06b885e87ff029c1828a7f143d029e053806d07fe01b417a83090616138c44b43ff8b8224a21f4c63910e50d1615b8aca814f029c2638345103e0bd4184830b11ca225a1a2c049014e17b403680bd01721da431185af068a23ec46387ab123a2504499887d04920c7c13c835b025e345c3fd42798a2609e21a2c5ed0ed2012431185d305ea0c241858321112e28fc5738249063e144c2a98c010b0e147c57d42798d8a1b2436586a913420d1406886910cfa2ad42c58c4f04ee29b413c863b0936127432c86e30aaa0fa2053c06d017a012405c8623014e16ba1d5c52706fe0eaa053c5730ba601b417a83090616225c51f83b107fe0c7c05383210cea23922b9c573128102e65eb82b7178a2fac05c8be48b5f16bc32085ed0ed219760088359861220c417a830b06b2225a320c06d017a2f5c15b8beb02c21cfc2f68b19002102e615b8beb00ae08c405c8ac48a7711f429d4445888a204231cc43510e117762e0806c8b8b10d440945c1886a24722dac30906161f6a2d7c5ed121e23b40084573903e24ec056887c862f141422b405b90a200f4311885a80930c5c03688d900b60c5c3d4800509960c5c024861d127e00f44868479082615cc4c74565980a26022b0c23d02f62a822a0c54105d50c5e2b08599062d0e0e01e8383002114ee484890b015a21ba222c03d0c2e206a18bc0490c2e0c5a1f2c85101420f921c1c0a10cd10c5e0368561009216d41c183170a76)) (q (ReplayFast.packedGroup 6 0x4d62ea85510bcd00260048357059e183c27d8289026a058c002801d0036012c0298158826b0b3c14484fb0c1e0bac09a8165085610b43a5400980121f1c167828902ca1cfa004c0a90c1a242c124850d007a13bc0e3838d10de0e0c45d88df138e04e41ce831906b61b1436486a912e21a4400481fc873b13bc306839d10620b941738a6503e605cc301811d109e274a1cec03d06122e0a1c6c347056e36d21c1c1a1035621bc15b81ac83f71ed40fd87b086a7157c270434f84620d740ef4345807a244403b87d68643022c04188a5090e1f8a18fc5131a750c761db83bf0b05059e1208166852f25c44d08d0919222eea140c97114dd09ee2fa85fb043a306a13cc00b0142211a13bc03d107a186c414426b915620a40bd880684d3260404a84ea84bb278c00282b71ad109464c08165012a333c4f14155868e0cd44a4803d116503460aa87c9001502ae15882a6815302a43028089103e1044044881f01a22c9c055408981120d5c524808906ae240406880a904a200dc3078e1d086a1cf2128c08906ae292404480d106ae10044804089815202241c680a901a2330453d408990be0b3430789ef011108ee166819584f61742054c0d10152217471b864f1c89052e252814b089d02a64cd8609124e32e40688077121a266c40e80bd032a225c17980a8832b0acc3d4810902960652113c57f1a6906564f18af509a22752054c0a91039052e32d814a8213266417540a9921a065405440d1821208ec068860f044e0b044f783f51b7e0b044f7839108463624300834e844f0424113823b8fb20c1c3ff4227844e1814068422f886a1fba113c0d11bea0b344f7860f0ba202f44be8d1107e9034608480d11079086621f882c82570c2440f41098212181403b881d121a20f4180856510b9042609581091bea01dc10c81870ffd0866184881f059a08364f78994821304ac08480771bea061e1668289155e38ea095c0a7107901de01e812b128e00f4095807711360bd40c34077825600f45c7803d025601dc3fe830b129218644a34077807a04ac4a380770c3200f40958b8e80ef04ac01e8949061201da0d3c30b034d04ae0958605173e04aa0a5c4a5084d04ae095814a83fb09240d5850d19aa16440e98277005233620eec711174904ae09582f5112e0c2c5b781dd08763872095c60f0255077621d8a4e81d3389c07441cf859a36820e0c97d085106c616689ef0ddd06be5488ca7178506b61a382a6830f10ec551414b8876052a056c28f015a0a2a0b9c545045e16720b3c51302f6073a0a5c9290c1e251209dccbb107d04de216873c826b11344e041278ba630ca07ac18b051d03a66fa8a510a79038e26883c080db15d4448405b90b20e3c4294049856a1bf201ec0110092009401e84030bc201b405e85ed06ae016c35884790972038c41e856b0c660c0c42e82f3112e2dd40fc82db04ba1932071c03d0022009402d84030bc20c1c25c40d7852e0a640d781ad1575016e00880250bda0d5c02d8e09107a03d4008803d00b60d5c2f680251c1220f452a80d1860e1fe202dc01100b6217418187f90602038a02dc025007a00442f5804900da02f42f6835714aa1fe418382f3107a225c2b5857f16ea36dc4f182db01d2063c0fa8a6506a6013c1288a08809300440248025007a2eac012803d0806178400885ed06ae016c25c80d101ae382441e40d78022035c07ac30110b9035e008805b0ff2009452a803c81a3004402d87f901a2217406b80e3907a193c71b40d7804a004449880d110ba1874134893e81a3004401e817300b7016c0088025007a1ea42f68357060e20f470481fd0d61031e35884d113c5016e00880250296004402d813a80bf025c682405b8022016c1248243103a0acc41e405b802224c402d8025007a11e4036812f0f520d6c365867d060e20f415985eb103a152428985ad0b1e038a02dc01100be0e8a01ec011121a00f449f80250c3a016a056c19505b5029e184894480bf004418c831d1b2a225a02dcb8b00d900964cd8011809201b405e85ed0022009451d805b10da017c30c8d11071e029c4a78bb508b5029e024802500da02f4008886d00be1864688838f070e185c2f08d891476029c05682ef06060c0444b80d1018e11a43f940d19592289441d40c78bc2362406384690fe9031e18f89a30b1e1c8438e86b30eb60a0452c40ad80da012405e8011004a28ec436805f0c32185c6888387071e029c2f08d8910f20bbc44b830308d21f7a053c84d0ee6212442c88571086215442d831f0272163c28289a30c5a1c74362872d0eb604d411d8cb707da15542d5405b8022012451d835700b60e0c30c83e480b7016c00880491476035a02dc011009228ec1ab83ef00b50096024805f0c2e18642f08011147601b40128435123238b40538852804b17846a8885517720bbc012405f80be0c140d8405f8022012451d805f10bd029e39e80f51c6d0096012889680f700dc44b405f94fe0e32008c04900da02f405380c700f6185c0568d11070e0e3c008881510060c7c2cc813910362064404876b101a205c6fb89a30c5a1c74362872d0eb604d411d8cb707da155452f4011809201ec03680bd018e00440568d11071e0e1c053861706ae059c09382d913be17441d08413090e034402f8e3f112d034643c831f01a1017e09c805f063e) (ReplayFast.packedGroup 6 0x189c001825d0f5113be11487a4868713bc1a140c589de03120b9c4ef02e5002e336800a8a8f1b7c005417589de05d22a2cbc70015027604e800a8a7f13bc6da453d94fa002a29dcbd1001514e6607800a8a6f2a9c00545359bbe002a299c76500150ed61da800a845b13bc116452389de37da290ca5b0015147e2778dfa8a3736fc0054501978a002a27fccd1001513f6686800a89d72a0c00544e39426002a0dfc1bf0015138627f800a837b06f4005438f871e002a267c4cf001506e60dc800a89a713bc29b44cd89fa002a264c5210015131e291800a8973147c005449f89de1bda0e1c4ef0385071627781c4893b13bc4b5449b899a002a1c9c4ef07251226277853488fb13bc299439189de0e4223bc3d107aa104a0acc0530096006c00e8a2d02b111a650b87a888b7000c01e80a90e651006025802100360df21ffc6110f510abe3d4804b0042006c298837c84bb274401e860f0e6508a6001822904ba274401e87ae84bb18343d442298f5214b400f801b05a6272a0c2c087030902e6114800313a202e416e877904ba2732114c7791ad20af43d440b98ef20154029804b15ca007400f8cd30f5e000c1578335007a2742005c0b910b21004005892304521884456422987fe08a441c80b908b621621ffc3ff1125116e31785c8845302e411443ff81720bbc42c41ef8aa607ba1d8ca9f141e1f22005c0b910b2100400587cf127212ac05c811910b1002e00583ff0762186c49c43ff8172216445683ff0dd910ae1f9824b0b650ffe03b83031212121c3fa434394960cd41a1400b87fe002c3e743ff87fe10ec2b841198142181430d81b4801724e425580b910b2028408c800b0c0a1bb208cc42b11aa24e41ff82d50f1a02e442c87a106220bec18787f5112620e40a48c2b067203541b2810102321a72215c3ff087215c220cc14905a22cca1ffc3ff112624e405c885905de0bec3f543ff817221641ff883908320c3c49d441987fe20e449c80b910b2186c18088ac87ff24e431787f501722164050809702ee0ffa1d8c93b01720ec442c406981ce01a205cc9390172106449d40b9817222b401e86051279106605c88ad083210ac5ab4419817222b41848419051d02e605c82c9127111162eb84530bcd05e612081788887177c4db41ef83de179a05cc0b90511106620c883888570254047890900ee1f3a20cc18f1605100649d83b1861e0c4417d83b087ff0c4449d41778c3618640bb43518aa60d421fac30f11650c8608484ab014208040b3896702ef181400541678aae144c12087bd014208043bf889d16c21c3c38b871313421a9c34a873100fe0bdc0b38179116205dc2de827104da00043438321175a259a190c5570a261a2c604833282ef155c2898b610e2e05dc3de86a70402259c141807d0642022c20b88a487df062c4c043e9890a0dec68a43e5821222c21bbc0a108462a1425281b4850f1134556407180e2189416a890b07ca2f141f286111286206c3d282d506ae24dc1f489df1a7e24bc2e983ef10f20ddc0498417050e1144729855f0e290dde497881b10b62cbc1bb831106da1fdc048841887df02cc33b43e987de216c40d893705aa0d5c1f48b1110f234fc17d8895066a36d21f4c91907d218444a183570d5a1d6c7068d3e87df024c16a828a850f2e7414343e986ae33b21f2c61b12820b541f28d0d0bfe1fdc4df80930622216a1f2c35719da34ec46b861105aa0f942198d3687cb174429b845b09760244590885a80e30b541ab83c30c22189469d8ced00e234dc4c885d113de25f4214842301621202038c2d5076a10741c98071079710cc46b4071876a21b403843c38c4a242a065c0cb195d0ee665e8418874b0e945958c66874b217c17f87dc8747225c4a282fb10b90e5e11d882881c7104c1bd80e2871b092c0e94383871a18641c1438d89922d944a743839152227c2198599114d0c7e2ef8c64851b15f42b48bfc84f31864302846c847715ac41741af8142142467f8bf2830f2ae435289630c9214540bf8bf515160e5c26f41638cc610f43de410999da34ec457860d0212229413c8844821334ec457860d04f21ef418f88651a7a33b469f8187108e0424440828d04ea0ca44538d110476201c0b180951acd058e1c38163137e22ac1c781af1159042630682790f7a1e0408485fd0cb6109c21a88a684d737fc4e84187830e22bc30b826b14910c7e0c388af1a7e185c661831f108e09ae5208900830f34ec4578d3d1a7e33b4414838306261f8c1d18187063e21920c3c8290ba609ac1c680951156157c413818684d7201c30682790f7a0a4441485d3114a116421a88a7140622ac135855f06a6179c44f874d0e26255429c88ac874702044e8439d915a14e444f4187915620a42018095030e201c4aa84170f1222b21c6c09502c50e0e457861712ce211a1c0c6731ca509e63318278863f2d1c5eb428d971a21920fec43f0f79058e0b188a90cc62ce43de416382c6105c20c846b0701058e4d288b302c60adc166841708a211ac23b8bfd099a22ac40381fd0c4622ba0fec865115a06ac2558ce50a31058e30788b50c4622bc0fe8d010c322f1c45588b3115a105c20c85d30aa61414228836d02c507f6146880711560c7c31188af0c1e22d420b8419134a11441b688b30ba6154c0b1ca110bcd04e612582391369))) (q (q (ReplayFast.packedGroup 6 0x12ae2558630898b12ac315448d89561232245c4ab09150fe625583f8895312ac25444a78956129a03ac4c500e9055e0ab80748283050403a4145828a01d2250c4a100e911be237807488d711ac03a43f787ee01d2261c4c300e912fe25f807488ff11fc03a447b88f601d20a7c14f00e911e6314807488eb188c03a446d88f201d222bc60900e90cb631380748657185403a415182a201d2182c60f00e90b7e310807480bf181c30e805e824f0e3c4f64089860a02243e18127065a01d416f82bd087e232422d8321886a238a16fc32d05be115c47d430581121f0c093832d00ea174425c847481130284044817711f5022604488f30c1a23fc01e862511410226044880d024e028418288a118e623ac2a985130642184447f432187be0f841ed85d3192908ee01e860511fd02260448320835f181430d861900bd02260e385e1035e0b5c16987c3114200f404488fe836b35bc47f41af8a8a049e47b81af024e203416b81b511d614a42e888f6836b0cac1f083dd07b602840da88f30aa6141467541b591ee188c312860d00bd049e23688ff065606d4464850f0142049c3ae866b047506d619588f7036a01d43138456836b0cac0d788f707be0f8405084ab08da23fc0da8d6f05aa1d64388862511e637144ef88ea88db23dc308846c835f0cac22b832d00ea1f0c0d78475887e23220d7c32b0f860cb423a880d11ee028427288f707c20f74295852711e623ac2a981ae89cb20341ef83e107ba174415e86110c4a21ac47f88f3035635bc2868c8e88eb23dc169847513de2322251c55319d511d621f8074865b23dc3078627065a23fa236c32b08af0c1445044418c3201d2196c03d11410cae47b832191f6186447b82df11f5046630c811885ef0e4468842df8c36181402f426784ce139211dc0a107ba0f84278405f80be00f44a3830506020bbc18188f11a8d04f624184711609017e02f88b102121684318405f8bc222c4084807508da017c17b830d112e1f8c1c188ab0642128a02fc075116a22c4084846d113a1dfc414805f090e290444b823b088211d44c488ab0a92104c002836d0bbe133c2c7850508ae136416f832d06561c3c3898731027908ee23683971311017e414846d014206d413e8bf10a7a017c11d453d88da17ac23887570e5113fe2f08900812f03c404b44f592e20f1c15743ff84da05fc050807f176e00041258c7080eb0ffc49380750a8621521ffc3ff09ea223a1ffc3ff09fe14f22a1c31107fd14f617d885489eb13d43f8453b80620d320f4c52f03d113d670e84f482df05bc0e980290cb114de0a98b9a89eb13d442a84ff80ea249a114c153045113d61ff830f106913961688ad480d30edc239806880eb01d43e582cf07fe1d2c27d8a1b0fe20c4c41a41b18ba614342ad82410b1e300203ac1b1124201d4482807711520b2427a41b1836201d44828077115233a42728ced0d1620d41648b9889cb01d4482807709ca22a20d8c075120a06c440a407599d2317449084ff125600f445482c90a6e01d43458ade8a6f13fc495803d19d913fe4b28c5d124233a430888a9090220541ff84ff10e609442dc44ff993e20d4454874b07fe37fc2dc44ef859a1512275cb55099312d434743ff87fe249a240c1c7015111a629d800482cb05940024467818a0b9222dc38f1a2105a60b482a6880314dc23382a6855b0b441af82ad04a90ffe551803d16cd0d267198500843b235c1d885d11a0225f41a4821d115e00f44a18965087e2a1c3e84349876217444be81c706922a743e883ff0bda18140448d3c87ff0ec42e8897d1a02250c6bc803d1a750ec60e382d305ae22bc3e8803d0152250a1a4c5d1038234044be8d11084602c41a48943007a34ec240434990b617b469e83051a9d087616284230c4e070430881211af212a4115844919f907060e085d0821f279417d8349112901860d5826d01420a6c588810f151a0e2410e80610c790df60fa80370e510d26188830f0fee00dc41d433f98be24ba19eca65000901c649f80710fa1000e00183b081a3000c06843398006289218dc00314f10abe001853c84bb000c3e44257800627ea12ac00304ad094e0018ae28457000c19f4229800613aa09bc0030d3902e6001825280e7000c54f405d80060cf202ac00300e5014e00183488097000c12a4021800608aa00fc00306710076001896c8037000c02e4005800a000e001804b0f52006c29881370e45006e00180530096007c00d87a905a6079c12c89dd09de0ffc399861b0e8a174c2ad8021003a1c8a010c04b04520974157401d800609743a5804b09de01542c780b90b96008400e83f10866142c39e89fd1929014e02581c70006014a02ac04b0452071c00187a900aa008400f84c909fe150c2cf83ff00a72744234845b0e85012e12e87a90096008400d80030aa21c8c029803d13a20c6c25c862506f90c6e0018053007a274412e874b1b121cf424b87a90aa21c8c05c85cd0e4e012c010801b0356158430d86250b1e1d141be8d6f0a4e1d7439a866b1a11056613a831b19a9014e00180531b121cf412e874b086a1d0a029c0030e661544391805304ba1ea430881590c1a173c20045618f52000c4f28d2f0c1a00f43994551800604de12e874b0042007421984290e79014e025805500a6274c001825d0e96362409b425d8f52) (ReplayFast.packedGroup 6 0xa8c29488370a6214b44be8503007a20a4196883b0b1e170c41683f1070a186c41f85530ba62d0464a42a5887220b2151ca17107909561da883c835b0c1419681ac846300f42408840824702cc54e8391084e1bf454980d10462048c6cf41b38c1a18940d6c841007a20a2086c81d058a2d7a028c81d1b2620740d981ad021a095448680510fa60a8c21d82de85470cd41d14255821a20740d982551b2e0a94028894510ba017c42e8335112e09bc1a089470bbe017418c8945127e0a8c3b086b9055a20f417c87f900820ae44f180dd03120b8215cc487029a3582156c33511f10a96086885d103a06cc028833511110a8e18c834117c2251a12ac81d036609546c9881d057235ca0d9c8b1035a06cc3e9425b85f625120d9c03d0152251a0d6c1b3103a20f401888b1035a0bc444b41ad806222c401e8947057e364c0d641b3903a278c01888b1007a251c15f853b036629341a641cf816611a20cfc19f18c20ad40e7850e833f0ad4005819f00922a4c11880f917ad067e5298911056a247c0cf842d1545078e0f18840846737e43f64199807a21840cc830510b907662ab8d1d13f22e420ebc03d10c1066612d885c831709741b0823280630ab4018818b0332075c42589eb0c36076446d8a4b1651075e0c581990062273c1564199857e27ba0c5c18b112e071c156819910ba278c0c48c168317278c19a8ab3055900c615f818b016600c20c6c5071779062e2b3818b02a60f8a0c5c2ad057e075c0578255072a0abc15182a50316278c0c68a3683170a8c15682bf01b6075c05782550ada076452588970316023c30d85690312357a0c5c2ad0316225c30d82dc8adb0afc51b8568854b1894157839507223672151c2bf03ae02bc12a82a50546079c23c82ad072a0abc196818d93c6063423e42a5857e02bc12a836483af0afc018c9ff04ba036415682bf03ae00c402e82a48ad310cc39e42ad94160afc15681df0acf00c41f1c05d07c5159623c893e88931124253446d88da17aa2b0c47b19590416082873a8a87139400f418b831600121f7c3ef000911be6f1884283cb2524551861b0a8620842b081e510fe10cc48f8d6d1c1d07961ca839110420edc430829103ca3444214842306ee11ba2b0c3b51c1d150e30b8943175a150c4308561108215940f183448acb218450c8e0e8ac32f9c2b6817b12221cdc50c8695199a1f5a2a8c2cf039d150e050843f02ee1f5a29ec2b90372360a0bec5e105f60c4447889c2810f05f40438a0c8a6f06045d8412f83c61f5c1a2812f0a5e1ff20f1c2cf03c514be6ff8004827b15ec09e450f83c62102251c0a1157d0e36014838c877f185c4a3413d827a17aa1dbcda1059a251a108c2f51291045e04a821081a32be405980d1022d0a4e0d08a9283a7297c4c68be082730edc1df8580825b07c4198823b027204b4014829303a5128606282ea88ff05140ab801a88df02c4254441f8066017437e43ff889a12a20e7c1cf0c2e067c4a441cf926a23741ab83ff039e0c1c3fe43ff833e2a8a108c47b082d073e4a184ab148e073c4888be71041004616d8011100d07de0fb856b0421090e01e8249048602a442043df87be0e0c45243e18c7605021efc84708060152012c02507fd05be012816e80c3009403043dd804a30a209cc025027109ee012827a87b7009435140d7804a035a1e6c0251835009e0128026849f009412743c1804a35d21d9c0251a3d0c860128cb6833700940cd4279804a32c2128c02516c508ee0128c4483e3009437041c3804a0eca0dac0250c85053e01286e28283009432c40e1804a038207ec025157503e60b081c28157017459e4079834202aa02ac61b04f1012e24b8c148043023c04481b50476023c3de843b13a2063c01080790096094401b84d107820f641e68103050e01d2025c47f09a22ff2010c08f0f7a10ec07e880713a200dc440818f0282053c00d81f1041e012c02a8021099e03e4261860281f322bc45a8c7710ca320c45840798642023c3de84030876274401b808f08de01e407c85a107c903e645384a108de0efc1db89d1031e132c26780c5089e160407c40798bc201e2190c08f08621ef2128c4cb099e03142688aab078108ee0da89d1010222c20dac08f011201dc01e87d7036a1f5430287d2836b01dc0478743006e107a044c7b500ee20a2012c8f7004a022446481b50872237a044c23b0112174211dc1b511be08ec47d802508b2140c2958527097223cc47583db0aa616dc4d68c528113022442681b511be0b24167850e836b06d446488f701122134012843f0f86024c25d89be836b23dc044884d0a5e00941908251017a23dc044884d14762034251870d11d614240da83db056e2e8447941b590d623dc11d88fb07be0f841ee850917860f6c38e88f30eb618340da44a391ee02244268501071e373a128c8f70112213411d88fb0946228418587e9012a094420b886b08e6172c1dc44a391ee02244268611059223fc2e18500804b08ec47b832d060a228401288fe87b708ec47d83e107ba0f6c251423b91ee08ec30d88a0847708ec47b452f94321f0a287c8a100ee1f0a1dcc49b0771035e2e580d684d3121c134410b8b8e042a0d8c5c30361099e297826689cb0b4429b431f8b8e0c7a221c5c708850e96239899281a3013c06842dd85ba0e9202fc61f00bd)) (q (ReplayFast.packedGroup 6 0x124c24c8423070e09542d98b1506de11742f3874d0dba1c4c0e5425595b2174c39787490a49093642d8027072a338c6d481b19c661cb2064c45108c232b43ee4027804e211c01e88610c0a17ba02dcd650541009e312885b00b609a42c7825505a62004286824d108606ac2e582d50f6e0d5c3b989c9065a174c140868d071a009c35786ad0cd61d6c0b08d6f1916147c1c58499065e1b640a0402790b60a0433887731092174c2c7850d0356172c1c68a6f0e3a1d6c6b78c8b0a3e123c24c8853065e08ec213809f053632740138007096603220b7c58f0a1a06ac2e5855b048206c42d6832f06621cb439b86a90d2a088c0b742698c22218202dc25505aa1edc126884b00b6099621a832c80b70b54429805b1a21095642585010c2221841ab89c9065a0934421885b109614744ef88010a46215c0d58553078e339438d845108b21c444438850849b216c425824d18fa149c42b82bd0c36217c2818611065a21842e98553052e1c3c3a384d90bce0db42288d80849b0af42e842258ba611640bd8352820b041411242458fda10e425842258ff20894121c61b0ff5089617d87dc8443124c6874205844a08820eec945103e13bc42f4167848a29ca0a7c24303ba002412a81671162053c3e98d9711f2182c02f893f128e081440e8241028e3662102c8d905be182c02f893f128e1e9c462848704ca21ec102824c82cf095412181dd0012059c0a7861b0efe227444f81090f7a14043028383116a22ac220868b040a201c436886482cf002430d8605116a09f41ef88ab113e042444e877f014217840bb84410b9e1ef40b388071b822194102845b114e2e3431a42058142163c0a38d7f0b7614141228237040a1c3c38b871307da25c44d081130e62268c13d83cd0b4e124403142558486121c12a861b1702211a12ac24310ba09a41f785631301053e523824280c7163c1c586db0db2053c52f85ad00c60fb40da83310641053e2a7855d169a343c0a741dd83ba090e48685e11a6507760ee861b148e06e4118c43f0fa508665ad8bb683fb014443d41dd8372289c04881fc83730b7c22088b08367110c533848f013e1482094c4af0b55044e0948331022506b6226811d823a129a089c0a50216126408941979572221444141158cb6138a007c11d07fd001e003800f03a102d62d680b50b5503ee24780748187045400d40b580c6093a044c55303b901a60d084f30371002641e8009017a09dc41f81b3107602d441280fb0186184441480890462090c41887ff032e1f6c04a8ad1106e154c15182f5105a225c4c0806902da2b0c1dc4197907a030c308882904ee09fa061c277036603ec41e80c309560b240cb87db00122abc0d64197832e0024061827701f620f40d984ab0592210405a882510761d1c4b8843f105a27bc28089df0ffe0f1c41b4197818609dc41f846101f620f40d984ab059221042e9883b0bce154c1448c57106d03ee13b883f1046065c07d8b22832f09dc4b340fb8012030c07d81ac82c3143458f40fb907a05841698611108202d40048823017a03ec12a8d110012030c1c7821881f71ffc05a8825001206cc41d8277107e030c05e883d18ee094c44b883701f60e4c1d5838481f702d400480bd1a220e44395837f129e03ec2398db915fe1c120b0c0b50012030c05e81610ffe065c15c82f707090ae62a2883c832f27bc41e416182c2208c05a8825036620ec41e8611108209dc41f883704a614040cb4253835637144b98d0882c320f44ef8196816b030c00481ad04ee20fc41e80b5056e0a2455789dd0fb6058418582ff09f220a205ac83d036620ec13b883f10462a244b38311112e184415e87db04ca292c42087ff0572094c41b89df0169094e2e985531b1e094a15cc1b3107620f413b882312ce1844420883f06221f6c544889704ca1ffc52582bd0bca0ae441b8afd03ba094e0d083350e361a3c6848cf5037e08d412942b984ee208c4b3883f1512225c19a883d06221f6c13282bd166102d641e82bd0c22030c6398385072217442148423016a12a45808d8a84ab095441942ad8aa6145c35087110e9201fc6208883182211141e042a58356128a151c009087e030a13bc5e104ed09560048435018506b621d8830832f002410c80c3835a20f2004c83d035a030c41887b5107a002412a883710520b540cb425584ee20f400488290c2221042e987b505aa030c4188459036620ec12a87ff0aa610e428985e7105a1d1c3a6874f12e21c4c33e85010b1e342469481c90b59065e4ef82a480131ed413b85e103660d5c25580c3106220f421c82f5105a225c6fa80090015036e238841281871ed441e82770bc2030c4208611055a20a2061c1b3107609dc15c883d04aa00f441480c31432208a061c32d05aa174c2f687ff0186036c3878dc5106e27ac196852707220e142118429082e048458084a881b702842f689a105460a0441240c381420b542e987ff09fa27ac41b85030972154c41683f1057e209413683110fb605244b780db013e008c0cb86a905320c641b282350185065e38787471106065c2f342bf93d612e44168535086620ca13bc83d107e09dc6a341b3836620f215cc0910fb6024c1888822854721042c78123191620ca12ac83d054614c44168255108218441828605105210e441882ad943237d212ac255107a) (ReplayFast.packedGroup 6 0x17ac267816b0a92163c63b805b112e08d425082e50762046c27b420b834e04bc0498b6509a205a40d3c61b025f143c097416981262742097c09300420e7c08485a10955024e049803d025e252400284af041504f617f8896825f024c01e8357027a0d34399818f17ae21fc1db88210c2e0d4c1248a19070a04bc01084cf02b2225c24984a10632196c007835b084e0b84362414b8796001208ec7e7086e1ec2049c2af0c0a098420b8093000a0474209814b056e05a45ec860108460e841c8414b9a220e44071c14b01c5047615780210c0a098420b800502d6132c0c780950c1a069c08e872900a604e4032806b042d069e44b81a70501078e19788aa80430c14010412d83ea0012010c44108ea0cb41a98211112e078c45a88b30ba60084452801d069a154c09685e708a2001420982af09260db418c8316825b0ffc4038651056e219427a87468043110419681e3116611d41a985170b9e199415b886515d222d42e983ff100e1dfc44e82550cc601f401082850fc611941ce834d18e614342c789530e421c6c38e864b0d2a1bcc3a4875b18b6179c5dd85490a9a04b4276836d07f90e7623288650ba6201c2a984310bce229c3a3874d12e21c4c1e383250739145e19681e30806198c1458099804202620f1c03d0a2e100c0f183448a2f00f422089491222045c105421188820844220832d1166198c28e851f03c2045c28b451f85fe00843f1451d865a19942208211807a084228bc2f51acd143e0c7800483c30d14452400983c2002218ec52f00110a5614a800884d709ac004424d849a0022100c2010639053e100814e825f04bc00445079b9200221e2c3c5001113e632a800883ef07dc004413d827a00221bec37d0011027604e80088007000c004431b86360022146c28d0011016602c8008844f089c00444ef9b5e0022210c421001112ce5ba800885670acc00444b18402259a01bc037001112be6ff80088927299400444918c7e0022246cb4b001104de09b8008817302e4004447396760022039c073001111a656e800887f32c2c00443ef94d200221e5ca1d00110ec65048008808301040044209841200220fcc1f900110e062b58008851308042c141f583ea002212cc25900110676100819c83ff08040ff4217842e0022109c2130011085610a800883130624004418f831e002212fc25f0011089649f890b12820c8c1e5894306a60b241d8893f05920a243bd8b9d125e174c22c80c11036089457b88d70bce0e0425c43cb8796184449f43cb928222bc49f890b00ee2e5a1d8c9df159d0c8e49f8305127e0cb41a942bf866a14fa032c06500110306060893e843b3784624407b80f60022060c0c106a60ec44f788d7057e242c10e891908660c1215fc0c106a60c141d889ef159d030619682bf0fa20d5c19187f707de216c4f88acf01810afe1fc80c18786087448c832d086a0f0c10e8919065a0ec406087d1076a0e4c15f83ca81830f0c01887d1043a24641d889ef018108761d889ef04390c8e1ab8d3f0646216c17d8897061e1b0a1ffccc100110fe603b88af08760cb21f7c93f062234fa1f1c9df11ad095e6c38d0882870b4402b814304ad07ce0f9800883c315bc18c80591696054c50441df83be078401a847c841f083c00443d78bb62cfa1ccc30f073105ce0b987d4800f06ac150817f0e421a9c35986951572001c03041738c361f4a08ec2e705ca05cc538811d0c050f363e983858c0a186c1c243c1848233da1dcc55716b90cf619e8008875b1a2c15743a388ae0b7c1c2c7d7007a1ef2056c0ad00110dbe4ec800884f314342c783f107e6125c24c8278839f073c48d406d86221fcc187800905f601b219cc33900110d86639834c86a7250c01e8108869b24d401e88aa86831f9c28b87f684c30984004432f80ee1f32170c97103563424302891f086a110202dc51300b50afe2988abd006a0dec1d683f902a602ea15cc32d086627bc46d426584ca2472151c983062600220e2ca3703890a6e169895e84d700140fa8791091a0f541eb821684c30984135815f0a5e0bd4140c2f30ff502a605487b284c309ac130815e84d700140fa879106f90986126826b1ace22ca12ac6630f790936164831a83cb004c42e41d789c6196c173407587ee01d2013c1a51639004e0cc8861007a211c19680270025072e22c85e68337171c198823b0336344a0ccc19900271edc4fb80128333009c18240cb87f61a22064c2610011009e21f80268027215c013839500260b0c2e882550192072c30888470332134c06541cb804e079412a885b0192154c43085d3049a032e29a8da68027004c064c32d060a075a009c0c90c22009c42b81e50026211a064c02710ae079412a885b087221442a985e103960e5443084ab0ba6093416a8545100209fc6d382d50ba6210c2e38027087221441f885530a22032421380b1019611442f3874f0ea219f438585ab15e617cc11a85590979032e20b841301960db44f98009026e0d9213fc26904ef26a42544269809a050c090803884ab189430681d783ae211a0e5c857004e072c0f2c85f0c0a272401e81e483970c644218857004e004c42382d50c220cb4312886110b6171c2e98553049a15144008da7019310e442885530ba621243b981cb0eb21d2406485e683970fc42a985110ba617dc56c8593091e)))) (q (q (q (ReplayFast.packedGroup 6 0x48c40b8875049a094e50c8012849b06ac2c785c305aa174428185d3049a17d424784270846027c1c38ca9054909363b086b306220a94012809f12dd05a62f0820b095609345438013137e0c440b4418b84ba07cc0c5424d80b20b5427e84bb0722004c211826909522c046568243862200920f3c20b067d012e2f0820b0956016416a80ef03ce012c497820b08660f8a025c22f04860b5407785d30096179a121c55b0042004c18882430049012e07787471342012c2198c73048b140446942438ab60ce401088890025079e16a85d30bc200f469b8813122a13f41228c150eb21d743a4867d0486174c2f38ce303ce0dfc467424585aa13f4286858f0b861e4c2e98245095a179c3a3874f12e219f413c85aa848b1784121c55b0042004c188802519f62232060c50d0b1e170c3a3874f12e219f413c85b080b3082c07780c1076a04a411782430ab60084009831105f6009444b80590122150a121c5d30bce0ed410580c105aa1d3c33e8ce3132204ba117c45108c2084665680248253163c2e185d30aa6141410884d90e1e1c4c4d0874d0e6217d409485e68423154c2e9836d03ce30c42f341e788a2118420a816981220092077c16910c2079c07741ed8a0a0aba0f3c94702d206bc430414f8602053a0ebc0370049074617c8024829f0c340a7802482fb11ec01240ef82fa2522057c149057a024406a80af026e03bc1d7804100b90716120855b0d9d06f611682a682a3054401241b188d60df20ccc339004905c618e802482d30edc4108947041600844a181990fae05c43318169036224d42ab81bd19c2002a0dec947004206c40cc87d702e2154433141b1928e06643eb81710cc60b3c4ef84bb11ba244421c802106122a8a0ccc0bd128e00840cc88b5068a06c4012830914aa25220d8c199116a08444a34199928e0b244dd873282e305c40cac4fb004905c61ab8161175a25220b0c3130041012e2e9804a820b06f40024025804a1fe207ec3150d7e070a012c0250ff6186c30280fc804b05843f98c73004a0c1419680fd8ffa00f43f14025804a004c010817102c21fcc10587f7004a004c010855b020a1f6412080fd0ba626ac24784970fde277c3c3416184161fdc0128013004204143ec81610d1605c63fe861106121f8a0b0c1050fb2082c3fb8513004a004c010855b048205843d8800b0fce05c43f1803d0ffa12d4182872f15e505c6012801302c21ec400587e7065a10e450c87ec82c303f412681050fb20094009802102f6082c3fb8513048213245db4025804a17843088900804b2a043f98025020a079c3ec402582c21ff408287d904161fdc54087f30a261e2c07e87b102e21f7c0e887ed0a0200943f3417184161fdc08287d915021fcc59581610bc22404289878b01fa1d9c52581a1065a14043f3802d055a07b20b0c20b0fee1ff42f08a810fe6240408280fd0fb2094c59582bf0fbd0476136897881fb03f416a82cf048a004a07ec0fd023a0af415b81b10025047607e81050c2218143f182d9038a1fea07ec7fd007a1f8c15e819501fa0bdc08e40fd820a1f643fe803d0fc60af43ef81950356082c3fb850d0592004c13680a10f621f940eb87fb0ba6094c32b87f3033210ec3f683ab070e05843908c9b0d4e1acc34a807d010e0a0c152838d02e203f20ebc03d0c361f8a0cac1950fda07463d887fd0876066601e832d0fc506563fe803d0fc60af43ef82c900261ec408287d9041606543f3834118e61fcc3c58243004b04143ec802d04da082c3fb87e50ece174c2a981990d561a3c0e881a303ae114466f88830e2e1a9c043802483af154c2e9836b0bce0dcc3a986a70049066635087110e920a0c44188fd0bcd06563fe803d0fc60af4164801306ba00f43f1861b0ff60cb43d88b2b03ae08ba082c10505ae0b4c3d887e3090200f43fe4105820a1f8c01e87fd09021ec40ca82db0696066216dc105048b1f8c01e87fd036318144804195848a04143f1803d060a1ff2082c32d048627bc3f38a8104161fdc08287e10fe6154c0ca87df0a360cd430887fd080226e46714195832a18443fe419593de1f9c54087f304161fdc2a985d3032a1ec41da859b0362338a0cac291017a10d40ca87ee850b0d9416a84c48503082c18887f884d70c3c17d820b048d0986288880a845308a403941e78ff2178439d8b2b120218443fe84cf03ce1fdc0e3825306861f7a126c5010fcd02260bf808884270b6c18d4211860e0082105c5a10c4a0424306803d077e00f44a4830900421b9c00941e7803a18342d081e70c4a14ac084803d135e004c02f86e683cf18342d086250c2e042401e86e70026154401041e385f60bf4010801283c310e446941c5861200820d3c7d500ee243a003c509000d067e1cd84de82d707140f340f981f2084a04cc0c110350086010814b06360b240b586050132243c45282cf187a1fb41e284108133008418d82cf059202640a5416b80420c6c16782c9029602640f04169807a067c43f412f93de234a071c3491205024e0f1890680b710e446d402180b6024c01080e302d202543088b47025e1f8c135813d116505a612683cb02d104be302805a81c7016c50c8093004218440028255168e2f5c21f889f086a038c453405b800a024c0d3812f04162e041b7834d06360adc4328bad14320b340088109031e) (ReplayFast.packedGroup 6 0xbac22684cf084e115c2448393087227b446c412986fa278a035c4b3058e01ac44b894508be22c2035c94509660b1c17a88b080a7073425982c7016603bc09489e303ea124c032821700d6014a094c4b3058e22c444b82f30cbe0092083c1070049049e7298d96824709ac140411d880e079208bc02502230ce444b40f9804a0bec12340d59be2082c46c85151261034625f8422819b045c01240c3834e22ca060c2a7055206fc06140b98142171c421402f805e2042059c03d116102c640e80af84160262054c417012b0254012409f903a016e02d82cf0021016e010805b100e04ac02d8807007a019e30280ee80b726ec1cf802103260672008c2b70592004440380a901dd013e30880ee801f18440074039861e251201bc0ef006e003c009820b007a22bc30d89410416043a007c0ef007a082c01b88af001e100c30d8224806f003c20180ef007a00dc02a861b0cfd00de01b800f01de00f401c80130142013c02d85d30aa6072c3a3874d0e9e25c44d087130cfa019c282858f1afe371405b8c151776297c2d68499040a0fcc127409d806a0274002406781de013c01b805b001e00e4009820b00ce27ac25540678aa6174c0e5874d0e2610e4655853280b703bc027800f00ce027c298805a813f00f44f588b280cf03bc01e88b305aa019c2e8407b8b1e001a037c2d50a01019e077804f001e00dc01c801300de225c033881f007a22cc3d584d5041602f42c784d306860e54003887c80df03bc0078037009e207c01e88b305aa1eac01c80130142135410580bd0bbe09bc033858f09a60e54003887d00de0fec6b1406f923a107c06840678972016a027c32d01de003c01b8039002600f43404039807a02f412a832d0042155c26a820b0072174c0e587470e9a1d3c4b889a10e2619f402789f10016148c2e1858f1a3a297c60a8bbb016e2bc410282210b5a018e10184990b4d013e01085570072174c0e5874f0cfa1d343898747085a10e416785d10a06013c3728532809f1e1445b89a112e2170c14b89a3177608140318868807300842ab827d0072236c1f88be703ba163c1d34039804227c4005868b103d00de01c8037069a277c077803d009e0f944598663108e0b0c16b8865100e0c441fa8025166e31dc639404f8cc60f7a01bc32d01de003c01c82d5006e004c4ef800b0042013c4f8879b102e016430d893280b309042e9855b039603044d5403781de003c01c80590c3624cc21689150486013c02c82d50c3624cc2e980a10806082c0a4873500de01ec3a389711342019c57c8875013e163c18f8897061e00da04fc4b9024d019e066806680f7072c17d855b00f501be16a81490c3624cc06a8419016602c440b887501720aba033c0d9006a138c214858f0a46341a027c2d50416277c497403981de00f40578ced00720d84057832c807303bc04f80af007a00e419688aa80730e442f0800f01de00f4027842f065a198c453884713220fd4033803909862a62033c111100d013e077803d065a227a01cc2c31322198c423839106ee02cc717828d01b200e4116804f00ce01bc07c411190ca0c4463b8b37004902be077800f007a25fc00780af18e60782057c00f013e03bc1c88dab015e10e44698991101610a405880b310d20b5405c80130546065205cc5d309d20c441878319004a04dc17140af801e027c10585e1080608940878012813f027c30d809f01de00f433183df0699027e077803d116624cc19680ef04162504639839111b602f4219891d132210a440f809f008e21f4057811d002502be0d5858f0a1600841208cf90c6e1cb2007c111001e094a025c12311b5003e08880af0172135400783950bfd003e08c827d001e0b7444b400f804a02bc077803d001e0464459832d0096048e219891c8097082c007811901de02bc1ca81110096071c01e88b3065a02e426a82d504fe17442138423016215e4269809f099a138443e830d04da1354050813703160a1418c82990d5626fc35083ba8173044400780b90c36003c61340af8222003c05780b905aa186c46d89df126502e6077803d11660e0c1a640af801e03bc057803d0f8a140416a80b8815f003c077803d1a7e03bc01e800f017a012c09180a1015e05dc45940af8096071c088800f01de186c43e868b0686225c05781d0824709b4091858f12f200540034123807a34fa088c00f01de00f4699404b801e03bc01e8d33001e03bc01e8253009602e608c88b28097186c007881f05aa003c19682b9123a26444f781c1081602c413b400f81de00f4007804b114a1584077803d0cc613fc4234091822202d2038ca4906722402025c32d001f003c0f1804b112d016616a89de8097012c18883988097004c01084fb06260092007c5e1041612ac05e804b012201c418c8059001e078c44b400f84162864009830f0172003c18884ef004a0fa410e4059863213542f0820b0956016416a80ef04fe048c43c8329112e02e6129820b05aa0c3c1888025029232b41d2848506ca31240fc80b88247082c26a88d70bc212ac02c82d50ba2134c29a84331231024602585e1041612ac02c84d501de04a4091801305aa174428185d3045e154c2f3874d0e26078c188830f112e009404880370e4e26cc441412385aa1404543404b8bc2082c255805905aa03bc02585d103ce05a425c89df0b86)) (q (ReplayFast.packedGroup 6 0x2c08180e914322512014c1030422084a005c00b013e387a005c05b020605a40088059035a030c09082b5015a25140bd820b044a2f9c46d800b03a2161c01484e6835b0844090404990f6082c43c402982aa06f40fc802905da01240d64047885a011a02dc21302060164008805b0422251202dc1690416016c010822517ce084446d80c310fa327c00542138242040a108c3090159082602c852309b5004610e801083b70c340f241a9923610c448640ff850e03fa0b0c2fb03c902ee16880ba826b01bc3d9406198d20182096c46f059221ea076c4d906e22362056c02100a61f4a053c2b30159004607680110206084c0534011820604b40e38011006f04440f2802103f9004614880370352040c00881e502c20c2c056c095015900de0818037128a0c2409a4165826a040a096c16502060c1c09681db020605940768209113105860108160825b0594081812d02420c1c0ee420983f20cf20d4c10302d201dc0968165061606a20edc103061605920e2c1f9092505960768165042625120b2c103061205920d4c3a30fa905960968164815302a40f24165820604840b280cd02d1059608180770fa60084090412d825a00dc0b0c0ed128904d6029812081fb1d2438884d90bce04d41ba85d70bb203f2096c01103ca014c01b8309116100460088cb280db016406a826101310046088801080b30584499805900da215a012c041020e0094073848b025a11ca048c0e5012105860b088ab00b206a20b0c61b1261024e1638092825f0c4c049c08f05150166498809311560cb404988ab0592058406d80931156241c0278165126604bc40b820b00422bdc497809311560b243cd85d300b2072c3a7867d038a09120b0c16502c224ca097c09311560b240bb87cd065a10fc09741d987e208620b2c0930c3622aa049c1d9060e0d5c0498165051d076601089308127023c04a8092838324fc498851111b101f603e83788277010400f813a8353044442b41a5848e08420c9c247015103d604a80f5000905be12385ea82c73074147413982720df2090c11103c9042618881e482070044458400d8c36003207fc04102050246081820905d101c62a985e70a0a12dc2d540558b1e1d1c3a78971134219f44a88c1501222eea008c011108e0034038401180aa198c008865080ab008400688b300aa05a408482af003a22ac07f82b702370c4c06dc095051500a60fc80ee801b0abc02a816907062eb422080db108e22ac0068807005221940848121114e050408d88808283163c18f87610eba1acc33581db14cd046e06d88470242229c157805502d20e0c5d684411156003440380290326031417282eb0236196c213844d045904862208193086a1ef206fc4771949036e02a816907060954220843f08820954331889f01b6140415b843508b6229a06dc8ab175a04240108a3b0d16201a014c05502d20b04436889f0866229c20581c102420aac116400d80aa05a40bf81090a0a1dfc06f80290cf21a8438888f5174a35fc26f85490aaa0db4220812b0bd6036c5fe845103261ef4041807f02620a0c21f827109de087c06e800d01e5037e084850501be2fcc38987310e2e1a9c38789a112e201540b4824702fe02843bf85eb02820e5c2208bad1a0a163c52f807d03b20a0c2de85f4828304243458bac81bf01540b4824714b900a608480290b1e2eb2014c72f0d1e1c6c0bf80a10212141402a8169113a1dfc27884f305420e1c0d281a902c6064c2a4854b0aaa1ef4041816f0b622b1c6278bb707d6008c014889f07520db426f871712c61a9c03f82830c760f6c23685bd0b7e050406f849508aa111a0b7c71b0542064c3de810902c615542a585490e1222743bf85a9175a17ac2208451026237ac25e416383261ef404181090e5e1d640bf80a10a0a1dfc5f987170d4e0be414185bd06662eb2078c429024208b202ac0f1108e100c02a868081e3351412a843b01e2058c51d880682c7146407882550042042444e877f088222cc345816f1156321c43240ff993e2192078c163113d0116078804481d703c4075402581fe0092081c103004904060808024827f04fc0124041808200920a6c14d004905260a48024848f121c012408f811e0092073c0e700490396072802481ef03dc01242438bda1312117c5ed06a908b62f684a881df180c077421d865603ba109c30501dd081625280ee84070cec07741ff8c0203ba0fcc34701dd079e30980ee83c7181c07741e18c1603ba030c17f00c107760108212839f0aec0e741d98b8609e2056c0210159074628281d880e312c403841cd80620d0a0dfc5130771069e28983c0804f170c013419d86be0d3a085c331021506560108684806f0c1401b4011859a00420c9c605006d01ae0358d3280a70084029418b878605a20bbc611006d05a603588a482b31e9c10587a282971f4c10587d08267231410588c28257120c27c4111860600941778301022103b622b80ee81a70c3c0f24057894e06b402b81ff05d9033e18081e4802b005400b84a30eed01ae486803d01de18141ac890e80a7014c2d2890c80a712cc16380b301de01ac22b806b09660b1c45880b301de181c49f80ed10f6014c44b89c50492278c1e584cf011e0564099802480a72f24259806b058e02cc077860700a6089c20182cb0296278c06780d303ea) (ReplayFast.packedGroup 6 0xf4081838f01260a446884111801600f4081890d020e0b1c3e98699001600f4081810705620b1c01c805901f21a2c22d410781a6003a04ac039001601641d680950016003c01e810301a603ae16489ef013d03a671d839e812b00e4005800f00b200f408180eb01f21a2c18781e5012a024c61b80e90fa503e600780f7801600f4081810d01a503ae01c800f0016174c02c8557121a072c3a6871301d6144c59640eb8016016401c8557001e174c48681cb0f4e23140fe8d9700c7002c2e3874f0cfa1d343898747134225c401c85d300b2155c2c785051a5230544a885ad0b560884031400f801600f4081800f065a002c01e8103001e02ce16f8944801f002c01e8103001e02cc04a8b510166003c0c989448167002c01c803d02060164059817701d61a2c28082bd0c361f5422d826481d7002c01e8103016605dc0f280a100720e5402c80f50b76163c28281471afe0fcc1f682370e1e25c44d080b713462bc411080ef071610d407540f58a020b4c51040b383ca003c201814f1289003e07a806b001600f408180b301ea003c21d817281eb016401c800b007a040c05983ad021903ae1c287d481670794059814f121d02ce21d8039001600f408180b3072a016407582af001600e402c868b01e903ae289850501b704d440e40b383ca02cc0f28395038e002c01e810301d603d426380d501b503d602c81e50306028400580390aae16ec2c78d1d028e0fcc1f6870f046e25c44d089a3016e2bc4110832101de0e2c24b827b066207f4216806a81df1b5c36d81f1036a176c24c8c1481d7079401c80590a06141406a80b300b200e4282800b007a040c06dc06f1c9d03561c7895d01671f4c0d787d4807300e40598322819f14e44f140b3807211e4005820b016501264d086a9036500e601c83130092002c01e80ce807300e4024893f001600f41f282c9019e178406d8224809303ac189800b01d6174c02c855f041603bc0a58159026600f41f2803901ea03dc4868095186e012407c80d50bce0a2c22884350416243404a8c371236116c20d83d306c6041a06ac0590e9a1c4c59680e901a903e602c817b0016174c2af8e5312ea2b0c38787170e26165c2ca823f02261d340da85e7088a11740e140f781ea002c07585d300b2157c10581cb0e9a1c4c09340f58072002c01e83e504160432075c20b01d503be005803d07ca03bc0bb893e81df03d402b831301dd03d6005803d0c3e0f92077c039001600f404983e480730794187803881d7002c01e83e50022015a067cd3f127d013e0c5890c8073002c01e80571a7e002c01e83e50023187c49f400b801600e40278021002221ec03bc50f187d004600880cf0072013c0108077052202f421f88d901d310d4072c45b123501de005807701ca0bfc44b820308cd03960678039009e00840088bdf007205c402740cf807202b402740c781ee0ba2062c5530a2605fc6aa40c3857a0142027c1e500ee0c4403b80390016013c07c40bb8f6e0bec0fd40a7809a1ecc16987d2811b141c04f4061835609b4289817f15722c2434f86a512e2258c15085a31749006604685091572061c5fa869f0d4a0064354864912c6018203bc00b009e313202bc94504162502026c2d105aa207201cc039055d00fe1628d6a8073015c01c80770016004402c804d014e05ec284804f118a1f4c4a28e23127e394c18982410e2e1c4c34d86950e9a1cc417e8445034e059c2d988970b120fb410182e5038607ac329820702f200fa053c04f0219023e13e812c810305dc4a24077801600e400782c700ae04bc4a240679442207201cc00b03ca013c0f0803880b700c40a980ba80af0784005404d83ce002e0058102806f29840b5400b80160c1c01b400b8016040c026805700ee03d40b4405784fa071c20780810009013608180cf006f040c005804d038e00da026c103009a059426b811103ca02b400284cf05220084008833d094207fc32d842719710136081800b009a02f4088807702d2029c0f2404d809a015c03387d280af002c2128212809b040c088805b02060394005807702d2044405e81e50616029a014c16d0047071c0fe8c9710d1002e014800b0186008c081800b009a0c1c081807702d204440c981e4809b040c2d0802300ee05a4005811103ca02f40ee802102e204ac02b891b055e031404785eb0702089c0ba849d040a071422780eb009a300c022820e811f04440f28021018d015e01184350021008e08180e5060e002c061800b0426064c08180110016084c13e80e500b205a45f380670fa62364260887b193e0bc444b80230bd6126c13140238bd2023c02c855702f62e942d0820100b2155c289801102f608f438b871312c21a5439881d5037e16b401183eb0b0e126c14483d907a2041c092835b07520c64267838f00ae03ba072c0ad0425030e03381e3127d002e0058029900e044404f8800801700a4459800b060e00a4459811100b7217c0108944801700a400588b3002202f4061805900b62514088885f012a333c105817b1282144c2ab823d03b2236c088885f012a21f44d984dd09ce05ec11e87170d2a2a3411e80bd0e2e1c4c4b0873119de069c18c8a230b0e105c072865b09c61124077405b916602f4061811110be02540b1402982060c2c0058103061201dc0b4811102e20792005c0290faa))) (q (q (ReplayFast.packedGroup 6 0x2140d485e708b6141402a408580ce003c01d800b007a040c036819503ca09b403885e108f2388c03485c705221f4c2e9805908621034202891b0e721c3c1de845a80db01c444b8161112e01c42f0800b007a040c23c8e2300d21f4c2e980590126144c21e88d9010a246c036870f0e8e06da049c00b007a024a047c10101ce04a2042c27500160ca406540678bc61f4a01dc00f00e2025401d807100ce21ec084800b007a040c19a87d308ca003c02c82b100d2360c21881a112363394022403b80e2003c04a808f00e2019c005803d0206025c01d84790fa6002c2e384650ba6178401e810300b20c8c21885e712361d1c3a689a10e260c9446c809f0a820b9c2c0833707aa11fc04e403b80ce01c404787d3012e021400585c708ca174c01e810300b201a421885e712361d1c3a9874d12e2268433d8713078e0c9401d88d9071e027c17380d10139027e02c800b12e20f1c1488114813b0c6400f8ad907ee03ea01dc00b007a040c0078125028a11fc09b833703e60b9c10a80dd007603ca04bc00b007a040c02c855300d1023e038800f011e025601083110025023e005803d0206003c40e83110a0e0792038c00b007a040c196800b007a02cc0814067912e0bfc033406d8d52002c14f804880cf002c01e8103001e23d40f28021016501361e48282808b12440ab80c08083002c02c83db00020f5c606824b047500c6007800b0b1e254405a402f801600dc02080cd03ca003c018802e80830104007804d03ca00842b24041805e04f4007804d03ca008401785a100821784036800f000a104c0c781f506f6019c032821704be0112033c00f0271010603381e5005e033409e800f00420104036c1b113c501a6196856480cf00bc17d8897009a018e0078198809b0c440174041801e00140c781f50073003c20980df07a6085a01bc03d020500c60cc8888805f0b7c196894480532c0400bc0f1084500260048029004a0024005803d0206003c00b8021015e0b4c0f2802f006221bc01b80390a7a222201cc0590a2202842a9800b0bc2163c671872d1a1625c40348d82806f00bc51a88cc8063005c0058009007a040c01787c7087e005c0058009007a040c012802f05a6151446680af0016003c3c780590aa6174c01e85050b1e0154038872d1342322c071402f88760a6a014cc2d1021009600b800901522dca00bc90d18260026005803d0206016400485d3002e02c440e88110aa6072c0178c3100dd005e005803d0206013401b8545001200dc057800b007a040c00782590bc2014c0f2801706220524685848d003e010401284690465005e02c85050aa6040c018800f04b2002c2e984590872072c672874d002e1c4c02a80291a5100de0058009007a243415781fd0f4e00e421c80368073016400585d3001e154c2828055039500de46c800f02060964026809904ce232c0f44009801210e4011c06b12190026007805303ca00244868119121d0026005803d007e003c02981e5020602f421680670012131c03780d512350026216800b007a00fc005803d02060134007803900a6079400480371236046448e40098062003c12c85a100a60794005805902da325c01181df0342127c68487210d66002201bc00b007a040c0268037001e00e4031805303ca0284021854900da14c44a282f9112e28540a184e50036007c0f982e90bd6112c0ad406d806a002c01e8103001e09644f68a370e09010e02c800b0b1e3474021870f0e2625c44d0873113462bc405b821b0442297c1c583ed07e603ba01bc1030062003c12c800b0292123401f803501b200dc08f853113c606240ce81d7045d018e00780390b42014c0f280bd00b2140c282806304b2027404788d880c7036c036403f8f8a236201cc0990c3e015a016c097082d003e0058059001e0eb401c400f805a002c01e8103065a00fc0058095005a00f408182c90236003c21c8095013e00b4005803d01d2040a007c039001600fc2e98095013e00b401e81030592003c02c8557119a072c3a389711342018c434840106322eec28d406380b200e42ab800b007e174c0e5800f116e1e1404a809f005a00f408182c900c6151201fc00b007a040c04a802d013e186c01f409581a60252054c00b007a003204ac095005a002c01e832d020502560f280950152016401c800b07e216ec5b540a9801600f4081861b00590256005803d001e1f14016408f80b214440d788da805b002c01c8059001e16840e080950152090407581e5011e00f408183e711b21f4c01684ea81d70c3c04a40a9801600f4081810d01a60256005803d0206251416f80590072155c00788d907e216840e08095048233ca04ac08f128a100c005803d020604340a781e4811f00e40058059011e1a2c6cb408f81ee023a049c10d0205023e157894500720164005890d0aae003c46c8ab7007a040c389873119c60b7a007c08f012a024c007800b007a040c28082c903b5025600580950071023e005803d0206024c075808e812b1a2c02c409380160164049817b0072155c12080431b2d024e005803d02060434047c1e5061a003e005803d020602541968095001e023c0be830f0151023e005803d0206003c01c8059020e03e434582fd112e0444049808f020a360a049c00b007a040c486810701261f4c34c81070072002c02c80f90d16) (ReplayFast.packedGroup 6 0x44a2801118ee225c18d835d06790006004813d001e0084056802f177e002c01b800f00420024017846100b204340d58ce5127e03242e980010e8e179c2a4829480030e540058037001e0084004802f08c2016408681ab19ca24fc06480ad0f4e10d428485c70d5225c41118bc307161b5c002815d00ca00042a48181158214da006c3110013002c01b800b00b200241b488c5026605dc30d88c7001a154c00a8505134625cc14e401582ee1efc0178041087e22da006c00f0042004c433826d00b202843df800b005e0d9c46381bb0aa61c3c26c83510a0a22dc21a8b4e8013003c017800b00b200ec0048015004600fc1238077001a079413780a10c361e9c028851314d6006c52e8d1d0ec61c3c38b8239049625c44d086a7004e302c0c2807f07c1006e004861b1b2d00560048025001600bc004803f0036003c011800d0bbe091c01d80590b8e0ca413a865718ee2e3402281e50bd6152402386a90d6a26840248015064e161453383cf07ae00ac0d180a301c1011e34f870f008d01160c98022807f186c008401b8012006c012c61b10f5006e01d8009001e003400d8045004a152404681e5007e002c194826f005e01645f081d30ec20fcc35386b3030a035a01fc00f00120034005803b005e2e342f080bd009e00fc029c43f005d00fe1ab803e809f03d407240498bc20d5c30d803f0092246a022c1ed00b10096004816f004500361ab8897001a1a1200dc61f0131002601d802f001e002c02c8009004a251402b80770416004c050804f103e144c0bf804500360824389873119c610d4021401b80b201140078009003200944878077128a004c01d8057009e207c0bf851300160af42a4801b02be177c13782970d3e1c3c03e82828037055400d83f90811013e01782bd041901160048025128a011401d404d857a1512022c02f0082265200dc15500350096004800f00ee00940f24041857a140200dc13b003601743a281f50429002601d802f00160164004887d128a015c5b5806302be2e340a0891c801300ec004802503ca003c0b8401b827e053409b801f003607cc063821480130064017800f001601643c7886f121e243402780090b8e174c01080130aa605fc289826d018a195c215804508a611740268089010e2ae403f86ab0d1e1d6402082510336068c05f8388809b00bc00580590d3e1a944d08963076630440f8403b809a00ec3ea800f015a02ea01dc00f015a00cc007803a809b0f340d28022808f144c0cb40238bc20064011402585f60092015c0590a2600bc125842b00561cdc34a8ac6807705dc08e403381021f52012c00f022d006601d800b007a006469f802f08760064005803d0206186c029800f0032008400980250076002c01e81030faa23d40e68228804b00bc21d800b007a040c00c861b007600bc3ea802500de10e401f40258016003c201803d02060064026861b00761f540a48073112e177c15e802f00b20094010801302fe00cc01f818d052e1c3a019c00b007a040c00c804d0c3600ec3ea8149057a011c06c80330155011e01d8047005d013602680538032002c01e81030c36003c00c8021002600bc201803b004a002c01e810300b21eac43e87d500ce236c03d806e809b10ec0174019805e10ec00780ad03ca01343e9800b007a040c00c8003800623d200cc03b001e02b40f2802f08060094026805910f60064157404d805e100c01d802500b21f4c005803d02062514029887b0c3e24fc289800f015a0794001889704de177c0508a6b00d21a84388804c80d31f4c0058403007a040c01d89450c3e24fc15d802f00b21c6c621891b039e0a4c6844053801600f4081803b128a004401784030076009400780ad03ca019c02c851314d635dc007800b00b21c6c3ac83c700a6110c3494067887200ba029c8d9005e002c247849700d900ee01d805900a6003c010801302fe082c017845900ea043a01dc03b182600ba029c403001200ba01dc02f00161784007805303ca048c121402f801600bc01e810300760cb4486403b801600f4081832d001e00ec02981e5001600f4081806705be2514188868480cf003c01d8053112e079412d800b007a06e202ac311128900ee005803d02060cb401d404580b205fc03a403b80e2002c01e81030076003c02a81fd008a019c0ca8a6b00d201d600585d303de0162033c00b005e00f40818045007605440078451011e065404d405d812204da022c05510f607f4038803b112e01740b08897118a1f4c00585d30bc200f40818151001e016413e8479056224fc71185130bce03f43a6872f0e26019c64488d9008a12fc218806d8a8e246a02ec89700aa21ec0fe80710076058422888970bc2002c01e810302a2003c02c8479056224fc711851300ba1c3c3968067008a03b2033c0590a26002c2c78d290b5a08d40e483650632095a02ec00f001600f40818479127e114444b89a100ba0114033405d934225c4005805917c2342418c8078808b0ac406782b102a2011402e80ff00e9019e005803d0206003c23c893f0562054446c8d97085e2f8448d8319092101563e9800b00e2174c2f0803b00b200f4081800f08f201a4711806d032a079404580550a262ae4352864712c61d340c8888280ab01c42f0802f001e002c01e810308f2388c03482910f4e1f4c2e9805900ce)) (q (ReplayFast.packedGroup 4 0x1aa000c009000207940028007062221f2003c0a910f50016157800103ca002c01b800502ee001c30d800900b20c4402b87d501060182003c00b006e186c00580370012001c1888032800f002c01b817700120c44011881f04562472002c059055e00040f2800b006e00243d3800502fe14241888945002201841e3858f01061c8438d80070d2a1c440cf8a8a800b0abc00081e5001600dc007881d04b2005402f801b014e001423e89e30312228c0fb849f0d6200e2002c01b0fa6002c01b80a7055e003c00a8011103a016401a8005112e0ca412b81a107de278a002c00f001600dc00081e500be0abc05c800500b6007c2314005801e002c01b839500221074012870f000a11c40944005801e002c01b803504b2016400285eb082628dc2a48a8e804b0164282800b0b1e00bc01b800f04b225c44d089a31a1208841c581a10db2077c1ee816d0085006e157800b002a00bc00080b9017a008c48d8025112e006c11888d8804b002417c81e4804710d4017401b872a00bc004813100b2003c0058037002214142c7881d04b21e9c01e841d00361a7c3528971134219f44d1822107161b641ee803109320cc4052810b0ccd006e00481e5010602f40078a0d02da1084358802c802b00040f28055001100060058037001e0084086887b055e) (q (ReplayFast.packedGroup 3 0x344634001801600dc00c8001121a005469840018002000c0058037055e0014007807703ca071c00488f500160d0c01b4003800200bc00187d3087e001c46c40038016003c01b807703ca000c0044007855e00040058037002a2514017801119720e54005802f00b20014284800f006e01dc0f2817f0142002420e80430a92001c47a40158002003c005803700ee00340f24007801e002c01b83350bd60fe4249812b04e50016007800b006e01dc0f2800900a2030c00280a9062200bc005881f13de0e4402580291996005a002c00b006e01440bb804d00821ecc029880a800300640008009001e243401080130622) (ReplayFast.packedGroup 0 0xe800b006e0004462861b0002231400780210026)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h66 h73 h113 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3981,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,(R u57 Z2083 57),(R u128 Z3247 128)⟩,⟨⟨Z444,Z4050,Z444,Z444⟩,(R u30 Z1305 30),Z2371,Z3471⟩,⟨⟨(R Z701 u94 94),Z4131,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1511 30),(R Z2645 u123 123),Z3753⟩,⟨Z880,Z1755,Z2800,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3998,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1146 7),Z2196,(R u128 Z3306 128)⟩,⟨⟨Z494,Z4068,Z494,Z494⟩,Z1375,Z2409,Z3564⟩,⟨⟨(R u71 Z749 71),Z4147,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1562,Z2682,Z3792⟩,⟨Z917,Z1847,Z2859,Z3930⟩⟩,⟨⟨⟨Z287,Z4016,Z287,Z287⟩,Z1195,Z2276,Z3327⟩,⟨⟨Z551,Z4093,Z551,Z551⟩,Z1429,(R u128 Z2469 128),Z3610⟩,⟨⟨Z788,Z4163,Z788,Z788⟩,Z1586,(R u101 Z2736 101),Z3861⟩,⟨Z964,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3948⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4033,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1223,Z2345,Z3395⟩,⟨⟨(R Z621 u5 5),Z4115,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1473,(R (R Z2566 u49 49) u58 58),Z3663⟩,⟨(R u65 Z840 65),(R u128 Z1642 128),Z2778,Z3886⟩,⟨Z1018,(R u37 (R u7 Z1974 7) 37),Z3158,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3985,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1105,Z2124,(R u128 Z3293 128)⟩,⟨⟨Z455,Z4055,Z455,Z455⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2375,Z3505⟩,⟨⟨(R u7 Z710 7),Z4135,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 Z1515 30),Z2651,Z3759⟩,⟨Z891,Z1773,Z2807,Z3918⟩⟩,⟨⟨⟨Z158,Z4002,Z158,Z158⟩,(R u71 Z1163 71),(R (R (R Z2220 u105 105) u108 108) u123 123),(R u128 Z3310 128)⟩,⟨⟨Z509,Z4072,Z509,Z509⟩,(R (R Z1390 u89 89) u123 123),Z2432,Z3572⟩,⟨⟨Z765,Z4151,Z765,Z765⟩,Z1566,Z2688,Z3823⟩,⟨Z924,(R Z1866 u108 108),Z2875,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4020,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1200,(R u101 Z2304 101),Z3335⟩,⟨⟨(R Z567 u28 28),Z4103,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1433,(R u121 (R u113 Z2519 113) 121),Z3616⟩,⟨⟨Z796,Z4167,Z796,Z796⟩,Z1594,Z2753,Z3874⟩,⟨Z971,(R u37 Z1911 37),(R u57 Z3013 57),Z3952⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4038,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1232,Z2353,Z3408⟩,⟨⟨Z641,Z4119,Z641,Z641⟩,(R (R Z1497 u94 94) u125 125),Z2583,Z3689⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 (R u1 Z1672 1) 37),Z2786,Z3898⟩,⟨Z1022,(R u101 (R u71 Z2000 71) 101),(R u128 Z3198 128),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1124 u94 94),(R Z2142 u58 58),(R u128 Z3297 128)⟩,⟨⟨Z479,Z4059,Z479,Z479⟩,Z1341,Z2383,Z3510⟩,⟨⟨(R u7 Z725 7),Z4139,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1519 30),Z2659,Z3776⟩,⟨Z897,(R Z1814 u97 97),Z2813,Z3922⟩⟩,⟨⟨⟨Z184,Z4008,Z184,Z184⟩,(R u71 Z1172 71),(R u44 Z2227 44),(R u128 Z3314 128)⟩,⟨⟨Z526,(R Z4076 u60 60),Z526,Z526⟩,Z1421,(R u44 Z2440 44),Z3578⟩,⟨⟨Z771,(R Z4155 u60 60),Z771,Z771⟩,Z1572,Z2693,Z3828⟩,⟨Z943,(R u37 Z1875 37),(R Z2884 u64 64),Z3939⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4025,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1209,Z2329,Z3359⟩,⟨⟨Z580,Z4107,Z580,Z580⟩,Z1437,(R u121 (R u113 Z2532 113) 121),Z3620⟩,⟨Z800,Z1603,Z2758,Z3878⟩,⟨(R Z994 u28 28),(R u101 Z1937 101),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3956⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4042,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1244 57),Z2361,Z3432⟩,⟨⟨Z652,Z4123,Z652,Z652⟩,(R u30 Z1502 30),(R Z2615 u49 49),Z3707⟩,⟨Z866,Z1726,Z2792,Z3902⟩,⟨Z1050,Z2028,Z3226,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3994,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1128 u94 94),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u128 Z3302 128)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4063,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R Z1364 u28 28),Z2392,Z3524⟩,⟨⟨(R u71 Z742 71),Z4143,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1553,Z2675,Z3784⟩,⟨Z905,Z1831,Z2830,Z3926⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4012,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1189,(R u44 Z2234 44),Z3319⟩,⟨⟨(R Z541 u73 73),Z4082,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1425,Z2450,Z3596⟩,⟨⟨Z777,(R Z4159 u60 60),Z777,Z777⟩,Z1582,Z2700,Z3833⟩,⟨Z952,(R u101 Z1892 101),(R u57 Z2922 57),Z3943⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4029,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1219,Z2341,Z3385⟩,⟨⟨(R Z597 u108 108),(R Z4111 u60 60),(R Z597 u108 108),(R Z597 u108 108)⟩,Z1441,(R (R Z2562 u49 49) u58 58),Z3645⟩,⟨Z808,(R u30 Z1609 30),Z2767,Z3882⟩,⟨Z1000,(R u101 Z1941 101),(R u57 Z3112 57),Z3960⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4046,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1251 57),Z2367,Z3452⟩,⟨⟨Z683,(R Z4127 u60 60),Z683,Z683⟩,(R u30 Z1506 30),(R u113 Z2623 113),Z3738⟩,⟨Z876,Z1734,Z2796,Z3906⟩,⟨Z1058,Z2061,(R Z3234 u64 64),(R Z3977 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1077,Z2117,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z452,Z4051,Z452,Z452⟩,(R (R Z1312 u28 28) u58 58),Z2372,Z3475⟩,⟨⟨(R Z702 u94 94),Z4132,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1512 30),Z2647,Z3754⟩,⟨Z882,(R (R Z1761 u66 66) u97 97),Z2802,Z3913⟩⟩,⟨⟨⟨Z141,Z3999,Z141,Z141⟩,(R u7 Z1148 7),(R (R (R Z2217 u105 105) u108 108) u123 123),(R u128 Z3307 128)⟩,⟨⟨Z496,Z4069,Z496,Z496⟩,Z1384,Z2412,Z3566⟩,⟨⟨(R u71 Z751 71),Z4148,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1563,Z2683,Z3801⟩,⟨Z919,Z1854,Z2863,Z3931⟩⟩,⟨⟨⟨Z293,Z4017,Z293,Z293⟩,Z1197,(R u37 Z2278 37),Z3328⟩,⟨⟨(R u44 Z553 44),Z4095,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1430,(R u128 Z2471 128),Z3613⟩,⟨⟨Z790,Z4164,Z790,Z790⟩,Z1590,(R u113 (R u101 Z2738 101) 113),Z3866⟩,⟨Z966,Z1905,(R u57 Z3010 57),Z3949⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4034,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1224,Z2346,Z3397⟩,⟨⟨(R Z623 u5 5),Z4116,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1494 u89 89) u94 94),(R Z2567 u58 58),Z3665⟩,⟨(R u65 Z843 65),(R u128 Z1651 128),Z2780,Z3895⟩,⟨Z1019,(R u101 (R u71 Z1988 71) 101),(R u30 Z3168 30),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3987,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1115,Z2126,(R u128 Z3294 128)⟩,⟨⟨Z456,Z4056,Z456,Z456⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2376,Z3506⟩,⟨⟨(R u7 Z716 7),Z4136,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u30 Z1516 30),Z2653,Z3762⟩,⟨Z892,Z1787,Z2808,Z3919⟩⟩,⟨⟨⟨Z160,Z4003,Z160,Z160⟩,(R u71 Z1165 71),(R (R Z2222 u105 105) u123 123),(R u128 Z3311 128)⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,(R (R Z1391 u89 89) u123 123),Z2435,Z3574⟩,⟨⟨Z768,Z4152,Z768,Z768⟩,Z1568,Z2690,Z3824⟩,⟨Z926,(R Z1868 u108 108),(R Z2880 u64 64),Z3935⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4022,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1201,(R u101 Z2311 101),Z3339⟩,⟨⟨Z573,Z4104,Z573,Z573⟩,Z1434,(R u121 (R u113 Z2523 113) 121),Z3617⟩,⟨Z797,Z1595,Z2754,Z3875⟩,⟨Z982,(R u101 Z1932 101),(R u57 Z3014 57),Z3953⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4039,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1233,Z2356,Z3410⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4120,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2586,Z3690⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 (R u1 Z1677 1) 37),Z2788,Z3899⟩,⟨Z1023,Z2011,(R (R (R Z3209 u94 94) u122 122) u125 125),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3991,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1125,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u128 Z3299 128)⟩,⟨⟨Z482,Z4060,Z482,Z482⟩,Z1358,Z2385,Z3512⟩,⟨⟨Z728,Z4140,Z728,Z728⟩,(R u30 Z1520 30),Z2660,Z3778⟩,⟨Z899,(R Z1817 u97 97),Z2815,Z3923⟩⟩,⟨⟨⟨Z185,Z4009,Z185,Z185⟩,Z1177,(R u44 Z2228 44),(R u128 Z3315 128)⟩,⟨⟨Z529,Z4077,Z529,Z529⟩,Z1422,(R u44 Z2442 44),Z3579⟩,⟨⟨Z774,Z4156,Z774,Z774⟩,Z1574,Z2694,Z3829⟩,⟨Z945,(R u37 (R Z1888 u5 5) 37),(R Z2885 u64 64),Z3940⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4026,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1210,Z2332,Z3380⟩,⟨⟨Z586,Z4108,Z586,Z586⟩,Z1438,(R u113 (R Z2537 u97 97) 113),Z3632⟩,⟨Z801,Z1604,Z2764,Z3879⟩,⟨(R Z995 u28 28),(R u101 Z1938 101),(R u57 Z3106 57),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4043,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1245 57),Z2362,Z3439⟩,⟨⟨Z674,Z4124,Z674,Z674⟩,(R u30 Z1503 30),(R Z2616 u49 49),Z3708⟩,⟨Z868,Z1728,Z2793,Z3903⟩,⟨Z1051,Z2031,Z3231,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3995,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1135 7),(R (R Z2168 u105 105) u122 122),(R u128 Z3303 128)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4064,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R Z1365 u28 28),Z2394,Z3534⟩,⟨⟨(R u71 Z745 71),(R Z4144 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1554,Z2678,Z3786⟩,⟨Z908,(R u44 Z1833 44),Z2853,Z3927⟩⟩,⟨⟨⟨Z247,Z4013,Z247,Z247⟩,Z1191,(R u44 Z2236 44),Z3321⟩,⟨⟨(R Z545 u73 73),Z4085,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1426,(R u44 Z2453 44),Z3599⟩,⟨⟨Z778,Z4160,Z778,Z778⟩,Z1583,(R u37 Z2710 37),Z3835⟩,⟨Z954,(R u101 Z1895 101),(R u57 Z2924 57),Z3944⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4030,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1220,Z2342,Z3386⟩,⟨⟨(R Z598 u108 108),Z4112,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1445,(R (R Z2563 u49 49) u58 58),Z3651⟩,⟨Z809,(R (R Z1631 u28 28) u64 64),Z2768,Z3883⟩,⟨Z1004,(R u37 (R u7 Z1962 7) 37),(R u57 Z3116 57),Z3961⟩⟩,⟨⟨⟨Z410,(R Z4047 u60 60),Z410,Z410⟩,(R u57 Z1254 57),Z2368,Z3458⟩,⟨⟨Z685,Z4128,Z685,Z685⟩,(R u30 Z1507 30),(R u113 Z2624 113),Z3742⟩,⟨Z877,Z1749,Z2797,Z3907⟩,⟨Z1060,(R u57 Z2067 57),(R Z3235 u64 64),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3983,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u30 Z1078 30),(R u44 Z2118 44),(R u128 Z3291 128)⟩,⟨⟨Z453,Z4053,Z453,Z453⟩,Z1328,Z2373,Z3496⟩,⟨⟨(R Z703 u94 94),Z4133,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1513 30),Z2648,Z3756⟩,⟨Z884,(R (R Z1763 u66 66) u97 97),Z2804,Z3915⟩⟩,⟨⟨⟨Z153,Z4000,Z153,Z153⟩,(R u7 Z1149 7),(R (R Z2218 u105 105) u108 108),(R u128 Z3308 128)⟩,⟨⟨Z499,Z4070,Z499,Z499⟩,(R Z1388 u89 89),Z2420,Z3568⟩,⟨⟨Z758,Z4149,Z758,Z758⟩,Z1564,Z2684,Z3810⟩,⟨Z921,Z1860,Z2865,Z3932⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4018,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1198,(R u37 Z2291 37),Z3331⟩,⟨⟨(R u44 Z555 44),(R Z4097 u60 60),(R u44 Z555 44),(R u44 Z555 44)⟩,Z1431,(R Z2483 u108 108),Z3614⟩,⟨⟨Z794,(R Z4165 u60 60),Z794,Z794⟩,Z1591,(R u101 Z2742 101),Z3868⟩,⟨Z969,(R u37 Z1908 37),(R u57 Z3011 57),Z3950⟩⟩,⟨⟨⟨Z360,Z4035,Z360,Z360⟩,Z1225,Z2348,Z3401⟩,⟨⟨Z628,Z4117,Z628,Z628⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u113 Z2570 113),Z3666⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z1653 u94 94),Z2783,Z3896⟩,⟨Z1020,(R u101 (R u71 Z1997 71) 101),(R u30 Z3178 30),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3988,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1121,(R u44 Z2128 44),(R u128 Z3295 128)⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,(R (R Z1338 u89 89) u122 122),Z2379,Z3508⟩,⟨⟨(R u7 Z720 7),(R Z4137 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u30 Z1517 30),Z2654,Z3763⟩,⟨Z894,Z1791,Z2810,Z3920⟩⟩,⟨⟨⟨Z161,Z4005,Z161,Z161⟩,(R u71 Z1167 71),(R u44 Z2224 44),(R u128 Z3312 128)⟩,⟨⟨Z515,Z4074,Z515,Z515⟩,(R Z1392 u123 123),(R u44 Z2436 44),Z3575⟩,⟨⟨Z769,Z4153,Z769,Z769⟩,Z1569,Z2691,Z3826⟩,⟨Z932,(R Z1869 u108 108),(R Z2881 u64 64),Z3936⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4023,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1202,(R u101 Z2317 101),Z3351⟩,⟨⟨Z574,Z4105,Z574,Z574⟩,Z1435,(R u121 (R u113 Z2525 113) 121),Z3618⟩,⟨Z798,Z1597,Z2755,Z3876⟩,⟨(R Z991 u28 28),(R u101 Z1934 101),(R u57 Z3015 57),Z3954⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4040,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1239 57),Z2358,Z3424⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4121,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R (R Z1499 u89 89) u125 125),(R Z2593 u122 122),Z3691⟩,⟨Z864,Z1712,Z2790,Z3900⟩,⟨(R Z1044 u5 5),Z2025,Z3211,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3992,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1126 u94 94),(R (R Z2165 u105 105) u108 108),(R u128 Z3300 128)⟩,⟨⟨Z485,Z4061,Z485,Z485⟩,(R Z1362 u28 28),Z2386,Z3515⟩,⟨⟨(R u71 Z736 71),Z4141,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 Z1521 30),Z2663,Z3780⟩,⟨Z901,Z1818,Z2817,Z3924⟩⟩,⟨⟨⟨Z187,Z4010,Z187,Z187⟩,Z1182,(R u44 Z2230 44),Z3317⟩,⟨⟨Z538,Z4078,Z538,Z538⟩,Z1423,Z2444,Z3589⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,Z1580,Z2695,Z3830⟩,⟨Z947,(R u101 Z1889 101),Z2908,Z3941⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4027,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1212,Z2333,Z3382⟩,⟨⟨(R Z595 u108 108),Z4109,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1439,Z2541,Z3642⟩,⟨Z802,Z1605,Z2765,Z3880⟩,⟨(R Z996 u28 28),(R u101 Z1939 101),(R u57 Z3110 57),Z3958⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4044,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1248 57),Z2365,Z3443⟩,⟨⟨Z679,Z4125,Z679,Z679⟩,(R u30 Z1504 30),(R Z2618 u49 49),Z3710⟩,⟨Z873,Z1729,Z2794,Z3904⟩,⟨Z1054,Z2033,(R Z3232 u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3996 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1137 7),Z2170,(R u128 Z3304 128)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4065,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R Z1366 u28 28),Z2401,Z3545⟩,⟨⟨(R u71 Z746 71),Z4145,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1557,Z2679,Z3787⟩,⟨(R Z913 u66 66),Z1841,Z2855,Z3928⟩⟩,⟨⟨⟨Z258,(R Z4014 u60 60),Z258,Z258⟩,Z1193,(R u44 Z2238 44),Z3322⟩,⟨⟨Z546,Z4087,Z546,Z546⟩,Z1427,(R Z2459 u64 64),Z3602⟩,⟨⟨Z780,Z4161,Z780,Z780⟩,Z1584,(R Z2722 u49 49),Z3841⟩,⟨Z958,(R u101 Z1896 101),(R u57 Z2925 57),Z3945⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4031 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1221,Z2343,Z3388⟩,⟨⟨Z599,Z4113,Z599,Z599⟩,Z1447,(R Z2564 u49 49),Z3654⟩,⟨Z811,(R u128 Z1639 128),Z2769,Z3884⟩,⟨Z1006,(R u37 (R u7 Z1971 7) 37),(R u57 Z3117 57),Z3962⟩⟩,⟨⟨⟨Z440,Z4048,Z440,Z440⟩,Z1288,Z2369,Z3460⟩,⟨⟨Z689,Z4129,Z689,Z689⟩,(R u30 Z1509 30),Z2626,Z3746⟩,⟨Z878,Z1750,Z2798,Z3908⟩,⟨Z1067,(R u57 Z2070 57),(R Z3236 u64 64),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3984,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1099,Z2122,(R u128 Z3292 128)⟩,⟨⟨Z454,Z4054,Z454,Z454⟩,(R (R Z1335 u89 89) u94 94),Z2374,Z3500⟩,⟨⟨(R Z704 u94 94),Z4134,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1514 30),Z2650,Z3757⟩,⟨Z885,Z1765,Z2806,Z3916⟩⟩,⟨⟨⟨Z155,Z4001,Z155,Z155⟩,(R u71 Z1158 71),(R (R (R Z2219 u105 105) u108 108) u123 123),(R u128 Z3309 128)⟩,⟨⟨Z503,Z4071,Z503,Z503⟩,(R (R Z1389 u89 89) u123 123),Z2430,Z3570⟩,⟨⟨Z764,(R Z4150 u60 60),Z764,Z764⟩,Z1565,Z2687,Z3811⟩,⟨Z922,(R Z1865 u108 108),Z2869,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4019,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1199,Z2299,Z3333⟩,⟨⟨(R u44 Z564 44),Z4099,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1432,(R u121 (R u113 Z2516 113) 121),Z3615⟩,⟨⟨Z795,(R Z4166 u60 60),Z795,Z795⟩,Z1592,(R u113 (R u101 Z2745 101) 113),Z3873⟩,⟨Z970,(R u37 Z1910 37),(R u57 Z3012 57),Z3951⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4036,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1226,Z2351,Z3405⟩,⟨⟨Z635,Z4118,Z635,Z635⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2579,Z3670⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1666 1) 37),Z2784,Z3897⟩,⟨Z1021,(R u101 (R u71 Z1999 71) 101),(R (R Z3179 u58 58) u64 64),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3989,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1123 u94 94),(R u44 Z2132 44),(R u128 Z3296 128)⟩,⟨⟨Z478,Z4058,Z478,Z478⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2382,Z3509⟩,⟨⟨(R u7 Z722 7),Z4138,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u30 Z1518 30),Z2657,Z3775⟩,⟨Z895,Z1799,Z2811,Z3921⟩⟩,⟨⟨⟨Z163,Z4007,Z163,Z163⟩,(R u71 Z1171 71),(R u44 Z2225 44),(R u128 Z3313 128)⟩,⟨⟨Z525,Z4075,Z525,Z525⟩,(R (R Z1393 u89 89) u123 123),Z2437,Z3577⟩,⟨⟨Z770,Z4154,Z770,Z770⟩,Z1571,Z2692,Z3827⟩,⟨Z935,(R Z1870 u108 108),(R Z2883 u64 64),Z3938⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4024,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1203,(R (R Z2325 u105 105) u125 125),Z3353⟩,⟨⟨Z575,Z4106,Z575,Z575⟩,Z1436,(R u121 (R u113 Z2529 113) 121),Z3619⟩,⟨Z799,Z1598,Z2757,Z3877⟩,⟨(R Z992 u28 28),(R u101 Z1936 101),(R u128 Z3096 128),Z3955⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4041,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1242 57),Z2359,Z3427⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4122,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u30 Z1501 30),Z2594,Z3696⟩,⟨Z865,Z1724,Z2791,Z3901⟩,⟨(R Z1046 u5 5),Z2027,Z3225,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3993,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1127 u94 94),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u128 Z3301 128)⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z4062 u60 60),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R Z1363 u28 28),Z2388,Z3519⟩,⟨⟨(R u71 Z739 71),Z4142,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u30 Z1525 30),Z2666,Z3783⟩,⟨Z903,Z1822,Z2824,Z3925⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4011,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1186,(R u44 Z2232 44),Z3318⟩,⟨⟨(R Z540 u73 73),Z4079,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1424,(R u44 Z2446 44),Z3591⟩,⟨⟨Z776,Z4158,Z776,Z776⟩,Z1581,Z2696,Z3832⟩,⟨Z948,(R u101 Z1891 101),(R u57 Z2919 57),Z3942⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4028,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1213,Z2335,Z3384⟩,⟨⟨(R Z596 u108 108),Z4110,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1440,Z2560,Z3644⟩,⟨Z804,Z1606,Z2766,Z3881⟩,⟨Z999,(R u101 Z1940 101),(R u57 Z3111 57),Z3959⟩⟩,⟨⟨⟨Z386,Z4045,Z386,Z386⟩,(R u57 Z1250 57),Z2366,Z3446⟩,⟨⟨Z680,(R Z4126 u60 60),Z680,Z680⟩,(R u30 Z1505 30),Z2619,Z3722⟩,⟨Z875,Z1732,Z2795,Z3905⟩,⟨Z1056,Z2055,(R Z3233 u64 64),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3997,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1139 7),Z2185,(R u128 Z3305 128)⟩,⟨⟨Z493,Z4067,Z493,Z493⟩,Z1373,Z2404,Z3563⟩,⟨⟨(R u71 Z748 71),Z4146,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1560,Z2681,Z3789⟩,⟨(R Z914 u66 66),Z1845,Z2856,Z3929⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4015,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1194,(R u44 Z2241 44),Z3324⟩,⟨⟨Z548,Z4089,Z548,Z548⟩,Z1428,(R u128 Z2464 128),Z3604⟩,⟨⟨Z787,(R Z4162 u60 60),Z787,Z787⟩,Z1585,(R u113 (R u101 Z2732 101) 113),Z3854⟩,⟨Z961,(R u101 Z1901 101),(R u57 Z2928 57),Z3946⟩⟩,⟨⟨⟨Z334,Z4032,Z334,Z334⟩,Z1222,Z2344,Z3390⟩,⟨⟨Z603,Z4114,Z603,Z603⟩,(R u30 Z1449 30),(R (R Z2565 u49 49) u58 58),Z3661⟩,⟨(R u1 Z817 1),(R u128 Z1641 128),Z2771,Z3885⟩,⟨Z1017,(R u37 (R u7 Z1973 7) 37),(R u57 Z3118 57),Z3963⟩⟩,⟨⟨⟨Z443,Z4049,Z443,Z443⟩,(R u30 Z1293 30),Z2370,Z3467⟩,⟨⟨(R Z699 u94 94),Z4130,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1510 30),Z2630,Z3752⟩,⟨Z879,Z1752,Z2799,Z3909⟩,⟨(R Z1072 u69 69),(R u57 Z2074 57),(R u128 Z3245 128),Z3980⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
