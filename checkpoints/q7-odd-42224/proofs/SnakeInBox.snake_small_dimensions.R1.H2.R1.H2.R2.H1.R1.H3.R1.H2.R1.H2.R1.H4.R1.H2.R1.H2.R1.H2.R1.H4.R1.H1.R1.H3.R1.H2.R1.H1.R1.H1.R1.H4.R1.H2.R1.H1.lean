import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2294912 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 99135754527523827993837576) (lf 132507191877809) (lf 17314234372)) (node (lf 32437539397651) (lf 118761685827734) (lf 3227907) (lf 32437539397651)) (node (lf 3288670247) (lf 123709890978005) (lf 3490145) (lf 3288670247)) (node (lf 94905178124558541550665754) (lf 7584161833) (lf 1835104) (lf 94905178124558541550665754))) (node (node (lf 42334217805837) (lf 15906480325) (lf 991351) (lf 42334217805837)) (node (lf 121508719730837) (lf 66526426865689) (lf 3309861) (lf 121508719730837)) (node (lf 1062952877965025420) (lf 69825498701915) (lf 3309935) (lf 1062952877965025420)) (node (lf 12684992669) (lf 131957033337000) (lf 12684992669) (lf 12684992669))) (node (node (lf 14027071633) (lf 123709085524113) (lf 8389615707) (lf 14027071633)) (node (lf 8191210140627843104918) (lf 123709622493337) (lf 3408201) (lf 8191210140627843104918)) (node (lf 132503030849705) (lf 1843297) (lf 3506553) (lf 132503030849705)) (node (lf 17114325175) (lf 8389500973) (lf 17114325175) (lf 17114325175))) (node (node (lf 118209782161559) (lf 121510599237781) (lf 139104060407996) (lf 118209782161559)) (node (lf 10805780625) (lf 14967087323) (lf 3375445) (lf 10805780625)) (node (lf 1499191) (lf 195720318353476) (lf 92369177608216) (lf 1499191)) (node (lf 5704851525) (lf 13503584177088541573166) (lf 5704851525) (lf 5704851525)))) (node (node (node (lf 78582687194285503361908741) (lf 7969930299079227113608) (lf 1085498367919587504) (lf 78582687194285503361908741)) (node (lf 102265185861787) (lf 48934106603593) (lf 3326211) (lf 102265185861787)) (node (lf 32438747504683) (lf 121510733455517) (lf 3424613) (lf 32438747504683)) (node (lf 12752224443) (lf 7584161865) (lf 2080894) (lf 12752224443))) (node (node (lf 112161730035853) (lf 1712209) (lf 8523800663) (lf 112161730035853)) (node (lf 4228128799) (lf 66526426767385) (lf 3522863) (lf 4228128799)) (node (lf 7449600047) (lf 69825364418591) (lf 3457393) (lf 7449600047)) (node (lf 1564735) (lf 13355992209000642732074) (lf 1564735) (lf 1564735))) (node (node (lf 3422740499) (lf 5839167571) (lf 8523833403) (lf 3422740499)) (node (lf 53328528777233) (lf 136904298930377) (lf 3195211) (lf 53328528777233)) (node (lf 132503030833321) (lf 12986944728738600517664) (lf 3375485) (lf 132503030833321)) (node (lf 140200551866551) (lf 132507057627309) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 117659959279767) (lf 120960776315028) (lf 69826438225983) (lf 117659959279767)) (node (lf 8264866511433774596240) (lf 1810525) (lf 3490133) (lf 8264866511433774596240)) (node (lf 3691307031) (lf 195720318058532) (lf 1277980) (lf 3691307031)) (node (lf 11953868503918762827780) (lf 1974385) (lf 11953868503918762827780) (lf 11953868503918762827780)))) (node (node (node (lf 40134926082057) (lf 1794253) (lf 1085497268139327664) (lf 40134926082057)) (node (lf 15944730714125) (lf 66526963769431) (lf 3522821) (lf 15944730714125)) (node (lf 59927477755949) (lf 123709890928797) (lf 3359079) (lf 59927477755949)) (node (lf 33539064438813) (lf 7047028777) (lf 131953610063926) (lf 33539064438813))) (node (node (lf 1433745) (lf 53331750363153) (lf 7986667575) (lf 1433745)) (node (lf 6375858207) (lf 119311441764505) (lf 3359035) (lf 6375858207)) (node (lf 1450033) (lf 123710025195679) (lf 3424627) (lf 1450033)) (node (lf 69823216672815) (lf 8389501035) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 46731190509573) (lf 5839151123) (lf 1711436586065690716) (lf 46731190509573)) (node (lf 10805829785) (lf 8265118743802991411352) (lf 3440973) (lf 10805829785)) (node (lf 11879653521) (lf 123710025179297) (lf 3473789) (lf 11879653521)) (node (lf 12685025441) (lf 1957999) (lf 12685025441) (lf 12685025441))) (node (node (lf 1677893641) (lf 52232775721031) (lf 14093884496544365527102) (lf 1677893641)) (node (lf 1315075283132653572) (lf 68725718605853) (lf 3424599) (lf 1315075283132653572)) (node (lf 12752183446) (lf 1612353544764571686) (lf 138549740404776) (lf 12752183446)) (node (lf 1630279) (lf 62129722499121) (lf 1630279) (lf 1630279)))) (node (node (node (lf 109961364504713) (lf 100344827939109294114897932) (lf 1007699) (lf 109961364504713)) (node (lf 85837127663780156267462668) (lf 66526963769429) (lf 3244303) (lf 85837127663780156267462668)) (node (lf 90673421238057828838834188) (lf 139103053717661) (lf 3506535) (lf 90673421238057828838834188)) (node (lf 12685107373) (lf 136905372803241) (lf 138551887888456) (lf 12685107373))) (node (node (lf 5435957257) (lf 123709085556937) (lf 2040024) (lf 5435957257)) (node (lf 14966579355) (lf 136903762043081) (lf 3227973) (lf 14966579355)) (node (lf 11215841098488869093392) (lf 140202699579551) (lf 3408249) (lf 11215841098488869093392)) (node (lf 12819325087) (lf 7584194605) (lf 12819325087) (lf 12819325087))) (node (node (lf 1237015) (lf 12544200349672429731908) (lf 1711436585126035516) (lf 1237015)) (node (lf 123705863938201) (lf 6241869907) (lf 3195219) (lf 123705863938201)) (node (lf 8855234388183685070992) (lf 1013431976714764448) (lf 3408255) (lf 8855234388183685070992)) (node (lf 12752126112) (lf 7584210991) (lf 12752126112) (lf 12752126112))) (node (node (lf 972865490711134344) (lf 103367511432038939215052822) (lf 17114710206) (lf 972865490711134344)) (node (lf 1324087980348211239) (lf 68725987057693) (lf 3473755) (lf 1324087980348211239)) (node (lf 8120623129) (lf 860233) (lf 1523770) (lf 8120623129)) (node (lf 1753287) (lf 13577312604388730732592) (lf 1753287) (lf 1753287))))) (node (node (node (node (lf 2483200005) (lf 99135754527527676485877768) (lf 132507057856721) (lf 2483200005)) (node (lf 50031738724379) (lf 122060220711062) (lf 3252619) (lf 50031738724379)) (node (lf 11812544648) (lf 139103322218715) (lf 3514795) (lf 11812544648)) (node (lf 94905178124558541550600218) (lf 8121032777) (lf 1966192) (lf 94905178124558541550600218))) (node (node (lf 112710479126669) (lf 13758931085) (lf 8121147479) (lf 112710479126669)) (node (lf 8117288054694580748428) (lf 66526963769417) (lf 3326245) (lf 8117288054694580748428)) (node (lf 7449468971) (lf 69825498701911) (lf 3375473) (lf 7449468971)) (node (lf 16980091053) (lf 136355079848104) (lf 16980091053) (lf 16980091053))) (node (node (lf 14027202705) (lf 132505178546321) (lf 8389615675) (lf 14027202705)) (node (lf 1318945) (lf 136903762026697) (lf 3424585) (lf 1318945)) (node (lf 16174686383) (lf 53332690051153) (lf 3539321) (lf 16174686383)) (node (lf 17114325167) (lf 7315497005) (lf 17114325167) (lf 17114325167))) (node (node (lf 118209782210711) (lf 121510330671253) (lf 139104060407996) (lf 118209782210711)) (node (lf 123705863905425) (lf 14832853147) (lf 3391829) (lf 123705863905425)) (node (lf 3691405351) (lf 195720318353444) (lf 1245208) (lf 3691405351)) (node (lf 4899512325) (lf 140203907735727) (lf 4899512325) (lf 4899512325)))) (node (node (node (lf 1122313) (lf 8560262142083443769480) (lf 8892402629997261095088) (lf 1122313)) (node (lf 119857371906203) (lf 66526426882133) (lf 3350935) (lf 119857371906203)) (node (lf 58827831877675) (lf 139103053766813) (lf 3457381) (lf 58827831877675)) (node (lf 12617998490) (lf 7584161833) (lf 109963377180726) (lf 12617998490))) (node (node (lf 253969) (lf 53331750395977) (lf 8523800631) (lf 253969)) (node (lf 6375612447) (lf 123709622509781) (lf 3178801) (lf 6375612447)) (node (lf 91277957943850287122169894) (lf 12913153249393756520478) (lf 3482023) (lf 91277957943850287122169894)) (node (lf 69823216705591) (lf 1941613) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 46731190509587) (lf 6107603027) (lf 8255266875) (lf 46731190509587)) (node (lf 53328528744465) (lf 123709622395033) (lf 3244363) (lf 53328528744465)) (node (lf 11879686289) (lf 12986944727638820388896) (lf 3391869) (lf 11879686289)) (node (lf 140200551833775) (lf 139104127393965) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 1253401) (lf 118761551593620) (lf 14093884496544902529118) (lf 1253401)) (node (lf 3020234789) (lf 53332555817045) (lf 3539285) (lf 3020234789)) (node (lf 34638307581975) (lf 1603340847951675428) (lf 1376296) (lf 34638307581975)) (node (lf 117111747322053) (lf 62129856946257) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 92919001391241) (lf 1786060) (lf 1007735) (lf 92919001391241)) (node (lf 51129237020685) (lf 66526426882121) (lf 3547567) (lf 51129237020685)) (node (lf 59927477723173) (lf 139103322218701) (lf 3408231) (lf 59927477723173)) (node (lf 68723570860077) (lf 66528037642313) (lf 138550679928886) (lf 68723570860077))) (node (node (lf 1433759) (lf 62128917192721) (lf 2039929) (lf 1433759)) (node (lf 10805829783) (lf 123709622509769) (lf 3440955) (lf 10805829783)) (node (lf 26941189365801) (lf 140202833862871) (lf 3506547) (lf 26941189365801)) (node (lf 69823216672799) (lf 7315742765) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 117108525703317) (lf 12470404365078758055954) (lf 1711436586065690684) (lf 117108525703317)) (node (lf 123705863954585) (lf 9150562459341049888920) (lf 3457357) (lf 123705863954585)) (node (lf 16174686377) (lf 123710025113761) (lf 3506557) (lf 16174686377)) (node (lf 104466222547104) (lf 7584211051) (lf 104466222547104) (lf 104466222547104))) (node (node (lf 88520954929289) (lf 103367511432038939215151174) (lf 14093884494345342271550) (lf 88520954929289)) (node (lf 3154452519) (lf 68725987057749) (lf 3473751) (lf 3154452519)) (node (lf 1499286) (lf 1908841) (lf 1409068) (lf 1499286)) (node (lf 5839069255) (lf 13577312605488510992464) (lf 5839069255) (lf 5839069255)))) (node (node (node (lf 109962438246537) (lf 14027432133) (lf 1007667) (lf 109962438246537)) (node (lf 85837127663781805736230924) (lf 53332287332377) (lf 3293455) (lf 85837127663781805736230924)) (node (lf 130304812884109) (lf 139103053652125) (lf 3359083) (lf 130304812884109)) (node (lf 12685107357) (lf 132506789159081) (lf 12685107357) (lf 12685107357))) (node (node (lf 5436088337) (lf 132506252353741) (lf 16712007896) (lf 5436088337)) (node (lf 12819095703) (lf 136903762043033) (lf 3227975) (lf 12819095703)) (node (lf 97318524526761) (lf 1008928926708973726) (lf 3424633) (lf 97318524526761)) (node (lf 17114325179) (lf 68727060930605) (lf 17114325179) (lf 17114325179))) (node (node (lf 47832447000599) (lf 12544200349672429731860) (lf 16980476124) (lf 47832447000599)) (node (lf 10805813393) (lf 6241869851) (lf 3227987) (lf 10805813393)) (node (lf 3959873587) (lf 1013431976714698912) (lf 3441023) (lf 3959873587)) (node (lf 12617908384) (lf 69826572574767) (lf 12617908384) (lf 12617908384))) (node (node (lf 972865490711117960) (lf 122610110881943) (lf 17114579134) (lf 972865490711117960)) (node (lf 1384489) (lf 51132995575837) (lf 3211615) (lf 1384489)) (node (lf 8120508441) (lf 860201) (lf 1638472) (lf 8120508441)) (node (lf 1646665) (lf 132507192107241) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 4630683653) (lf 99135754527527676485861384) (lf 132507057660081) (lf 4630683653)) (node (lf 102815008792731) (lf 1777753) (lf 3285391) (lf 102815008792731)) (node (lf 15570698409) (lf 123709890977949) (lf 3375461) (lf 15570698409)) (node (lf 94905178115550791936065562) (lf 8121032745) (lf 2031736) (lf 94905178115550791936065562))) (node (node (lf 112711552966797) (lf 15906611405) (lf 8121147447) (lf 112711552966797)) (node (lf 8117414157133615890572) (lf 53332287234073) (lf 3227943) (lf 8117414157133615890572)) (node (lf 4228243495) (lf 69825498701855) (lf 3408241) (lf 4228243495)) (node (lf 16980091037) (lf 7449976939) (lf 16980091037) (lf 16980091037))) (node (node (lf 7674638256168252833928) (lf 132506252353681) (lf 8523833451) (lf 7674638256168252833928)) (node (lf 53328528793625) (lf 119311307448473) (lf 3457353) (lf 53328528793625)) (node (lf 11879686313) (lf 53332690018385) (lf 3187075) (lf 11879686313)) (node (lf 17114325151) (lf 139104396091597) (lf 17114325151) (lf 17114325151))) (node (node (lf 100066162573463) (lf 120960776315076) (lf 139104060407996) (lf 100066162573463)) (node (lf 15100813465) (lf 14967070875) (lf 3424597) (lf 15100813465)) (node (lf 4228309031) (lf 1603340847951675428) (lf 116558433779736) (lf 4228309031)) (node (lf 5704884293) (lf 16108085422) (lf 5704884293) (lf 5704884293)))) (node (node (node (lf 40133852209157) (lf 8560262142083443753096) (lf 1085498367919390896) (lf 40133852209157)) (node (lf 119859250970779) (lf 48934106603545) (lf 3416479) (lf 119859250970779)) (node (lf 1417261) (lf 123709890928845) (lf 3506533) (lf 1417261)) (node (lf 12752216218) (lf 8121032777) (lf 116560447045686) (lf 12752216218))) (node (node (lf 148437157003280) (lf 62128917192781) (lf 974935) (lf 148437157003280)) (node (lf 6375596059) (lf 119311441764553) (lf 3326257) (lf 6375596059)) (node (lf 16040468655) (lf 123710025195735) (lf 3359091) (lf 16040468655)) (node (lf 69823216705583) (lf 7584194667) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 15944596496389) (lf 5704933395) (lf 8255135803) (lf 15944596496389)) (node (lf 10805829789) (lf 136904298930329) (lf 3260747) (lf 10805829789)) (node (lf 16174686381) (lf 123710025212121) (lf 3416479) (lf 16174686381)) (node (lf 12819341489) (lf 131957301805228) (lf 12819341489) (lf 12819341489))) (node (node (lf 18143619768341) (lf 1761367) (lf 14093884496544902529086) (lf 18143619768341)) (node (lf 2751766533) (lf 53332555816989) (lf 3359063) (lf 2751766533)) (node (lf 12752183446) (lf 1612353545167503430) (lf 100066832859176) (lf 12752183446)) (node (lf 13691846853) (lf 62129856946225) (lf 13691846853) (lf 13691846853)))) (node (node (node (lf 110511187435657) (lf 5436448837) (lf 974931) (lf 110511187435657)) (node (lf 85835946946058649289785356) (lf 66526426882073) (lf 3162383) (lf 85835946946058649289785356)) (node (lf 59926403915789) (lf 123709890863261) (lf 3424615) (lf 59926403915789)) (node (lf 68723570860061) (lf 66527500509225) (lf 131954818023496) (lf 68723570860061))) (node (node (lf 11678236816) (lf 12396644407632368042000) (lf 1693419988264484952) (lf 11678236816)) (node (lf 14966595743) (lf 136904298930391) (lf 3350935) (lf 14966595743)) (node (lf 62125695672361) (lf 123710025162911) (lf 3252619) (lf 62125695672361)) (node (lf 12819325111) (lf 8389533805) (lf 12819325111) (lf 12819325111))) (node (node (lf 10470228117) (lf 1744981) (lf 1711436586065559612) (lf 10470228117)) (node (lf 15100813471) (lf 1794139) (lf 3244369) (lf 15100813471)) (node (lf 132503030800529) (lf 1013431976714764496) (lf 3359103) (lf 132503030800529)) (node (lf 12752224432) (lf 69826572574827) (lf 12752224432) (lf 12752224432))) (node (node (lf 720660063086346376) (lf 103367511432038939215151126) (lf 140203773386943) (lf 720660063086346376)) (node (lf 3691323431) (lf 53332555767837) (lf 3490135) (lf 3691323431)) (node (lf 3691323417) (lf 925801) (lf 131952938975276) (lf 3691323417)) (node (lf 179226167279687) (lf 13577312605488510992432) (lf 179226167279687) (lf 179226167279687)))) (node (node (node (lf 24740957921293) (lf 15906513101) (lf 1666398940255895602) (lf 24740957921293)) (node (lf 121508719730843) (lf 66526426865737) (lf 3326223) (lf 121508719730843)) (node (lf 103365905588364) (lf 9298154428528259072156) (lf 3441003) (lf 103365905588364)) (node (lf 16980091067) (lf 136904835670185) (lf 16980091067) (lf 16980091067))) (node (node (lf 5436219409) (lf 132505178579089) (lf 8523849851) (lf 5436219409)) (node (lf 14966579351) (lf 123709622493385) (lf 3342663) (lf 14966579351)) (node (lf 11879702701) (lf 1144037465621479582) (lf 3449251) (lf 11879702701)) (node (lf 12819292335) (lf 62129722466349) (lf 12819292335) (lf 12819292335))) (node (node (lf 100615985504407) (lf 12544182333624451366932) (lf 16980476092) (lf 100615985504407)) (node (lf 123705863938193) (lf 6107586587) (lf 3277139) (lf 123705863938193)) (node (lf 3691405331) (lf 1013431976446263456) (lf 3473791) (lf 3691405331)) (node (lf 1613893) (lf 8523735147) (lf 1613893) (lf 1613893))) (node (node (lf 1269787) (lf 122060287959238) (lf 140203706269886) (lf 1269787)) (node (lf 2751782949) (lf 68725718556701) (lf 3318163) (lf 2751782949)) (node (lf 171527438139416) (lf 8121098345) (lf 1736788) (lf 171527438139416)) (node (lf 44535120453701) (lf 132507192107185) (lf 44535120453701) (lf 44535120453701))))) (node (node (node (node (lf 4630814725) (lf 114912455614661) (lf 1085498367919587536) (lf 4630814725)) (node (lf 120409073885339) (lf 53332287348821) (lf 3293443) (lf 120409073885339)) (node (lf 127555161366664) (lf 139103053766869) (lf 3391845) (lf 127555161366664)) (node (lf 104466222637210) (lf 8121098345) (lf 2064508) (lf 104466222637210))) (node (node (lf 112160656195725) (lf 14832738445) (lf 1040503) (lf 112160656195725)) (node (lf 1302559) (lf 66526963769369) (lf 3522861) (lf 1302559)) (node (lf 7449468967) (lf 69825364451415) (lf 3441009) (lf 7449468967)) (node (lf 1135011022429847708) (lf 7449960491) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 5570207763) (lf 1080978823225868432) (lf 8523833435) (lf 5570207763)) (node (lf 53328528777241) (lf 136903762026649) (lf 3490121) (lf 53328528777241)) (node (lf 97318390276241) (lf 12986944728738600517712) (lf 3219847) (lf 97318390276241)) (node (lf 105015911309487) (lf 139104396091565) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 117658348617879) (lf 990910679573102740) (lf 2089087) (lf 117658348617879)) (node (lf 15100813457) (lf 122060556427418) (lf 3473749) (lf 15100813457)) (node (lf 4228309015) (lf 195720049623076) (lf 138548666662936) (lf 4228309015)) (node (lf 5704818693) (lf 17047609518) (lf 5704818693) (lf 5704818693)))) (node (node (node (lf 40133852274697) (lf 181426532859980) (lf 1085498367650955440) (lf 40133852274697)) (node (lf 1286173) (lf 53332287348809) (lf 3514795) (lf 1286173)) (node (lf 33538393350181) (lf 139103322218709) (lf 3539301) (lf 33538393350181)) (node (lf 1548349) (lf 8121032745) (lf 117659958689846) (lf 1548349))) (node (node (lf 1302673) (lf 62128917192777) (lf 974903) (lf 1302673)) (node (lf 6375596055) (lf 136903762043093) (lf 3309881) (lf 6375596055)) (node (lf 16040583343) (lf 140202833862875) (lf 3391859) (lf 16040583343)) (node (lf 69823216705567) (lf 62129722712109) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 46731190542357) (lf 6107619411) (lf 2072701) (lf 46731190542357)) (node (lf 123705863954589) (lf 136903761928345) (lf 3342667) (lf 123705863954589)) (node (lf 132503030833297) (lf 123710025212065) (lf 3441021) (lf 132503030833297)) (node (lf 12819341473) (lf 138554371571884) (lf 12819341473) (lf 12819341473))) (node (node (lf 1677910037) (lf 48934106587207) (lf 14093884496544902398014) (lf 1677910037)) (node (lf 3020201989) (lf 51133398294557) (lf 3408215) (lf 3020201989)) (node (lf 1556663) (lf 1612353545167503398) (lf 116559507521576) (lf 1556663)) (node (lf 14228750533) (lf 62129856716849) (lf 14228750533) (lf 14228750533)))) (node (node (node (lf 110512261243017) (lf 6241755205) (lf 974899) (lf 110512261243017)) (node (lf 85837127663781805736280084) (lf 53332287332425) (lf 3211535) (lf 85837127663781805736280084)) (node (lf 90673421238059478307651596) (lf 139103053717709) (lf 3457383) (lf 90673421238059478307651596)) (node (lf 68723570745373) (lf 136905372803273) (lf 136352864600136) (lf 68723570745373))) (node (node (lf 3288473609) (lf 12396716465226405969936) (lf 2040040) (lf 3288473609)) (node (lf 10671579287) (lf 123709622509721) (lf 3547567) (lf 10671579287)) (node (lf 62125695672337) (lf 140202833862815) (lf 3375481) (lf 62125695672337)) (node (lf 12819325103) (lf 7584194637) (lf 12819325103) (lf 12819325103))) (node (node (lf 14228357269) (lf 46734814781461) (lf 14020088513050138345532) (lf 14228357269)) (node (lf 10805813401) (lf 6376104027) (lf 3342673) (lf 10805813401)) (node (lf 16174686353) (lf 8302034753247350751392) (lf 3383707) (lf 16174686353)) (node (lf 12752224416) (lf 8523751535) (lf 12752224416) (lf 12752224416))) (node (node (lf 972865490711134356) (lf 103367511405016791359471638) (lf 17114710238) (lf 972865490711134356)) (node (lf 3691372583) (lf 53332555702301) (lf 3359067) (lf 3691372583)) (node (lf 8120623145) (lf 991337) (lf 1490998) (lf 8120623145)) (node (lf 1638599) (lf 13577312605488242360368) (lf 1638599) (lf 1638599)))) (node (node (node (lf 24740957888517) (lf 14832738501) (lf 8523817079) (lf 24740957888517)) (node (lf 121506572181645) (lf 48933972287513) (lf 3522845) (lf 121506572181645)) (node (lf 129754989985965) (lf 1826911) (lf 3457387) (lf 129754989985965)) (node (lf 103916399599773) (lf 136355549880520) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 11879587985) (lf 132506252353737) (lf 8389615723) (lf 11879587985)) (node (lf 14966841503) (lf 136904298930389) (lf 3375433) (lf 14966841503)) (node (lf 11879702697) (lf 1144036915530088606) (lf 3473785) (lf 11879702697)) (node (lf 12819292319) (lf 8389501005) (lf 12819292319) (lf 12819292319))) (node (node (lf 118208171548823) (lf 12544200349672429617172) (lf 16980345020) (lf 118208171548823)) (node (lf 15100813469) (lf 104576584825608357357961242) (lf 3342675) (lf 15100813469)) (node (lf 3959840787) (lf 1013430876934635680) (lf 3506559) (lf 3959840787)) (node (lf 5167980613) (lf 8523735087) (lf 5167980613) (lf 5167980613))) (node (node (lf 32437673631771) (lf 122060287959190) (lf 3195139) (lf 32437673631771)) (node (lf 22542605918217) (lf 68725718491165) (lf 3408225) (lf 22542605918217)) (node (lf 94905178124558541550665770) (lf 7584161865) (lf 1753174) (lf 94905178124558541550665770)) (node (lf 99135754527527676485877828) (lf 132507192074417) (lf 99135754527527676485877828) (lf 99135754527527676485877828))))))
set_option maxRecDepth 524288 in
private def p2294912 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x139622985c107e50a361e084fc80db0a3417984510a92153c2a984ed09ca140403685888c4b15a40d085728bb70a342ed429b85360bcc33c845087b30fe41fa8233045a0f62036c2f3049210a4191862504ea01b41a4467d85e608bc22882050986153a33dc64703ad02ae04180aa8cf3153c272825e8b6b110c0ca85b48cef177c076c1e701da0d9a33ac1ab08d919ce1e9836c8ccf076c33381d6879715cc1e582128ce310942bb466f863e11da0d8c1b30362125a268c0c906950b5e125808305de134412582d704b502ae12582eb06421342054c0a9015611ba330c449064a19821edc449035a0f6c236466d849a13a2335c4e909c10ede1db84ca8cd3068c2ab4667837e050a28fc5df0a3d19960d481d28cc70f5c213846a8cc306bc23745bf87020f5c2df465b80fa0c7c17346598b7a0fd22fdc05902e5178604081848aaf076c0eb81bf0c3d0cf619e82808a6714cc100454d8bbe13022a3c50f06cd14f62f083f4867b018c19e827c8a6b0a6c02782f504b514ce26085df06cd14c6224852a8a5f1124294452b885217ea294c42707ae11b228fc3910a3b07841b344658346119228dc321064a171a1c5c38b06c5145e2fc856886d70ee41b545038722196227ec0eb06c50566017815889f306d40cc81d30c76187a264c14503a502160cc813d029606dc042803480eb01ec03a82b100d112d6218865a895b12d425644a3896a128a016c4fd0059000627e800084a714d412944a58a6a129225dc535097512662a38498896f151c264447f8a8e11fa095c4b70255002625b8008894f12dc25344dd8a7a1372261c53d0985136e2a684da89eb140c27a44c78a06131a269c52b09a51246295849089ef14ac29444df8a56145a262c52b098913662ab84d889a3155c268441d8a66107226ec5310839136e297841c875314741d444d98a360ea2269c51f07510b7e27c82de89a313dc16f425389b6094a254c4df04a5126e26e825289331364129421989a20862248c4d3043104ae254812a805b126c0164487893200b2004c4910011000624380008cb70a3432d4635852218d22cdc42f0b35197e1bb83628cbb07040ec465b8492016c13a447f88fe000232cc1e1040112c62ab84b089d3155c274453b8aaa14da238c53b087a11c232bc31f04f91956170847a844f089411381208c9b0a7432645118aae14441b64653802e01ea328c54508a1193e21086328c9b0e4c21a464b86520c9c2e3425784ae0962324c3d706dd163e21e84548a97108c212858e87930f24206431d811e0c7212bc25706cd1236246854a8a5b14b43214647837e06f401a464582a2178a321c0130089138e29d85390a7a15342a784e308aa106412c464182a200d231fc24904ed18f611783f88c7701740b8447188e2115231cc54f08a118de21e846e8c6b108c21a44b98a6a12e2319c387086918c600b81068c5f14ec29e85268c5b016413b462b878a116a27fc4ff0a9518a60a281d4899f110c17c8454841f133c1074627860e0b9a12ec2490512078412e850706c11896179825a8c4707841b04187856a10e2042c085030d18860f983708c3f052c09e8034892b04e424a802c8bd30d84285c5e90a1518761da8452892f125c01640b983e60db2046c0b90119186e16784388c3310d430bc4ab06c5132e265820e8baf175c308436b83c20e241b5461585ea184614b86108c2707842ed461183c2097a307c2bb08711836030817080e701cc08144cd87361042242c20f090a1332305c06102e513b62ab84ec8c1303840a881d8816b0e1c1da84350a8a114a01fc0b5007e00d22dbc5b7096105060a080348287055c0a180348c0f0f141094605807e04b401a460387ae0c8c209460184660fe2239c43d08a511c629e854e874b0e941b04039840200e40ff441388e6104c238441b889205fa20bc417083611ba272c53d09c917fe0a281028bfb0f5c1f9439d873a10da264c4c9041d06e60e38188836f06dc0dc45fb864611ba18cc3190bf3069422f45f78aaa15222fac1c3038a00d22f9c1b502e1087e0d1845e83df087c0f74465878e11922f8c3ab05d2116a110c221043e116a02bc08f00ad12362468539086917be21e83c108a517b62d783708bd7110c22a45e98a5615422f3c37706cd17960e08478837306e401a45078a1614ac273449f837a05b2249c493093d12ae25585068bc704fc01a45e18a4a177e2a6850689ff123427f834a88770b3c21d45dd8516176e124825c8bb30f1c22e45d78696170e2e184e28aeb05140a985748bab0ba413245d38b4a14e22e8c2c308770e7421d45098a7a14222e7c153081d173610f81ec8b970abc21c45c9835611ba1ecc3d907a6171e016820f092e151c26445018a0614022e2c54b0b87153427f45c18b6614922dfc3f508d616f62aa85228a2b14f428a45558aae15522ddc53d0a7516e604382e689e309d42ad853d09e116de2ab85488b6b0bf422a452d844e00a2274c52d083912760a980d103b1122e016848b0939123e24784e88b6715342a545b1858e10e22d7c5050b5b155c2884483873210da240c001090612022d5c52b0a1516a618385a7862e084a2d2c54d09c5168e000820f090214d426545a18886114a244c001091612222a2c54b0957153429c4495892a1514255459f87c611e22cec0f506dd166e07b83d906dd) (ReplayFast.packedGroup 6 0x18da2d7c3b5017216bc31044a18002128407840198032040a344c1f304e51a1e1dd84528117023c04546838832198a33cc2e90b1d195e0f08249064607cc100827280b3016413c45ed82a6103229ec1f30bda18820cfc293086904762b5838f0b09021629e83ee804b067c0128085023907c62d6855509e2198c0f886568ce710f4295408780ca158a012c087004a084a0c5c5290b05021e0cf8087031519be29d852a8a7b0f5c29e4655890612fa320c377086918de17982990ca118a60d486368c470e34311452188de04a4235402d805a148202dc3c100b5104e183845a850f0a1c2094345884e0d122edc1a10d3516fe21385be85af113416b4511885a14421bfc37f0bb5133e0ca84ce81730dd405c40ab889a02aa310c3790c450e861d0856a8bc7092c1268489097a083c0fa86728baf0b8419f45cd889a13a228cc6a309811456017801300d201e227ac21b048d0f961bc836285370c8c190868680cb0a6c0328585054e0f9226cc3b5077213fc2c343e58b0a193c29b85550b8a15e4340852e874305ec2c2433d874210da14dc06509ea14542b583e5045e0a940fd834108ce0cf42be829b0bae161c26c8568838f071c0b743e587ca15fa28ac43709ea03ec0fd83e9074113fe0d1857289eb01942bd8439050a0b0c15c857d082615fa26cc1a50bc5130e0d18628867b0abc0fb86890d3a0cf2032c4bf07ee0e74032857a87ef16140bc857680cb10dc25f83e50afe0f5c1b9822f054a01ac032857d053607842eb85870ad2069434a84c3035206dc2bc83f70a5d130e0ea81d7027e1a8225fc577083b05d42b5429b854a10f414d43e586fe0f5c28a43d3809e18521b8c37906e10ea608584d886a30de431042318462081219dc16906e1072e0ef81e30b4501be0b980bb02dd002e241800b0b05016e0f085cc8017016c21c8285086e0dcc2b1839d076a002c15f81870afa15fc2bd8623085a176c0f9850500de1aa2005c57b00161602074c27709ea107201fc3d302160ea2005c3b508720a1421b837301d200fc2b4818f045e0ed40cd857908860a6c229857d0b9615fc0f9800a807f10e414283b501d215a434a85f5007d03a627f818f032a15e40dd803f807e0752038c4f50a19016e1f48563073a072c07481c3038a161c2618439050a10dc1b981a503460d442c085770af615a4117842f00b601bc038804f0afa172c2bf81f30d3e12fc27685ad0c81016e2b983b90b0210bc21c8285086e0dcc1f486550c4615f42e5857f03e6016c28c836d07a211dc19d8211060e0f3422d405b80b607cc21783e909ea09e418f83e508ed19562178439050a10dc1b985050a1a13b42d6848f0c2a15f42e5857f03e6016c320c36d04f20f443374351857e061c2be857f0af615a402785da81d310e4320813f03aa07642c381a508f60d44074464187d20f9423c41cb8382072c23d86410caa1a8433c81d88c8310e40e581c108f60d4419b86410cb919560e0865501d300c4019813f01d119e60a88035017a05b232ac3e50bc913fe11784fe8b9b17a422b44c38906117422f82250caa084a005c3b50a9e154426184f70406002c1fc426b8b9a09aa27fc0c705f213fa0e5c1cb02dd19661da867907e102ce05980668b8b06d40b7459f86ea0f5c32c4531835614c22afc3b50d050da62a7850906d1104e124842d06460f5c20945538386167a1f8c3b507df0dd41b143ed887a0c8c1f8855307de0fb42e243f18ab2157c2d9850108a20fc41a34649884e1922074c0e903b102de05b8066868b154427b85490aaa0dd41eb85fd068a11aa00dc01b00f117de2fb86368b87170c1a3451583e610a414783230a291a9e0c8818088c710fc1d8845285db0bb4190834885030184158828085e30bc4353431b86360f1423146a181b6033401a467b8382075c0ea86a10c09195617086550cf611da358c5390ba3177c14644ff89fe116201fc151027e17d40eb803f08f501962e881f700c91abe26d851280cb0abc03246ad8ab21aae2ef83608d5313b431f454d86c215340ff46a788821152352c5130d47169412c43ff87fe1792350c0b302e11a6e06d80cd0c8e1a6a33ec22f06fe17f214dc3b503c20e2414d80710cf91a7e1bf81f30405171622885c5068d13c61ba842709e119261ba8648817310a41eb80b88d3b084417083c88ca3194421a450b8a161162346c68d04f116761bd859c8d37187c0ea4065850209f405e806489e30f5c1b6441382de05cc0d4805909e2104a2e1c5c304b10ede0ff836d0b5a12fa1d6c3ad076d11161eb85290826111428d43f78abe157426384f7040a0fdc005c00b0262040a223c44708d508061bc82008d330c1c22f469786460d1a33dc1c307c9080627784f30bbe131426f8367040203fc1b8451586da146428a84f50ab609cc20c85528baf013c06382f50bad178e34a867b0c8e03342f181d48d2b036c349c15103b51a461b085078a0e0962347c5a908bd1a3627a85188cb319642a945cd8b9a09a2110c22103d91a2e26e854e8d130abc13e414182aa05022edc1e1053e10b40f9825d0bb6138427385ad098a0db41f581fe8d0f07d425d84ca8d0b014c13443c983da099211ec24f04a2168a0a7c14f047a0f2213dc17104f611ea341c4730b8317041fa4681835205ba33fc28d078219e62d5855108a5154e214832308d5)) (q (ReplayFast.packedGroup 6 0x76228cc4170dba035432281d48807054c36e81d487d70a8c21a43a58806116a1c0c24903e61462134c421070203ac1dc86170d6d07fe151838d028d02be1558268805b07cc0f085370a72150427685ad0bbe131c144863f06a20db4310803903fe02bc09383a507d600b2106c39b047e0832373c5a504b2097c125824d0dcb01442d146e3861e116a370c3130425055606a833506b900360aa800c8327064c2d046df85260c8c02c436781de078c1b345bd8bfa16f429740a7814e191236ec64701ce105a36dc0810106168a266c14909990bc60ca82f087cb03f41f246d985660d522edc0d501ce00d229dc53b08d5082e11f820a834306842ed44118736104225cc33308f5052e0cc814b03aa039c0db401b805e006a00ac06101ca01e400a86470c1907a60f484b909951b5e186830104251b5619782128ccf08ec1af415981ce191a019c03302b116a62d486668da706540a346d18482039c1ae46cf8b5a14dc0cf46cd848a17d2365c2bf087101061ac804106a91afe18986308ceb0b3421c4411847e1042318c3030425184e187845e8b930b2c072835e82e710b40b94059884e0162229c3750c2510a622184528247112409140ad889202b20f5c2bd03d509e621482788b730e6c318432581c20c922c0c42b0ce90d0621585c886130c242dc42d186820b421aec35d0b010d5e1ab858086b70d6c2c0435986b216021aac3550b010d7e1af858081c7038c2c040e781ce1602067c0cf0b01034e069858081ab03542c0432d865a1602182c3050b010c0e181858086030c042c040e581ca1602155c2ab0b010ade15b858085670acc2c042cb85961602122c2450b010d4e1a98580848309042c0423f847e16021a7c34f0b010cd619a8580866f0cdc2c0433186621602197c32f0b010cce1998580847708ec2c0430d861a160218ac3150b010c4e1898580847308e42c043118622160206cc0d90b01037606e8580869b0d342c042c185821602187c30f0b010b361668580856b0ad42c042bf857e160206fc0df0b010af615e85808d6b06740a9841485930b242c0463182a618c2326c1990d7d09ae158826a80ab023c02a40738d6601cc24f44d58736041a11ac39b0c61085610a81e909aa08d22dbc4430b6e151432646b182b61ad2344c0e10d111abe35886b68037017400d40f584921abc07a46c781d60daa2d4c6c701a303440a141eb8b5207aa364c19d03111b1e33381d5037a1aca362c19d08291b0e32381d88d83044c08783f4830f061c2c0407183e610b431f80710c411afe0a5841501a2187a192c1510c8502a619280a9069117a61f181c308f90a5e179838903c20ed414b84190bd10a5e0f0829705e61a4235ec0cb06950d8e1bb810f06c51aee0ce841503ae05440db46ad888616da34dc12f07cd06e60d184f903721aca0a5c1db03ae052c0db4189836a0622121c1a5063500c60eb81db02ae06da006c24300620e6c0064687856209a22e4c4490b9116de0c9868680b70bf402d441783b6075c0df8644835f06bc20b4453830216dc22943d58a8a1162172c44902160f52046c2e5011918ce17c8632882b076c0ea80e1036d09462d8857c849f03840ed423d84a2093c11e81cb082917660d185d88d17161c0ca856884e710a4276855504e519d622486748d031a2c22b45e98bd21142319c3bb032e116221fc43f0762114226ac4b909a918b602a826884f30c8c13c40ad835e0604056846e86d30f041b446138bbe14e428285550b5a13c433182710869048e0d6817f024611b21e6c2110799178e2aa86810a510f861508632842f085c1b0402d805a0f822cec397086d067e1c6819e83d707ac132440f86ea103a20bc44900fe0c9420b86a68a8f117c183821289330cac24c84fa87170ed4229854f0a120e2a20ac3bf06c101361248414801301340044085826a021212bc29704ad141e1bc8506886310b4218403f875e00fa29ec42f0b39105620a85e281d310b4074400983c6002222ac42d08a910c61bc853c807f112c01f40f5886203d2144c42d05110d4621683508447088c0f6440f8d5a14a20b9c2490c2613840f984ed0c5a05ca042c381010900361f3840e8013007c077800d0012151a346c39b02820412344c01300f5157e294853b0c9d0bee17d81e504b10a2612482890d1114461c384fd853a078421a86ab0a71135e21a85110a6d12a61eb83750abd021607583b901090dee1bd84fc86d307841b48450867701942c142378916146c26b8236812b04941b7401d803a0252074c1f306f2136c07485130675122624484a88d070ddc1b645198712078428c81fe86370c6c34d845e81eb03d41a8427583c2179a139c68304e901661c181f3086a14dc276805904e511561a8828f03e61a32146c37b0519051e24684548277040c09d8147006909ce2aa82728d3b0ddc246427389da09cc20c869d08dd141e0f0850706cd11c623884348d73078410046b7871e10d235ac44309d1095e0f085df0b4a095c30846b381c2034401a46a980c217ca351c07700f6017c00980348c730bcc31c45c18b82114a2cac387071a16520f5c1eb042508de11b834684f7070413d45db8bb6155a34fc3fb0bc919ee33d85e4801701ac005469d835205b234dc30b04250886183822104c9134e14e843487ab0f5426944d18466134234ac3b5070e) (q (ReplayFast.packedGroup 6 0x65c037c14b0ae501b600583770b0900460ce86128017002c10580ff0b0610dc1cc856b002203ac037401180da07841288563053e002c07f8583086e0e642b5801106f214cc0f9820080df03fc2c182510ac601b414f800b086e0e642b5806f009e061c2bf817502e615da037c0ff0b0615cc0a6800b0ad2189426e400b80de15fc128856301fe160c21b83990ad601b41bc800b0b12109c2e5857d04f2144c13d8573040a0f4429e836f0aee06842b483d301fa139c2d5851c84f709442b180ff0b0610dc1cc856b00da002c2c4832101d60e042c3420580da0de4037857f01fe160c2e5857d03c210dc1cc856b04a2158c00882a50016162413c84c1040a08a40a6840d07560f1c31085870a1210f431c42798b4a177c28f83d30c4203ac1d585730c4a053408f406f84a2158c03682a501fe160c21b83990ad6002c2c4817503e615dc03785fb04f101be12880ff0b06158c21b83990ad605d42bb827b00de050a13dc00b0b1201b4128856301fe160c21b83990ad613cc26f8351084e07cc1bc836d07a2004415284c5040608a427785df081a0eac1f2425181fe160c21b83990ad6002c2c4842700da19d43078439058e15fc14286570af903fe07f806d001616241b48439056a0afc2bf85af0af9082e365857c8403061c2bf41998cd215ca07fc0ff0332158c03685b1052e15f207fc00b0b1206642b1806d045e161c307857f051e0c8c2d8857d03c2092407f85c28333002c1b140f5873a12fa036c06d0b0e10e42bd82c30afa0ae42bf82490592002c2c4832301ea158c0cc8577096a13bc2d285350ad2069418d833a8333002c2c484390af60b0c2be82b90afe0b2421b8397050e160a036c4390af60ae42bf82c30afa03d42b182c90016162421e806d076a16742c140f58c3615ea005c00b0ac616c42be80f50b0610e433a8285059e0aec2bd857f052e08bc105858681ff0ba417a85168017002c2bd839d097e07040b7400b81ea07ec005833c81eb10e42ce857b01ea0b6c24185630aa615ac1bf85db02ea0b742bb40f58b3a15ec1bc80f501fe158c100857d086e120c15f82af0ad615fc0ba842d03e615dc1ff81d903aa17941e883e306da1a8428985690bbe16cc14685730332133c2bc420181fe158c100857f0906107413d85768403095407f80f50b3a09b416882010ad6054c2a980e28403095407f859d04da0b442bd81f3085a07842b1828502ea08042bb828905ba0c7c2f485da81ff16742bd8285058e0aec166857d0afe0bcc0f08249085a07cc283825909061384273856b0b5a131407f837081eb16742bd81c1037615dc2bc844302b610bc2b182bb04a215fc07a8390885f070432a4413829a15ca16dc2db0723120c2b542db887219d414282cf058e0aec2bd857d0afe09240f0839103e610b416d437f8b0e002c2b5837f0afa17642b980eb07031474286848f07a6090e121856886ff161c1bf8213062f0c5c315437f882605d42bb869f086d0da62c386bf08720afc2be82b50afe0b342b1858706d20dfa10fc21f0ae50da6027851686cf06642b9436380ca162207ac42f01e900ee01d8521046d06c623f81b0864310f417980eb06d1082e0f9837503c2082c1c0404d83c2079402642eb8cf61622139c58704e615e213bc38d06cd04a61908446822304441b14049809209da092c2eb04b10256094809481f3049407c455b87860ecc0f086e68a9b112436d86a684eb092c17782588133078414e825f09d6139c24985ab04ea188407783c3022a1b6c04c452b826e180225cc1790ac50ef61fb856283670f5c0fa84bd09760ef42fe83f5007a08b424581b308890ef61d783bd0536111c265443f8a7e13dc33e413f827e1aea159c2b3066612e436885f48683056c0d584490302196c1a0440987d215d41cd840887b30df41ec420f887e11441df820e808b03840ab80448a070e341f582570a710ede1fa83b707e505760ae866c89bb037c0ed44b383ae075406a8142892b18740f8854888af0af431643ed81be0c4410843b7807a12521a1c5e90bb60d6a0fec3d709e20d840fe83f2860f10f41f6859e843709941e4821b06bd0b7632e83ff086d0b6e35c8289063e11dc1e883b706da0d0c35240ff81fe140a16cc30704c9082e2f8854c82db05b40c082db05ba1a020b6c4b3096213742a482d908ad038e2ed81d8801b003432340b382da02cc0ec409f8736082a03dc0e30026011403d852b013e0d7a105c0170596082a298c24506bd14b60df863a8a5714b41af451d86f214720e6c39f020d01e600b82cb00f101ce03984170a5619140e6863a80e704fc039452b820601cc00986c289ab0b04188868481a7038c069803488ab038c120835c884b0d6c1ac823f05a5084615e823f06bd02fe108823b06b602fc19f43498596194a0b5c15303a5059e0b5857b0a5605940b3832308a905ae0b58587087a14ac0d5857903520a44212817702f215ac2b180170692160c20ac15309a90d2605a818f082a075c09fc13f0d6500ee01d834882d705e40bb852b03560c8c148842506ee10d429b857902d609ce2b186b50ad505ae2d6864902d609ca295c52b087a14c42c3452b85221094295855b0b761902298c17902ee0a442b1856b0c7e14dc2aa85310c0615e435ac6b50b0518fe2128640868f005c162807a807700ec1a3461781ca) (ReplayFast.packedGroup 6 0xb9e30a85d304f5095e173825685f7035c0ed42e785d20bd40d2846085cb190416742db85d2014c34342d580a60ae413340b187ae15242a885ad0aaa13dc2cd8663016214a2168c3d103a1033e1ac8041019e00d2118c3d10461037606e828306b5069e0cf8034811f023c0d34029811e00a2013c08f004d028e0518568819f033c2b440dd81ba15a215dc3150ad10a0e1828568819b03342b440a1814215a206dc0db0ad1035e06b85688337066c2b441a5834a15a2011c0230ad1027604e856884bb119c1f3425988ce0cfa118c4770b11080623d858883d711e42c441d188fa16220e4c3370b1107160e285888387070c2c441c1867216220ddc1bb0b1106f60e08588833f0f8c2c4418388ea16220b6c1c90b1102660c8809882d311040b64059852601620afc41f03d505062118452816f0bd405b40678896019a092c24b0249047621e846c82330ebc172410b883e0f8207ac0f507ed0056165801481d30b2c22a406d80da0b3a05fc00b023902e620f86cf0171026e005840d080e05041d14097865e1622031c063066a09fa00fc0970136007c36d40b7809e031c04d4037806e08c2059c3330b1102960a982da8113121c2e384810216057c2f04071814a15a2033c3b3075100be1858568801b110c17e86d28003000405f83030112117a000c067001a002c000807105a60b44017824501ce0aea044c071016600042b1800b0112191c1fb40b38002019c05f83030016050c0e883310849022603880010166000403ec14d0ac501c6005800d017e0c0c000832d05ce01f42b181f707ee0224038400d817e0c0c11f800d065a1b62006c0010ac6002c1d083f700020b440a9800d016501f605f83030bf1000605f83030bf20b3c2b480bf0606116c05f8303050e02242bc8191034215ec1c6807d056e15fc033857d05aa0eac04980eb000102260ce803080fb02fc181845f033a02fc181806701ca068410083590662050c1af8245059e00d416885890c2e06f42be85790afe15ec2bb8449051609240ad80e880cf02fc181806703420b041104067859e02fc18185630632115c05f830305a2162420f8613033a063c37183ab050e08841558067011214dc29c84b10aaa177c2bc857b071a0d0403e85770352002c1d08153093e038a044c57b033e15fa004c15f0012120203ec44905aa11bc18f862700fa06040c1815f06c2042c0e54067858202dc03383310c4d019e160806680e30a0c031808880030a2c038843104ba05a400040938492078414e83650a1e1434253848f0bba0bec12c80510096024c08c83078216168a161c29d0bbe0b0a069c0d3056e1a8a16dc0e503b508ee0a98410817f0b3c16d8213017e05c60bd8562817f0c4c11d82d101ca199c1ad82b7067e02fc05e817105bb05dc2bb42db8c0e0b440058213047615ac0a9840d0d36185c2b1816f07ed0b4616883c50daa0b6c1a186cd08f50b6e16883c50c610b4635f845a859f002c2c242cd885615da164c6ad07261232163c1430c2d0b0e2ad8622805b00b421a40d981b215a215fc14509fe076a058c0b1076d0aee1af85d706b9014e029856884030c0c1004025804a15a215cc3110ad10ad626a856881bf037c2b442b3832a17aa157c1950b4100c601884b285530e3c357427b871a0faa131c42107820ddc246819284b7039413d419989fe066435981bd027a07520bec14500dd00c60db80e70061016e0cb805a808f011c24d4001809e0144025817d000212ba0f7c26303dd079e126804b04b501360f3804c8347068c2b9410d821a0f3203dc10d00f5089e1138572854b13342b94033821a00ca14fc64d0ae506e60dc8572804b00942b94297898615ca14ac5570ae50a3e26485728513187c2b9428788ca15ca13dc4f90ae509e62ff8572827b04f42b94029821a00a208dc11b0ae5094608683ce828b05142b94121824215ca08fc11f0ae5069e08681a684730f1c2b94149829215ca119c29d071a078427184d284171914332413f827e1b120d9c103020a005c1cf4139800e158a094c3d7085614dc29f85ad0aaa13dc278859b025207d40d984bd097612b41d683f307ea08cc09c41a383461a3a09dc13b0ae5081e32381d4840b0e1c1b584ab09a508061968358829f053c2b941f188421a0a0f5c53b0869068611f85c8830f038428a4175876a0c1a0b9c3bb07e9055620f869d0bdd03fe1c980ff0c5e18f207fc39307d501b61c6857a807b056c0d5841a800f0a140058585054e0a542bf82a10afa0aa42bd800700da0c3c2bf8265040e00f41aa406d84fa00f619681ea800f002c2c282a90af60a542bf82a7000e0acc2c44007800e002c2c28587052a15fc154857b054e0a1401e8583047e055434683a0807b10f424a4007801616142c3843d054215f414a857f055215ec1538285007a15e434583ed0b060ed4005858507ae07c41c385050a46001a01ec18f001616142c3843d054215f414a857f055215ec153828500da03fc2c183b5007a065c2b480df0622002c2c2841f07ae05cc235831f06120d5c11c821282e715642ae85df09ee04441fa403d8b0e160c1da800b0b0a0a9c15082a900da052c1eb81730ab215742ef84f7000f197c1b083f507e6001c01e821482e7160c2b981450b0e10f429481a903a9053600583f68297002c1d040ff847e0fb40aa85690286)))) (q (q (ReplayFast.packedGroup 6 0x36050802305c6039c0e281bd03760b3c219805b0b060e1c1da800d01e6063c0158041856e0ef2015c04106ba0ba411484590aa213dc015400d81ce10cc080800d012e0ef2050c02305c6039c02d81c5038606f40dd82cf0142160c122835b01ba0aec10940a18866035407983bd056e034c05080ce805708c41f9402385c6016c0dd80f30046023c015409781ce046a015c02300b6060c04b80b3037a0b3c21983f7005504be0738645086600341698245025d00ae17180e7038a06f40dd802b020200342b1811b85821452080c43300d20ef2015c14f05c500362a58433060215fc2bc857b0afa0a4c006402385c6016c07981c50c8a060c05980e7037a06ec167843301aa160c122820d081a04bc00c802b0c4a191416986430046094206ac0f30c4a152c0738433077a01a428a82c10af215ec2db857c8117075c0ea80d50c09016e0a585870ac615ac0e58203059e0e3c10b811b026a022c2c8805b0c2e0b1c09981c90802040209ac38f078204d42e8852507ea0f4417085768237085c10181730aee046c2c14173842e072c07580e502e6075c0c7857908860e2a10bc207059d016e14282c1059615f402d858a8397080c11e82170ac6072c2c9423f8c760a2211ec56d0ac2072e07281ca842f085c2b1419f833e0b8210bc2cf040e085c11bc5830826185a10bc0e5071e0ed417b8109053e0a0c0c7857902620a2422181c905a21702103c1bd05ed080e0b081ef85ee0b3a0f6c30d0ccd05b612085c8811703940de81d903ae0174047803302da050404541cb8506072c144406980d201e20d7c23f035e10420f4c387076a038a04ec053068d00b614e83870059016e17e805b083202720c6c2330af505b60b6818c813b0f0404e414f829e084a0b1c0530582058c13341e3836a0d9c14781c70bb507460f781a083970724182416f837a05ba0d7c01906a901762d482c7011e01742f941ad83b20126024864482e7037c0dd819b03ad058e33381ec82b30b8c0f541218c4a04820a1c0d703b6075c0e28288811b02341ab407185720b0402980708283025c1824109852a0564084413d838a0b8c0a1824e825f04bc1af413383a20724163412b86fa0f5c327862f02e5048614a80cd01b60a24103411d81b600d2084c1d503ae04f42ed40f381ce1a4a064c15105c502a617483c8813f15ec167841f070607cc26b404983920802013c027024100ae16782e3037a09142bb835f058212e2007c2cf070604e42b1802b001e0cac1018049045217b42b54039809215ac16780c90152157c2c185870842027c2bd838303e610d429b85390a8215542ef85b3098e19cc08e846f07ba0f7c18f80f3007207842be82c101ca02941ac818f0cf1032602482cf02720a4c04f857a81530b3c05480010abe160a024c049019204e2024c0a9059e0e14210855f0b0600042c382e50a6e14e42a084ed0aaa177c2d984c7023a11bc1ee83df064e03cc084857b03e600e40f181cb047a01242744109859e1084000858705ca14dc2aa811d07a214e42ef828d01f608fc209840d0032068418540f386520c9c325848b077e085c10740c981520b3c210828505260a2c2bd857d019208fc079846f063e0406072835c81e700042c380fb059e15642ef85b3051a0bdc0d0825b05d20ae4159857881930b3c145857d0152160c1eb81410316157426f81f10c9209c407e81010b7e0fc426c86130b0d027e13681f9059e10842b580a9013e160c1eb855f031615642ae807309be15dc0f8864904de058c26d40a9859e1084148866f05c900ee29b85550a821404054803a803f0a4434b400581d6108417285370a8614e42a084b10aaa124c2ef8501035e0dec2f383c3000a032411b810901e606b41ef813302550016176801f000a07a20efc22b03bd0c460598200860316542c183890b2d055e0ab81d885c306f40f54283837a076212ec19b03a501c616a822300e108960008586825f00641ae840d05c209640c1411b8a5a0b1a03dc617011e06dc122807a813b0784348401982360ff41fd8019013a002c1de8617025e0974083801305c5046e04e820d001600641de809d00020894052818f02a6185c17482cf0b0e1b5c10982830236163c2a284210af615f41c184d28237029400081bb05c6023c122811b06490b8e0e281c3006908361cd823f0b9d07be1658017069207bc10641bf887a1942071c3d5086900660df809d00161614174800102a6100c0c780e3003206a4180831f05c6107c00385670bee163a180c09d080606fc00c81cf0c8e09141ae82850002054c071818f05d20b8e0a9800b0b0a04141b980c10b0d00660a981d901ce0354346801881c706f40ec80e3069e067c0e841bf80e602762b5830b059e0bdc0728225013a0a140748617080a0d74170821281d303940de8647037e09141ae82e1017902762d4818f01ca0ba4000809d06020b040748617058e10141ae81c90b0e02fc06040e9858203940de8647037e09141ae80bd8c16096204ec5a901ca0894000809d05c20d3418e80a100ee02f403082c704b206f204ec5a9031e039411282e90002161c0748617058e101402e809c81d306f432380c101d20e542bd40c1883e11c204ec35d01820b0404e82e306390c2e00583098742158a182c1bd04010bde16e856a83bf0f0c17b802103be1242181c15305f5) (q (ReplayFast.packedGroup 6 0x76000837502b60034224842b077214bc20785590aba136c26f804c803700041ba800d07ae0ee428285230a920fc436084728033035c04e40058342006411d4001801a0b3c20f8021000a160c0008587032e17bc2a785bb006e00340008587032e17bc2a785bb083e0ddc21a82850036008c17b401b800202940a9807a8013088400d80bd06b10016010800d059e160c0028197001204e40aa4009801a065c20f843d05f207fc2bd85b9007e15aa002c583059e0034010841f0866161c1bb80050ac604e41de80c7074210d436485370a86150429f85790aaa124c280866105da00bc02186df03be00a40c8800d0892155425884cb090a0024274812304a6011c2e38081003900be0a9857b07360412002c2cf001a161c1bb841f005e15ac17b80eb000a07ec151827b0dbe07dc01685390afe0eac14082570af900160108587001a160c167802f05ee16a40ce8579031e15ac0758377083e15ec01886b7005a14dc29c83c3076616942ef85e703ba00f42be8005058a175201ec00d05ea02ac07681e70b4500c6148860b0afd00be035800d0b060b3c010841f01f601cc1398577032206ac0ad85b90af609ec29b85390a7e12c42aa85df03be00f42c08277074e1532014c3dd00cd008600682cf083e160c01783c1005200c42a785bb004200de09c8640804300341e080310a9e16ec20f8377004210d2018c4730326063c018857880430ddc006843d004201cc2d4856b031e19fa010c0df08660bdc010857d053a07442bd4029859e003401783c10b06107c21980370ac604e41d083f706ee10d429c85b308e6064c0c780290af100de167802f001a10f41e0841f01ae00dc2b580bf05ee18dc2be805305520a14148807700c215fa01bc0d7001a10f420f8073008a15dc0b3857f06ee18dc0df82db0af900be2c182430b0d00a60da81c7006e05aa011c5a900ba06d40474021857208440b183bc801b008c0258021001a00a407d82cf071e158c01782f7037a016c2bc83670311016e267854f0b7618d4306857e805f03ec31280d705ee081c11f81d2805300bc167856300960034010856b0052051421981b2805301cc338814505f200a414f818f0af2110c0ff82350af500be0108625028600bc0a285608097161c167804b004213fc175805788660ef2025c021059e066417b82bf052e038417140498c4a051417d404585320a8c2be809d0af500de066811c806b15bc039858c805f07540ed80db05c5008601082cf0ac610cc0b783f68057117c22e802f0c0d00a609e81d501a2075a010c02b001a0b3c1bb8421004200a41dc857b0b0e0a8c07f82c9008204c42bc80d700ad00a601480eb0af6161c15183c1005900a62c1856b08420ddc2bd8587054601041318303033615e2010c2cf08420ddc219802b001a00841f483b9073e15ec13d82a3045e14fc13484f70ad60fe4098810480430b3c01080fb0069008622782cf005601ac0068583009215ec2b5827300e615dc010857d0d1e00dc03483170052016c0a9807305c6073c0098515008a041c13083a4806f0c5c01582b10442084a010c15b03220a8c210837705ea078416180370a26130401083c30766026402586e480d30c5c039854700b6071417181cf002601d202dc49d0c12069c0f540498b06069402485a905ed015e0dd825c807f0f040cb82f90a160a32015c02b001a0b3c01f856b04d20a4417b857f037a183201fc02b059e00d62c182f7033e06f435981570c7600d2015c00d0b72160c167842106ea0ee402b80730aee00ac2c381970c6601042a4854f05320a44284857f07de03bc01f843b0402070402d403f835206ec2bc815b0d6205a42148081091100ae039800d0b72160c167857706ea0ee402b8017027e15e40ad803f0afa0b1401581f90afe0a4432785390a7e177c27b836103ba082411483f307a205640398186805710ec0d981510c8a0b8c015405b8c8a06ca01fc42106ea0ee417a82990c9e00b429b85390b7603bc2d685a50d5600fc02681e703ca17342d14057802e035c20a858300920b3c04e85870afa10841dc829905e61a54327802d04c607a4220853f0af2063c08784f703760f6405381d28093035c0d281d701920bea021c3d303c213ac27384930b5614741b08115022602da01bc24b04ea1134335402183c20bd431086910a0a143c28685090832092c12684b1094e123c30a805100420c1c0c2817f012201fc04a8117006e0222010c02104560862020c3c1032e0be4071402d86ee108430c402b83820802006c00d004705bc0a6400d80560034000856300e6039401182c10dc60c3c1af821d06b2072405980690a2a091a011c02b0ac603940d6800d0056158c01181a5038600b402b80d2805b00340158001059e15f40e2856300e619c42c180e500d215fc016857a804703cc171802280570b3c2198309001a07bc18281c905c20394141812d006a010c02081ef01ca0a0c006830503920b84096803500020b3c1bb831f0282085c188802b033a06942bc84ff031e15ac2c184d90afe15f407582490dc205b42bd86c7012616ac177844d01060b7a020c2c1061e0d7a015c2170047022c0f5400d8b0e05bc00682cf00b610cc02481d901ca0ef2006c0a100460b8c073805b038a06f40dd82cf08660034122835d06b6006411d86d70082191409780130205) (ReplayFast.packedGroup 6 0x42401182f6800b0014003857c800b002c0068005083e00040078583082601bc2bc85b50a9e16ec2b182a10c81003e17e800d087a10cc1da8451077a178c2a4400b800a00040058563086603d41d0858709fe1462005c01b001600142b1804f0542003408585390b4a097c0f0857a80170ba400d80050ac6003408585390bbe002c31183ab0b0e1364230400b8002087c2cc4005801a107c000800501f60e3c005843d05fa0bdc12d8579032a051c119828b0af600542bf400b800a03ec00082f70332161a002c00d083e003c00583770ad6004c2c180a5000a063c0c640138ad601cc2bb800d087a00041da80b108a1002e000800a801f000417e800b81ca008c2b54007800e0ad40054007859e001c07d82f7001e000400582c101ca160c00e8236801f00841da800f0af20abc2a485ad0a9e14241da80070cbe003407e8648801f0004005800701f6096c17b400b859e05c4003c56b000e007c00b800104f1001e00f86750b0a003400f8073059a003c072800707d219d412a8027087a0ed42bb857b002615e415781950a9202d4149800a802700040a28367051e06dc00981cc804f00040728023857e161a00fc01f004300042c384ff061e1a641e58460803f0b3c2198007077a003420f843d000204e40f180b50af2063c0ca80df051e06a42af4007800e15aa00ec64701d214c2007c0010c4a0364038400b883e10f40ca81ab02b6002a003c5830036001c002800100920a7c2bc80730aee056c006814901ca07640d480a5031e0b3416081ed087a095401c800b0a9202a42c7400b8962155427480ad030211bc04080830931001e00585850b0600040a4800d003610f400382bd041a06bc1e8831f06ee04e40af40078036160c0058563000201b42bd800d083e052421e8007086a14dc29c85410b5a16cc26383f702fa100c2bc818f0c4a0acc17882af08c60bfc1d584b7003a13ec2bf81f306a2027c02c83d1024e11a4007864a803b07dc006841f086a14dc2aa82ab04fa018c18f815f08de0f440d4809b06a6076200dc2250b05000e2b5800100120bcc1678299001a10f420f801b03c209ec28185390b4a16cc30881250006083c25180f080370b3c004801b0b0615ec00084130736158c1798299001a10f420f83770c6e10d41d583b1077e14dc2a085ad0a0200ec14d81f107a20f7c205851b04521af200dc00905e60b3c006843d0b06107c00080730b7215ec13d85030a6e14e42d285770c22057400184a08023104c11a40098afa0b3c2b58583000215d400880090b0e003420f827b0a7216940f08299000213fc14382e904be158c027802a801300040044011800215d414c85830012161c006841f000213fc11c828705d20ddc2b182e50af614dc2a08409054a16b428083d1045207c41b7801f069607d406180cb018a12ec20b848701ee15da004c58709fe08e4143822700920afc07080268003000400680850ad60034167841f00120ddc008801a801304e400d82cf05460a1400e81fb001200041f48023032e01cc010402381ca0ae402982d500e21a2411184f5033602340514021801a002421e80010c3a15242aa85ad07d2062c32481650aed007600d800d00020b3c1bb841f0772007421a85390bbe188c2be401d853a15f200dc2cf001a107c1bb801b0272007200dc57b003600842b5401b803615aa010c02104aa002400c8197005100860068009059e0ddc20f8021008200642bd4021801a002421e8001077215ec00c83450c65006e2be82cf001a107c1bb801b003b10d429c85df0039006e167800d001215ec00083b9083e0ddc21e802301ca0a2c03c8073001a002421e800107d2006c2bb857f0aaa008402f818b031e082a011c6370af900760068009087a0b3c20f8001016a04440954011886a14fc27b85390bbe14dc2d68001001a0b3c1bb83b903f900260068001059e107c00881fb0b0e0074011856b01d605ec10285630afa05dc07282c1061e00242bb4023801a00442c3801d00020b3c011857d061e00b42bb80730a32069401880b90afd00c602a80ae805b00442c382cf086605841de801d004615f418781fb01ca0b0410d4023800200341678377083e0ee427e401d80020ee400682cf083e10fc13d4011801a0004042800d0af600c400082cf06ee0ee400e857d002215dc0198139001a0b3c20f800106ee10d429f84f70a72177c1dc83d7005a0fd401183f28023161c0088579061e12e40d585c9045216f200ec56b001a161c0188001059e0ddc1dc801d0aee1b2403985190af2158c09c81a50216013c29b85390a7e16b42aa85a50bbe00dc16b836103ca132c2528001001a14bc07c8648803b161c167843302c20ef42b5813f003a15e2019c00107d2003401a82c100e6039400a8571061e1b8c0b68359021a191c12c803303b100c6000800d010a00c4000800d0ad615dc0398086806f000408c800c806315ec00682cf02ce00041bb83b9006215f42c3857f055a00dc1b081dd04ca0b642d340378002003416783770772141428485ad0aaa149c324859b0a5617f40b2822d088900c600682cf02ce0004017c377083e0a640948434803b00340d5801c8053003421e80010c3a153c28483b907ae0dd432c84a909ca008e1b080ef026e0852010c00d085610f4000861d0a92155432c84a90a52057407781370361))) (q (ReplayFast.packedGroup 4 0x3e004800505f200340008145083e06fc06083ab031e047a005c0030afa00040d1800500ae158c1538009001a161c17c8377018206542e2857880130054167857702f2005403e8009001a0014167800f0026059c00540138002004a004c0030aca163416781770011004e024856c8017014c2b5857f003209aa004c003000201242b74003859e001412a80030016002400080130b06005c27f85a902e1004e12a82cf0016001400182dd0011002e006800500ca158c005801300e615aa005c5630026002c0008017037215e400682cf083e001414c8387086a14dc2aa866107b614e433b85410a020bd426885a503ce11fc24b4013801e15dc0098005059e0a64006841f070e10d429c85a500160bd40f3800105ce140c02884a0802f000c2c3400b8016005600081208017003416780050aee0a6400584490356157a009c00d059e00140b3802e801f15dc0bb82ce8017000401285788007002c0018171059d002e0058003801a10f412a8005059e000c20f869480170014179800d087a0b3c20f82990d2a0e3c0a3818f0b0616a416e40078afe1aa42bc4005859e001c2be800500021894084800b000a037c000862508660ef417b828f014a160c009800f0af5004e1da800d083e1442007c001002e01e405d813a8017001406f80010c4a) (q (ReplayFast.packedGroup 2 0xe3c002800d083e002421e82f9000e15fc14883230c6a1b7c0df817507620efc01d4007800a003420f800904da0ac4030800704fe133c18f85490aaa18a4306400f85ba00041bb800f0023068c2c3400f801615ac002800d083e002421e82f9001e160c1da81bf068a1142007c0050002003c15180110af5) (ReplayFast.packedGroup 0 0x1678001000615f2000c00f0016000400880730ad6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294912 : (runProg 5 (evenMask 217) (s2294912,get4 s2294912 0) p2294912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  intro h26 h28 h50 h58 h64 h66 h73 h90 h96 h113 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4029 u26 26) u90 90) u115 115)
  have good : Claims4 f s2294912 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z1842,Z2895,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z605,(R (R Z2220 u105 105) u123 123),Z3321,Z605⟩,⟨(R u28 Z975 28),Z2356,Z3762,(R u28 Z975 28)⟩,⟨Z1470,(R u51 Z2654 51),(R (R Z4027 u26 26) u90 90),Z1470⟩⟩,⟨⟨Z267,(R u101 Z1937 101),(R u57 (R u51 Z3001 51) 57),Z267⟩,⟨Z697,Z2239,Z3495,Z697⟩,⟨(R Z1126 u85 85),Z2385,Z3824,(R Z1126 u85 85)⟩,⟨(R u96 Z1540 96),(R (R Z2696 u114 114) u115 115),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨(R u71 Z369 71),Z2055,(R u57 Z3111 57),(R u71 Z369 71)⟩,⟨Z754,Z2262,Z3653,Z754⟩,⟨Z1215,Z2435,Z3863,Z1215⟩,⟨(R u96 Z1586 96),(R u50 Z2771 50),(R u96 Z1586 96),(R u96 Z1586 96)⟩⟩,⟨⟨Z529,Z2156,(R (R Z3208 u125 125) u128 128),Z529⟩,⟨(R u96 Z801 96),(R u101 Z2304 101),Z3707,(R u96 Z801 96)⟩,⟨Z1341,(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3940,Z1341⟩,⟨(R u50 Z1726 50),(R Z2830 u39 39),(R u50 Z1726 50),(R u50 Z1726 50)⟩⟩⟩,⟨⟨⟨Z61,Z1866,(R Z2907 u128 128),Z61⟩,⟨(R (R Z646 u69 69) u73 73),Z2225,Z3327,(R (R Z646 u69 69) u73 73)⟩,⟨Z1025,Z2362,Z3778,Z1025⟩,⟨(R (R (R Z1495 u85 85) u89 89) u125 125),(R u50 Z2659 50),(R (R Z4033 u26 26) u90 90),(R (R (R Z1495 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z2011,(R u57 Z3011 57),(R (R Z298 u66 66) u69 69)⟩,⟨(R u7 Z713 7),Z2243,Z3543,(R u7 Z713 7)⟩,⟨(R u7 Z1149 7),Z2401,Z3829,(R u7 Z1149 7)⟩,⟨Z1553,(R Z2722 u49 49),Z1553,Z1553⟩⟩,⟨⟨(R u1 Z401 1),(R u57 Z2067 57),(R u57 Z3118 57),(R u1 Z401 1)⟩,⟨Z773,Z2266,Z3663,Z773⟩,⟨Z1221,(R Z2458 u64 64),Z3873,Z1221⟩,⟨Z1592,Z2795,Z1592,Z1592⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R (R Z2166 u105 105) u122 122),Z3231,(R (R Z545 u67 67) u73 73)⟩,⟨Z806,Z2329,Z3713,Z806⟩,⟨(R u28 Z1349 28),(R (R u50 (R Z2566 u49 49) 50) u58 58),(R (R Z3962 u26 26) u90 90),(R u28 Z1349 28)⟩,⟨(R Z1734 u33 33),Z2859,(R Z1734 u33 33),(R Z1734 u33 33)⟩⟩⟩,⟨⟨⟨Z161,(R u101 Z1891 101),(R Z2911 u128 128),Z161⟩,⟨Z657,Z2229,Z3338,Z657⟩,⟨Z1091,Z2368,Z3784,Z1091⟩,⟨Z1508,(R u50 Z2663 50),Z4046,Z1508⟩⟩,⟨⟨(R u71 Z321 71),Z2029,(R u57 Z3015 57),(R u71 Z321 71)⟩,⟨(R u7 Z725 7),Z2253,Z3589,(R u7 Z725 7)⟩,⟨Z1182,Z2412,Z3837,Z1182⟩,⟨Z1571,(R u50 Z2758 50),Z1571,Z1571⟩⟩,⟨⟨Z458,(R u57 Z2080 57),(R (R Z3179 u58 58) u64 64),Z458⟩,⟨(R u96 Z790 96),Z2271,Z3674,(R u96 Z790 96)⟩,⟨(R u96 Z1225 96),Z2468,Z3877,(R u96 Z1225 96)⟩,⟨(R u96 Z1646 96),Z2806,(R u96 Z1646 96),(R u96 Z1646 96)⟩⟩,⟨⟨(R u28 Z560 28),Z2175,(R Z3235 u64 64),(R u28 Z560 28)⟩,⟨(R (R Z885 u17 17) u26 26),Z2339,Z3719,(R (R Z885 u17 17) u26 26)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R u51 (R Z2618 u49 49) 51),Z3997,(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨Z1765,Z2875,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1931,(R u57 Z2924 57),(R (R Z189 u66 66) u67 67)⟩,⟨Z677,Z2235,Z3385,Z677⟩,⟨Z1101,Z2374,Z3791,Z1101⟩,⟨(R u96 Z1528 96),Z2691,Z4112,(R u96 Z1528 96)⟩⟩,⟨⟨(R u7 Z341 7),Z2048,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R u7 Z341 7)⟩,⟨(R u71 Z746 71),Z2257,Z3635,(R u71 Z746 71)⟩,⟨(R Z1203 u32 32),Z2427,Z3859,(R Z1203 u32 32)⟩,⟨(R u96 Z1582 96),(R u50 Z2766 50),(R u96 Z1582 96),(R u96 Z1582 96)⟩⟩,⟨⟨Z493,(R Z2138 u58 58),(R (R Z3184 u58 58) u64 64),Z493⟩,⟨Z797,(R u37 Z2281 37),Z3699,Z797⟩,⟨Z1231,(R Z2484 u128 128),Z3882,Z1231⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R u51 Z2813 51),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩⟩,⟨⟨(R Z597 u92 92),Z2195,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z597 u92 92)⟩,⟨(R (R Z938 u3 3) u17 17),Z2345,Z3738,(R (R Z938 u3 3) u17 17)⟩,⟨(R u28 Z1404 28),(R u51 (R u50 Z2650 50) 51),(R (R Z4018 u26 26) u90 90),(R u28 Z1404 28)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R Z2885 u64 64),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z1843,Z2897,(R u1 Z43 1)⟩,⟨Z609,(R (R Z2222 u105 105) u123 123),Z3322,Z609⟩,⟨(R (R (R Z1017 u82 82) u83 83) u92 92),Z2358,Z3763,(R (R (R Z1017 u82 82) u83 83) u92 92)⟩,⟨Z1471,(R u51 Z2655 51),(R (R Z4030 u26 26) u90 90),Z1471⟩⟩,⟨⟨Z288,(R u101 Z1938 101),(R u57 Z3002 57),Z288⟩,⟨Z700,Z2240,Z3496,Z700⟩,⟨(R u7 Z1145 7),Z2388,Z3826,(R u7 Z1145 7)⟩,⟨(R u96 Z1541 96),(R (R Z2697 u114 114) u115 115),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨(R u71 Z370 71),Z2056,(R u57 Z3112 57),(R u71 Z370 71)⟩,⟨Z758,Z2263,Z3654,Z758⟩,⟨(R u96 Z1217 96),Z2437,Z3864,(R u96 Z1217 96)⟩,⟨(R u96 Z1588 96),(R u50 Z2772 50),(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩,⟨⟨Z538,Z2161,(R (R Z3209 u122 122) u125 125),Z538⟩,⟨Z802,(R u101 Z2311 101),Z3708,Z802⟩,⟨(R u28 Z1343 28),(R (R u50 (R Z2563 u49 49) 50) u58 58),(R (R Z3942 u26 26) u90 90),(R u28 Z1343 28)⟩,⟨(R u50 Z1728 50),Z2841,(R u50 Z1728 50),(R u50 Z1728 50)⟩⟩⟩,⟨⟨⟨Z141,Z1869,Z2908,Z141⟩,⟨(R (R Z647 u69 69) u73 73),Z2226,Z3328,(R (R Z647 u69 69) u73 73)⟩,⟨Z1032,Z2365,Z3780,Z1032⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),(R u50 Z2660 50),Z4038,(R (R (R Z1498 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z2022,(R u57 Z3012 57),(R u7 Z304 7)⟩,⟨(R u7 Z714 7),Z2250,Z3545,(R u7 Z714 7)⟩,⟨Z1151,(R Z2404 u39 39),Z3830,Z1151⟩,⟨Z1566,Z2753,Z1566,Z1566⟩⟩,⟨⟨Z447,(R u57 Z2070 57),(R u57 Z3123 57),Z447⟩,⟨Z776,Z2267,Z3665,Z776⟩,⟨(R u96 Z1222 96),(R Z2461 u64 64),Z3874,(R u96 Z1222 96)⟩,⟨Z1597,Z2799,Z1597,Z1597⟩⟩,⟨⟨Z546,(R (R Z2167 u105 105) u122 122),(R Z3232 u64 64),Z546⟩,⟨(R u50 Z877 50),Z2330,Z3715,(R u50 Z877 50)⟩,⟨Z1358,(R (R u50 Z2567 50) u58 58),(R (R Z3981 u26 26) u90 90),Z1358⟩,⟨Z1749,Z2862,Z1749,Z1749⟩⟩⟩,⟨⟨⟨Z184,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R u57 Z2919 57),Z184⟩,⟨Z670,Z2231,Z3339,Z670⟩,⟨Z1094,Z2369,Z3786,Z1094⟩,⟨Z1509,Z2664,Z4048,Z1509⟩⟩,⟨⟨(R u71 Z330 71),Z2031,Z3052,(R u71 Z330 71)⟩,⟨(R u71 Z736 71),Z2254,Z3593,(R u71 Z736 71)⟩,⟨Z1183,Z2414,Z3840,Z1183⟩,⟨Z1572,(R u50 Z2760 50),Z1572,Z1572⟩⟩,⟨⟨Z479,(R Z2086 u33 33),(R (R Z3180 u58 58) u64 64),Z479⟩,⟨Z791,Z2273,Z3675,Z791⟩,⟨(R u96 Z1226 96),Z2470,Z3878,(R u96 Z1226 96)⟩,⟨(R u96 (R Z1653 u92 92) 96),(R u51 Z2807 51),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩⟩,⟨⟨Z577,Z2191,(R Z3236 u64 64),Z577⟩,⟨(R u51 Z924 51),Z2341,Z3721,(R u51 Z924 51)⟩,⟨(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123),Z2647,(R (R Z3999 u26 26) u90 90),(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123)⟩,⟨(R u51 Z1773 51),(R Z2880 u64 64),(R u51 Z1773 51),(R u51 Z1773 51)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u101 Z1932 101),(R u57 Z2925 57),(R (R Z190 u66 66) u67 67)⟩,⟨Z678,Z2236,Z3388,Z678⟩,⟨Z1122,Z2375,Z3801,Z1122⟩,⟨(R u96 Z1529 96),Z2692,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨(R u7 Z343 7),Z2051,(R (R (R Z3104 u92 92) u122 122) u128 128),(R u7 Z343 7)⟩,⟨(R u71 Z748 71),Z2259,Z3645,(R u71 Z748 71)⟩,⟨Z1209,(R Z2430 u103 103),Z3860,Z1209⟩,⟨(R u96 Z1583 96),Z2768,(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩,⟨⟨Z503,(R Z2140 u58 58),(R (R (R Z3205 u122 122) u125 125) u128 128),Z503⟩,⟨(R u96 Z798 96),(R u37 Z2285 37),Z3701,(R u96 Z798 96)⟩,⟨(R u57 Z1248 57),(R Z2485 u128 128),Z3883,(R u57 Z1248 57)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2815,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩⟩,⟨⟨(R Z598 u92 92),Z2203,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z598 u92 92)⟩,⟨Z970,Z2347,Z3752,Z970⟩,⟨(R u28 Z1414 28),(R u51 (R u50 Z2651 50) 51),(R (R Z4022 u26 26) u90 90),(R u28 Z1414 28)⟩,⟨Z1818,Z2886,Z1818,Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z1844,Z2901,(R u1 Z44 1)⟩,⟨Z628,Z2223,Z3324,Z628⟩,⟨(R (R (R Z1018 u82 82) u83 83) u92 92),Z2359,Z3775,(R (R (R Z1018 u82 82) u83 83) u92 92)⟩,⟨Z1472,(R u51 Z2656 51),(R (R Z4031 u26 26) u90 90),Z1472⟩⟩,⟨⟨Z293,(R u101 Z1939 101),(R u57 Z3003 57),Z293⟩,⟨Z704,Z2241,Z3501,Z704⟩,⟨(R u7 Z1146 7),Z2392,Z3827,(R u7 Z1146 7)⟩,⟨(R u96 Z1542 96),(R u37 Z2703 37),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨Z386,Z2057,(R u57 Z3116 57),Z386⟩,⟨Z765,Z2264,Z3656,Z765⟩,⟨(R u96 Z1219 96),Z2440,Z3866,(R u96 Z1219 96)⟩,⟨(R u96 Z1589 96),Z2793,(R u96 Z1589 96),(R u96 Z1589 96)⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R (R Z2164 u105 105) u122 122),(R (R Z3210 u122 122) u128 128),(R (R Z540 u67 67) u73 73)⟩,⟨(R u96 Z803 96),(R u101 Z2317 101),Z3710,(R u96 Z803 96)⟩,⟨(R u28 Z1346 28),(R u50 (R Z2564 u49 49) 50),Z3951,(R u28 Z1346 28)⟩,⟨(R u50 Z1729 50),(R (R (R Z2855 u103 103) u115 115) u117 117),(R u50 Z1729 50),(R u50 Z1729 50)⟩⟩⟩,⟨⟨⟨Z156,Z1870,(R Z2909 u128 128),Z156⟩,⟨(R (R Z651 u69 69) u73 73),Z2227,Z3331,(R (R Z651 u69 69) u73 73)⟩,⟨Z1076,Z2366,Z3782,Z1076⟩,⟨(R (R (R Z1499 u85 85) u89 89) u125 125),(R u50 Z2661 50),Z4041,(R (R (R Z1499 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2025,(R u57 (R u51 Z3013 51) 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z720 7),Z2251,Z3551,(R u7 Z720 7)⟩,⟨(R u71 Z1165 71),Z2409,Z3833,(R u71 Z1165 71)⟩,⟨Z1568,(R u50 Z2754 50),Z1568,Z1568⟩⟩,⟨⟨Z451,(R u57 Z2074 57),(R u57 Z3124 57),Z451⟩,⟨(R u96 Z787 96),Z2268,Z3666,(R u96 Z787 96)⟩,⟨(R u96 Z1223 96),Z2462,Z3875,(R u96 Z1223 96)⟩,⟨(R u96 Z1634 96),(R (R Z2802 u114 114) u117 117),(R u96 Z1634 96),(R u96 Z1634 96)⟩⟩,⟨⟨Z547,Z2170,(R Z3233 u64 64),Z547⟩,⟨(R u50 Z880 50),Z2333,Z3716,(R u50 Z880 50)⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),(R u51 (R Z2615 u49 49) 51),Z3982,(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z2863,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨Z185,(R u37 Z1906 37),(R u57 Z2921 57),Z185⟩,⟨Z673,Z2233,Z3382,Z673⟩,⟨Z1095,Z2370,Z3787,Z1095⟩,⟨Z1510,Z2667,Z4110,Z1510⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z2033 u39 39),(R (R Z3073 u58 58) u64 64),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z740 71),Z2255,Z3613,(R u71 Z740 71)⟩,⟨Z1195,Z2415,Z3854,Z1195⟩,⟨(R u96 Z1580 96),(R u50 Z2764 50),(R u96 Z1580 96),(R u96 Z1580 96)⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z2117,(R (R Z3181 u58 58) u64 64),(R (R (R Z487 u66 66) u73 73) u90 90)⟩,⟨(R u96 Z794 96),Z2276,Z3691,(R u96 Z794 96)⟩,⟨Z1227,(R Z2482 u128 128),Z3880,Z1227⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2808,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩⟩,⟨⟨(R Z593 u92 92),Z2193,Z3257,(R Z593 u92 92)⟩,⟨(R u51 Z926 51),Z2342,Z3722,(R u51 Z926 51)⟩,⟨(R u28 Z1402 28),(R u51 (R u50 Z2648 50) 51),Z4013,(R u28 Z1402 28)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2881 u64 64),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩⟩,⟨⟨⟨Z261,(R u101 Z1934 101),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z261⟩,⟨Z688,Z2237,Z3390,Z688⟩,⟨(R (R Z1123 u82 82) u85 85),Z2380,Z3805,(R (R Z1123 u82 82) u85 85)⟩,⟨(R u96 Z1530 96),Z2693,(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨(R u7 Z344 7),Z2053,(R u57 Z3106 57),(R u7 Z344 7)⟩,⟨(R u71 Z749 71),Z2260,Z3651,(R u71 Z749 71)⟩,⟨(R u96 Z1210 96),(R Z2432 u103 103),Z3861,(R u96 Z1210 96)⟩,⟨(R u96 Z1584 96),Z2769,(R u96 Z1584 96),(R u96 Z1584 96)⟩⟩,⟨⟨Z525,(R Z2141 u58 58),(R (R (R Z3206 u122 122) u125 125) u128 128),Z525⟩,⟨Z799,(R u37 Z2294 37),Z3703,Z799⟩,⟨(R u57 Z1251 57),(R Z2486 u128 128),Z3884,(R u57 Z1251 57)⟩,⟨Z1712,(R u51 Z2817 51),Z1712,Z1712⟩⟩,⟨⟨Z599,(R (R Z2217 u105 105) u123 123),(R (R Z3262 u123 123) u128 128),Z599⟩,⟨(R u28 Z972 28),Z2348,Z3756,(R u28 Z972 28)⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),(R u51 Z2652 51),(R (R Z4025 u26 26) u90 90),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,⟨Z1819,Z2889,Z1819,Z1819⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z1845,(R Z2906 u128 128),(R u1 Z45 1)⟩,⟨Z635,Z2224,Z3325,Z635⟩,⟨(R (R Z1021 u83 83) u92 92),Z2361,Z3776,(R (R Z1021 u83 83) u92 92)⟩,⟨(R (R Z1494 u85 85) u89 89),(R u50 Z2658 50),(R (R Z4032 u26 26) u90 90),(R (R Z1494 u85 85) u89 89)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u101 Z1940 101),(R u57 (R u51 Z3010 51) 57),(R (R Z295 u66 66) u69 69)⟩,⟨Z705,Z2242,Z3534,Z705⟩,⟨(R u7 Z1148 7),Z2394,Z3828,(R u7 Z1148 7)⟩,⟨(R Z1551 u90 90),(R u37 Z2716 37),(R Z1551 u90 90),(R Z1551 u90 90)⟩⟩,⟨⟨(R u1 Z396 1),(R Z2060 u103 103),(R u57 Z3117 57),(R u1 Z396 1)⟩,⟨Z771,Z2265,Z3658,Z771⟩,⟨Z1220,(R Z2456 u64 64),Z3868,Z1220⟩,⟨Z1590,Z2794,Z1590,Z1590⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z2165 u105 105),Z3211,(R (R Z541 u67 67) u73 73)⟩,⟨(R u96 Z804 96),(R (R Z2325 u105 105) u125 125),Z3712,(R u96 Z804 96)⟩,⟨(R u28 Z1347 28),(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3958,(R u28 Z1347 28)⟩,⟨(R u50 Z1732 50),(R (R (R Z2858 u103 103) u115 115) u117 117),(R u50 Z1732 50),(R u50 Z1732 50)⟩⟩⟩,⟨⟨⟨Z159,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2910 u128 128),Z159⟩,⟨Z652,Z2228,Z3337,Z652⟩,⟨Z1087,Z2367,Z3783,Z1087⟩,⟨Z1500,(R u50 Z2662 50),Z4042,Z1500⟩⟩,⟨⟨(R u71 Z320 71),Z2028,(R u57 (R u51 Z3014 51) 57),(R u71 Z320 71)⟩,⟨(R u7 Z723 7),Z2252,Z3586,(R u7 Z723 7)⟩,⟨(R u71 Z1175 71),Z2411,Z3835,(R u71 Z1175 71)⟩,⟨Z1569,Z2757,Z1569,Z1569⟩⟩,⟨⟨Z453,(R u57 Z2076 57),Z3158,Z453⟩,⟨Z788,Z2269,Z3670,Z788⟩,⟨Z1224,Z2465,Z3876,Z1224⟩,⟨(R u96 Z1635 96),(R (R Z2804 u114 114) u117 117),(R u96 Z1635 96),(R u96 Z1635 96)⟩⟩,⟨⟨(R u28 Z549 28),Z2172,(R Z3234 u64 64),(R u28 Z549 28)⟩,⟨(R u50 Z883 50),Z2336,Z3718,(R u50 Z883 50)⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123),(R u51 (R Z2616 u49 49) 51),Z3990,(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z2869,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨Z187,(R u37 Z1910 37),(R u57 Z2922 57),Z187⟩,⟨Z675,Z2234,Z3384,Z675⟩,⟨Z1100,Z2372,Z3789,Z1100⟩,⟨Z1520,Z2690,Z4111,Z1520⟩⟩,⟨⟨(R u7 Z340 7),(R Z2034 u39 39),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R u7 Z340 7)⟩,⟨(R u71 Z742 71),Z2256,Z3620,(R u71 Z742 71)⟩,⟨Z1198,Z2418,Z3858,Z1198⟩,⟨(R u96 Z1581 96),(R u50 Z2765 50),(R u96 Z1581 96),(R u96 Z1581 96)⟩⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z2126,(R Z3183 u58 58),(R (R (R Z491 u66 66) u73 73) u90 90)⟩,⟨(R u96 Z796 96),(R u37 Z2278 37),Z3696,(R u96 Z796 96)⟩,⟨(R u96 Z1228 96),Z2483,Z3881,(R u96 Z1228 96)⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R u51 Z2811 51),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩⟩,⟨⟨(R Z595 u92 92),Z2194,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z595 u92 92)⟩,⟨(R u51 Z935 51),Z2344,Z3733,(R u51 Z935 51)⟩,⟨(R u28 Z1403 28),(R u51 (R u50 Z2649 50) 51),(R (R Z4017 u26 26) u90 90),(R u28 Z1403 28)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R Z2884 u64 64),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115)⟩⟩⟩,⟨⟨⟨Z264,(R u101 Z1936 101),(R u57 Z3000 57),Z264⟩,⟨Z696,Z2238,Z3458,Z696⟩,⟨(R (R Z1124 u82 82) u85 85),Z2382,Z3806,(R (R Z1124 u82 82) u85 85)⟩,⟨Z1534,(R (R Z2694 u114 114) u115 115),Z1534,Z1534⟩⟩,⟨⟨(R u71 Z368 71),Z2054,(R u57 Z3110 57),(R u71 Z368 71)⟩,⟨(R u71 Z751 71),Z2261,Z3652,(R u71 Z751 71)⟩,⟨(R u96 Z1213 96),(R Z2434 u103 103),Z3862,(R u96 Z1213 96)⟩,⟨(R u96 Z1585 96),(R u50 Z2770 50),(R u96 Z1585 96),(R u96 Z1585 96)⟩⟩,⟨⟨Z526,(R Z2143 u58 58),(R (R (R Z3207 u122 122) u125 125) u128 128),Z526⟩,⟨(R u96 Z800 96),Z2299,Z3706,(R u96 Z800 96)⟩,⟨(R u57 Z1254 57),(R Z2487 u128 128),Z3885,(R u57 Z1254 57)⟩,⟨(R u50 Z1724 50),(R u51 Z2824 51),(R u50 Z1724 50),(R u50 Z1724 50)⟩⟩,⟨⟨Z602,(R (R Z2219 u105 105) u123 123),Z3319,Z602⟩,⟨Z973,Z2349,Z3759,Z973⟩,⟨Z1469,(R u51 Z2653 51),(R (R Z4026 u26 26) u90 90),Z1469⟩,⟨Z1839,Z2892,Z1839,Z1839⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2294912 ok2294912)
