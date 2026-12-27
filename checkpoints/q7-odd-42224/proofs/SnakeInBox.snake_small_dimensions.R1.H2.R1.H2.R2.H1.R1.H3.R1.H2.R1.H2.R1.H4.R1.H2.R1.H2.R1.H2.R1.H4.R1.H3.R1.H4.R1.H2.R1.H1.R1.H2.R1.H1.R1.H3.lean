import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s1710106 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12214829110) (lf 286725) (lf 286725)) (lf 127005875314855) (lf 14698602707) (lf 3187075)) (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (lf 97318390276241) (lf 9224371956933029675162) (lf 3490121)) (node (lf 118209782161559) (lf 9224227824150620029098) (lf 108203214755541699262988326) (lf 3408255)) (node (lf 12819095703) (lf 44535120437257) (lf 1941713) (lf 116558702215196))) (node (node (node (lf 4630683653) (lf 1597504) (lf 4630683653) (lf 4630683653)) (lf 1044931881915941000) (lf 990910679573217428) (lf 3260687)) (node (node (lf 1543675923) (lf 15301836900) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 1826911) (lf 3408215)) (node (lf 119307280507029) (lf 69823350956079) (lf 15638257893) (lf 12483354682)) (node (lf 88521357631641) (lf 8560262142083443753096) (lf 2023635) (lf 13892911144))) (node (node (node (lf 40134926016521) (lf 14362001475) (lf 40134926016521) (lf 40134926016521)) (lf 11068532859376786243596) (lf 9076798002144061472918) (lf 3178785)) (node (lf 46732801122309) (lf 1499191) (lf 12986944727638820388896) (lf 3424613)) (node (lf 10404369013426501148690) (lf 565315) (lf 7449976939) (lf 1015815)) (node (lf 1351717) (lf 6241755205) (lf 2023655) (lf 117659287601196))) (node (node (node (lf 24740957921293) (lf 126457259802696) (lf 24740957921293) (lf 24740957921293)) (lf 12819226795) (lf 14564384969) (lf 3211577)) (node (lf 117108525670533) (lf 3691421721) (lf 13134550210374361710628) (lf 3424627)) (node (lf 8117414157133615939724) (lf 125908377247941) (lf 15906726117) (lf 116558433779736)) (node (lf 99517413531813) (lf 1827023) (lf 16846250171) (lf 125356405981236)))) (node (node (node (node (lf 1335429) (lf 13087752250) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 46734814781461) (lf 3260675)) (node (node (lf 3288473609) (lf 14228095060) (lf 3288473609) (lf 3288473609)) (lf 797232803100295312) (lf 53332555816989) (lf 3260747)) (node (lf 6715326495144419672198) (lf 9224227823600260169882) (lf 9076870068535266394310) (lf 3539327)) (node (lf 53328528793629) (lf 99135754527523827993837576) (lf 1712305) (lf 126454307012636))) (node (node (node (lf 11074183301) (lf 14227767360) (lf 11074183301) (lf 11074183301)) (lf 58826892337187) (lf 1761367) (lf 3277077)) (node (node (lf 10403111059) (lf 1032316) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 53332690001951) (lf 3539287)) (node (lf 119307280490633) (lf 69823216705567) (lf 15638257833) (lf 13422878792)) (node (lf 88521156264080) (lf 1794253) (lf 2056371) (lf 125355600674856))) (node (node (node (lf 84122371432581) (lf 15302418532) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488486540) (lf 48934106603593) (lf 3326251)) (node (lf 99516071190675) (lf 93696104730988573316399126) (lf 6778806307) (lf 3408231)) (node (lf 120407060603027) (lf 1630403) (lf 7181459499) (lf 85772107743256)) (node (lf 55528894275619) (lf 100344827939109294114897932) (lf 16577781943) (lf 11543756844))) (node (node (node (lf 95118293082253) (lf 14228774996) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 14564368537) (lf 3391803)) (node (lf 1237015) (lf 4362510377) (lf 125909316706469) (lf 3449251)) (node (lf 4228128799) (lf 8412670172895966150788) (lf 15906480301) (lf 126454038577176)) (node (lf 125905424130181) (lf 53331750363153) (lf 208915598884972) (lf 102266795671606)))) (node (node (node (node (lf 1335443) (lf 116560715481146) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 12544200348022960848916) (lf 3449251)) (node (node (lf 5436219409) (lf 126458199326806) (lf 5436219409) (lf 5436219409)) (lf 3557187619) (lf 53332555767837) (lf 3211601)) (node (lf 18143619768341) (lf 103915996946589) (lf 9076870068535266164902) (lf 11274616839)) (node (lf 53328528777241) (lf 128106595147913) (lf 1007715) (lf 98967321215016))) (node (node (node (lf 188423) (lf 15435874368) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 103367511432038939215052822) (lf 3326231)) (node (lf 46730922074131) (lf 1387137825643986964) (lf 105785658223678075989245982) (lf 3408225)) (node (lf 972865490711134356) (lf 105015911309487) (lf 15638241481) (lf 14228185172)) (node (lf 6644129827) (lf 1794243) (lf 1126035161941164210) (lf 98967589650476))) (node (node (node (lf 110512261111941) (lf 1597564) (lf 110512261111941) (lf 110512261111941)) (lf 4228259887) (lf 48934106505241) (lf 3309873)) (node (lf 117110136283283) (lf 855784546461073558) (lf 15369789603) (lf 3228009)) (node (lf 120409073868947) (lf 46734412161093) (lf 15772442795) (lf 100065759117336)) (node (lf 55528894341157) (lf 15906480325) (lf 16510681304) (lf 12080144436))) (node (node (node (lf 9961593105864873607174) (lf 1695840) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941055115281) (lf 6376104027) (lf 3375425)) (node (lf 47832447049751) (lf 1405158271735988264) (lf 1062977070778040484) (lf 3391869)) (node (lf 4228112407) (lf 7896134315035445444742) (lf 69826438291503) (lf 94568469331996)) (node (lf 8412490009117514285188) (lf 5839167571) (lf 208915598770268) (lf 109963377180726)))) (node (node (node (node (lf 1089541) (lf 126456320278586) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 121510599237829) (lf 3178765)) (node (node (lf 11879587985) (lf 15435874400) (lf 11879587985) (lf 11879587985)) (lf 12282405043) (lf 68725718556701) (lf 3473749)) (node (lf 2214797333) (lf 1564735) (lf 57731273269289) (lf 12080701492)) (node (lf 35736342700049) (lf 7969930299079227113608) (lf 679987) (lf 11274838056))) (node (node (node (lf 1237127) (lf 1695811) (lf 1237127) (lf 1237127)) (lf 59926672416811) (lf 9076798002144061571270) (lf 3277083)) (node (lf 46731190542357) (lf 103366241173652) (lf 53332689952801) (lf 3514795)) (node (lf 1269787) (lf 4362592305) (lf 1908905) (lf 1106016)) (node (lf 15235063971) (lf 1679437) (lf 8523800631) (lf 13087637548))) (node (node (node (lf 6198790635083801870468) (lf 116561655005256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449600047) (lf 53332287234073) (lf 3506485)) (node (lf 99516071190661) (lf 1107989974220062870) (lf 8634112179769926238370) (lf 3309935)) (node (lf 10478164982626875768844) (lf 55531042021381) (lf 68726792478765) (lf 13087473688)) (node (lf 99517145063587) (lf 778319) (lf 8389615707) (lf 13893009460))) (node (node (node (lf 1433759) (lf 1015887) (lf 1433759) (lf 1433759)) (lf 11215908654132681310224) (lf 14832853147) (lf 3375433)) (node (lf 100615582834835) (lf 11585104751532957909018) (lf 61029942616135) (lf 3506557)) (node (lf 12819112095) (lf 44535120453701) (lf 1076488969238724782) (lf 10469507100)) (node (lf 56628540153895) (lf 5839151123) (lf 14093884496544902529086) (lf 117659958689846))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214845494) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 14430134419) (lf 3195139)) (node (node (lf 1140957193) (lf 14227865684) (lf 1140957193) (lf 1140957193)) (lf 11879686313) (lf 1810525) (lf 3162443)) (node (lf 100615985488019) (lf 9224227824150620029082) (lf 108203214782563297027211302) (lf 3441023)) (node (lf 14966579351) (lf 48933703852041) (lf 1941681) (lf 117658213859356))) (node (node (node (lf 10000343173) (lf 13422362688) (lf 10000343173) (lf 10000343173)) (lf 25841543503907) (lf 972894631594852500) (lf 3293455)) (node (node (lf 1812111379) (lf 15301853284) (lf 1812111379) (lf 1812111379)) (lf 12282388643) (lf 53332690034775) (lf 3424599)) (node (lf 119307817394327) (lf 69823350956063) (lf 1908967) (lf 524295)) (node (lf 88521223381137) (lf 12175328519692063703106) (lf 2023603) (lf 116559507521576))) (node (node (node (lf 40134926082057) (lf 14362894422) (lf 40134926082057) (lf 40134926082057)) (lf 130303739076749) (lf 9076798001593970114710) (lf 3424547)) (node (lf 83417800140907063963435012) (lf 3691405335) (lf 1859683) (lf 3457381)) (node (lf 87421711769747) (lf 680003) (lf 7315742763) (lf 1106044)) (node (lf 55528088969251) (lf 5167947789) (lf 2023639) (lf 11543511084))) (node (node (node (lf 24740957888517) (lf 13422788680) (lf 24740957888517) (lf 24740957888517)) (lf 12819226791) (lf 14564384921) (lf 3227961)) (node (lf 117110136348821) (lf 4362526761) (lf 13134568224772871192612) (lf 3473779)) (node (lf 8117414155484147122316) (lf 125908377182341) (lf 15906726061) (lf 117657945423896)) (node (lf 95119098552453) (lf 1958095) (lf 16846119099) (lf 126455917625396)))) (node (node (node (node (lf 1597573) (lf 109963645616186) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 12544200349672429731908) (lf 3285391)) (node (node (lf 5435957257) (lf 14228111444) (lf 5435957257) (lf 5435957257)) (lf 1466419) (lf 68725718605909) (lf 3342667)) (node (lf 7895918115861830975622) (lf 103916399665325) (lf 9076870068535266394278) (lf 10200743943)) (node (lf 53328528793625) (lf 99135754527527676485877768) (lf 1071986469257216176) (lf 10469998620))) (node (node (node (lf 13221666949) (lf 14362001472) (lf 13221666949) (lf 13221666949)) (lf 58827831877675) (lf 103367511432038939215151174) (lf 3211543)) (node (lf 14161207443) (lf 1482805) (lf 69825498701855) (lf 3211615)) (node (lf 119307817394313) (lf 69823216672815) (lf 128108608430249) (lf 1695751)) (node (lf 1335331) (lf 1925325) (lf 1859795) (lf 126455112319016))) (node (node (node (lf 92918464454789) (lf 15435874371) (lf 92918464454789) (lf 92918464454789)) (lf 8707709974640019669132) (lf 48934106603545) (lf 3457325)) (node (lf 117108257235091) (lf 105015642841255) (lf 7181492323) (lf 3424615)) (node (lf 120409073885339) (lf 1728707) (lf 109412288176133265261609002) (lf 92369177608216)) (node (lf 55528357437477) (lf 14027432133) (lf 16577650871) (lf 100067638165556))) (node (node (node (lf 95118293049477) (lf 14362001487) (lf 95118293049477) (lf 95118293049477)) (lf 26941189365801) (lf 14564270233) (lf 3522875)) (node (lf 47830836387863) (lf 4362510361) (lf 128108474179749) (lf 3187075)) (node (lf 6375612447) (lf 1630279) (lf 1067481769849749676) (lf 10201563160)) (node (lf 99517413499013) (lf 12396576851988690042896) (lf 208915598884956) (lf 12214337590)))) (node (node (node (node (lf 1597587) (lf 117660227125306) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 12544200349672429617172) (lf 3514795)) (node (node (lf 9731940489) (lf 14362312790) (lf 9731940489) (lf 9731940489)) (lf 3557187603) (lf 68725987057741) (lf 3375445)) (node (lf 1677910037) (lf 103916332548268) (lf 1908841) (lf 11275395112)) (node (lf 35736342732817) (lf 119310502109321) (lf 1007699) (lf 100066832859176))) (node (node (node (lf 319495) (lf 1015872) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 103367511432038389123694614) (lf 3408153)) (node (lf 46731190509587) (lf 99517816152213) (lf 122610177917086) (lf 3440993)) (node (lf 972861642219094152) (lf 105015911309471) (lf 15638241449) (lf 14362001415)) (node (lf 87650737709102135901454371) (lf 1925315) (lf 2023543) (lf 100067101294636))) (node (node (node (lf 92919001391241) (lf 1032259) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 53332287332425) (lf 3375413)) (node (lf 86321931657349) (lf 1107989974220161190) (lf 15772475619) (lf 3359083)) (node (lf 981871590655615122) (lf 55531042054213) (lf 9224444023324234498218) (lf 102264782405656)) (node (lf 55528357404677) (lf 15906611405) (lf 2056315) (lf 13087703092))) (node (node (node (lf 1302673) (lf 15302516836) (lf 1302673) (lf 1302673)) (lf 35737416605713) (lf 6376087579) (lf 3408193)) (node (lf 84022336846697872777953286) (lf 1405152774043533336) (lf 1044961022799544484) (lf 3416479)) (node (lf 6375596055) (lf 8486430125394151096454) (lf 13503516619794991923246) (lf 98966515908636)) (node (lf 8412526037914533249156) (lf 6107603027) (lf 69827243663423) (lf 12214460470)))) (node (node (node (node (lf 1409392645) (lf 12483264570) (lf 1409392645) (lf 1409392645)) (lf 1044931881915957412) (lf 121510599237781) (lf 3162383)) (node (node (lf 14027071633) (lf 1015904) (lf 14027071633) (lf 14027071633)) (lf 12550840499) (lf 121510733455517) (lf 3490133)) (node (lf 1677893641) (lf 35738356244535) (lf 57731139051561) (lf 12214255623)) (node (lf 53330676293657) (lf 8560226109437932765320) (lf 13651140118577370775602) (lf 13087604776))) (node (node (node (lf 1368199) (lf 1695939) (lf 1368199) (lf 1368199)) (lf 26941055082509) (lf 8191327264458147414166) (lf 3326235)) (node (lf 46730922074117) (lf 99517749035156) (lf 12986944728738600517712) (lf 3539297)) (node (lf 32437673631771) (lf 4362592289) (lf 15638012073) (lf 15301927012)) (node (lf 11476983971) (lf 5436448837) (lf 7986798679) (lf 109962706092076))) (node (node (node (lf 7379382255801213173892) (lf 117661166649416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702695) (lf 119311441764553) (lf 3522869)) (node (lf 117108257235077) (lf 9076653868811560468630) (lf 1876069) (lf 3482023)) (node (lf 121508719763613) (lf 117111747322053) (lf 68726792429645) (lf 109961363914776)) (node (lf 125905424130211) (lf 909391) (lf 8389615675) (lf 116560312827956))) (node (node (node (lf 1695903) (lf 1695868) (lf 1695903) (lf 1695903)) (lf 97318524526761) (lf 14967070931) (lf 3408201)) (node (lf 118207768879251) (lf 11585104749883086422042) (lf 56631493189671) (lf 3539325)) (node (lf 10671579287) (lf 57729796874311) (lf 1958125) (lf 13087506460)) (node (lf 88858040197222780681601030) (lf 14430150867) (lf 14093884496544902398014) (lf 12214599734))))) (node (node (node (node (node (lf 1106053) (lf 12482773050) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 8043744303020015894674) (lf 3227907)) (node (node (lf 3288473613) (lf 125358553464916) (lf 3288473613) (lf 3288473613)) (lf 11879686289) (lf 53332555817045) (lf 3195211)) (node (lf 118209782145171) (lf 9224227824150619963546) (lf 128108608413863) (lf 3473791)) (node (lf 14966841503) (lf 99135754527527676485877828) (lf 1908945) (lf 10469769244))) (node (node (node (lf 11074084997) (lf 647232) (lf 11074084997) (lf 11074084997)) (lf 32438747504683) (lf 990909030104334484) (lf 3326223)) (node (node (lf 1812127763) (lf 15436054630) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 69825498701915) (lf 3473751)) (node (lf 119307280507017) (lf 69823216705591) (lf 15638257833) (lf 1105984)) (node (lf 88521290514584) (lf 1695949) (lf 2056419) (lf 117659019165736))) (node (node (node (lf 79790579942186610048679940) (lf 786499) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 6936768500368374268044) (lf 1777753) (lf 3227943)) (node (lf 83418980732527781374738436) (lf 4228309015) (lf 6913040483) (lf 3506533)) (node (lf 102815008792731) (lf 811075) (lf 7449960547) (lf 1032199)) (node (lf 29140078338083) (lf 7315628109) (lf 2023607) (lf 126455380754476))) (node (node (node (lf 9887797112474236461060) (lf 13422805064) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040452263) (lf 14564368585) (lf 3277113)) (node (lf 117110136283269) (lf 4362526745) (lf 13134568226422339960868) (lf 3506547)) (node (lf 1302559) (lf 7822338331541218279556) (lf 15906676941) (lf 10201333784)) (node (lf 99517145063557) (lf 1712209) (lf 138004414546106) (lf 12080611380)))) (node (node (node (node (lf 1204359) (lf 12482895930) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 12544200349672429731860) (lf 3326211)) (node (node (lf 3288604689) (lf 14362083414) (lf 3288604689) (lf 3288604689)) (lf 3691421747) (lf 53332555767885) (lf 3457357)) (node (lf 7896026205551422750854) (lf 103916399665309) (lf 8781695141208057757862) (lf 10201653272)) (node (lf 53330676293663) (lf 99135754527527676485861384) (lf 1007735) (lf 10470015004))) (node (node (node (lf 13221798021) (lf 786496) (lf 13221798021) (lf 13221798021)) (lf 10994736874783114616866) (lf 103367511432038939215151126) (lf 3227927)) (node (lf 7748434236364146507923) (lf 3557187605) (lf 69825364451415) (lf 3318163)) (node (lf 720660063086346376) (lf 69823216672799) (lf 1908965) (lf 1695879)) (node (lf 2885984291) (lf 1794255) (lf 1859763) (lf 11275305000))) (node (node (node (lf 92919001325701) (lf 15436636262) (lf 92919001325701) (lf 92919001325701)) (lf 3288719403) (lf 53332287348809) (lf 3522861)) (node (lf 99516339626131) (lf 100617327796375) (lf 15504023779) (lf 3457383)) (node (lf 102815008776339) (lf 1859779) (lf 16040943843) (lf 94568200896536)) (node (lf 55528894308389) (lf 14832771277) (lf 2023641) (lf 102266661453876))) (node (node (node (lf 112711552966797) (lf 14362992726) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622125) (lf 977398781112287384) (lf 3277119)) (node (lf 47832447000599) (lf 3557105689) (lf 130307497435301) (lf 3219847)) (node (lf 2080595991) (lf 56630687899719) (lf 1957999) (lf 10201579544)) (node (lf 125906229502117) (lf 14027399313) (lf 1711436586065690716) (lf 12214362166)))) (node (node (node (node (lf 1597603) (lf 12483035194) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 121510599237843) (lf 3547567)) (node (node (lf 10805715081) (lf 14362329174) (lf 10805715081) (lf 10805715081)) (lf 3959873587) (lf 53332555702301) (lf 3391829)) (node (lf 2214797335) (lf 103916332482716) (lf 57731273498697) (lf 11543830572)) (node (lf 53328528777233) (lf 119311039013001) (lf 1007667) (lf 102265856147496))) (node (node (node (lf 581639) (lf 1032256) (lf 581639) (lf 581639)) (lf 1053944579064422562) (lf 119311441748119) (lf 3522841)) (node (lf 46732801122323) (lf 103915996881045) (lf 122609909481630) (lf 3473761)) (node (lf 972865490711134344) (lf 105015844126878) (lf 128108474212521) (lf 14362402902)) (node (lf 11208532131) (lf 1925339) (lf 8523800679) (lf 102266124582956))) (node (node (node (lf 110512261177481) (lf 1597566) (lf 110512261177481) (lf 110512261177481)) (lf 4228243499) (lf 53332287332377) (lf 3391797)) (node (lf 99516339658901) (lf 1107989974220161174) (lf 15504007331) (lf 3211631)) (node (lf 1286173) (lf 55530236715013) (lf 1941613) (lf 10201071640)) (node (lf 55528894275589) (lf 1695823) (lf 8523849851) (lf 109963242962996))) (node (node (node (lf 1433745) (lf 15435874383) (lf 1433745) (lf 1433745)) (lf 35737416572945) (lf 14967087323) (lf 3522881)) (node (lf 84023517438318590189256710) (lf 1531963) (lf 1062977070777794724) (lf 3441021)) (node (lf 10805829787) (lf 8486466157489704943750) (lf 16040943847) (lf 100066027552796)) (node (lf 8412526040113556504708) (lf 5704933395) (lf 69826975096895) (lf 13893025846)))) (node (node (node (node (lf 4630618117) (lf 12483280954) (lf 4630618117) (lf 4630618117)) (lf 1044928033423917192) (lf 119311307415701) (lf 3211535)) (node (node (lf 7674638256168252833928) (lf 1032288) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170915) (lf 121510330736797) (lf 3539285)) (node (lf 2214797321) (lf 69823350956091) (lf 1621353597059530792) (lf 12214919222)) (node (lf 53330676293649) (lf 8560262138234951729288) (lf 2056439) (lf 109962437656616))) (node (node (node (lf 1630343) (lf 14227767363) (lf 1630343) (lf 1630343)) (lf 59926672416781) (lf 9076798002144061571222) (lf 3490077)) (node (lf 46732801155093) (lf 846776247694688404) (lf 12986944728738600517664) (lf 3375461)) (node (lf 32437539397651) (lf 4362477601) (lf 15638012073) (lf 15435874311)) (node (lf 12013854883) (lf 6241787981) (lf 7986798647) (lf 13892943916))) (node (node (node (lf 7379454313395251101828) (lf 13422559304) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 14564384981) (lf 3408183)) (node (lf 117110136316053) (lf 4362526773) (lf 13134568226422340206660) (lf 3359091)) (node (lf 6936696433977169445004) (lf 125908377215173) (lf 68726792429613) (lf 10201194520)) (node (lf 99517413499043) (lf 1712335) (lf 8523833403) (lf 117659824472116))) (node (node (node (lf 1695919) (lf 1032271) (lf 1695919) (lf 1695919)) (lf 11879702701) (lf 14967070875) (lf 3424585)) (node (lf 100615985504407) (lf 138001528627387) (lf 108203214782563847118798918) (lf 3359103)) (node (lf 12819095707) (lf 44535120453641) (lf 1958097) (lf 109961632350236)) (node (lf 100616656707747) (lf 14698586323) (lf 14093884496544365527102) (lf 125356540198966))))) (node (node (node (node (node (lf 1204357) (lf 12482797626) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 1744981) (lf 3252619)) (node (node (lf 5435957261) (lf 126458065109076) (lf 5435957261) (lf 5435957261)) (lf 11879653521) (lf 68725987057755) (lf 3244363)) (node (lf 118209782210711) (lf 9224218816401005428890) (lf 131407143526599) (lf 3506559)) (node (lf 1318945) (lf 99135164195684672269221896) (lf 1908913) (lf 125354795368476))) (node (node (node (lf 13221568645) (lf 1695808) (lf 13221568645) (lf 13221568645)) (lf 32438613270563) (lf 990910679573102740) (lf 3227925)) (node (node (lf 10134659219) (lf 15436071014) (lf 10134659219) (lf 10134659219)) (lf 12550824099) (lf 69825498701911) (lf 3490135)) (node (lf 88520954912905) (lf 69823216705583) (lf 15638257865) (lf 1597575)) (node (lf 88521290514576) (lf 1679555) (lf 2056403) (lf 11275075624))) (node (node (node (lf 79791760605864921497911300) (lf 1597536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707655931444491223180) (lf 53332287348821) (lf 3522857)) (node (lf 86321931657363) (lf 3691307031) (lf 7181475939) (lf 3359079)) (node (lf 102814874558611) (lf 1614019) (lf 7449960491) (lf 1106046)) (node (lf 55528357404707) (lf 7315496973) (lf 16577781975) (lf 11543740460))) (node (node (node (lf 9887797121270329483268) (lf 14227767375) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 119311307448473) (lf 3359035)) (node (lf 7822122132367603810436) (lf 3691323417) (lf 130307497681061) (lf 3252619)) (node (lf 2214846487) (lf 8412634141899923931268) (lf 15906676909) (lf 125354526933016)) (node (lf 125906229469349) (lf 53331750395977) (lf 1711436586065690716) (lf 12080627764)))) (node (node (node (node (lf 1335431) (lf 13893058618) (lf 1335431) (lf 1335431)) (lf 89464347790445215167578120) (lf 12544182333624451366932) (lf 3350935)) (node (node (lf 5436088337) (lf 125358687682646) (lf 5436088337) (lf 5436088337)) (lf 3959857203) (lf 68725987057749) (lf 3178833)) (node (lf 1253401) (lf 103916399599773) (lf 9076843046387410583718) (lf 10470088732)) (node (lf 35736342732825) (lf 119310502125705) (lf 974931) (lf 94569274638376))) (node (node (node (lf 73735) (lf 15301640256) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 103367511405016791359471638) (lf 3277079)) (node (lf 1220629) (lf 3557072917) (lf 69825364418591) (lf 3375457)) (node (lf 7969714099905612644488) (lf 96111964126363120197550110) (lf 15638241449) (lf 14227767303)) (node (lf 2886000675) (lf 1925327) (lf 1728691) (lf 11275321384))) (node (node (node (lf 110511187370117) (lf 1015875) (lf 110511187370117) (lf 110511187370117)) (lf 3288719399) (lf 53332287348761) (lf 3260721)) (node (lf 117108525670547) (lf 105015642742935) (lf 15772459235) (lf 3506535)) (node (lf 120407194820755) (lf 1613893) (lf 16846282987) (lf 98966247473176)) (node (lf 55528088969221) (lf 14832738501) (lf 1908953) (lf 12080119860))) (node (node (node (lf 385055) (lf 786511) (lf 385055) (lf 385055)) (lf 35737416605737) (lf 1794139) (lf 3350935)) (node (lf 47832446984211) (lf 4362412057) (lf 1062977070778040516) (lf 3375485)) (node (lf 6375596059) (lf 127008023060679) (lf 69826438324327) (lf 92369446043676)) (node (lf 125906229436549) (lf 1728595) (lf 1711436586065690716) (lf 13087719478)))) (node (node (node (node (lf 873787397950718084) (lf 125356808634426) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447402121) (lf 119311307530437) (lf 3178761)) (node (node (lf 11879456905) (lf 15301640288) (lf 11879456905) (lf 11879456905)) (lf 3959840803) (lf 68725987057693) (lf 3424597)) (node (lf 1677910025) (lf 103915929829532) (lf 57731273498665) (lf 12080021511)) (node (lf 53330676293661) (lf 8560262142083443769540) (lf 811091) (lf 11274813480))) (node (node (node (lf 1122439) (lf 13423370312) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 119311441649815) (lf 3195163)) (node (lf 29139004497941) (lf 103366241173668) (lf 53332690051153) (lf 3490145)) (node (lf 972865490711117960) (lf 105015575691422) (lf 1908937) (lf 786439)) (node (lf 11476967587) (lf 1053962173398220994) (lf 8523800663) (lf 11543248940))) (node (node (node (lf 110512261243017) (lf 13893173320) (lf 110512261243017) (lf 110512261243017)) (lf 7449468971) (lf 48933972287513) (lf 3424565)) (node (lf 117108525703317) (lf 1107986125593821334) (lf 15772442787) (lf 3285391)) (node (lf 10478164982626875818004) (lf 55531042086981) (lf 68726792478821) (lf 10201096216)) (node (lf 95119098552483) (lf 663631) (lf 8389615723) (lf 12080242740))) (node (node (node (lf 1695889) (lf 15436734566) (lf 1695889) (lf 1695889)) (lf 11215841098488869093392) (lf 16846135515) (lf 3547567)) (node (lf 84023517546408279781031942) (lf 11585104751532957909034) (lf 1892455) (lf 3473789)) (node (lf 10805829783) (lf 1646665) (lf 16040911023) (lf 102265050841116)) (node (lf 1368103) (lf 6107619411) (lf 14093884496544902529118) (lf 116560447045686)))) (node (node (node (node (lf 2483200005) (lf 548928) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957384) (lf 990910679573217476) (lf 3244303)) (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 121510666272924) (lf 3359063)) (node (lf 84628054144109948558278664) (lf 69823350956087) (lf 15638257893) (lf 12482723847)) (node (lf 87045020344130017658339344) (lf 8560262142083443769480) (lf 2023651) (lf 11274936360))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (lf 11068532859376786292772) (lf 9076770979996205891734) (lf 3522845)) (node (lf 46732801187861) (lf 103366241058964) (lf 12986944728738332016672) (lf 3391845)) (node (lf 10404368998033204142098) (lf 1441187619047604256) (lf 1925227) (lf 15436144742)) (node (lf 8338730055520019054755) (lf 5436448781) (lf 7986667575) (lf 116559775957036))) (node (node (node (lf 1155085) (lf 125357748158536) (lf 1155085) (lf 1155085)) (lf 11745452199) (lf 119311441764505) (lf 3522871)) (node (lf 99516339626117) (lf 3691421737) (lf 13134568226422340206628) (lf 3391859)) (node (lf 8117288054694580748428) (lf 117111478853765) (lf 68726792233005) (lf 13892780056)) (node (lf 125906229436579) (lf 1695943) (lf 8255266875) (lf 12080382004))) (node (node (node (lf 927837191354318982) (lf 1695870) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702697) (lf 16846119067) (lf 3457353)) (node (lf 118208171548823) (lf 7010609527555859234970) (lf 108203214782563847118798886) (lf 3383707)) (node (lf 14966579355) (lf 57729796874309) (lf 1958065) (lf 13892812828)) (node (lf 100617059377319) (lf 14295916691) (lf 14093884494345342271550) (lf 126456051843126))))))
set_option maxRecDepth 524288 in
private def p1710106 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b4216436f86de26c2182c30500e114ae001852b0c550cbe310832e8c07180c001421980960862335c6770cd5199e37f86668133026448e42858dfe233a13ec28504fa01fa17dc13f05f51a162f0830087470e8c2b986850dda1b524f8c5cb020e0b52327c9a90bd5190625d83790855110636b864e833f01c40cf861b0dd6190221dc43b0b421102336c5d50bd518863368070860b1b5c31042ff860a16a417f49ef8aaa179a181c47708f20c0a4f6c815103a129c4094369868e0da24f5c597081213824f4c3f10819279e1f183df0a21251e16a82d301fa251a4f2c03b007a14424f1c5eb0b26102a4f0c3f1085d277e266850892db01444b649dd899a133c2bc49db83ae08c412249d9850e015410f49d7851e0ac24eac3f7094610aa4e9c5d50bf52746235853d00ae0e821c2c38508561a7c33c46a3897a184630886a2880310fc22084010965270e29185d09167229c2de8802824f049c41a412b912a16fc4014127938602543a381270eda016c011802502561f9c15d8299138d04ae09382eb0ed9049e4e180950e8e049c09587af00ba009445981750fcd22ce15d8299138105d617487ae8257049c095817502ee14e42e8874710aa1714459880305ba1f9a4e7c353114527362ed89c9892e17aa345c68b0745270e41a89c30b8a200c4e489cb85c61eba4e4c9c300ae1db42e289c6916716842d180ad11660aea4e1c9c300ae1db40bb817913920bac3f349c991c2271e1728802938b159c27a49c38f5e05e40bb89c311c20ba43f349c38f5e27061718802937f14dc2e849bd87d20e2a48dc2d705aa098c48d49bb935a257e4af85ea93730aec2d78422936f18d426f49b58b460c3415b49b388d614f44d8c057073926be1638500935b123c20649ab8b2610324c8c353132126a64af840c934f07f447c492986da1402361c5e70c6b24a436146158c2a18d24d2c2eb1069187630e80709347037415c49a181c60ae24cfc425069e0e224cec3eb133701c434786eb0c35266633a833e932f080416948bf8b52167400880a7117e0b5c13182d4932b147c2784993820a0b5a343c6870745264626284dc931f14b4451498d820210fa4c5c46b0ba1262623185d0930f02fc4c2c4911307114c1a984129303040416a497f86320b4a4bec3f111291a260fe82d28c170e8c305868888b7169c1ad845b083d25e64b581e912f125ee14c82d692f3087427884f307a2009c1b2497782020b5a4bac5b70baa129c24789738bf625c64a585ea8d3f1bfc34f466d8c421b5c336496f8a6625b60f4821c92d707a41b184f289a715d426985088dfb032c21046538dfa1bfc329496984fe01fa4b3c0db08451a0e027835f073918063008683074514ae376860288fb0dd42958370835317542f441a5834a01cc0d4417f82fe11f425945ff87e210b22fec5ff0b1a17f24b2c5dd05ed258e2ce85d092c3176c18d88c58bd6231419f495f8dea1a5e37486968c7b05dc0d342bd81ba0af2117c22f00fe05141998302845f08bc31e495d828e24124adc4d109e1256634283a28c7b0cc418046138c2618f24abc33300fd25560f382ba92a708c4183492d85420514199892c92a3129c2fd427b84f601fa4a7c1ff06620b424a6c319067d252e47186ee9293087c0da8220928f07fc03f49458b8a17424a1c1db0439250626684ee927f078449ec283044124ee100821c927317542ae85e89183230428049378bb617aa49ac8c109c124ce2c985ea926317042e18374925f167c278492d85aa1674181492b86ba167c279464b8482192c2f449298db61bda493c35d09e524960fe82a305ad248e1a383490739248636186db0d310b662d182d8923f07f415182d0923b097448dc17900fd24661ee83df073d18fe30a863e8c971bdc36d864a8d7f1bcc35f49178442087c0da81f4922b076415b4913853a0ada488c39f073a0f2c1b446118c221aca487c3f1081d18de376863691df0a7c06482b88d2b23bc34a490d85061eda485c5310ba124262d684f0907f20fc00b49078e6221a403f490587fe02b2360c6e90d8120264048721002d19c6338833e9207238c35749018b5a13ca47fc4d109e523f603883a30c3a1bb434248fb876a127a47cc2d305ae060408548f78b460aea35bc6b90d6d23d62e784eb084523ce23485d091e312f4378c6f111df1bcc35848ed87f610fa475c29f01a20ae2338c6710df91b2e37486ca8cbf185432f48e98a6613c2473c491032e12f2472c197067d238e37f86fc91c30a6416a48df87fe16c246ec4a70979236e21688d98e06235e37486a291ab0ff42d846718dfe19c2469c3fb08ba10e232dc6150cb51b762cd85eb0dba1bfc37748d1893217aa467c6dd0b35011e03880470c361bac30b462581c60af2307c0710c1e1892466c4970979232e0dd8208918f14b446348c98ace07b427848c78ace13c234dc6130d35231633988c38de61bc2460c6bd0d8f1bfc36348bf802e081c05382d6917b06e426c413d82b2055c031813d0276181e00180710c061bb430e46058006181c30248bb8db61b0a33ac6150ce922e63798694916f000c1d186050dce1a1a32bc6110cad22d62ed85e88cab1bcc32a48b383b2079400b45258a4a080410f48b19016205c408835308150ece1d98016915f16fc076844f085d22b624484a3097922ae16e82e50e9d) (ReplayFast.packedGroup 6 0xac1b34a678b96040447640ed88aa1a8c0764a6585320c4415c892303ba28fa531ca610aba297e45d86f70bd128062db84a70bed27ae2db869f11c610ac50085f68c1b07b41888922839f114c2098a0706a223f20e1c453091e17ac37a86c10d2e1bbc1a9851b1306297c52d840b0ab6155c2cc858f07ea27ac34581c3039e1832530c55d039509962e0850f0a1209941024a5f86a6146c26ec4dd0b2e102a52ec2f9014a150e17b82f90a8604fc31d868a94b70fcc2458a490bd529661f8844b091e179c37786f50df21a7c34b86b7081a044405e87e694af1e2406f8a46921f112c4874a4b88aa123c52585e694ab0a6415d4a538cfe1a624bcc31112f1294617382ef0fd527a622589e88223123c1f885b7094e26b421681110979293e24785e70dea1a5c3608a4e92f30a6449182b9005207744bc4a4f8532248c15c81c1015e137c2cb89ac949b11544d64a4b8dea1a5c2094a498dea1a5c2054a3390de28ca523c789019a1b7a522c4cd1191290e0cd848f0982102c1dd83ea82cf059c0b984bc9483125c3c04a3f81be033437f48d18bb6234251ec56f09f928ee2cb850089931a1c264860485f716641fa82fa9473172426a82030a1528de14f86e8946b18dc09f4a338e6e211447e4a318f0a0c443e14a2f82da0be2516c785019a037c00b4a2b87ae0f6425d4a29853e1b9a513c3430682102a512c87b002a002c00986ea865b03a416a432b865a0cac30e4a23819a037c4044a21819a037c3744a1f86960d342d84a1d87ae0f6425f43c1881a0f04207447187e611c4206416b87e20fd429580f682d305a40b585fa94370f6c1ec85f6940b17742558a048387070c26489eb0509284e3d08a129433188c3814a1783d60afa50ac31d0bf5284e005801500261b42508c0cd0dd5283e0748319119d282e2938a0a941b149c2e84a0b88c21742504c4c709bd281e1f984850819281619485fa8c03180430c4847904e211a41dc00b1075280e2e28802932b265421f4a0186d615b428449ff86420c8c30449fd898a145c26f49fb87d6180434749f98712138435f867a93ef1a6445d84e093eb177418e885490931f6442441cb8396137a4f9c19b031e1e124eec7f5002a002c00986e693b30b5c13181b5040d265608384b3087125e606686e492b3115405c8491081925461318206929f177442a4931899a2652491c299056d247642a87f8922317dc46c842a91970d4c27048bf890a123434548bd87d20f9c13848558b6e2542428c4c50a0109c625284ab11f901861388061048121361fa840c90930054009800b0dc5211e00a801300161b92421c29d03ba0ada41fc29f019a0ae241dc01500261b6a41bc2e305ca1d2a410c54711f91fbe2e085c311211f4e29084cd0f7313cc3cdc4f107a20d923bdc497032e055a3acc79f0f32181a122c30f00d20912342c2310d0a00522e3c43b087a171c1b9473b899e16c2149c2a9054e0ec2148c2910526181239ac3d307a21092393c14506660bfa387c4790bc61c3c38ac2a7060d1c4e2d784248e1f178c1d8815105520c1a286c50d0b3e14420a8c15107611a0e12482450ac6159c00a800b03e516fe0068682845f0c3c11740ed8b7e03b200bc739002d1bae3a186ea8dd31c3437446e78e3a1b9a372c7250dc91b8e38c86e28dff1cc441f46e18e6a1b8236fc73f0dbd1b6e38786da8daf1cec36b46d38e8e1b4a368c7130da11b3638a86cc8d5b1ca4356447d87be11f21dbc72d076d0d2601e83488de70f7c46546ed807622f21bac3df06e90dc61ef837086e70f7c1b9466f8e5a19ba1dbc727076d005600a83b68017002c1db401380260eda00bc847002d1bae42880168dd31d6400b46e78fde005a372c821002d1b8e3e980168dc3210c00b46df909a005a36dc77b002d1b5e42480168da7215400b46d18f36005a366c7b9002d1ab641b80168cdf20ec00b43b18762005a1a4c349002d0d2e1a58016874f0e9c00b4347868e005a1a6c34d002d1836337860c8c9319bc324463b8cde18ea318c66f0c6101c6356807080071b5c00146b98dce1b42331c6e70cc5191637386448c5b1b9c31646278dce189a33bc6ed12b1180e37686028c371bac30d46478cee191a326c6770c99188e374862283671ba40d9467d8dd219f230fc6f30c3d19a637986688d4f1ae435346818d721a021e4c6db07911a3636d86cc8cff1b6c33f454b8dfe152a2cdc6e30b35190e372859a8c471b842cd461f8dbe166a2a5c6d30a950f2634683c88367190c0d940718c4601c230dc61b00e1182630f807080071824001460d8c1a000a320c44d0c811a0e00988be8c7b002c4bc422f854208ba1d1c3db0745011e4918910805f00bc02340ed889603b229dc53b13b1119e233868288fb0d2423e41fb8542253a04dc09b0c7900ce01981fa81e700c407943eb87ae0faa2b9c3db0ae512c61ec84b0808b00bc02240f7806203da07ac03101e923861f189dc919f171447048cb869224c21b2c34706c9017601b805c80b300dc02c405b806e016a085c0390215043601c810c821300e408448bd84be232a103c03b040d081601d8204841300ec10444b387c212ca202c34b08090d9e1a383668dab0d3445e44d9869a136225ac3e109690dd61a4837486e30d241b8457987c615e21b9c34906e505fe1f0817e8c4326ac2f540ed87e2)) (q (ReplayFast.packedGroup 6 0x17545008782837f098413181be9227077c48946258622189255fc5d70aae17a2264c489094a12f2263c4c7099123b608085cb08be23b24dbc9b7127105de09b81770265291628f8a449477084c1cd45bd947610aa033c0670fd216f41728804957b0aec011805a953b11742e84a7587f611742104a678bae15642f44933918622e424789331499283e29c85d09417170450549ed8cea1aa24dcc19b1337115424784bc92e7290c254899a902317ec48184bc82130fec22e85c304be23b408481830842202e23a84b28b7b201403387e90b7a0b8c3ca45bd8ea616f4405853d131616cc2e188109163238c50048119026207440a80670fd2206c402831f12e625d440848178b862a9a2dec753141e1e5440a85bd103214a440b88130b8229d42e848178b7a20642948aba8b7b205c2998abb102e14cc03387e90b7a22c44b988109163204c2268a66902f019c3f485bd06ee206c40b85150a722aec409844d06da25cc408848f116226e434982c70d3e27824b9c0670fd2206c23485d10b422a7440e89ed100a175418f89729577170c4c44ab98bb2275455bc9bb0bd52ad629985d0956717ac2f483c5090e1a1a558c4630b862aae29685d0954717044e14a75885211a4408844514cf2a8c40d4a238b8214842e84a0f900a019c17187e89377230c35049b989b61314458850111e31a3434c480d81d20b5a404c0af100f070452a47b586420c8c47e4777869e1092390c53d0e3f11942e8461987e2154624789ba88fb0fc405e89ac846b23c42f54215800e085411a871311f1091e37885ea846b008c014821c842b009c016821c80cf019c402408383222332033c6190e3e1d4c2e2881b05d60bbc3e687950532020c03382d705aa07f40ff82150632248c52a80af14ea288c4088777062a12640c789e90d3a1a5c33a863f0dea0cfc0ac85eb0be209a402f85d30aaa16c412385510469019e38f875305de1e5417587cd103618645338807101a03a423e81fd040220642dd8215124629540578a751446029c4088777062a039c24c818f046e00644f486930d3a1a5c34f86150c7e1bd42ff811f02ae05642f585f108e6019a10ac71f0ea60bbc3ca820110320bac3e6881b038208540f081e70f6a205c2ae84c5103620740d486ef0dea1b0426f8515141e202a23ec71f0c3210a423e82991036171439088f905a6040c053831914aa07840f387b5102e15743008511103216ec40e81a90dde238c4f689d28a2314a4288460184ce0cd223ec2990b8a203c390837506e211f41008969071e0b4c16b821f078f060414340838e3e1d4c17587cd05de1e5455583ef10361864214871f0ea6299c2e28721100e203407480ab137229cc404892314aa2ac400c80af01be20442028777062a11bc24c818f046e103434e86970c2a18fc37a811f02b217ac2f8806781060f1c03385d70c012aae40a871f0ea60bac3e682ef0f2a0a642e282d703fa2ac4555881095630ffc53a89b914a92aae14c85c505aa0c6440d861912ea207230cc71f0ea6299c2e2881b1026201440a881d03361754555880b05d60bbc3e687950a72174422e8811091e17ac37d86f50df2185434b86b7098212f42508aaf0c322acc22183ef08062ac42064ab381d2041408f8ab1937202bc52a46198e4218645444aaf8702046c2094aad87ce23f2555c8130b8a2aa623089be94a7294c1c646cb8d961ac2553c46112d11c7e40d871f08d22044231846b1016299c5514aa5814203ca551c81307e22054247881d13da17542db85eb0dde1bd437c869f0d2e29de35b864108151c7e2e2880f0e42174438f81010a4614dc1b98a8a8e3f17142e8871f14ed2a862f386f109751c7e40985bb0b8a174440a8a6710361c7c403880d0a6e14e42968805103a27b44058795102e17541b681c310222a842418497153a1ddc1f780d70856109c1a7820c954317542f586ef0df2238c35b8855153f0cec25e4a9d8906125c21080d70eed299e2e28721088a205454e85d10a6e202c1b9844d14ce204a54ec445153717144e14a9985ae098c19a4a978842120c2f54a0f902a206c40e85d511c61a7c4a2844508c2119440989ed10220fc442a85b7141e10b254ac4c5152729540e084df152318d42f84a8f81c61082546c8d9086123fe29688fe94df29bc2184109887e10e40c180a702112a2e21d843f080216bc0c289f091b70b4c16b831901d2236c2fe4a8986ea11841b946198e420dc421b84630ea60bbc17282eb0f2a1fa43e6820112f5019630d861900c92a1e21b850e8d2b1a542054a8587e210aa541c6c70cf12a0606d8423004e04ca533c44508b2114c3a98a671021259e1af896694ff165c27149fd839a27f2106c515098a0832365c8b90819083635086a50d7e19fc34684e10712083428044fd89fa1b3c36586a70e0610ac2c98a0094fb124453dc3f1081a10ac53cc8b90d412486490840a94ef148c40c48b187e2101c4058449116129d606880e5101129ce14e89a694e313c427a859f083a1742537c6a70d9d29b64bd8951119d26e60f281d910111ad633f86b493530aec4dc829f053a26a2509c6c70a0126a61b1834692d314f42e848d3817212644d488d09093079c279425f8b86234a119c84905d2284a0ddc25f037608ca143c28712d129ae0f0829b06160ada4bfc1f712fd27664ec88ce94d3) (ReplayFast.packedGroup 6 0xdc01d821e92af0bac41446cb911622043c085d5094e2baa1e1c76d0ed617541e187610e42170c3b186cb0e021d9442a83390ea91b2e02886cb0ea21dac46187551156234e0f381e111631d9c36ec9390e990f0e3b583c30eca1d5419c897515bd0cae2dc832b0c3a12ac2fd44098bce1bd436084e308121b72365c76b0b8a1c843b0853d0ba20f0e23087650ec61d5419c8974872b1b2c25e423d8906061c25e40858b6e129c34f88e30bfe0b1442a405180a208f43b2876d0eaa1dac19c833d010a2b740decaa70ec502162ea85b7094e25d440887610906125c23287210e922b6c2d08a8f0e9d01564d287e680a32bbc390823d0a7a09a41108051043600ec02a8aa7010a21fc4458895113a20d445482eb05ca1f9c40181fd03fe2954369807f015e029c30c88cf0bb60ccc03340858a7a2bbc13482210ba20e545538721047a014410d8055010a20a441985d5105a0f0c41581bd057611f60578618878714f4416872110522a9c3e7882b0baa29642aa858b08fa15b4458869281cf16dc2ea84a7091e21544088701023222e44f4408586720cf417582e5010a2be43f287db12ea1f7a042c0e711262104399886b110222343fc85d5091e07f41008a550bd608d43708891015e033437786fb0dea129425585b50f06238c31f86970bf2056420982530ade02141e188fc81cf00ec469806705360adc15d830d01ce029c5818aff0baa21ec4ab880095ff2bfc5804b03807621c43fd895783fe255c4674b018b6e220c4448781094e125c40848d38b6e177446987f7110622240fe8a55094e204437f8a41819a2902469c5dd07e22bfc44d87fb11a607f45168a5495ff16dc25389751022200424881fd14aa28443c54afd8922204257dc2eb10652be641582eb0fb906f60de829f0dc92bde18882be95eb1f641758826936b26d457087ea936b0bac4da4af38dc60bac3724aef95de280c578c2e510692bbe2e285a3047a2bbc19c833d05d60b9456e89b5057617142d987fb1002129c2ea897510221fdc24b80e30ee92bbe11e85c50fd62b84576c5c3105620b425385a3057602bc41985d50c3220a4071877915d7125c0c8823495d3230c49c4a4b815e292a11ec53d088a08f42e885c30eaa2b9e415844f10592b9614a83250591112e572844b1106113c440444b88aa112c4464ae58ec21d94223876295c31f3c17087548cb3111429e89448bdb0e941ee83df0cb20e5a11ec53d088a0ce456d8ae10ba2168c2e28add136a0aec11e85ed00ce1d843b680e30bba1d243b5876510aa125c4b8423d888a17442e2823d0ed62b8e1728800936b22ac3e5423d867a0ce422285d10b8a2b7411e85ed85ca113c3fd423d8b461d3c3b68a6b136a0aec2ea874d0e9202bc3b28855092e1c24380863f1186056411e85ec95c32b84223844b0ec92b862228adf8a7a174456ec5c50b861fe4172876295b714f417582dd128a1d42208c53d00ae08821a0c343068210422efc3d90c06181435584b1063a0bdc19f824d010a182202ac53d00aa08820bdc3050c7223f409f85df05f1042e0bd810a95b311142e84ad78012081a563c48f0bd52b0e4f3879705d61d2a4f3c2e905da1d524f2c9110f2e0b743c9491185d20b7c3f54659804e0da232bc6590cae1a6c37a8620907712644f4426185460d2204bc21b012e087205bc911016e14a42e882610402141c287803d10762b0a283c2010a52141c1e38ac284c3080429485110a1627941b885ad08d623e205bc201054a0b4c16b80f9030203a4006891104c214a42e8844513ce0a1c292803f158e02dc3b28ad5905a0bac3ef40b7816e1f9c3e787dd15a21f92569c4a7159902de05b87630eda1d543b58ad1894e2b3e0cb8acd8baa2b2e24b8234816f064405b811f0c66230c1758ac9906a20cc4e4c5d513912b1e3a48ac58ee60bac3bc4911840224444c9c2a51325244629485d1158208044888ac38afe087a560c2010a52144428584370b5a0b5a49dc4cd03d2076c1a4850e922314a42e88201078e10dc16b85ad0546142c1a480250eff15fc10d43c7806e080429489e70a22143c2d285ad09aa0b5c1698a1f0302099c025807e84c314a42e8820113ce0a6416b82d30072060413083c7086e144428782670b4a135403f8a1f050e012c29243c784020a6416b80390a52174447c898b024a0dc449d850f03ca07642d28a1e84c3080414c82d306320b5c0c080390a52174422289e7014e041407c8a5503ce07841e3821f107614442b6860104c21de44168835106620ac253877f0bf920ee1c7837084c314a4100829905ae00e44f380f9020a0b4c0538a5503c20ae41e3821f03ce070405581810ba2111417e83310b6201fc261805506e214442b6846d04c224443b6889d11461f2445488650322125c2ae8a93107617c2488c29905a60c6416b80e912221dac44d88a11126218c0c884a70b6e17f438087070d7e1a9c35b8431097e0dec1bc84e0922317543bf85f90b6e223c44687630f82216c2ae819b092e24e4549883b8dea1be436086b709c60dfc260477f8baa1c0438388c30d6e1dfc49c85eb092e1f0a3bfc767112e223c0c884a7119909863c387710f1a1e2c3c28939129609821e3c29904020b4c1e382d685b31dfc41d42d185b20b4227ec36d0b6e113425384fd0b22165c48842618a7217142e8878d08ba))) (q (q (ReplayFast.packedGroup 6 0x66c227872111160fc4247806501d6295449185db0bae17640578067126626b418686b10d3a1e34260863f02b20efc04389fa80cb123c1f8844f03361d1443e81c103ce078445187c90aba17c437d86f50df219d432686970d6e0cfc120823f149a2564205899b0982095404380bb06ae12a4032405f80be1dac02f853d05ca02244a288008113017c44d802f088a11942e6888900a20b94400819b094e16dc12884910f1602144cc829907e2066c25385b70a7a1a7435486bb0e1217fc21584bf13ea03a4089836b07ca019c16b890f061a0d3c51d8922810b0a6418c831d05a6019c0fe830d12460ae40f28a1080bf00bc2db80510a7a175404481110eca0b943fd8739108a21c443787370b8a251414c80850e4211140e081d903ca078444180170f860fc42ae89390c961bbc37d86f500be238c33a864d0d2e08fc0cc833f06320c7446782d300ce029c081821303fe084415c807f061a0fb40d2809c83330cec0cc811902d217ec2fc84710782095c41041118baa129c088848f088e25d4139c33b0469044625385d504e60b940cd844f022202143fb87210b460aec0718235092e1dd2088c44f0336129c2ea881703b207940f081110fee1bfc3df86cb0532157406681a905721bbc18688e313ea019a088c1e503b214f42328721128a168438e8111090608d2139c5d50a7a1d842328721128a168c3a8831f10aa1c0446180e703c21b72073c2bb01c617ac24b8748811300bc29e80890ece079c3b2827301ce1d82139c5d501d61d4418f897481d7111c23e8a54811300bc2db853d05ca03ac0f387fd0b8a25143908445112e22140cd84a7011103ae172802f0b6e14f404287fd0ff6066c253808b0fee039e49587208117113c044c48f04a102162ea88170a7a17144a28a550e42111405780850e72220c1f8864f09321e1451680cd14e5021605785c50baa066c2538619010a2b2c3c040858e6203345398a3e805f205c028853d0ec620ac56e80890e420a64225888d11262254440819b0baa123c017888f03ce0aec05785eb12661bd433986330d2e0cfc2098319069e233c27a80e90b06047c01f8220805f205c449888d091e22542ea882b03360a6443583770416021415d80af0bd608d449986f5095619cc31986b10d2e0cfc260841306320c841ac88cf01d2047c045802e81130b9456e8aa70ff102160f081c10baa14f41bb85c5128a1c845538445111a20ac44087c10e6621ac0cd848f0aba24e411a864b0df61be425586750d6e0cfc2608321010e0efc4ce40518a7a0ddc105805103820f0c04282c10b8a1c844af81d903ca25140f381e1154e1114073888d1056220444787c10e6621ac370833d04da09cc04f8893112a175449c848f0aba08d437a86f909561a5c35b86090c3618b434780f7148602242cc858f0b2e1022073c53d128a11140f385c50e4203ac44b882f110a0ce445080e7114503ae29e8945088a07842e2872103820ddc25680eb106a0cf445487c910fa1d14445855d04da09cc1f8848f0be21bd437c86970d6e25cc4cd4251897a1abc358869f117217fc08989e881d714f41348a8f128a078414c83770382171439084ad071e13dc544844503ca076415582c1041603ac2b9831904a20ce446782d305e21b94413810303fe199403f8441010209e2075c4a70b6e14f44a28445053207840f381e503b217143908269151e0ddc419888910f61d0443c86eb0f8e0ce419e826d04e60cc410981ff095e1c1c35386b70bfe12fc25e80eb077a2672257c4a7129e17f4033856d06d20fb403f83330206233a1b4c58b07360f441b44331894e16dc2e282d705a614ec07481030bfe01fc46b83310e06253c033438f894e16dc22285c50e4209a429e84af0ae622241f888a50402149446d838f0ada14322b9c4a70b6e039c4e987bf0a3b2ba438044af8b8a0c6419c82d3040220c2256c20b10de1cdc441882d0f860ce41368273113622742ae89390baa16dc37786f511c61b042fc85fb095a12bc30480710d721b64519851d141215ca519c4c50ade138c1ab8a3292bf02141e1805115b60bac41a883315b6171439082eb105220b424785d50382257c2478455017a2934581c5991603195c1584a7994f217fa044c6fb0dea185434b811f082602241ac802e95b7171439087db0fbe1f943f387cf08aa0ce4073860f954e2be2042c3c3010a26d2170c7e705c2200a1fbca0305c21f9a046c5d510aa1c0446185e6810b14f41348a8f078601440ec81e5010a023419c833d05ca1fdc37384650e420ffc3fd8801138e16cc56e8111089e129c2ea848310210236042805103ce07940ec853d04d22a3c1e181c1106602342328828811b17442d085b30b8620b441588290222120c4e3882f094e175422786e501a2108c1a785eb046a1bbc37a818b011a045434f88e30d8210b4218885514360d0c2cb83f7006a0944271860f0aae156c34541118842107c0688346810b01440f081e7078614f420381110ba2170c56d844b106620b441587eb105e1edc4e3848f0aba17542f380850ddd2b6e1728adb100104461e1844508c20444571cae31065044657f8aef091e2c042f586ef0dea1be434f86970d6e04444e34b018baa271e4e3883495ff1fe4172882a95df1fec172882c95bf1b9417286e695b70ce41728add0fee1fec4ba8802951f) (ReplayFast.packedGroup 6 0x1d8429c80f50b8a174422e8763088a125c3a484870926120c2f4802f0eb61d7c32a866905e600043b381db0dd2027c06783ff084a0d8427485b100de17842f1801280df129c2db85c50eaa1d5c3ae8067071e0a3c18e82f913ea1da42a1870706da05b43538430800319a432a876d0a1607042ea85eb091e1d8424b8749090e124c24185e90eae1d7401784db12722afc0e9874d0c4e075c374809f019e0ffc212836700da058c033831d13ae1a2c32482ad018a00044b2854300de08b20b1c30f028e058a285c1e903c622c2179c1c105160a8c15282b10dd202bc0168712820f1d943b5876d0baa17ac2478761092e1d2424185e90aaa03d429c81070b5a0a8c15284f10dd21d9c07089390e261d34013893c820f1d943b6876b0eaa17542f5848f0ec214e407a85c50ba211743b184a70b6e111424b8749090e124c2f48555005e1d6c3ab870b0eba041c42a8a0106320c8c19d83210a820b5447e83a301d20fa41b684bf0293184421841078a7217142e8845d0ec616dc22287070e0a1a9c34681070ece24e43a68283043607dc1008769021314542628928820f1d7c49884f114e213d40d78769099e13441b086e906da004c218814901d22412073c0f505821db43b585d50eca1d5429c802f04160aac14c82f3128a1984331810702121c0446188d30bd6039c247876083a72afc5594107853217143af870d0e161d7418c89ff0662233c169808103fe01fc083810308da1ba40e3c1e501ca2952084c539128a11142e2876b0baa1d943ad87570e1a1d7442a876308ba1d8424785eb0dea1a5c0848a55015e260c20989ad140e1d9c1a8858f0aae19dc2fc81a58ade1da2084c29903b207940f386e90ece041430482d704021da207ac76d0ed617543b28755005e1d6c3ab870d0e1614e413c8751063e16e408487690b82174422285570ece24243b0897506a6123c52d85eb0d1e1bbc37a865d0d621c0433386970d82274c2fc840b082612ac2b685990b2e0fd405781a5127e1d342ae84e30382071c0e982bb0c0616b414d862b0a16019c07a81f715c924fe3ab8a6b0622019c3a48965032e151c12b84c107ce0e8a484c5d508ba1d8c42a8701118624e42f5874d092e1d2418880e30349155e29c85c10ba2079c49884cd0b0615ec2b284f304421424013837108ba0d92084c76d0ea21d5418f876b04f217543b2802f0e1a14e427b83730aae1d9c0f3827f127e04243b188550e02230c0d480e70aaa242249fc4f70ea216e418f85d50ec2123c2f586ef11c6274c2fc833d094a12ac2b7893e84ff088410e827f0b06256c104493f83ce14e449f89578046009c480c901057524fe3ab870b0eba14e402d808100ea025c47e820907720d9447f45578e1a00bc27b83730eda1d442dc8755063e1dac13c85d50eca1d6c3ab870b0eba14e428a892b0ec62b7408485d10ec211141a986bb091e156c2ae85570d1e1d3433d8701127e274c19e803f04e20fa41c6492b898a14542dc831f089a129c42a836d0e0e1c14353868d135e10c248ac431022e27e2487c7250e3a0b9438648db894e21542c9842a91572af410e484585ae0604169464b8c961c32410c373050e041c4f8818508851d0657a875e84f326d413c46dd905e0b943fe411b87da12bc0de8ad5072a0f041a9848f0a2a1b7426086b10d6622e433e898302360e3236ec353023a046436e473780aa0fb425781bd15aa0e541e085d506a6123c28a84dc83330c340cc4643885e1a9c32146dd94a6260a36cc7f705ca20a226ec5ef0dea1a5c36084dc8d97074415846bb891e2a444c846b987fe1aa42d782ba8d5307640f2834a8d1f22e446189e28d13128412f8762835f25ac1b181af099e199624e849b001506660cc85e88c33199430c87728ccb0bac30c87788cb3108c21083cf06cd192e0068005001e2bca322c03900760b5a316c29f019a0aea30cc191092e130437885f08c1f208c17287f08c13145426283530d2e1b044c1857389c202bc29dc1c1057512be41182eb0fa912b610d8025043d11f615189a688e30a0402581e304410cc61518688835f25ac07085ab084900be01781af05d60cc441a402f866200bc3f34331835e00bc19889b48787113c02f4331805e06bc19885c50e420f0c1e0444b84020b5a220c9eb1061102605e8b030c9d0f0e1e183ed95f61f921e1c4550b8a017c30743bd863a066c19f410b88aa0a3c1de40a98152042a1e0c9570fb50ef605e848f16010e563f182eb10610e3e100850b06b30b4c16b81810c010cc60d7802f15a906f63f082eb105d06be3b2802f04f21dac3aa86590b8a1c843b0848f0eda17542f586f90d6e0cc40de4033898a16d436385d511fa18242ab856f0a96191428181af00650cf62da83210ae217e2198c48f094e2a7c4ba42798ea222ac570425583d20882128c19709220e520d2c2bf057207640f28a368333176c033405f8b6e017a089c1d903ca1b4a088c29d1229019606f806480bf129c02f408b861a0ae2044c0b90932193a032c1e5057d01462ee89f5052a2862017c817005e014441a88330b6e20b4253875515ce017c41484650e4216842e08aed106207040ec81e503ce0784372882f0f6e0344262855d084606a41a786f50d82138a02fc3f10116046408a8a791359014602f88a9005e01441bb876d138e21f4429889d0b8a)) (q (ReplayFast.packedGroup 6 0x5fc1d483fd09360d9c212417f80ce176c52a84450532171408d8483082a05fc29f822d048e066c0d281c507ae08d42f584a70dde216c42088910e66238c19e88bc838b219445187c9038a229a123c823105e1edc0e28830834b176c0d2422d90ba225c3e18899038b157428a8a94834b066c0e2417f8bca1b542d8411b823605fc2f288df143d05fe1d583b306ce0ffc212411b8b56136421283ab06cd042e10083590a1903d62e286450a7202dc18a80f507fe05fc08d842506ce0eac1e883cb0215046e08d849e82ff0ed42f186d511a9046e1d58735079a042e36a85b105fa0b4c0ff82110af2162a07ac347074e0ec41a5849f0849012e06880e30da61b84372801713e62b4c36d40458b8a000429c802f153a011442c888b111220a4441873110d20f042ea819b08b20a64083804b0dfe100c08282d705aa080418c8373110e039c2da84a102fe204452080ac808b17140008539005e0114454889b10c60fb4419874310f6116408382990336012c3758403020a0b5c16a820106320dcc45280e70b6a12840bf80ad015e03343c584911022164c128404b853214e407a40458b8a000429c802f008a015443f8747106a0a64083804b01eb0794060892314aa0a0c14380df13e20ccc18a404b913a1d1c3698403020a0b5c100837301ce12840bf89b9015a1ac40578932808b14e42e28a9d000200bc2ea804506320cc407a87410c962b54257810b05aa012c0828af28217123c22c85d50b5a0a84033831d0f9e17ac05e810b0dea070434b8983082620bc1a784f280972b5424784af08b20c6416989f1040207fc143807f009611c411081c103d210240de87b10aba1cda07ac5c5008a0c6419885d50a7200bc14c88cf128a191416989f1020a111410080f5034a08b4438811b002d08b62e282990c8a14e4116848f0b8a0a64322853903ca030452a8583050e00ac2f584f50dea182443941a58b8a0a64322853910ae1ab408dc287018101162ea85c5000214e401780450e5212bc42e882305321154247819b020e0694356810505ae08041b9886101ce16d42508810808b17140008539005e046c56a8299020e011424c8785145a295415c81e5061a005c201810505ae0b5405681ff031f05f419a4045823620b4017800115aa14e408387390baa17142f586ef11c601142b6816d06e622642da85fb0942039c00b81e5034a29540c78a2c823717542478971091e000422b85d50b8a14e401780450ada05b408d8007001a00441528403020a0dcc22184a102fe17ec056858f0b6a02bc418839504a2291a08dc539091e01142b6816d07b6000422b85d50b8a2a7401780f50b6a15c42b785fb02360a8c0fe8845020e003c22b8741050e086c0e081db03ae06f420487b106a614542ae84dc8237129424784570baa14e41568af302360bac0cd87d10e2e22f40e2c2470981046e00c84a5091e115c2ea881f0e461f3c0e2890d0f6e22f40f1811b0442009c4e241c5817a115c20485eb0c9e071437a83f50c0a1a5c343835108250ab6160820b05560ab440f82f10dca19840f280c10cee295448683510abe292a156c5c505321914247819b034a08b6247834d068e17ac37a860910921b5a0d2c0c104d2231207ac5c5000214e4017839510ee1cfc14c810701ea1b7c1f788210181041e14c8106808b000422b85d50b8a14e401785fd0bf212842c785b5008a05b41ca873f05320dcc07380f5020f07640fe8097115503d636f81e514aa022452b40e78806041422140c183ca039a022c5b50b8a14e42bf8a8f008a0e5414c80c103fe07f42bc854f0a9a16c420186df0d52039e52a80230441030614c821b043e0b5c01281d9020a1b7a022c5d508ae163c02285c50a720804292821b004a03044c984570dc624ec0eb81bd0f620d4c5248938818308042e28299128a0b5c0828437078d011605e864e800314e4017875b0eda1d543b587650baa03d42e280e70e9e000437786f50df2238c33e86970d821adc17981a50942129c3b1822d153a1d8402285f90b6a041c3b4857b02d901163ad85c515b2129c3b18a9d0ec2123c0b184ab094217543ab870b0eba082c2b6816d0ed20ab419e856f0972186c47e81cf0c2e0d440608045070e13e41c641078a72171456c848f020d0ab62ea875b0eae1c34385875d0ed20dcc2da833d04be17e43b0856f091e058c55684c0845b17143ad875f0e1a14e418c831d0662019c15082d305aa27c410081ff020a0a1c03f876906e61ba412f804b0ec208840e081e90ece145426288ca834b0bcc29c802f0eb61d9407a85c515b2000437c86b70dde238c3b6876b0baa1d543ab870b0eba08b41568319063a0c8c19d832100ce12f425f82a109260fa416988fd04020692156c22d0ada0ab2179c5390eca03d42e28ad900021bbc471876b0eaa1db42ea8487094a08b42b6823506760ab642a85fb0ec616d40b68768845b17142fe85f706320c742da80670ed20a844cb416d8b8a2b042e8416387d2067426041078a7217142e8876d0b1e16d42058769069e0d4c56085770ece238427740018ed61d5407a85c50eda17543b2802f0eb61d5c385875d0a7217a42f5848f0926121c3b085d1088a11743b184a700021ac4380885514020c8c19d83210a8223f4037c3e9097d00063b6876b0eaa039c3a781070a161d942ea85eb091e) (q (ReplayFast.packedGroup 6 0x1b1c21782c7020d033e06780e1022e1ebc1fb876d01b711a400385c30b8a168406d8119809a2a04086c1770219045e07081190fcd038607085a1019e00b401485cd0845042e2cf8531124d038608585a301c60aea067c0cf0f5e047450140cf8216038408b837702361db42e280cf02a2038c17041518216038408b837702361db42e288f705c1033e08580e1022e0ddc2d081510da6033c2e6865882a3042c070811706ee046c3b685c503b20b8208dc5a108d2035c32c41178216219408b80d7005d045e08b88f702a1045e07088a30b42219423284211152227424181c1106a046c3f381e10f92157408b411b85ba280a070c10b01c2035c00040e18b9a14cc0858a030b42167c2118421079e126c070856109e2079c08d4127824e069a0aec057026e0e7c04d81328237046c3f3410b821605463f3814f9406046e16e883482330b7c501410b821622a208bc5c3112a17044538a030b4204641a7842308ca11a4432876d06da02a435e8a5f0d3e164c457410b8b46280c08587c9022e0aec08d855d1146079c0a6411b94061e3444e81170b460aec578876d092e046c0a6c7af023b0b8c41a411b8b4211a4211834f0382170445381e7114604662628a9109c5045e06e876d05ce045600087ae8217280c2d1883502160aec06e82e50ed9042e0f089ca81eb0d540ea84e081c321fc00a80130da502a6262851509bd029e0c2847b0965025e0f18218812714d44b6408d8c8a23e202fc03d06e1012e2d7843880170ea423a8a7514d2107a000c02f0a7200040058279121e183c4e38ae315de116402f86d9010a012c36e40858a72079c2ab827f12ae14e402d8075012e0824032c4d10f3623fa025c459091e17542f586f90d6e28ac37a8697144e1bec33a86ef0cce0d4c4c18a5b0816046405c80b10b3208d4260804b09560f9c1f480850222019441f8ade810b012c188830d00ce021439187eb0f6e0c944b2822502f50216172831d077a1c6c3d9826d02f5017e2ea805515fe129c575804b01c6021431682bf05760c4418685ad053a019c56f896b00be1b72042c1d903ca079c0f08adf0dba23ac186806700bf017c17289f50a3a1eca02fc5d50fd61edc19289391296215202ac5c31539012e3ba82e50ef1002e0008539005e1714022804b0c962b5457c805507da12bc1b8845900be129c1e080a900160214579802901c22b1424b80f5022e04541ca408580be0f042ea84a7054a033c05382d50632215438386b701062b12005c5c5008a012c32580a9000201541f6802f095e2b5422c8af900be0f0425385b706e214e4005808d072a0db404981f703fe08440428af3054a0ffc085843101d203d448282d5092e05f419a81471589042e1b6845900be0f042ea84a70b6e1a84352869f11ae230c33f868d0d5e1c0c500856d020e06f40858425090612ec1f289ef0b15042e22c834f09da162c1f284bf023a0e1a083c51510a1021604981f7005e000402584af008a2be4325837100aa0fb456a845900be0f042e280a9001602341ca836d094e16dc29c81e9037a021428a84c50906140407a8a6e812700bc000804b095e011457c864b06e201541f68ad508b2017c1e085c50152002c046839506da175425385b70a72024c1528af3042a120c07a81068127129c2db82d705a603a418c843111b22152046c5c50a7202dc100850d0a1e15fc2d684cd0a4a141c085802500b6024c04a814703ea0c3c0ae400b8b8a0114025864b015200bc1b880010a72023400583948153004423e408d84021dfc286400b809600040058af300aa0fb401784af15aa11640228af900be0f04253864b0e82171429c84f706da02340de851509fa15b40bf83ff054a10941b383d107960ea42c5811b050e040c0a68904811b0004025805507da00bc2578ad508b2011457c805f0782002c57983ff054a192c3a085c50a7206942128361015216c427885830ac202341108013092e016c049809508fe057c56240a987fe0a942d284cf002602a448282d5029e054454c40a98152040c25a8480811b0a9425385b70b8a02320d2c2a50a7217141f68ad500be0f042e884a70b6e120c20c84f5011b1554046831905aa03a421886a1118617c2005c001009601541f6802f095e2b5422c804515f2017c1e085d50c960dc43a08539000e045c1ca81a5038a06bc1b1896b09ea271418b84c30b4a16ac2d684cf0aaa1594212800b03761864241846f08f20c1c1eb83e707d20234033832706520c7440f87230f6e17c447e86ef0ade08ac2a541c58002012c29c8045005e192c1b8805507da12bc56a845915f2017c1e08007022e0e5425385b70b8a06f40bf8084834b00040258539008a00bc325837100aa0fb42578ad508b22be402f83c1000e045c1ca84a70b8a08540bfc48301ea045208bc5c504020f1c10e41158baa129c2db836d020f2adc21840f58baa045411a408595f2192c10a81f704020e541b68515098a140436786810d4e10ac21883ef022e267a025c045000214e40178945020e11b40e385c5053219141b88539128a111402588a91136224c43188330dd616dc253819b01a223ac1ff8a550382079c0f088a101ea0c3404280670216253c2ee88a50e0e20441b68515098a1a9c24187771229012e2e282990c8a0dc429c8945088a012c52a82b903ce078407a830d0216) (ReplayFast.packedGroup 6 0x248c14c80e70daa07ac0ee88eb069616c2104c87103b7123c3618218821721fc4fe86c10dea06a2073c5a9124607ac0ee82b9045a19ba042c3ad0682155443f808510e1030613a833e810b082c1d683af074a06a437786f511c61b04042882704660c2c40789f510da0bbc2e189890ebd02161ef83e10a4614dc43b885713fa08643ec88690616097c407882713ea21b202dc555075a1e8402d8567068221cc29c887110fe209c0d486ef11c6039c3ec80c103521bd436086ef0d8e07dc16e87f50402171443b810b010a21b2085c5b502e221a4390810910ad021602a8817010a21a2073c539104e21fc4388a6b101e27d44368abb00010306141853910fe209c0d486ef11c621c413d83df07c2171410d84ad03ae19bc073824a8127175443f40858432215a02dc7a1012621ec41383af074a15ac43f853904921cb403e81db0fb2079c060820900120a7447f82bb010a09fc2e1886d03ce01dc438817110d2042c06e805a810b079c55a827f083a0e4c094808484930f7c1f185c113bd03060f3853903fa160c11080c110e2092433741db875e0e942b5887f0a72160c43881db044209f416e87f503fa19bc026800084fb092413dc2dd0fe90926003887f07be01dc1f085c501ce2ad4436817110d20d9c234805a83b715540d486ef11c61a7c1ef83dd07c206d410981e909da0b74337839b0fea215c10085c501ce0a9443b8ab510da16d422284a704ce0db418c832d0861024e2aa83af074a21ec2b58093104e09240ed81e703d219bc3ec887110fe06a437788e305ba1fd40e2824b854a21b4169831904cd09261d783a5049215aa049c5830b42167c29783df00ee0f7406785c30b9a21b44388093043e086c0b881db09da21a433783970846032c02d42498a5a160c10d40238252008c02c423190fe17541ef807d07ba1e8410289230fb207342f486f50d82137c271851b069e215c1cb846108ca11ac436886914b21d7a0b0c4d103b623a20a5c0550e3e017a034c30f001e08c4034814b02c21c9c13e416182960c3c007823100d20bfc12480990732075c13d824b028a05821ccc30f00d208c40a583990ad2092c0ee89e50f210926118824885ff052c187800f046201a417f814504fb09f4124c56904910e660a5830f046201a41cc856904950e660ee828082970c3c0078009029608c40348015074e05141d8800f0012052c2b18014866f1c042fc42a78b6e1f72140c9110f9e0b8c3e5416187a60582136c5c512ed01b62958aa480d3003c004814b061e01b4034826c84f7003c4ed828104f509161d083990a4e06120dfc2a704620c3c180830702fa01a40078009029609f40df4243854e0ef4118800f0012052c187824304da0bfc036814504fa276c1e04243801e01a41218099048a05f413e42678baa2152122c231001e00240a5830f02c20e9c24e8014848701a415383bd0462003c004814b061e06fe12283c080d308c4007800902960c3c153806d00d2005426b83a70bc205f41178337037e099c1218552848b08c4007800902960c3c15381d713b60914036801509ae0e9c0df817d00fd0f0612485690d050ef60ee8624876b24743fd43b184fa09221d5c46308d6017a020c04113790a4e1d588fa82970c3c0a585e30526254a058c0b110990ea614e8a2884b317ec12c85f6874f178438a4395893a126c4ee43878a6e0e8207bc3050c5e03da151c8a3063e1ff20dcc3870a4620a410185c10372143c151838f0ec20b5c080898b00bd0e3e17787a2870f148c51c857f105215dc10182a30b8214940ec88450fb6241c02982eb0ec10e0e24b8197094e1134408437589320fc4224864e86e7287c1d983b10bc90dc606a808a86cf14dc38f43598aca158451243558842199432c43418ad2158c51242fb87e60bea170c00f05c105ae1a1816a82db14a40b640b78b9202da191c3df07c614320b8c48f0baa17ac37788e31402111c34f83f10b6e129c37a869708161be435b864110aa09642ff817107b600c425e84bb011e0eec4ce41cf8682073a13fc52f04fd0bee2c982fa82a316ec0a840518b6e014218bc3d911790bf62db88da85e7145435d427187b209c2178c383155d0b860088a7282d700c40b542ad8b96265213cc7110eb109b6153868484b7191448d4093812618f2093c095024d091e2ec8a5a845b001c2df40978502025a10cc515132108562f689188423043c00041f58b9626320e3c5c10a2107162e5899281cf172c07341bd81aa28820d7c03d1511069601e86f2830b00f41ba417f807a0dca067c83514060b940674177939e21920afc4c507e20db422483530a0223c4207415188920db41f884c50a2a0d4c27086bd0d8a1a7c340869b085e0e2420780e9007e02bc099414f896e102a067c5cd019d053606486d281c301344b7822104b60822067c76d1406053406787470de6168c0a787e701c2219429e8057022f045c08ec047023703640f282ba822f015c29e85c10b8a079c13f40e1829e1f9c067888b0b3e045c070834f06a6212445140e1822e170c44a80cf111611241bb83f10b82229c50185b30b46167c08d82bb015e0364207869301c21ee4451411b8382079c45184c50a2a038435e84e0822f170c44a80cf111611241f885c1114e280c2d985a30a2614cc45184c506a6038434986bd0ae6103a070c36d0d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x11a41d5846b08c60a642e4844502aa039c06a830d0622048c1ed8a5500ce0704291820307fa07c4012812d01d2100444e87a710ba220c51888971136146c1a9855d127218d4272440187e61d14429887d0f5e219444588a31152176c0e143f38bba0fcc25389f50e021c1c46186a70bfe22243df893911090ff62e4820314aa0a6432284cd03de14241b980f9119e04b430083f780e601721f9c73310d621043d2885b1102224c0e1888e87db0f04196c2010b920eac294832c8783118c1e043e38f0a02fc1f0c89b0baa0dd21efc89311120eb43c543dd911e1e1c1d6c4a707590f6e41a882b079a20b21ebc7a502e21e8a1e0c3c102eb05d43f343c187820f563ef87a705d220b21e0c46907820f4e3ee87db02e21f921e0c46907820f4641583cd90520f2e0b88832878f0fc4380870711721a9c53b43c188d20ba41dec7a50f4605c43d6412382460e921dbc0c701a61baa1d8c0c701a61b821d7c0c701a61bfa1d6c3f106c90e9e15080f912b90e960d1821a874307740f586d2873728bc52e43998576079432c420389aa080a1cbc8650b6e216a1c9c82b06d30bbc3d242a7808a0a9c3f34147828e02b21b2c0bf04a100ae01584f286c70fec06b81370846009c32c436181f604ca1afc58d158d080e101850e83fb07f44a14359815e154203ac075034d05b60b6844708a6216a0b6c881089a2162022c16d068227942948045050e04ac23185b30ba10d562c7835308a6102a1a0c8b30b6a16e43ff42bd906a16e43f5412b825616e42db87f8850f1db42dc875082db0af402285b3068205b4231810104962514116c5290a7a05fa0b6c045068216cc1448529040205b40e283550afe141c143822c86ab01141188288868316cc034852904020c8c11883ab065b143c28685ad05ae03e4283426d820209b402a43238eda16dc3b142ff906a16dc41542bd808a16cc15e82ed851201a423182df8202092c4df817e857b0af40bac17510690af62d985231586262415e42d9949219b215ec5b710560ba43d2426d87f623b4540850504c209b2034c0690b6a16dc44842898eda16d43b442878b5a080428784ad04c109fe0ff807e84fb1274009c49b00250986152826084f70d3c4a0401586c60d841db8013002a0d1a01ec039007a10fa01dc03900760b42022c045134901a603488a684eb07dc18c82d080d316ec44a4023804601a212dc02306a906fe01181be8487008c121424b80462a2a119c023050d004e0118012802b008c00a409980460262117c023128d086e011825a8373008c20040bd804608ba03fc02300fd01162dc8045100216e402282330b6e1fe422e87f7017a1fec22281b8808b08cc22285b70b6a0114448845d110e226405e88a50373163c2c68550808b06e4125810f008a101c119810f005e11b20dcc24b040214a4119827508ba05b40e2857f043612b40dc86fe84eb16dc175882a849708cc22282ed0b6e163c2c687a50f4e1eb422e87a3017a1542119c2ed0b72043c11980010f2508ce17685b504661eac124c539128908ce0878ac3046314a44a2422d950e0b5a10ac2a105ad082629485c111e5081e0f2807a840b14a428441f38146181a085c31101cf03540764093890619b2042c0dd08d223cc4d488f503be07bc03ec3ff069501ee06c82be8047008c413407786a60fc4253836d041a10aa02cc0e90861008e43d887f075e0eb41d280230a7208cc3d082e30fea0164439852310ee131429b88570a26024c53187bd012621dc2da85c50f42016443988390e560f7c1ea83ad075e0f841d28871038621a412f80e710da0c2c188880f05b20c741c1402387c60f74011887f10e221ec2c5805910e601dc3d0828300021ef449c86ef11c601ec55d886c80f717540b8885510d20c7c47985c50fe901de17782e3010a1d7a02cc3ad075e0e94413810b046601dc01183dd07c614b42c5807d02160a243d0882700f623240f685a50b5a0adc185833500b20b8c3fa410b804614b4413887b10fe21c41d2800102161f6416e80858fea17142e884690109042e0f384f109ea24bc2d6898b11e60aec06c836481db0a6415c405b8b962602011c05b075a008c439835901da1fd4171882681db14b42e2882710e221fc4a282ef0ebe23cc042c46310d205c443640598b8a09241d6807d128a0a6446782d3040e004426881b509e616c415d841d086a1012011c3af074a136c2b584db00b6082c2aa872d07be0eb403e807707ba0f8c1a0808510fe175402c88770a4617042848323098616b426a82050b0621c4118810b128a03b40f582b90a360d34011885701a20da2085c1c109b6082c1ef83dd03e606a4012802d0dea0e6c36088570a36137a076c5ad0e5a248c4a281eb057211141a6887101a2293c43440598aaa21fc28b84c50b6a03b42d185c50b861fd443681f90216016442b82e706da1d7c28086c90d7e27f405487d903820af202cc20b0a6e016416f89a30fb1042e2e1886d09b6155443482090216215a104c4c506da230410c410b8a6e173410a40ed8a2e21fc2ea84db0416042c3ec88270412215c29b898b0ebe21c40cd805910d2085422a8a4f091e11843fa886d094e03b202cc3df00ee0f74232839712320d7c02c420990fe209c08587d909ee175426d820b07be0f84104886904be21b443880e712561fd2073c72d075e) (ReplayFast.packedGroup 6 0xa3c1e9403b8bba111401a84a713ea1c04383861f0d4e1314215836d10bd00d6222816910b6223c262851506a6187c142867b0e021a4c1c6814f0bf5006602085c5124a11a423181f1088a00ec01a804d00321f8c4438891075a1e2201ac6e30dc21bfc1d686da803300ec02085c5124a11a42318445058204b42468067063a01d416a85ad051612b403385dd030e11a42358463088a043c00c848902f20f742628275094e27d438087070c3e1a9c35b834307e200d450e87db10b201bc3c04275888a118c23483dd098a019c2ee846b02d21f74399884110b609d43c184a5095602fc2488337130e0724349869d0cce0a1433a863f07ea177c0ac41798a6613c42c1822080eb05e403a8334891b0104096803b0b8a24942348463088a0a8432282d50632026424684ad8dc61b8437f86db092b129c1e8448d83621226234846b088a07040f48337094e061c20a846d8f022b3444443dd8fc20f74442433788d6118c0b487dd10b61e0c447851506a6261c26289f6836314e4110403b80821714492846908c607c4222803b00ce177418e846d0fc61cf44258875110e224436f828f07e20ff425389f500320cdc3848701091a1214335861f05f20bdc2a481b1014a22da236c0410b8a00ec033892508d211ac231844508da013437086ff0d5a27d41b687070d4e1022236c04103f7171420c812d0246068413f853904b900ee20c82a103f600ec199864500fd0f0611982208767032406c8016861f034c187413b883204ea0a2c8e302890c3e0638016861307640f286e485fb07640f286fe84eb09d440983c10d5d09463c588a104a2079c05782ba84eb22044738782849f238c34f89d310c60bf444941bb81b20aea0a2c69f0d8e10ac2c985970bf609d4280413b834201fa037c197094e0db42ee831d13ea0a3c40887090e0e1c1424a84890cea19ac35386b70d1a0cfc17c8431085601bc09d80a50b2e03cc315862f0cee0c142b7824f0a0500ee1508419123e00ec168827f05aa06840a2892d0b3a04b4184830f009a0ecc0dd42fd86da0bf220cc053034604b21e0c8e307810b2e0e0821c84ff00ec13f82d084bb0a84165833504ba087a138c5f9067a15bc13843d18922065c408859306c90f062ee8a14866f206436f804d0bba0c740968187102101060f884450782010444e87af114e118c2e2846b08d22254432888b07e214641b688a9091e0cdc1e880af0242193c4d6897b0b221a4c0fb8a1287a31ebc45385190b8a0a6452a82b90382126c45181df03de07b4369831501f211b219bc46b0b8a0a6422283710246019c19b85db01d217ac4dd89e080830f441e0804108c611ac234888d10ba220c44d85d50832295405780d506ea1e1220cc041113617541e0841903e22264231888d08d621741b684691106171414c8445095a12643c28a3102460cdc07480f913c21a844618939112e07bc0ef8016866f171419b44ad83820fc444c836d0f4e14642e285eb09361bbc44b869f03be27840748a6c893b25444bd449b898a0d4c23cc92109c110662e2892301da032406c812108f2005a020c04108c611a41de4041878207c4222846308d611a420c816910b2221c253851909fa0db42b7857111121754020841f0f01010641e872f10ce0a641b88a6500ce01043df441988d6111420c84a708fa05c445288630f1612061b6819709221a8c204447d85320dc403389f502e21c1c45288630d4e0db4204441988d617142318299088a224c399886b1082224442d85d5091e146433681c30dde1be444786c711c61adc19e847d0f06065c46684c1062e132c2b7841912fe13fa23ec46b0b8a118c14c80d5024629540f781df0dc203e419bc8cf12f6098c19b447b832e2bf2020c31d13ea09bc38487010e0e19d446186810d4e0cfc02089d5031a23f4249866c88f306d44bd43d1905a118c23483d0841b0d4c106446d854208544a882d4886f1754253866d046a2ae437c818d033a1adc47e83e7097509660b888a4833f11a43c0416988d22202047c259097a12ec0b4808f033d10d63c4836d0ef900d601880350861107e0cb8aca804b009415d433781aa0a6416a8337025910662fc85fd0baa129c449406f832a01ba204c4a715090fde44989f510350fb647189f487b7063425e41f1865a07c41f6402580e605e4096802500b90cde06a837105760cd401283f683e3118c23481f107b6148c23483ab08d6118c2e48445066e2274446885d11061e1444d83f10baa12642f586f50d2e102c1a78353112e13344a0857b0a110cde23483ab08d6118c22283370e8a214c43e87af112a2194445878d11520fc40cb84910812228c28d83530386102c2c885db0d32019c45d84e114c207043e4830b1245102645485230b92080c14c8645099a291428487c90af609bc498894103de0d3c1a3868f01f219cc4a688ce866f0eac234846b08c6111419b840911021e045688888881311ac2318445082a1ccc43588410f4a102442d4415894e0fc40b8878b10c622840cb849106a61a5425e43378a46172410182990c8a133452285090ada15ec498894103de0d3c1a380f9119e0c6419b888110b21e0444483838baa0e0a19bc4150f06224c24885d50d1e0cda20ac4a702e217f43d6878b0f8e1c240cb826f133110264498405911e17540e143fd894e253c46c85fe83e3)) (q (ReplayFast.packedGroup 6 0x113427e836d14c615bc2b887b1083e1dcc06b806b012610dc38384830d4e10841f7842a80d71c642e280d7074e090c07e86e3017a0124035809c820f0424226836d14dd03f62d385e104b5012615080bd0092287a079c4a70f8e1f143dd8267089a0db4546409d8346027203bc0191536006405383bd003217142e885370032029c0b6852d05d21f8c3ed87e10faa01dc3ee40a78b8a0b7a04cc5c50202092a04ac3a50261024e3e689f50fb901e60498420809f172c080824b00ba04cc027817e80e7131428b8a60806b172c080803504960174099804f809e098202ec5cb020201060998131012a086a01dc5af04c207d201ac1010b9605fc0fa81b9087616bc03c80730342029c09782db15ae017200cc1f10082006444e88a708c622542e2803b0fce00d406480d90242026201ac03b0fce11a444583f108d621942228a550382079c4518515093600d4248878c807720d42e2846b10ca0db4234888b088a0b04087803b0f1a00d409080d3018e026649286d2806b11ac432836d08d2222c222803501d204944f086a10d4a1afc34685390132228c262851506a6042427081f70595026607e80f90e8e07f436981e9078100ee1f88197017e12441b2840d094612a4349869d0d2e1a7c31f86f513c2055c05280f30c5622a431b8937028100d62e2892508d621941b6846911161d1c222841903f600fc02686d3054a0b5c0fb81ff0426085c03f8143015a16ac3dc88a30a2a0d4c0848a830711006602081f108c61714235846900322264446885d110600ec492803512f607dc03783b314a901be0e081e7112e131428a8353126a042201ac0410b8a00640f8889900762494231888d08d2220c235885d0fbe00d4057830f07c21e1201ac4690032220c02081f1113200ec231888d08d6217401a83e28077118c446846b10ba0db423488830e72111407480f901fa04944f086a50d1a14e41198949043e088400b81f703d2042444b403588d200644418463111a0fc4235885d0e7207c444c85c50082106401a8007054a048c16b82d5025a07dc0ff8217042601fc1998143102a02b42ee828f0b561ee444b84c50076042201ac0410b8a249400c8017009a14e401a403b8d1a166a00cc469008207c400c803b079a129c234846b088a041c52a809903c2079c443806f0829041e2e282990c8a11a422280c901aa036409088cf124a0c6437f8a1f0db6174c23d4099894e11a4235844514aa07840f3806f0132216417e8781110a0db428a80f9032e051435788cd111102662358445082901be14c837108fa019c3df88851112014e28e89f48077171423188910076032406c8121124a1b8201dc46308d6216c0b48a55038207840f380990f810066234846b0b8a118c02081f1088a0064090892500a61f3c418882b104620a4253806f06da00ec3bc405388d2118c22280530fc6221c44883f1094e0d943c480d3018e1b7a029c46908d6118c2228053094e01bc0b2814f0f022b3c1ef406f894e02bc1d780d3018e1ab41b68a7b091e0eda029c0af08d211ac231844502d21f74399884110b60ec43c183df0922065c2ea8acf0cda193c37786f50df2165c36388e30d2e1adc19e841309820c5c1bf837914790066234846b08c601040f88445003203a401c80f901fa049402988311056208c41484a706da14e411985ff1292087c11086a50dca07dc0f4868d020e20ba029c46908c607c4029888704b22242029c019024a03f407c803901d211a42358041088a01bc253805310b20db4218853904661a944a4821f04421a3437f81f703d204244424053894e049407e80f9007203a423585c5088a17fc35288d70d1a1c0c4fa80670542014c19882d303ee14e40b88863021208cc11086eb03d22282029c0fd00720494167853900a501be09280fd01f200e423585c508c605a429c806f06621b840bc82cd043a078c09d41798b8a08bc23883c102771f0442d81c103d2026644784c50a2a0d4c27086c10dea24e4449406f80720b3c029c233043d0066234846b0b8a118c02081f1088a249400c87cf106220ac4118829094e0db429c840911ae1c0c01d8779006a013437282a505aa0c644e98832807702fc53e4035825a10641d281a104ba09fa00cc4690b8a118c02081f1088a006415282d5063200ec01a87e3110e224424a8788806b00ec2e282a505aa0c6416b800d08d211ac231844502ca00d4029812d030e0262029c1ff0582043c029807f029e0ccc42c88670e5e20f43c0806f00cd00d6222846308d611a401d81650b8a0a9416a8319001a1e0c0cb8035025a026610d8099010204ea01ac4630b8a0a9416a831905ae07fc006800708d211ac01f80530426085c03f833302fa019c05685dd051e16ac1f787b9006905963ee87d50fb61dcc2538480827706c4234846b08c611140e0813b094e11b40a7c17107bd04ee22281690e66210442d878307a202fc248813b082610341a885990b260ac4329827082771a4c34e869711c6196c31f86b3056205642608595077e09c201dc5c5054a0b5418c82d703fe027c006800708d211ac23184450582043c20c813b00fe04b40b28333028600fc109821700ce02b42ee85ab07de1ee401d87e3109621d4443886111220a3c1fe84a713ea03cc3848701078e18c4335861f117e152417b403b88d2019c23584630076) (q (ReplayFast.packedGroup 6 0x70c417412381a6006409187930f460c7c09d849113ca1e443d683d71392170c37786f50ba226fc4e188e30a5a1e743d5817f13a61ea4250804b0c1104ee00c81230f260c7c3d187990f3e034c3b787ad0baa123c4f287910116019c14a83d70bd6170c37786f50ba226fc4e1866711c61a5c296879d0f560be44e98a050f52076c4c184730146156c2a140b5816a213209ac17d02a504be06c8a1682470b8c091412d81aa0ae2093c5271315049606a81308247034c00c871b0fda1fcc3fb8123094e1fe42e185d1100226fc2ea87f10a5a070c3fe412381a60064400848f0212111c22987f90fe2170c4df41098baa09cc084410b8a6e262a084c9d30e02041e461866c8117035414d808a80e30244038865104ed012e2d1804a806b031c01a40d388d2006407580d3105203f623183cb1055026e2228775033e1e2c3c1877d063e026a035c1df00d503ae3fd87a705c620b2069c01908c60ef417180d281331704290809881a71fdc061c7f902e2200201ac2a901f600d2001c0030c52030a053c1ef002d026e253848f078e099a04cc4cd04ca143c00481b50fa501b60f781df0da101ae0f786e680770c7c18e87e8806b100c0a34019806a03ac00c402d8cb200b42114019806a012444e87470032042414c80dd05760ae40e085c511e6021428988a3115226fc4e180bd114e1f24262855d09be2a4c36084970dea06643c640358032092400c8a9b003217144df8049113a222c00c803b00d625140368099112a111c01a81270b8a1ebc453810710ca03f4074813112f602bc04d406d872205fa01ac945114e171406a8a55006a26fc0e0889510ca14b40a888a280d700ec024801911161f9c0538895009200642e2803f137e171445388530e8a0b04432806d01a500ee00c8a9b0032012444e888b014e225422380490032171401d804f937e219201dc04911161ebc00c85c5021200ec02780af014e22544a288a7020e03f4074806b013707dc0af898e809f012444e878d0922171400c8945114e041c52a8133026e013c0e080e9013622541f880fd10ca14c412288a3069e131423c403b8092171400c889d106a04244a2829901aa00ec1b8810b026626fc40e80e90a5a05b42004109809205d2083c5130ba103f61b689e1041a034e55588a280771714080804f026a034c0d1803b0435028614c807d014200e203ec057009a00dc06e82bb03b2079c03e86588073037409982bb023600e40ec86a9068e108a050c0c901f204ca036c36d0a2a043c1f8844906a605441c481c903aa19e433d869f11722784215840f02e6028403640f58a7224f2075c5c50129039e11685d0809300641248048812b14e4479406b80d604d2049c9c90ef101d61ae8535073901ae10a807505a1012600c85c500921e9c39c889b0baa01ac14c8945153626fc289889910ba05fc2968099112e22342628a630f86042c3c280931106037415c80bd0575024e0a8880906e901ae1ea80498b8a00640248299128a19142898a9b0a5a14dc0bf809900d6037415c82bb017a024c3db8797106620c441785d5011d024e4a2851301ba024c253809501d6175407380f5083e11343ce8861011e1eea07ac76f0f12023c3b840e790be1e1c073844d032e1a7c35788cc81d7129c3d688a51142218c3c587c709fa0db4226819704de03ac07983190ce217ea079c2990b8a233c16980e903ee041a075c5930be610ac4f6833e8127224c2ea8092817b0c2c0f581dd0cb20ffc1b940958532037415c85c5128a144c1b8831100ce177418e8093094e27d438087070e0a230c353868d017a039c49c87bb0f8a03cc04a810881cf227c42f836d089a10ac21883ef01d22a0432c40bd914a2284431836d02121134218809583ee03a44bd409391261e94448888f0f82023e2628a6280d701ac4198829106220bc411882b0baa03ac0e0815080d705b414c8093012a129c0358acf1112229445088630922023c30486b280d71dbc3c087890f0e1df421a820d00d50256449885b11021e94435873310821012049c16d0b8a0a6406a80e706e20c4403383f301d20252047c44711cd01ae3c08435081101262e2801900d6209440f87230f2e1f3c41985d5012623cc28985230a5a0d9c418882f02fe208c0e684c511da20ac253844d09fa0db42b78571017a0124402808f0ef22734062c6ef00b31a7c02c8144811f0a3c20385d5021e055406b808f0e121c0432d86bf1186187c4eb80f503a60fe431380c4811f11342538a05011e120c2438493084e108447e834f07de0fa41c2408f8baa24dc378808e8093171447985231062144c4198367104605fc476882b09fa15c422684a70e4a1c8c41282c105ea01243bc89c9159a1bbc0ca818911c60cbc4e940498b8a0d9c479852d01ae0e9c07e8048817b20cc04eca630f6d01262e280bd037e068c0248136812701ac3cb85c5003220a40498a23105e02745068822813b20cc2ea8723103e20940e1409380d620cc4148019014e01de0b8882a80d7171400c807711e6144c291852d06ce161c2c2817f11da01ac3cf87990e221e443d687a50f561ea43ce85d5094e131422684fd06da2b3c2b78571086e1dbc24184870926035c210868707de10ac35086bf0c3e03d4148406b82fe23b42e288f30a260ba43f187170fa21f5c3f287dd0fc21f5426285d5094e) (ReplayFast.packedGroup 6 0x6c01d801908d20824038818500ea1f943e587dd063e099c38088c300ee015c29e8721073e119c2d08589129219b437184830df901de3ee82670e02230c23487d50a720e0c47987730b42035c03c407585ba006c01d820900321ffc038818508d214e447989630b3e168406d807700ae0e7c03a857d0b121604208821f122e02f437680cb0aa610841ca815c80ef1fe425388010baa1fcc3f6871b0fe211341b6841f0eea035c2108483072a19b429f86ef086e0c8412740718a72015201cc0dd00fa00e41ff803480a301f401c4037801a02aa01ac2bb03ce0e62011c0dd026e04c401b804d00fa03ec09d401b8076006c01187db00a211ac02b853d0069014600d882900321fdc18f88890076008c3ed80331102099c38088c301d621641c1878101aa0c443df8939110a14cc0f382bb0b5a13c43dc8583009a0882011c01b1052006416e87f6803700ec00d883302e200cc415401b8076006c23580570a7a008c0288171102e00d43ee40518a7a015c23587e5006b25a42d181a5022d008e00d8019004600d40b882dd0ff100d600c82dd1001008e40b803a803700ec0118019006a0c7c03b80b502da017c02885d5091e05c43368733108221ac42d87dd02121bbc37a86f70df21294255866711c61a5c35b85f902c601c43c1809b06220c3455187c100ce224414a82f9067a15bc138896506560c5c0e7855f06a20f2411380a30036180a038c5d5091e19b437788e30bf215b437c86b70dea1b0437d8675095605c443588410e66082c0aa8197067e1304129831700e215642a2856f046e224418a829b023602fc3f78204817f1354266888f0dc20d4c064853b09c5026e18f85f901360c34033829512ca0be412b8547018d014601a80b500761f9444983f1094e218c43c884f063e02fc03383f70bba0a541fe80510e120f1c07780f10cd61244242896505f2152409f863b117d02fe1f884a701160a6c20a84db04a102d6019803a80ef0b7401ac03b003220040b887f90067118c0734023807600cc01180d30f9d008e019803b0046111c22980351055008e019883300ee00ec01980190fd603f41468833091e170c55a882f004602fc32b89c916021b2c37a81c10f6e1a5c4c3882300ae03d2011c0330076008c01ac8171045008e0198779007600643f580fd0b862ad4417828d1066123c2ea881f104a0d4c09280c30046201419289370d1e091c37786f50e02199c34b86c10bf228144b282f9016a102c4c18547027e165c157863909c6156c3054023806a008c372412590661edc0e8855d1272048e0a386f48067006401d81250066048c0b8814501cf170c50740c7839e0cac0518a34818701340f180f48067006401d812505ba00ec00c8801091e031c3e5866d0dea1a5c01981710eea1fe42e18ab50ffa261c0734033803200ec06387cb018600cc22980e7902e1fc2063c111040e23bc3734033803200ec0618801091e19b437786f50df21adc01987b301ce015c07a80bd018e0d82073c0190076123c33686f50d2e170c55a87fd0fe20d4c20583ef01ce128408440e78b86039c21c4033891e041c47185c3156a1ff42ea87f30fda1c6c10581d10aba051c1a7835706a61fc429e89d113660dbc1f2836b0ffe2a84260833d094a067401941478d821a5c53f840a824b118c061812505ba05c40a2c7dd0222081c47786e0824b0b74091c7e50222081c47786ea820f12ac1ed40eb822223bc37f82fd00f5034e08888ef040e1b9205ec1e303ae1b9a055c0c9080603ec09980570b8d00ee00c803b01d5027624c808b0f0900ee0698aa3007620cc2ea81230e4a1e5c00c87eb01a620c40fc81450f9e037405e842108460f3c1a78107105e145c26280ab1056129c04e82670e0201ac35f882309c226fc0e088f6813b20cc2ea8319064a2014045829b093e0c0c185809c815703740a380aa820f037441985d5106202f42118421090600643f581f9024a0d744158823094e11341b6806b04ce0b1421881070d4101ae38387050d4e1a3403540bd81ba20cc39285af0b420ae415d88f3137e0214289882f017a131404e41258b8629d4211835d02fe097c21f8183101501ae226851906da16f201dc12301a6006401d87930f5a0c7c2ea89e50f220374035876f092e02ac3d2897104cd02ae1fd85c314ea108c4e189bf079e05fc055849e80d7048c01d801913ca1e4406e879301a60554045806700d604943d2412d8b5e0ffc03682ba824b1eb418f82670e0e1a9c38088c30e1219ac32f84a7052a17543cc879f0bd617a42418493090e10841cd83ef0b420b242198051138613ec3d5406b87f6170c01e81468077048c069801905c60a0440080dd00d61dd409287f9025a0b8c140803b05360ae418587b3094e200424b81091392113437a87f10d8226fc2d085c108461ffc1ae8073054504b624b85d512e20ed2092c3fb0b8629d421189c3137e0a4c1e7817f13ba02ae23a825e80d7006440085d501ba1c74045814700760ed438487010cea230c03587b306220afc09681eb075101ae045803b0baa037438e826f12720cfc3fe81871352049403580ab152d051e06b83fb0b8629d44df8085005a0d8c0ad82be826b0c0409a830682770a741a34123824620a43cb8723103e209406988330baa0f2c09d882a828b00644f2413b8b8626fc2e888230a5a)))) (q (q (ReplayFast.packedGroup 6 0x31e2e4844a805700ac3dc40c3865a08c2060c05b054d02fe144832314161d6a012c181004902f62db838280af11ac02b406b8b7601aa05dc345098d02d6231826c81570a94055401b94a2006a059c5c9040501ee0d2814a80331e3c188883f00f60adc15f829d003102ae08181430159028e00080a280af14f44b480570b46069408e40a3906e1d4204ec1930181026e24585ea812f1e54186876e80db079c0364093898a145c0e540918b92265a03ec75306161d3203dc07b03c207640f286cc80f71e3c0f581dd0da101e600087a680df175433488c312ca08e42f4401f803e01bc3d3807780060002037c01f00060bbc3b2405188c20e1a00fc01f00ed00de35b8a1c803f004c01b848f0baa01440e08003003e066c22a82e505de0f0c084801b07b212ac0378a55015e19b4499864f0dea19cc31986b10e020fd434b833f098217e412980910062013c178811e803f123c2ea80510382000c38587570eba05c433687630dde1be4023866711c61adc3ad845302c6042408384a500f2019c18e85f900f602bc00f82bb0516259417c8257035a07ca03dc48f0cda1bbc47185d5063a17e425284530df21adc0b186f50d2e199c4d684130b320d444b2827104ae151c1d14079891e19b437c86b7020e1bd434b86fb0c7e19d43ae870b03820bd414d82bb056e02bc185830d135a1d343a483f5032e1dec0a081590c7208ec1828321067d01460288077800601d63b582ef00021eb2028c013006e000c02881710ec6011c00b848f0baa17ac37c86b70eb6114c083810902c61bec33a86ef11c605c43b1875d0eae1c2c20382e303861d443b3829900ea17e42b6807100ce01dc0cb87490c1a1d3401080af01be06f403c81df067a1f4c3b440218b860a6432282bb03de077c1b98105038a100c01088ce80f3187431b8453091e17ac37a86970dde199c32781cf04560bea03bc453067e1304134826f07ca1d3429685670b1501c6038874d04de0cfc0cb8749061a0ae448981bc80eb0b8c3a882990eae1754385875d03861d9c229848f0bd61be435b81630df619340b887630b860c6419c831d06760c844ff82d300ce130401e83170e9201c43a68559048208fc03182290c0a02cc1fa864e80e30c2c0f682b680a3123c2ea8013006e000c17282ef033611541e1801b02120a641ec84ab094a01bc2f586ef0df61bd437c866711c619d430a86970d6e17e419f8a27016213041298091009e0bc41f38031023e014405c80bb00ce00043888279052e05ea018c03101ed01be17282ef0036171414c83c308aa066c24785d506320c7416a80670bd603a437d86f50df2185434b86b70982014602782f1023e02bc05c82b9061a00043b7404f80021e943ce80478b862aa201ec30d01da248c0da81bc806f000c01ac74f05de00ce000879080470d4c09185e6804302b4131818e803708443c9401981be1b4200bc0010e95004e001800980022b0a001c0190012200c41a80cf000602544e540038012033c44e888b00061114229804e8007002400b87e71152222c44e848f106a0064401801b0dde1bd437c86670d2e1adc17187af002600cc44a83f1135a102c057834f0042008c3e480030f1a0c540cb829b09820aec1f281e713a205da001c7e710a61d1408781550116207418d85db052a0bdc17c82270146000a011c87d10a61d140118a6b0f1a20740cb88cd115a0c6c2ed82950982258425482f70c460eec048824d0a9223f2011c311004623bc1d0402381aa2bda00dc48f0bd617c42ed8555103a0a6c17187af14d6046c3e4855d1146079c0b0814d0575005e004883500320b744014013822223bc089807b0da5002600c803b00261ce400480710fbe037401186b908d2082401e80170842061400d40098026226c2ea882d00321fec01d888300e21f7c01e8033111a0fc401a86ef0dea1a5c0288aa31132061429c85d10b3e168c08d80370f0a1264004844910ba015c1cf815d008e160415a84f08013220c1f8840b00120d3c4d8403781aa022c15d881503ce0a5401b40518ff60c7c2ea8883006a1bbc47185f90ada1bd434b83f1088a11ac1d5885d0012226429485c10a12130c2668623112e0a541a98815013a102a01ac03d0cda06a424c85550f0a28c406a8939112e14e40f384f10b5a0aea004c85d06da13dc44183f10ff61a7c4f0853905860b1c142805100de130c44b87b9001200d2038c01300321fec16e882c802f1ce406e86b9053e0a7408c801680a30db428a84c50c3e190c36489ae80970a7c06482ba807b044410388ef002d00de44b84c5050900d629980e0803700dc01a4013803200f400d803b08d2082403881850096015c29e87211366258c1cf84670b3e16841ad857d0b1216044a4821f0dca1bb406585530842004c0ae404b807a00ec00d80190fd601c441584a7041220c42348833104611341b6853911e616840258267058a10c435088c300a201e2025c4a710661c0438388c30d4e1adc21880e90096014606b80928097108411e8130807b006c01d807501ba008c2348209030a02542d185a1057200d4210803780ae14f40ae815b026d008e06e845f07f6108c2108023079e00f40ad849f08ea00dc02885a305360a74025843d062a0d2407f8967034e05fc04b850508e100f61fd8423057e0ae4475811103ca168c01e834680eb) (ReplayFast.packedGroup 6 0x47c05280ba81271b940d58797015e1c94241841b0136201438781350ba620cc2ae85ef0dea1b040498aa31061026e24187550ef220b40c887970e46209440f883300c315742ed85ef0df618fc3268061027a0894135823e812f178409a408f81a20c22044c003008a1f3a03ec51b14c101e623487210cb101d641788330f6e20142ae88b480db0434099406b83de077c1a5405f81c60ffc212873b04f9013e1be83ea8063059c0184033802e043c0194035817220ea019c2ef022900be24881568037176404d4019889e237200bc019002e043c0178019002e00cc232801a806700641bb8017021e0bbc02780750f4605c43d3401b803617144df401f8b8a0b8400f4019802e084400c801705de1eb200cc0170422006200fc533128a079c52a841d01ca03441a684f2803300cc00b8019003614b44a24019803e00cc00b844508ba00d4033801b063a17542e282ef0f3a1e9c3d282eb017a066c2db84a713ea1e443b788110e121c0438382990032038c24186750d4e1adc52a812d067e12fc036842504d20f9405584eb09da162c30082d501d210b42cc806e806b00d400d40378bc6005201ac2eb0b8a117402f80350a421334284856d05420bd422e8445006e025c04e4037811e0da42ea84a71402240c041403585420bd404b803508ba027417783930f3a02f43d34035888a1174034803700fa0554044819b00a61c5c3e887d50f221f743f180430a32129c1b684fd00d600d42b783e700f1014e1508052812f055417780cb012e268203ec45d088a01f404ec2ef0edd01f618c82a10b8a01f2047c2ef0f4d01f603482ef07260b543ce87a70f56129c1b680e90292020a00dc2e50035007e00b810f000200cc00b807d071e007c2dc801b003e16dc2c785d5021e0bbc0658393009e00843d3845706b101f61c7801f0b72006c00f85b70b1e0bd42ea807c81131f7c3c2830d107e248c48980a680fb043c17780cb009e1e9c22b848f0112193c04b80af01d900ce00b82eb006500de2ea8a1b10de1c1c0cd803680f30fa43da40338066028403e87ac806700cc00b80a104221ea2035c9d5090e1a8a01ac4bf0d6a0e2a019c0330142005c108803480a70c344d0403585ca1e4a019c0a100d6002c019807d0f3900ce050806b002e043c02f8035011e01e40298033053202740638091016e08040c089a1038e0c34300409d8f4e1e943b78019134224e404b83ed0ddd014e3f188910f12226414c89a1061a0c4403380530f8901e60aa8079016e1e9c56887a480f322445688898806b005c0878079006a023c28a84c5013a14542da810f00020e4c3b7836d094e028c00c409d813a1e1401e80e3100d028e062893880f3005c047810f00f22b4400087a480f3005c087807881430bbc00b400b88ba002c54d817e801711741fd825f00160ab204ec7df0f0a28c414c89a0811f1164228888c80270114009406b80d601f6108801680d701f40358017021e01d400b858f05de1ea43ce87a708ae0d4c24782d880fb005c00f838e80d70e3c00b403d8aba26da00bc03d00d6005c03e80030b6a16e415387e3016a1f2a01ec017007a01f60228002807b01ac01e87da80e3118c1538002802f01ac00b82e90e9d01ae038806b00fa11a40018aa3068101f6155803d00e201ac3fb85b9000501c6051806b855600f4038806b011e11a4050807c811f1e8c06188870b6a000a038c06b055600f43b0876b0e9609242e28299088a11743b2876305c201c404789550ecd01ae155803d00d6082c03e406b80d61daa047c0e501a21ba2035c20b055600f4035807d807616dc0698a9b08c605a2035c06b0baa0a64155803d0ec21d5c3ae87690b8219142918a9b0eca015403d80b3088a1d8c19184a700e21d9c52284cd0e9a1424137856d0af615d4500893109de005438487010e0e07bc20b841d068e11bc46a85e308fe19d433588c30d4e0ae404f8753062a02b418e815501d20cfc216818d0b3217a42f583c50a8501c625385d5083e1d244d0830d06221d4c029874c80d716d400185b50baa0a64155803d0ec21714038874901c6268418683110ea61d3418e83670eb61d9428c808f0ece14b401089450ec6111442a836d094e1c1c03586a703ee203421840718b8a1d5c38585b509ee17541b3875b02fe14643b28197092e01c407680bf0a5a1d9c2628a93011e17ac2ad807d0dde1bec18e88e30cea274c04e8270817f16d44a28055088a1d8c1b684a7097a016435740718b6a175407280d10dd202fc3b3808f0bd601c4377831d11c6274c42a8688817f14b44a2841d03be23fa038c74d00fa0774491405b81b207bc15d403d803e16d42d9803d0e9e0a9c02d87e2807b007c2db858f0b1a16cc01e80c101a6148c4a2844500e2030c4c583ab08c61e941cb888d10821ccc43588930386123c1af888f0dea133434b8509081615ec13d40718532163c2c683230ed61d9405f848f06be193c37d86f5015e19d434b8a5506aa1d9c0f3802100e21d2a069c5b305d900f600f80c10bea16dc18e8067063200f2060c5b3050e0d04095805b88c6270a01ec2a1018216cc15082d301a6035c02d803d0f05035e01e874881a716cc16a80d301ae163406d805b111a2a6c222841e81b7163405f876508a6107a060c0c10e9d035e144805b00d1034e44981010ed5032e17782eb0f21)) (q (ReplayFast.packedGroup 6 0x79c00186d28017033c5554009819e0034017888b10ca00ec2968453115217442478463112a0fc400580d50116207400d86f50d2e102c004834f12010026067802f03be07bc0f380090da5002e005800d90ca033c451803b001e22a440e855d0536022c3c68011092e222c2f888f308d200e437a800d0f5e1b04039400f819e00ec454855d0bb617a437a86c1001e222c4798539001a01cc3d7400f8aba0d4c0078453091e07040a3400f80221e3406a8353019e0afc454855d03321bd434b86c1043200ec0068453091e003a008c353019e00ec2298491115215742f882f30dea003434b800f8ba2102c231897c801708dc067802f0a5a003c005803d0da5002e0f781bb00160a6c18a400f819e00bc02581e700131ebc00780091381003e14f87af019e222c41a807704de004401480c9003e03e416a82d70076111418c802504c622a419a848f0116003c3c6867311c9003e461868f0be20d3c2aa800f0041011602281c2805b079c025400781ba11a4003802d14a9011643e80171049010e235890a807f1644280403d83be0192014c01f075600a2001c5c501f2000a01dc89d002e20b201bc29900b500d622f805c800b001435c402f800a0212015c005135100760028a1e801313dc004400389ee000a008c01d002100a604c8010804f13dc03440238fa60042010c9410021007e5118010801f147c008400d8a460042002c00f000a00343a380170dc9006e2478936802b013412a40119062005c453400b857e0adc2d6802a80130a6400880f9093a0b52003c6590846001c013400385322762000c0030eaa0084001800100121f3a000c0030eaa20cc416883500021de400d88290322125c2e285d5002a0d9c4118459046a129c0054001800225e400f401989a2231a000c0030eaa008400f80030eaa00043db8835105a20cc2e2802300a60d9c3bc8497032200540018755105e24e437c86b70032002e005882a8047007c001875500021edc41688331052008c00d830d0ef1007e00987ce800700bc04440018002007c3db883504221e5c01180030091008e41a88330baa20b44148013091e115400d80310f9e1de4415892301da20fc02381c10052208c01186e5122620ba001c92300c203b2000c0030002000c5288754803f0c4c0178755003e2944017800180021e5a010c7eb05ce08443cb401f862a0c4c3db8835105a20cc2e2801f10520d9c00a80e3104620bc52a855d1272070437a86c1015220c4291805510560bfc01d401f862600bc3aa83150f6e20d441985d5105a101c24784550062007c41586f5008e1a5c4118021105e260c4048022804314b401082b5019a037c03286e4803f20cc03a85eb002a123c41440158b8a14b42e88445106620d42ea882d053200bc3aa87250e46209440f8367007a01ec02a803f10461edc41582ff003e29540768035094e1e5c0e081df03de011402186e5069e13a404f85b1006e201418a81550156013c41884d30a12143c00a856d0aee18040fb846f140201fc16a87090e021c1c04080e90cd6191c46186a70d6e10b404785990bd606a4533849300a2083c1bd84bf031623f4193854280a3230c533826b00de0ca447e404f86da14641c480590cf100de2f08036808b077c0f786e5094e0a64212804509de25042d2883100be0db428c877900b21abc04140458ac21cd4273884708ee16c201fc04501ca034420e88ff0dc900f60f6856714e2295201dc4a7005e1d5422c85c505321bbc37a86f90d3e238c36086b704ce020c18c877905aa03cc4bc80e910621edc21680910b2e01f43cb4035806a0fbc2d585cf088a29540e085c5053200bc214872508ca0ffc35c882d104601ac0468797105e06d428d86e503d61edc41a85d5094e00f449c84c508821bba01ac829006300d4416402f805e20a406e8030804f009c036402f805e20ca001c2bd000500be0178ab1105a20ac01ac171106900be203802f00ae007441888350b6a00ea017c823005e00c600182ff057a118c14c805c805f20bc05780d50ef220b44c286970dea2b2200ec5c1024d006e0c88455093202e4412881f01261a8431986b10982233401887cf003a1a7434b863f0dea00bc0ac88d11392006c2f5816f010e0efc2c685930bae1a2c33b863b0d221aac0a084b1014a047c027842e8063043c004401d8172115424c8413032226ac2f586fb0c7e056400e80930d62130404388cd005e05bc37a8959006a02c41a7882b0322115435888cd0942126426083e50c6602e401880e9023e00fc1c08051104500c641585c3069e165c2cc83ef08aa13040878825087a110c23081af10460d4c1c0882f023e000429684cd148a1e5c27987b714a20b9c0e0829905ae00c40b581f7044606ca049c8b911861882047c4a70861008e2ae802280ef005c019c0330ed9018e23185c31569011641a80610f9e011402480770f2d01263e78045050201244f340618052070415a82b301a2023c37281df03ba06dc3db882f01a21b940d5879701c61de406e8755015e1c8c412881f105a06440498063100a20cc24b806080c71d54416879710661de40c8849700c6178c183813902ae184c37c89c91069018e3bc84970aba06443918825026a025c2e988470bde20d41dc86fb0dea1be430a863f0d821adc0ab81590032018c415845b10461164021807d0992) (q (ReplayFast.packedGroup 3 0x3e14c80408007171402180028017005c3f3400991de04bc42186d2800b20d401980cf0012012c00287c901ea14e402685d10da604a414e82ba801307843e48005800a002402b800c800b002406e80050016079406780788017037415d85a3012900260f3800911160374234802a801322a406780630a66002c02188950fce00b40f3803100121f2400c8283002a1b4a005c0cf156a0aac0384003819e00bc01b8003004607b400487c8800700dc14c8865019e00bc445803b08a6002c2318895004e0fc41b6800300960aec36980af01aa048445484d1135a1e3416b87b90d2607dc1ba85130d8e00fa001c03703be) (ReplayFast.packedGroup 2 0x13000e000400b80050f5e00243b680031381002600b800505de1eba003c00b0f9d000e3d780071116003c00188a310ca214c3a2800d11521f24004830b00ce176c022803a801f171408540078b8a0a6400180dd006a2954234800f01f20d9c00680070f92169c0f581dd0039))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1710106 : (runProg 6 (evenMask 217) (s1710106,get4 s1710106 0) p1710106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h58 h120 h122 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1710106 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4048 u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,Z952,(R u121 Z2102 121),Z3318⟩,⟨⟨Z334,Z4132,Z334,Z334⟩,Z1220,Z2325,Z3658⟩,⟨Z529,Z1495,Z2618,Z3882⟩,⟨(R u71 Z748 71),Z1831,(R u128 (R u120 Z2899 120) 128),Z3971⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4066 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1022 u92 92),(R Z2166 u122 122),Z3386⟩,⟨⟨(R u1 Z389 1),(R Z4156 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1274 121),Z2382,Z3718⟩,⟨Z576,Z1562,(R u124 Z2675 124),Z3908⟩,⟨Z785,Z1870,(R u121 Z2937 121),Z3989⟩⟩,⟨⟨⟨Z160,Z4087,Z160,Z160⟩,(R Z1102 u30 30),Z2221,Z3469⟩,⟨Z460,Z1341,(R Z2461 u64 64),Z3778⟩,⟨(R Z625 u5 5),(R u37 (R u1 Z1666 1) 37),(R u37 Z2703 37),(R Z3935 u126 126)⟩,⟨Z864,(R u37 Z1910 37),(R u124 (R u121 Z3027 121) 124),Z4009⟩⟩,⟨⟨⟨Z261,Z4109,Z261,Z261⟩,(R u71 Z1169 71),(R u124 Z2257 124),Z3582⟩,⟨Z484,(R u28 Z1397 28),(R Z2565 u58 58),Z3837⟩,⟨Z702,Z1755,(R u120 Z2780 120),Z3951⟩,⟨Z901,(R u101 (R u71 Z1999 71) 101),(R u121 Z3149 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,Z2126,Z3323⟩,⟨⟨(R u7 Z340 7),(R Z4138 u126 126),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1229 u96 96),Z2333,Z3666⟩,⟨Z540,Z1499,Z2641,Z3886⟩,⟨Z762,Z1842,(R u128 (R u120 Z2905 120) 128),Z3975⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4070 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1030,Z2170,Z3417⟩,⟨⟨(R u65 Z424 65),(R (R Z4167 u126 126) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1280 121),Z2389,Z3724⟩,⟨Z587,Z1569,(R u124 Z2682 124),Z3916⟩,⟨(R (R Z810 u96 96) u112 112),(R u101 Z1891 101),(R u121 Z2941 121),Z3993⟩⟩,⟨⟨⟨Z178,Z4092,Z178,Z178⟩,Z1126,Z2225,Z3525⟩,⟨Z469,Z1367,(R u57 Z2497 57),Z3786⟩,⟨Z632,(R u101 (R u65 Z1698 65) 101),(R u37 Z2719 37),Z3939⟩,⟨Z873,Z1931,(R u121 Z3040 121),(R Z4016 u127 127)⟩⟩,⟨⟨⟨Z287,Z4115,Z287,Z287⟩,Z1182,(R u124 Z2265 124),Z3591⟩,⟨Z493,(R u28 Z1405 28),Z2577,Z3861⟩,⟨(R u7 Z713 7),Z1763,(R u120 Z2795 120),Z3955⟩,⟨Z906,Z2029,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,Z997,(R Z2142 u58 58),Z3333⟩,⟨⟨(R u7 Z344 7),Z4142,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1244 57),Z2342,Z3690⟩,⟨Z547,Z1543,Z2645,Z3899⟩,⟨Z771,Z1854,(R u57 Z2923 57),Z3981⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4074 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1054,Z2195,Z3430⟩,⟨Z444,(R (R Z1313 u30 30) u58 58),Z2408,Z3759⟩,⟨(R Z595 u92 92),Z1590,(R u124 Z2687 124),Z3922⟩,⟨(R u1 Z830 1),(R u101 Z1898 101),(R (R u121 Z2945 121) u122 122),Z3999⟩⟩,⟨⟨⟨Z183,(R Z4100 u126 126),Z183,Z183⟩,(R u7 Z1137 7),Z2232,Z3550⟩,⟨Z476,(R Z1388 u92 92),(R u121 Z2523 121),Z3795⟩,⟨Z644,Z1723,(R u101 Z2745 101),Z3943⟩,⟨Z882,(R u101 Z1937 101),(R u124 (R (R Z3102 u92 92) u122 122) 124),Z4020⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4119 u112 112),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1194,(R u37 Z2278 37),Z3614⟩,⟨Z512,(R (R u28 Z1416 28) u60 60),(R Z2589 u122 122),Z3874⟩,⟨(R u7 Z722 7),Z1813,Z2824,Z3961⟩,⟨Z913,(R u57 Z2067 57),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,Z4060,Z35,Z35⟩,(R Z1017 u92 92),Z2154,Z3372⟩,⟨⟨(R u71 Z368 71),(R Z4148 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1265 121),Z2348,Z3712⟩,⟨(R u28 Z558 28),Z1553,Z2657,Z3904⟩,⟨Z775,Z1866,(R u57 Z2928 57),Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4082,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1080,Z2217,Z3446⟩,⟨Z453,(R (R Z1337 u92 92) u122 122),Z2444,Z3763⟩,⟨Z599,(R u28 Z1611 28),(R u124 (R u120 Z2691 120) 124),(R Z3926 u112 112)⟩,⟨(R u65 Z847 65),Z1905,(R u57 Z3012 57),Z4004⟩⟩,⟨⟨⟨Z188,Z4105,Z188,Z188⟩,(R u7 Z1149 7),Z2241,Z3569⟩,⟨Z480,(R Z1392 u92 92),Z2537,Z3824⟩,⟨(R Z678 u30 30),Z1732,Z2762,Z3947⟩,⟨Z892,(R u37 (R u7 Z1973 7) 37),(R u57 Z3111 57),Z4024⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4128 u126 126),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1207 u56 56),(R u101 Z2311 101),Z3652⟩,⟨Z522,(R Z1470 u30 30),Z2600,Z3878⟩,⟨(R u71 Z739 71),Z1819,(R Z2858 u127 127),(R Z3965 u96 96)⟩,⟨Z926,(R u57 Z2080 57),(R Z3233 u64 64),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4049 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,(R u121 Z2106 121),Z3319⟩,⟨⟨(R u7 Z335 7),(R Z4133 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u120 Z1221 120),Z2329,Z3661⟩,⟨Z531,Z1496,Z2620,Z3883⟩,⟨(R u71 Z749 71),Z1836,(R u128 (R u120 Z2900 120) 128),Z3972⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4067 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1024,(R Z2167 u122 122),Z3388⟩,⟨⟨(R u1 Z392 1),(R Z4157 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1276 121),Z2383,Z3719⟩,⟨Z579,Z1563,(R u124 (R u120 Z2678 120) 124),(R Z3909 u96 96)⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z3990⟩⟩,⟨⟨⟨Z161,Z4088,Z161,Z161⟩,Z1121,Z2222,Z3481⟩,⟨Z461,(R u28 Z1344 28),Z2488,Z3780⟩,⟨Z626,(R u37 (R u1 Z1677 1) 37),(R u37 Z2710 37),(R Z3936 u126 126)⟩,⟨Z868,(R u37 Z1912 37),(R u124 (R u121 Z3028 121) 124),(R Z4010 u112 112)⟩⟩,⟨⟨⟨Z264,(R Z4112 u126 126),Z264,Z264⟩,(R u71 Z1172 71),(R u124 Z2259 124),Z3583⟩,⟨Z485,(R u28 Z1399 28),(R Z2566 u58 58),Z3839⟩,⟨Z703,Z1758,(R u120 Z2783 120),Z3952⟩,⟨Z902,(R u101 (R u71 Z2000 71) 101),(R u121 Z3150 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4053,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R Z2138 u58 58),Z3324⟩,⟨⟨(R u7 Z341 7),(R Z4139 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1235,Z2335,Z3670⟩,⟨Z541,Z1531,Z2642,Z3895⟩,⟨Z765,Z1843,(R u120 Z2908 120),(R Z3978 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4071 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1032,Z2191,Z3424⟩,⟨(R u65 Z428 65),Z1288,Z2392,Z3752⟩,⟨Z590,Z1571,Z2683,Z3918⟩,⟨Z811,(R u101 Z1892 101),(R u121 Z2942 121),Z3994⟩⟩,⟨⟨⟨Z179,Z4093,Z179,Z179⟩,Z1127,Z2227,Z3531⟩,⟨Z470,Z1378,(R u57 Z2499 57),Z3787⟩,⟨Z635,(R u101 (R u65 Z1703 65) 101),Z2722,Z3940⟩,⟨Z877,(R u101 Z1932 101),(R u121 Z3041 121),Z4017⟩⟩,⟨⟨⟨Z290,Z4116,Z290,Z290⟩,Z1183,(R u124 Z2269 124),Z3596⟩,⟨Z500,(R u28 Z1406 28),Z2583,Z3866⟩,⟨(R u7 Z714 7),Z1765,(R Z2804 u126 126),(R Z3958 u126 126)⟩,⟨Z907,(R Z2034 u56 56),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4057,(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,(R Z2143 u58 58),Z3337⟩,⟨⟨(R u71 Z361 71),(R Z4145 u126 126),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1245 57),Z2343,Z3707⟩,⟨(R u28 Z549 28),(R (R Z1548 u96 96) u126 126),Z2647,Z3900⟩,⟨Z772,Z1859,(R u57 Z2924 57),Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4077 u96 96) u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u69 69),Z2196,Z3433⟩,⟨Z447,Z1322,(R (R Z2432 u112 112) u127 127),Z3760⟩,⟨(R Z596 u92 92),Z1591,(R u124 Z2688 124),Z3923⟩,⟨Z833,(R u101 Z1899 101),Z2999,Z4000⟩⟩,⟨⟨⟨Z184,(R Z4101 u127 127),Z184,Z184⟩,(R u7 Z1139 7),Z2234,Z3563⟩,⟨Z477,(R Z1389 u92 92),(R u121 Z2525 121),Z3801⟩,⟨(R Z647 u69 69),Z1726,Z2748,Z3944⟩,⟨Z883,(R u101 Z1939 101),Z3105,Z4021⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4121,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1196,(R u37 Z2291 37),Z3615⟩,⟨Z514,(R (R u28 Z1418 28) u60 60),(R Z2591 u122 122),Z3875⟩,⟨(R u7 Z723 7),Z1814,(R Z2829 u56 56),Z3962⟩,⟨Z914,(R u57 Z2070 57),Z3226,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4063 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1018 u92 92),Z2156,Z3382⟩,⟨⟨(R u71 Z369 71),(R (R Z4151 u112 112) u126 126),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1268 121),Z2362,Z3713⟩,⟨(R u28 Z560 28),Z1554,Z2663,Z3905⟩,⟨Z777,Z1867,(R (R u57 Z2929 57) u58 58),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1088,Z2218,Z3449⟩,⟨Z455,(R (R Z1338 u92 92) u122 122),(R Z2456 u64 64),Z3764⟩,⟨Z602,(R u28 Z1612 28),(R u120 Z2692 120),Z3928⟩,⟨(R u65 Z849 65),(R u37 Z1906 37),(R u57 Z3013 57),Z4005⟩⟩,⟨⟨⟨Z189,Z4106,Z189,Z189⟩,(R u71 Z1161 71),Z2251,Z3570⟩,⟨Z481,Z1393,Z2541,Z3830⟩,⟨Z694,Z1749,Z2770,Z3948⟩,⟨Z894,(R u37 (R u7 Z1974 7) 37),(R u57 Z3112 57),Z4025⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4129 u126 126),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1209,(R u101 Z2313 101),Z3653⟩,⟨Z523,(R Z1472 u30 30),Z2610,Z3879⟩,⟨(R u71 Z742 71),Z1824,(R u128 (R u120 Z2887 120) 128),Z3967⟩,⟨Z938,(R u121 Z2093 121),(R Z3234 u64 64),(R Z4043 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4050 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z964,Z2112,Z3321⟩,⟨⟨(R u7 Z337 7),Z4134,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u120 Z1224 120),Z2330,Z3663⟩,⟨Z535,Z1497,Z2630,Z3884⟩,⟨(R u71 Z751 71),Z1839,(R u128 (R u120 Z2902 120) 128),(R Z3973 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4068 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1025,(R Z2168 u122 122),Z3390⟩,⟨⟨(R u1 Z398 1),(R Z4160 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1277 121),Z2385,Z3721⟩,⟨Z581,Z1566,(R u120 Z2680 120),(R Z3910 u96 96)⟩,⟨(R (R Z807 u96 96) u112 112),(R u101 Z1889 101),(R u121 Z2939 121),Z3991⟩⟩,⟨⟨⟨Z162,(R Z4089 u112 112),Z162,Z162⟩,Z1123,Z2223,Z3501⟩,⟨Z462,(R u28 Z1347 28),(R u57 Z2490 57),Z3782⟩,⟨Z628,(R u37 (R u1 Z1678 1) 37),(R u37 Z2712 37),(R Z3937 u127 127)⟩,⟨Z869,(R u37 Z1913 37),(R u124 (R u121 Z3029 121) 124),Z4012⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4113 u127 127),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1174 71),(R u124 Z2263 124),Z3585⟩,⟨Z486,(R u28 Z1400 28),(R Z2567 u58 58),Z3840⟩,⟨Z705,Z1760,(R u120 Z2791 120),(R Z3953 u112 112)⟩,⟨Z904,Z2011,(R (R Z3155 u126 126) u127 127),(R Z4032 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,Z973,(R Z2140 u58 58),Z3327⟩,⟨⟨(R u7 Z342 7),(R Z4140 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1239 57),Z2340,Z3675⟩,⟨Z545,Z1532,Z2643,Z3896⟩,⟨Z768,Z1844,(R u57 Z2919 57),(R Z3979 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4072 u96 96) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1046 u5 5),Z2193,Z3425⟩,⟨Z436,(R u28 Z1291 28),Z2394,Z3756⟩,⟨(R Z593 u92 92),Z1572,(R u124 (R u120 Z2684 120) 124),Z3920⟩,⟨(R u1 Z817 1),(R u101 Z1895 101),(R u121 Z2943 121),(R Z3997 u126 126)⟩⟩,⟨⟨⟨Z181,Z4094,Z181,Z181⟩,(R u7 Z1132 7),Z2228,Z3534⟩,⟨Z472,Z1381,(R u121 Z2516 121),Z3789⟩,⟨Z637,(R u101 (R u65 Z1704 65) 101),(R u101 Z2738 101),Z3941⟩,⟨Z879,(R u101 Z1933 101),(R u128 (R u124 Z3084 124) 128),Z4018⟩⟩,⟨⟨⟨Z293,Z4117,Z293,Z293⟩,Z1184,(R Z2271 u112 112),Z3610⟩,⟨Z503,(R u28 Z1408 28),Z2586,Z3868⟩,⟨(R u7 Z716 7),Z1773,Z2806,(R Z3959 u127 127)⟩,⟨Z908,(R u120 Z2056 120),(R (R Z3182 u30 30) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4058 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,Z2144,Z3339⟩,⟨⟨(R u71 Z365 71),(R Z4146 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1248 57),Z2344,Z3708⟩,⟨(R u28 Z552 28),(R (R Z1550 u96 96) u126 126),Z2650,Z3902⟩,⟨Z773,Z1862,(R u57 Z2925 57),Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4078 u96 96) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1075 u69 69),Z2200,Z3439⟩,⟨Z450,Z1331,(R (R Z2433 u112 112) u127 127),Z3761⟩,⟨(R Z597 u92 92),(R (R Z1603 u96 96) u127 127),Z2689,Z3924⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),(R u57 Z3010 57),Z4001⟩⟩,⟨⟨⟨Z186,(R Z4102 u127 127),Z186,Z186⟩,(R u7 Z1143 7),Z2236,Z3564⟩,⟨Z478,(R Z1390 u92 92),(R u121 Z2529 121),Z3820⟩,⟨Z652,Z1728,Z2753,(R Z3945 u96 96)⟩,⟨Z884,Z1958,(R u57 Z3106 57),Z4022⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4122,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1199,(R u101 Z2304 101),Z3619⟩,⟨Z515,Z1447,(R Z2593 u122 122),Z3876⟩,⟨(R u71 Z733 71),Z1817,(R u120 Z2833 120),Z3963⟩,⟨Z915,(R u57 Z2074 57),Z3230,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4064 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1020 u92 92),Z2158,Z3384⟩,⟨⟨Z386,(R (R Z4152 u112 112) u127 127),Z386,Z386⟩,(R u121 Z1270 121),Z2373,Z3715⟩,⟨(R u28 Z563 28),Z1557,(R (R Z2672 u56 56) u60 60),Z3906⟩,⟨Z778,Z1868,(R u121 Z2935 121),Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4085,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1092,Z2219,Z3456⟩,⟨Z456,(R Z1339 u122 122),(R Z2458 u64 64),Z3775⟩,⟨Z605,(R u28 Z1623 28),(R u124 Z2693 124),Z3929⟩,⟨(R u65 Z851 65),(R u37 Z1907 37),(R u57 Z3014 57),Z4007⟩⟩,⟨⟨⟨Z190,(R Z4107 u112 112),Z190,Z190⟩,(R u71 Z1163 71),(R u124 Z2252 124),Z3574⟩,⟨Z482,(R u28 Z1395 28),(R Z2562 u58 58),Z3833⟩,⟨Z699,Z1752,Z2771,Z3949⟩,⟨Z895,(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57),Z4026⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4130 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u120 Z1212 120),(R u101 Z2317 101),Z3654⟩,⟨Z525,Z1477,Z2615,Z3880⟩,⟨(R u71 Z745 71),Z1825,(R u128 (R u120 Z2893 120) 128),Z3968⟩,⟨Z945,(R u121 Z2096 121),(R Z3235 u64 64),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4051,(R u65 Z21 65),(R u65 Z21 65)⟩,Z966,Z2117,Z3322⟩,⟨⟨(R u7 Z338 7),Z4135,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u120 Z1227 120),Z2332,Z3665⟩,⟨Z538,Z1498,Z2632,Z3885⟩,⟨Z758,Z1840,(R u128 (R u120 Z2903 120) 128),Z3974⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4069 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1028,(R Z2169 u122 122),Z3415⟩,⟨⟨(R u65 Z415 65),(R Z4161 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1279 121),Z2388,Z3722⟩,⟨Z583,Z1568,(R u124 Z2681 124),Z3914⟩,⟨(R (R Z808 u96 96) u112 112),(R u101 Z1890 101),(R u121 Z2940 121),(R Z3992 u112 112)⟩⟩,⟨⟨⟨Z164,(R Z4090 u112 112),Z164,Z164⟩,Z1125,Z2224,Z3515⟩,⟨Z467,(R u28 Z1349 28),(R u57 Z2493 57),Z3784⟩,⟨Z631,(R u101 (R u65 Z1692 65) 101),(R u37 Z2716 37),(R Z3938 u127 127)⟩,⟨Z871,(R u37 Z1915 37),(R u121 Z3039 121),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4114,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1175 71),Z2264,Z3589⟩,⟨Z488,(R u28 Z1402 28),Z2574,Z3854⟩,⟨(R u7 Z710 7),Z1761,(R u120 Z2792 120),Z3954⟩,⟨Z905,Z2022,(R (R Z3179 u58 58) u64 64),(R Z4033 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,Z993,(R Z2141 u58 58),Z3328⟩,⟨⟨(R u7 Z343 7),Z4141,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1242 57),Z2341,Z3689⟩,⟨Z546,Z1534,Z2644,Z3898⟩,⟨Z770,Z1853,(R u57 Z2921 57),Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4073 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1051,Z2194,Z3427⟩,⟨Z440,(R u28 Z1302 28),Z2401,Z3758⟩,⟨Z594,Z1574,(R u120 Z2686 120),Z3921⟩,⟨(R u1 Z823 1),(R u101 Z1896 101),(R u121 Z2944 121),(R Z3998 u127 127)⟩⟩,⟨⟨⟨Z182,(R Z4099 u126 126),Z182,Z182⟩,(R u7 Z1135 7),Z2230,Z3548⟩,⟨Z473,Z1384,(R u121 Z2519 121),Z3791⟩,⟨Z638,Z1712,(R u101 Z2740 101),Z3942⟩,⟨Z880,(R u101 Z1936 101),(R u128 (R u124 Z3095 124) 128),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4118 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1193,Z2276,Z3613⟩,⟨Z509,(R u28 Z1411 28),(R Z2588 u122 122),Z3873⟩,⟨(R u7 Z720 7),Z1799,Z2817,Z3960⟩,⟨Z910,Z2064,(R (R Z3183 u30 30) u58 58),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4059,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1006,Z2145,Z3351⟩,⟨⟨(R u71 Z366 71),(R Z4147 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1253 57),Z2345,Z3710⟩,⟨(R u28 Z554 28),(R (R Z1552 u96 96) u126 126),Z2651,Z3903⟩,⟨Z774,Z1865,(R u57 Z2926 57),(R Z3984 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4080,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,Z2205,Z3443⟩,⟨Z452,(R (R Z1336 u92 92) u122 122),Z2437,Z3762⟩,⟨(R Z598 u92 92),(R (R Z1604 u96 96) u127 127),(R u124 (R u120 Z2690 120) 124),(R Z3925 u112 112)⟩,⟨(R u65 Z843 65),(R u101 (R Z1904 u69 69) 101),(R u57 Z3011 57),(R Z4002 u96 96)⟩⟩,⟨⟨⟨Z187,Z4104,Z187,Z187⟩,(R u7 Z1145 7),Z2238,Z3566⟩,⟨Z479,(R Z1391 u92 92),(R u121 Z2532 121),Z3823⟩,⟨(R Z675 u30 30),Z1729,Z2758,Z3946⟩,⟨Z891,(R u37 (R u7 Z1962 7) 37),(R u57 Z3110 57),Z4023⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4123,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1205 u56 56),(R u101 Z2310 101),Z3620⟩,⟨Z519,(R Z1469 u30 30),Z2594,Z3877⟩,⟨(R u71 Z736 71),Z1818,(R u120 Z2839 120),Z3964⟩,⟨Z917,(R u57 Z2076 57),(R Z3232 u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4065 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1021 u92 92),(R Z2164 u122 122),Z3385⟩,⟨⟨Z387,Z4153,Z387,Z387⟩,(R u121 Z1271 121),(R (R Z2379 u112 112) u126 126),Z3716⟩,⟨Z568,Z1560,(R u120 Z2674 120),Z3907⟩,⟨Z779,Z1869,(R u121 Z2936 121),Z3988⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,(R Z1098 u30 30),Z2220,Z3458⟩,⟨Z459,(R (R Z1340 u92 92) u122 122),(R Z2460 u64 64),Z3776⟩,⟨(R Z621 u5 5),(R (R Z1630 u30 30) u64 64),Z2700,Z3930⟩,⟨Z859,(R u37 Z1909 37),(R u57 Z3015 57),Z4008⟩⟩,⟨⟨⟨Z247,Z4108,Z247,Z247⟩,(R u71 Z1167 71),Z2253,Z3579⟩,⟨Z483,(R u28 Z1396 28),(R Z2563 u58 58),Z3835⟩,⟨Z700,Z1753,Z2773,Z3950⟩,⟨Z899,(R u101 (R u71 Z1997 71) 101),(R u57 Z3123 57),(R Z4027 u112 112)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4131 u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u120 Z1215 120),(R u101 Z2322 101),Z3656⟩,⟨Z526,Z1494,Z2616,Z3881⟩,⟨(R u71 Z746 71),Z1830,(R u128 (R u120 Z2894 120) 128),Z3970⟩,⟨Z948,(R u121 Z2100 121),(R Z3236 u64 64),Z4045⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1710106 ok1710106)
