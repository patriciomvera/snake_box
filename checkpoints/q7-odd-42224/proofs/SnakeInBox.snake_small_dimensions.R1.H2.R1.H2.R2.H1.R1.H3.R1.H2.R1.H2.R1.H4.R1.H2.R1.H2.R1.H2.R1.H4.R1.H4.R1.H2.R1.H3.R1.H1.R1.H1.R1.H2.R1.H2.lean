import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2272157 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195149) (lf 155653) (lf 155653)) (lf 35736342732817) (lf 12953526425) (lf 123160135155916)) (node (node (lf 95118293049477) (lf 3211615) (lf 95118293049477) (lf 95118293049477)) (lf 56628003282983) (lf 140200686117039) (lf 7315677253)) (node (node (lf 47832447000599) (lf 131954281152576) (lf 47832447000599) (lf 47832447000599)) (lf 59927477723179) (lf 1646665) (lf 16040943787)) (node (lf 981886983952629915) (lf 106114751783081) (lf 132506252353737) (lf 141303419314385))) (node (node (node (lf 4630814725) (lf 3195163) (lf 4630814725) (lf 4630814725)) (lf 106113677893785) (lf 104466222637210) (lf 12913288357932669026334)) (node (node (lf 3288473609) (lf 3252619) (lf 3288473609) (lf 3288473609)) (lf 127005875364007) (lf 35738356260913) (lf 131407277777095)) (node (node (lf 963857191877664914) (lf 2080894) (lf 963857191877664914) (lf 963857191877664914)) (lf 8707709976289488486540) (lf 7969930299079227113608) (lf 131957301805228)) (node (lf 3394471143134332092428) (lf 8855301943827363070096) (lf 6174687252) (lf 8523833403))) (node (node (node (lf 40134925950981) (lf 3326251) (lf 40134925950981) (lf 40134925950981)) (lf 2885984291) (lf 12685107357) (lf 53332555735073)) (node (node (lf 7674638256168252833928) (lf 100066832859176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92919941079177) (lf 141300197744825) (lf 62129454243913)) (node (lf 119307280507017) (lf 12819243183) (lf 7315529805) (lf 140203907735787)) (node (lf 1302559) (lf 30239992635415) (lf 118761685827734) (lf 140203773386943))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (lf 2751766533) (lf 34638576148511) (lf 123709890896033)) (node (node (lf 1946329093) (lf 105565330604086) (lf 1946329093) (lf 1946329093)) (lf 10994736881380318609451) (lf 598085) (lf 132506789404841)) (node (lf 50031738724379) (lf 35737416605737) (lf 1712209) (lf 508967238281003056)) (node (lf 12819095707) (lf 35737953558553) (lf 4501428942933745877018) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (lf 53328528744465) (lf 1531963) (lf 1826911)) (node (node (lf 918828892453707908) (lf 3342687) (lf 918828892453707908) (lf 918828892453707908)) (lf 10846928735012546469922) (lf 140200551866551) (lf 59380608024612)) (node (node (lf 10256777031044749778962) (lf 126457259802696) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 59927477723173) (lf 57729796874249) (lf 62129722712109)) (node (lf 18143888236557) (lf 97318390276241) (lf 1008921229187940496) (lf 9445818464107209818288))) (node (node (node (lf 11074084997) (lf 3178785) (lf 11074084997) (lf 11074084997)) (lf 123708011454621) (lf 35738222026797) (lf 140202833862871)) (node (node (lf 5436219409) (lf 100065759117336) (lf 5436219409) (lf 5436219409)) (lf 1035927981531652258) (lf 2398355985748246003744) (lf 130857454854342)) (node (lf 18143619768341) (lf 3288719403) (lf 8560262142083443753096) (lf 62129856929839)) (node (lf 121506572230805) (lf 3959840803) (lf 1761367) (lf 69827243663455))) (node (node (node (lf 40134926082057) (lf 3326257) (lf 40134926082057) (lf 40134926082057)) (lf 6644129827) (lf 12684992669) (lf 53332622835744)) (node (node (lf 1812127763) (lf 126455112319016) (lf 1812127763) (lf 1812127763)) (lf 8560118009301034123428) (lf 141300197728433) (lf 57731273269289)) (node (lf 119309428007061) (lf 16040452267) (lf 7315628109) (lf 140203907735727)) (node (lf 2080595991) (lf 252231819058266134) (lf 123709622509721) (lf 1153061708313116862))) (node (node (node (lf 900812294652502148) (lf 3260747) (lf 900812294652502148) (lf 900812294652502148)) (lf 11342749859) (lf 69823216672815) (lf 9445746397716005191888)) (node (node (lf 10537312403) (lf 131953610063926) (lf 10537312403) (lf 10537312403)) (lf 129204361732267) (lf 565253) (lf 131957033582760)) (node (lf 10404368998033204142098) (lf 62126769446957) (lf 53331750395921) (lf 132507192107241)) (node (lf 14966841503) (lf 3825655833) (lf 122060556427418) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 3195157) (lf 1089541) (lf 1089541)) (lf 87046201075363972919820304) (lf 2287666513556575436826) (lf 69825498701911)) (node (node (lf 148437157003280) (lf 3309933) (lf 148437157003280) (lf 148437157003280)) (lf 100616656707747) (lf 140200551833759) (lf 1892455)) (node (node (lf 118207768879251) (lf 126458199326806) (lf 118207768879251) (lf 118207768879251)) (lf 3984766962290204639244) (lf 468418346611146760) (lf 62129722466349)) (node (lf 33537319477269) (lf 132503030833297) (lf 6107619411) (lf 1007699))) (node (node (node (lf 13221601413) (lf 3211559) (lf 13221601413) (lf 13221601413)) (lf 123708011454609) (lf 1423172670715281452) (lf 140202699579551)) (node (node (lf 11879456909) (lf 100066027552796) (lf 11879456909) (lf 11879456909)) (lf 26940786663433) (lf 292768064398032928) (lf 1071984270166769830)) (node (lf 144128933447761928) (lf 3154468903) (lf 181426532859980) (lf 69826438324327)) (node (lf 121506572181645) (lf 1515669) (lf 47834259308566) (lf 69827176546398))) (node (node (node (lf 84122371432581) (lf 3277117) (lf 84122371432581) (lf 84122371432581)) (lf 11476983971) (lf 35738356244511) (lf 141302345490653)) (node (node (lf 10403111059) (lf 105564659515436) (lf 10403111059) (lf 10403111059)) (lf 8560118009301034107016) (lf 9445602264933595545776) (lf 860233)) (node (lf 7969714099905612644488) (lf 8781505959783715651750) (lf 15906513101) (lf 1144046262788374702)) (node (lf 6375596055) (lf 855785096552431766) (lf 123159866687640) (lf 141304358772929))) (node (node (node (lf 42334217805837) (lf 3211601) (lf 42334217805837) (lf 42334217805837)) (lf 11342749829) (lf 96114251522628260181950494) (lf 9445746397715736690848)) (node (node (lf 10537312389) (lf 117660227125306) (lf 10537312389) (lf 10537312389)) (lf 102816082649251) (lf 56630687899719) (lf 7449976939)) (node (lf 102815008792731) (lf 62125695639569) (lf 62127843385361) (lf 141303419363561)) (node (lf 35736342749213) (lf 3825541145) (lf 6241869853) (lf 3326211)))) (node (node (node (node (lf 4630585349) (lf 3211543) (lf 4630585349) (lf 4630585349)) (lf 106113677910169) (lf 4501275802401721630746) (lf 52232909938719)) (node (node (lf 11678236816) (lf 3260783) (lf 11678236816) (lf 11678236816)) (lf 127005875314855) (lf 9371810785588751483038) (lf 495453140528414790)) (node (node (lf 100615985488019) (lf 1835104) (lf 100615985488019) (lf 100615985488019)) (lf 130304812884109) (lf 119310502109321) (lf 132507057627309)) (node (lf 2213753419977885646860) (lf 132504104607889) (lf 6241804309) (lf 679987))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (lf 8265006124671624741008) (lf 12953559227) (lf 1843297)) (node (node (lf 14026940553) (lf 117658213859356) (lf 14026940553) (lf 14026940553)) (lf 3837138962656239321096) (lf 106115691421857) (lf 860263)) (node (lf 252219172996677640) (lf 7449468967) (lf 15705260236) (lf 13503521126143666995246)) (node (lf 8117414157133615939732) (lf 103366442385556) (lf 122609976533143) (lf 572024230268092478))) (node (node (node (lf 110512261111941) (lf 3350935) (lf 110512261111941) (lf 110512261111941)) (lf 2751766563) (lf 69823350956087) (lf 123709890961617)) (node (node (lf 1946329107) (lf 131952938975276) (lf 1946329107) (lf 1946329107)) (lf 32438613270563) (lf 9445602263833815416992) (lf 7584161833)) (node (lf 7969822190145161560200) (lf 62125695688749) (lf 15906611405) (lf 62129856946225)) (node (lf 10805829783) (lf 855785096552431766) (lf 6376104027) (lf 141304291655872))) (node (node (node (lf 95117487743109) (lf 3342673) (lf 95117487743109) (lf 95117487743109)) (lf 25841275035683) (lf 140200686117051) (lf 811043)) (node (node (lf 30238247673875) (lf 109964048269376) (lf 30238247673875) (lf 30238247673875)) (lf 1053944579064422562) (lf 127008023060679) (lf 7181459499)) (node (lf 120409073885339) (lf 91882494649641645491191824) (lf 12396716473473078755344) (lf 141303419363505)) (node (lf 53330676293663) (lf 106115288719529) (lf 6241755165) (lf 3227913))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 286725) (lf 286725)) (lf 53328528777233) (lf 12416524441) (lf 123160135155868)) (node (node (lf 112710479093893) (lf 3244383) (lf 112710479093893) (lf 112710479093893)) (lf 56628540153895) (lf 140200686117023) (lf 6644342821)) (node (node (lf 47832446984211) (lf 1572928) (lf 47832446984211) (lf 47832446984211)) (lf 33538393350181) (lf 44535120453701) (lf 130857723322538)) (node (lf 981886983952621714) (lf 132503030849705) (lf 123709085524113) (lf 9445818464107210014928))) (node (node (node (lf 2508919334607006007301) (lf 3244315) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 123705863938201) (lf 855787295844155546) (lf 12913288357382577635358)) (node (node (lf 5435957257) (lf 3187075) (lf 5435957257) (lf 5435957257)) (lf 819750800968704162) (lf 35738356260897) (lf 131407277777063)) (node (lf 963870386419859607) (lf 8707709974640019669132) (lf 8560226109437932765320) (lf 1957999)) (node (lf 88521223397525) (lf 3959873587) (lf 5503483924) (lf 8255266875))) (node (node (node (lf 22541666230281) (lf 3178801) (lf 22541666230281) (lf 22541666230281)) (lf 2886000675) (lf 103916399599773) (lf 53332622934096)) (node (node (lf 1204243) (lf 105564391079976) (lf 1204243) (lf 1204243)) (lf 101716168335497) (lf 141300197744817) (lf 62129454243881)) (node (lf 119309428007063) (lf 16040468655) (lf 5436448781) (lf 132507192090799)) (node (lf 2214846487) (lf 34638307581975) (lf 999917878962077846) (lf 140754603065566))) (node (node (node (lf 756688309946753156) (lf 3162443) (lf 756688309946753156) (lf 756688309946753156)) (lf 3020201989) (lf 69823216705591) (lf 141302345474209)) (node (node (lf 10182728842672787832836) (lf 109963377180726) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 10994736881380318601250) (lf 4899512325) (lf 128108608430249)) (node (lf 50031738740763) (lf 26941055115281) (lf 53331750395977) (lf 4169459615997977296944)) (node (lf 14966579355) (lf 4362543159) (lf 14967087323) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1335429) (lf 1335429)) (lf 53330676293657) (lf 34638710399027) (lf 53332690034775)) (node (node (lf 253969) (lf 3178861) (lf 253969) (lf 253969)) (lf 10847144907794660253730) (lf 140200551866543) (lf 57181181870116)) (node (node (lf 10256777044239291965458) (lf 131954818023496) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 2213825486369090469900) (lf 468418346611163204) (lf 7315742765)) (node (lf 51129237069845) (lf 132503030833321) (lf 712787) (lf 9445818464106941382832))) (node (node (node (lf 13221568645) (lf 3277089) (lf 13221568645) (lf 13221568645)) (lf 106113677861009) (lf 35738222026781) (lf 123710025162911)) (node (node (lf 2951695242168969035784) (lf 105563317338136) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1384489) (lf 292768064666533936) (lf 130857454854310)) (node (lf 13745439023113) (lf 3288719399) (lf 745549) (lf 69826572574823)) (node (lf 121506572230797) (lf 3959840787) (lf 52232641372183) (lf 69827243663423))) (node (node (node (lf 9740061028098951421956) (lf 3178813) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 3615787041520735256611) (lf 1564735) (lf 53332488618016)) (node (node (lf 3422740499) (lf 131952670539816) (lf 3422740499) (lf 3422740499)) (lf 8560081976655523119240) (lf 141300197695665) (lf 925801)) (node (lf 119309428072601) (lf 12819226791) (lf 3984911095072614285324) (lf 140203773485287)) (node (lf 4228112411) (lf 279253966913847318) (lf 119311441666201) (lf 140203706269886))) (node (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (lf 11611185315) (lf 69823216672799) (lf 8302034753247350751392)) (node (node (lf 86321931657349) (lf 1490998) (lf 86321931657349) (lf 86321931657349)) (lf 102815948431523) (lf 13691846853) (lf 128108541313192)) (node (lf 10404369013426501156891) (lf 62125695672337) (lf 62127843418129) (lf 141303419363565)) (node (lf 8191210140627843104918) (lf 35737953443865) (lf 1810525) (lf 3260675)))) (node (node (node (node (lf 872488965) (lf 3227925) (lf 872488965) (lf 872488965)) (lf 88521357631641) (lf 4501284810151336230954) (lf 53332690001951)) (node (node (lf 1302673) (lf 3342701) (lf 1302673) (lf 1302673)) (lf 127004935774371) (lf 7084410014100092207262) (lf 61029808365639)) (node (node (lf 100615985504407) (lf 1753174) (lf 100615985504407) (lf 100615985504407)) (lf 130303739125901) (lf 119310502125765) (lf 7315497005)) (node (lf 51129505521685) (lf 106114751733905) (lf 5839151123) (lf 1007667))) (node (node (node (lf 13221666949) (lf 3227943) (lf 13221666949) (lf 13221666949)) (lf 8264866511433774596240) (lf 1423172670715281436) (lf 1008928926708973726)) (node (node (lf 14026940557) (lf 102265050841116) (lf 14026940557) (lf 14026940557)) (lf 26940786647049) (lf 292766964886405152) (lf 130857387475110)) (node (lf 252219172996694036) (lf 4228243499) (lf 1794253) (lf 61030076833839)) (node (lf 121508719730837) (lf 12684927125) (lf 51682885550102) (lf 69827176546366))) (node (node (node (lf 92918464454789) (lf 3326269) (lf 92918464454789) (lf 92918464454789)) (lf 93469629776035) (lf 69823350956091) (lf 123710025212065)) (node (node (lf 84672462880915) (lf 109962706092076) (lf 84672462880915) (lf 84672462880915)) (lf 1400875) (lf 9445602264933595545760) (lf 860201)) (node (lf 7969822190145161576596) (lf 1450033) (lf 14832738501) (lf 1144045712696983726)) (node (lf 6375858207) (lf 104465954168998) (lf 119311374549144) (lf 141303419248833))) (node (node (node (lf 9887797112474236461060) (lf 3244369) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11611185285) (lf 106115691405495) (lf 9445746396616225063072)) (node (node (lf 702645114753925252) (lf 123157785346106) (lf 702645114753925252) (lf 702645114753925252)) (lf 129205167055019) (lf 179226167279687) (lf 7315742763)) (node (lf 120407194837147) (lf 62126769446929) (lf 62128917192721) (lf 132507192074449)) (node (lf 53328528793629) (lf 12953526455) (lf 6510321741) (lf 3350935)))) (node (node (node (node (lf 4630618117) (lf 3227927) (lf 4630618117) (lf 4630618117)) (lf 123705863954585) (lf 4501284809600976371738) (lf 69825364451359)) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (lf 100617059360931) (lf 9371810785588483047582) (lf 495453140528414758)) (node (node (lf 118209782145171) (lf 131956831289446) (lf 118209782145171) (lf 118209782145171)) (lf 6936768500368374268044) (lf 128107668971721) (lf 131957302051020)) (node (lf 3394345040695296950284) (lf 8855301943827497320616) (lf 5570600981) (lf 67076786634802))) (node (node (node (lf 22541129293829) (lf 3195179) (lf 22541129293829) (lf 22541129293829)) (lf 8265006124671490523280) (lf 106115557187757) (lf 53332690051153)) (node (node (lf 11879587985) (lf 123155772080156) (lf 11879587985) (lf 11879587985)) (lf 3837174991453258285064) (lf 141300197744829) (lf 7047274569)) (node (lf 84122774184073) (lf 7449600047) (lf 1679437) (lf 13503584177088541573166)) (node (lf 8117414157133615939724) (lf 1499191) (lf 122060287959238) (lf 141304358887647))) (node (node (node (lf 92919001391241) (lf 3211591) (lf 92919001391241) (lf 92919001391241)) (lf 3020202019) (lf 69823350956079) (lf 141302345474265)) (node (node (lf 15944596496389) (lf 1409068) (lf 15944596496389) (lf 15944596496389)) (lf 58827831877675) (lf 1613893) (lf 62129453998121)) (node (lf 1269787) (lf 35737416622121) (lf 14832738445) (lf 62129856716849)) (node (lf 12819112095) (lf 104465886920854) (lf 6241869851) (lf 1157564758318907584))) (node (node (node (lf 95118293082253) (lf 3178845) (lf 95118293082253) (lf 95118293082253)) (lf 30239321546787) (lf 106115691372719) (lf 7181492323)) (node (node (lf 47830433718291) (lf 117660629778496) (lf 47830433718291) (lf 47830433718291)) (lf 1417261) (lf 14362935495) (lf 4501501009324950700074)) (node (lf 102815008776339) (lf 97318524526761) (lf 132506252353741) (lf 132507191877809)) (node (lf 18143888220177) (lf 106115288719513) (lf 12839366271999406604316) (lf 3293449))))) (node (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (lf 53330676293661) (lf 106115288604825) (lf 121510666272924)) (node (node (lf 112711552966797) (lf 3277151) (lf 112711552966797) (lf 112711552966797)) (lf 56628540137507) (lf 105015911309487) (lf 7315431461)) (node (node (lf 47832447049751) (lf 117661166649416) (lf 47832447049751) (lf 47832447049751)) (lf 59926672416805) (lf 44535120453641) (lf 1941613)) (node (lf 1286173) (lf 132504104607919) (lf 132505178546321) (lf 9445818464107210014896))) (node (node (node (lf 9463472261) (lf 3277083) (lf 9463472261) (lf 9463472261)) (lf 106113677893777) (lf 103366643761306) (lf 123710025195735)) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (lf 1035923583082487970) (lf 35738356162593) (lf 128108608413863)) (node (lf 963870386419851410) (lf 8707709976289488437388) (lf 8560262138234951729288) (lf 62129856929895)) (node (lf 88521223397517) (lf 3691405347) (lf 50583038361620) (lf 8255135803))) (node (node (node (lf 40133852274697) (lf 3260721) (lf 40133852274697) (lf 40133852274697)) (lf 3422871587) (lf 12953559213) (lf 436900847076114464)) (node (node (lf 1543675923) (lf 109962437656616) (lf 1543675923) (lf 1543675923)) (lf 97318121808009) (lf 141300197744801) (lf 7047274569)) (node (lf 88520954912905) (lf 11745452199) (lf 6241755205) (lf 140203907735783)) (node (lf 4228128799) (lf 279253966913945638) (lf 122060220711062) (lf 140754603065534))) (node (node (node (lf 900803498022609028) (lf 3195211) (lf 900803498022609028) (lf 900803498022609028)) (lf 10773096719422698307588) (lf 69823216705583) (lf 141302345441489)) (node (node (lf 86321931657363) (lf 117659958689846) (lf 86321931657363) (lf 86321931657363)) (lf 96218878664867) (lf 4899512325) (lf 132506789159081)) (node (lf 50031738707987) (lf 62125695672361) (lf 62127843418185) (lf 508967238012370992)) (node (lf 12819095703) (lf 31339772715033) (lf 14832853147) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (lf 53330676293649) (lf 67624193466427) (lf 69825498701915)) (node (node (lf 385041) (lf 3195245) (lf 385041) (lf 385041)) (lf 10847144912193109418018) (lf 140200551866527) (lf 59380205125668)) (node (node (lf 87421443301523) (lf 1638472) (lf 87421443301523) (lf 87421443301523)) (lf 3984712917445207425036) (lf 468414498119122952) (lf 7584194637)) (node (lf 51131384569883) (lf 106114751766673) (lf 745555) (lf 9445818463007429755056))) (node (node (node (lf 10000375941) (lf 3326241) (lf 10000375941) (lf 10000375941)) (lf 123705863905425) (lf 33539064438813) (lf 140202833862815)) (node (node (lf 9731940489) (lf 1245208) (lf 9731940489) (lf 9731940489)) (lf 26940786663461) (lf 292768064666533920) (lf 1071984270166769830)) (node (lf 18143619768329) (lf 4228259887) (lf 876621) (lf 62129856897071)) (node (lf 121508719730843) (lf 1548473) (lf 51682885648454) (lf 69827243532351))) (node (node (node (lf 9740205143287027277828) (lf 3195197) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 11208532131) (lf 35738356244535) (lf 123710025212121)) (node (node (lf 3025491222364862709779) (lf 1376296) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8560118005452542083208) (lf 141300197695649) (lf 7584161865)) (node (lf 119309428007049) (lf 16040452263) (lf 14027432133) (lf 140203773452463)) (node (lf 6375596059) (lf 279253416822489110) (lf 123709622395033) (lf 141304358904033))) (node (node (node (lf 24740957921293) (lf 3342667) (lf 24740957921293) (lf 24740957921293)) (lf 11611218085) (lf 96111964126363120197550110) (lf 9445746397716005191840)) (node (node (lf 10537345173) (lf 105565599039546) (lf 10537345173) (lf 10537345173)) (lf 129204227498147) (lf 13691822212) (lf 131957033337000)) (node (lf 10404369013426501148690) (lf 35737416572945) (lf 62128917192777) (lf 132507192107217)) (node (lf 1318945) (lf 4362543145) (lf 6510321755) (lf 3285391)))) (node (node (node (node (lf 1409359877) (lf 3277077) (lf 1409359877) (lf 1409359877)) (lf 106113677910173) (lf 4501284810151336230938) (lf 69825498701855)) (node (node (lf 1433745) (lf 3211631) (lf 1433745) (lf 1433745)) (lf 100617059377319) (lf 9371810785588751548590) (lf 61029808365607)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 130304007577765) (lf 128107668906183) (lf 13429734148749316948012)) (node (lf 51131384602653) (lf 132504104607913) (lf 6107586579) (lf 811091))) (node (node (node (lf 13221798021) (lf 3309863) (lf 13221798021) (lf 13221798021)) (lf 8265006124671624773784) (lf 1423171021246398492) (lf 1144037465621479582)) (node (node (lf 10805715081) (lf 105563585773596) (lf 10805715081) (lf 10805715081)) (lf 2066251531580122365960) (lf 106115691421881) (lf 1908841)) (node (lf 252215324504653832) (lf 7449468971) (lf 1925325) (lf 69826438324271)) (node (lf 121508719730829) (lf 1548453) (lf 122610110881991) (lf 69827176415294))) (node (node (node (lf 110510650499205) (lf 3211583) (lf 110510650499205) (lf 110510650499205)) (lf 1351717) (lf 35738356211759) (lf 123710025179345)) (node (node (lf 1220629) (lf 117659287601196) (lf 1220629) (lf 1220629)) (lf 32438747504683) (lf 9445602264933595480224) (lf 7047028777)) (node (lf 7969822186296669536392) (lf 26941189365801) (lf 15906480325) (lf 1974385)) (node (lf 3468267126628559306774) (lf 104465954168982) (lf 123159866572952) (lf 141304291786976))) (node (node (node (lf 9887797121270329483268) (lf 3260753) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 774711505958748292) (lf 106115691405487) (lf 843875)) (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (lf 129205167022243) (lf 179227241021511) (lf 7449960547)) (node (lf 102814874558611) (lf 91880723694654925561987088) (lf 12396644407632368042000) (lf 132507192074417)) (node (lf 35736342749209) (lf 12416639145) (lf 6510321693) (lf 3178761)))) (node (node (node (node (lf 2483200005) (lf 3277079) (lf 2483200005) (lf 2483200005)) (lf 123708011454623) (lf 105015911211163) (lf 69825364418591)) (node (node (lf 1140957193) (lf 3309935) (lf 1140957193) (lf 1140957193)) (lf 127005338427555) (lf 9371806279240076607646) (lf 468430992672604198)) (node (node (lf 118209782210711) (lf 1884262) (lf 118209782210711) (lf 118209782210711)) (lf 8707709976289488486564) (lf 128107668906121) (lf 131957302050988)) (node (lf 3394471143134332141588) (lf 8855234388183685070992) (lf 6241689621) (lf 8523833451))) (node (node (node (lf 22541666164741) (lf 3244331) (lf 22541666164741) (lf 22541666164741)) (lf 1335331) (lf 106115557187741) (lf 53332690051105)) (node (node (lf 14027071633) (lf 1277980) (lf 14027071633) (lf 14027071633)) (lf 3837174995301750325256) (lf 106115691389105) (lf 7047274537)) (node (lf 88520954929289) (lf 4058562945784431853606) (lf 5436448837) (lf 13503584176538450182190)) (node (lf 8117414155484147122316) (lf 34638441930775) (lf 999917878962077846) (lf 141304358887615))) (node (node (node (lf 110511187435657) (lf 3227975) (lf 110511187435657) (lf 110511187435657)) (lf 24741763391493) (lf 69823350956063) (lf 123709890961569)) (node (node (lf 1946361877) (lf 139649520484396) (lf 1946361877) (lf 1946361877)) (lf 58827831861283) (lf 5167980613) (lf 7047028777)) (node (lf 32437673631771) (lf 62125695688745) (lf 15906480269) (lf 62129722499121)) (node (lf 14966595743) (lf 1515577) (lf 6376087579) (lf 141303352131776))) (node (node (node (lf 112710479126669) (lf 3277149) (lf 112710479126669) (lf 112710479126669)) (lf 56627600613411) (lf 106115691372703) (lf 6913024035)) (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (lf 33538393350187) (lf 15436677319) (lf 16040960235)) (node (lf 120409073868947) (lf 106114751783085) (lf 123709085556881) (lf 141303419347177)) (node (lf 35736342732825) (lf 101717107875993) (lf 123709890977949) (lf 3326217))))) (node (node (node (node (node (lf 141839281831940) (lf 3211535) (lf 141839281831940) (lf 141839281831940)) (lf 35736342700049) (lf 864792845495894168) (lf 123160135041180)) (node (node (lf 918828891648401540) (lf 3318163) (lf 918828891648401540) (lf 918828891648401540)) (lf 56628540203047) (lf 105015911309471) (lf 59380608024644)) (node (node (lf 10256632915856673923090) (lf 123158724870216) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 59927477755949) (lf 44535120437257) (lf 7584194667)) (node (lf 18143888236565) (lf 106114751766697) (lf 132506252353681) (lf 8892402629997261095088))) (node (node (node (lf 10000343173) (lf 3326235) (lf 10000343173) (lf 10000343173)) (lf 123705863938193) (lf 1548349) (lf 140202833862875)) (node (node (lf 5436088337) (lf 92369177608216) (lf 5436088337) (lf 5436088337)) (lf 1035927981531660455) (lf 35738221944865) (lf 131407143297191)) (node (lf 1253401) (lf 1433647) (lf 8560262142083443769480) (lf 69826572574827)) (node (lf 86322065875085) (lf 3691405331) (lf 6174572564) (lf 2089087))) (node (node (node (lf 40134926016521) (lf 3309873) (lf 40134926016521) (lf 40134926016521)) (lf 6644097059) (lf 12953559197) (lf 53332622934048)) (node (node (lf 1812111379) (lf 117659019165736) (lf 1812111379) (lf 1812111379)) (lf 6789194545579406164104) (lf 106115557105825) (lf 7047274537)) (node (lf 119307280490633) (lf 12819226795) (lf 7315497029) (lf 132507192058031)) (node (lf 6375612447) (lf 279253966913945622) (lf 123709622509769) (lf 140754602934462))) (node (node (node (lf 900812294115631236) (lf 3244363) (lf 900812294115631236) (lf 900812294115631236)) (lf 95119098552483) (lf 69823216705567) (lf 141302345441441)) (node (node (lf 10268876947) (lf 126456051843126) (lf 10268876947) (lf 10268876947)) (lf 102816082665643) (lf 630853) (lf 131957033582792)) (node (lf 10404224882845128286226) (lf 35737416605713) (lf 62128917192781) (lf 508966138500743216)) (node (lf 14966579351) (lf 3825655849) (lf 14967070875) (lf 3227907)))) (node (node (node (node (lf 10872832132) (lf 3326223) (lf 10872832132) (lf 10872832132)) (lf 87046200935750735069642768) (lf 67624059232299) (lf 53332690034719)) (node (node (lf 385055) (lf 3244397) (lf 385055) (lf 385055)) (lf 96218610196643) (lf 140200551833775) (lf 59380607778852)) (node (node (lf 100615582834835) (lf 123159664394326) (lf 100615582834835) (lf 100615582834835)) (lf 3984766960640735870988) (lf 468418346611163144) (lf 7584194605)) (node (lf 18143888187405) (lf 132504104607917) (lf 679955) (lf 1007715))) (node (node (node (lf 11074117765) (lf 3178789) (lf 11074117765) (lf 11074117765)) (lf 123708011454617) (lf 35738221912093) (lf 140202699612375)) (node (node (lf 10805715085) (lf 94568469331996) (lf 10805715085) (lf 10805715085)) (lf 22542605918217) (lf 292768064666468384) (lf 127558852591782)) (node (lf 18143619751945) (lf 7449485359) (lf 876635) (lf 69826572574767)) (node (lf 121506840682637) (lf 1515685) (lf 51682885648406) (lf 69826438225983))) (node (node (node (lf 9740205152083120300036) (lf 3244349) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 11476967587) (lf 35738356244527) (lf 123710025212113)) (node (node (lf 10134659219) (lf 100067101294636) (lf 10134659219) (lf 10134659219)) (lf 8560118009301034123400) (lf 7121298999747529801888) (lf 7584161833)) (node (lf 6789122479188201341064) (lf 16040583343) (lf 14832771277) (lf 1080995317913796782)) (node (lf 4228112407) (lf 105015642742935) (lf 123159866687688) (lf 141304358904001))) (node (node (node (lf 24740957888517) (lf 3178833) (lf 24740957888517) (lf 24740957888517)) (lf 95119098552453) (lf 96114251527134608856825886) (lf 9445746397716005126304)) (node (node (lf 10268876933) (lf 109963645616186) (lf 10268876933) (lf 10268876933)) (lf 129205167038635) (lf 1630279) (lf 1925227)) (node (lf 87421711769747) (lf 62126769446953) (lf 53331750363153) (lf 132507192107185)) (node (lf 18144022470681) (lf 4362543129) (lf 53332555816989) (lf 3293443)))) (node (node (node (node (lf 2483101701) (lf 3326229) (lf 2483101701) (lf 2483101701)) (lf 123705863954589) (lf 4501284810151336165402) (lf 69825364451415)) (node (node (lf 1433759) (lf 3244399) (lf 1433759) (lf 1433759)) (lf 127005338443943) (lf 9371810785588751548574) (lf 61029808136231)) (node (node (lf 118209782161559) (lf 131956428636256) (lf 118209782161559) (lf 118209782161559)) (lf 130303739076749) (lf 119310502125705) (lf 132507057873069)) (node (lf 51131384569877) (lf 132503030800529) (lf 6241804357) (lf 811059))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8265006124671624773776) (lf 1423172670715166748) (lf 1144036915530088606)) (node (node (lf 11879456905) (lf 109961632350236) (lf 11879456905) (lf 11879456905)) (lf 3837174995301750325284) (lf 106115691421873) (lf 7584161895)) (node (lf 252219172996694024) (lf 4228243495) (lf 1925339) (lf 69826438291503)) (node (lf 6936696433977169445004) (lf 1351829) (lf 122610110881943) (lf 69826371108926))) (node (node (node (lf 92919001325701) (lf 3277119) (lf 92919001325701) (lf 92919001325701)) (lf 24741763391523) (lf 35738356211743) (lf 141302345490641)) (node (node (lf 1677893651) (lf 123156845821996) (lf 1677893651) (lf 1677893651)) (lf 58827026571307) (lf 9445602264933327044768) (lf 7584161865)) (node (lf 7969822190145161576584) (lf 35737416622125) (lf 13758931085) (lf 62129856946257)) (node (lf 10805829787) (lf 101167352037526) (lf 1794139) (lf 141304291786944))) (node (node (node (lf 86321394720901) (lf 3293521) (lf 86321394720901) (lf 86321394720901)) (lf 1368103) (lf 106115691405471) (lf 876643)) (node (node (lf 17044108140563) (lf 1523770) (lf 17044108140563) (lf 17044108140563)) (lf 1053937981860438178) (lf 179227241136199) (lf 7449960491)) (node (lf 120407060603027) (lf 91882494582086001678942224) (lf 12396716465226405969936) (lf 141303419363537)) (node (lf 53328528793625) (lf 12416639129) (lf 53332555702301) (lf 3211529)))) (node (node (node (node (lf 4630683653) (lf 3326231) (lf 4630683653) (lf 4630683653)) (lf 88521223381137) (lf 104466222637226) (lf 12913153249393756520478)) (node (node (lf 2214731785) (lf 3342703) (lf 2214731785) (lf 2214731785)) (lf 127005875298467) (lf 1581121) (lf 495453140528185382)) (node (node (lf 819742003801809042) (lf 1966192) (lf 819742003801809042) (lf 819742003801809042)) (lf 8707655931444491223180) (lf 8560262142083443769540) (lf 130307833036972)) (node (lf 3394471143134332141580) (lf 8855301943827497287824) (lf 6174687300) (lf 8523833435))) (node (node (node (lf 40133852209157) (lf 3309867) (lf 40133852209157) (lf 40133852209157)) (lf 2617548835) (lf 12685107373) (lf 53332689952801)) (node (node (lf 14027202705) (lf 94569274638376) (lf 14027202705) (lf 14027202705)) (lf 3837174995301750308872) (lf 106115691389089) (lf 7584161895)) (node (lf 119307817394327) (lf 11879702695) (lf 6241787981) (lf 132507192090855)) (node (lf 8117414157133615890572) (lf 34638307680279) (lf 122060287959190) (lf 141304358756543))) (node (node (node (lf 110512261177481) (lf 3260743) (lf 110512261177481) (lf 110512261177481)) (lf 3020234789) (lf 34638576148527) (lf 141302345474257)) (node (node (lf 1677893637) (lf 102266795671606) (lf 1677893637) (lf 1677893637)) (lf 10994736874783114616866) (lf 5167980613) (lf 132506789404873)) (node (lf 32437539397651) (lf 62126769446959) (lf 8707854109071898083468) (lf 508967238281003088)) (node (lf 10671579287) (lf 35737953558569) (lf 6107586587) (lf 3162371))) (node (node (node (lf 112711552868493) (lf 3162463) (lf 112711552868493) (lf 112711552868493)) (lf 30239724216359) (lf 140200686117047) (lf 7181459491)) (node (node (lf 47830836387863) (lf 126456722931776) (lf 47830836387863) (lf 47830836387863)) (lf 59926403964965) (lf 15436792007) (lf 15906726059)) (node (lf 981871590655615122) (lf 132503030849709) (lf 132505178579089) (lf 132507057660081)) (node (lf 53328528777241) (lf 12953526441) (lf 123709890863261) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p2272157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbac20f47e785da094a24bc169000e1f9c4114495892e025c24a48658a621ce443288a511292c4e2e685810cd52c4608e83d4961f15642ad8320961b045c2de4b0b80c20562584c443160f0bbc20f4b058a9e15643c4482d95d2167a3f9c5310fe620b2414c8290121140e32185030b59211644d884490532014451882896071584391876496031e542d045c389f2170a57fc03902a1215e42b80909017226c4054afd8b561a7257dc5590c012be62f2842095ef1c643c44af58dbe1d143c54af3830a1812578c7410e2e1e22577c40509b12bb64de809906fa1352575c4f90b752ba63ca859b0d152b9e08885be936f0f541e98113136d2b96087814e95c7112c39187b295c3079404c4adf8aa6153c28f49698e4625a256ec47d08f6026256dcadb0dba1b144644adb918a1b1c48449958726265256cc48f0922026256bc5830ce12b5608b815695a7016c0604ad18f22167a567c58b0b612b3629b8600959715b43b34ac980720aea303c0390569180e30385330c052b1e07a86090b7d2b1638082f69587099c175831a95830bac1294abf82ea06e255ec2970e8e1aaa55dc3971573017c1674ab7879e0b3a3efc8a30fbe001a55ac10102692ace03082ce956303e409a47f991421fe2557c7450d51267e1fc899e955b02d4013814500c92aae1ff83b890db21b42984aa984ee0f6a553c3d707aa0d2c4cd4aa5868a0f6a551c29507a52a8622583da953f097c15f4a9d86c212ca54dc44707712a6627085a2952f01842924a958cf619f44a04a938f221682548c0fd01f2251a547c4e114b52a3630485c4951709f434e4a89852225e2543c101078d2a16278869c95070e341be809895030dd449ec93d012129fe0ff864a94fb0da41f784b2900f201c0484a7b87de0da45364a7989e229de33a869894eb15dc539c09110de228c4024a718222034a537c29907a529b610284b294d704e409980430fc929a62c585a094cf03745224a6581ea26fa531c56d0c95298608d83d694bf10ac52f486790ce14c252fc1fd095929762c5859e94b719d43434a59822e170252bc4e10d9a1a3a52ac20b026528c60688a3094a717d45254a518d16293e3ca85a2949b13844c84a4b89c2169a524c11707a9291e22583d2948b07fc521c0490271290608b83fd07a928fe04281be827b04f41634a3d8dca1e3251dc29107a528e612e82be90d310a425547ed8a621fb44344a3784ee1a7251ac08506491f961d180f901fa001c3f187e5100e024413f845f078928ce1a2825105f128c60ef8182945f012409a4a2d8f1e1a22515c7650a161c8c27786b292cb086c4b24a29822e0f5a513c2830789289635e8a2385060ada431c5670ae614c4039886311461ffa510c473084111c6048847110af202c44d8856943f04542df4a1d8226026250dc3830131286627c86a8942f0e641c28098942b161404c434381760d0c04c47e18fc2218c2984a138e5618443db4a118cea1a22507c8a50fc528361b98a0b8ae61d9a504c4ff0dc613ea11dc4210bce1f2a11ac235012608ea503c0a1013e12c2502c6f10dea1a1a501c1e30bce18d2500c58b0b5d27fe28680a30a1527f633a869a93f71e8420949f98f261ed24fbc07b13e5274e1c389d293eb118c1e349f393c227c604c89ef82e2121c21049e185ce27824f6c34b059d26861ff89a093d71cac3af49e989f217124f3c28f04a52796432853093c710fc21049e1890a107a4efc42911ed27761f184b293b71be420d49d98916123404c49d784ee094a4eac6290f8d274e13382c693a30bac21249cf890e0f523f9c7f310d9268e23a89a2939b18443da41d783ae272e21084251367076c4d9437b86f602624e4c28f05e2094a4e3c48907a9271618583110de60b8a4e1c44b095d270621384b2937f112c1ea49bd8902120c04c49bb859e093416849b988e60f524dbc295013126d6175831c93670d1c04c49b184da0e2c16849af89220f524d6c2990599217e44d885e935713e42e049a98d4e1f2a4d3c29107ad269633a86b90d15268e23b809893430e1c13682d0933f0a544cc499d8682266e0ed8098933311ec1e8499787020a541674995870202624c9c42d11ed153629385250a9a13b24c8c58b0b45263e27c86ae931b17d42d3498b90322086452882093130e1c13683ff058d2346468838707162402468c8d1072a236241dc8a51075261e2c08526930b100420188c293070e543c5498188c61ed24bfc72d0e4a25f60488531100e25ee452886492f30f4c1eb81e5024125de07a80d292eb17d44b9c2050c8d25c61f584b092df077c068811e92db1844323496b83fa12ca4b4c6090f61259e14c86ae92cb08b404c49638122013c40288a30fe9258603d832492bf2184407c0910fe6203a4aec2510551256e26d85a292b300e40604957864a0c8412782f892ab082c25649538b0e19ba4a8c2050959253e1ff84d0929b19d44a5c25f0d112526004800d04e9251e00380910fc6229440347e9800e1f9e3f487e6928b03d41e3494389ce250600385310fce2284433493f8b0e0e5c3c5493d900a228c421493b844e085c04c493984d224de138800e926b1b8414c82ce91df23bc499c4e10b3d24c634d892f8f2e0f12496c1010b6124ae143872d0d3524a6082861308ae249e2d78799078d24962b385f70c95248e2f7860b0c8d) (ReplayFast.packedGroup 6 0xada624c57710e621c43f4886b188f0ea43d182dd0835311642987f105b210da4edc9db0f35310e43687f111370ea444d4c41889e12c25abc20b17a22014403880b0fde21bc442881d16ae30d462087a310d52d5e3cc858b0b1e042c2268b5698832f4461a886b0aee192433b86230f3603ec1d487e8987f0ce43b24c3d807a008415f4c3997a2201c61c87910f4630ee61a886a9873201c36c8c06986f159c2f98642986b16842a285a29867162c4c885a10a8a30c63f6887d0bf521ee6058805101621ec442861f0b1626442d085450bf51f6e2298c0f1822082c3ed8139185f00f45ac4c2d87e2010c09c80a7014a2dfc0468c110db20af43b282bf0e5608fc616879907460eac2d1828d00421f8c4184c2d847e1e843418c2b9062220460e828c984b1e844038c250fde2174405881d17a230a4085858b0c2216b43cd87b10d2613d2614c8070b1e168c3cd84e70cee21aa613c463144e2daa612c3a907561f8a611c1950b4130862c681610be2302c2f04c1f8b421e6c2fc867f10d51be62c7815f0b421e6c20c85f10bf21be44354c1d8f42118c54387b51837302c30f4c1986a60ada60bc1f508a212b260ac35b089e12aa609c8810c3d30463d08bff179a04ca607c36d040e12c2606c1f503a204ca605c58d0bb216823edc453093e1e843d3863904162ec452a87db09621d541ad880b103a042c1d5858f01921e6c33a8b6a9813301c06b80df17f61f8a603cbd117dd02ae10480aa980b16342f6860d0bc1300e1d482bf05760d941218437083130062c5858f141f283c08544978bba125a5e6c7a103a22f325ffc1c5038e1ed2108c8290421125e06484968157010c1b8857301552fee1d48bfa97fb1e8430a8bcc97f7096433c8ae90f352fe61b28b950e121c444354b958ece1d842b38b9497ef1e842328bf58e5e1eca5f7cbef0f320ea41d58bf38b4613a43f14bef8d062f4c5f78a508d07096413087e30b1e1e6c34185a297e32f4c3478bef89ce21aa5f6c7230d552fae13983b897d311342564be78e1a219a5f2c45317412f8e156868a97c311f450b4bdf8aee19225eec35306ca13645edc44511b52f66419828c97af1cac3d848778aea21dc41a4bd58c921d6c3db4bd38e0e19dc3444bd18b1a17b42d044c187ae13041ed4bcf8e4e1c1c3b04bcd88ce1ed25e5c4db0abd2f2615b82770d55297e2298a5e978f18242d74bc582be10625e1c277178303d41ed4bbf8b162ea25dec4ef0e461aa25ddc45b08ba1fba5dcc577176f1f844374bb58af22ece3f8887897631e8422989cc975f1bf43a74bad87a60f5c0f280cf02412eae2708510975303745d3c5f50b412e961a582a497471e844e64ba18f422e4a5cfc4db0d152e761b2870f15952e6e270868a973317b42f9886c972f15bc2b18b80972b1c9c4354b938e561eca5c8c7ef10ba13d25c7c283171b1af45c5c6750d392e2636a8b8789c229425c2c0dd11792e0e048880b107e209416f816908352e06306861512f92dfe0218b7d841204e25bdc0490db60afa5bcc3e5027204cc0218a9096ef0b6433e824a96eb00f415d4b738b1e03e40664b718b1e16825b7c5dd02d12db63878a56904f17740b4861f104e22225b5c7a10f66106c19a86f716d302445b3c89d0e712d96271851096c7159c4be4b618daa2c825afc4ef0b792d7637b8007107e0b7a5adc1bf037603a40c1498b819205a44c5810890d30d844344b5988c60e8c1f289f516af2d441e24b5581c201bc271804104ba008a5a9c7b30e461aca5a8c27f16a12d1622f8b4496a309ec5484b4f86ca1d9a5a6c27b04ae0aea5a5c95f09ed2d261b48766968f1c14344439d81260e725a2c3a3168709fc1e24b4183be03440924b3f888601ec18d42c382a20b0c0a94b3d8886258259dc80f11112ce63a58702966f0e1c20284ce966b2c1c29c49f38cda19ac2c087d693cb01742c280c0910f221c21048a58912107a451c0530181226621d837d071a2262450c6770f35226e33c879a9133268c04c8171084522362f28424910f05f40074859888627ca3f8c8590fe1214e42c885290932164424484190b2210241bc859106d209e42c8826903f216440f481790b2205a3fec8590ff914c644385308123221c0484007910e001a43bc88710ed1fee44387fa8fd7226c3f5487f9136226243ac89b10e920ce45088329037228440d48139142204a42ec8a110b921ae45289e48fc722943f1484d914a223241cc8a510992046452881090032294400480591462012406c8a310712026451887e8a6321ac2984091901a0242402c80501211fbe4048090800f1fbc00347eb8fd6001a3f8c7f1000d29ae1f38a6a8fcb0fa43f249b787fa26da53dc42f14f527de22189f6945f0fc4517494d8d7a253255dc6e51575284635c8a1093eb0e8c4fa499787f2265a55ec6e115792cce24487ca92bb0d144ae4ac586922b12598c9bd0fa218b4581c7c9160619ba597c47f0f9e135a596c72b13f92cae3e886290cd92ca62c581010b5d2a5e27c8a969017202c0484b278212283e0038a0f1031215e39187ca88db215c2364b258c3e25ee298897b11011f8e3f180069647014c1634b2189c2143258fc28305752c76176831c963718243e5499d8176267258cc11b07a926a64d483da962f18243da4b158c5a19bc3bd87c886ff0e441bf80989047)) (q (ReplayFast.packedGroup 6 0x2a842034c6f81be035c06a8c9f1882240c3e789210f422d6423288eb0f660fcc19c8c6f077131061058c40993f203c3f787e90cf209645fd868b0f461e94273886c98670a3415e4c09923e0fc460489190fa61f344818921193231d43d084530f6a1ecc605887b06721cd461982b718d6187c3cc86831101302648f83f117a22dfc60489030f9e24843d08c9d08ca1ecc5d187230e6e0ce4489891d057a012448686df143132763d0880f0fde201c64e826118a932763d08a5109ce21b433b86890e161bc446d87b3071e32b262ac259194a1a0a604cb7f04161f6c52a84b1148604e42278c03807a2d5a0aec8ad07e223dc0ae88db06ca300c387825f0ec22dec15b868914221c8c48682770f2a247435984ef09f2244c07f85b098070fc434047e587460fc43f787e504fe0f22340c3650e1e097c3b08b7b056e0afc344868f0672010c3c784e7100e3024651427987e210a41b284b3040e305462b8c610122227413c45e197860af22b5c71118a909e61b2870f04be1d845088bd30e79057645683f111ee0bec13c890302ba023c2b589210f42119c6088bfb0f6a1ecc06e80d701be1fa40e68727107a213c16f8437082d15ae0e08a830fa22fc448c81f70266035406e88bd037e01ec4de84cf07e632720aec90305f61d5447b815d12421f543d08bf70c7215ac1a98371195a329c3f787b5193e302a2b5c3f117ee1e844818bcf0ad632bc06a80dd01ae037c5fd88bd0fd206e441e884f0fde056c16f84370086105c15f8cad04aa132c1dc415d92060fc447b87d1123205741ae8371100a1fbc403884b1872035406e80d701be22f43f481b90cf209640ad819b0d121e942f6875d180604bc325415d8fa2246447b815d14d6175c3d2858d0bda2f4429c8ba90b3e035445e81b9037e056c518807b0bc226f4304860b0f96244c391874b0b8a1d8448e84ef0d021a62657c58d07e22fdc3d08c2d184221ec64485a301221ec43da86850d0220d43958463056e1e6c1d4828c995b112c23184cf19570fcc4754ca78fde201c5f78c9f81ae037c5fd87e8993b23ac1d18c3f88c20f1a5f8c0f501fa30fc475419b97a62fc4386886a82bb14ec29982fb0eaa0fc447b86390faa1e9c64e819b14d61c142ae808f011607040fb8cab01ee098412c87e9100601d45ad815d117932762c68bd11752035451f88bc8ad70fc45e78c9d07e22f3c5fb826104b232a43b3856b1912037464f456b985a15ac06b8940993f1fbc2fd80d70fd1066e3aa83f10c721f54535808f038207dc54180f7193e09546538325117a01ac0aec0dd0bea05740cd4c9f8f4e0fc45e982b7057e09dc01e8cab0e1a21b43f8827b193d03de06b80f7026532ae5e9876114222fc444a873c994f0704541808b011e0fc412a826104b20c9403d89bd099e0fcc47583a308c2326e54883c694d70fc45358bd3056e0afc13b804319361c34435880704fe327e47583f308fe0f4a535c26104b232a43b3857307e21d843b385670e52163c06b85a10c8229ac09988eb01ea30fe1f987bf88fe0f5213cc8ad11ee0fc41b78c99117a1d5424f87dd0c721f5c62b8c9f0f7e1bbc2978bd30a7209e4042862d16b51efe3aa849f0fae1e9c3ee863911ee22b462b836f07e21efc5bd82b7057e010c5e0cc3f1553163406647bf915a0fc447b8c570eaa127c3ee87d706de326464f88bd0f4e18e412a826104b21efc2c68aa90d0a168c06a80d7077206fc0dc87e9080e01ec5188ad907b609dc15e8043025e31043f74aa98f4a315c1b783f10ec21d9c0b282bd04ee329c60782070896113409b8bc111d505963d2852b0092010c2ba887310de1fa440283ab02ca113c19a841a8f7f1d5424f87dd0c721f5c1b783f104f218243df8629122630cc5008b2901ea04ac4758aa90579327e31c836f0bae189c64f827984c2096413c8ca98e1a1c1c342886d0fe2163c06b85a284f30dbc3b087230f96112c60784b10bf6035c09787e9057a0ce43f740cd8f4a14bc295836f07e22dec15b82bf007a010c65387650aea21cc4378805089e09e42588c630fd204b41d581650199329e19c80910fde227439e869504fa1e6c652c3ab0fd1328e3b08767067232865398574993f2f4c64ecb7b056e0afc0218c3f99361c344358871100e15d461f4c9b8ec22fc419c88068bf71d843b38c530bf62dc43944c99885625aa64bc07b137932561b182be992715ec3374c91808607ec09c4c8f8f4211941aa87b306720ada646c5810cdd322e02182be98771ed43d98c0b0c3e1c9c2c58c3a9913203c43c88070f421d9c3b08c530aea1c9c521886b18420842643c0f507a932161f8836f1907082c2594c8188d611a44034c7f84f60e941e4812b057931f612c868898f707dc63cc1cf026531de2258aa898eb010c639c207027131c6101864a98df095415b4b958ece2e542b9880692a310ac4a84c6d8756163c3cd85a1186a1bd431e886b09620db41ad880698d7302c2d08c69986a30c2633c2b7002e0af2632c42b14d91ca63f187e9100e1ca44334c63857e04bc2584c6188a621a262fc32f0f6531762f6864698b719f434e4c598aee192a62bc3f108a207d46274c558ece314e29f853d0b4d21f644e873c8bf717ec43e880b0e521fb2628c5750ecd313e1b784b0989b0d7419b833b056e1a143b04c4b86ba1d943b383390d0a) (ReplayFast.packedGroup 6 0x1f942238445117a236c61083650ad62fe4435870919111f965fb8c2d1016221440387a112061f9461d844b08c6297a3f2cbf7185a201c3d08c068157247c48188ad07e2248441e80d501ba22f422381bf0fb223ac1d187e501562fc461f47e586a60d9426a8c9711b502ae06e88bd088e1f6447580d5037e01ac06f80d7123e0fc463f87e90fca02ac4ed8918907b22b4481892107e220f43ed8aa197e21f6409988eb038a29ae1d183c6907b247c456883d06ca236c1b8835d06a6240c49083f117ba111461c83f309aa2464475844b07460f1454383c70562244c5a88b2b0c52171c337890d0ac22d9241ec8ad123e24841f8883d1232247c48189db11591f6623f87d894bf32ac26949db8d02236c22289db01360e3426a844b08fe23ac1d183c7078a14ac5a849db96622bb241ecbd1124229ac48147d987e6134a0b2c3f309ad033645683f102ba23dc066816501aa037445e8a5f011e022c0e0845103ea302443484ad11b6109c0df807b01321f6449087a117fa1ed448c860916051f6646d80dd117a03540df80850372056c1a98755107a24643ec866f15e2189c29c483d81be035c41e878f0f221e8c3d289db0fd2096434584e7176e316252fc8ad01be035c1f88a5f12421e8422987b50c1232dc45684b104162c0c48c4a5f915a037c06b83f1196e22b452f891915422c0e3ec866e9553081c3f74aa18c1218a44898a01165203d4095812911d60af463b84b094bf22b406f80d704163104258844b089a23ac64f80430bc3178409b416582ba033445683f111ee31d40b28c0d03ea3024608813302720d4c49080ff05660ac448983f1148629442738a5f0c9224643ec86290cdd297e48687550ac215dc57a8873123a217433a827989e61a720b2c15d019a22b41f888f702ca1e8422987b50f66182413c835b0672310415e8919009217ee3378581121909e63d084530f6a302c3d983f114be31d4405887b103a082c52a8bb118da04e4617810a82cb22b40ae80cd11ee0fc43aa81651232248463a87d90cde18a4489899109d209e4193835b089e305464c8869084e22f42fd88da8fb315842c0890d00922eaa2fdc62d0c4e026403d8b5a84f3203c3f7880710c22ce462a8b89121a160433786090c52244c2c585ad140203ec27a87e90cea0ea43cd416598ea082c52a8a43027200f45ab835b1881033645683f111ee247c1b78c99117a09e445688f707e2247c1b78c99117a315c06680d501ae037c0dc81bf00d61a0446d807b02ca24642fd892117ee114c6078c9e8bf722b406f80d701aa0dbc2fd8099064e327c0218207057e0af409b825504ee03d455083b88bf718b40f08b0282cb037c06b836f0156310464f40cd915a23dc1f8891f06de326462b8c75019a1e845fb84530fb23272066c8ad11ee247c3ec836f07e203340b2852b807a098415f416586de315c1f88165009228bc5bd84e1057a09642d1827f180105961f88c7506de326462b816517a62f0415b416586de09642fd852b0b1a168c62586850ec2328c0b282bc8bf732a42fd40cd8fb20fc463a8c57101e2ce46538aa90b1a09840664b398f221e8c3d28c3510d92aa61f88c7518ae201c3f787d9194e315455447d987e231d41b78c57041632146208bd1189e201c2068bee82bb1b4c45683f111ee057421387d90fb6305c48147db888e22f406e81ef182204cc5f889208fb30fc43ec891f0fb6240c3e987cf088e111448c8921117a236c0ff80dd19222ea45338133027200f45ac8aa5984a300412b8c8e8fb71f6448f83f1084e2a941b088db08922e1448f83f10fb632ba552c4b30956082c22989f392321f3449047d987e21f6448184450d02236a3ecc3f106de326445e8279889209e446d440f857e08fc15e415d91ee057448f8c03081e240c3e987cf12322ff4490440f915a300c62480d501ba22f40dc81bf0382022c04783f1093e11440fa8c0910d212b446d808500f6020404c840f12421f643d08bcd0f6a04dc304861d0092244c48685c713e5103e46d815b01ba22f406f80d7123e1f3448c883d0f261e3c3c887a30f4a103c4ed87e9047a0964125800f0d1209f40bb85390e0a24741748b3893b721cc4338c590be6167a41ec8db06a6037c06b8bfb0fd220f443989db0f2e0e8c475848f18b21a2c343825505661c1409b831d01ea2a9262cc4e709c2167462c49db88360b7c379867713b6166c3434c498116247c1f88c1112421f343e78919120607dc5e88c7b14aa303407b8a43027207243238649007a14fc6244c0988a207d42584c03915a302460180d501ba035c06f88bd0372056c1a9891f196e240c3e789210f4232b45fd87b30fd20cbc41e884f0fde0d8c21b84170dee0b7a65bc36d06b6327a65ac68b05ba32ce27387149807247c6018cae99630d8446d4caf87e224643e987cd1206248463a835b0f42297c2298c9d90f61ed2601c353123e0fc45e88b7f0fb6240c3e789210f4232746568c5e8fb72dfc1058a5506b61f6c5218c03027131be0ff81329813247c45683f11812035c06f8c6f12321f4c3e6890312421e842298c0f09621ecc64f812f06720af2637c0d5115a037445e81b902b6037c06b83f118de010c10482bf057a04dc12a825904be09dc07a83b90fd2213c5508903086e1f3c26084cb124223ac65687a107461052550c49f181e))) (q (q (ReplayFast.packedGroup 6 0x27c3244d25944e0a0c3cb869a935f044c4d74d2387161e12690c1f7026d347e44086209a3b09fc13d89469a370abc09a4cc987ca332268ccc57100d345e3cc85b09a2b04042788ace9a2704d4688c0d701be1f8a687c0d702692e161f28b85026d343662b83c89a17112c0f684ce9a1312ac2598cbd08aa08344be4d0786da08342594d0580720562681c6130c1625f2680c1d907a933fe2f585a099fb116c22e897c8e4f1cbc393897c99f709bc040832506361bfc17c4cf98f7a0d3c24c4cf784ee1a7a083c0c5020d33d635b872b14ed2cb635b8b2c94f31cac53c49c383da270a679c56d0c9133c62e085bb03ce033c08f4cef97261e3c34c4ced8eb62d8c3ce87b299d712c43db89cd03f2083439787270f3e25f45ca8b630a92190a674c3d308961eda673c8050ffe01ca672c159019e049266ac79d19a9338e430885d101e2eec39787b699c3162c2d64cdf93f20f1266ec45b06be12c25f3c70717cd336e15e803902ad3366065810699af1cac5c987b70f3a2e0266ac79f12f9326634580391931334e07a85bc99a300e41a982c6999f1e5434c4ccd8f3e1ec25b1c57316c5332e0808a870f3216ba664c799086d331e3878760998b18443214971841625c2661c39309b123be2c588ee998317d42b682050c9532fe4958a9095130fd45444cbd88ae07e42564cbb87920f143f581cf103a042265cc369095d32de2c5858f0d3a1f8c657c85b09e532961a28ca4995b329c411800e994f05d42104ca584a20bda50dc3971435327e3d088f68a0b14143b24c9989b614820e5c19d0342072c03a8801100d325e13b8a46991f13cc644c85d10cd257e34d86990502257c2794c858b0214a263fc03d01b604e263ec7930f6531de1fd8add07a60f541508a1c983f1c2c60f4c7387ee0f5a636c5910b26250230cc8670c321fba62cc0ff01f6251a62bc3a5074e1f8a62ac10107952bde1c8857f15ed22ce22388b2989711643da4c498c221ec25dec5ad177a1ec2622c38f088a1362620c6870f2a167a61dc3eb01ba07f452148b18fb222c261cc11b135530be1b7896a985b1d9c3b0897f8ae6159c4bf4c2b88c62e8a614c3a308c6289a28dc66f0a3619b2613c46108be1fba612c1611809307e33b894a983b101c1dc4c17838607443234c099076225439c4c078756300e2c7879a97f30ce419782b697eb070c09a4bf1865e21925f7c6770d0d2f861d180fd187d19fe33f879a97bb1d043e14bc1856e09dc1e94bb790ce19e43f44b8587860af25bdc86b19022fd44be4b6581fa04ca5abc35b08b612aa5aac29f0d552cc6274826114a12bb61d18aec96570ba43814b158746289a581c4630f652bb6231841a954b211c1bc4aa18a62224252fc2ed0e0528e639a87b293b70db410384b2937b07dc07e813692b71c9c3d948bb899e2c445414875888e11144574843917620f607487d981e2003a37cc1cf0392106a2b5c4630789119633c8c7c831303544ad4165815623320aeca0718e50336392869881571b4c0ae88ad11ee0334055856b12060fc40c48c1102c906263d087551206035406e80d701be22f422381b90d06056c47583a308c62d6420d8a270f6610540468c450dee227c39c41658f420fc43ec88eb07e61a0c2138447088a22f446d8c21107a246437c816506a6285c5888913132230f423281888df3112c56e87b50c12254a232c7a108ca323c16a87b304ae104c39a8799075630d44a0418987e232443f78189075232920c4c3f119221fbc40d880718421be43f4825705b2307c18584190b1606240858132907b0fc46488ba90bea07fc53381a1026601bc55247d98f421d541d1846313ea289c3da83c501f2182413d827f0fb2010c5bf8139123230ac05280a70cde1f8c61e85810fb7144448647d98746118c1e2827f04f61e843da8c0b13ea03e46138a91100e202c01e8821110a04e40b481ff18391a0e1f985fb89b22f84269456b920622b41f889210ad6022c0e087db142e2a843ec84d501be23ac22583a3086d15ae490890307e215ac06e80d701be22f422387d911d60e8c34189190bf6026c0218209137a04dc26a810106a6285c48982bd0c620a0c3e487df8e8a24722fdc3a3086e112c22f84d50fde0d4c63f87e88ad724843aa890307e215ac2238445117a236c64887df123217ec4758b451016203c4428b391842188459489131656171c4868049145e2d545a68a908d031a043f487e5807a28e22fdc47f07e605941ea8a1701ea079c51785fa8fbf32445e88ba90bea07fc533858b0c96191c62986230aee21d4442456b87e2240c3aa87d911d60e8c341891917a22dfc2b5835309aa112c1e283c706560ac407c8807100a203c09c882110862ce40ff837902d2105417e841a8d071a0c22589bd150e254c31489128d07135458a8a168ad7240c3ec88eb07e22f445bf856a8d03095c13d82b68ad70e8c295843708be1fbc403880f16721a0c15b827b18521fa221bc3c516a20f1a055c8ad07e2247c05587a1086e119c5e68bfd17fe1ed448c81370c121874024866d1226171c486443792060fc42b580d501ba037c45e84470372056c21b837117ba2d64655443781ba22f406f80d701aa2fdc3d089030d022f3c64f8bfb00861f7c00382bf109620fc12a843705be2a6c20c83f3074623aa2b5c3f117ee1e844818c2d100e) (ReplayFast.packedGroup 6 0x1d146954aeb8b8e2baa726c7cd123d25e614f89789c970dbc2594aaf8dbe2aba724cad90f8e1f143188e478e920262722c1cf026d390e13b8e4188960f42641c369190538fe32585d90c45060e0db81bf0bca060a71ec09b177538ee2fe8db69c7307b40994e3789de143271ac91d11b636e448f4e338c8e14fc3244e3181ea0f5a717c3691c5b10a4715c3e3089a12aa714c4db0a4531c62b98c709c4f0fa45434e2584ee03d41e84e238fe22182710c58b1265387e27885ac9c3b0dbc2554e1b9a3a0f22443c887084138661418b2c9c2f06dc01280669c2b08842674e138c222802592c79d0f3e15045924e119a2221ea611c1911845383e3c88bd69c1b11941464e0b81da2a6a704c6790495381e12882a29c0b03d42d94e0389e22c82700c10f07ad37fe22689509bfb08344074dfb85060f2a6ecc26f1bb137e6137802d064937de1368aaa9a1718444e68d0b0c8d37d617d871e9be713843474df18f160e3c38f4def818a0f226f6c86b06ae0d9c4034de5874e03e41e4456b874615aa694cd891b360262561c315001602640b88d2893af230c4e8c3e31181256613b82b6923704b415e48a580920af244cc0f502650c564e88315113236ec48f489988860bac48d89d6862b22641758443083e276448d848d1586112c4528de5030a1b2c1758903119a23ac1f6836f096207b42558959062a275e1358322862b0bac17d8409047a0c546f68261086a213c3f483a713ae0f126f6c9d7056d2566190831b0e0a09543b382bf0ac2256244cc44305d6246c44c8dec97b32f645dd489986a609ac44c844305d6246c1918705124237bc4668ac302e210926f7c6cb07da1d9c3b0872f0e5624741298277053e0af463388eb014611641e283cb0962315c0e188069133240c22182eb123622646f6c26b0635246e221891b104536f61498dbc95872b0c1bdc38906f537ae190831b0e0a0954344491b85d62744221808500f614e44d189d9084a078442c849b1aa20d3c18b87029197232c35e86cf1235232e46586b711912b3629a8acc93a3110c0bc89d09bd3037c5984b7181ae2dc26f3c7e310620a326f2c479083d218e431830c9bc7323c34c45518f1615443c24de1868e0c6a6efc2f5084937763688ddb89c2353a6ecc0810649375e3da833b0f6137561048dd3808604da6e8c0911139373e23a82f3083d37362ff85389b9705e42104ae18dfe107a1a0c4d909a60d0405b8ae0957f039c2208223157d3726405881d0215371e02481369b8b0fec1ea48299052083a6e1c26b1b8309cc0074dbf93f2289a6dec26715812a7e36a8a9e97db09dc5f64dbb8e321c5c29c4db985de1c5c39f87029b6f05e42f44d2f880a346e02d814e951f0fe4697472187d2315238ec0d7151d0e8638e85350e410e6e1cd8095074133ae3088cea996f0f9468d4c4d8f2a32da340c3e50d0110de1f28436973b1b3c62646db8db62e726dac3df162930863d28c2099f7002c67d4a89801a2a22656c4431959313e1f68c4e81570aac0554a798d6e29e2698c4911a0131d638c8d3093b70fac4ed4c2587d631d25bbc7a518492dce1d48b76951f0e9c5b946bb8d762a3a602c79f1809075e04981d69a6f1b7c69b4db382b606ac20d82d3064136c62e68c84819b16342c787f1019936be12882a4819b218443684f3019936b6361836f056d3466021803d1a3136ae173841e9b53178c31b4da7901e2e626d2c6750d762e6a6d1c0d502a935c6177842498df04046374b15889a2c526b0c09300b604940ab4ccf8eba3582617c3eb185d16e62dc85b70a41221e23a8425049e0bda0bec17d001a002429b88871ae21092360c6c109e2333c2d84da18726358a591c3931645367e23983d28a2b171428a85be931f1b8c4c74c8f8c22183464743598e1e0d643b04d9d95ba2c4404c4d9b852a12141e94d998726014c1684d9781ba294a6cac2930d55364e08d85c48adf15bc106864a9b23110c0ba81bc950b19d45424d8f8ade14426c6c4df09ca25026c5c611139a1e442d64b8b89e21aec5c54d8987ae07941e94d8783d217126c2ca030b89360e2fe85e89b0317c44be4d7f852a123c1e94d7d819e0f526bdc29907ad357e0688d5e99f30a6435583d307ae079467c496989f228644b485ba9af3116c39b87b29aef17d43234d75958a1f2a6b9c55509d933a63088b2d0e5609dc6744d71868e0bda6b7c47309a134be23f83d309ae0a546974d6d8cea1adc3444d6b88920ee26b4c6fd0ea5359e33a86b70d35359603082d09ac7017c1684d6196c61d6c37d4d5f83be04826aec6ab0a2a1aca6adc73f0d65356614f83d69aaf019c0ab4d5582a6009c0ab46a58d4a13f2015c02b09d9354e16480b70599145e28b84fa8d631b8c27c86b09aa30d1c1a58252963b1c5c58e4d1b9a360f226a7c5a31a9b1e543434d4b8f2e1a226a4c5ef0c1a191a6a3c277058d35162b68642976f19dc5db4d438e561a6a6a0c40507260e0456e809907b3044c1ec49ad87fa26b269fc3fd0226055a69ec15903b2055269dc32d0c96191c05481d30fdd34e6197832b0d350be6192831b0e2e0be2697c2251a5d34de39f8a189a6b0e541ff82c89a671cfc3554d31871628d2697c215013134a60dc81b70ab6021a50acaf51a522852696c0a101461d9a695c6290f9a1f0a694c7450f8607a43e24d278146)) (q (ReplayFast.packedGroup 6 0x243c2788acf01ea26fc0aa490980a20f441fe84fd14b22424489891d1da633a4485490987fa2a14484891112720b42542c0e7021e0552488c3fd14360e5c0898aa71a7d24261fe8a851222242430884e11402264407a8da2950b1ad448986111d822a1476bc975116d2a161fe8a8502263b5a542cc7304ee2a1276bca1b171609dc1638ecf84aa3692760c3fd01da3b3c7604e0f9c1e16ba76ac6c509e23812523c6110b5e1e445234ed38d7213c43088e049d9f043c07281549c87182422587b49c0b38147214ecb890a02621e8c91907a2240a761c3f7022e3b2c74149cf839e16ba1e8c3d1139e0fdc07380ef123a3b0c74280f51d9735647564ec3822e35640074bb18b16140c52e43d187a201441fb8e8317613a9e1f68d0699b3336475143d180a20f425c6c43f11b50f461fb8e83122618441fb8ecf1402110407a83d0939f273c48c4b0196ae3a942568ea70965273e5c689cf160223ec06a80ed116a17d45344b01939e2e341fb869100a2045c2e084ef09fa2c0463983d5069612640f485be9603045c06a88c30d8e1a441eb8ecb07aa09dc14d84870132397c0ab821f116a17d4580869c9cbb0d8c76149cf971a0fdc0288e8311f6184474188fb140203d474043d1939e0f425c6ce5d07ee01445c680ed122618447674b8d822e17041eb84ef04ee2e344664e5d87ee014474189130c223a7c5008ecf09e203d448681531cba2a9a1e8c15502a60f4405a80989d07045c740c15502a602d45534d77885e2a725d3c0a90c912bfe15f81ed15fd2e963068c5c80a30144490426784ce0dec1634b1787120262546c0e7137f03bc4d3800e80a3014448c4933895a12ac052835710510146546805101ea045c47d86111d01014654689bf00a223ec2e7858b126603540768ba7116924ce030861107fa053c0f689331aee22d2499c0611d05014602889bf07fa172c1ea84fd11f2112c5d288b50bea2c5c4994a8d951a03d408b8e849da30ff4760c939077211045d84a8d9d8226fc5468eab00c23b42741c3fd1d053b461fe8e831d9f25d445e4e8381da3a0c0a74ec1951a173a75ac27717152a364df83fd00a2172c1ea84fd174a2a34225891d121a22f42fa8ec0974b03b45d24e81940223ea721c5ad0f221e543da8e430d39084e02b80eb1b5e053c10980989b5f016c10f814e962f1e4458b85c49b0f1ecc6bc8731170132c63c787a90d352e9608b83fd07aa0f5c740834b029e016c6c38098937f24844df890294072e9463949bf923223340288a030c220fdc1dd812707da3a7c50080f5137e3aec48e4a0387ee01441f68daf1226045c50183d508963ad42558449196136be21380511226280e1fb81170b9631cc1ea84fd069636bc2e28a0303d2109424c4ecd86fe0c92765c3d7174a0f52764c41f07a63b1e1a28dae9d8b12ac256836d10513b0e69382be9d8315bc32386430f6a1edc0fc85630e6e335275fc09f10513af675b8e8e9d77162c3088a13139a1edc3ce879f0e6e3af42588e331d760d6c27888649d7b07e41068cd5101630d440e810687a312141e88345083d3aee2588e330c920db45dc4ceb86de1b646754eb990362eea75bc3db04a2107a759c07d0a713a3e1ed841f068a0a92028c051053231cc0878939053231cc0a081171d1d3abe1a78a0880a3240c48c89211d663abc0288eb307ee0f5422586910b9e140445e89130bea3a7254ec3ed15393ace08b8c7305420fdc6ac85cb00a224641fb811707aa112c7598499119a0fb47568eb51d1a109c1dc4eb5895a081445e4eb387ee045c1ea844b1d5a3acc1dc8255119a1b4c45e890d0bea20b2759c8cd07da109c21f84ab095a0d8410288ae9d5b039c70bc0ef001d0146481891912423ab470b805117613ac607a8a0080a30a7c0288eaf81ea3a1670989129c2f3ab414f83f71d0203b408b85cb00a2385c4f8c449119a23dc46d83ed18c101461fb8e8101da053c22089f11d0a01440074ead923224841fb83d3089631cc08b85cf1d5a1c8c6ae4ead8f6e3aae30889129c6323ec3088299148e1e4471885ae9d5326741634a478532291c4e64ea786da2eea752c1f104021fba751c6471c6617b44354cd98f3a31244e686f508ba33643cd4ea18cee1bc43444e9f8c22338274ec611139a362c52e86430f3a1e7c27a853d19113a6e2fa8a53105a036407082590fd13a663f78bbb06b612c274bc361056d2ec64898bb111ed385e1eb83d5029e0a8470b4e9599622332416c4e1105a292a749c4e30b3d3a460fc86469c2f126404981e11c2d3a3e4d686e30b9d3a3604981db029e3a2e01480669d130a6437086ae9d0f375c43287b09d0304fc7404e85821e39f24f8c9f1054212141ed4e8382963a0610f8aa69cff00a401a852292f300344bc4e7d82ea034a73dc50d13fe012a73cc07d037d39de1fd8e6d0542266273acb4b0a1d2bd62c28af49a830a646a04e7387321e32738c62f0f9539be2a986009cdb08ac10c80988b6b1f0c2da86a89a471b846914e6b82220552734c15302b20454733c05b0131399622a835f0955398e2fe8538926b286c49a47f38fe6083a730c09915b22c4272ec05d1cb9397e02e80989cbb087c0ac4d739ae61e1a504c6b314121aaa72dc57d0a71396636586d11215395e24483da9cab06e40de81d9015e08e2729c5770c85394606a81349c9f) (ReplayFast.packedGroup 6 0x2fae0778bea97632e4c3c98a268b7b04542de4b9b82ea35c429c4b4389de334a0a1c14312052b4614189fc8287050c46649b586560cbc485cc7d07892426054809119da211c1bb48b984d626d20a1c14315a201443d5812708b208142fa8c4f120e12c44ba864b06b61854308880f121621e45a586d3121215dc27385411881050e45e88cd02862b4402881270f563aac22c8dbf13f2244c5a187b70f6a1e7c3ce88b919d62e6c5d8414382862332473c6750d7218344d284e109ce239c3d98b931b0e1cc45508911841a24061b384b091cf1e743d48de2806b153401a8524902f0984488456f8f261e5c1d283a71a961ecc34586f11b19050e02887ab0b522b4422c8143024e242c40b856f15f9205e09385a91216116447388170adf18242b788ff123915be2d4890b0da615bc48648c198ce01322b7c6150c1211642d4856f079603d42df48178b52242c22c8c4b13f224743c8879d078e03d44d58901121a0c5446084e1001e2e642d18011102e2e9e06280e295fb327c62548ff89f2170c07a8afc8adf09fc13d856f0c7a18ec258836d056239d22b7c56f11fe201c1e38c570f323a4a5cdc5f310c92d4e627891e95fb0f2c1e382770f262d4a568c05111d52a8650889a509ce275e550871491cf03944734917874a1fa20a1c1431231241e1b68201096123f61b0842f0955050e0a1890291831ed46df89f90f6e190c6a2879d0f3e0f142b188c08287050c46648fb83f237f20a1c14300a21eac45e8907040a12c41b689750c2a184474c89130b96243436e8e9a91f32b443d94143923201440a189d70f570fb41f388e08287050c466414b934a052a0a1c90300a2241c0a180510f55239e0888e7c8f571eac2e58501024e244c45cc8fb02911eae2e788eb122e243407683b904aa049c36985a911fa1eac47c827304d6003c07683b904e6044445c84ef1212239a523ce2309e927c60ed849a902b1fac40a80e2937f14f42cf48ff8ade305c40387ef11fe206c00081088287050c48c49ad89ce29742a4868e92871edc3d986170f261e3c3ce83c70d16040c274894291eb029c41448e585061b1c6df8dfb125e2bf246fc4590506289c6df8dfb1a4a0e941d381d10e6e042440c881d11ea1f8a0a1c1431205234e0528ba68f57138412f86db183e20b434585f30bda1e3c49788c10f65050e0a188cc82971384347882d0d1615242f6878f0cee19e449788670f660ce4419828a82871eac3488127028616a430885cf0a02052c22c845d08b6162c5008e9f09ea2e4442d8861041a207c66c414b828616a42e7814b0f5523261e283c7020634720a6c72304ee1ab20a5c5010d22052674f89cd09ea1e743cf8e9d10b617cc435414380a2050c0a6814b02920f74464845908ba116c46f88e5088239f42e588e30dba26b44678315001e09cc46949ad86c2097c60f8a9f105a011c6d348c980a2232448bc44113e1245662587b70f3a2da2464c8c912252446274868a921f005459848c991d6050c0a6814b02920f742e583af0da6232446988e70c121714277890d12131384285850d0c7e18ec25882b31059239e62587a111ee39f418a800e91a702040df81b7006e179473748c98da6240430485c509de234c486825f1191234e36988d311ce23e4285850d0c7e0acc25849018da6312c3c788db121a097c5cd48ff8fc6315c2c783c7018a168247cc6d311a6239c464868b0f1e312a473c4e111a5232630a860d09c21a2c416878f0cee17cc31e87b310d612c45fc836d100d1eae1ee805111f216a430885cf0a021eac46488ff11ce11646258e9d19d61e4c3ce879f0be61edc1e288c184fe21923d5c8f90c2201441ee88c111c2230c14186c70b1636fc50083bf0cea1e6c3d5869a918301441ee88f91182014448383dd024e23ea460c611118211646258793078a3a7c34b87b691f718444e68d8b13f21e445138ebb0b5d23e648e83dd00a2240448488f90b9623ea484c1271212172c47288c712171b1c22c88fc9213238c462845915b623f2480c90300a20f7409388cd1202241e22c88ea91bf116422988de92031b2447588fd8506289c6fd8d25074e27e439b86150212206440e8c5711eb202c1b68c6691e70a0c74b48b99b0a034a45bc7e91a750f461b484b280a3248445b88fd07a20ff402888b91d8638c245cc8b711fa0f441fe805111fe22e403088f909fa3b4c52c88fa917301441e883fd150a22dc47f88fd137e13fc47d86111daa23e44888ce9120122de1e883fd00a222e402d88b71d860a644db8d891d5e026245bc3d11172016c1fe8051116e039c0878aa702a522de02883d11172018427e8a59007222dc48a8907121e1ae470148b780c2016c02b8913136e112c1fe88b7001e0a446948ba311e922de30883fd1daa25d44858ed1116d22e61e883fd00a22a1447988b90dc624e44d648b987fa0a641e98a851d8622e4483890f12720b1c4ce815901aa293245cc3fd05323b0c63980f507a62a14523890512720b1c4ce815901aa03b452988b891e7242402883d107fa2a144df84ff12223b0448b891512721afc3958d6717ca09dc47982c71a520d4c1c487610e1e235a760c913123a0ff4674891e9b471a6c3c78bd692230ff437289110a9a09c416849bf87fa045c4df8e82921703b476b490989fa01441e883fd150a29644848915120e)))) (q (q (q (ReplayFast.packedGroup 6 0xbf44738a3885fb0aac49482fc856b0ad445642e18f6a183461b42b584160aac46d8909095a09b42fa85f30bda109c75c89cd0f6a12c45ea861518be028409c813701aa037c06b8599077219fc1fa843511d60e8c5db879a819701445b588ad019623341b0820b08b6117422c844b11d612cc21382e1061a010c6ea8bc305690c3622988f708b61174407830d17321b4c60f430d86c2082c2258b710c96191c30885970a82150c18682d3083d0b865d286d9172a33ac15f8709008625f2065c8cd019617d4170459788b6117422c8bbb101e206c43c810b1b8e15da065c20b08b61174229845911b622f417088eb11ee17cc2f68ec11d863a9c2598e4b177625f4407881b10f218ec32486110da619dc345859d0b2e29543cd80cb021518ee2f9863b148615da761c43510a2202c04d88589d833aec7538cd496d701444568b6b1bdb23341b0897096d723345b585f512112dae6f6895512e20db41ad8eb90f6a18544058851121210d42f98b6a9d7324242f98eba9bdb23341b78970986f30dc6f64eaf8692255a0a1c7930f2235ac1e28c3502861eda5b4c7b50f6e1e443ce879f16d204bc634cc6915252da615a82bf06721b643638b689d57281c43d4e9d857e2fe4097887a99cf315c21b40138026339a66cc42f09652e5e065879a8c7716644078879100e17b42f9863b0aee2e5c3d886dd057625f468886f5048a1e6a170c45d08b2082c5b886470c96184417080dd026604e408580a31d710b8610586470c22192c5b8845d08a6116417080a3015204dc259810b086a20e440c42e18416191c308864b16e2116c22e845308b22eec4058091100e206c428883f021610d452a81370966344466c893d172e0ac4296853d05c2167c3cc8795049533661058e4b1d392e5e4078879127a01242bb490984160fbc5d2864b1212159c5ea4a3994721e7433b87b50d1218543688ec0947317cc5c08cd89213082c1f78ba5121230dc32588f901ba263462981390a0e28e2484c3ef0416191c308864b186e23e45d284b1095a26fc3d9875b12120cbc74c880710ba206c41c8eaf00921b745cb84350dea3aaa757c807147214b429e856909e63aba4dfc791137e3aea760c68d0b3a13a44b181388cff213c428881b0fd21fb408583a50cfd0bf647c820b0962255432386110c9630dc5d28b71147214b429e8c530b3e037c3cc87910f2a1ecc19789090fde15a44b182fd10361fa409b824b050a042a62fcebb18be24f275dc7a10f3a1e7c21a885310d9361e36a882c947315dc438886f10d620143ce8a38953f0d8454f4b6b8f66082c30a880b104a1fbc40d88070c222e945c08d870dea301c0b48b6b07460ea40858d1102653abe36385a70b3e34443ca8a8a9d57301c09c81370576042c06f8b509d3b117422c820b07de3374323864b16e2298c30885731776206c0858137026600544b14bd589620dcc5ea4e9b931a04e400c8e9291cf12b45d28a1111ce0c1c32487b70de23492729c80f170221e47294e97866e1a6a749c5a70c9604e40518c530a0e15dc02787fd8ffa21e2748c5670e5115fe2bf87869ceb00f409c4e6f8b1a163c0b4493d927a0dda718c4e70b4d33ae2f985670c952f5666e84b119d618545ea4e23986e30042d04e038b161e6a6f6c9090f6535ae3c8879d18d5334609c8cd1096132f63cf860d0f692f0622584a11781251665e89449a1303b46b549459bda3422028c051124120560618175102a25140694dfd85d202626f1c2831b5936fe0238d1c99df216c27a405180a2246231ec72b19dd05263688a0482870ce466a40e387c612b2028c1490286014448181270556109c47583e308b212b410288bd088223dc57e83a30c7a038a6d1c34b083d05260a180510292240a0a5c2eb104610946a881e1093505260a488eb1b4623ac0a583e3122a244a0a5c8eb0296100c03088bd01da0ee46d3c15504d209c4088800e8293052447589031b47368c2fa82ab024e0f8c0718799080609b46c285a09b47081422c83e3095a10bc46d4d8581aa0ee20a4c90311d636142e785010291362e13683b882930f8c0a489129b0b172c0a54d458772337e07688bc829722f420180ed07720f8c12a82ab08b2052c4864b498d9a1c3c2b68b4894ef1ae453b49298da220b2071c459122a30dc47c80e31762116447c8c37078a038c1028d49096224a4325491588b2184448a8cde81c70f1407183c6902b1e641d285a10b3e13a440a4c378c2a3a42484c4b10c960cbc48449298656242248ac4590c2235140a489291d3e1edc10684f1067230dc48a4cd98be61edc5cc886511f6336247cc20d096202a4325481184aa0ee20a4c4590c22052474f87b713f21a5c1e240e381c616843c88cd30f66207419c880a81c703140848819103a204440580e30672007c47c414b89c21b440a54bb1840a10bc2564aff87be11645d8414382862462563c7a113ea2b1c62548e586c2097c57f84b091bf0f7c22c86c711ca237a64fc41f193e10926a2c61107c6116462587930f221e743cf83c5125216b43db864906721a5c2b4cb630e72219444f8569101d2d9e1e383c5120e12c4082827f01220dbc5b3456f855a15ba692c54113ad33b63958da299d71c9c66a87b299d31edc3da879f0e4d30de3db87b50e5e30dc66a4cd997aa12c2669c58b0b1e042264fc1e102fd) (ReplayFast.packedGroup 6 0x3b7436c836f0962081c0fa81fd0956032c31c89f70f661ed4397887b1d3a242433f460588b223ac302845d08b63b741b786d90896128c2f08043100e20e45dd883311ce11642298bcf147e10d412f870f1c1a0ada51fcbbb08ba116422580dd026603d41ed8277056e09643f48c0116e230d42f88cfc8c0b116422988f708ba116c2258edd0db20dbc0658639185e276c2598bbb03da20cc3ed88db0e1e18123edc8bd08820c5458387d91dd217fc51f460588ca1d9c1468eed05791416466891f119624743d3849f0fae22b42828edd0db20dbc25586050f221e7c3ed89f793ee1c343878eba93ef1e3c4a587670d0e14f475d47db8db23b741b78bcf096212ac06586390322065448381f10b4a29a4273886b182633a2302cedd0db20dbc25881ed0956109c45680cb0c721ecc3da8bff0e5e182430288bd1d7e23d407682bf0ece095434283b907ee23ac3ed85cd11fe19b448985eb14b9181630481ed0c7206140c88195120e29a440789131112172430f866d0ce2175c2a786048a0b3b7436c836f0896114c22c845b08ba23dc47583f713ee0f541e984b301ea045c13b8913057a2804567809f0f5e14145c841c7838e1ed257fc40f1a2127de225842707ee25c412a8bc0919727dc34888cb1dba032c31c88cd123e0dbc3958de9165a2f3c3b28761050209f42a08aff0f3e219c4358ca90fd219fc07b8dac95ff15045c98bd708ba36b43428ca90b1a17642cf4a799d1e357c4f149f793ee233457f891e93ef1a4446586e90196233448f88ad06de1cac1fb8bd5165a2f943b2827711ee15845c689f71452244a4fbccf509de162c53c890d0b9a147c26d89a518be168a42cc8590712278449d89f7195a2c246e58e5b11452d0e31e8b43078d19fe0fa867e8ffb01343fe857499671a2c3798cb29deb089c4e54ef3883a06da778ca1912192aa60fa8aa89867103c61947d9917a03a43ec4eef927606ea776c12f18a63b9a775c175173606e2774cdcb0a7136b6361836f1b5a0afc1408ee7808601246504ee580f6272a5cdc5fd0bfe2e6a57fcaff11d5071e5ab84ad038e3b12771c5ff037d008e0378263007e008a770c6e51436358c14a82c8823304640b780d29ac71b9450d8d6301313b7e14882c89dbb0fbc52c4edb81ea13bc5674ed98b9213ec7444ed78b9a01844c38155022e13fa76ac22301da05626a6cd4d0b49296652c8ed09da71b9403085cd059a0b4419f8a1b12ca04540ab4ed187c623aa761c3e31151274624f87ab13a13ae602d81589c7b0da46634e058532282261bc78f1c7a3812107c08d041d29664568c3707ba032c3d3849f14b23ae466c8a8d123a0a641e98d8914120d3c4b2809900b624d43a885370c6e1f5c4868ad78b9a2b5a760c5cd12ca054c0ac81131cbd3ae61ee850101961e9c24f8cd9151a13ec48e829907a6362450486af0e460d3c35a86e109321ecc3c78913123e13843458687132209543878ea981aa2e341dc4bed8542126252cc8ad186e296406583dd093e33645468eb50a371e8434887a7151a13fc48688f70b9a01844c3891f0e562cb43db82770c12146c0ac822d1a51146e2e68061130e1f5c54280d501de2a4c2a6800f0bd609a428d8ea917d92a362e48117151a3a0a75ace7501953a162fc84e70b3d371e21782011b8d39d634884ff121a173403089871726247a52cc691115a032c28084fd1c46172452c4e239226162c27885b101ea388a71ec7a90d31388e75a8c729b8f0d9c2574cd987da23324c3c6e5130d28de08b8b0d18e613bc51b4c8784da3422642c58b1c3d317e12a8d84986f116447588ad07ba112c06583ed174b2334520891317da0f4c5d282770532173448e8b8b12192fb607780e71476003a5eac25f0e1e35b25d2c9b700b608b40ac49c1804e00cc64245df8bbe163c0b649bf971a23da45fc9391b8622fa4b8c915077203bc1e9841f04a2003a48ac10f07a9032e06589188deb0cbc49e467f840e201a2ccc56b17da1eca2a1c27f0e710b863fa804e856b082c66c40cb81961e9c24f80510a860ad44b8863b04160954256842709622e9418189c101aa037406b80df07722dac48a82e10be616645ea8ebb0f6a1ecc30a832f18be281c09b867f086a0e8c2b5879b0d2a1bd443242e185c226fc32549c184162e942588139140e27042fa85f31d762f543da861518bd270654982e092e30ad42a180cb07da082c256897111ce0d6c18182b306da04e406e80d704b234443f48807109e2ff421a42b58f4e0ad23ecc7d91179150e22988f7093e1e9c02880cb0a8611644e08b6b91d60fd446649c18f4e032c24f80510a860ad41ee82ab080e082c47389c101ba035c45e825f04b2236c3f48e3d10b1270610588e708ba116c22c845314aa2dfc09c8807056620e4259825f04b210d42fa8e22856b127c15a454388b2114c22589c10c7622b42a188cc9383116422583ed115a270464388ea9383082c12a8a55026e035415989c1077128e61e287990b3d242612c8d1081971e9c24f80ca91cf037c73a4597823616fa065c597019518ee1f788ac8b2f0fbc15ac0511159032e02880cb056a112c22c8453115a150e47588f707ea0c346438e84861b0fd41ea8a3b01ea046c52a800f01aa037413888bd08820ee217ec31510790ad615582b5115a082c256891109622e941b48357060e)) (q (ReplayFast.packedGroup 6 0x39c077800f053e2b024e0c25f06c223f4282cc97056d071e48a810f02322fb4639409d8a36032c45681c70a0a1a44466809d09fe244c4e0890d0d8a13c461b49c19dae173437289c117c9141606588cd0a0a112c5d24505819602747118eb4838f1a4428d80cb05561b1c0e384270a0a28dc3d088bd1c0e23da51bc51b0d8e3b7428284270556032c6948e0b117a23dc076845318c219d41dc87b30f6a09543988609154228dc30b89129c17109c34880cb117a381e0768e0c946f172451b4505884e032c6948185085610bc47b88db1c0a12142438e0b12ca0dfc3ce879f154209541dc80e701de381c00782eb193e179c21241c785561a440658505038e1e8445e88f701da1104706c3b91d9209542428da51d8224320e3c5051dba032c31c8e0d038e389622988f69c1b141476e82ab0d22032c31c81c708963b246fbc4411179141676e8b571a5238343d0879d0f3e23dc58087f91bee236c5c68aa11c0a095422583b9120e12b406a81f10a0938360c28edd0d8e146c0658d29160219d43fc88171bee382c47b8453180e1ecc3f48731113609642c68aa09c17236c5c68e050896121424387b512ca0dfc3048e0707723b0412a8da51219381e06a80e701de003c17588b9193e1c144468ddb16262432702c971122a370a6fbc6c70cea205c12f83611aee369415f82010099378e3d987390dee27ea41bc837113d36ce4898117115936b60e480c91b9136161fa8a6e9af70fd46bd45c38b8e170a6b5c3f507a90f861f08ad698fb31f45434d4d8b8e13f2697cacf026e01240218b9087d703741f58ad719220adc12c8c589a531d540a14d21823639f2414cce3105133a647a876699c7070c5ff8793078d3376397827f121532c60e681c913f20f1a06dc4e70e1a3532066c58b0199008e06d802297cb01842a64bad8da237ca5cdc3ed1c952a5e3718a9696cb06b46d9402389ca008a5a1c0ff1a412a362e68ed8813b0fdc5464013813a004a568c1e51d19110e2218eea92e30fdc4b843df87be378a35ec6bd15a12a5e2e58a96964b110c5cd491587ee2452542c3f7150922e621f88b8964308ac6974afd888a37da4c7c4011c15259e1a28e068b4b1e542d248bf815a0c8242cc6d9057920ce3b087650a8215d23ebc11d01311ac61b98565840212ca282c7911065050e76e851b123e14143eb8c690d6223ac45f814301be15940808e27124e1e4c62b861d0f661cbc40345659dba1f5c45f814301be24c463480cb0c72159407e8129096233741b488071522202c41c8c57110a10d41e284090f42091c57e879b0b1a187a2b2cedd18d2216445f814301be0aac1e583c704ee0e9462b856510620d7c1454931895a399433f81291197315c1e348bf9dba31a4065863903fa037456b8cdd020203f4405888518361ed467485f91525050e76e8c69019618e40a181f516c9050e0a188ca90b31cac35f8b9312621e4c3c88287050a0f1c54880fd01be20ce61a8cd48d63141448f851b0fae3b7409383f51066247414c83d701ea2b5c45e88590956109c2b285a9159e2eb427783b912ce09b435a8a0911b61c8c71e45659dba12c40fa891d18d2032c48988bf0f6a1edc6748ce30f221c8c61a84f70d6204bc48686cb0aca143a45fc913123a18e44c7890d0dae22fc3d98761164a1d9245fc6d70e5e2d2c43d812f164121661a9836911b609b422482c7077200e472848338a0a0fd448f851b0fae3b7406586390e561afc5c98be50f6e18f43cf88f7196213bc13b8859084e2d0c48988331ad603541dc826d117d2d0e30483f51b260f5c07a8ad71ad62c4606a893907712b5e0fe89f781ba04ca42cc4ab095a0da40fe88db171a35ac1368d848faf3b7415580cb0c72112c229845908b6117447b88eb16d629bc48e872b0d7e1f5c6d687b10c2e20cc45e8859117f38f446d485988822162419c58b03fa03744c88133027230d407d85ab00322a5434c47d794de247439589131622366c1e9809904ee026c34d8ced1016201c33e88851a22306a28dc505123e22fc4568edd0196100c41984270a3623ac3eb891d15ae22f407683b904aa09b446d86cb0e1e37cc48685cd13ed2b5e217842b1c1e23da3ebc72b0d7e18f43d987b70f2618241e385ab122617245a1451b8a0a247c41988ad080622fc3d3849f0fae3b740658639151a244c70287b30f6e1e84304861d11ee146c48e82991c1e366c6948369085e259404d8ad7096220a472c83588a37100c5468e050f66244c35f8c3709e2146a419ce0d11d622b420188bf1dba032c31c84ab095a39941b4837311b609b468488bd03e23a94405881b10662214712872b0d7e2e4c3db863d0f261e7c1e385ab0c3d389645682ab123a383c47b87a113ea15ac1d18cd30516091c3cd4e0f91b609b42018b8d1b7a3ab41dc4e0d915a100c45f8edd01962a34489858b095612b41b4837306be236c1368d09117a07c470287b30f42335447b8ea918693816391872b1c0a247245fc8ad0896114c22c88f711d60ff4537891d0d7e22fa6d6c72b08961e3c3d6869b1c4a383a45fc3fd14de247439582ab1c7a2e3445f4cfd981a302c4be4c69840e0dcc2584c2f81ea2b3a5e0c0811dc528fe2018c8693ef018476a48bf92e2245445f49098f3a1e7c30248cb8f661ed4397887a8c0b1e4463445059196247c28288cd0c0a) (ReplayFast.packedGroup 6 0x21fc017807705560ee45b58421084a272c22c8347158a06e404c82f70bd60704377853b013a12c409483c70796315c33f879306721eca04ec353060e0c0c04e8bad121914ee0658639121229a42d085a71896306c2c684e712f506c6213856f07de032c31c8d2911be03543ec81b11212239429d807d1056112c3da8c0d181610941a38099090e23ac39a815d82ba21ea39ac7b30e6e0ce439a83cb0202304a472cddf1dd2390c47f48df884e02c44998087119902c65f2855d0e3d021e24f87a70196237c134800f02fa09540a188e5010e14e42c380b1084a1c0404e8787121a1b846d2891c9267236c21380cb0da6097c49988e58bfe01f4472493391b60d841f780cb0f4e127c04380950126089c210849b0372112c2f585fd18c614e45348ddf001e348448948ff8bd214e2472c9cb0371237e1dc83f5084210941a389f1093606e404985ff010d232677a81b690ff03c401780770772101c21089ef1d95108e6ef8dcb084614e417885ff1ddd20ae21384208adf15bc45e46f5981a1bd22b7c143084e032c2b787170e3220a618a87d90a7217f40bc853e8adf109c065856f0bfa17fc5928815862a14e46e1800f05de0204191456f8286109c2b747a981d2364477284428adf0c543ec853f02e205d428d800e8a7f06f477281b88a3702041398ecc88530d1c777420f93be236a0c8c3ef019618e422987a10f6a24746068d7910f5052e20186e51a1102762c086e50f0d011e0c88c73013a011c4568a590196146c0a5820f119a22f42148a3f11b510a652c88bd084e10a447b840301da0ee41388269001e2afc2f58814841f18e44668a59095a22f467184031266321c46d414b82961ad435c86d10a7e083c21588f7119a150e707891c8a7f10bc107c4ab06a6233448e890d0b9a16040308403130e0b3c1688db10d4e09c46b9414b9a521e9c24f88cd041e236c29f8427085623dc201826d077203bc073814b001d14fe25584ad040207c44da893c841f34a42178dc7095612b41ab81f1101602444038885113a126410787b289331e3c66a84e70e261a1a107c6390f6a182410787390a5e19dc502861f09d2162c62b879a841f100c1a981c7121a39d42e686e500c23b4c57389bb126d064604e88ea808f22b40658a590da634a428d819111d6237c45e822301da011c48685cd041e1ecc3db87930f4218241e388f7162603d42fe85ff11ca38d429c420f808e243452c88df0c721264694853f041e1ed44fc879d0f420f1421a827f10a221fc39c420f8b9a22f4111891d0a36296431c860911fe2c4c48985eb0bfa17fc52e853909ce1bbc107453f8da6097c1b08bf9057e12c45038828808f296431c86d30932138402387b30f1e1e44343868b0b3e097c2a48eba808f138452c86390da61264023853f0f6a1e3c3c88ebb0d0e15242cf453f8c722964369804709c2281446f84991a5218243d485431226296436984e10f6628143da88df041e29744d685490a7e1a1c28882af125d150e2e48ac70b7e10d407a8851079621fc2a140478da6097c1b08bf9057e12c40238828841f296469486170c3a1fb45f888651056083c258449996ae12b46718ec48323146c52c88eb11be12640c8890d0b9a1604369891d032224342b787930f221e741e383c5184603d413d84b113560ab44898b67128515be369891d0322243436f89071a521ecc3da87231432244c2c5861d18463a64258885d06a60d6c27a878701222b3c382889d0206119439c87e909d228120c8c6d3120e34a4270819106b615bc3c9878f17c60f122b7c6d30f661ed45028739113e203c0e8861b078e15bc1e5449994b223ac46f891d120e146c694863916ae12b424c81ed03e2243404888070b9a160444e88c90c121ed43db879d0e71232647f866b122617ac53480e118ae232224cca59095623ac46f835b09c2241c3698d29095a2c040f8885d032a13dc285850d15820acc2a08bac832b1384526819314b9064625584b1032206542d344858dca1e2a0e3c6bb060a369204ec8ad0196121428d87a7093e0fdc0e3809d123a23346bd8d8502262af424c44858a360fdc0e3809d119a24743708a8d090a36120e3c3f7013a071a684c0611361304e4358c131d0d31ce22c88ad11d6112c63983f7038e24746c288cc99970fdc5244c73813a0fdc4564c61878a0f1c143828515212a2e2798a8a986f11246c54bed8c22332a457c441087e22ba54fc049153d2f9637f842497b30e8c5434ba580f63bcc59f4ac1900a21bc2bc4ab78cf61a624e0c10113812a8613b8b2c946b372c7748dbb146928de6e188da9383345c54349658d0a14320a6c10118fa05341e5456586da1592242c3fd090e121450d89650132016c55b8156917f116c5ec47f3808236fa0e3c8ad0a363b743d3849f123a22fc45e80ed0fe623dc63088db1a1209ac13981c7001d1fce06588bd044603b422083b904aa1fcc46d8315088637023f9c6d3019622f411186391dba0d8460f82bf056e00e413b814f07a603d46d9844b1402187430b89ad0962281c3f948bf923a032c76e8d290da622fc47b84530f4210ac60a8907095a2c040f88091113a378c3cb83a90756205c3f448bf8da6270446d8b8d1c0a121c242837f12ca026451b8255076e09ac1398ec1001e243408780d3175a053c20e8705117d28de46d8b8d0772))) (q (q (ReplayFast.packedGroup 6 0x146a00dc06307de000425681fd117a11040fa81ed095602940a180cb0c720aac00d88db06ae027433f80d501be04a44658b6b077209c449c8175119202c4043401b917a1104136831518ea1f6441484430a6e1c5c40a400188b2112c204800101920aac45e88eb16d6004c51d87d8802711041dc8ca7127100060ae8191094a081c22d845d08b21024064806307de032c31c8d29119a2aa433f885d000204bc68886d3081d0006048889d10762004484887b0f6200042968c350e721e542c7858b0d8e37243f28a2f15161f8a000c19900e6004c000801b026a26446e441998da6097c18582b7048627120c8c06302e72a74466415d8896102406480cb02ba07b40b7c7db11b505761f7806308120324225814309660d4c0ae416d976e1a2a0aec8af117a236c6538b091b8628d2064c06307de07f456b84ad01ea112c22c88eb019235ac46640c987de018c0fe80dd095a117422d84b302720284405882502ba2b5c54e88e7019105762fc8c350bbe0672064c8050ffe202c41281cb00ea17c40cc80c902d902764848c9c80c70274031842f07de2b5c07a80dd03fa04e469482ab02ba12c4503816f0f221e743cf85a3186a1f8427084e905c105be1f787b30dea1ed20aec2ab089611644758b6b07a9027603188cd013a116447584a108b6112c1f78c3b121a1b4c0fe88e7085623dc56b80f5084e032c1ed8ebd04ee0fac48985c71355027603186d307de03740fe8139085e34a425882b306b62944273809d0f1e1e743cf89d70d1102761f786d314a2139c61287b30f6a3a8467e4063917a027421380cb1a52049c0a1820f11ee114c3d0806302b6057412a8dc304da05dc0b788cd1b760dfc3698de902e602ac0d2893b06420b4c174841b0a721e5c2bd8b9f0abd05ce0bb80c305f617fc5b285390f2e0ea46a586ef0d161fc427388930e29057603183ef013a23dc3d084530f661c8c3da820f0286109c0658639093e05741c58173034624ec12283b882e7018c04e820f084e050c0ae8c750716127c1f780cb0c7223dc22987a10f6a1ecc3918217163a14e40b985fd0556056c304842901aa069c192831b05a60b9420d80990746026c4a988eb16d606443be8cf8842f0e2c3ec83b9048a33ec17c800f00f605bc04c415d80c6056c04e88f70f42114c1078143084e0fbc065849f024e2334369815d015607b410b81a5034624ec258837f07720c9418d84070e0a0b4c1a2834708360f6c6a580f5056604da0aec8cd0da6018c0ad809d11ee1e841f784530f6a083c0a18427019618e424f81270bfa17fc0d581a91b7628c429c832307720c9437782d3080e0d4c1bf841b096207843cc83db18d609dc09782bc80c70fbc04e88f70f42114c3d987230f6a083c0a18427019618e424f806304da0e2c0ae81ed127609141dc80d50fb20a3c6684245855623dc3d087a716d60fd41d1856b13ea2f8424a8e2704ee03e41a882d3104e106a0aec09d041e109c0a1806304da31d41c582ab11ee1e841f784530f6a1ecc0658639024e091458e85390bfa06e40dd80d500f6303416588eb0ad60ce40ae42458fb20ee40db8b6b010227d44bb800e80c70fbc04e88f70f42114c3d98723041e050c0658127119a1b4c6f4806304d6091405581ed127612c4172836d16b20a6c47542458bfa17fc6dd8a5f0a71018e1f788cd0da637a404e88f70f42114c3da86090f661c8c1078143084e032c24f81270fb2126412a8dc304e62fe4061849b03da089c10b84b100c60dfc1b68b5911d616ac4868581048a06f42fe86630add091618b808509da09122d5c4e10092143409b85ab179a372224dc0c304aa233436988f70f4205942fe85ff0a721bbc06980f513ea23ac08d89130b1626b430b8c4289330ee42038499042e24ec1bf849b0bfa198c330856f9b761e2224dc1bd0bd202146dd8b2b0a7112660b281b70bfa17fc040807b1b7614e40078703023237f2214c26d037e01ec04c82e513cd0b2e00583f505220b1c16486e500c90a6e14d8252848b16043c387890dbe199c290859709fd027645e856f02860fbc06586391a5202740bc817102ea236c12288cd143624e416580d50fb2068c0d38909085223ac22c8c4b181a126404c832710f6081c4804499981618e4484809b0b0e030443d805f0e6a24343898ddc88530fd414883d3083a094a165c8cd1272050c21380cb0f4e127c1dc8b6b07ea1164214800f004a0b2c0f6893b09622af4183830305e7284448e42cb943606fc2ff8539059602643a182f3157a1c0c48e87050cea1ae435d8687121a136c02c80368597161c4514025943601dc0418025013214e43a182f3157a1c0c20f891d0e0a0d2c35d82cb0dca2432214c499083e0bc417a8ee90bfe24ec21481be8933354424d4429883e0bc417a8ac300fa3ba2122c3ef019618e4369836104be0afc021824518c612c448481f516d21ecc5fc887a848b0fbc1b086d304be0afc02182b7183e37a422e845b09461264214867908ca0914389879b0a7716344be442988ba116c4038bbb08b20fbc68888bf0fd204cc33a858f172d108e1fa8ee083630954508409d884e0fbc0658639013a232406a87d91212377c211844b0f6a30340d885ff037607b449d8139064e3aaa0d8c539084a17f4214409d8ade236c0a1842707de032c24f8127016206c4005801101e2) (ReplayFast.packedGroup 6 0x92622688ea83331b2c71e40cb8e020d243a740138026162c225849f04e60be43aa821706a22b5c5008609019618e40cc40cb86e6182445e844b1232092406587ca84930004227824886e7081c1b984b28493201c407887b1a2222241d486210f4a17743cd82490831032e47b844101950d461dd80f507aa0f6c5b5827706de2e6c36c891a85f316a42258127123e0d442148e4d140224642e8860904161f2c56781370ee21ddc3a284ef00720be2214c7c707d718245004351923e09cc1dd858b0896000407a81cf07aa0f6c5b582770da637a418f87cb0f8a182472689db1232082c7198647096617b4196897d08e231643d1889a863f1c8c3a289fd12390be6293891d09e22432139c44b093e23ac226810111ee09cc3aa86cb1402182456b87c70f9622f43ee8723088238f420f88db0e020d244118cad1dd224ec3ec8bc084e723ac080844b123e018c7268919041604cc06a80df04e62b5c45e4273841623ac22688f708ae11542258127030a1104210815b0e3a09ca031c0630f8d08d62c685a0838f1b3c0c1c25f056d047612b827d16e501fe45e85ff1231004e4898013089a114422784090896127c03f8639041604743aa87dd03061f1208ec409089e1144226807f041618e447589130896127c093891f038e2334259836111b608d4224811d05f108d611a860302c90476466891f089a23ac4898451089e1024225835306da0d84048880711b6224408e80c3023637241ed82770da604cc68883a908ca096433c8cb3049504764668dc30da60c5c1ed80f5023a04cc688823d08ca003c382851a862f0c5c0408085001e2c741288539063a1dac7384317864a0c6c38b8a3285f339243e387c5012a18bc3a0853900fa12cc1a9836111b636ec4ab41c7923e0aac6b58d8507ea35fc08e811b0fae247449c809b084612cc48681c7127901fe48988eb0896049c48c89d50c5239343e687cb0e4601fc0c181ed03fa081c252867f117a2014224886f11b60ad446681650db217ac3f28b7110661f8c024840e856b36141fa891d07a609dc6b3418391d62e6c4668b6b1ad6361451d8d7f1cc2046c3a7800f12721c0437e8a7d0966236c1a98079063d01fe2258913123218a43e5872313aa3934475812700fe07b40fe8207094a19fc402886f010e23340b286d90bd62dc44198dc900922bfc5174087917a35ac1fa8a3b1afe047408d800f0fb2398403b818280ff23ac5cd88cd16d635ac07a811b162204ca009c8f7002601fc043844b1232082c17c8b8d08820da415a88bc85f3107c3aa849f0fba2e6c3e288cd0e020d246c2874e80ff244c03f801285d3202c4428bd10272188c3248cf312c600642d187910f2a333a03fc087123201fc6418b8c80ff246410588eb0896107c3aa8919093e1f745cd87c70f8a277446686090c5e18c4380834906a60da429c80990e9e236c03f826d19e61924192890d0ac21554371805f09f2148a043c44b122618a404387cb01962e34220836912d622f2065c7230eaa107c38083490e9e361446686d9173607b40fe8e3d02dd021e4758087171a11041b488bd03fa2772043c44b0c521f2c20f84210e020d2404380d501ba22f40b880cb1dd1021e2258629024e10844b787550f96107c38083490e9e170c48686d711d6115c22a85c509de13846ed870d13fe168c383853a8027112c13580870026247a039c5f50339004e47b844b00e6035406e8919041622f42208dcb13de004c46684b306c2236c6dd851b1959004e1fa801280e72464105844b00020eec03988cd113235aa039c20b184a31ec0398470810f247c47b844b04d623ac04380d501ba035c06f845708aa112c0938919041609ce45e84411b96329c4ee841f059609cc29c86ef0e820bbc3e588db0c120d9c170cea3100d0b2e24f8407119a0ee41b08a3684e714d4169893918ea236c1b387ef100e1fa462b823d04b60bdc7048abd050a2472043c44b04d623dc47582731232082c22a844b119a27747538361171a107c52a813911ce0b4c1e183bf0566021a139c2ab08ae115448c8273053717cc7184273841600044ee813917a20284405880512fa24f4442886f0e16188c32485770a12376a135ce4d13aa244a122c1c518f1085e0e781d31401072e49d85ff12a506961fa8a3b04da210c1dc41a38f9a1f1c3e2862d1c8d06663ee87c68323046c6b5415d8bfe01f45ad414385e20bd429c80cb927602642ff8e788193035445883b1016322644e340a58e32146a00dc427083e1084467801b0b52357c72b83451276029200dc8cf084e372c20f8421093e02c446a801b0c520d2459940b19232235431487cb069224ea052c42102e2329c20f88d7119e395c75b8099013a0294007401b82e2235c00d88d5119e1d5431487cb013202743808ac507a614e400583f50bfe15f403e839b0cd603042e38068814b2ccc3e280f100ee19440df409d8e023292043ce09152101ce19684b280c71824594401b91ba235c46c88d50f9a2752000c06307de006c25681f503fa12ac0528001019618e447b87a10f661ed4197809d155219fc06b80df0fd220841d48b6f0829006e712800180c60fbc00084ad03ea07f40f684ab014a050c0658639117a110400d88cd16ae0d8404e8aa90cfe236c06a80d701be1fa46738315088623ac0b7800f090e1b4c12c8679168e)) (q (ReplayFast.packedGroup 6 0x1054244848f042e1d540098001024e23dc45e81a30136072c5e3812907b634e425441cb92761f345ee83170396398a1edc6750d72162c07f8c59101e201c44d889f0f461e94435873b09ce1a6c11f89a486e7102c35c899109d229a42f58a4d050e1f342c58675082a12242478217056a004c09388f7121a068c04d84a5117a0cf449d889b062e2f1c3e08c5907b634e446684a9025a0dca205c21712250a1e10b891311d61294205406392261f342c588eb0202018c22180df050e24743a28bc70f850a1e0808013150e0f2c6fd88cb1a2a0e8c14387f711ee19fc4ec8471026d110e08087cd024e2ca43048a690bd638e418b44158f8e1f1430487230b5e2f0c34d4373881e0af41408c58842f004c10b83bb06e6247c70e88cd16d635fc7308093095a12ac0f681fd04160d4c1b488bd1232236c224807b04da0ee418d83250fb21bfc38d82eb02b90dce10b82f9056a246217cc7cd0c52393c69581a317ba247439187490b0e19d435c869909de171407a8ad7117a089c0e58e630cdd085e15a8919042e004c31488eb123e129470e82f90d960dcc24d8415117a233447b81ed095639941a983690cfe236c18a87d90886003c0088dd91262315c63087051bb62474575890c842f0ad448c84a5093e1f343148d2b13aa1d2445e826b042e072c4ec456f94ce233229dc585147914b612c8e088a37170c486450986a612a2250c4a10b8912960fe849a894724342e385be87c30f84250cd4d0b7d126e00984ac890f121c09c43e18b8a03d41f0433d8f461e9430242d585aa0cf224cca950d361bdc12541a395b2068a10bc6291c76085c6954487808a00fc63044718136013a22ec2590fc5116e0ba8b250f5110a66888bf2882b22f4475844105f223da206c5fd15e214e20aec53302b9102e08080131402389c1e584ad09560e9419581f5040e082c708867e87b71b9449f4317991a174c336426b93aa18a43e1834f0e82124c49d81e104d6360c29c42f98746004c1e383c517c212b425580f902520cac103867f101e208459c841502d239bc2ed85a0856b004c4aa427386d212aa135c5ff1925085e3a08538802700040098920813b00e4714408382662dfc6e44013824e18ec00940258c4630d45ef4013804a162c2d4801309461284213844b093e085c0418919175222f413988eb04d6112c6e589ef0c661f1c04e87ca84e716a409385d10b160404594892d026e182427780390f8e1f2c3ee87450ee21ddc48e85271a2a2432041c217084e112c0008083117a10ac21780dd15ae23dc46d899101ea040420f88eb07aa0f6c5b583f51d8e30ec648890d08e22e7448f8e4d03460e4457a4083842e162c2d484a30942109c2258127010623ac0b7826b91ee1034205844f11361e6c33a891d1b0a233447386d31a5e17840218c5882df23ac0c2841f0842357c1ea83db16d609dc1a286d3056e24ec12f816e8107112c2268101165223dc0998609083e10846538dcb01aa1f2c0b8814306921c04007893b1dd2020c77140259226004c25184270896127c01288bd0856037447b827304d624643ee82f911d60ad43e58745026603d46b58ebc85f317d406e800108aa115c17c813884d7004c4898025117a09cc21788db085623dc213844b083e0b9c17780dd0946128413586290f9a1b2c3e5874f02661c8c07a81cf0b86171409c87650ec224344d480a318a61c1c27088eb0b4e11546c0430d91323af217ccbd112ea192c31180a316750ad6304862912ea2462139c44b13aa1f1c48c80878c1225d2012c9130026128c25084270896127c1398025010e1c8c04e88f7041e113c22882b50fba1dac3bc87490e82255c03d8e610fae02641d883af07b6046418b42b58c72393415a86cb119a17843b287610a823b9a04ec3bb0896000424f8409083e27bc38083491dd2026404d807d013a24643ee874505f224740e986b908e20cdc18f409d8e023ba41a48185127617fc0df87db076202741e94087804a004c4898273030a128c25084270896127c3e58e7106a21824314863112321f743aa8e330c920c3447b820f089e11446dd837f010e1784024804314e9021e1dd88cd16d635ac043826d1afe1f5c0578324861b128c3248e330942112c204830d119a178402480430aee21c441c8ea3183e10d2012c013122609cc0c284a30942109c225849f024e23ac226845508ae23dc20f842102b605c44b7871d004a1eec1a4809901362014403884b086a0bec562823d0fc6344413184e90272269401f891d13d22432012c8eb089610840ad871d02e2329c20f8185024e1f2c304862912321f7471986470bd617b41a884290fb2003c0128011119a101c5c283b900860954229cd1d056d10a611e82eb05e2236c04c809b12fa201c33b870b0fc6098c3444025943624e46e581850fb2003c01281bf0472026c04a897d0dde28d417b43518d6a1ae43688ef1123909ce0c289130026128c250844b13aa1f1c3e289190c1218c4391827305f2247c36586470c9238f43b085ed0e0e2e644298435089e11445b142f991d6112c3a2891d0d720c7c323827707b60f4c07a8b6b026604dc2ce82af134909ce39184a3084e112c226845508ae23dc20f842105a60d240ad80990e3a38cc323809b0bda201c4be88390cee10d417d870b158a1bec11e87911a221f8c09c80190b45) (ReplayFast.packedGroup 6 0x362473082f905da057403d83890e36255a029cc171b9100be0e5801b041e127c0c284270026000447b88eb074601f448c820b17c2389c1e283c7096203e40478053119a239c017405391ee0e8c1e2832b17c2201c1a983c701ea246417d82ab04da24f43aa87dd0d9601a406a8d11047a090c11f8053001e034c0ad819b0f4a106a029c06300a61f12034cceb07460f141958be1012220d43f788071c4e2f44174897d05ba1bdc034408f8416004c258800111f2281c46985f30bda04e431180df110622043f4882110d6090c0b487a3083501f600d81cb093e01f446688f711d60e8c0098127005e037c01e81391c4e07b42538913015602942f586d9187a169a03ec01b093e23dc47583a30026389c1e3891301ea18a403e812d014a01dc04786290945029648f8e4d04d5023e2e284e11c6d01f600d81cb041e004c47588f70746389c4898629078e03d41e282ab0c720bec0c284b1065612842e28e4f0b8613bc48f8e59121a31a4270850b00fa1d74123823f0d1101f65f08091106a1fbc40383a3078e03e41e28d11051601a419e87250d2a1e6c2c68b8280ef1afc36b851b123901a642e83c701f20f147138d110fd20a2c09c84870d7e00642798a4f0d31018e0408de119f5014e0408cfb06920c6a017c013181e10da00dc1cb084e004c00d802f091227bc0318b0900a6233448c8cad1dd2082c0528b5280a712240c281cb084e0694105805280c7004c48c820b00a637b446d40538396109c2448ca7077606141fa8939147603241dc402f881206140e584270026127c093802f05f60c5402988eb119a10d43ec86d3109e30746e18de90186303c48b843680a700bc18a82fb003610240c281cb084e004c00082ab04da014c245848d11d6246421a87d90132082c428884b01360e2459e8b3f108a202437f841d0a7e12c42f58afb0ab2191c2eb871b0eaa0ddc047832b18aa188a029c315030a072c21389e3083e372c0b882e705de32b43ec8539013202041378555056900be00d80131232082c2588e950036072c48c820b002623ac258802f0916276403181cb084e127c093805301d205d4069842508163952029c09b03962464105801311d612c449c800f002203c403b8053006e136c46d8303060e0d5c34687970cf2326a017c01b0396246410580130962109c6538dcb0842056c0b8871d005e018e46d8303060e0da45088bad123e247448686e30e8a3652017c1cb084e107c48c820b001e0bc456280110c1218cc3238e3311b60d442f68bb706060c1c344401b830a072c2138063003600bc4f0848912761f6a017c1cb084e116c18a849f024e20f46e18c1c8037018c31c81cb084e000424f8127005e0eec244801b00fa18a4466836102dd00be0e58063084e004c24f812711d6101c0d48373127601f44ec809b00d20ee412a802f04ea0034127842502b61c7416588cd09621b4c0fa8de908a5047e30c8b28805f049c24f84070396109c1dc8255013623ac0098009002200bc0df85eb0596233466486d318c61682034c1cb024e127c213807d13b212341b9893b11d6004c1db80f101d2003c08f81bd0286094c2128277054e069c1e58101122617142df85c31c9e1a943538069073616d433280c08287107417a8142837b17fc2fe83da828706ec6db8eb280fb0dcc49d841f1b96108417887c705ea05c400587cd0a7202641cd83a10bfe01f42be866b0182157c28c806880c7018c13681cb084e0bf40a1848b091a06f218bc629094106f604c893b07122e920a1c06305fa072c21389e3083e372c0b882e705de072c2138099127601ec6e681be80c7072c213812700c60fd44e3848913de329c51d81210c520bc2031c1cb0c72109c009812711d606a41b9893b00c600340748175194e034c21281b9091a276407a8123158a17ac04d83c70f861e641d285a10b3e344443888db06a2393427384e106d21c3c62840638396109c47581a906e624ec00981271272018c18b8ac30126047c20a8443122604041e5827704a610740a185fd0379110e71d84a102860a4c1294415883e372c0a143179272109c1b9893b001e0bc424689d9023e01dc02981bf006e17ac2ff84db09d6297418b891285e335d420f41a98c1218a4594891280c724e40c283b10fb203540e588eb0c72004c09388db035212344ec811f01360bc40fa84a7082a244c031858b0202293448f8c3507961b2c3878ca2882b18a42df84a10b8e393c486891f05e71c3c6ee42f18396004c2588cd106060c1c14982f28353072c06a8427024e107c6e5842104a20bd4178853902e206a40d3896f013215f46a984151226018c4c883a11795105631485c50f961a84250440b959a0bda0dec1bd015e06e21edc185084e06a43ec8ddf0a710dce245841f06921f2a18bc5bf0a26171215ac315194e107c210800f05ce05c458b8dd8850f0d7c4b1426f80a609bc01b41cb800224841f781ca842f2ecc2bb4131807204c20e5c287042e072c1dd8013024e247c24d8e1d03fa233415a8a890fb10ad648f88bd095638741b488cd16d630dc46d41cb856a2464205858b050e004c0e5891d062e1f343a287c5091e1f0c31381a30b0e2f1c07a81291af614244668789142a36ec4868a9f11b50c5e3e687450f8618246708a4d09de2abc48641cb88160dcc06f80dd050e1f342c586b90cea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ba61fe829904cd16ae14f85ab15c60f4a05dc4d3067e076405d80988dcf0d1c125821915051b8e1c98ad286070aec18182bc862b00341758315193d1b864d1809903ae133a36fc25f17591b562798c5a8d8318545ff86468d671b1c47946af86ca1d8231ec4f10d8a1cac36080f51c8218f2348c6090f710c7e348831e850f1a4414340cb8d22032a133c26712391ab63488bae8b33166448e414d829a2472355cd9512391aa66bd891c8d4f361448e46a594de2472351ce8912391a863488ec88d3f356448e469b9a82247234ac97912391a36691891c8cff24d448e46679cee2472332ca971239198e504891c8c631a4476346219b72247230cc9e9123918166de891c8bff25a448e45e99aba24722f0cd5b1239177650c891c8bb734dc48e45d79a6624722e8cbbd1239170e63b891c8b6b30e448e45ab96aa24722bfcbc9123915f655e891c8adf1a4456d455f945624722abc9ab12390a7614e891c85430a8448e4297852e2472149c29312390a7e14f891c89f313e448e453f8e8e247228dc6a3123914663a6891c8a271d2c48e450f8e7e247214cc29912391426350891c89ff1b8448e44fd8dc62472276c6910dd513ae36f891c894f1a444ae42a78d220a9a152c69105491296348874e85531a4415444a38d662472250c6ad1239126e355891c890f1abc48e44718d52247222dc69109fd114e348875288871a4437444418d221b9a21ac69109f9028615b80a1057510565fc87b2881b012458f440b8e1e30b2203c6cb0ec9008650880210d0d0f861f480fd03ee04ca1edc8370e790ede01c82c68743027c287439b88e6107a1c4c57306e21d9a1bbc5f301b50dce736813f133d0d46030840505a10bd62fa82f4811f1c9c04787608693172c56a434789b2134c1c689a2867b134c26c832b8732268a18fc585012a1b943c58d690a750c5e2348cdc861b00a406043078f42260217ec15f0e3907ee0fd8dd285f303f40f7813285eb07cc32342f18bea29fa174c4d909a611f44ca42cd8f9e1f12165c0e715c90ad60008046850f0fdc006810f14060f52137c27b18120b7a135c439083d03ee2d785ad01f6291a06fc0df14a1099e03086e3059900c6018855709d9093e08885c084971364268822b1345091e6aa8d56848708ac26c41cf87920f140e78108847f1bfc129423b8e5a0a0434f423986e20af2113c7a11605083e1a38702840f13d40818ace83fb079c2dc812083eb04042c585b116520f24543827b050609fc0e98b9109ea010c689885a83970e8c5f08e1a838f1b546f48d871712035c04141bd8d9222920d4c4411169069e1b8835d12f906962c2878a834711d46d5416f8e4a2ada0aec9a315c1056e06e8c6e82871d64512410d8a6614dc38f40ff821a039c0a740e98b1628042d68103148d03262d785ad020a2e42058c365038d02965968c971725023e3d887b7065a335203ec29104cd01de004802d024a2c82034c3ed10d1018e03188c307e222aa031c3ef07da229a028c22d1cda0142029c3f307a500fe0e28e44805f000448180d501ba2a6c45e40259ba21cea009c1011225000600980011241004e1f7801280370e8c71340138396006c00988f7085622f2009c1cb0036109c0098127117a07f406e842f11b6009424489e113c600fc4668c4f123e00bc48c84b106a60c3424488bd0e8a15bc599823b121a078c59a8dbb0dbe15fc04c403f87ea02c2012c01b117a03740fe801311d600944668c4f123e1b4c6f48c9115ae33245a8810117520c7c4898d2b1231009600d88eb117a03740fe80130556009448c85f509622b5c09c898d11f2192c07e80190a0e0a1c7494025803622f415588eb01ba07f4009802518d212c456b813906be03d407e80f90202201c489862900ee00fc62b87e312c60f1411f8b86807f00fc48685c307c1009600d88eb117a2b5c48f80f502020094489402f8912208c3e689d50f8a1d1453c40259c9e0c5a00dc01b11ee072c01783bb041e0bec0c284270026127c09380631232082c03488cd189e1b4c2588c0f11ce0d4c1ad802501ae01f409b80530b162d0c62c889b100a096423287a3111626b438a407d81ae0acc158804915d201f404186470c96167c307853d176e15dc34488731a4a1fa416e83a90495020e2f985ed0b3a05b203ec805100e222c3f183a908ca19e465a8e0880a7014c6e485eb0be617b42ce81c102ca2edc343816d04721c1412a8960804b082c00984b106b6239c6078133004a162c07f8c59101e2ce444d4025841604cc521801309620d6c4738c0f189e00046d6802501ee305c60685f30c9215dc43988710fd2311c751402597a2290c041880b100a163c442886f004901a613683f5077203543ec8899134d018e00d88f7039600bc1dd820f030a109c00981270c72018c4668069189e1b641b781ed03ea081c05585eb0bfe17f429c86ef00fa29a452e812f18c60af434284e709c2328a03ec6d90026313c10381f506de18e417d89130c5201f40978c63081e0af4688885b10e2201c19c82810ec220cc27b896480fb2dc42d085a715261e643ca858d187a01f4517890d0b8e16ec27784f9123a1a74140827d170501f6096840f180101a648f8e4d0346024c11383910b0e02ac0ae840c80c7072c00d802f041e0614213812704da0fd46bf83b912761f641488a8904a6) (ReplayFast.packedGroup 6 0x284c48f88f7120622b448683950dca1f3421c806113760aa42538da28117000c1f383e90c22022c4e6878f0f421e7c46688ad121a23dc2a184e10da22804526868b0d0e040c00e88d68117000c045810587ce2332045c61109fa3a7c3db84ef0421000e5f68611124e27343db89f9020a040c3c8879f0f3a1c8c1e285ad04ee0ce42778697094215a435a86430116201404880c919aa1fd441a85450a221fcc02580030515022e30889cd0f3e1edc3ce8927020a27e41e283390f2216b434b856904ee1c8c27784a10d6a022c6938baa8e73029c321408b811618444e687b7122e1e443cf879d0b5a15a427a864310b6217443588970a921d9c39c4303857a0c0c1bc49198fa608bc26b49178c22234a0b0c3f9072a05843e984d082c31f4c0b0409f8266027c09a49018fc21fd239ec73d0ec51b5608080fd0fde2a4442e86d491e7315c46583c501f209ec3f1417b8e3e05ec04c45a581c213a42d2881691cf26f468e43e584c22dd2097c6cf07ca37a409782b704b237943f488e704721fbc479858d17a217b4095859f173a0f2a479cca90ece3a443b0412f87ca239c36782391bd20d741598bd311e604bc5e8829b07c2069a097c3e5025604bc04183c90796191c0e98d1891cf0f9436782391bd226f447382bd04b20d7447fca911a26201a11cc043047123ce2c780d7186a2f441f0897c91cf26f415f82bb06ba0dc413d8a911a1e3472472c7d318891d5e278867509c232145678b8b0d321aec4ff850b03a20ce4502875700490d262c7894080a30d2408b8051154d19fe14c8d890cfd235e389870b11ad237e36884e10d0e376c3478bef0f2a19e400e80d90b3e1fc42f885f910d9237627f82990bad23662cf85a70b1a163c0708ae911af096c4a048d58d0e038406c8bb68e9f039c087874e8233043c0728daf0232026201dc37100760afa362c6c509e21a623eac3f308721a0c6b787d5142d233e4d1841e8e6b189c39a48c984ee128a2f0c9590bc1230e5dc864a863f0e5c18f48bf99320afa359c3e304be1aca45ac60912e618a2458c26309ca1a2a452c3ff09a2134c0eb8994913f112c25c84b702ae056407a83b31a8e0f3244ec3b305a1058656e823105d1057e0af8161128122661ff84d109a608744ca489389f611c2448c325063a02bc4d943219d5e0c8238dc299145114ce29985370e351b9e2e38668887f1004373434788e610fc1f9834709a21f54541488986fe1e2243fc21d0462026243dc5810a4d21a62c3867090a30a0c024840d037a2d3412e835506c62a423ffc6e50ffd091e04982469097045c1fd822f02ae017456e8a48908b179c31a48158b0213ac2e384f90fca2054339852715be00aa3f2c7d3046208743f2447b8a821c52108c72308e1027e04f821087af0fec1eb8dc508f60932152c56b13ea30ac13d8b26849b0934152457b8af619ca421c23115b920f61f38c28873b025c1ce471981ba0fc452245fb8e3217ea1e0c79707821a7241dc5830a4120e62c5873e906f134c26c847d15050dde2b685108323188c441888110ba21ac279816e805f20dc35c805304ee0a441ff8d7f0f7e36cc489891f1cc206446b386751272003c392869d005e36645e884410a0213cc42d837710d520de1ff8d7f0f7e1f3c1ca8b2f151e34c448981911b6624e445e8d631057365c48648299b3a2b7414a8052904f160c118867080bf0fd413482911476362456e899500be0b1a40ac4f90b8e147a404c66d017a19a2400c27101de2aaa3ffc5810f191f9604c8a170a7e1e2a24cc5cd045e19ca002c005093107d61f281f483970f940e546c9838a338a206c6c9081904f6202813c8e330fec38c44518856114211dc6c304751f3637287cc8fab076c6804759880a1d62127c5cb049d1b8e11586e285d30fe41744051812a014231cc6390fa9173e31c85ce8bab18e42ea42338c7208ca11bc639046d180631c86008fbb18e43ee45898c72162231ac6390c6918ce31c86328c0718e430146718ce22462335c66b123119be33789188cdb19b448c46698cd22462339c673123108b61168918846308c448c421b8436246210ec21d1231189631289188bfb17f448c465d8cba2462117c22f123117262e489188b8f171c48c45cd8b9a246232fc65f1231195632a89188cc3198448c46598cb224622c3c5871231160e2c189188b03160448c46538ca62462327c64f123118ae31589188caf195c48c462d8c5a2462313c627123118a631489188ca3194448c457b8af62462111c2231231193632689188fa71f4c48c465b8cb624623e8c7d1123108a611489188fb70dbc20347d789f2121a3e6c3950e8d1eee32586470152340a2ccc4630b311b9e21d86e68f7310045f5413d9cda0a5409e899e8f530e1c222894e8df313e467841078df2041a3bec6e51ac91a0634082bd00861fba3bcc269052613fc69a475984563ae23a9c439049517fe27e85fe8e9f0fdc5908add07a91d3614c83f915762b74352474b8aa6153c2944747880a2aca123c113048d1d1612f8b6c8e331c6410cc219142d1cfe2588c230955093e27c824e8e6f10ac71547358fbe1f0a396c35f08aa12c2228c45103e212b238fc9a308411c662fd84d108f639b2380cadd09ad17ee1fd85fa8d7f101426183d9132918f639586bf09e233dc31e46f58ae22d2a375c3fd0d49)) (q (ReplayFast.packedGroup 6 0x2d3a399c4f909451bee56e84d08d9313e42dd46c38b0213ac3f2431f863e16b234ccaf711b5159e27585dc85af1d9c197875e80bb160402e423b8e660b5c37d41178d861cac2b685730ace1fec11d8ced0f6e1ec4140878f0f221e7466a869910d6045c657423b8d861cac2b685730ace184430a895f0cf62e04647823a887718542358c1719621b240ea438f871e10ec26a47bf8bfa1efa24cc58109311d2e06e8a688a43375447342a993760aa2284c5530e96142429047bf80fe14e21d0c22f0fa2135a08bc613139d029e05383a080bb15143384051822e0fec6e287bf00a2017456e485f8746118c4fd42df86520b7a13ccdd70516201a085c10b141e207433e827d10be09e2498c67d04fa350a496c46b1902347468643819a3a0f2c1c083c88deb0e3c46d46cd80921b345b086f50a2122c621d88da834710ec0d144f18516375c729438198ae3202182c67509c2139c06641498cea22c433a86d10d1613c436889ff171613c436886750d320ce412d804b070213c433a86d10d321a1c28581490e2631b41828ac0923b0ad43ab491b8e161c4c43548b18da222c22cac5950c951fee3068ccc8b2b1764324420d83f20834403404b89c2012a182c5b103a2387a025c6750da21a2c343825f04c6096c3858713060a012c43587e30b2a1afe2f6859e841738ac47b404b841608343fb804b0a221904261c59f0b1e16344a044af86763a5a182c6750da21a1c3458309060a096c131825f096612bc4ee83ef08961afc27888cd0c76130c47546bf8d7e39ec3fd8834922f1c4c38586d109c2236247cc58d0be2167a388c36b141502a639584f310c2217438889eb0ec202a42b3880f08d6335a388c7090e22323c666886691db1c3c3af45998f421662460cbd1128122d630580e88e8f259c20f4297852e1d1a44bc1f708d6225a390c5cd045e0562082c721020a0f22396c1ff07d231fc2f3c6d307d20a0c35e8b8f1bca13cc42d88f30fc6315c19d82590792028436a41e38bce078c319463f87c607e422b84b086bf162c3658a0d07c6139c27488b30e5a11541af87610ece0ce431f83c5074a03a2459cd03019105be0b7894090b3230442c489781fa32c430a81d49027000447c8c170fde204c40d8cd30b3e168400f8ba690f7005400e82ba858b0e9c6f740ff932a0b1407f47398ec21ce43af485786a60af2422c5810b9a19c241dc3a718051e4e35c89fc8c3f1ec43d9846b0c3d13263e984d30f2613420c4c58b0b9a025402e84c9031205623f9cd7d077102ee05d84d08f9b076404c4793843a285a2d6c29909fa16b23c0c7d30ffd1d3e2a385410a211ce60548a808e371a9455083d28e0309dc4fe82988d7f1a6434e833905111a6e14f84eb0fad1a5e2c0866888b313f422c43cf8b9a0f3a349c2ad0ec117462c586110ba118f60898dc48c0f1f4c43f84d6863f2b7425d831e8b9f0a6427e80530b5b0fe423e8add132a2ae2109c6e50425164e1f68e1c8993026472f822d10763b6c0ab43cf879e0d2c04c8e5f099115a61fb8e80882f049c02383f7135e2482208c2771c010f664358d1e842701842e6887a828b10443c9841682330ff448981450b96046421a871a8233244c26183fd0426298414a80e70231084e489811707fa269c0078913022e0ff42b4821307b115a648983fd052a28a21ecc8bd0ad217d41ec8913056a045c2e288b5124105162d6891307fa164c08b8e83028a269c542800e8b5b244c1fe80ef1d05164e2618913022e0ff40ab806100b628a414a82990b2602622b4c4c31226045c1fe85c914520a5414c8569154e0264017859383d210d4586456980b6132611681568987290448943d9805a240a08cc3fd1d06172408b811901a6364c0f085e7108a271c0c043818e1e1a1a1b9c5f5117900b63a7893900590ba623e83d8827b1724489402f80c217340ab402d805e00b41fe813d0ad2135c1488add079e3ab4590413d805a00bc1748393096e26da017c381027900b61b98295005e00b4261810f0522385a017c02d06e60a5473683fd005e055a261ce6d07fa1d6450e815286e70ff435f82c7005f016c56e89b6805b0dcc2c983fd005e00b43e985cd0986133c56e805b08820b42016c4c3099200bc1b983fd072a022c56e805b058e0b4414883cf0f02053c569802d0e9e003a261c393098626da264c02f06e60ff4267847f0c7100be2c983fd099212ec2d680610b9a1df416382770c721efc07a802f1402182448f88571acd16b61fe84bb149213242e787d112320ff45248593123e2484486863d1225164e1fe82990d36164c163805b0b85164e3a789388ad30ff4163813d00b61c022a2c22d04360262281c22d0b0619c222cc2930fad0f0e2c08672877b1f9433743798b9a2c2a0d4c5810f05040e2c981030b5d022e20285028007000c30883bd0c222ca4001846308b2022c0d4844b140203d41e1890311ee22f44568ca7131e08841df80ed080224e412a814f06a6181c466408b8c22000c082846908d6162c2fa8ce106f2167c1458643011614f466a879a877b0ef45004503872a133a1dfc4011c2906a61df843903510efe45988ec87030e0473643798516162c2cf850301910a2e39c864684230acc1bc825d169a1f8a082c799077e16ba045c78f0d263122001c08b00060fa41f183dd0c220eec0828c851856) (ReplayFast.packedGroup 6 0x24de06e8c20922f222448c47bf830a1efa485c5c90cd523a621a85c491b7238469488e88a2f054c28b814e91a7285c48c48c5922e237a076c0d501da294c45e437381aa03b41b98a6891731d5c46247718fbe1dc445c47358e6a2482464c2851c111aae39186aa8447088c45e43418682054a45dc05b127a358245cc6731b5219c245bcd2d12c504d64b18134916b08246968138914317340308d3f0311226e2a2815902a6016c50e4229845222f21edc70f04be02c45fc8c1f08ca0f6c1464891915a244c5ec88f69113127c4c2432b8fa60cac26448878c82144243ec38d099d1fee3658a5718be376a3d1c459049e003a2f3c0ef00ae05622a3c8b512810246048887c89331e8c450440788ae25f21e7c60b18b90b2e1fb82ca8313062404c433d81260622158c3f7082e332c1e78a2882871f4c24c40058cea205c44d8bfb08ca0ea413e82590b1a29442a38b73000a275a08bc6bd07ce050c508403f87e21ae43958b2d022e1fec140840713d60dc415887070e1a335c01f897c839b1b4c1f885e705060f920cfc1cd033d0cae4d182310679092e21c88870656092a443c4d30432092a167c00111590aa615482ce91070e8c60b8c3e90af163c06c85a090ab238400088a8860b13a4182408397a61a3c528868b0e1a020c33c84c281bf13a406f46cd89c21b320b4c16911b50e3e1c788da90a3222446d43218642236a21fc43f11b50d1e1a388da873b224446d42fb85f60e72423cbeb11b51ee63dc88da862b0c5446d437b86f6236a41bc83711b51ea63d488da8c0b181446d46218c42236a346c68d11b5068e0d188da821b0bec086482385f6252203ec07d11b51f9e3f388da904335c446d414b8296236a40ecafd11b51ec66fc88da8eb736ec46d47539bd6236a392c82311b51c5e17d888682fb0bec0be46f793c6236a36ac2fb19491a0662288da8a5f22ec46d44af966e236a252ca8311b511be58788da88c30bec562437f86fe236a224cb0711b511164e988da8883268446d44199362236a206c98911b501ee03d88da80f301e446d43138626236a172c2e511b50e461c888da86fb0df446d408985f60222177c2ef11b50bb617688da86330c6446d40818102236a175c2eb11b50e1e1c388da84eb0bec13a42f785f60bda204c95711b50c8e19188da810b021446d431d863a236a192c32511b50f0638b88da87170e2c46d426d84da236a1c6c38d11b50efe22488da8743232415b4355944e37ec07a8b5f07810b562d08795129509760218c9484af2fe41aa8281095e0b520dec4730d4100f61f882830d8e379435e81bd04ae0aec0508bf9007a1b546fd83c918ae0e8212bc2831bca097412b87e310b60efc49783cb0d3a040427943bf84ae0a0c6f2825d0fc60cec1d083c901fa2a441b1868087430cec42a885b00021e5c1d1869d09e62ca43d781d308dd06f61418049081a21440de8b4d04ba37ec1b183550fd200fc3f7431b81ae2ac2181c43908061d4c452839313450b9e45c88da859b17243364279869e12920c3c2e711b505a60738afc82cf0b1c1648061088104b618d88da818f1634306879f0f621cbc60286c104f22f4435f828b0c8e1fbc410801f030e031c3f4889b02cd00963ce895a80270e8c14186c707ce289c2258025002604b41df88bc825b0f9c58a890280270f9c58a890305060f9c3638b450ad60e8c1e48a2708c2004c01281270bea0844162887b0e4a112c35e8723025a111446d8bd5123e1f3c3e4860905160b346138b730fd104b6012840107ce1b1c5a282830ad60e8c1e48a2708c2004c09385f50422035407a844b162a1af40b483b910ae09540f682b7025a242a166c46104ba095c3f4893706c6309a108ca6917a21684669881d1036202c4418623051505a601284010d8e0a0c00983e707460f2407a8a270896035443d82c510ae0ee40f68255056e2dcc45b402585060f9c2b58921004a22b2096c75b0c95009616686c70506004c1d183e7144e118422583c90ad62d1458a84090d7a1c8c6f288d30f921824096828308c20e8c3248e3304220e840488805100e0094423886f104214bc3d186f70aee05a402483030831234e1f383a3144e112c35e87231636004c1f382831bca1b1c1d18a2708c20f245a28b1508121af448187cf025a0e8448f42118086234c5c2412d8d7a0a0c36383e703da08240968091100e0af415d884704221d6c32185eb01550e8614182390c9233cc3ad8c670da90b361f38b1512060f9c36380130746289c230844b05060f245a286bd0e461c9445681ff18fe0e84166891e8e4b0f9c141856b12410e860ff82830e4a08e449286d512fa15b42ca401387460f9c513844b05060f242b58b150d7a1c8c1d0892112861f24314801311590e861f382830ad624841f38b150742240a49fc365127d0e861d183e7144e112c35e8723162a0a0c4a187c90c520f2407a86090d8e08bc4898c85080224341d085cd06a6336a4a1c7d1120524fe1b18024927b055c0678158927708bc20088e591ca236a49bcc67057a1fa469387ee926b38fc3244857829e133c01c885692170adc050832d10910efe223898f077e095460c484981222a921bac4f9090e177413b8723121502a633a872b19ea24ac3fd84f30152218442e884917ce1d7c3b0857306e924ce02388aa91cf0d9466347b78e1e))) (q (q (ReplayFast.packedGroup 6 0x19ea031c3dd00c60ebc1c241ad835a19c20d9c7d30bf608bc23f8add08fa161c33885e30c6e3a0c57981b2875f1f4c2ac893b03d6048a1c2ccd9120507ae0868af2835b178c5794123845e111c26484d9070a048c50b415d83d606b42f28af280c70bdc1d7815d00c622a44b2810d17b50ec623f87c6875f1564579815d00c60eb6475832b888e2592189c58109d614a217bc3f111990a8e3728df5103a2ab4206412d801613244b2895d0fa608a426c8395070a285c091812c82bb0f9c1f488a6824707a402e8cdf15a20ee2005c7d3054610e400585371b9e2b840ae887f08ee161c31b81230ce10a8e20083f302590a760d780dd115904b647588ad11ee1f3448941238802174c32c865d0ab21f4c21c800b0a6e1bf4570815d17ca2bcc25e81ab0f161474060400b8ab217ac21c832b0fa6092c3ea85390bc6179457c84250e3e11d425e84bf08ee161c33881230ba60a74096800b00aa0bdc18980c0853b034c06a81af94d2244a096c00f1bea0baa059c78b0a4e0a742f180b30b0219842c38659025a13541d684d6825b268c1a5849d03ca16fc44940b3853a17943c58603088e04b42c480b3017a06dc1d884d8825b23ac2f187850a4e259c0d281af021a04b20d7c9a3069612740f286190006244a096c603088e135426881af075e04b214ec78b053a0a8c1a58af30c02111c33084d4853b1e2c14e84710bee18042c086610b0e196427d809915e6111c26a81e50b7d149e3b887c10a4e152c582878b0f86178c2fbc6010c9d152e3e087710a95149e3e087710a4e2c142a5ca1709061f12293c4eb0f821dc42f582770f8a1f0c22584790906178c50b8af30c0208a4223862909b223ac1ee83c5074623bc47844df89c2097c528402b8a3e00ac29340718e2617dc03884df0a9526a6202822109b12686403897d12362fba0d2c4eb0349125e3d0841b092e1ed24cec5cb08b502c612f86d307e209746f4870f16da0d9405887b7145a11944bc8575194621cc5ff80f70fd1266e5fe86d30e1e0d945fb80c71729263e30480f50c3106a627581a8803f007c00a837693170bbc29b8821083e07840bf498989121f124b9c8af05d60c540bc8424927f0d4c6a3492183c61f1a473c04917ea290a45ec1751041227e28987c3094618a427d489b89ee27fa42cc2771bc916c62c58b910b6109e63e182790f8d20264db848f01311f7e24887c6890b286c24247d1878221423d3c7490f891b1639187c10cea1b12119c7c310121f1c3368749133506160c28232846f061411b40f3830a03ca301c1850c0502260c2808882ff06140bf4181830a06020dbc1b7117906ee0dd88bc837306e445e43bf877e22f22fec5fd1179085610a88bc80f701ec45e41af835e22f20dac1b51179020604088bc81d703ac45e40f181e222f20d9c1b31179089611288bc843f087c45e4221844222f221ec43d1179111e22388bc81cb039445e4085810a22f20bcc179117906b60d688bc835706ac45e417182e222f20bbc177117905d60ba88bc8c731e9c31c449d8f4e127231ac7a70c69114e3d38452892b1e9c24a47518f4e1d4231bc7a70c6d1f2e3e589208f871f0c49047c78f8e24823e2c7c512411f263e489208c5b18b449047cf8fa22482289c5131241122e2458920891b1234490448389062482240c4811241123e247892089231244490462f8c5e248228cc519124111e623c892088ff11fc49047498e9224823a0c74112411f063ef89208f7b1ef449047738f822482244c48912411dc63e78920831315140c444b5896a227a066c79501991b6636c8858804319d401047658ee61dc225dc469136912de25d84b6877b1f4c1de432f865e24fa357c6d90d5d0f5e01683d680ef00b403b46d78bea1d92226c3a308990dde36b83768cf70ff444d423b8cf608ea3dbc6cf0f6d238636788e680bb173402e45098a9e142235fc58d0d7d0c7e23f831e8fe70fcc3f9467f87c637fa1fac3f50cfd229613689728bcf100c2f34781872a1e02425c439114914ee2e6884a8a071734281439d933a0e721cbc3970a750ba61fd82e88f732f6c3dc43ef87de0fa4470410582020412139c3e304e5261e33a870f06d20f4435d86870ece07c42738ca0889f2b2c6744335866a2d721adc35b089e12a24c0c7230c4f2c6c490439f8c4e24820d0c0b7073d06760ce81a100de057a05dc3f300a602ec1ea476581ba07fc0d0444d889a0f12320c8fb102619045cc87650de21d9a4bdc6cb0b4a347442c41c98392262a381c2ef0e0525e629e85410d1d18a63148920929f0e543e9894e92ef039c73540c78bda031a1b1c86b06c62fc464087b2829b0fa40a6497397b60e1c09642db8fde25f43f482db07562f124b7c96f062a0e1c29982e692df0bac0d182a704a525ae38286ba837f06fc45e424b8802092a250c53f0696128240ac7d3102912de56e84b70b0e1e324b4c5c70c4a19c24b2c3f30fa61a0c42184c892c31614739474792ce1c0a1bac3750fae112c3a347bf8f7e22f24aec4390655256e2068387146604b2414c3f9105125661678902859b189416646e78c4a1b9a3e6c46300350b6616c82db12810a861e983d505421f3246bc26311ad255e2a285c91cd1255612f8da492a709dc56447438b9218ac50f420f8e86083a4a7c22f15dd252627384e91885250e33b870b0d11) (ReplayFast.packedGroup 6 0x17ac123840500121e040d981af127506ce50b87d3045e13642f5893b121a231422341af845e1f4c0318395080a135c0048781121a07a40f2815301aa16fc0abca4d1225018e3e988cd0da6097c13e822f035e0f741f388eb036616042e6853b0ce20a740f481e705d2018c0ab827706a600e415c429d8bc6285c31b84bc836709f446681af07ba0f9c47589650bd624340d982478b92388448941b3845e1f4c0048247142e234c0d984b7160a13b428d8a290ec906be466812d030606ba13ec8ad05ee060c45682f7025a23340d7c9551219060e0968009030614d429b8af3035e17344ac88ad0f02233401e83ac835f060c29a853715e616040968009053a09f422d82a30f0206ba14ec5810dca0a7422d81af0547240c4ac82b5044627cc3148670853b1b9446685810cea1ae414e8903035f1f4c466825f0d7206bc195878911d60d4c511429d84be16041b088be835f1c8c3a08141056a0cac48141838b0204b433a86b90bd61efc0c181af0e4629dc277828104fa1b943ba88cd0282097c45f836112060fcc25e42818b9a171c14e427d95be00aa0d7c5eb0012060c3df812d0d72215c4f985810cea1d543c187890dca0d4c466825f129a169460f82b70e2609f414089410fc608d444a80dd0e7622b453b85cd09de22fa0c1c7bf0b0204b400485eb056a240c3e98781119a097c15a89030d7225344d2870b0e2613a442b81830f120d4c50b8a25056e23ac13b827d05d21f544a088ad126e23da0c1c2b512061c8c2298141069a0d3c029412d801217ac09687c10a1e0ad448187d30f7e2314486858109d620543c0878d122623341a986d304be29a406a80dd115a100415f80390e4104b600485eb025a0ad448187d30352243423b86d109c2167c2d3858d0b1e235c574412d801217ac4f981a9121a1384059ca5d07de244a004c161036a00243ad85590a721bf424a83af119a1c144a680b28013058415a80090fa6240a004c00902c20ad42f18903092a08bc422400982c2002409682c28013058416188ad0b0217f429b80090ab21c142f580dd00160ebc6f888cd0b02140435a84eb035e28444b48de904b207b409c85a1055e31320b0c00b13e60a8c28e852707821c140b0894d092a16044f9878b06a6126c13b86d3078200240c14161892a16044f988cd090a18b40b045278a3a0f0424a870509d61b944a688cc8a3b156429c44958bd61c1423bc90d0da2138462043ef8c521f0a0a3c8eb107a23da096c0b30e0a051a059c705025a02cc27f83ef08ea0f021f7c5590a7204b42ac8df512761c142fe81eb915a243406e8ddc825b1f4c00585590b0213ac3c586f5102a04345798447025a152a059c00b0fa611dc0f583f307de1564059849a88ef1c141f7847683d70fbc3e9800b0e0a07ac3c584778dea11d646686df121907ae3e985590efe198425f81eb0d010fbe3e9800b0ab20ffc1ca84bf0f162bcc33085371bea1a02031c4011231002e03183ef08020ffc1f9876d0dfa1dac3b487230ab21c144568539028217f43e087e5001603744b484199bba24321f7c0630e4625641fb84031206050415a87c0858724cc10ec0011205018e37e85591bea018c10e82a797b6259210ec90312b21dac38282b50e921f043ad85e300ba051e35d890c80c71dbc37e87690ab2018c0a3815d069a084c4ac414780c6051c109885512061c8c00082b5114e06b635e87c0828f1c8c0a0853e80c71dbc37e87690e461564031834d0a7e05740a040638ede1bf43b485590a8a018c0a3815d8a3a0b220a3c93b0eda1bf43b585590e0a051c33885e30a71051e39185c90b9a06d43e0856f028e1af435d88e2828f22e44634141919a1af447540639276018c15381b50f81018e13b854512761db437e876b0ed2156428e841900b6026403183b9171a050432681e7058505063b6876b0e461564338814102ba12543c987c080c7337c0a381ac801308741ee87690ede018c2ac86fd0a3a0b241a680091bea084c240421d843a1f4c1f7421d8ab211d410e84771bea24ea28ecdf504d911de23a855908ee14e4151c5e30f85087623a800900c60f742ac821d0fa60e5428e887f0cc21e2c1518df506961ea228ecdf511c911d6004806307ba156429b8475043a1f4c1ca8af3097f08a422384d888eb15640318537001211d4240ced1120511f62418481013111d623a894e87df11dc4f943af8dca16043e98982863305640a785c9024908761f78ec31155084e43f88e4836b0ad4481416193e61f0a004c2130012048631d890280130ebc109806307ba15643e9839502c212f40048add08fa12e418f8587036a08fc21a821d0bc6193431b81210236170211fc4ff05320b2210ec06302c20f7410983af001212e456e85870fa619c40da831f0ab210d40908d930ba504860908291001d06d61ca8559114606d40f5831882430f74591800f0d0208fc6fa4009872a1f4c26b86070462087414a89991dc20b1c03280091052048225ec7d308fe135c30386530e921f2223acaf3088d0ebe12a80630ab21c141368df514222372109c4750426018c2f58119005a11dc24783ae88eb084c03181190b5200b41ee864d0cb6173427d86a3121a3b3c23a84779dba240a23ac48f0922026450d805b05a21da43e1421380c604642d483dd0d4a116c109890d12d61a921d7ca6901aa)) (q (ReplayFast.packedGroup 6 0x240c48f836f0da6088c0938cdf077e152c28085cd01a20954130825907720fdc475802b037e01ec0d588f704920e8c5a2801309620f1c07a81c30aae23d448987db0ece162c07486f10e1a1a142cf85d907b100ae66f83bf0a9614042e680d104aa0ee41fb88eb044617ac3df807f024a1c143428a5d1226077c32f82e508862e3c277802a85cb13e418641df8c5219c41f785610e461f6a092c7bf19be0efc1dc83f711d60dbc36981270ece049447b824907462d1425883c7038623d2068c3bf19be0dbc3698223024e153c38283df057e0adc3df803904ee06fc0dc815100f6020406881df146e003c04c82e504a50f7e1b782bf007205640a883f701ea23ac1ef85130e0623dc1248a6a8a9f0dbc369868f09ce13a415f87671a5a1ff22a5c3bf19be0dbc3698223024e1bb448684e104ca0954130825907720fdc4758487037e01ec0d588f704920e8c5a2844d002612c41e38277038623d42af4487921a13842f587bf08ee1bbc38684c284cb13843698da514a20adc57482770b3e121c2af85eb09f61584314890a803b13843688ddd0d1e1a1c5f7801d0cf21f84417826489db27cc16281ab09da161c1c8878a858b1f044f9862103561cd434c853883570efc2a5412599be0efc1dc83f70b9a088c0c38973058a22f44108e5f001e06ac0a88037024a136c31485bb14b613e22a5c187058a026229bc66d02a218a45a04527869e123404c448b89161e9a0d2c771034a0452292c3f908e622c422f8d9b10fd147623f83f9154621fa089c1130949137e316805c891f135c26f899488df1f3c24742e980f606fc0db817902ea180423782e905d6003a287c4d9097b134c24184a488bf0e1c1fc84ce88131c14204437d88962e842d6405580aa00da133c83710860df2085c10b0c3104ae09584bc8487285c121417b880210fc0d186391cda05ec23c887c83830e8c030835104ce265426382770382053c07a8acf079a117c5c840b7816e3a2a1a0c22f0b9a0d0439045058ee21004223822109a613642418a1689e31dc43e4862d11a50af668e82bd097712ec42444e38f8a06b639181ac89bf18b43e344dd888e061c16284a50132089426a44bd8086346470d409f813e2ffc0994335866a125a1bac4eb06e9125638f81710131123e3e0878b0b0e045205dc47f0175118641b8215044a129437d4459844a02621bec4d109a60df443f44238462330a034c40307aa15a424880691a362022205c06905950f6e24783d28783087c04c848f05410e0e3a087d085e712244b842c5891a0b120c3c48b030d0b16457817108410a7636383e705060b1443d829d09e61a743cb867d19750a7642d886118ae207c0e7428f8d8213c210dc5850f1104f60ff8646827707fc4b6411588fa0a72077c6dd09bd01ce039813d123d01ce039890301ce100c077800f19be035409d81151226162c53485a30bd6136c09f8a4d121904fe489822f0d9600b42e68061005e03d40928acf03ce13bc335866d0a4a15843e784fd0e5623b209dc6cb047a17d44c68a6912262f442d0885718e204ec486830508b104ee2fa8a630ada137427181f312821ca4384875e822b01cc48180e7127203bc0078cdf027a247c09d80318b9208bc2018061005e116408a899502ce0a3c04c85830dc60224018855b0b7219aa09ec0731206100c1ca813e8277243406a82f280e7337c15a840301ce24e418080ef001e0354039813b027a23ac48f86cb06d212cc1008e65130e1c3c1498ddd04ce24320b9c5c90c5a16f209eccdf01aa27cc09f8a1b070618b410d805d121a231427085eb0b4619b42c5813c827f039c49c8cdf01aa1df448688c509c21b442f88a510b46163c46b8ddc827704644d382910b1628ec09d844b058e0d4c39f407380e623ac1b98118808f011c1fb840311d61acc4664047808e04fc1e740478772011c47b8df7040a0f040b9413f893e3364240806108a604fc1ea89c3029d04fe35c811901ea044c50084230c26182c205891e80d304fc10f8aa6808f0f6c47586b90096243402388cd06c201a412f8504808f049c023849f00c2114c25984ab03da112c0a783d302261c0421187230fba1f12229c35306d21df448f43db802623347168e2f06a6247c3be83cf809624321e0c4030602081402583d10966243448f83530ef901ce06a8cdf040a17d40718be90966115c22a8367101601cc2d088250bbd0c06213842f1a89055635c840300c2095449c826d142226944a180c301ce1c4c2748155128a250418083a5119105561e0814f02aa07b42e583cf12250f0607a81111226182c50043ad88c21f2a1ccc80b1baa010c07c87eb04f6096415d40718ac601c2124c24911ed0c36289874709450ba603c85590a9e0c3419242b987b62382008c02d119a0fec2e1822b08fe0b0c48f83650136049c0298ccb1b8a09dc14f891301ea043c007801104be1b4c38782b9183e252c34787b70f2a14f42b685af009a182c48042c387321dc426b429d8f821dc43e240eb97b628dc1dc40e588fe1f3c26b40ad8cce0fec34f8875106e0a7432d80ad001e020407581be815b199c1fd80e5029e06fc05685c2853b054c6aa829c854700b43a288cc830f061c20f429d81ca003a14bc2971cd909f643a807b0102268c392800f02ea1c7a123c67508b622fa0d9c2691dbd06be0048781121a) (ReplayFast.packedGroup 6 0x247c4f9874900fe08ca0b9c6d100021c3c1b483d104e6237c22b844e82c3088c66f8378825b240c0158913025a0ff40608149040224320a4c50109c213ec0a482990d46128c48f8723033104b624088eb080601cc065890d0b9a01841bc8d3d03da088c2a2842f07a2247c4f985810e921212065c9130a02138427d8149025a247c36280ca825b1c3c71788df0ff637dc47b40d18f8213fc3c540cb89fe11c2064c0610b9a3394017407992060004456802b120601e431485a90b920464573848111d603244f9891f02a209b420180cb121a018406881c30c5217245738b8d030e211c3a185450132003c2c182eb062a223433540d18056100c31485c915ce240c213842b025a211c47b8533062a003a065c5a9023223ac27088df11f21c14383870d10d604b43588e65100e07c422b84ac8193172431480cb123e03441f780c90e921f0404c843502e5032e2d4811911d618a42e48ae702a209b420181df02c224340308503019623dc215819682c316a408c88eb09c2237c47c87050e0e1c34435812d0d62399425681f1100d04b620184270856211c47b8743001e0dec17340c9845a21a203ec403019101e6000807913e6247c456807d07fa04642c586cb02a203040ca8e85031501f6240891311d609b42018151025a064c486806103862e340c383b9108e0624073807c825b109c215812d0772211c47b890d01ce061c0c4807d801e12343924079800222b40b083fd02a2090448f838b018215140bf809900b6161c56982cb00fa01e40074241832a04642c583fd0d963a14060818b8402243427088df123a293447c859f0e0e150c35380d901c2062c4a088f7089605b412081448403151408c83fd11410656213842b04da0bcc47b417f8c5a1f7a0b0c481122623ac0bf891f01a22434368816081a30e2c2e6858101a21ffa0bfc1510eaa09b4201817f032624340308195038723dc0cbce2b127e11320cacb8d030e0624316848d0f8d064e73286b10b163a1427088df032a23e43838407095905fe201826d084e10ac09683b911ee24340738543030e262c0c4862d04f10586362891d0d1a1cd43ad415184da100c092c3bf1a89041e3658756819718a41f785270f8d032603085cd09fa1e8c27c85dd05a2179c0b9834281830a541ed409799be26141dc40678556088c66f898506f100ae01588cc80bb13ac24d402b92060004456890307da240c015805d13e6247c04b86290b92030412f870f14221b2403340c1812e18a42e4891f06de1b3c06082b111d61cdc4df88f70192107c3e580cb0d9103262e4862908960d5436440c18dda243427088f911be1c1c38680c11736164c35881f1089625f4665845511d5030648688df0e1a1c1c27088f917ce0dbc213842b11ee061c2a2826504c2096426187e9032e163c54c4097923e0dbc3678001122620e4046809717361ac40f88195121a032447580c11cca1c8c402886f106503261b78839089600041fb80c907a60c9c13b8ea50ff21b62060c44b04922e340c380c10ded025e48f891306de20e42258001011a162c3678427085604b447b890d030e107c37b85cd0a8a03245a080c1012e1c8c06587610fb6158433585eb15f22bcc284859f00721a1415f40c987ee105c0c440c196821f2c04bc5450b9a18b41cf8e5f02a205fa02ec9030056032448f809707de172431487230e921f040a08b0d00ba10d204bc6d31226030448685cd0b02025c083816104be0d8415b82bf04ee00e4123812482c303444284107835a1d2447583f7031103460b0875b073e19a2060c6d30182162c74284e1149a1b1452e88f901b203840c9816d04b21fa443981a909520db415985790a210306213842f085623dc0c38545025a24342c080971cbe0174068809906fe0e7c08380c10ab614e2064c0c9038618a42c981df88961f1a0e1c427085e10ac2e488f7030e15140ef40c98da6032471e872311fa06a622587c4819306a41b781c30a020004489858b107212cc22580c907ee105c1ea83d3031203d41a68a010c121f22064c20108960dbc4758e651d4a1f1c3fc86090db20a0c06441c38856109c2e6891311ee20e40c3844b0f8e151437b86090c5a0e7c500817f1cbe03d40a8c0e702a106a648681a91736065448941a9921a244c096c4e1149a065c52e41258f8213ac18985d7035215546fa408d8e1e097c3698bad129a0afc60f868f08ca0064046819b0fc617c406c8234811b1fdc44a804d011a028c39e41078e8218b432787d0812f025c26f402b870a00aa068c5cd078502ce1a9857e805700ac4ac40818da6284423280fa8057233401582230102240c1b089f3016617342c081830ce502ce12f86d3121a255409687c10166172427d83a0816727cc336857b0c520e7c27d85e10a7102060158903123e1c3c12f812700ce14042a740678e1e11d2015c8cd0446240c01589f300ce17342c086730ce21efc316838280cf0efc66f89f304462434270806704aa0ee41fb88eb035a13b403f88f7049206fc6da83a3078a021439a8277113e14e2033c90d09c20efc66f89f30eaa1b4c11181271b4a29443e082c511ee01fc0df81b900f6020403380b30b92244c27d8a5d175a152434587970f1e19dc33c84a318621c5413b85d9111e222c22682b71402206c40682df020d02ce0ac83f70a6d01fe2f580b28057)))) (q (q (q (ReplayFast.packedGroup 6 0x10c40cf40078da617d42d288570106139c5e98d8718e2284423280070fc6250441a87f7009a0afc15d835d051a347430782f4806f0874466890319b20104481803703da00ac4ac83f7082e01741b08a9d1aee12c421389df0782112c350405d8da6256420b83f703da01743aa808511ee021c2fa842b12a2215c2d2856508a2192c5368c15089634ec40383d30fd2213413b825908ca0ea470482dd08f5021e1fb812507820a1c51b40858912023448a8a3680831eac01b81ed0056240c47586d300820d8412f86b3183e0244258844b08aa115c3e586091cba0b82020c8eb12b2021c3aa81ad008206b436981ed171a02dc04d821f0bea215c4ba85a50c96021422581d308aa107c4038d1d05a6315c29687e2810f25640f6891f0fba313c2258249016e1f1c043821e816f2e340d581d7046d00de4818cd9006d024639187c111c2247a01bc8cd006e240c01586d312b20fdc048836104be0adc13b83d3089612244ef84aa81230fdc3698089024a17d410285a510ae023447b8951085611441ad844b0966341c4038ccb07a61f8c489827704b211941d48e09135a1bcc3dd408d89122e344b8408987ee095451b82cb12a6380202ec95907ee247c3ee836f00ba23dc0448c65024902261fb8255146e104415b405d8912332c49086f6806f240c4e88037120600ac3ee88cd005623ac36981ad00ba0d8412f8c1f057e0adc13f890f0112112c22b87cb0c123974402880f0fea2e64494804c811309fc1b08911096207e447d820d1a3a2e6446580c50421017601588eb035a1d540448041849223dc33f83a31b6a11345a283c704ee204c020805d121901062f985ed0da613840488bad0d16023433b80411a4a1442048c2ad055e221c258408d89c205b40628b8681131b4c01588eb035a02242fa820512ea192c304808508961f2a042c5610bea169442b82050eaa241c2588353010a243404687050a821e1c2bb84eb10e2315c513408d988211942738216810b361c27082ad147100de48189d10056240c01b88cd123e23ac0d686d3010a0d8412f8c1f056e09fc3e287c30896182448884b111f621e45cc89290c8625e42bb408591d606b40d488eb035a02144ba86090f85021647581ad12b20efc0448cdf11ee0e8c5a283c7102617ac0dc81bf010a1f143e181e103c618bc249875b041e14e2044c3bf035625cc1c880778fb20ba201bc02b119a240c367836f11d618fc01b870f0332097c3598943141a2fe4048403791d61d5403b844b04922e3401b80870f8d01de1b787550b26313c2138205006e23dc1d18b450c820f1a01bc95919be061c0d5897300f60ba40db81bf034205d40bc8601001e154c51b803680b71b2c48f402b80561f3c046805b07f21474072812d1329016e015808d0f9e23ac0cb805b00ee05fc04488ad016e244c31487c6816f1f3c44c83e902020fac3e480b703da21fc26385190e920d3448f870f142209541db8136816f1f3c08083eb0f921c8c26b8353072a247c365870f0ec6158433785eb0e9502263e7822f091d01de02d802b017e023202dc1970056023447587cf089611e4241847d11ee265421183a3032604145ed80770c52016c45683e9078e03e449b818b00f322b406e890d03d6235c5c3405b91d6016c2e484b480ef1f3c23e842317b604142418995032623ac23c88f7074608c422589131c4e22b402d80c9016e243403c80770112161c48f408992261c3c08387c31be60954163851b05a101de11886e30cde01dc2ad808880f3244c5ed8483132a064c23e82310f9e1dcc32a81c30f12247c387807883271b2c0c9891e8387265456980770aba02220bfc7cf045205fa0cbc02b07fe0232082c483132a1f3c25f40bf8f9e1ea205bc4051175023601587cf011a02dc1d888cd0f9e02fc47540b7816e0234466802b0c1218a4489810311d611fc1f98eb107a9040e36983f1183e097c0808103020a16cc2d7827b05061e542c8894b0d16246c6c68cee816f00ac3e78161011a233401587cf11d602dc05fc0bf0f8d065648985c70d9a243205fc6d3089611e423e88f701360e8c6f48436816f23ac46683f10f9e18243168629094a244c08089270206112c0b980b7017e07ec0f688f718fe072a0c9c6b50d7211ba0c5c5c7104d02fe3e780b710fe22c40c340b797b61352046c02b0f9e023405b88ad11d608bc23f83fb09ae02fc48f8063031502fe3e7847f07f608bc26b875505f6014c6658dc5067e244c07a8099017e064c1f5867083271734151890c8317234c278862d0ef619ba0bfc44709a502de046802b0f9e02dc0b088a882e708a443a84d4816f05cc015408d8056233445680b7011a247c0d6840109e102de45688cd02fe00ac3e7848308fa023448f8063035a285c2c381430f12243438286de811b05fc4668365115a02dc1f3808c816f00ac1dd87cf016d05fe01588ad02e72f6c3e7822f0802143a0b0cbdb017504b631683b0816f111c1148cdf08020ee425f834109a6208c56880b7063101fe23c84dc80fb0fec230407989c2162c52688f91d0a2352039c285128100ae4818001115a01e4481802b025a16a431485c902322b9c24088eb00e6243403f891f0d96100c49c8161060201f473286b1130d01fe4f981830d2d01ce2d4811911d612042e4862915ce1384201893900e60c044ab832702e6) (ReplayFast.packedGroup 6 0xac0728771123e016c04b88eb01ff22b4387844707fe03fc3fd890c820b11fc35340ff89fa1404387844707d2011c388825504b6098c55580690fb21aac1ac409780020ffc01688eb088e127c04b825519be08840728771123e00dc49c80ff099e2db4225847908fa1ef448688f70eb22c842f483a301ea09dc1e640d187fe00dc3b887c109fe0e543c58115017a02e426c83b505a1011e38787111a962eb4347868901be19e4023835906720cec49740479522023402383c7038a16740e9864680e334f44ca8296809f00dc000802b0ee213fc3e0839501a215440d2878509ae1624086848316421d643e185b70c6500de000802b009e00dc082877100e222b408388f708f21f5427188ea820f0fc40ff8c7f129a1c2c389811d019501c6038810597aa247a038c4470ee202ec47582830d7a0f9c12f86b9115a253415b870b06a60cbc0388be111ed00de0278001005600dc48f81050097012c4564105805600040278037123e01be223870f0d7219d445688cd07fe284412a825b04c62aac38880d50fb21fec486805f11d60fa4495806d87c2023201bc771020e22b4466806d11d600dc08288f680db0e541ff877108fe0f5406084d703b2026441583970e0a06c477040378ee2041c45683e917c210b42fa80dd0dae00dc2d3806f1422096c0364107919a039622383ff01ca0e4c4ca847d042a134a082c4791095039622380e389a21364112847c819717d406e8857118100de0ff85f51b2e056c06e898d126e04e4274891b006d03263f1803680db10b40ff85f50dae03742738937033a2a4c036823b05b501c63b88479087a122c26a87c703ba1162027c0010056013c038890d17aa247c051850480e32334064891f0e1e1aec0384085893e111c04b40718056032448f870f000200b40428001093e01c2064c001009e00ac28280bf8146243205bc0bf09a2086426940a38bea2312027c0a317aa013a051c001009e247c3b880b711d611fc05187c4816f1dc40d6894d0e0a02dc3e2404f809e233205fc483048611f2051c749014502de241847d142e086a051c3fb08fe39b4161863d0131013e2808001005600b402780a3123e021635b870f0cea17d4508825b04c623ac620892b10ae139c63887e310b6201c17a80850c1e13cc0b740a380020184202802d072a1b9405b80010ee20e5420284d1076a1df2027c061080a00b4155849f0442013c48f870f00e3111c0d88096809f0e543b886e5016e135a00ac0d50bea0214344801512462eda025c6750d961c3c508825b0d0e0c145d440378fee2204027862301461912000c001120500560f68203031e053c188830f01ea0ca42d84001802a000401b802b017e012c53d88ad085e08141e7807107c6032466088e281931bac2258cb880e30da42178a6c809702fc0158015000200dc48f80cb121a012c3e0812100961b44217820514da0d5c1b380711762112c45686a711d6115c3e586090c8e19242f789451342250c27280c8819702fc0158015000210bc1028037079e13fc3e080e301961c14389870b11d612044ee83530f0e25142b0859481c7100c1fa86eb0182124473340cb802a00ac2fa8477017f02fc00a8001005610bc10285f51972112c3238981033102fe4ac802b006e000400a891f0dca1404217820500c217d406587130e1602fc1fa848111d6192c25980e308ae0412065c061123e1b9410285f501961f041fa848101c904161ab836714e903965d8844b0c4e25d205fc5f50d72192c46c856109b602fa065c6b91882136c3258561017d032612d8507152204da062c1e503b6053a05fc529133a148a05bc9ed055101a65488068811b258c47f4069808e34443fb8807009e26f2023c3e10269005648182cf006e00ac000808d123e240c2018cdf002a23ac08c80690b520524213890d00c21b941fa804708b609c449c840b0a99005666f83e3002a243437280b7017e09c449c81550f461f044898471093613bc13b8acf089a03d447b817501a502fe2018cdf0772114c6fb820a816f337c00a890d0dca0f8c20189df060209c449c81550f4605d43e08471016e244a00ac3e30806049c15586d109c2012c06586bf0b5202fc389870b1236251442d87f7061213dc528850d002a39ea05fc3e309c21afc3688c41175a2fbc2f982550602251205bc4ef185e034a046c9590056000401b890319be1d543ee870f169206644868723011a23ac4c489df016e011c37440b78806095449c8d6d05323802034c40319be0ee449c810f00d102363658b49121a100c66f870f1c5e0f8c47b8df707720954138815512861a3c3d1835f1225007627086bf188217cc00e404589c21aec35f83770e0e1c34022897c810f1b2c270856d0d7e0ddc285804509ee2d2c42e8be705ad021660b8613140101d62738c408003240c0008037115a240c015826d080604942fa8075123e052c48684e114a603541dc8a5d137e046433f88ea80eb00ac45680371206100c13681250bea08143aa86cb0fba33044ba864b121a182403a867f11d6046437489230c2625fc3ef870106f6059a03ac40304da049447b89bf0a860ee4073898b04f10176369825f01ba294427385f514ce07fc6488bd11286230a026c1910c31010640185f50da631c42d2885711be3104273807500821fbc1ae897a808317d40f9888305ea)) (q (ReplayFast.packedGroup 6 0xa4023844701aa1f645e8804f04aa097c1318007119a0e5402c88eb00be243435d8a990b1e235a02cc8cd047a1ae4000867500560fa444b805911ee01b44e4870b0f3a08ec37086bb013601a2027c7d9047a000435c80d517a219d422380df1b4a243402788eb07e6017c03bc1bd119a23dc1f8825d00ed013e000802b07d2225c02740778f4204745fe8257180e251a03ac307131e27d2039c7a108c6301c2b58cbd00e501b63f68941104a05ac38e40598f420e8c2318c0713ea0b6424b404f8002250c06f87ed1282209438e883b0f4205aa014c8ad008e111c00084010442337c1dc804f05560164475806b07ae053c34f802904e901ae07a8e131b6501660008047009e1b4c2238cdf08020ee412a82ab128600ac11082b507ce000c4898041008a23dc029890d125213842f585ed17321a2c0df884110a61e3c33c806b08660d8c18582b706622712029c3bb06e9013e2238cdf08020ee4110800d11d6000c02788cd1226022c49c811101a6054c0f081770b9618d4474404f88020ee44668913011624e408880d3164215f40f08098808f06d4000404588c62d141138cbd10c901066d28b8f053a13cc5e88c88806f16146ce402b8be61c4c03a401f8c1a17b4147400d805a2332003c3ff1199000600380010056011400683f1008e007c475847f07aa03d401b81ff13ed00de1f886d3003e23ac23f805304ee05841f2804707aa03d46ea8771123e2f6c01b83b901d609540618b1901062f4c15b891309ce0d746818a00806f0fc4369827707ca049c15580d50fb20a6c5178133047a25cc14f80cd03da33fc0b2401f806e0eec00f8771123e2f6c02088f712e606ac3ec838d009b0894174404787e623ac023803787e207fc63f85f501ba1c645df8b7105f22dfc486872d1a3a00dc097891e808f0fcc4758bdb003e1dc426584cd123e010447b897300ee06aa00fc8eb00fe23dc00f891f00830fc45f08b4507461b4c6f48013025e0e640fa827b110a00ec06b812b0a423474094809080772dfc14d8bd112fa2a4465b8bd2803f01fc47b88eb07460fc43698013121a07d40e68036802737a45a284e1038e012412c831b1b1e2a440e5400d800e0114000802b115a100400683e7002500360008007115a00ac200800d002723ac23f8dc5122a36cc1b980ea801b00ac0008007008a007c3698047115a17d42d28771123e1ee42008bdb00260034007817b01ce23dc1dc8b4504aa24a401d400d915a17d442b8401093e003411e80eb0fd21f8c06a884f0fee2f445f3804080270eec000802b000e01140238771123e22b43dc8bdb0026045c47b825502f625bc007401f808e1dc448f88ad08022f6c66f8125044203ac0bd88f7003e0f9c475847f1229007e06182550da602244758013168a00ec2708b87003e020a01dc6d317a6030c486824f1226162c4d688b3014200ec13d8546808f22b420086d317b6058421f80b711d623dc48f83e707462d1402385f50b4a215c63888831a3a1fbc40383c90fd2084412c8bfb0f4a066a023c0e3044212f2022c00700022f6c01588cd07fe0e1c40e826d01aa011c456804500da1dc448f805b1b2e243402683e911d611fc02f81050fe6117c06083d5131a003c0ec84db00b21ec40c286ad017a013a026cd97121a17d40ff8133177e04f407a81d11226182414d8bd1009901b6136838707fe2f6c3d484d908f211f41ce80af016a229437f895a808b233402388ad000e000440e83ff005603943ec8771123e016c02288eb07d2005a022c47f1475005e46683ff103a08f406a826d070e0f8400b8293081a0b2401c84fd156a021c486401787c22f4414d867512560114036802101be1c1c00b8b7d12f9011e01580070002207406a826d070e05443dc81690bea003c11e80470ee2294c48f805b121a01f44c684e909ce03342d04047870e0ffc5ed87a9008e1362048c573126901f627e835080db01f4104806c80fb04cc07c8a910fd222d42b9859517cd011e115847c806f1f0437a81a4802b21d403e401190ea0e1c4d44007812200ac02380150d9e1c3c01b80010bea001c45680dd05a9001e387825f024e004400383e711d502460158047002a024436d890c8123011c00a86cf006e025c456809107e20eec15c40918a020d94367870f04be22b447583f11a960adc0fa827701221ccc48940978056011c00a83650d9e097c01b80010802088466f801111d60f9c15b8277057e02442f48d04809f07f43e54047923e005401b8001009e22b412f802b008e1c1404b81c71219011e01b80010f821dc4015804711d611fc05d83f307aa1f2422381e70bea285c0d28476809f00dc000802b0a0a013c38280bf012f1dc427589610229013e01b8001005600444758047802a0f9c01b87c100021b4c12f82ab08ea13ac05981a4802b2334027891f00b6025c00080370056005408288ad11d620ac28083e903fe17d406e874b10ae011c5e883e10272096c13180c8809f03440004015812e000401b802b009e247c02d801480e3018427e807102b1005608288eb0e1e17d44628c4110ae243426d84e909ce31c4332891306e629a400a847904d610e42108aab03c609a41d64015921a018427e83ff132623dc00a825503822aaa027c00107fe00dc3b887c109fe0e5405b878b022a02f405c889d009d025e0008037020a) (ReplayFast.packedGroup 6 0xad4466800711a2007c280802b120622b400e8d9717b6207413687050fb203c4192831d04a201ec032840c8057001c48180ed1039007e00388d1123e00ac48188ad121a1b945ed881d04da0ffc69a8441004e368413b801f11d606cc56e87f3001d007e003800107d2007c2b587d912e623da015c14b121900763688007003900661498444800f001c00c87450032001c3878047119a0ffc46f84470ff500866f988df04aa021200cc007000200ac0108019016222b200cc047000e00845ea802b0802243400c88eb00a2170c489809501260622010c8cd0042011c015890d11d6173c33a8001000e1cac3aa805b0e1e284412d8b2d0d0e1d843af83590512139c1b588768043243446680470056000415a80070eaa016c3878031115a0fa401084fd005a244c0808b29006600ea016c8ad07d20eec00085c7005a01d412a88f708721be4555403187fe1c3c3aa822f00ce173403085e706f224f406a8ead127200c44898d4f14d2136c2f5813e80770fa44e084ef029900ce30e87af159e11a43b0836b172100b600380010eaa016c3878a2d007900ae0158001056a001c0198903119a243447585cf005a012c037403380020ad4003875500b61c3c0018047119a243431c8913006622b41f480a9112e1c4407f807503fe23dc6a4892510961c9c047844b06b200945c040338002000c48980070eaa18e40198303007623da00cc00706ca097c000875500b61c3c1f380b10f6e0afc3478979003100f62e385fe8043001c000875500b61c3c39586751422008449587610ebe1a1c12d836b0a7a15d465f808d10e211ac46540199a5a00643fe402b800e0d9412f80010eaa016c38780c70056266c2328c1f0d1e14c435787110f6e13a441f872f0e4e2e0417182f510c500ee00080070e56089a019c4030cca172c3d1803300e100d627e85c709f21be43eb83b9058200d201bc03b03ee2de2011c4f71696216c68888e680171f4c1ff8395097d001e48f800700162334369825f006e0bdc12e8023121a012427080ef175a144434580d715d21c4c2bc8679085221c2011c023006e001c00588cd0da600046f4825f056a240c03185010b02205427583bd122618242c581031402020447580f50e0a0fcc4b284b707a9008e003800b119a1b4c01b8001183e37a412f82b512061f4c33a803d142223ac38987d5065623dc3d08005126e301c4a0400b800e000415a890307fe25743e98395097e264c47b8037024e008c27f800b008223ac4b286a505322374354823f097212dc0ae8939001215ec08d85d28083243427086d101ba049c0008a5103d60bfc42f400b87fe25741ca87d30b021b0c1d787810e9a135c005853f0cde07a424e4023800e000415a890307fe1f4c1ca84bf006e03744ae88f7132601044758045121a008c027882902ad013e27080950c0e112c35c86750d0e2694389870b04b60bfc0af8144808b25941ff87d3072a12fc06e86e5063e181c26b899f132e07b407a813080831ae433a80010f42049c3e983e90746118c713891305fa1e6c2c680790b020ebc0c185c70e461a4433440378002001c15a89030fa622b4200803700c6048c0a1890d09c22334369825f08ea2944462871301c203642f8816c806f00043e9824b11ee1e84200822f0556253c0d78395005a111c0a18917006e13fc3bc804109f6128424e81e503c23ab4062805701a6003a020c5c9059a19b42f3862b001e06040738a70806f1f4c12588f7005a23ac1d18675006e380c4894037835e050c48687d305560e5448b822f0b920b34339857b0cda161c29c862b01321aec382820e800f001c48f40298f361eb41e240078052001c01b80070052037452980470556007c1f48041121a1d3447540418052001c155801f07d207fc2fa80dd14d2294c09380470d7200ac5e882f10c8e182402085d5086a16ec482404187fe23ac020882912250106000809b15762ee43988700806f23341f8805c805322b402380070bea000401488cd0146097c369890d0056307c46c84db006e23ac02889130c223314147828b0f3e2ee201bc001000601041f3891309d601142e584f911ee147c12587770bb900a62008001072a00b4014880111d6028c001890d12261b9403085cb137625dc0074029805a0e54200800111d6028c001890d122601843be85cb0766369a00fc0dd03fe17d474d4007808e111c0278059009e0004023801f088e00a4093800711d60fcc1dc805f119a208c0e3890d006e1e8447b839b1b3e28844dc86d50bb6357a01bc4eb0ba216ac489800f09f2159c73f853f006d017e3a689390d521a8c08d84fa800f000422383e90006244c00382ab0da6071c6f4825d121a2d6402988f6800f111c00388cd07720e5427f89390afa166447b817502fa1b8438b82250a6a18040dc404f8002011c00f802901aa1f6411e8779119a097c36983f101de294448684e909ce13ac5e88c1f10d6250442d84f51d3e244c34d87d710b223aa00fc047088e013c00f805984aa097c00383b8803f013c35c80010cea00a40158047088e037c6d28943121a016447583f30772007c49c8076803f0fcc223801f11ee05d4510401f80021ae44d289431b4a00ac3d0801f018625044a48b730b1609dc530891280b3111c1dd83e9007a01cc00388cd11ee0ee449c8175084a1c7c2538aba809f))) (q (q (ReplayFast.packedGroup 6 0x58c0ea402180021e841f98b710da637a4003870d004203545fd80eb098625042cb859b1226185c5eb80fa80431c340008bf70da630442d3823512fa069c3428c8a803300043d080090bd6002c3698de9121a121c5fd8a4a801f22b40048229003223ac00586d31bd2001c004887504fa008423280230bd61efc2fe848718820bbc18a88bd09b6233c3ec800f146e0152011c007001209f41148875037e008c06a84188043001c004827d0002002c18b8e190da637a443a87050042243401187bf05de22f451b83228047001c004827d0002002c18b8e19045221d415a8023037e0354484809e804703d407e8101032a155c48940218e0e1c34270804916c20c6c288875d0ae2103c01187e9023d0066000800b0da622b46f48009000e02ac2f58b7111d623dc4fa856b08c60e8c5f0822704f60cd2005c001056a002c481400d800209dc59682928017001c0048229077e003445688cd070e002c40e83ff04da133c48f80d50fb200641f488eb007635444b98add0522243403d87e70812377200cc00d115a000436580090452001c1df88cd070e20741ff826d099e03543ec844b121208f45c980250f661ed4302829300321c8c3978c0b18d623dc16484a300721e642c78c1109fa13bc09c8b83014e2432004c0290da60aac01080470002001c45680dd07e237a464880350a02009c48f86f50fa60a9c2c088eb05f200bc3ad803300121b9c489403383ea04041d38380805f1e343c484eb0e460502013c035004222b406e80290da637a4023802f152629a442b85a7046a036c02084db1956001c5ed80010502244c47580a504ce16d42ab84f901d603cc2dd80270cae16e2017c001004222b406e802907e2011c2f885f9005e1c1c01e8cab006500be2fc85f1000200d42808021115a037401486d307e232446f4802e806717e42f885eb0002008445680dd00521b4c1f88de9008e001c5ed8707007a23ac1338045006602ac267852f1b3e0d4c4898277056e1a144c840338bf217c406e83f1192221fc1188327054225f44988032808b11cc26280aa807b324418b82f912f900d601088ad01ba00a436983f1192237a448684e100922e245258ddd153214443a78259006a163c5da4035804222b406e80290da637a42f8890d1712237c12c8ca88053011c0038021115a00a41ee83e9007a00d4486803b800e000401d88cc806b008445680dd09c200d42d3403d923e0a9c4754035804222b401483e907ba0374023800717b6000446688eb070e09b44b28525123e23dc3d088df0e0a0c7438d8a9905a6112c3cc841b031a104a014c007008e008445680dd007a292c4868bdb119a0ffc0278007119a09b402383ff0002008445680dd007a292c4868bdb0d962a4c2d3823509d200d401488eb014a173a01ec047000e2f6c02288cd007a0ffc027c91f0992084c1a783ae807b008445680010d9601142f880dd008e001c5ed88cd07fe09b401a8d4f09d200a401dc8eb0a4a23dc1be871a8053001c46683870a02000415a82f9005200f426784fd1b420b244d182770ad623da01ac00704da011c1c383ff103a008445680dd00021b2c5ed870517ce0c743d8885d01e6033c02b8059099e112c01a84c1009e16b201ac8ad0002140447580350e5633d463e84f2806b23ac456800109fa00d401d891280b307b443f8139068a00e4206405784da0e1c1ff8bdb0f520e7426c4045804222b406e8047000e2f6c48680450da22e1c48f82550fa623340f587a907fe1c141ce88e4808b13842fc85f1004222b406e8047000e2f6c00086cb11be293454c87050e0e2f9c3c8885d119a244c40e83ff070e1ec407980cf008a23ac53086a9009f1cac380404590d6220417c861f16f61cac44d404180020fc464886d3008a0be45bd870708c900be23280330e4e1d7c3b0857506ba29ca014c1ed10fe04e419388b68043008402380071276247c02d840117b608bc017890d005201041f388eb00a2244c19e8a6915ba035448a80ea8083011c003893b00b6247c0108bdb0f721004017890d005208bc02789130b4a162c5348e8510ae03541dc872104aa022401c88eb057609ec0204029800e011c5ed84011276247c02d8021005e2434117802907ce23ac0288913067a015a014c047000e08bc20087b90bf217c45ed893b123e016c010802f121a013c489833d009600a4475805795ba371408984ce8053000470c802917ce219c23286770f3a20ec022402990ba081c014404f8b9a0004003853b11d6386427c824f00ea16ec00788f70c4a0c52017c4e10ff6012c383802f0b4e167c06a881115d100be27085f10bf200bc5c48a9904b20d22017c0d501b20ee412a816c8043011c006c00708022f6c49d822f00020034466881d070e09b42578ead1aa20084486802f00fa07944b7849c8043001c466826d17b608bc257881d1d5a35442258387001a000449d891f00b6008438282e7063a23dc24e825105da2e843a187510cc501060008e190da6010402240298b16000442e87e909ea19e41d2827b00523382025c0e11661011600089410fc600945e783711901010630b80e8807b001c00086750e5624ac39c403381ba07bc12280f7004a2502018c9a3071d00b63698001000e12ec2958049145e03e415e402b8da600043958a110d262cb200fc3c907960e9c496401d8002) (ReplayFast.packedGroup 5 0x205c33b800a801b000415a8903002a0eec006800100121b2c15a80c7002e17d40ff80dd175226346388a93124a1e6427486c100221c9c3d9846d066e0cb41998bcf0ec2032c3428e088023000400486cb17fa2fdc0638011056a001c5408bcf12f9005e0038875002a00443aa8009000218e446683f908c1005600082b5120600243658001018e00440068755000e18e447588cd07d2225c02b87a9103a005c382844b01aa1f6445a8025053617d45498b7a8023000415a890300321d540088009000e000431c834711ed004600080090d96003401f80c71bd20fc45fb8bfd002a00a40cd801104b232a42c780d707560e2424c829b12f900a6418880700860dc46194015800200243658bfd018e00346f483f10ad627d407c80148033000400486cb001a37a41f888eb018e225c18b812f04f6005406b83a7006d005613d80091a3a1fa45f38388801b22b400082b5001a240a008c45d0335003600683fb000200243aa80070c7201ac5ed883704562a9a006c8ad00020ad4481801111121d540048001000e18e4466838717b6207413687a909b23ab411589b3001a094a008c011002a22b2008c00100121b2c008804b0bea31c442b875511b61eac0638003003210ec18b8946802b000400486cb0022012c2fa88570eaa001c31c88eb087e0f9c47b843b0549004600082b5120622b400887550012001c000863900290066365801904b2066c40c401987ce09ec1d281ce80231d5400082b50012001c4818639115a23ac0088221119a0f9c013801880471cc44af40218d361a5200dc6f510ea298458c834b049a11cc56e85670bb601ec190400f90ea068c24a400b800e00042b5822704de2bb2004c0470016003c003800907ba0f9c47583f1115a337c09280eb021e0f5c056400f8036003c003893b123d006e00780090452001c43a800b0da622b46f4891f00361bd43e9802104fa05cc01888eb0896026c21b87970ea60bac20e87d9036d006e00586d3115a00046f4800f001208a4003887511ee247c37a87d302e61a0c22588eb028e22444798b590036205442d804309ee2d84486400f801208a40058007001e008c013c87504fa100466f81b702ea03aa011c0090452006600087550da60aac00388f70802337c092808911d638644fa856b060e089c2cc80f504ee182439186ed0a2a145c251400f8012001c0078019004308a443a847308921efc1f984cf04fa12940b881ba8033003c1dd800100161b4c4568de9001208a40038875015617ac3df8b7111ee1bbc1f987a117ee099c328865b00321404010802b08ca31046f387e30fe2139c11c886d100e119c5ff861b179a)) (q (ReplayFast.packedGroup 4 0x8c4364017800200246248d0b0e622e6200ac0010012003400e8003001622b41f9800f11ee2ff43698de9123e001c43a83bb055600444898013002a24340e38a2f15320964600401587e621d401087d9077203ac08d80d3003605dc3ad401392260004004800d003a2ff43d0800307e61b4c6f483f10776001c06a80d717f60ee40758a0f0fd2095458c8dd50fde112c20a4011800200247098a651745003e003800d123e1bd443a8009003a1b4c155847304fa367c2678225054219d431887528017001c006891f0dea21d40018009003a1b4c11083fb099e2b7403d89e5121a337c09281bf04aa17ac4164003801a002400e800b123e0004475800307ce244c007871903fe0374178872d121a04e44c6856109f213ac04e400f800e0024006801d0da62f6c00083e70bea10ec001891f0dea012c42b88ad054a100447b81a30dc239b404d84cf1a3a007c2258109078a315c40c400b8012003400e800111d60f9c00186d31226002c00788f7028e004c03a890c801f000415a8009001a00741f38897000e247c001891310ea0aac0078b7f005a0734029890c801f00240068007123e1bd443a80d5009a003a005c009001a007400088eb07ce000c3698007115a0884013840119be23dc07587a117fa2d1423189f5107a030c1528cbd0392) (q (ReplayFast.packedGroup 2 0xc004800d003a1b4c00283f30002001c456806b13720f5447b844b0f422ddc00887b30f6a244c30480510b8a243427784e111be142c5028d24800b001c43a800307760004004800d003a1b4c48f86f5001622b41f88de907e6003c47b87a117fa005433a8005180e1fc400b8013141e0a6c5e88b7f145e) (ReplayFast.packedGroup 1 0x20ad448180010012003400e86d3000a012c2fa885700060eec00383f10e3207fc06e813b121a191c09989130c12185407a810a800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2272157 : (runProg 6 (evenMask 217) (s2272157,get4 s2272157 0) p2272157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h59 h62 h64 h90 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u42 := (R (R (R Z4138 u62 62) u106 106) u126 126)
  have u60 := (R (R (R Z4165 u62 62) u124 124) u126 126)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2272157 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R u1 Z5 1),(R u1 Z5 1)⟩,Z772,(R u90 Z1432 90),(R (R Z2376 u106 106) u126 126)⟩,⟨⟨Z290,Z3752,Z290,Z290⟩,Z924,Z1588,(R u50 Z2547 50)⟩,⟨⟨Z503,Z4075,Z503,Z503⟩,Z1085,Z1818,(R u101 Z2742 101)⟩,⟨(R Z649 u69 69),Z1213,Z2054,Z2902⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3443,(R u1 Z45 1),(R u1 Z45 1)⟩,Z796,(R (R Z1496 u89 89) u125 125),(R Z2406 u39 39)⟩,⟨⟨(R u7 Z340 7),Z3854,(R u7 Z340 7),(R u7 Z340 7)⟩,Z961,Z1608,Z2626⟩,⟨⟨(R Z541 u67 67),(R (R Z4167 u62 62) u126 126),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1126,Z1866,(R (R Z2805 u114 114) u126 126)⟩,⟨(R Z678 u142 142),Z1234,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z157,Z3525,Z157,Z157⟩,(R u1 Z817 1),(R u90 Z1532 90),Z2450⟩,⟨⟨Z386,Z3982,Z386,Z386⟩,Z999,Z1639,Z2653⟩,⟨Z581,(R u71 Z1163 71),(R u37 Z1908 37),Z2834⟩,⟨Z705,Z1355,(R (R Z2220 u105 105) u123 123),Z3257⟩⟩,⟨⟨⟨Z187,Z3651,Z187,Z187⟩,(R u50 Z880 50),Z1565,Z2476⟩,⟨⟨(R u42 Z458 42),Z4035,(R u42 Z458 42),(R u42 Z458 42)⟩,(R Z1047 u5 5),(R u50 (R u42 Z1726 42) 50),Z2680⟩,⟨Z609,Z1193,Z2011,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u71 Z745 71),Z1400,(R Z2299 u173 173),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,Z776,Z1447,Z2382⟩,⟨⟨(R Z298 u69 69),Z3757,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z938 u3 3),Z1592,(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨(R Z515 u3 3),Z4109,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1094,Z1837,Z2757⟩,⟨Z654,Z1220,(R Z2059 u103 103),Z2909⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R u65 Z64 65),(R u65 Z64 65)⟩,Z800,Z1502,Z2414⟩,⟨⟨(R u7 Z344 7),Z3943,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z969 u67 67),(R Z1627 u160 160),(R (R Z2641 u113 113) u123 123)⟩,⟨Z547,(R u7 Z1132 7),Z1870,Z2810⟩,⟨Z685,(R u57 Z1253 57),Z2170,Z3225⟩⟩,⟨⟨⟨Z161,Z3551,Z161,Z161⟩,(R u1 Z830 1),(R u90 Z1543 90),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z398 1),Z3994,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1018,Z1647,Z2657⟩,⟨Z588,(R u71 Z1171 71),(R u37 Z1913 37),Z2841⟩,⟨(R u7 Z716 7),(R (R Z1365 u59 59) u155 155),Z2256,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3666,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u90 Z892 90),Z1571,Z2482⟩,⟨⟨(R u90 Z472 90),Z4046,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1053,(R u50 (R u42 Z1732 42) 50),(R (R Z2695 u114 114) u124 124)⟩,⟨(R Z621 u5 5),Z1197,Z2026,Z2886⟩,⟨(R u71 Z751 71),(R u60 Z1404 60),(R (R Z2325 u105 105) u125 125),Z3322⟩⟩⟩,⟨⟨⟨⟨Z35,Z3413,Z35,Z35⟩,Z782,(R Z1468 u157 157),Z2388⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3816,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z945,Z1598,Z2594⟩,⟨⟨Z523,Z4142,Z523,Z523⟩,(R Z1102 u150 150),(R (R Z1844 u44 44) u164 164),Z2769⟩,⟨Z664,Z1224,(R u57 Z2076 57),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R u65 Z68 65),(R u65 Z68 65)⟩,Z804,(R (R Z1522 u26 26) u62 62),Z2427⟩,⟨⟨(R u71 Z363 71),Z3963,(R u71 Z363 71),(R u71 Z363 71)⟩,Z976,(R (R Z1631 u64 64) u160 160),(R Z2645 u123 123)⟩,⟨(R (R Z568 u44 44) u140 140),(R u7 Z1141 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2817⟩,⟨Z696,(R u122 (R u90 Z1330 90) 122),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z178,Z3602,Z178,Z178⟩,(R u65 Z849 65),Z1556,Z2464⟩,⟨⟨(R u65 Z424 65),Z4002,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1022,Z1654,(R u60 (R u50 Z2661 50) 60)⟩,⟨Z594,Z1177,(R u101 Z1934 101),(R Z2856 u103 103)⟩,⟨(R u7 Z723 7),(R Z1388 u89 89),(R (R Z2272 u106 106) u124 124),Z3300⟩⟩,⟨⟨⟨Z267,Z3690,Z267,Z267⟩,(R u90 Z904 90),Z1579,Z2486⟩,⟨⟨(R u90 Z483 90),Z4057,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1060,Z1773,(R u37 Z2703 37)⟩,⟨Z628,Z1201,Z2030,Z2890⟩,⟨Z761,(R u60 Z1414 60),(R u42 Z2336 42),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3424,(R u1 Z39 1),(R u1 Z39 1)⟩,Z790,(R Z1472 u157 157),Z2395⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3822,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z952,Z1603,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z531,(R (R Z4151 u62 62) u126 126),Z531,Z531⟩,Z1122,Z1859,Z2795⟩,⟨(R Z673 u142 142),Z1228,(R u42 Z2124 42),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,Z809,(R u90 Z1527 90),Z2435⟩,⟨⟨(R u71 Z367 71),Z3972,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z993 u148 148),Z1635,(R u60 (R u50 Z2649 50) 60)⟩,⟨(R (R Z572 u44 44) u140 140),(R u7 Z1148 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2829 u39 39)⟩,⟨Z701,(R u90 (R Z1335 u89 89) 90),Z2214,(R (R Z3237 u59 59) u191 191)⟩⟩,⟨⟨⟨Z183,Z3613,Z183,Z183⟩,(R u50 Z868 50),Z1560,Z2472⟩,⟨⟨(R u42 Z447 42),Z4013,(R u42 Z447 42),(R u42 Z447 42)⟩,Z1028,Z1658,(R u60 Z2665 60)⟩,⟨Z598,Z1186,(R u101 Z1939 101),Z2863⟩,⟨(R u71 Z736 71),(R Z1392 u123 123),(R u37 Z2278 37),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z285,Z3696,Z285,Z285⟩,Z918,Z1583,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z496,Z4067,Z496,Z496⟩,(R Z1075 u69 69),Z1799,(R u37 Z2719 37)⟩,⟨Z635,Z1206,(R Z2035 u39 39),Z2894⟩,⟨Z768,Z1425,(R u42 Z2347 42),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R u1 Z6 1),(R u1 Z6 1)⟩,Z773,(R u90 Z1434 90),(R (R Z2378 u106 106) u126 126)⟩,⟨⟨Z291,Z3753,Z291,Z291⟩,Z926,Z1589,(R u50 Z2551 50)⟩,⟨⟨Z509,(R (R Z4077 u62 62) u126 126),Z509,Z509⟩,Z1087,Z1819,(R (R Z2748 u113 113) u125 125)⟩,⟨(R Z651 u69 69),Z1215,Z2055,Z2906⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3445,(R Z61 u130 130),(R Z61 u130 130)⟩,Z797,(R Z1497 u125 125),(R Z2408 u39 39)⟩,⟨⟨(R u7 Z341 7),Z3866,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z964 u67 67),Z1609,Z2627⟩,⟨(R Z544 u67 67),Z1127,Z1867,Z2806⟩,⟨Z679,(R u57 Z1248 57),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z158,Z3545,Z158,Z158⟩,(R u1 Z823 1),Z1534,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z387,Z3984,Z387,Z387⟩,Z1004,Z1641,Z2654⟩,⟨Z582,(R u71 Z1165 71),(R u37 Z1909 37),Z2836⟩,⟨(R u7 Z710 7),Z1358,(R Z2221 u123 123),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3661,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u50 Z883 50),Z1566,Z2477⟩,⟨⟨(R Z461 u26 26),Z4038,(R Z461 u26 26),(R Z461 u26 26)⟩,(R Z1049 u5 5),(R u42 Z1727 42),Z2683⟩,⟨Z615,Z1194,Z2022,(R Z2882 u184 184)⟩,⟨(R u71 Z746 71),(R u60 Z1401 60),(R u101 Z2304 101),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R u65 Z22 65),(R u65 Z22 65)⟩,Z777,Z1448,Z2383⟩,⟨⟨(R u7 Z304 7),Z3810,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z940 u3 3),Z1594,(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨(R Z519 u3 3),Z4110,(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1097 u150 150),(R (R Z1839 u44 44) u164 164),(R u50 Z2760 50)⟩,⟨Z659,Z1221,(R u57 (R u42 Z2067 42) 57),Z2910⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3472,(R u65 Z65 65),(R u65 Z65 65)⟩,Z801,Z1503,Z2415⟩,⟨⟨(R Z360 u136 136),Z3945,(R Z360 u136 136),(R Z360 u136 136)⟩,Z970,(R (R Z1628 u64 64) u160 160),(R (R Z2642 u113 113) u123 123)⟩,⟨Z548,(R u7 Z1135 7),(R u37 Z1875 37),Z2811⟩,⟨Z687,(R u57 Z1254 57),Z2188,Z3226⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3598,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z833 u145 145),Z1553,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z401 1),Z3995,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1019,Z1650,(R u60 (R u50 Z2658 50) 60)⟩,⟨Z591,(R u71 Z1172 71),(R Z1931 u166 166),Z2843⟩,⟨(R u7 Z719 7),(R (R Z1366 u59 59) u155 155),Z2258,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z247,Z3668,Z247,Z247⟩,(R u90 Z895 90),Z1572,Z2483⟩,⟨⟨Z477,(R (R Z4048 u62 62) u126 126),Z477,Z477⟩,Z1054,(R (R (R Z1759 u97 97) u106 106) u114 114),(R (R Z2697 u114 114) u124 124)⟩,⟨(R Z623 u5 5),Z1198,Z2027,Z2887⟩,⟨Z754,Z1411,Z2329,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3415,(R u1 Z36 1),(R u1 Z36 1)⟩,Z785,(R Z1469 u157 157),Z2389⟩,⟨⟨(R u71 Z320 71),Z3817,(R u71 Z320 71),(R u71 Z320 71)⟩,Z947,Z1600,Z2606⟩,⟨⟨Z525,(R (R Z4145 u62 62) u126 126),Z525,Z525⟩,Z1112,Z1846,(R u50 Z2772 50)⟩,⟨Z665,Z1225,(R u57 Z2080 57),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R u65 Z70 65),(R u65 Z70 65)⟩,Z806,(R (R Z1523 u26 26) u62 62),(R Z2430 u103 103)⟩,⟨⟨(R u71 Z364 71),Z3964,(R u71 Z364 71),(R u71 Z364 71)⟩,Z982,(R (R Z1632 u64 64) u160 160),(R (R Z2646 u113 113) u123 123)⟩,⟨(R (R Z569 u44 44) u140 140),(R u7 Z1143 7),(R u101 Z1891 101),Z2819⟩,⟨Z697,(R u90 Z1331 90),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z179,Z3604,Z179,Z179⟩,(R (R Z859 u89 89) u113 113),Z1557,Z2465⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4005,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1023,Z1655,(R u60 (R u50 Z2662 50) 60)⟩,⟨Z595,Z1182,(R u101 Z1936 101),(R Z2858 u103 103)⟩,⟨(R u7 Z725 7),(R (R Z1389 u89 89) u123 123),(R (R Z2273 u106 106) u124 124),Z3310⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3691,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u90 Z907 90),Z1580,Z2487⟩,⟨⟨(R Z488 u106 106),Z4058,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1064,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2710 37)⟩,⟨Z629,Z1202,Z2031,Z2891⟩,⟨Z762,(R u90 Z1421 90),(R u42 Z2340 42),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3425,(R u1 Z42 1),(R u1 Z42 1)⟩,Z791,(R Z1473 u157 157),Z2398⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,Z954,Z1604,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z535,Z4158,Z535,Z535⟩,Z1123,Z1861,(R (R Z2800 u114 114) u126 126)⟩,⟨(R Z674 u142 142),Z1230,(R u42 Z2126 42),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩⟩,⟨⟨⟨Z153,Z3519,Z153,Z153⟩,Z810,Z1528,Z2437⟩,⟨⟨(R u71 Z368 71),Z3973,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z994 u148 148),Z1636,(R u50 Z2650 50)⟩,⟨Z574,(R u7 Z1149 7),Z1905,(R Z2830 u39 39)⟩,⟨Z702,Z1341,(R (R Z2217 u105 105) u123 123),Z3245⟩⟩,⟨⟨⟨Z184,Z3644,Z184,Z184⟩,(R u50 Z871 50),Z1562,Z2473⟩,⟨⟨Z451,(R (R Z4015 u62 62) u126 126),Z451,Z451⟩,Z1032,Z1712,Z2666⟩,⟨Z599,Z1187,(R u101 Z1940 101),Z2869⟩,⟨(R u71 Z739 71),(R (R Z1393 u89 89) u123 123),(R u37 Z2285 37),(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z287,Z3742,Z287,Z287⟩,Z919,Z1584,(R u57 Z2499 57)⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,Z1076,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2722 u181 181)⟩,⟨Z637,Z1209,Z2051,Z2895⟩,⟨Z769,Z1426,(R Z2353 u62 62),Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,Z774,Z1437,(R (R Z2380 u106 106) u126 126)⟩,⟨⟨Z293,Z3754,Z293,Z293⟩,Z932,Z1590,(R u50 Z2560 50)⟩,⟨⟨Z512,Z4106,Z512,Z512⟩,Z1089,Z1825,Z2753⟩,⟨Z652,Z1217,Z2056,Z2907⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3446,(R u65 Z62 65),(R u65 Z62 65)⟩,Z798,(R (R Z1498 u89 89) u125 125),Z2409⟩,⟨⟨(R u7 Z342 7),Z3868,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z966 u67 67),Z1614,Z2630⟩,⟨(R Z545 u67 67),Z1128,Z1868,Z2807⟩,⟨Z680,(R u57 Z1250 57),(R (R (R u42 Z2142 42) u58 58) u170 170),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z159,Z3548,Z159,Z159⟩,(R u1 Z825 1),(R u90 Z1537 90),(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R u1 Z389 1),Z3987,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1008,Z1642,(R u60 Z2655 60)⟩,⟨Z583,(R u71 Z1167 71),(R u37 Z1910 37),Z2837⟩,⟨(R u7 Z713 7),(R (R Z1363 u59 59) u155 155),(R (R Z2222 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3663,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z885 u26 26),Z1568,Z2478⟩,⟨⟨Z467,Z4042,Z467,Z467⟩,Z1050,(R u50 Z1728 50),Z2692⟩,⟨Z618,Z1195,Z2023,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u71 Z748 71),Z1402,(R u101 Z2311 101),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,Z778,Z1451,Z2385⟩,⟨⟨(R u7 Z305 7),Z3811,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z943 u3 3),Z1595,(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨Z520,(R (R Z4112 u62 62) u126 126),Z520,Z520⟩,(R Z1099 u150 150),(R (R Z1842 u44 44) u164 164),(R u50 Z2765 50)⟩,⟨Z662,Z1222,(R u57 (R u42 Z2070 42) 57),Z2911⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3475,(R u65 Z66 65),(R u65 Z66 65)⟩,Z802,Z1508,Z2418⟩,⟨⟨(R u71 Z361 71),(R (R Z3958 u62 62) u126 126),(R u71 Z361 71),(R u71 Z361 71)⟩,Z971,(R (R Z1629 u64 64) u160 160),(R Z2643 u113 113)⟩,⟨Z551,(R u7 Z1137 7),(R u37 Z1876 37),Z2813⟩,⟨Z688,(R u122 (R u90 Z1327 90) 122),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3227⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3599,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u65 Z840 65),Z1554,Z2462⟩,⟨⟨(R Z410 u137 137),(R (R Z3997 u62 62) u126 126),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1020,Z1651,(R u50 Z2659 50)⟩,⟨Z592,(R u71 Z1174 71),(R u101 Z1932 101),Z2850⟩,⟨(R u7 Z720 7),(R (R Z1367 u59 59) u155 155),Z2267,Z3298⟩⟩,⟨⟨⟨Z261,Z3670,Z261,Z261⟩,(R u90 Z901 90),Z1574,Z2484⟩,⟨⟨(R u90 Z478 90),Z4050,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1056,(R (R (R Z1763 u97 97) u106 106) u114 114),(R (R Z2699 u114 114) u124 124)⟩,⟨(R Z625 u5 5),Z1199,Z2028,Z2888⟩,⟨Z758,(R u60 Z1412 60),(R u42 Z2330 42),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3417,(R u1 Z37 1),(R u1 Z37 1)⟩,Z787,(R Z1470 u157 157),Z2392⟩,⟨⟨(R u71 Z321 71),Z3820,(R u71 Z321 71),(R u71 Z321 71)⟩,Z948,Z1601,Z2607⟩,⟨⟨Z526,Z4148,Z526,Z526⟩,Z1115,Z1852,(R Z2777 u62 62)⟩,⟨Z668,Z1226,(R u57 Z2083 57),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R u65 Z71 65),(R u65 Z71 65)⟩,Z807,(R (R Z1525 u26 26) u62 62),(R Z2432 u103 103)⟩,⟨⟨(R u71 Z365 71),Z3965,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z991 u148 148),Z1633,Z2647⟩,⟨(R (R Z570 u44 44) u140 140),(R u7 Z1145 7),(R u101 Z1892 101),Z2821⟩,⟨Z698,(R u122 (R u90 Z1332 90) 122),Z2201,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z180,Z3608,Z180,Z180⟩,Z864,Z1558,Z2466⟩,⟨⟨Z440,Z4009,Z440,Z440⟩,Z1025,Z1656,(R u50 Z2663 50)⟩,⟨Z596,Z1183,(R u101 Z1937 101),Z2859⟩,⟨(R Z728 u143 143),(R (R Z1390 u89 89) u123 123),(R (R Z2275 u106 106) u124 124),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3692,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z913 u114 114),Z1581,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z493,Z4060,Z493,Z493⟩,Z1067,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u37 Z2712 37)⟩,⟨Z631,Z1203,(R Z2033 u39 39),Z2892⟩,⟨Z764,(R u90 Z1422 90),(R u42 Z2342 42),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3427,(R u1 Z43 1),(R u1 Z43 1)⟩,Z794,Z1487,Z2401⟩,⟨⟨(R u7 Z335 7),Z3824,(R u7 Z335 7),(R u7 Z335 7)⟩,Z956,Z1605,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z538,(R (R Z4160 u62 62) u126 126),Z538,Z538⟩,Z1124,Z1864,(R (R Z2801 u114 114) u126 126)⟩,⟨(R Z675 u142 142),Z1231,(R u42 Z2135 42),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z155,Z3521,Z155,Z155⟩,Z811,Z1529,Z2439⟩,⟨⟨(R u71 Z369 71),(R (R Z3978 u62 62) u126 126),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z995 u148 148),Z1637,(R u50 Z2651 50)⟩,⟨Z577,(R Z1151 u151 151),(R u37 Z1906 37),(R Z2832 u39 39)⟩,⟨Z703,Z1347,(R Z2218 u105 105),Z3246⟩⟩,⟨⟨⟨Z185,Z3645,Z185,Z185⟩,Z876,Z1563,Z2474⟩,⟨⟨(R u42 Z453 42),Z4016,(R u42 Z453 42),(R u42 Z453 42)⟩,Z1041,(R u42 Z1723 42),(R u60 Z2667 60)⟩,⟨Z602,Z1189,(R u101 Z1941 101),Z2875⟩,⟨(R u71 Z740 71),Z1394,(R u37 Z2291 37),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨Z288,Z3746,Z288,Z288⟩,Z921,Z1585,(R u57 Z2503 57)⟩,⟨⟨Z499,Z4072,Z499,Z499⟩,Z1078,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2729 101)⟩,⟨Z644,Z1210,Z2052,Z2896⟩,⟨Z770,Z1428,Z2359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3384,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z775,(R Z1445 u124 124),(R (R Z2381 u106 106) u126 126)⟩,⟨⟨(R Z296 u69 69),Z3756,(R Z296 u69 69),(R Z296 u69 69)⟩,Z935,Z1591,(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨(R Z514 u3 3),Z4107,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1091,Z1831,(R u50 Z2754 50)⟩,⟨Z653,Z1219,Z2057,Z2908⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3449,(R u65 Z63 65),(R u65 Z63 65)⟩,Z799,Z1500,Z2411⟩,⟨⟨(R u7 Z343 7),Z3940,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z968 u67 67),Z1620,Z2639⟩,⟨Z546,Z1129,Z1869,Z2808⟩,⟨Z683,(R u57 Z1251 57),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3211⟩⟩,⟨⟨⟨Z160,Z3550,Z160,Z160⟩,(R u1 Z827 1),(R u90 Z1538 90),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z392 1),Z3991,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1017,Z1646,(R u60 Z2656 60)⟩,⟨Z587,(R u71 Z1169 71),(R u37 Z1911 37),Z2839⟩,⟨(R u7 Z714 7),(R (R Z1364 u59 59) u155 155),Z2254,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3665,(R Z190 u67 67),(R Z190 u67 67)⟩,Z891,Z1569,Z2480⟩,⟨⟨(R u90 Z469 90),Z4045,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1051,(R u50 (R u42 Z1729 42) 50),(R (R Z2694 u114 114) u124 124)⟩,⟨(R Z620 u5 5),Z1196,Z2025,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u71 Z749 71),(R u60 Z1403 60),(R u101 Z2317 101),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3390,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z780,Z1456,Z2386⟩,⟨⟨(R u7 Z314 7),Z3813,(R u7 Z314 7),(R u7 Z314 7)⟩,Z944,Z1597,(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨Z522,Z4140,Z522,Z522⟩,(R Z1101 u150 150),(R (R Z1843 u44 44) u164 164),(R u50 Z2766 50)⟩,⟨Z663,Z1223,(R u57 (R u42 Z2074 42) 57),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R u65 Z67 65),(R u65 Z67 65)⟩,Z803,Z1514,Z2420⟩,⟨⟨(R u71 Z362 71),Z3961,(R u71 Z362 71),(R u71 Z362 71)⟩,Z973,(R (R Z1630 u64 64) u160 160),(R (R Z2644 u113 113) u123 123)⟩,⟨Z557,(R u7 Z1139 7),(R u37 Z1885 37),Z2815⟩,⟨Z693,(R u122 (R u90 Z1329 90) 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3231⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3601,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u65 Z843 65),Z1555,Z2463⟩,⟨⟨(R u65 Z415 65),Z4000,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1021,Z1653,(R u50 Z2660 50)⟩,⟨Z593,(R u71 Z1175 71),(R u101 Z1933 101),(R Z2855 u103 103)⟩,⟨(R u7 Z722 7),Z1384,(R (R Z2270 u106 106) u124 124),Z3299⟩⟩,⟨⟨⟨Z264,Z3689,Z264,Z264⟩,Z902,Z1577,Z2485⟩,⟨⟨(R u90 Z480 90),Z4053,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1058,Z1765,Z2700⟩,⟨Z626,Z1200,Z2029,Z2889⟩,⟨Z759,(R u60 Z1413 60),Z2333,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3420,(R u1 Z38 1),(R u1 Z38 1)⟩,Z788,(R Z1471 u157 157),Z2394⟩,⟨⟨(R u71 Z330 71),Z3821,(R u71 Z330 71),(R u71 Z330 71)⟩,Z950,Z1602,Z2613⟩,⟨⟨Z529,Z4149,Z529,Z529⟩,Z1121,Z1853,Z2783⟩,⟨Z671,Z1227,(R u42 Z2122 42),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z87,Z3506,Z87,Z87⟩,Z808,(R (R Z1526 u26 26) u62 62),(R Z2434 u103 103)⟩,⟨⟨(R u71 Z366 71),Z3968,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z992 u148 148),Z1634,(R u50 Z2648 50)⟩,⟨(R (R Z571 u44 44) u140 140),(R u7 Z1146 7),(R u101 Z1901 101),Z2824⟩,⟨Z699,(R u122 (R u90 Z1334 90) 122),Z2203,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z181,Z3610,Z181,Z181⟩,Z865,Z1559,Z2469⟩,⟨⟨(R u42 Z444 42),Z4010,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1027,Z1657,(R u60 Z2664 60)⟩,⟨Z597,Z1184,(R u101 Z1938 101),Z2862⟩,⟨(R u71 Z733 71),(R (R Z1391 u89 89) u123 123),Z2276,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨Z284,Z3694,Z284,Z284⟩,Z917,Z1582,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z494,(R (R Z4063 u62 62) u126 126),Z494,Z494⟩,(R Z1072 u69 69),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u37 Z2716 37)⟩,⟨Z632,Z1205,(R Z2034 u39 39),Z2893⟩,⟨Z765,(R u90 Z1423 90),Z2344,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3430,(R u1 Z44 1),(R u1 Z44 1)⟩,Z795,(R (R Z1495 u89 89) u125 125),(R Z2404 u39 39)⟩,⟨⟨(R u7 Z339 7),Z3825,(R u7 Z339 7),(R u7 Z339 7)⟩,Z958,Z1606,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z540 u67 67),(R (R Z4163 u62 62) u126 126),(R Z540 u67 67),(R Z540 u67 67)⟩,Z1125,Z1865,(R (R Z2804 u114 114) u126 126)⟩,⟨(R Z676 u142 142),Z1233,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z156,Z3524,Z156,Z156⟩,(R u1 Z814 1),(R u90 Z1531 90),Z2444⟩,⟨⟨(R u71 Z370 71),Z3980,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z996 u148 148),Z1638,(R u60 Z2652 60)⟩,⟨Z579,(R u71 Z1161 71),(R u37 Z1907 37),Z2833⟩,⟨Z704,Z1353,(R (R Z2219 u105 105) u123 123),Z3247⟩⟩,⟨⟨⟨Z186,Z3647,Z186,Z186⟩,(R u50 Z877 50),Z1564,Z2475⟩,⟨⟨(R u42 Z455 42),Z4034,(R u42 Z455 42),(R u42 Z455 42)⟩,(R Z1046 u5 5),(R u50 Z1724 50),Z2679⟩,⟨Z605,Z1191,Z1957,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z742 71),Z1399,(R u37 Z2294 37),Z3317⟩⟩,⟨⟨⟨Z289,Z3750,Z289,Z289⟩,Z922,Z1586,(R u57 Z2506 57)⟩,⟨⟨Z500,Z4074,Z500,Z500⟩,Z1083,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2736 101)⟩,⟨(R Z647 u69 69),Z1212,Z2053,Z2901⟩,⟨Z771,(R u90 Z1431 90),Z2370,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2272157 ok2272157)
