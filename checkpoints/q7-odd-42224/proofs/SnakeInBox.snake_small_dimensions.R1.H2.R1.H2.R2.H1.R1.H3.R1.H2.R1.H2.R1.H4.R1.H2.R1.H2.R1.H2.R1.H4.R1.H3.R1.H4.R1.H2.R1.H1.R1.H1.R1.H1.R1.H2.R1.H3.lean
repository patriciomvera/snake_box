import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1717823 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040452267) (lf 9298167940976811278492) (lf 3539301)) (node (lf 1543675923) (lf 1126004372998078634) (lf 16980484269) (lf 85772107743256)) (node (lf 88521223397525) (lf 12953567392) (lf 16980590828) (lf 100067638165556)) (node (lf 55528088969251) (lf 14027432081) (lf 3522857) (lf 647240))) (node (node (lf 10000375941) (lf 11879686289) (lf 1843297) (lf 3506547)) (node (lf 46732801187861) (lf 4362510365) (lf 1958065) (lf 138548666662936)) (node (lf 10805829783) (lf 55531042086981) (lf 140204511707358) (lf 12214362166)) (node (lf 30239724216359) (lf 1531274456545656852) (lf 3277119) (lf 16912449615))) (node (node (lf 40134926016521) (lf 12550856883) (lf 6913040483) (lf 3539327)) (node (lf 7822122132367603810436) (lf 69823350956079) (lf 2056403) (lf 10469818396)) (node (lf 53328528744465) (lf 1679555) (lf 3350935) (lf 116560715481146)) (node (lf 10994736881380318609451) (lf 16846135515) (lf 3195211) (lf 17046683750))) (node (node (lf 1695889) (lf 11437512784544503578662) (lf 7449976939) (lf 12886007872)) (node (lf 1261025489527685128) (lf 105015911309487) (lf 8523833403) (lf 835624)) (node (lf 8264866511433774596240) (lf 14832738445) (lf 3408153) (lf 139650862661696)) (node (lf 130304007577765) (lf 139103322218715) (lf 3473751) (lf 130304007577765)))) (node (node (node (lf 1597573) (lf 1450033) (lf 6510338139) (lf 3457383)) (node (lf 10403111059) (lf 9224227823600260169882) (lf 1957999) (lf 100065759117336)) (node (lf 121506840682645) (lf 565315) (lf 2089087) (lf 13087703092)) (node (lf 55528894308389) (lf 6107603027) (lf 3375413) (lf 819272))) (node (node (lf 73735) (lf 3691421747) (lf 53332689952801) (lf 3187075)) (node (lf 99516071190675) (lf 8389140509) (lf 1007735) (lf 98966515908636)) (node (lf 12819095707) (lf 6912811079) (lf 1148555359906676926) (lf 116560447045686)) (node (lf 56628540203047) (lf 1540295950055653446) (lf 3440961) (lf 14227898452))) (node (node (lf 95117487743109) (lf 12550824083) (lf 6913024035) (lf 10470088732)) (node (lf 30238650343447) (lf 69823216672815) (lf 137454121795762) (lf 12080021544)) (node (lf 106113677910173) (lf 1925327) (lf 3522821) (lf 138550948364346)) (node (lf 129205167038635) (lf 14698569883) (lf 3211601) (lf 129205167038635))) (node (node (lf 1695903) (lf 93696104730988573316399126) (lf 16040943787) (lf 1695751)) (node (lf 10805780629) (lf 140200551866527) (lf 16980598971) (lf 100067101294636)) (node (lf 1335331) (lf 663631) (lf 3522841) (lf 14227767363)) (node (lf 1062946280693907596) (lf 139103053766813) (lf 3375457) (lf 1062946280693907596)))) (node (node (node (lf 1597587) (lf 35737416572945) (lf 69825498701855) (lf 3244399)) (node (lf 15944596496403) (lf 8389140539) (lf 13503516619794991923246) (lf 13087473688)) (node (lf 990879889489084564) (lf 1614019) (lf 115457138711704186634616894) (lf 116560312827956)) (node (lf 55528894275589) (lf 14295916691) (lf 3522869) (lf 14227767375))) (node (node (lf 1122439) (lf 3691405347) (lf 12987084341976450596896) (lf 3441021)) (node (lf 86321931657349) (lf 8388976669) (lf 1007715) (lf 10469531676)) (node (lf 14966841503) (lf 44535120437257) (lf 70926889394241) (lf 138550679928886)) (node (lf 10920688686960707141640) (lf 1843413) (lf 3178821) (lf 15033204832))) (node (node (lf 112711552966797) (lf 99517816152213) (lf 1603340847750594628) (lf 11543830572)) (node (lf 3691241495) (lf 106115691405487) (lf 974951) (lf 548904)) (node (lf 88521223381137) (lf 1053962173398220994) (lf 3211535) (lf 12885491776)) (node (lf 1053944579064422562) (lf 68725987057755) (lf 3391829) (lf 1053944579064422562))) (node (node (lf 3288473609) (lf 104465886920854) (lf 59930565189677) (lf 15033171975)) (node (lf 32437539397651) (lf 9371810785588751483038) (lf 16846250171) (lf 11543314476)) (node (lf 11476967587) (lf 1712335) (lf 3391779) (lf 819267)) (node (lf 7449468967) (lf 139103322218653) (lf 3490145) (lf 7449468967)))) (node (node (node (lf 4630585349) (lf 11879702701) (lf 140202699612319) (lf 3359091)) (node (lf 29139004497941) (lf 3959791645) (lf 1144045712696787118) (lf 116558433779736)) (node (lf 1302559) (lf 55530505183301) (lf 140204578824415) (lf 138550545711156)) (node (lf 98967120789636) (lf 46734814781461) (lf 3473719) (lf 819279))) (node (node (lf 40133852209157) (lf 12282405043) (lf 123710025113761) (lf 3408255)) (node (lf 99516339626117) (lf 69823350956091) (lf 811059) (lf 13892812828)) (node (lf 53330676293663) (lf 1477224663142137864) (lf 3227907) (lf 13087752250)) (node (lf 1333091880732508168) (lf 1794139) (lf 3457353) (lf 835684))) (node (node (lf 9961593105864873607174) (lf 99517749035156) (lf 13208400242012121219142) (lf 12214919222)) (node (lf 1253401) (lf 106115691372703) (lf 8523849851) (lf 1695784)) (node (lf 123708011454621) (lf 14832771277) (lf 3326223) (lf 123158187999296)) (node (lf 130304007577771) (lf 68725987057749) (lf 3539285) (lf 130304007577771))) (node (node (lf 14026940557) (lf 138001528610971) (lf 16980484331) (lf 1106022)) (node (lf 120409073868947) (lf 4362592305) (lf 8389501021) (lf 11543543852)) (node (lf 15235080355) (lf 53331750395977) (lf 3408169) (lf 16912449603)) (node (lf 12819243183) (lf 139103053652125) (lf 3391845) (lf 12819243183))))) (node (node (node (node (lf 1106053) (lf 12819226791) (lf 9298154428528259072156) (lf 3359079)) (node (lf 82814444134824463330082835) (lf 1126004372998078618) (lf 15906480301) (lf 10200875032)) (node (lf 88521223397517) (lf 106115624206496) (lf 16980590812) (lf 102266661453876)) (node (lf 55528357404707) (lf 15101206673) (lf 3195179) (lf 1695816))) (node (node (lf 13221601413) (lf 12953460881) (lf 53332690051153) (lf 3539315)) (node (lf 46732801122309) (lf 8389140533) (lf 1941713) (lf 139648178307096)) (node (lf 12819112095) (lf 55531042021381) (lf 140204511707326) (lf 13087719478)) (node (lf 56628003282983) (lf 14295916693) (lf 3350935) (lf 16913129596))) (node (node (lf 40134926082057) (lf 12282388643) (lf 7181475939) (lf 10200743943)) (node (lf 1237015) (lf 69823350956063) (lf 2056371) (lf 138548935098396)) (node (lf 53330676293657) (lf 1794253) (lf 3449251) (lf 123157785346106)) (node (lf 102816082665643) (lf 14832853147) (lf 3244363) (lf 139654889193596))) (node (node (lf 1302663) (lf 11437512784544503578646) (lf 16040960235) (lf 1597575)) (node (lf 1261025489527668744) (lf 105015911309471) (lf 17114833147) (lf 16912449576)) (node (lf 8265006124671624773784) (lf 15906480269) (lf 3424537) (lf 589891)) (node (lf 130303739076749) (lf 123709890977949) (lf 3490135) (lf 130303739076749)))) (node (node (node (lf 1204359) (lf 35737416622121) (lf 69825498701915) (lf 3506535)) (node (lf 14161240211) (lf 4362559541) (lf 69826438324327) (lf 102264782405656)) (node (lf 121506840682637) (lf 581699) (lf 70927023726655) (lf 12080185396)) (node (lf 55528088969221) (lf 745555) (lf 3391797) (lf 835656))) (node (node (lf 188423) (lf 3557187619) (lf 70925010214945) (lf 3219847)) (node (lf 99516339626131) (lf 3557138461) (lf 974947) (lf 100066027552796)) (node (lf 14966579355) (lf 98531217785703672605851654) (lf 70927023841377) (lf 123157516910646)) (node (lf 95668720124038) (lf 1540295950055653398) (lf 3506497) (lf 14227914836))) (node (node (lf 95118293082253) (lf 6863008549520194945170) (lf 15772442787) (lf 327687)) (node (lf 2080579607) (lf 69823216672799) (lf 8523800679) (lf 12214255656)) (node (lf 123705863954589) (lf 1794243) (lf 3547567) (lf 139650460008506)) (node (lf 129205167055019) (lf 9224371956933029675162) (lf 3244369) (lf 129205167055019))) (node (node (lf 1695919) (lf 104465887019174) (lf 9224444023324234498218) (lf 1695879)) (node (lf 10268876937) (lf 140200551833775) (lf 17114816747) (lf 102266124582956)) (node (lf 2617548835) (lf 647239) (lf 3440927) (lf 14228676692)) (node (lf 1062944631225090188) (lf 139103322218709) (lf 3408225) (lf 1062944631225090188)))) (node (node (node (lf 1597603) (lf 11215841098488869093392) (lf 8523604059) (lf 3285391)) (node (lf 46730922074131) (lf 3959857197) (lf 13503584176538449985582) (lf 10201137176)) (node (lf 990879889489084556) (lf 1728707) (lf 115457138711704186097745982) (lf 123157382692916)) (node (lf 99517413499043) (lf 14698569875) (lf 3359031) (lf 14228774996))) (node (node (lf 1237127) (lf 3691405331) (lf 12987084341976316379168) (lf 3473789)) (node (lf 99516339658901) (lf 11658900732827557789724) (lf 1007699) (lf 13087506460)) (node (lf 1318945) (lf 1477224663142154308) (lf 3162371) (lf 139650191573046)) (node (lf 1333091880732508196) (lf 1745049) (lf 3211591) (lf 15033221216))) (node (node (lf 918828891648401540) (lf 12148162724) (lf 1603340847750594596) (lf 12080021511)) (node (lf 100615985504407) (lf 106115691405471) (lf 7986798647) (lf 1597480)) (node (lf 106113677893785) (lf 5436448837) (lf 3244303) (lf 12885549120)) (node (lf 1417261) (lf 53332555816989) (lf 3424597) (lf 1417261))) (node (node (lf 5435957257) (lf 855784546461073558) (lf 68726792429645) (lf 15033491552)) (node (lf 102815008792731) (lf 9371810785588483047582) (lf 16846119099) (lf 13892943916)) (node (lf 12013838499) (lf 1827023) (lf 3457315) (lf 1597540)) (node (lf 7449600047) (lf 139103053717709) (lf 3514795) (lf 7449600047)))) (node (node (node (lf 78582687194285503361908741) (lf 12953460911) (lf 1008928926708908190) (lf 3391859)) (node (lf 46731190542357) (lf 8389091373) (lf 1958125) (lf 123155503644696)) (node (lf 4228128799) (lf 55531042054213) (lf 140204578824383) (lf 139650057355316)) (node (lf 1368103) (lf 1531274456545771588) (lf 3506487) (lf 1695844))) (node (node (lf 40134925950981) (lf 12550840499) (lf 15101304993) (lf 3441023)) (node (lf 117108525670533) (lf 35738356211759) (lf 679987) (lf 116558702215196)) (node (lf 35736342732825) (lf 630851) (lf 3252619) (lf 12482838586)) (node (lf 1333091880732491784) (lf 6376087635) (lf 3490121) (lf 16912449636))) (node (node (lf 1187975) (lf 12148048020) (lf 13208400242012121219110) (lf 12482723847)) (node (lf 13745439023113) (lf 140200686117047) (lf 8389615675) (lf 14227767336)) (node (lf 106113677861009) (lf 15906513101) (lf 3522835) (lf 12885721152)) (node (lf 95119232770189) (lf 53332555767837) (lf 3359063) (lf 95119232770189))) (node (node (lf 11879587985) (lf 102816351084699) (lf 15906726061) (lf 16912449543)) (node (lf 981871590655615122) (lf 11806492703664705503264) (lf 14020102025499227553884) (lf 11543560236)) (node (lf 12013887651) (lf 53331750363153) (lf 3424553) (lf 16913031292)) (node (lf 16040468655) (lf 9298167940976811344076) (lf 3424613) (lf 16040468655))))) (node (node (node (node (lf 1204357) (lf 16040452263) (lf 9298167940976408625308) (lf 3408231)) (node (lf 10134659219) (lf 1126004372998013082) (lf 139104127393965) (lf 94568200896536)) (node (lf 121506840682651) (lf 106115624206496) (lf 139105000063196) (lf 105565196386356)) (node (lf 29140078370853) (lf 1008921229322190992) (lf 3309873) (lf 14227767368))) (node (node (lf 11074183301) (lf 864788446912544912) (lf 53332690051105) (lf 3252619)) (node (lf 83417800140907063963435012) (lf 4362444829) (lf 1941681) (lf 10469310492)) (node (lf 14966595743) (lf 97926681079912863791333380) (lf 140204511576254) (lf 12214403126)) (node (lf 56628540153895) (lf 14832803989) (lf 3375425) (lf 17047347326))) (node (node (lf 79174032212100) (lf 12282388627) (lf 6778806307) (lf 10201653272)) (node (lf 30238247673875) (lf 69823216705591) (lf 1859795) (lf 139648446742556)) (node (lf 53330676293649) (lf 1925325) (lf 3482023) (lf 12483067962)) (node (lf 102815948431523) (lf 14967070931) (lf 3342667) (lf 102815948431523))) (node (node (lf 1433735) (lf 11437512780695877238806) (lf 15906726059) (lf 589831)) (node (lf 10268893333) (lf 140200551866551) (lf 16980599019) (lf 17046683688)) (node (lf 8265006124671624741008) (lf 8707854109071898083468) (lf 3473689) (lf 1597512)) (node (lf 792728653582860428) (lf 139103053766869) (lf 3539287) (lf 792728653582860428)))) (node (node (node (lf 1335431) (lf 35737416605737) (lf 8523620447) (lf 3539303)) (node (lf 7748434236364146507923) (lf 4362559533) (lf 69826438324271) (lf 105563317338136)) (node (lf 121506572181645) (lf 680003) (lf 115457138711704186634747998) (lf 12080242740)) (node (lf 55528894341157) (lf 679955) (lf 3473717) (lf 16912449608))) (node (node (lf 319495) (lf 3557187603) (lf 12987084341976450695248) (lf 3391869)) (node (lf 117108525670547) (lf 8389042221) (lf 974931) (lf 102265050841116)) (node (lf 12819095703) (lf 44535120453701) (lf 70927023841345) (lf 12214632502)) (node (lf 22542605918217) (lf 1540295949250248726) (lf 3522881) (lf 138552693194836))) (node (node (lf 112711552868493) (lf 1482805) (lf 128658095751330) (lf 1105960)) (node (lf 3691192343) (lf 96111964126363120197550110) (lf 1040503) (lf 12482723880)) (node (lf 106113677910169) (lf 1925315) (lf 3383707) (lf 12885450816)) (node (lf 1053937981860438178) (lf 1810525) (lf 3342673) (lf 1053937981860438178))) (node (node (lf 927837191354318982) (lf 104465887019158) (lf 1941613) (lf 14227767303)) (node (lf 720660063086346376) (lf 140200551833759) (lf 17114816731) (lf 105564659515436)) (node (lf 87650737709102135901454371) (lf 778319) (lf 3178785) (lf 15033172035)) (node (lf 1062946280693858444) (lf 139103322218701) (lf 3440993) (lf 1062946280693858444)))) (node (node (node (lf 873787397950718084) (lf 11215908654132681342992) (lf 140202833862875) (lf 3342703)) (node (lf 46732801122323) (lf 3959857181) (lf 17114718443) (lf 10201194520)) (node (lf 990878240020267148) (lf 1859779) (lf 115457138711701987074490430) (lf 12080414772)) (node (lf 99517413499013) (lf 981901281160872082) (lf 3408183) (lf 15033172047))) (node (node (lf 1368199) (lf 3959840803) (lf 15101321425) (lf 3359103)) (node (lf 99516071190661) (lf 1564735) (lf 1007667) (lf 10469572636)) (node (lf 53328528793629) (lf 1477220814650114056) (lf 3187075) (lf 105565599039546)) (node (lf 10920688686960707141640) (lf 1843353) (lf 3375433) (lf 138553498501216))) (node (node (lf 139271) (lf 12148162708) (lf 1603336999258325028) (lf 12080701492)) (node (lf 711652314142883974) (lf 140200686117051) (lf 974903) (lf 589864)) (node (lf 106113677893777) (lf 6241787981) (lf 3260687) (lf 13893107776)) (node (lf 97318390292645) (lf 68725718605909) (lf 3473749) (lf 97318390292645))) (node (node (lf 5436219409) (lf 1531963) (lf 68726792429613) (lf 819207)) (node (lf 102814874558611) (lf 9371806279240076607646) (lf 9372081034554964132026) (lf 116559775957036)) (node (lf 15235063971) (lf 1958095) (lf 3522851) (lf 835651)) (node (lf 11879702699) (lf 121510330736797) (lf 3539297) (lf 11879702699)))) (node (node (node (lf 10000343173) (lf 106114751766673) (lf 9371954918371161129118) (lf 3424627)) (node (lf 46730922074117) (lf 8389091357) (lf 16040960209) (lf 10201366552)) (node (lf 86441664369572614550798358) (lf 46734143692805) (lf 140204578693311) (lf 102266795671606)) (node (lf 30239321546787) (lf 1531274456545771540) (lf 3522871) (lf 835663))) (node (node (lf 22541666230281) (lf 12148170915) (lf 15101206689) (lf 3473791)) (node (lf 117110136348821) (lf 35738356211743) (lf 13651140118577370775602) (lf 123155772080156)) (node (lf 53328528777241) (lf 12175328519692063703106) (lf 3260675) (lf 12482895930)) (node (lf 32438613270563) (lf 14967087323) (lf 3539273) (lf 17046683748))) (node (node (lf 1302673) (lf 1499191) (lf 13208400238163494748198) (lf 12483354682)) (node (lf 1261025489527685140) (lf 140200686117039) (lf 8523833451) (lf 15033172008)) (node (lf 123708011454617) (lf 15906480325) (lf 3277077) (lf 12885737536)) (node (lf 130303739125925) (lf 68725987057693) (lf 3408215) (lf 130303739125925))) (node (node (lf 7674638256168252833928) (lf 138001260044443) (lf 139104127639725) (lf 16912539772)) (node (lf 981886983952621714) (lf 106115624206496) (lf 139105067180253) (lf 138550008840236)) (node (lf 8338730055520019054755) (lf 12396576851988690042896) (lf 3457321) (lf 17046683715)) (node (lf 11745452199) (lf 8265136760400524181660) (lf 3457381) (lf 11745452199))))) (node (node (node (node (lf 1335429) (lf 16040583343) (lf 1826911) (lf 3424615)) (node (lf 10403094675) (lf 1126002723126591642) (lf 1135037413930401964) (lf 98966247473176)) (node (lf 121506572230805) (lf 12953452704) (lf 16980476124) (lf 12080144436)) (node (lf 55528357437477) (lf 696403) (lf 3326257) (lf 15033172040))) (node (node (lf 13221798021) (lf 1466419) (lf 70925010329681) (lf 3449251)) (node (lf 86321931657363) (lf 8389140525) (lf 130857723101360) (lf 94568469331996)) (node (lf 10671579287) (lf 112163408068740) (lf 140203706269886) (lf 13893025846)) (node (lf 56628540137507) (lf 990909030104334484) (lf 3408193) (lf 123159530176596))) (node (node (lf 24740957888517) (lf 12550824099) (lf 7181492323) (lf 10469212167)) (node (lf 1677910035) (lf 69823216705583) (lf 1728691) (lf 11543085096)) (node (lf 87045020344130017658339344) (lf 1794255) (lf 3514795) (lf 12483084346)) (node (lf 129204227498147) (lf 14967070875) (lf 3178833) (lf 129204227498147))) (node (node (lf 1433759) (lf 11437512784544503480342) (lf 16040943843) (lf 1105992)) (node (lf 10805780631) (lf 140200551866543) (lf 16980599003) (lf 98967589650476)) (node (lf 8265006124671490523280) (lf 1695823) (lf 3490073) (lf 1695939)) (node (lf 1062946280693907620) (lf 121510733455517) (lf 3318163) (lf 1062946280693907620)))) (node (node (node (lf 1335443) (lf 26941055115281) (lf 6510338079) (lf 3211631)) (node (lf 1220629) (lf 4362559517) (lf 69826438291503) (lf 10201096216)) (node (lf 720662262378037388) (lf 811075) (lf 115457138711704186634747966) (lf 13893009460)) (node (lf 55528357404677) (lf 14698586323) (lf 3506485) (lf 17046683720))) (node (node (lf 581639) (lf 3959873587) (lf 12987084341976450695200) (lf 3416479)) (node (lf 117110136283283) (lf 8389042205) (lf 974899) (lf 105563585773596)) (node (lf 14966579351) (lf 40136939708425) (lf 70927023611969) (lf 12214648886)) (node (lf 26940786663433) (lf 1540295950055555094) (lf 3547567) (lf 139652204838996))) (node (node (lf 95118293049477) (lf 1387137825643986964) (lf 59930162274341) (lf 11543085063)) (node (lf 3691175955) (lf 106115691405495) (lf 8523800631) (lf 12885426216)) (node (lf 123708011454623) (lf 1925339) (lf 3162383) (lf 13087801408)) (node (lf 1053944579064430763) (lf 53332555817045) (lf 3375445) (lf 1053944579064430763))) (node (node (lf 1187857) (lf 100617260679318) (lf 68726792478821) (lf 14228185172)) (node (lf 32437673631771) (lf 7084410014100092207262) (lf 17114816699) (lf 13087637548)) (node (lf 11208532131) (lf 909391) (lf 3359011) (lf 15033983072)) (node (lf 7449485359) (lf 123709890863261) (lf 3473761) (lf 7449485359)))) (node (node (node (lf 1089541) (lf 106114751783085) (lf 140202833862815) (lf 3482023)) (node (lf 15944596496389) (lf 8389091381) (lf 17114718383) (lf 13892780056)) (node (lf 990879889489035404) (lf 46734412161093) (lf 115457101795695841518534718) (lf 12080431156)) (node (lf 94569074278532) (lf 1744981) (lf 3424567) (lf 15034081376))) (node (node (lf 22541666164741) (lf 3959840787) (lf 15101321377) (lf 3383707)) (node (lf 117110136316053) (lf 35738356244535) (lf 811091) (lf 10469629980)) (node (lf 53328528793625) (lf 1477224663142154248) (lf 3195139) (lf 12482797626)) (node (lf 1333088032240467976) (lf 15034122392) (lf 3408201) (lf 139653010145376))) (node (node (lf 385031) (lf 99517749035156) (lf 1603340847750348836) (lf 12214255623)) (node (lf 819742003801809030) (lf 106115691372719) (lf 2056315) (lf 647208)) (node (lf 123705863938193) (lf 5436448781) (lf 3293455) (lf 116561118134336)) (node (lf 97318390292621) (lf 53332555767885) (lf 3490133) (lf 97318390292621))) (node (node (lf 10805715085) (lf 105015911211163) (lf 59930162339885) (lf 1106020)) (node (lf 120409073885339) (lf 1581121) (lf 2072701) (lf 123156845821996)) (node (lf 11476983971) (lf 1712209) (lf 3375401) (lf 1597542)) (node (lf 11879702695) (lf 139103053717661) (lf 3375461) (lf 11879702695)))) (node (node (node (lf 11074084997) (lf 12953460909) (lf 1144036915530023070) (lf 3473779)) (node (lf 46732801155093) (lf 4362510381) (lf 1958097) (lf 10201382936)) (node (lf 10805829787) (lf 55530236715013) (lf 140203773386943) (lf 105565330604086)) (node (lf 56627600613411) (lf 1531270608053633044) (lf 3277117) (lf 1695846))) (node (node (lf 40133852274697) (lf 12148170899) (lf 1013431976714698912) (lf 3506559)) (node (lf 117110136283269) (lf 69823350956087) (lf 2056419) (lf 10469802012)) (node (lf 53330676293661) (lf 1695949) (lf 3326211) (lf 13893058618)) (node (lf 58827831861283) (lf 14832853203) (lf 3162443) (lf 16912449638))) (node (node (lf 1433745) (lf 11437260579116744491030) (lf 13208400242012120989734) (lf 12885426183)) (node (lf 1261021641035644936) (lf 140200686117023) (lf 8523833435) (lf 819240)) (node (lf 123708011454609) (lf 15906611405) (lf 3375385) (lf 138551351017536)) (node (lf 97318390243469) (lf 68725718556701) (lf 3424599) (lf 97318390243469))) (node (node (lf 1204243) (lf 855786745484361882) (lf 16980484301) (lf 17046757502)) (node (lf 1286173) (lf 12953567408) (lf 139105000063196) (lf 139649520484396)) (node (lf 1351717) (lf 15101206733) (lf 3506473) (lf 17047249022)) (node (lf 12819226795) (lf 9298167940976811344028) (lf 3506533) (lf 12819226795))))))
set_option maxRecDepth 524288 in
private def p1717823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe1206ac03301a9035e01980d6835700d40d5441d86e610721cac31307290c9e1888326889b0c54226441f86e6107a20dc373083512661ba849888d308042344107820e217a46ec2db0609236e220845a91b30e1c06683aa850b0a1402c452989de14a22aac555059914de29b800091af0c6c19a481d80f6207246ac4b9049d186631b86188433088410c806c8b8313c4140433d867a12442e0862b0c1d234e261852487830f041de852491a30d7c1b081e891631cfc45848cf8482233627881c90501232e1ac835f094d15b62b688ba8b7f0abc14b86ac87330e641cd456d89de0b5410d853501e609fc141824708d2148a196c42d065a0ea20a3c059028e153c314856c8aab16fc02c42858c26155213fc285098609fa464c22910d120ce1e188c7021e013c41948c787820f0c14148c58e8610343a548c38096043a460c483094d22fe0af8306917b136428848bb85aa0c0a45cc49508f6129a2bec8650afa093a45bc209094d0e6625b839908a922d616c82d700d906160c681850dbd22ce17582ed00d9100e1a28402880b0e1c1d643ff880a0d0c1ff48b18cba01b2234c469039922be1c58409075122b626c852b0a2105460258151022d14ce3148533000122ae06680de8bbf030c1d64543885e150c2ef48a988fe13fa453c4d50e65229600f825a91471f842bb48a185461d822e2c5c50679227e11d8258913b06c40cd827291371104432888308a522661e68502912f0dec19b48958bda10ca449c38706360e7c40f845091230f641ce488f89660e72062c0c9018a1f52446c189111708a41274889833609ba420c31b1081221e127881b89760e722bec81b0af9221606684d504c518ce194845c8bfb087410b806c8ad313ec31985fc8ac7189c2b1454b8a9615a22a8c55100b11f4605e825482cf138c3d284e50efe159c3d787d102cd03f609580fc8a8b15142be47dd8986003c04287dd04de080c136456789c6159c3c7457b8c4e15ea3e2c09b10e9159e27187c50f79151e2b381b90a8e15fa2e1c5c306791fae2be86170ac917463f585d0910717e42bc487b82fe094a420c44108a11f1618d87c509c61dfc3d2884109860954129808f02fe11fc28383cd10ee17542a285fd10f5109621280dc9103050c06e487f87b621da43ec455096e0e7a43dc45508821f023e2c4e309ca13a43a5877f0f4a21043e2871a90f30c6c40a487786360e8243ac13d10e7010c0714871813e0e7a3e2c7a50efe0a5414986c50dfe1f14437c4850a0d21b602881ec90d717cc2b347d78fae158a434c4d3034a0982433c02b005a0992432c1a50365218e0d281b68bb718dc2ed486184820b3c141485f810e21761e180fa907f08ec12945bf8aaa184c2d045358446086c03645158a6a16fc19e41678a0e140c23c847f107d058e0b1805d02cd144e1c383aa80e70cd4039833289531454254851290b712bc25a85108ba7189c2e94859899e0b14131485785c201b442ac0f305c60a0a170c1c305c1214e2e0833c85c30b841404851851a1d22427c7b5054e1bda426c71d05261ba2173c2e705d201b2425c1c5050d212627484ef0f8520861688820908f1034288483185060a1c0918830908b0b94136484389c6140a420c4e5107f139c1a8483d85ba0b7c036483b859e09b241cc7e9073d20de15186a0906b0a7c15186fc906709241238014906307fc036482f83260962416c19304a520ae23683cd09fd20a6176826c904f138c27f428989de0a22412c7e308b918ce30b863290470b6c291482185a601b240fc5fd0c2e175240ec1f9024601b240dc5450b1917e631785f890330b541414817890214022a1c5430bd920561c3839e902708fc05482548b0718ac2c1476b8ed60052408c66f0f2601b22fdc6270bf51ce639c865d0029203e31a85e8901b1f7c2bb480b825603ea2c9c5930c6e157a404c059067a154431585c0900f09ac137812d01a92016274880387ee140a400c4e30a011ffe2d585f18be617c23fec23f015e0952303c6270c0d16762a5859c8ff70f6c09f842e8c6b18dc31a47f9847209b23fbc4e909911fd6206842e8fe718ec2cbc6270b2d1fc61d587ef8c761fb631385de871f0e3c26445918a9616423f5c62f0ac11fa62eb858e8c33186425e4603817a09622acc04b03d9150602c85410ab115361ee842e8a77053c0af806c82971fa4392853b0f1a14843c584970912149415a84d302961a4c36a81a50f12110422d86090a8a1664066826682970ad426986670f061e2436a8441034a116c30186090a9a15142e7859904c2089c25d8229045e1c2c39d82e9076601b43c2814b073a023c12a47e98a761e3429282db05ca1d44148873a8baf151c2eb47e783da07a40b881d08c5b18bc316414b879a199c3c183d907be1e1c35a814b070610fa3f2c4d30882061c0d2845308b61f8e2fb87e18c6e180a3efc6370b251f7600a81ab010a09ba3edc4a100f91f66002800f032d11360ba844c8faf189c2d447d58002016429b862b0aa114ee290849b0a0114e6000853b0a711f4e30b85fc8b5b152c2d647d187ca0fcc1a847cf870e0e723e6c62f0ba11f2e04782588c4b000419e85390c4a170a201c34f0805162e317858a82af09dc0f4414b82ae052c03647c98e761d143a087c786360e6a1a6c34d00291f161f483f906a10f4e1e98409085d) (ReplayFast.packedGroup 6 0x267e11c8256933b15cc2ea47f3858a08bc48587f31109244611c890904aa00940c9891093370b6c18045d38c62174c1d049998d8202ac30d4997843a15624cac301060e087441e4993817202ac314499183de0cf24c7c4b708b9263624a84eb0a4125ce2e184450a7121f6129825b047e08f44b945878bf21f34191818b10f9085614882970e09015e117886880ab17142c3853f005200b402a8057042a06e21c4c3890735262e246850e93130b6c13649878d7a02ac05c8014930b08fc3104983861a0c241cd495f92be141a4a9c4e712a91dfe183895306010dde130877f04c50ce61bb878d00860ce20b5c1bb02d606e24c0c23905b609aa4bfc7a300260024008862692fb139c324c7930c9122fe27384e50d2e002445f497b88fe239a477c79b08fe004c00488ee92f3139427388e892ef0b2c164855092eb02ac4b9c0b90e7122fe34b84e509ce22fa4b8c0ab0172188a4b7c3cf085d25b6015802901c125ae11c825492d30d541a983a092cf0df42f8843092cb0c4c18a84c892c70da41b6843092c3141c281895f89ca139c23f89558db225524aec63d0aea11624adc56b0c75256605c8957832a096a48bc4cf019a103448b49558012004c00885f292a70b6429a495184720a34147890904aa1bf4361894d832a064c4a6494f84aa05bc012894d8156189a4a5c17f121125261c483cf0739013602687e68c9300243244947851a1bd24a2c4550c0217fc2c885d7049e12ec4384943860e0c0416c85fc921f243c3d948e78eaa239a487c387121d217e004885e928315d42c6493f85820b0c29e493d88aa17fc2dc893b86520cd249cc44108a514561be85150b8d24be04d83db125e1f1249bc31b126b0cd422a85f90b6d24ce2ea87d308a924c6300845491e31204478492f8ac21f3443b492d88fe2252495c5071253140c23c847f09ce2462493c5810a962482492c4e1057223f2474c70f11d1248e0c38452924308e40dd81b902fe066c12b826f011e030c06f491f84d609bc096891d810a035219cc31b0671246e0a1813b0d7924663938013001200443104917870e22041d585db0abd24561378203122705bc0d549118156187a487c09b07b60e72486c2030355242e27088fc921308e41294095812a028c31249078a1a24163f783a892070c6c22a4901879e0f5c2e248ff88420eda47ec4cd108d23ee26981a511f1109606683870b12163c2ed886b0bae109247cc44108b910963158425073923de18d887c912b002444a476f8ede093a377c6ef049d23d601e814101c5155e0de84490aad23ce14986f490b31e4c46f885891e31bcc23f88d980122362477c0110c2523b60b3850291d71c3c283850308f211fc27388e980260044004861c91cf004c00880090c3d1dbe3b7858891cb110431948e3847e02ac12a48e18902141a46fc5030a0e139427384850011236600880130bcd1f2e0bf87ca919b21a440681b2917f004c0088622912b004c008873890bf004c008861690b3140c28384e509ce1214324c0130c91214e345881985321a023bfc1a10efd1f7620385248eff0674062477b81be164c42c47778ac622523b9c7730d4e0a343564773851e0a94375476f8fbe22123b5c18703751d9e26782608ecb1b5c36887d48e9f1db43ca86710fa91c8e0e285c100251c2612488cd00211bbe2c58594879713cc1e5428984820b9414446d38492091c1a546b381ee13cc4304691845608b429c435d86be0d741d342e381e60b8c13f467784820b94337c4ef0501198e2778818842f085c10e882100da03cc13f40f9878613cc07c8661848e0a1a263c4c7074d1946114826281f313cc1a580f904920a1a07cc0f90695192600886288c8b0ad416a87a5081a22b231bc311074d06660f481e508f6004c00481988c5f002c3ee462b89aa236200ac6730029189e33e86268c47191431146218cb2188230fc6610c3d187632a861c8c5319bc3b5461b8cf2186a30bc6490c2d184e33b86128c1319fc30445f38c9a17ca2f3c6510bcd178e33385e286a319ac1a845a38cd6168a195c36b06160caa1a8c66306a1004e0098350801300241a8401180220d4200ac76f0029189e3bd80148c471a4400a46218e46005230fc74f0029187638480148c371ddc00a46178d660052309c773002918263bf80148be71b4c00a45e78dde00522f1c7650029168e3b3801486970d2c00a4313862600521a0c34100290c461888014862b0c5400a453f8b4614fa2c3c5a30b0d01662f380588003184c00045af8c56214a29bc62b0a6d1526314854882db16bc0b640838b5e020a00dc5af003516062d785808ad7189c2b5455b8c5e156a2a7c62f0a9d16ee2f985e28b7317cc2dd45538c2e154a2bac6170c1115ce30b85b88aaf18dc2ab44bd8c3e12f22b8c621097915be31184bc8ad7187425e455b8c3612f20b6c57502d9155e2b7816c8aa715cc0b6454f8ae205b208ec56b0239020e2ad808280b3155c02c45498a9e016229ec55300b1006e2a4801a800314f4000453f8a7e0002419c34b106515b642f856c8fbb00443ee40c58056031242bc24110ad22ee10e88be867b0dbc19e485f843e22ea170c24105c120be11e882e90b308bc42c449386de124a1bec36906f90c96184832489230dbc248432b805e0caa294c2e50a51011611e882c806300c4022438586e2)) (q (ReplayFast.packedGroup 6 0x242e162890a94470d3c1fe4a218c2602ac35f4a1f89d2217a4adc52f09c22494117895a943b0b3c17f4a1b85ba125c2914a19899e25dc2a884110a210cb6196842e942f0f6c3e44a1586ea0dcc2904a13845e0b141344a118a5e23f2507c14310e5049e09380d4941b0f7c3e749f1855e0a843af485f84760a0a35cc6b910bd241e19484cd081a27c425884b7120d282e3a5829d0d8905f60ff820302f92826034806b05e9092e009824a8973069425c424b802200241a8824b12c9281e44784fa94070b6c17f49f5873e12dc2284973888625ca46ac8d508a927861fc88a893bb05540a4806c9037263c1d446cd8fbe1f3440d826280ab0154366473b82b20c1a02ac0550e8d124e0d0819d0fa9015602a871d034a124c39d84b989a6033419484b9075a12ec25b8265139726fc22e44b989a617942f0859d0aea099425c845c936f08f411f8738933b279c3e748d3819a0382462c143115b0f64217480f828623f4070854b0c811f26288880f085d1dde23781810c490af626980cd06521012049c093013a14da15dc2bd057616742c081b70372062c0c08211018a15444dc826489271cec24986cc8a9b18143e6839a89271a2c3a383b50e860ecc3a087c90e92015438e84d5034a0ca41ec84930e89102620784091011124e22089e108ba04de2ba85d480ab153438186cd0e761d143a388ad0e6a015434583b3076a04dc3a08387065213444f984050752030c46282db0ff101563a387450e761b3402180550e860ec43a083290636124c19a899d102901562a687030e8a1d1c36687c90e92108406c84410e7608e419484d100aa0edc22e86050bf226bc3bb48ad8f9221f43a4405583360154061826e9053101c4db47778dd625ac484819313b91cf616d853509421cde4118527098604bc414465d8a4e13b420d465b82420494469461582aa052445a89f48b431ddc071454d8f921d2439f865d10fa16fc15687350dd6087c4a182ff02aa22d222dc31b08b5124e047809f12d61c0a230c2c105862022214c1ed03ca11940e84427827a1532196c9cb0bd50b362f8832d073504de3a283b3140501560d184270e6a010c0d2871d065213442108055066e16d42de85db0a960ebc07088c50266266a02ac7c90e92069438e81a3084e010c19484d10cb61cf41bd87450882015407081370852150414283af0c2a16842ee85e10fda0b342fc85750c76281c22c88ad08c2124a02ac1a50e3a068c213874508820de43e487490086067c19484d10e6e1cf42af85610aca176c3f085f90a8a15cc45783ad08b226bc5038335071a118418f8054884f010c19484d10cb61cdc39e814301c2157c2b085650bb61f843168573115e0eb41d78337096612dc213840f08460de41bd845910121f2423084fb0e91281e229817f0312242438148d391a609b2502c9d3075d27d62fe82fe8b2f166c2cb85bb0c7627d23f8c26b04de0ad406187f109512226113888893fb13744fe4a0386361d02500c387075127fe19984590fc216d24fec4df101127ee25b845893f3033444284bb075527de0c4893893eb0eac25988fc812b0f3c1eb809493e711044f947ff8ffe0bea4ecc4070a41272e3e6839c9393050c17d492d819a272c0dd81330aee15e418087df0bf20ad422984b911091f2649687c9076e1cfc4ec847908fe27244ed88948f931d143a383b30e821cec18d86cd070e134419484410f920ea44f9c5dd0bc217e42b9857508aa0cd40d6845c8f931cec19484d107661d041c3892d080e231427185210912126c22c84ff0c0a0f343e687c893e3116430586070b7618ec1d484b30a1927be272850093db062422a49eb87b627a61c3839d0752279e3e685dc93cb027c212888c93c711fc28340df8086037a4efc451139f207c1cd492d939e277c39f850309ce139449649cf93be1cfc1f683e1139d116e04f845a93c30e1c1cb87c893bf1cfc280850709ce13941f6889493bb02bc05f873893b7139c28149d98a02141c27289c98e7e0f944e449d789c613224eac13d01b925d6194897493a716ec30549d187d6140a4e7c4791129273602189cb83761fac07045ef8ae617ba4dbc9b70a4127261f98894938f0a8c148870290fb0a4443e495192a20a2c38c49118e6a0a7410a829b0d5e244437649c58fbe09824e1c203040a148a455c1fd115506460c8824e928b092407a8282916f22144d4862a915705dc0e6483b804a030241cc2411075116e0c48945097212dc41c824e8673026c3df86e30f1a1eec021831b0882270c39884d3034a22ac220855f0ac215943f085f90a8a15cc22d845103720ce4244846d116d270e18d809b138625160c4894493871c644a58455103e205248ac9150ff1270611c899f0ff209bc0b782d7035526fe2ba8598937b08e413749bb8196031c3ea49b9846208cc29b489b830e226a4bac4d312ea12e425b886913520ea24bac4d3034a1174306860b0b3a16ec43484bb075123061108381118117b62b185ec90fb0a8c15382a90e061bac356887d032a064c39c8975047e09524dbc48908b126d611c82551212064c4c949b3843e0c0a286c4cd081a14324d8c21f060d26be23a8922935b0e7c2e880de9357026c09d8872935316ec2cd49a78d4e238c2f349998d8202e44cc49a58d5602e431049a38172178a4d0c0ab04b1174e1ec85d309f5) (q (ReplayFast.packedGroup 6 0xfa40094279933a18aa133c3f10a0506661ba83730a421e920bec00d038a05f4133819905c615f20ccc267001a07140be8199042e09e20ccc17d038a196c13381990d9e120c0f5819305461b222bec21904f106660e2800d0afa0664330827e8afb099c0e2817d04f3120c0f4419984ce07140be8199090607aa0ccc00d103a082415a82670cb605f40bf81930332135c27782790226043c1f7808f14e2211c382875d0e3e08a42be48478a620a8c38b87010e36132c43285770c6a211a330c0f30431099e0068007109607140be80130cc203cc535800d000e212c23d801284bf099c257825e94eb07c40f781b494e723441fd465b82fa071400680071096196c0f581e902fe064c10482170432066417184e910921cc438c86e30ebe1efc15f8865101a232232dca6f12fd05f60068007109601440be865a8333091c0e28281050e04a40be800d000e212c10c819883c7078c17d4a718e2611ae1518758889708a444241e3828620dc343417d838a0034003884b048e0144025801310420b9c225866109e204a442b82f302fa081c0f1846a94df121423e8012833307a4241819894db064c3014941845225044344a6b843207a2534c4e314cf14041af85028083010444b4767858a1d9a531c23b04a924ae1f283f31231212e07b84f30da6212a494c09f0739161e04e85868cdf0b54337454f85a209fa085c25b04a608f44d240058cb21c9c002813302b205543958a63056a208441e871d0e66138449587310a561cbc265810b0e520f64527410b9252042c05e854f04b524a63808727000a055432c8a6310421c740858a691252299a534c50714cd197624b865d1435299e14b87308a9f09542a7898494cb13bc50d4a63800a196439381490a6a0bfa002c9b103960012530c4d90a5623f2495c10b1255014e23f8918800b196439380050e3a20841804005860e1c9c32c80050dd2042c29a83010252044c010805306c628dc14d8730800b042c08886590e4e001441080f30a6a0c0a002c0050216045c1b18a370e62299c37440058216045c32c872700a6298429a830310420012530c10b022203cc0024a5988f2141a085c10b0e02296412a823b000a261611e89848283050401e80e094a70c1c18082231079072e11183068217072c532810b14b2294c1818a6114d6196439388210096043c0ab83c306be2462529c21f14c1072e08581cb14c9281e26c88fc839719643938297055a1c74374821f136611ec0e48a531041042e53286590e4e27740828155021629ac41081cb04fd042e53286590e4e27740a4853502b21cac53481530d1204cc1e68a630e52027c085846d109a15845034a6b852e1c72503c09f0e4a21cc365484d8f9a18b4503410b82b2196439389dd029214d4082810b02aa29ac4268385094d2136103820103d209fc4264a6b8cb21c9c4ee81490a6a29941ac84a7040223445304a698a561ccc16e849714360f0427588cb1231298615686e8910f1f344434a5994c21ba40848a590e6219643938307060214d41698a6785361c72532ca590e611986278866094b30fa41fc8a5913de2462531c3f507ce246252cc35f14b1298610f8109060d297e27980f70505170623285c0800b297c3988007000a03fc38e829b052e1ba43808195134a096a52fca5f08fe11e448c8a5d89ce297252fc507146e0fa448c84e514b529761f4850294b7140c28089e114b30fa423c891894af11e42804a558f7a0afc3964a53809607a2528c3dd027e293e20687c889eb25941a6834b09e929360b786269497064c0ca86268c0f110426781a508ba1834303859d0c760aee42d8868818b06942698043057603124a0c59d0c011f2e22084d3034a22344a0845c818b069426980430b3a1604434826710c606e4118818b0422082c062439f8bb218041cf87cb08a925fe241847b12fd0f2e07b83ca93f7059c1f284fe93f313bc27584ed11291fc626687f092b713344ad440986da1022249c02d092526ee26a89f8918b00ac4dd476589a227ea391c64b0ec9196e12387228aaf14c446242ed85da196a11ac2350aad18be002862e9427133c509491190fa24424d0c23f13412496297892492a30a444a84993817a264a4b8c0b312e1236637988d8912b1cfc44a49b7847626da524c1170222013c07a860886cb1e9400483648ddf05dc0d542658452027c37782648adf16742b74a47902e1f0a09bc441070e0ca418d845d026e0e7a522c33308460e6a521c7e111f129060e48286947f11f428049d5819a275251ec7d701b91f5601d87d486cb1e9400980110c1101262d482fa803f01240028027003e07540ee828300fa0d9408280fa94770b441438171039922de20688b693f7176c3f089fb075928e6167824104d5218616784e910c1201e515880690c30904430808904d928de1fc8506946b026c43f4a3381ea04522a7c027098d06f63f18458834f13bc1728522830708bc22084d3034e06f40c1845d0a9e18122b8c5bb0ae128c618382ff05ba2772511c3451445272e2dd85fe84d3134c4e58268945f0ebc4ecc48913b128b62698329019a281422c4a2b806600d4137428981120a224e9c4d1096212cc22e89d3075928a623384c8931f263c1d64a27823e0c02093c1270e320a4c37e4127852e0a6c37340898112049a196c13f07b60cb2512c83f10f9) (ReplayFast.packedGroup 6 0xef42904a6b8f1a294e40b86f09477220c15089dd05ee212c40184d1108d220e26688829463066c15a8270942b1ca426987aa941313443d549f189a21d724eec4d10d812716268878a933b13b44aa499580220d44004896492ff1344370494389a21eca4a0c4d10f7124ee26886fa926f1354268872e85c713443df406180c20b8a0bec06102f915f6030857c9253018453748df80c228c245ac06114a5196e030865a84970184125461580c2185239ec0610e7922ce03089dc914f01844a148a180c226523bfc0610efd0026030800880230184008489580c2237a2fec0610bf9085e030821680270184009489380c222d240ec0611039224603088b285cf0184173483d80c220f22b6c0610ad9086603082188a6b018429a453b80c214ea418c0611061215e030885690430184410406d80c201b2441c4d10f81212e12684e309de085602a828b042a1d7a423c7bf05461d72412c4d50e3d1e9637f82ad0f851e8e02881e511a2009408b479f906a1d7c15686ec8f3727c436182a30d5d1e5e45087c28f27133445347838a06299c280826707c21ae423e86a68eab1d842718a690a0614043aa88e708fa119437686770ecf0a4c02a475587820fa4172873f8d5e1c9e14a80548e130184467870900122592387c09f11011bce3e984508db3140424086e88d2f140424086c68cc30abc319c71f0c0f001435544af895e027c30384ad125118ae3dd8189095a12bc04f845b049e1e343c3858f0bae2242303c7e9049d168e44184548b2f06bc0704355885e0d542184529902e1bd21bac3f707ca0fcc35c437389d2140a1b8c24104dd0d9e18d8870869310342cb434786520ea219fc0b9009e04520ecca3b0505073e059896a82f70e1c206832c82c327242d287df0bb626ea035c0b304b501a6430805480c301a43cb884b06ea0dc40b080610eaa1e0c3cf80690f2e0ca436c879b094e087c37981870882010c1d889370f2501a6034869700c21d541b8816106ea129c10f86f30f061e7c36c879b09721c9c33087a502f601ac3d1417b881a12e4393832909a2010c0c38441135e14a429585f70c0217fc48385db0c6a16042dc829b14ea0ebc47e804101960d9a035c06906ea0dc40b080610eaa108436c87830f3e1a5c25c8727076e129c10f86f3068e0d2419f88610e7e141c1fb82990d7101a63cf80690f46073c3d284cb0f061b641b9879a80d30dd41b8816100c21d5436c879b094e087c379879f08821e0c4d785f70fc201a439384d30c6501a61ba837102c201843aa84a7043e05ec379406185ee1e6c36c80610f46073c3d2879f0f06132c0348727104a1c3c035879703b21a5c1b9c3b30f26089618d8387081a0ca44f983a883b31e6c0b08783068e0d2419f845b0f260a8435c83f70a0d01ae3c1879b07620ed43c9845b0d2d01a63cf87830db201a43cb84b9109501a636c80610f461e7c0ec8783039e1e943cd852f081a0ca430340618b460bdc0b0806b00c20dc41ba84a7044a0a8c387837506e2058425382f7068e01ac0348349067e0dcc179887d055228943b386b886e701ac034837306ea149c50a84ef05dd168e2d1862a905b030c1d745a384720bdc0b0834700d601841a48371067e0dd42538225055209542d186b8904b0584035806106e20dd42538225133a14020ecc37306ea07622d1c0ab017220b42d1476783aa064c0ca884704fd19a6117876686cf19a41b385548cc30dcc1ba86608cd702f44b54199921220ec4b5417b868e0d2419f82b105361ae444a8153059e0c020b0c79b0db205ec2368349067e05843798487094a19ac0cc823900d2242412a8025032e05bc13780e512390666387829300aa20941678198904b090427482808cd71e7c41286f30cd6083417f8754904b1c9c0e7879f00d20ad450488250e1e25044fb482589d208ec2818287020e09520ecc2b5057e0762335c72711361bca0b0c6d9068e12044bf879f08da0582322c4410652209442041618f0627140b087550a5a191438784d911261e4c19483b10f2e10343358727057e181a335c66b0692242411c899d089a06540c987fd06261322449c841063629c42ff87970b720ed434b804312750586322870f088227141a38349067e087c4d8878302c21e5c39d83b507621ae434b87930136224a0b0c4d900d20184210852b14e21e4c1d9869714d60582538c3d90ad315a44204a6b817a25ac25c87268c8b2714265834706920cfc4fb85f70c6a0a8c3aa821f052e0abc02a86b90e761e5c32282fe938b0cfc3d28a1513f21e7c4e282970e1d27163d2833f142a27e4261837306ea149c15a8441133a1c9c0d284d3045e094c0bf8453138a17da4cec4c3121206540c982550c5e168a425c3b50d2d211e07a85a28a530d1c1a48373067e0dd426d84d9112a14a43d2466185b6149a0ecc5270f49073e2718a1483330a7c3aa417b868e01ac1a4817b090223c447781cf039a22ac0b886d909d211b43cf819909961e0c42384410bee18043f081d90eaa28e43938633834a18ca0ecc581030e08344328727053e2424387417b86920cfc24387a302f61e7c23681dd03b2198439384d30f36110436c81a50f06211c2fb87e10c65211e4fb883f0e1d19863308a1d0ea91986484862b85461c3a0bdc06b06921cfc0e8817b02e218ac129870e8c570a5c3d142e387f2)))) (q (q (ReplayFast.packedGroup 6 0x2a82221c329119226a454e432b8daa14bc3708329153a1fb431d88fd09ae0b362818a670a020fa423c895484c710341ec82cd140d067618d8387081a140c28083cd08da0b341cd88fd0baa12c437940a58e2e211c145805509d2205c5524001870e1034492895b0c8218e431f84430f9a16ec54e832b0b3a00042d983d7153d00061c3800106460e6a000c26104c606740678537000216cc2ae832b014a27a255ec32308a92aee37c831b0de12ae607a89450982023215dc7df0c6a0aea38ec2bf05721c7255bc42306652ad604788788a27144c1d783290f092ace019803500c60194315837105e1254611c87f904d6030c0cd8a04905b176c4168950940b23941948a04954b1c5c14f86fa87a70d541e98808935f11044d7496f818624320bbc24102ed102e205896e81030e3404083ac897b15d425e49eb814227aa547c28f05161aa24a8c63512a128c605a825692a3176c3f083a9096612dc2888a3108b918de189863682a305444a887b70f821e3c1d987af070e08e40e786c507b61ef443d89ce92a3254436787590eba0ecc3a88757142f10341c38329075227cc3ad495182a2254450b49cf88820c6c4e78454942f24244b580a9016a0394547801492a305445528a170472254412a825300aa0394547890c942f14bc0e785dd00aa138415c840d124a18fc2dd8a9d155a04fc50b4aa58472095412980a9016a02dc0728629151f05bc4de45dd8472095412980e5137a05bc552415182a21c143a9874d0cbe1d8436787590eba0ecc3a88757081a0e1c19483a90bba02543ad415182a21c4c5478ab185461ed2547ca8f14112abe40b848109ca139c28383f914f52a5627485010a06299c23c83e914f52a3e274829f102e1bda0a8c1510e361c5c36483b30e161c44206838706520ea4388871513e70c6c4f9415182a22a3c3cb490d84820dc4486826c951f2a3c1d98a86951f1ce44238a8f05461e32547c52f120e0dbc1948a9d0bba0a8c3bc867b012a1eea0a8c15107661ebc4e982a10d89274e2b386478a02140c5338479151d05460a886e107661b5436d840d070e0ca41d485dd0fda1b7c2fc863b10822494236885500a905460a8864705421fc247bc4811412215627485008fe30ecc35d4647952a0e5c297840d070e250c3608329153a191c2ee430b89d20b8640b86a683fb0904140826b03fa1bba0a8c28b053e015418582e102a200ac0178029005a23dc2f287ed0b0218ec4e981b905f22842185c3b309d214a2170c28b00aa0a7c297815106160dbc483878082a3090427488550df605f4170840d070e28ac3c581ab00da09bc06180e50a2605442ee83cd0f9a0e6c18d87b886170a2c02a829f0fe20c2c1848763061a27cc3b847f189d22abc1c3840d048228ac297817d05c2215c0d5806f04d609bc3f882b501860394247851302a217742ed87ed079a1f342f4863b085a10bc1cd8a1106a604e44fe4aaf8de20ca454e85dd012a1be2186c30b061a10341d44aa787f20d920bbc177154d2ab636083290d69145617d83550862084428a417784e605dc14046b7851e1cfc38146478d521ac432386b70d761ad404a86be95572aa437382a50d512aa614f82a10d4d2a9e139828103fa06aa552c239145613a44b580a9016a2592551c40d09512a862178355153f0f3c2d74a9d881a280247bc02b005e101204ac31b0bf21f340c48094906b20d438c82a70dcd1ce636482a30dc50e6639c861c812b11541cc88f70886111404a4399863617e43e6839910ed2a6e09c842e938f271c10a871894a31eb426c8a50952b14bc54a86b4953314bc36d86a5152b103454a42cd870e18e431f87cd0b760b3254ac38712852826145805493db02bc05f8964938b1334304497f85c6133438d494381420cb2384c00900262a52257c3510e1112b627789448957056c0a6806c85c712bc1da84af076612ac4a18a09138a2a6417183d912820c6c25685d50fa627b44bf4a99895e220c1d98a09138a12ac271889912820c6c25685d50fa6114423688008f8f1cf418244af895e1f1a54bc7c3099e1cc254ac0110c4520ce00480110026184a1e5c83307952a4e271852294df138c14f8a6e8f8f134434f44ad895a1f1a548c4cb099e1cba547c3e906c92a362668760932b0a8414f828b0d021a14345817d09d209042818a670a020fa423e8994951720dc3464215849a085239fc73f05420a2c3564a898016000c30d4a878eae0a8c3d6473985161ce2542c3e907f22462541c3f314f52a06172824104e529fe0888115024201dc0b24a7d87ca0d9253dc0110012004c00a4a798022004c004861a908b09044224a778186038250ac4ef142929d600985e2942b0904264497b88f225ea4eec78d104b1eec22d87ac8c5700cc50a44af8c56133425789dd1049285601a827093bb27c41718297055a015449d82d5114f087c17f48258cfe1d843e187c10f4a0abc26986c50e661d5630a88a6895f1334315875513ba12ba1b3c841103e0d9a257c4cd02ce140c1e68501110629bc24d8185104612bc50a47558eaa20924eec62b099a036451d89f113ba0a5402a8861126d29c624d88229477059c401462b85460b8c26682a305160154424829f0c560a842818a6f0f6e0fc4362462b8842220c51d82f705460a7c4258a6f0f5a18ac3714a6f8a02140c24d847911e2) (ReplayFast.packedGroup 6 0x1d6a08dc6cf0ec21a3404f87590ebe0f6419285eb09b214ac14b835502361a3404f83250c7207cc212411b8a56104408d88ac83e707cc28644258d1a027c192856111ea197c3a98555084a222a1aac09f07b20c9431c8a60806f00dc00d424f890a239a116c13904431fec27484e709ca1cfc4bd8a3711cd04e64fe8a8713fa04e455841e385521af20ddc8570442156209cc9fd106e093409c82f90e720a8c438809f03c623d401e85650a8a06ea0f1c2a3057e1cc415a8143051601543d0867b127e078c33d87790d221eea0f1c241013e093c2c7858d10d6151438780c304e6066c0d9413993fa20dc12687610e720a8c297809f049a04e410581e30b52158c507878c845712342e14139849a027c297822d054608ac20888710a5e027c09c85a50b4e18d42c5885b049d04e615187a10cf61de40a1852f013e1eec41285cb049e16242c786350bae17c428884a9129204e41aa85b28b9712d4348885b0f92172c31f83d712cd08ae151822b10e306243dd422b849a027c297822d04551f5e01b80e2845b084447a87d703c508ae15187a10cf61de40a1809f0a7a08b42d285a70b52176c2c587cd064a158c12783d701c61a44115422d854619ec3d0853d0ef2050c297809f049a078c3dd8691049e16242c786350be208b44d44691813e12ec34880370646038c2e88870906f1d8441b4a118aea1592503c2a10d7519460668650896312c435e49e189d2296c2748241095e0a0c07b89e114ae2362257c4e90a6605f412088cf050603dc25749fd8516015447bc4e90a170a8414f82e1053e0a2c2858054910f2784281850107d216c623c87088a670fe42428504865f0a7c47b8684864b162c443422d94220f5c4fe81ef154508ae25d822b045a21c400c85330b620c941978a9c9353050c29787f48ec300043b089a90f86281c38d82a9061a02cc3624a07935200043cb49a9800226a44f4c3b30f5d26a637285670f7a140c1e688170f1e1bfc3e083871323061c4e749798ace205a25ec4410979256e0be861e8fd3023c12d419188222a6a051c0a3064606443f483a08323028c0c8494386de0db42544925821e044402881db01f20fea31ec63f0c7a16ec2ba881b8652206a46dca6300a9219e15486aa8de720144238aa88d6f0a04379828686571aa435b84e906551fde12387f68fff1bf414886ea8ff7205c28185010dda25ec1f482ab0d5d19461a486508fe3173c1cd46f3825203ea320c0b512ad16b6274850314ce14041f484790c9110b621688ea8b0b02cc12a455d902e1be228ac9e10a0614041f4847911d1142e27484f98a0614041f484df88f223c2259c24901ea2904008444383fe1572217c1a511b5084e0d2866880b301642c28212857710bc3ff820b07b60afc09f87fb0f9217a42f584b309ba137c31a82bb0f9a12a41cd8321067910be20687fa865b062c55e4145832a096209cc511095212cc26e84df091e145409c814480030ecc000415187ca2a0a015c1a511c90006000815100561d6435e872b0f4e0a8438986dd0f661e1c15f81a50f6204dc472808f0c1a09542ce822710d100ae01586cf0eae1d4450b875c862f065405482638326187a015c00102a214bc01586cb0db61a9415f83db027e2a64364840d070e1f24270832d00aa06760478a62805700040a8802b04c60c5c15f819c862f0aa4398419d8a5e0c5c528813f0a5e0f6c15487790f1a10341c387fb12ea1f242f485f50bd6137426f86350b5a1f3425482fb033a0e6a131c52f0d561fc436186b5057e098a015c52f005610bc15f871d0e521c9420683870ff6250c2f587010f9a08ec12a8ab50e5910be18b89790a5e0a3c02a84e9065608ec12a808f02f50cae40b8aaa862f04fc29787210e521c941ed840d070e10bc3e485e90bea17ac26e84df0bb618d42d687cd153a12a417d839b0652067618b899080571aac35a82bf081a25d43604001876600043ac850b00561c4a0a3c4f9073500ae059825b11c6095411d823d0e86005414681950ded00060a880010d9e1b2c36d82bf0a5e1b54131832b0dc5000607f815101b200043a9874d0cbe1c7c3ab875100561d7c2958263028e1d72015c15100021c7c06c802b0e0a02cc12a84c30a0614041f4897a80571d443ab865f0e9a1d4c07f875d028e110a000c95b000200ac059819d0f5a0a9c37a88e304aa096c11e81950c5106760ce878d061b298c43e419d857e1034297826312ea1efa015c02b150e1c42015c2bf0a5e00ac38582630e3100ae15f82a30f1a110c3df400192b60afc29780ff01b2219c12680b304aa089c261823b00aa1bcc01589250c8218fc2ce85bb051a21a41868a9d06d606740008788833b14bc0ce4867857e219c4bcc785081a25d43d54867857e10344bc886709d228224bcc70b12ea1c5a433c29f14a614bc15f829f033b205c0ce402b80560d24433419d833a1be24adc95b0e620a8c380887d12ef02cc531495b81fe256c05988e304aa042c11d898500aa065414686e892b71c04145829f00aa1ba4423c4e9102d1bce471825504b608ec11e87410c520a340ca86f48b67137419e455d82460bca216c3f912f105160a2854113fa240421683530735142e15187b5053e12c655786f6859305fc22a414785920b2c20681a506522a742f085db0ae615d42f4804108be051c4bb850b0916)) (q (ReplayFast.packedGroup 6 0x3fc29686730dee05f44c3896b04b21cac0ca801501ea249409980cd01920f3403f809c819303d453f8a33011a014426083930965027609c80dd038e1b342af407f872e00f4339850905ee00643da81e30dee046c38980ff02fa261c11d8259032a005407a892502660bdc2848761007a1a6c04e8093072e00643da81e30dee05f408d8713047603fc4c38259032a005403f87b112d61cac26c852d0eda19c40ed80c905f616942d385a90fbe18d4316857b117a143c27d81a110ca11bc2398491067a184430783bb0a7226e4222856a81931bdc0be801501ea01fc39582750f6a0bdc3b0869b0eda19c433987950412082c10880c90c5a13ec237810d02320bcc02f81ff02ca03e4088410d8ce21e542a8810d0b060702064c595038e1374064855083b70bdc2848761007a0e5c00c87b503c605f408d8713047603fc4c38259032a005407a896b157209fc0ed810f01af048406b41c78b2a15842cb825e821b1db433887950aa2124c3a784dd137211142a985988127142417b8397023600f438982b90e8608ec15f872b056a24243fc896b04d60094042816f002900f6049850905ee0e5c08d803d0e3204340a0c42d0d51043617b80ff0655042e27480db902e1b9a030c10d07d2018449481c703d5024e04981410456015414780db02fe094c12d823f011e245c085422b9296036a0a0c09300aa036c0bf82f70a121d84129825b047a25c414786808127036c11d887a807b08ac28482f7072e046c1ec84d90a5e1d843438143149e142417b8397023608ac06d87610d0e1b2415c8703057e1c0412082b504da030c135819b05860b0438687070ca614bc17c871503020cec0498551028200f42a3433b87b222042b087cd109a113c1d0422b86a6142417b87610565036e28482f7072e006419d86e30a120bdc1cb80190236036c19d822b00aa0a3c36180590dfa0d841b8c253129a09521b0c8e3047a2564313428584a609544718025032613d2115c50905ee0e5c00c811b01b60cec3b086a10a5e0df40a187a10ef219ec11d840b07b60f3c1eb86c306c2238c1298255004a023c31382850cb61bf410689c9027208ac06183710e61102e28482f7072e046c00c80db04760cec3b086a10a5e0df420585e90bd618d43e68255011e223c47e440b8a120bdc1cb801906761d844d486a086fb0ad415c82bf0e921cc411d826d04d6030c1b086c301360f6c44085ed13510d8611d894f04a50d5e15382a9061a07bc43e433b8a120bdc1cb833b0a120bdc1cb811b0032036c1a9c35307b217ac3e6830d011e1f3a198c7ef10b508ae2d285a90456158c04e87d6845718d43ef8377066212d411982310a1e14e4115433b8032046c06d87610d420ace1548681054e21f418682b30d0903e607c8a7281b71d8419d86870d920d5c15c8055057e1c0412082b50e320f642f485f50bd6176c2c087cd05f2036a1abc71906a710342ab40db881a0e1c3e783ab01b6030c44e433b8ec21a1c0a1871907b214bc26c8a4e856705f44b8401980320cec15941dd80aa08e42748a1f03ba0a0219dc33b054a1bda19dc81709d20a3c3a1430991a20d8446582010fcd0ace00c86bd09622a54146874282f703343bd4139947a0bea01bc9e30025006609c817b003200dc15a82bf0572015415284e90476287c140805303bb25ac04382b2806f0a9401b8059851a0152029c1dd09ce13940298058806f14bc2748a63011e0b34142814309d214bc10682fb113216ac2f881430a5e00dc184433192860ddc26e84b514310b3616686a483bb296c355401982f6006415a82bf05720154274823b143e0a040ee808705661b620eec23b09d225ac12c86e903ba1402159c909156600940b88964850b050c47a82110093158c02441ef8d4a1b1c0be80ab017217ca00cc761023604e40bd801903630f340cec5030323139c27288f10a0d038e35286c7102e120428384e709ca0fe44aa401980320154297814309c2293a03ac00f00e305bc40340598d562a142834019828614bc286819d006e016400c807500e2168202cc4e9102e193a01bc52f082206443e485eb0f9a223a00cc50d033a13a413a8059028614bc01b85e90bea17ac3ef86350a961f3407189830742223c00c850f03de0cc201bc1430a5e258c219869709ee082c2a082850aa217342cf82b30aba24bc1be833b12d20d4c1ab85cf0bb200dc3ef81b080b314344b58909004a067429785110bd217ac31a87cd1286223c287840b03de0162288c96b1212009427481430a5e258c34b840b84ea13dc10582850b3e0acc07f80c1001e021448643098866102c2d285a70b5218d43e68563061114360a1852f05f616ac2f887f48663250c286430992da250c07183a112d20c24198450d8aa206c636c84dd0d2d06860d081b101b6097a26ec9b906ed0cc6198837d0b92171c2d7854909ba262a254c20d0ed51266100849882f704e408d871309521aa404d817a8953046c216c42d0a2904e63b0811b0d0e1a0c34d84250d0204e4047817a891b13a402a417b8a5e05ea15dc28f00a904e609c869b0a5e1a3c4b586890d3a1094340813f081a0aea212c88706ab22fc116c3f913c507ce274800b0a02140c53381dd08fa03e40084139856a0afc15c86890d1609042748a1f0a02140c53383c30b821c2208dc1390eae08b408d86cf0312) (q (ReplayFast.packedGroup 6 0x1bf2086c10d0dc604340008161035f1cc4179878c809301240704161821a1c64188800101b208e412a82530ffa02fc526891e821b09d41488055062200040e3810d0a121e4c15484d90a5a03641d883ef085a10341e88725057e0334209834902c206bc12f43d189b2010c1e884130e5d10b611d8603017a0bdc427817d032a032400a43d189b2010c219852d097210b432b83d10e550fbe35586b50d7a010c20941c785220154120800105520c4406c83b1085e071c32987070e1a1c2c38b83d1808610340a184cd09b214b419489070916123c218837906f60f44230880901960fba1e8c8af07a2150a218c4310bde0cda227c4cd105a24342af8a76838f0aa418689090fa21ff440380bf038d111611d87d088671c84209876c885f1c4c33586bc885b0dbc483879486230bdc18882e300322a1a212c25b04a608f44c94413857e03341f7441189721e12188c5091106000400c87110f0a1eb436d83110e520cbe25c87aa8623006415386f5136a037615486ba804f009c18840018002037428482f7076a25fc3b040dd80021a1c06e832f0d410bc6220856f10d10ace23f88be819303241fa83e703c50176148868a800301741d9841100ba0004394850905ee133c209405d8002104434c86830d3e1a241d8869b057e1a4c20689748003104402e800107661b6a02ec6830003017417b800080bb104415986990d42017434f413f817e02bc311405d87621a6c297868f0c8608e428482f70996109434986810d3a04fc2068329120e2544416848b091e16d42f4804100ba046412a8239017e02bc1d1891f0c4605e410187f705e10ace17b82b3000314241da84cd00010ace34f850905ee132c1598413876a1d82208c0190a12220a0eec50905ee0ad415c81dc881700240098964803f0d0c00f43ef8a5e203a0e0c09703810fae17189ea87c7134432243d389a610ba02ec96307a5007e02e801e83830c7c0e043d789a2206a1e7c4d10c790c3e18789728787134450243bb82fa29221d0c8050b590e7e2668a9c80571354015413789a204da132c2e304c903e626880f886771344472432b89d20a0a17cc2f7138d05461f5815084cf08f453641478472261209dc38710f2173c19485db0bbe051a06ec2a30d0d024e40f884080330be400c809301ba0cac36440dd85f20064049813b0d4a0cec36a80dd0dbd04ee1f8895f04cd037618d813b013620542ec854b01ba030c06686cb047209bc370819b026d0be600c809306560cec06c801901260e5c17c870b06e2015414684f714d61bc427284e706ae0df6008800914e90be600c809305f21c541be8055072710b4547437d863613a414286a9013626ac2b087cd0bf20e8441589f485f303641cb837100aa0a3c14682f907e20644133437189d208ec14288170a06140453383e108f200440048013032e030412c42f98ee60d5c1b0850305f214021b0c4e509ce1ae21abc3ed10dd0d4e15a871d09d208ec50f82810a06140453383c308ca246219dc019076a0cea19ec20d113611b4280433b8032024c212868106760a94342433b8902205c28383ed117d0ce6220820d030e168c432432b85161234150829f0f050be623e83e10d710a161f8837281270be404982850d421b8c1cb89dc85f3024c14286a10dc61c64161c78d05861cc4179c4b90f7d0b0e3dd831b008608e43df83390d860dc419486fd066a083449385bc850b0ed400c40938546024c13ac3570d91024e17982850126043638b870b09721c02049c10d012508ce0ca889e846328cc02881e28127024c3dc8789034312e439640938552136400c8397054e0a4402a823b03b6110404987810e4a1d8c33281a5019a0e1c12f85950b32166c2ce85870ab615d42dd839f046208cc2178513064206820edc23b0d8209d437d410d8a120afc38e8a550e5e1c9415380430dd21c9418d844110ce0aa4194817d066a076c08685b6850b0bcc14287170e2a1c2c049c04306360e1c19483350b6e1f342fc8092850b0aa416184d9050a0be2161c2c3054e1be2115c22b0b510a1628482f7156608e419582a70de20a140be896b11c6268a195c3870a120bdc559823909b2010c18d82a706760a1437d832913e60cd41958404867708e406c896b1212023c48f816f12de26b217cc3870d821ad435f8aad05f2010c18d83350657030c0a385b485f30e1c36086b5155a27cc1d642f380320bcc00c83b505650bce1da86868457158c2bd892083df08ec0f782c9045600f2164c1ef113d0b0e484896b032a064c51042c181ea07ac08842bb89e62512115c00b045509d60be8a891332227c0ca861b045703d40f58a3302220846028804b106213cc0f141eb87c60fbc0f1c4b309e200420edc6ab1342269444f41c782de185a0e0c047031e00e400d8930834314fc24584130b89059641f8054828f1f8422088f91112186209cc6b707920a1a086c5f9059103e61c38346813b05fc3f44093828e210203fc441124500f63638195032617ca00cc03d0dba00f400c807f030e1ec203fc03d0dee01fc3da8aaf09021af442a82ba80ff00f428482f7072e046c389801902fe078c07f807f130e227c43e407f807a078c37b817d10f9006628482f7072e00f400c87b510fa0bdc284803d072e00643da82a70a120bdc1cb811b007a1c4c11d87610d36024c00c87b503c6) (ReplayFast.packedGroup 6 0x22641cd85cf072e10ca0f8c3870ea21d640e7899f0d5e05fc1ed89cf0eb905d6546876080e71d6c04780b3015202d4357861f076a1d6443f85cf0baa1f842b987d3008a1bb418d865f0e9a1d744f88441026e210419483a108e211dc22c807303e21022035c1fd102605d439a829d0d5e01ac0ca826283fb1bb427b82b105f625dc35741758476095418b8252827304e4277823b076a1614409825304aa05fc012817502e2259430b801507b6199c1c389cf0c2505d611d82531026161427782870d6e0d3c1e4832e827313bc11d81fd0d321614409825304aa0094314817502e204e426441fd83d607f4208872883fb13bc17281fc892310341d7448d8392085c0f444439166070c2a740db8472036c48f44338bb61f7c27187570eba03e42038525056a21a4367442f81362752209c0010f5e012435143c186521f2a1c4c47913dd0ade1a1834f090d015e15b805685f70bec3af86ed05361cd21c0c2391456259206ac12101a901d603a819686e305bc0b9826a86230f944aa41eb83d6076c271881685930a5c02a41db8dc621f439c831101b20bdc0f581db0d4a0aa437141db83a603fc05e82c903b60322195ca430b69032612480c88623012436d41798472003c403816f02f2267c1d189d683d707ac35282a50d8d0ba6271823b13a2140c1e083e505d2106c2098520811b148c046852483d701240f584e30a060fdc36d42e18b121f7c22541eb8d8e0a9c371408d880e1224516404980020124046871b053e1bfc17b89790f2d02360008049011a1d2c14887c30ace0a3c32386c4811b0124000808d0d8a0a9437f82a91092291a06bc0b901561822046c0010092274c0248001047619fc1cb82f701b21f0c15386ff02fa051430480ab134203d40f5896b124a0b8426080d701190b8607a894508860a1a15cc0b9134d06ee15482910d59045608a80770221012600081bb0ace0c4415c804905420a7c17042b9862200040dd85670571012618880010376159c024839701b20cac1db433d89361482195c0d9072e0dc40dd4311837600042b3850307d214041888055051a137a188c1bb0002159c217833c8573205c3b941ef863626b20edc6a503de1b1a0ddc1db03761c641cb89dd0e7106ee0ed82f909de0ae441a82a30caa1aa40be831104820b9433b8857119e297c4a288e90c3a0e04241801f03750c460ed82a30e021c2c38b84b90e710b0e06c83b683b7076c06c8397076d076e0ed82c30dc5076e06c82a9054e0a4402a84ef03b60b9418841db847610cc1c481db091a05f40a281eb06560b22246c6f109721b1a0dcc4b90f1105ae0b581b903462312187c30f0ac111be04d8a0c88cb1f644cf44638f621e1c22d86dc885f0b94217446188f229ea216c47911dd106609182ee867b296c21688430a020fa423c8955001223bc008801311e20cf430d438987121a92108c4190a4907ae07a81eb042106be0d786e288ab180422b40db81b606aa228c869137e23ea227c2e504d510ce37486ab047605f40a288e30c4110be12083c0885b11fc1fc88268783148c28183c10827299c280846307df0d441f7440b89721e321f7c01108150f560cd813687a313bc17c43c582560f1c20d43a190f2279c07c439584e2090c0d5439386d628021c4c1dd0d690d4e26483c507290d261e3880a828b02e40a2433184b20cbe22684c8865712e42f1431184760a0c04487f8861f0f7c04d87cd0f9d0b2601e82c88617139c008401989e20062159c2b3061e11543bb8450858313c452042118476002c0558a3304220b0215cc2a905710bee3ff82a710a10afe272883285730a8438c42b387aa0e22115c2b30a0d080e00580030c45014e066805283e7295c0a8850280a71034029410d8472238c403410b923e244c06dc239123e019c101891d0ff1014e1a48885066226ea024c6a9054a036a00cc465050d0006085810d0002012402a801905160e4a00cc01900a60ec43c3852f0fe60a3c392866b0d69014e00c84e103e6014c36e84cd028614bc20687c9079a238414686c680a713840218053045614bc14786bc80a703fc1fb80bd10062964283896b09ce11fc029841314f508ae02184e104560a3c1f7422b923608ac10682b9051e1a9a15cc8e1074a25aa115c22b05f507ce1d8801883bb1aac25c86c0803303641db8509110600644a38357102e13944be411b89ca139c283847f0c91012608d80490de613a453385010a0611e41f288e88093046c1cb84e901b2142417b823b13a207740f983a114ce1404281891b08f20f940a880110012255400988f10a5e178c02180cd041a01220f9c053054a1b620eec90912d62acc48f816f13d9046e28481dd12fe006408d871083bb036428482f703ba1e4c00c86db0e520cbc3c241dd847613a4484896b1566247c012816f12ca07cc0cb410b8002043415c810b00a9046e28482f702360a14503410b857e0ad40ee80d90a1225fc00c831102162784150830a821703640858311853e0a9438087110d5212bc12084e907ee0cac282828101121704455827283bb0afc0ee835285e702fc0578014838f1e1c39584b90f6504360e386e3021a071c3c6800106220ec414580550f6a14bc17182f30e620afc32842f38f6a010c15086c30a5e050c14f86fd0f7e05f42068329089d09d605d8116838f0a8c08641619496))))) (q (q (q (ReplayFast.packedGroup 6 0x2de3a380b70f7e00c4148875c816f02dc37d80310eba0a343a340b780621d7400087c109c602dc281850114d20f9408340b78f5602dc06f87b900621d7400087c10f7e138c44c878b070e0c6c1cd85d50fa6115c40b86e1030e1bea06fc0310eba0a443a340b780621d743a3846d016e0a443df40b780621d7400088010f8101c611d866e80a714ac3f940318f72014c3d982cb0062014c3d9878b01f61bec038872f016e1efc23a831b070e03343708187008624b44d6820901361cec36040b78062014c3d9878b00e21cbc06684f701d61b0404d88790bb2152c06f86e080a7014c3df80fb0df600c4370818700e21cbc3c5842101b21e743ba8937076e02dc3e080ef0d82042e05e810a816f210c53482751001014e07d86fb006202dc15a80530f820b5414d874680a701c43978a910a56014a07dc0850f5603ec09487bf016e00c433c812d1176208414e8746825300c404287ab01f604a4096c7b300e20c9c397412986ae03b4281850107c2041e23e8a7881db139c2728a78803308ec531883f05a6041c00c81d881d71efc05b807102b20a141f883070a06141c0fc84e709ca138c17a8a7902520d8c08940858ffa093c022808504b500c633c80b70d3e085437d8031103a054c08c82d90d8100c633c80b7042a1bec183853504460b4c0968747006203b405982990d8100c601880eb114908564098045049e098a07dc2150d8102de33c80b7062e1a7c07d87ab00e21cbc180867905fe086c45986c1064f108448785d1085d0c5e180867909560bf610d82fe81f70c0403887fd01f6096c12786fb061e1e2c099872f064e15fc43582fd062d0c9e3dc86e10ed6010c18bc3b30d3d0c3e10482fe85fb1b843c5804311a503ee3fe80fb017e02f430d86c1047a011412986fb02e20a0416cc2990e8d02de05b87b284eb0f940fac47914f1073605f825a81f70c0433c82ff01f61b040a4853481f703fc17f80fb0e8e07343df81f509ca139c53c81670986094c12a8679016e1a7c038872f058a08bc3d982750ffa22dc3d54275804a03041f989e283eb19e410d84aa839b130c129825503ea1a7c40980b3049e073436041f58986094c33c853500e21cbc0a4814f0d821ecc03987ab0ffa093c0e6c2990df503ee261825504a613c407d800f010e09fc17f81d503ea073207dc4f30986094c12a80250cf2186c0b8827f01f60404079853505f903ee51380fa816f0bfc180821b0a75021605f861a80e301c43d580850eba012413a869e810b01c411c825304aa009413a80b701fe030404280c8816f08e412a82530cf21b044cc8371112605543bf40718472094c12a80250ffa02dc038861a85970ec43d542758472094c12a80e5019109b615282531026093c37d426384b602d430d424f832a064c30d421591c601144cc89570c3506de0278274836b110c089411b8986161207ec3c701f9046618382ff02b62082073c1b70a2e12dc48240d387661ea43c286db01a61c4412787af0f5604641da87a7081a046c3d68a61079e0694183872901d2039c4e0411b8f0a1eac17f8307023605340ad80e9042a20444b5825b040e1ca40bf84a7034a11b40e041198446086c408814d0232018c10f86f504121b6c0698711049e1ebc3c2877f06021ca4410874109c2069422084cb030e19b43b48791076a1e9c107840d065200ac50981b70306183430580cf091e16042dc81b500821f52127c785076a1eac1278729005618142fc826313620c1c37a8223043612844d788110f5a0b7c5494263829a056c40882dd0cb9093e16d87f90c56039c3e3422185b618ac1da873d11ba053432e84aa81a71b6c3c280d30e5208a43d581cb8652114208dc11b0a05034e069815b0395034e069821b05ae0bfa069c81101a60b641ca826c842b0d641c2420f881a07f62cc859b0aea16ec1eb41c186761f8c49c41b792ba145a08ec4eb1452148a085c3f71006141c26084e709ca0e9c1ae8009064d03be20680cd008604f44e680e1041e157c2b287df0bb615144dd83ab036e0b2c25b838d0382124a04ac4410636168c431406b81322752003c751012a1b3c3ae806b0d1a12e438f800712d5032611c89148177103c07783af0fda047204ac75b0eba1b3c003870503120254346804308b612e43ab871f076207c40cd82210176042c3cd80c90482201a0f8c33b114606da04ac32903120b8c32f87530e9a0ecc1da87570eb20e1c18d89f3012a273c1d485b7156d06f623e824e82eb0b8c22081bd13ed001e003875082171cd414b82210ebd02b64998878800f1d6c056808f000e1d5c18d88790bb217542c887d302ea1c14367818911a9001e003810b0d9e0ecc34680ad0eb2023c11c80bd123e1abc3ae819b10ea284419d410b82161c14367806b0d1a1c7c25c875c8217023c38f86cf07821d72056c3b5015a0ec43ab875b011e07f44848239021502b61d887570d1a1d6c1318704800f1c140038221042a1e6c05d80ad12b502ee110879e800f1d6c05d80070e0902ee3a881f10f3602c405d868d0eae098e22d86ce83e307c43ad8007800e01ac05f875701b61d4404781fd80d61a3438f831b070e03344d680430d9d07c6110870482eb01ac1db4073861e10ba035c06b07661d5a035c75b0ea201cc1da817500d61d7a0bac1750ea20c6c531873509c60e1c0f8871f045e) (ReplayFast.packedGroup 6 0x176024817d00b90db61c382f086271a1402486ec838f0acc2834151806213443cc844102a2182c2dd8313038e1e42189c36d072504ee2688312826b134409d40bb826a02ea178c4d305e1039e26880e682f30ecc0bc40ed85aa03b21a3c4d1068d0e16266849087071084200438188420ff21bfc42107f5058e210816286e3108420e436f88420ffa00ac43f0029057e0af8014829f053c00a436b87c200521b4c43b002905760ae801486c710dc00a435d886a00521a8c43d00290d2e1c18014867b10e400a432d882e005218ac41500290b461bf801485670fb400a423387e20052108c3b5002905660ac801482af055c5328262838f0ecc34a87810dae0db41b5836900860cdc2da85db0fc2071a0eac3b10029071e0a884b7075105461b5836f08b103ae533850308fa29f200ac03101d61b743c380150e5612e41d9869a802b03ac1d9869b002a071c0ea8742802b1e1c36e80430f620054389818902a21edc000875903e2084414b8742842f02fc11942118dba066c0d28a390e55075617284ef04820a0c1e28524826f075410b4115810a0524131824705a20bfa075c1150422005438980eb08d60542075c6bd026e087c07542118f4e1a6c00a84630e25071e00a8713052e054208ac1c7055e0542088c4ed042101b608a806d022104de09b81c7802a1c4a076ca65038e03b2135c1ab04d5056e13a82ff02b607620ebc241089d071e1318156826f054415686f68103085c12381d701e606d200ac1c70d36204c0a88081062a00542c280450d7a0ac437b4081838e1a6c1d987a70dba0544338876d0f2a02d44b587b10e5613543c38031034a0ca4220802b13e60f8c09b831b0c0a11cc04087cd0bf20cb415942c3870e12f401541c7838e0b0a179c0fb00a901c641f82d500e213bc17f852302e2075423441c78dba03640e382390ffa0954129880702de0bca197c25b02fe24b218ac23d047e00520a8c1510eb200043da81670f6e1ec440b86dd0dee061c18a869b076600c43d3878709a20ca41c389cf13e628041e68407067a209a18ac1510eb200043da816700920cbc3d3415180621ed40a887b10dba0c541e6835107661e9c1a58787070e264437b435988da05fc28083578986094a0a8c3b7062a1ed41c48150862b0c543da407584a60954012807486a31ed418a87b507f20fa41c48a7a862f0c5c1a6c14d02090d2e5118481043e200428084e707fa234424c88ca86830654518432f8f6a1edc421850114ce0f94230421183b20844031432780ca0a0a18bc24b05fe0b5c16543158a0e140c27384e508fe29ea163c4410061039e27082c7091e039a01fc03f112d0c4e11c87f904d6030c0cd80e10abe07de2ed87e1131d01ee1678a1d060207dc090807b00c509960d280cd04c90bf60428119029a091a06fc00f038a05f435b40038006037a042c00301090bd6001875481f7000c07d40ef800603ba05bc003016d06d600181b485d3000c24642e78006110a013c003004d0466001811885bb000c31b42d980060f2a165c00309550a1600189ec84fb000c2be427b8006237a13ac003116909ce001861484db000c39e4263800622ca127c0031141092e001877e8493000c3694247800617f2116c00306950876001834c8437000c18942178006085a10cc0030681085600188928407000c40e41f5800622420edc00305cd0766001883c82af000c2b6412980060862082c0030a6901b6001883080cb000c4104063800601b200fc00306b20d7c02780f3020a17f43d181ed02ae070c13e827b003e01b2006c00306260c54000860900ca00343108a1507310036001800d009218a431380650c3a000430484e306820d2c1a6825d0496201403140658006000430483150626003431389d7009218a41a689b710860a3c1ba400d801a000427b860903b600ce2f1805b0c41003600180010c12012431482a30c3a0d041c0866b13f20a7430b400b892e0b7429340038016000c00680330bc5018e150861680b712e4018403380160034001805b0be600cc01884b90766188a02dc00d0016000c02d806500c620442f1800d0016000c09480150be600cc26a838700620ca4309831b005627cc302860b01f21f342dc8a4482ab00ac018412d85aa13bc2914129806600341da82030cce00c425c864c820f08ec33141018912149a01ac04310c500ce08081070caa04a432c8035001a000c019800b05260a542f3861704de130c2998503147e0fa41a84129820219f408382970ca9041e32c8003028e28aa080c65900ca018c02d8035001a000c019800b11620904540867f04e60b3c000861e81db13bc291852501da11a4140827f04920d22076c00f048e0d2414140df8202110a042c30706020874410403180621c5c042874701be0a5436040df820e1efc11680ed01be140a083c0310e2e021414b874681d7054c1834085810a1d7433c80eb01f703bc0aa88b310420bf2077c301060e088c41040eb8d8203bc0188717010a1d7410f80ea81df1b0401887170f721b840c480850eba19e450e82ff02321cbc15a869f045202643b740eb85561bea06fc50107d207d205bc8b30886070c08181e8814b108420d408585ee0294018c0b7047600c43ae80850f56012434f897704da1b02042c0310eba00043e080b705d21efc0428031054e1d72042c0850df5)) (q (ReplayFast.packedGroup 6 0x1ebc3c780e502fe03240618031110603d2072c23904ae023c072826f07aa00c2081c51f029503de159836b002103d61948405139603ce220890281d70ef405240d78722086a05bc0010acd02c6290852503ea076c1038418814f0d0c16880150262107a051c38d019e0eaa040c6990d161114340407d86e62154463842c80c311e4188405182ba0c12025c0450095013e10f842903ca07fc17f404b8ffa185c0ca81cc800713dc14b82af0f4a1d2c00186c4803f0a0414382d310b9000e0be8003068a0d3c0f18609009e11ec1744003803e0204030800300a20d9427980f7036a012c0278249064d01460be8051022603d40798609004a1e8c00e81ed03860d6c03e806280c3007c1dd82e7023e098c08180f7038609f41b2401f803e0b9c053835f06ca0efc1de80a305b2018408740a3814e0d7c1b2801f05ce041c3d783cd02fa023c06b80b10e361a8c359873304520b8c3be87bd014626cc37282b500ca062403783250b2a0dda053c0a7132e019410f80ea814f007c173817d02fe02dc15a8065059e012c399810f011e035c012871b0c12029c35182e11115007e07b801f06c902de09b80b70605007e0be80f5003e1822083c3f507ce0d92075c17d10da07b40f3804f0392182415d836481bb059c0758500818b204c32080450c11022e06284790115031647683e9154d02c605880a70c11022e0b3850080ff149420c801480db1ea403686f500561d5c36d8187041a00c43c2807f0e520694043407f80561d5c03686f500fe0a9c3d6407f80561d5c03f806d0bba073c3b9408783660216451833a80ff00ac3ab800100da1bd436d869900621ea43c28043095215e42fc89af0f5a059c03f850080e3053c0af824703b20bfa036c24d00da1ebc000807080db0934036807080f30b6c176824705fd01b6036874100f2200414887ac80ef07b40f38077010901361a282ff05ae013410a408582460f8203cc07909021eb203cc06d0e8200ac148875680db0934036807182421d5a036c1290f5201b4277852505ca1ca4290848900e21d5c36d866d0ed200c409c83d30d321834062878480db08ec03c82c100da02142778087062a217c32488c103b50216042810680db021403c808b020e13bc11d8287038a037408a806d02c60d044098628822b021403c808b020e021c06e84ef10be080c27b83bd11960dfa06ec079010a1d5c11d810709de0a1c42f81c503b603744c988c2820f04a43ab408580f208ec083808b022a0a0c279814506e20494042414580f2022c08a827f03860214095c14f02be018a045c7ad01160ef442c411580f2041c3d782cf0e52133c0988247056a101c26c808507ae0454099852b0d760f743e44079878e04ac03c837102521d5c12383d6825300043d7408b8f5a13a404540878a3e13bc11d828300f313bc1e3823b01be04ac04381db0a3e09dc1f68129094e01e40f4408b8f5a1404533847d0c91021e277823b05020a0c0e48087028a12b431440878a4a0d24043808b066101fe236848100fe1bd2015c0310056034c15a82ff0056034c15a8105029a0c02015c1c1056a048401587af02ea1ca4162874101f61aec15588a70de905d609082310d7603ec0ba87408463048411882af0f5908c60908861052a1d020e0c6db0d32048417b87850f5206240cc872904621d040e082950d7506660cc88c883830b8c0c480350e5205d617a88f282431e1436d803102420bfc18382b501a61a640ba821511fe057a01ac1a5045e00d44068260824307043a087a90db61c44018802b0f5e082410f81050dea061c090824b056d0486104820302421fe415bc3170e5107063c286db0e2200c441f823b01f603bc12a817f004a023c0e0821f020a1f640a680c0838304cc08c8a1d0d321ca443987eb006900ae3d486db056e1bd40c3878500620fc401582cb01a60ad418284a104da2a4c39487ad034a11d40e0402b91fe00aa1f8c3f100550ade3c286db056e00c21f8c0670016286c1f1c4ed01490ade10f815b14061a640bac4b90e5100ae15b84ed09d61924168817500561bd410f83e3094e057c28d830482eb0adc27684ef0e8205d43d683ed05361bd215bca1b07f20adc18a83ed00561bd215bca1b07f214941f881d9056e057c4d843f987f2149401882b505b6034c394869908221b6a1fcc32d020a018c0af834b094e147c18243f18a4a263429081d90c9212740af835f00290ade0ba82b6805700ac3d6817589c6200424d847f08f2148418a864880571ea43c286db006226bc23a85f702ea1f84388833b0056066c4c0872882eb05d4149874082eb13bc16a852309120ca40ba43e383b2087c1f1830487db120c23d864887c7087c0a78063092e002c18a833d1172129c241864887c307fc031429f8eae00043d78a87053e212c29443d7810a0bfc0af806484631d5c03dca3900f620e2036c17d0476264c0368231028a18a2036c4f301ee01b21e5c159049505ae2718503147e24aa0a8c15102d50f260a88624818b054406243c582a224021e0c15111890dde0a88376876f054440443b582a216ba1d8c1510b890e660a88540872705442a8438982a214f218bc22f058a06944664199901a00d2059c96b0c5e0662055c31704950186025806480bb001c0598313017202ac05980490c46064c00086a300ba1a8427180610a05) (q (ReplayFast.packedGroup 6 0x58e4608034808b011401a41518b9e0e7203ec7bb0e2a08ec03e414f8f7a00043ad414d856a0bfa099c0490d39039e0d781d30dc600043af878d00861eec07381870d8600c40f8819b1472042614c805481cf00d41d986a10f1a016c398866b002e03ec3b340e183d61a0a065c3b30ffa188c006861e80a726c402980cb06de0da2065c04502b2238c084825b032a032a029c9b1008a0e5c1d987fd043e03840ac8273088a0014212827b00aa0654525860900a6188a070c3a50ffa011412d8195043208b41c181d481970864116837e802f00c400b80cb03aa1c42065c6c90e2a03840c380ca81c31c2c38a831b029a1a1c3648043088224f2065c0850e3600043828035043e0534343870b002e1b2438a80cb01360f5c38184b909c204d438040cb810a1c6c0008705006a087c00b81130d5100fe19588d6802f0534343870b0d92010c38a8441010a1c6c26580010e0a1c1c329840d09720ca438080e1068e22bc1c284bb071a030c065801710720cec381860d0c16039c2dc803f066a0e641c9831f06320ec429b81bf030205b2070c14d0e16021438d80010e0a1a1c36480430e2a17942c080e10412087c3b5803481c3021438d80010e0a1c2c0a686870d9212e438087150bc215d419d819b14721c0c2708329002e010c2b983370fda18ec2f2854b01c204cc2158305056a23f20a6c6c9010a1c6c26587150e1608441d982250e21005e06187070336067c0d1826f04e2091412182150c3a01bc00b83c08287134419485db0fc220a407c4141872a2622092c52707c6148a087c2df0a4e049418240858e2a0214382870b021e1c640a784e30d0e286c36481410256058c4cd8700821f021438280310e16050c08786870d9212e4380826d05fd043e38580310e2a0ecc108871107b20c6c1c384d10652273c1cd85cf0baa1b243f08573021e23e20a1c70b010a1c140188715056a0b6c16a87010e06136c11781430d0e034c0a286c88287021438282db0e021c2c01884b90d910216018870b0d921c5417b8329029a1a1c02484b90e221c040ea814102a2050c021832908821c1c32981730109053638a814f029a05ce27b83d082a3010c0a1853102e613bc488408582a202140f88935033e068c063c31f07810216021818103160f0406381a30109054626880e10abe176c5178764818f031c29c815082e701bc1bd81f50fba10c20a8c0cb0712082c0a8416f843e00d204ac0430129058e02d870a829f1b2438c84e30e2a053610883b30e161c440188123870e0c6c220832909a2048a0a0c71909c61b240a68711102e00d40c3803101e617fc2eb8a350281053638c84e3029a1c140b1814f07e622a20b1c03109c614244fd84b914e21c020a6c71909c605340a783e511d5053e09088e8829b000438d83f308fe209a0a2c4d3058504ee2818a3f06e904e61948347075e0e2c06583b6826f11c423b83b482431254090898c826304e409881368273042c09bc02b0ead042e1fb810b11d504c61fb837300aa0a4c01a412989d21d12093c5210a460b7c05241218a46047e09880a482270564183410d86020bfc0a78104820f002c0958014817314641968105094d02661728176806b041c06c8035072e23fc08940358d8e1bd405c86e7020e00d437e80990dda1bc401884b90dd219ac15486a681331bc405c8031020e00d437e84b90dd201ec04c829d0dd502e636386f90de200c40c48107008600d412684b903e21ba40cd80b91472049c37540b9806a1e7a04cc6e70d4e041c06c8909025205bc0864093817a238c3e8842502e6009c263403581261b9c08380350dda000406c83130dea0a8451d86a6812700c408381130de200d437686c70086000406c83130dea059c37f8143012608e40bc8329050a04ec12b82eb12261f644034093820e1b1c37884b90dd100d601a86c680d728d42ea87d301e60d6442040358de2026435386f90226041c01880350a02140c23684df07ca1bd40498a34806b01ac373810701b2130c27184e902ce094c03a87930dd605fc37482c50069026603586e70df2238c3788099011e02f405c86f50bce08f4129817f006203cc2ff85d7036221da04cc06b0dce095426184f880d71bc403586c70df2041c22d809880d7041c03586e901b21a9c14a806880d701ac35381070df2044c36389e501331bd440183f7032101ae08386f902260264363888d0b1e21ac035411383aa1bd408f846d02261b1c08386f10086036437c8abb08b61b9c09086e900eb08e403a411f823e1bf409b811f0a021bf209bc4e509ce071c46c41298dce1a9c15c896a82431b9c1c380cd135a023c04d86a702b20c1c104832e823f1b1c37c8113020e00c408f86f10dd20f2c03d81d50d4e1bac37a84db013604d208fc107006212e43784113820e036418981d50de9041e08f8113020e1bd43638031070e1bc449d832902421bfc2b386f915761104091c9f301f2101c290848913fe1164211854c82431bc4194893b073e27cc37c411f84221a1208ac13905f5044e08386f50dfa1a14363821107b21bc41c386f915760e6c2e785d50fc215cc01883290676273c087c1ad11ad00ee19481a509aa0e1c1cd85cf0baa176c3f081f70ae622bc22e80cf06660cd4224844706f200ec1e4410787661a1207ac2891089039616d882307c6149a064c7bd0766) (ReplayFast.packedGroup 6 0x24412a823f0362003431381470046188c0048629002a00740398616803b0074006805304b6009c0d781b70292045a013c01d0362095411f825b0122051c0118623001218a4113801505fe09ec15a88b703cd00360068254804700740d8825b0122095411f8613045a051c2f984c3044e298c02a8009002a008c0be850102a606b418340238c52189c26d8031028a178a00ec00900da001c1868049003a1a8405b81c6803b06c440981df04aa189c006c4c3038d0026004802300be014a004c009001a1ff4013825a801b131c00e83a68013002400380af017e0ecc00681c1008a17cc03c8033027d0036006805f838e067426183a504a9003600a800d012203c4011805307661ff402f81610c1208b410c821d0c461f4426c852b0d72271409e83dd081a1f24025c2b502de0bfa006c83f072e005402a800d04a610943fe83b304b6012c05f813f027a1824313814709c214ac1ee84cf058a293a011c009000d003611e825280130004004800d0f860bdc148805503b6032c0008009001a1f0c0e182a90d89003600080dd001302c411e823f076600340118801108629a41f281ab0011008e058823d047e0ecc006823b0472130c01880150046037c1f383f502420022011c0b1047a08fc1d9800d012202fc11c823b098600c417b84c7004601fc06f819f038a106407e8524816302c408080f700620ecc08980d7023a037c05e801c823b0e4426083b3100e0e8c4e1891304ad037e07081bb00e1035e26081db01be035a089c0b1099213bc02a83b301ee00c4089896b01c20a44038411389de01541d980bf015e02f400680f1121203841478062803b06c400e825880230044004800c820313b41c740f789c620044218a6907ca06ac1f740b18162131425f801504b211341a7811d08ce047c29040b1897e011414240718e62102c35040638d6a0774340400d801a188a02fc23f0122094416e405b870e110418d81430fe100f6268855b02f21814203810108b1007604880d6802b016c0ea804500da084400a817f012201c407b8623047e09540478112802b00f410881d500da016c12984c3002a05b40248190802b00f412984c304b608440ea805b00da017411f80c1004201fc00e823b1212017c02280630a42005420181d10942068a031c35d065a0bbc03187db0a4501fe03f852303f608040d1407f83fe07e40d140158a42127c00a405f807a08440ea805b06d20d8c1a8807f0266242412984c30476017a03fc35106c60da44b5825514c6130c02fc0b100be01fa099c05b00da01c40bf808f01ee044e34982c7015903de024800680e304cc3ad405b807a01c40e0403d83aa08440ae803d03de0574108803d022601143c681d700b6178c0de836b0566002202dc1d70422075447180f7032900f6022825b04aa024411f803d0c46016c2f1411382ba074c0b781e500aa08bc0898155006211040f484d903aa01b4108825d0f260e1c0f786190d261ad42e7846e82bb074c0ea806d02aa00c40df815d03da1a24303809b02f61c920f6c1ed12d5074e0e9800682ab074c003804502aa095412d823f0122184a0aac1e90dbe1e240f881d502a907c60ae81be83df074c00381e902aa1b7c04781ee83af13940eb4195837a141c28180c1032a06ac18541ef806205ee03688790baa1f4c42080f308da05fc0b781bf00ee04320aac04500da023c0f6817b02da1a8434489710d020f7c3e785cf0fc2055434e417b83da0114047804303de08ec128805502f6051c010804e83df094c0bf806d011e00c425c872d088202b618d80ac83db011406d41e98dca1e3c0ea87af0422011435181e7011e036c02183870e6603340f787bc83cf011412a825b047e024430441d383aa0844209416b8d46016c399402781e2009a01ac16b0069067e0cf80348323064401a412f825e00d2029c053006904c60e98130822b074c08a413b827600d2038c071006901e603c8034809b013401a41e587ae00d2025c04b00690316062803481bb037401a41e385ea00d2027c04f006901de03b803483c30bf401a40ed83a603b20efc6410069076e10b803481bf037c01a407583a601d200cc1d30031075e51f8034839b074c3ec41c9908e00d20e3c8170069071619f80348387099c01a41c1849e00d20dfc9b1006906f644a8034836f091c01a41b583a61dca0d8c82f006906be0ef8034835b078401a41ab88fa00d20d3c1d3090d065e0e98196832b121401a4193890200d2078c193006902460ca8034810708dc0788091071a020c2f283ac8347079401a400389ee000c3cb419f836e02f413389a105b90646400850306d606f20c5c06d0e2101f603e874483030b2c18240b98256286c005833d017105de0c581770a060f940c0418b82ee299c2d88500830323fc0b6417d8a06299c1c0417782ee00d4274868b06aa20620bbc4e9117e1394097c485043e0c2447040b3825e13a445f868b08fe28dc34080b3052a1a1a059c8bf08fe28dc4b58177074a02ca097c12f0d1a205c01a816d11fe2184401885282f315c41d4412f82da00043518167132a1a1c40b812f05d608e447f81790356036c2328806825f2a4c29287f9093604bc07584fe81eb075c0d380f5040a1bba0bac44102e905b60b681778456140a0b6c16d08f20acc45f850082eb21040b9c1430bed05b61b582b30e11)))) (q (q (ReplayFast.packedGroup 6 0x1b5420683a1013a00f200ac009005600c422084d3001600a40d28187002a1e3c3b1840d070e0074281850114ce0f34236847906fa114c3f289df077217dc2ff848b06460c842ed85d701460e741e4808f046a236a00ec4c309ae13a408d825500aa1ad4047822f07b618640a84015801201e40184011801a002c003814f00021e3c372801507661ebc18d89fd00210056005800700021e3c4f480070016000418d87970023005c0048339006100361088031001a002c008800700021b92008c00d01561b2a007c301069a0462006c00f002e00340058011000e00044f44011876600aa006c01105c6002c194800d00261ef2006c001073e001c4f9800c8023002c3c78725000202ac003400f80160ecc00e806d000e003c0558724801f002c00e8007001201e4006c0ab0e59002e0058007001a00540118085001200c400789410f121b7c194801109c600b42bb80270e5a073c2ee81b4804f138c004820d034a009c0d9805702fe0592016c3870bb61f841d48405080e030c290848908be066c0d289bd0e5900460428009072e0452007c023010a00340078031001200541cb800b000e00b401781150022138c0a5803304760162019c033107e0162019c1cd089a0d4a017c079001100b60118085001a00c400a800f0daa00f40bf835700b605d41e683d908da209c37140238016001c5378022805300bc014802d007e1992011c031002a003c01a805509de00cc005800700461e3409186e28067002c00380230066002c00388f70f7500ce0058a09000d005600a83b30019009e2cc8575065207f44ec845e802b002c14f818a801b0054013800b000e003417c4027802a009c02a40218bb604e200ac4ef00420b9400a4023854e008a010c00d0016001c01880e100e2008415380088043002c003800d01c20084038400d8016001c01984e31086140453483e508f2003201cc83f14c6073441d403580160a2c003403391fe003a013c00b000e0a340044023801200861518084802b090414180890131004e0c4803c801f003c0ea80850016001c1088031002601240f58411004603d4504401380160844007808502da2a2a007c00f0012002c1538006801f003c108800b000e1a8402481d500d9003e108800b000e138c0b6804903e601b2005c00b001e138c27780550026021400784ef00aa138c00582970f19003e00a84a10016003c36a401b855e1a02007c01500621224005804f004e003c39281a507a6183400d859d0d2603340a6825e8037005400581030041003e16d8021001d005650d806700161b540188523025a015416f810500360214411800b0e4a00cc3498027008a0a4c00a8295005604ec3c6403385be04140ad401b8a460b7c09680550a42002c0758503002700cc3c6400b801613b450d81110446006c290831502b6004a00dc49b00b9004e00d8013010a002c00480ed00aa00c400788ff006a0f94421401b80260214018800b09da286c0888223004e110413d806f0772002407680550da2192c34186a509a20ca4029800f0d96060c11780cd011a020c15a80bb04d206a43918393012e0c7c0c78039008e04dc00d845480a7002c276804f9436019a005c00b009e014a028c1a10d39013e02f84e3009e004c042800901da00cc02a404f8026021401880090f761b8c0c3804f0dc600c400780708017004c042805f094a128c24d800909c613ac0d388cb00e6043c052800b04ea0b2c0284079830e00f2039c1070a3a0d8c182405f9436017c24d812700cf04ac13a405f80ba148c16f81d9020a129c093834a80bb12840ad880100a2014e05c827480a3004c042800901da0154018800f006a0a6c371403580120a6c03840138026009c0b780ed0ecd004e0098189006200d4027c3b3005600f607985ff0b7217dc2ed831b06520e1c07c82110666108c4e74035806a00f4009803108820624344800f133607540ac802b0d0202840564035807a004c06c845b005607540078034807b004c01881a5045206240e58087056a0c3a01ac2f70c660aac01a86610e61004e01880130d9600f4341800f03aa266c01580b9070e11b41b3403d80260884365401380621104194822900261a0c1d9815b0056088c0b7838703b2063401e80f309ae05ca009c44106520b8c0668013056a0b540ec844b00aa16642cd85750b760a4c22c83af0912101c0b1898d133a1482009c441011a138c00986e2808b0624132403385360022013c2ff0dbe056c01882db0e5a06e434e40218302014403384970249005616a82c880270abc14b86a502ae0152008c34f0025000e00386610006004400784970596266a007c2db0022125c007801501aa266a00ac2db0281003e007824504d5004e275812080230b6c39b80e4801b004c0084009801a002407481bf004d0026029800d008a00cc4b8800900da023c00a86810042188c11f825302fe1a4c43f85d50fa603cc0184021801a009c0228091004220fc027405380661a74013800d01d206fa019c009002a036447f4027800e00040138167038d009e004806d0092003402e80270d020aa435040278002003405a80a90066014c154802680a701143134033818a003405480b5001200540228a69108608b41c04027801201b4024800d0d0202d4054861701e22892011c71f0e520124344401d80020324399400d84b6) (ReplayFast.packedGroup 5 0x34028802710c21c9c00b400f80221b7c008801f004a0004003802d0d7e003434e802b0062003c3c4802f03260aac00b8019004e00d4396402f805a1afc42a850100aa1394273802f106500d610985930f8900b652e842d0a0228dc15f402580221eea00fc0110f76004400f850713b610b200fc01107e60f9421689ef10650046008801f004a0004003802d005500ce14a8016805f0a64097402d805a0fcc4b0402d805a13944a9402d8a060184280402580221b8a00fc0110dc6004400f802d002e0e5c007800d12c20f3401282cd0136009c365840d04f1009600484c309ca139c27e825504a625540e68025146e0302016c001000e00b40e481c703ae139c0978954805b00c40008007031a1b5407982930bfe01542eb80fb146a1a9200fc011001a1a0a008c001000e003400881770d41004e27082c5045e0db2008c001000e004c00b8011001a1e3400f82ab0d6a04c4014c39711fd007e0e481c703ae139c097837c80270004003800d001200c400f80ff00260422013c009001a01d200fc011001a23fc004800f00020e5c07381310d6900460068011002e0024018801f004e00a4085807500c500a600688fe804f01c4361866b11fd007e00880170012003403a801e80470ca411c804301b6247c0b4819b06760f0c30585b9066a0104063401f8002001c0088031002e0024006807100d600ac00f84c309ca139c12a8253017e0e9401b8196803f14042818479097224aa009c07b047620fc5318071039a00941b984e9032e05c400f4011801e0004003800d0312116c0158031002205bc0118013052a0bfc02a82cf039201c2011c001000e03ec0f18055000a0b140cc40138002001c0b7800d0d86018c0e481c7032601341b0401188b6039c09882ab00c60a4c034400f80161f0c0b3808b038e1b1400782ab002d003e005878f02ce071c372800d00ea05aa000c001054e002415180168003002c00087c302ce022c362850b002e0a94004400d801a097400582110022004c00780550046007454b878d0dc61f0c16280d3044a00c2011c7bb003b0a5c14d80158012005a007c011001e0464111806480270ecc00680110062134c108800b0056004c3de87890cea1dc436f81a5081a0ca410780f90bc215cc2ba804108ba117c2248447091e005400c8a1301a2033c1c983990a6e0f1418e803a8033005c00484f700aa04a403e83730032215200ac00b0f7a10341f5866905e61afa009c011005600c4108800d0016005400b8229003a004c3c783870046015407d81e105561ad2011c2c509c20bc200ec6e50daa1034194803d07d606140714015806200ac00580150dca)) (q (ReplayFast.packedGroup 4 0x842f4400b801e0004003801d021a0154032815f01dd000e0088001000e003400586a30f7a000c0ea802b063600c437284410086116c00b8009030e24f2001c00b0002001c00686a30022003c00c802b00621b9425c816b0006005c335807b1415006600680288023003c000800700221ad400ac0fb0027007402a401185620abc00a400f8002001c005800f00321e3400f86b50032003c0128725001a03fc018800b0f1e0044000800703aa00ac34986d5008a005c004803900260152012c00f00321e34005800d0002001c4308055003e1ad40138032803f05641198a5d021a2964053837c803300440078001000e00340ea802b0032007c01286e302da00c404d86cb10f2279c15e4025803e1b8c00f80190002001c00781d500560044006800b02da00c4430809b0dca01542708134803f0004003800f03aa00ac008800d003e009405986a0804b116c0138016803f004400c8001000e003c0ea802b001a007c0b6803108b6026c22080170012061c056401f801a00b200cc001000e003c0ea802b0022003400c801f004a00b60388030804b0004003800f0022007c006816d0062116c00b86070012061c04a401f801a007c0b6845b002e01d4004401f87961b0a00cc00f0dc61a94119896080231e24000800700621eec01686bf0dbe) (q (ReplayFast.packedGroup 3 0x660028013002e003c15786a4800b0004003800f0006002c2958013002e0ab407d81e300aa1fcc00240138002001c00c802b00260f34049800f0016004c1ee8011002a00c4001852b001a1034483848f0d4a1ac4031802312d5004e0078015001211d40188003001614ac26c84fb0c6217ec49c817f107e004a00cc031001e0054001800b0a5613640088001000e0f6400c8017001211d42b4401986360f6429584d9013e0ab443b85d302de175423687d301e605fc183807705fd005601880110dbe010c00080070ee219d400184cb001e002c295840d120e123c2458019002a1afa00cc329027a109c218837906f6) (ReplayFast.packedGroup 2 0x340058029001a00140078001000e00c40018689002200240f1801b002d00461568017003a0ac4040400380060034002800f001614ac0088683081a000400381a5079e2984485805501f61a04158804a800b001400080070062004400780150026005c156816f05fe0ad400c818903320abc3558a1d0b7d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717823 : (runProg 6 (evenMask 217) (s1717823,get4 s1717823 0) p1717823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h43 h58 h92 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have good : Claims4 f s1717823 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1171 71),Z2379,Z3783⟩,⟨(R u1 Z389 1),(R Z1495 u94 94),(R u120 Z2794 120),Z3939⟩,⟨Z679,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4017⟩,⟨Z868,(R u120 Z2053 120),Z3515,(R Z4103 u100 100)⟩⟩,⟨⟨(R u65 Z66 65),(R u120 Z1224 120),Z2435,Z3840⟩,⟨Z459,(R u30 Z1512 30),(R u120 (R u116 Z2892 116) 120),Z3958⟩,⟨(R u71 Z736 71),Z1729,(R (R Z3258 u123 123) u128 128),Z4036⟩,⟨Z922,(R (R Z2143 u44 44) u58 58),Z3610,Z4128⟩⟩,⟨⟨Z160,(R u121 Z1274 121),(R u57 Z2490 57),Z3886⟩,⟨Z488,Z1562,(R u121 Z2940 121),(R Z3975 u115 115)⟩,⟨Z776,(R u101 Z1890 101),Z3328,Z4056⟩,⟨(R Z1047 u5 5),(R u101 Z2310 101),Z3663,(R Z4161 u115 115)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1363 u28 28),(R u37 Z2703 37),Z3910⟩,⟨(R (R Z571 u28 28) u44 44),Z1590,(R u57 Z3118 57),(R (R Z3994 u84 84) u115 115)⟩,⟨Z806,(R u101 Z1940 101),Z3433,Z4078⟩,⟨Z1115,Z2358,Z3721,Z1115⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,(R u43 Z2383 43),Z3789⟩,⟨(R u65 Z424 65),Z1499,Z2806,Z3943⟩,⟨Z691,(R u37 (R u1 Z1666 1) 37),Z3211,Z4021⟩,⟨Z879,(R u57 Z2070 57),Z3563,(R (R Z4108 u100 100) u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1239 57),Z2444,Z3866⟩,⟨Z469,(R u30 Z1516 30),(R u57 Z2919 57),Z3962⟩,⟨(R u71 Z745 71),(R u43 Z1773 43),(R Z3263 u123 123),Z4041⟩,⟨Z935,(R (R u43 Z2191 43) u44 44),Z3616,(R Z4134 u114 114)⟩⟩,⟨⟨Z285,(R u121 Z1280 121),(R u57 Z2503 57),Z3898⟩,⟨Z499,Z1571,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3981 u84 84)⟩,⟨Z787,(R u101 Z1896 101),Z3338,Z4063⟩,⟨Z1058,(R u101 Z2320 101),Z3690,Z1058⟩⟩,⟨⟨(R u71 Z331 71),Z1367,(R u101 Z2742 101),Z3918⟩,⟨(R u108 Z585 108),Z1595,(R u121 Z3138 121),Z4000⟩,⟨Z811,(R u37 (R u7 Z1962 7) 37),Z3439,Z4085⟩,⟨(R Z1126 u94 94),Z2365,Z3758,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1199,Z2392,Z3821⟩,⟨Z441,(R u30 Z1504 30),(R Z2829 u56 56),Z3947⟩,⟨(R Z701 u94 94),(R u101 (R u65 Z1692 65) 101),Z3234,Z4025⟩,⟨Z884,(R u121 Z2100 121),Z3570,Z4114⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1250 57),(R Z2460 u44 44),Z3876⟩,⟨Z477,(R u30 Z1520 30),(R u57 Z2923 57),Z3966⟩,⟨(R u71 Z751 71),Z1831,Z3280,Z4048⟩,⟨(R Z991 u28 28),(R u124 (R u108 Z2261 108) 124),Z3632,(R Z4147 u114 114)⟩⟩,⟨⟨Z293,Z1322,(R (R Z2562 u52 52) u58 58),Z3902⟩,⟨(R u43 Z512 43),Z1581,(R u57 (R u43 Z3013 43) 57),(R Z3985 u84 84)⟩,⟨Z795,(R u101 (R Z1904 u69 69) 101),Z3384,(R Z4067 u100 100)⟩,⟨(R Z1075 u69 69),Z2332,Z3708,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1392 u92 92) u123 123),Z2760,Z3925⟩,⟨Z605,Z1603,(R u121 Z3149 121),(R Z4005 u100 100)⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1988 71) 101),Z3479,(R Z4091 u114 114)⟩,⟨(R u7 Z1148 7),Z2371,Z3762,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1212 120),Z2424,Z3833⟩,⟨Z452,(R u30 Z1508 30),(R Z2858 u115 115),Z3951⟩,⟨Z705,Z1724,Z3251,Z4032⟩,⟨(R (R Z914 u84 84) u114 114),Z2126,Z3577,(R Z4120 u114 114)⟩⟩,⟨⟨Z156,(R u121 Z1265 121),Z2470,Z3882⟩,⟨Z483,Z1557,(R u57 Z2927 57),Z3970⟩,⟨Z768,(R (R Z1844 u44 44) u52 52),Z3321,Z4052⟩,⟨(R (R Z995 u28 28) u52 52),Z2276,Z3656,(R (R Z4153 u114 114) u115 115)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1339 u94 94) u122 122),(R Z2615 u52 52),Z3906⟩,⟨Z546,Z1585,(R u57 Z3106 57),(R Z3989 u84 84)⟩,⟨Z800,(R u101 Z1933 101),Z3390,Z4072⟩,⟨Z1106,Z2341,Z3715,Z1106⟩⟩,⟨⟨(R u71 Z364 71),Z1489,(R u120 Z2781 120),(R Z3930 u115 115)⟩,⟨Z644,(R u30 Z1608 30),(R u30 Z3178 30),(R Z4011 u114 114)⟩,⟨(R u65 Z853 65),Z2022,Z3509,Z4099⟩,⟨(R u71 Z1163 71),Z2375,Z3776,(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1172 71),Z2380,Z3784⟩,⟨Z410,(R Z1496 u94 94),(R u120 Z2795 120),(R Z3940 u84 84)⟩,⟨Z680,(R (R Z1656 u94 94) u128 128),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4018⟩,⟨Z871,(R u120 Z2057 120),Z3519,(R Z4104 u100 100)⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1228 120),Z2437,Z3841⟩,⟨Z460,(R u30 Z1513 30),(R u120 (R u116 Z2897 116) 120),Z3959⟩,⟨(R u71 Z739 71),Z1732,(R (R Z3259 u123 123) u128 128),Z4037⟩,⟨Z924,(R u108 Z2147 108),Z3613,Z4129⟩⟩,⟨⟨Z161,(R u121 Z1276 121),(R u57 Z2493 57),Z3895⟩,⟨Z493,Z1563,(R u121 Z2941 121),Z3978⟩,⟨Z777,(R u101 Z1891 101),Z3333,Z4058⟩,⟨Z1051,(R u101 Z2311 101),Z3665,Z4167⟩⟩,⟨⟨(R u71 Z327 71),(R Z1364 u28 28),(R u101 Z2729 101),Z3914⟩,⟨(R (R Z572 u28 28) u44 44),Z1591,(R u121 Z3132 121),(R Z3997 u84 84)⟩,⟨Z807,(R u101 Z1941 101),Z3434,(R Z4079 u100 100)⟩,⟨Z1121,Z2359,Z3722,Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1187,Z2385,Z3791⟩,⟨(R u65 Z431 65),(R u30 Z1501 30),Z2817,Z3944⟩,⟨Z693,(R u37 (R u1 Z1672 1) 37),Z3220,(R Z4022 u100 100)⟩,⟨Z880,(R u57 (R u43 Z2076 43) 57),Z3564,(R (R Z4109 u100 100) u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1244 57),Z2455,Z3868⟩,⟨Z472,(R u30 Z1517 30),(R u57 Z2920 57),Z3963⟩,⟨(R u71 Z746 71),Z1788,Z3267,Z4043⟩,⟨(R (R Z966 u84 84) u115 115),(R (R u43 Z2193 43) u44 44),Z3618,(R Z4135 u115 115)⟩⟩,⟨⟨Z287,Z1282,(R u121 Z2532 121),(R Z3899 u84 84)⟩,⟨(R u43 Z500 43),Z1572,(R u57 Z3010 57),(R Z3982 u84 84)⟩,⟨Z788,(R u101 Z1898 101),Z3339,Z4064⟩,⟨Z1064,Z2325,Z3691,Z1064⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1389 u92 92) u123 123),Z2748,Z3920⟩,⟨(R u108 Z587 108),Z1597,(R u121 Z3142 121),Z4001⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1971 7) 37),Z3463,Z4086⟩,⟨(R Z1127 u94 94),Z2367,Z3759,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1205 u56 56),(R u43 Z2394 43),Z3823⟩,⟨Z444,(R u30 Z1505 30),(R Z2830 u56 56),(R Z3948 u100 100)⟩,⟨(R Z702 u94 94),(R u101 (R u65 Z1703 65) 101),Z3235,Z4027⟩,⟨Z895,(R u121 Z2109 121),Z3572,Z4115⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1251 57),(R Z2461 u44 44),Z3877⟩,⟨Z478,(R u30 Z1525 30),(R u57 Z2924 57),Z3967⟩,⟨Z758,(R (R Z1839 u44 44) u52 52),Z3317,Z4049⟩,⟨(R (R Z992 u28 28) u52 52),(R u124 (R u108 Z2265 108) 124),Z3644,(R Z4148 u115 115)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z2563 u52 52) u58 58),Z3903⟩,⟨Z525,Z1582,(R u57 Z3014 57),(R Z3986 u84 84)⟩,⟨Z796,(R u37 Z1906 37),Z3385,Z4068⟩,⟨Z1076,Z2333,Z3710,Z1076⟩⟩,⟨⟨(R u7 Z341 7),(R Z1393 u123 123),Z2770,Z3926⟩,⟨Z628,Z1604,(R u121 Z3150 121),Z4007⟩,⟨(R u65 Z845 65),(R u101 (R u71 Z1999 71) 101),Z3483,(R Z4092 u114 114)⟩,⟨(R u7 Z1149 7),Z2372,Z3763,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨Z61,(R u120 Z1217 120),(R Z2430 u107 107),Z3835⟩,⟨Z453,(R u30 Z1509 30),(R u120 (R u116 Z2886 116) 120),Z3953⟩,⟨(R u7 Z713 7),Z1726,Z3252,Z4033⟩,⟨Z917,(R (R Z2138 u44 44) u58 58),Z3578,(R Z4121 u114 114)⟩⟩,⟨⟨Z157,(R u121 Z1268 121),(R u108 Z2474 108),Z3883⟩,⟨Z484,Z1558,(R u57 Z2928 57),Z3971⟩,⟨Z770,(R u37 Z1874 37),Z3322,(R Z4053 u100 100)⟩,⟨(R (R Z996 u28 28) u52 52),(R u37 Z2287 37),Z3658,(R Z4156 u114 114)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2616 u52 52),Z3907⟩,⟨Z548,Z1586,(R u57 Z3112 57),(R Z3990 u84 84)⟩,⟨Z801,(R u101 Z1934 101),Z3410,(R Z4073 u114 114)⟩,⟨Z1108,Z2342,Z3716,Z1108⟩⟩,⟨⟨(R u71 Z368 71),Z1490,(R u120 Z2783 120),Z3935⟩,⟨(R Z647 u69 69),(R Z1631 u28 28),(R Z3179 u58 58),(R Z4012 u115 115)⟩,⟨(R u65 Z854 65),Z2029,Z3510,Z4100⟩,⟨(R u71 Z1165 71),Z2376,Z3778,(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1174 71),Z2381,Z3786⟩,⟨(R u65 Z415 65),(R Z1497 u94 94),Z2799,Z3941⟩,⟨Z682,(R (R Z1657 u92 92) u128 128),(R (R Z3209 u94 94) u122 122),Z4019⟩,⟨Z875,(R Z2059 u100 100),Z3550,(R Z4105 u100 100)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1229 u84 84),Z2439,Z3854⟩,⟨Z461,(R u30 Z1514 30),(R u120 (R u116 Z2898 116) 120),(R Z3960 u84 84)⟩,⟨(R u71 Z740 71),Z1735,(R (R Z3260 u123 123) u128 128),(R Z4038 u100 100)⟩,⟨Z926,(R u108 Z2156 108),Z3614,Z4131⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u121 Z1277 121),(R u57 Z2497 57),Z3896⟩,⟨Z496,Z1566,(R u121 Z2942 121),Z3979⟩,⟨Z778,(R u101 Z1892 101),Z3335,(R Z4059 u114 114)⟩,⟨Z1054,(R u101 Z2313 101),Z3670,Z1054⟩⟩,⟨⟨(R u71 Z328 71),(R Z1365 u28 28),(R u101 Z2736 101),(R Z3915 u100 100)⟩,⟨(R u108 Z576 108),Z1592,(R u121 Z3136 121),(R Z3998 u84 84)⟩,⟨Z809,Z1957,Z3436,(R Z4080 u100 100)⟩,⟨(R Z1123 u94 94),Z2361,Z3724,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1193,(R u43 Z2388 43),Z3792⟩,⟨Z436,(R u30 Z1502 30),Z2821,Z3945⟩,⟨Z696,(R u37 (R u1 Z1677 1) 37),Z3232,Z4023⟩,⟨Z882,(R u57 (R u43 Z2080 43) 57),Z3568,(R Z4112 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1245 57),(R Z2456 u44 44),Z3874⟩,⟨Z473,(R u30 Z1518 30),(R u57 Z2921 57),Z3964⟩,⟨(R u71 Z748 71),Z1819,Z3268,(R Z4044 u114 114)⟩,⟨Z973,(R (R u43 Z2194 43) u44 44),Z3619,Z4138⟩⟩,⟨⟨Z289,Z1288,(R (R Z2537 u114 114) u115 115),(R Z3900 u84 84)⟩,⟨(R u43 Z503 43),Z1574,(R u57 (R u43 Z3011 43) 57),(R Z3983 u84 84)⟩,⟨Z790,(R u101 Z1899 101),Z3341,Z4065⟩,⟨(R Z1072 u69 69),Z2329,Z3696,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1390 u92 92) u123 123),Z2753,Z3921⟩,⟨(R Z593 u92 92),Z1598,(R u121 Z3143 121),Z4002⟩,⟨Z833,(R u37 (R u7 Z1973 7) 37),Z3469,Z4089⟩,⟨(R Z1128 u94 94),Z2369,Z3760,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1206 u56 56),Z2411,Z3825⟩,⟨Z450,(R u30 Z1506 30),(R u120 Z2834 120),Z3949⟩,⟨(R Z703 u94 94),(R u101 (R u65 Z1704 65) 101),Z3236,(R Z4028 u114 114)⟩,⟨Z907,(R Z2112 u107 107),Z3574,Z4118⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1253 57),(R u108 Z2466 108),Z3880⟩,⟨Z480,Z1553,(R u57 Z2925 57),(R Z3968 u100 100)⟩,⟨Z762,(R (R Z1842 u44 44) u52 52),Z3318,Z4050⟩,⟨(R Z993 u52 52),(R u124 (R u108 Z2268 108) 124),Z3652,Z4151⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2565 u52 52) u58 58),Z3904⟩,⟨(R Z541 u107 107),Z1583,(R u57 (R u43 Z3015 43) 57),(R (R Z3987 u84 84) u100 100)⟩,⟨Z798,(R u37 Z1907 37),Z3386,Z4069⟩,⟨Z1103,Z2335,Z3712,Z1103⟩⟩,⟨⟨(R u7 Z344 7),Z1447,Z2771,(R Z3927 u114 114)⟩,⟨Z631,Z1605,Z3155,Z4008⟩,⟨(R u65 Z847 65),(R u101 (R u71 Z2000 71) 101),Z3486,(R Z4093 u115 115)⟩,⟨(R u71 Z1158 71),Z2373,Z3764,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1222,Z2432,Z3837⟩,⟨Z455,(R u30 Z1510 30),(R u120 Z2888 120),(R Z3954 u114 114)⟩,⟨Z728,Z1727,Z3253,Z4034⟩,⟨Z919,(R (R Z2140 u44 44) u58 58),Z3579,(R Z4122 u115 115)⟩⟩,⟨⟨Z158,(R u121 Z1270 121),(R u108 Z2479 108),Z3884⟩,⟨Z485,Z1559,(R (R u57 Z2929 57) u58 58),Z3973⟩,⟨Z771,(R u37 (R Z1888 u5 5) 37),Z3323,Z4054⟩,⟨Z1028,(R u101 Z2304 101),Z3660,(R Z4157 u114 114)⟩⟩,⟨⟨(R u71 Z320 71),Z1341,(R Z2618 u52 52),Z3908⟩,⟨(R (R Z569 u28 28) u44 44),Z1588,(R u57 Z3116 57),(R Z3992 u84 84)⟩,⟨Z803,(R u101 Z1937 101),Z3417,(R Z4074 u115 115)⟩,⟨Z1109,Z2345,Z3718,Z1109⟩⟩,⟨⟨Z386,Z1493,Z2788,Z3936⟩,⟨(R Z651 u69 69),(R (R Z1653 u92 92) u94 94),Z3192,Z4015⟩,⟨Z859,(R Z2034 u56 56),Z3512,Z4101⟩,⟨(R u71 Z1167 71),Z2377,Z3780,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1175 71),Z2382,Z3787⟩,⟨(R u65 Z418 65),(R Z1498 u94 94),(R Z2804 u114 114),Z3942⟩,⟨Z685,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4020⟩,⟨Z877,(R u57 (R u43 Z2067 43) 57),Z3551,(R Z4107 u100 100)⟩⟩,⟨⟨(R u65 Z71 65),Z1235,Z2443,Z3861⟩,⟨Z467,(R u30 Z1515 30),(R (R u120 Z2909 120) u128 128),Z3961⟩,⟨(R u71 Z742 71),(R (R Z1761 u100 100) u114 114),(R (R Z3262 u123 123) u128 128),Z4040⟩,⟨Z932,(R Z2168 u122 122),Z3615,Z4133⟩⟩,⟨⟨Z264,(R u121 Z1279 121),(R u57 Z2499 57),Z3897⟩,⟨(R u43 Z497 43),Z1568,(R u121 Z2944 121),(R Z3980 u84 84)⟩,⟨Z779,(R u101 Z1895 101),Z3337,(R Z4060 u115 115)⟩,⟨Z1056,(R u101 Z2317 101),Z3689,Z1056⟩⟩,⟨⟨(R u71 Z330 71),(R Z1366 u28 28),(R u101 Z2738 101),(R Z3916 u100 100)⟩,⟨(R u108 Z579 108),Z1594,(R u121 Z3137 121),Z3999⟩,⟨Z810,Z1958,Z3437,Z4084⟩,⟨(R Z1124 u94 94),Z2362,Z3756,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1194,(R u43 Z2389 43),Z3820⟩,⟨Z440,(R u30 Z1503 30),Z2824,Z3946⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1678 1) 37),Z3233,Z4024⟩,⟨Z883,(R u121 Z2096 121),Z3569,(R Z4113 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1248 57),(R Z2458 u44 44),Z3875⟩,⟨Z476,(R u30 Z1519 30),(R u57 Z2922 57),Z3965⟩,⟨(R u71 Z749 71),Z1822,Z3274,(R Z4045 u115 115)⟩,⟨Z976,(R (R u43 Z2195 43) u44 44),Z3620,Z4139⟩⟩,⟨⟨Z290,(R (R Z1312 u28 28) u58 58),Z2560,Z3901⟩,⟨(R u43 Z509 43),Z1580,(R u57 Z3012 57),(R Z3984 u84 84)⟩,⟨Z794,(R u101 Z1901 101),Z3382,Z4066⟩,⟨(R Z1073 u69 69),Z2330,Z3707,(R Z1073 u69 69)⟩⟩,⟨⟨Z334,(R (R Z1391 u92 92) u123 123),Z2758,Z3922⟩,⟨Z602,Z1600,(R u121 Z3144 121),Z4004⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1974 7) 37),Z3477,Z4090⟩,⟨(R u7 Z1139 7),Z2370,Z3761,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨Z35,Z1210,Z2418,Z3830⟩,⟨Z451,(R u30 Z1507 30),(R u120 Z2841 120),Z3950⟩,⟨(R Z704 u94 94),Z1723,Z3237,(R Z4029 u115 115)⟩,⟨(R (R Z913 u84 84) u114 114),Z2117,Z3575,Z4119⟩⟩,⟨⟨Z155,(R u57 Z1254 57),(R u108 Z2468 108),Z3881⟩,⟨Z482,Z1554,(R u57 Z2926 57),Z3969⟩,⟨Z765,(R (R Z1843 u44 44) u52 52),Z3319,Z4051⟩,⟨(R (R Z994 u28 28) u52 52),(R u108 (R (R Z2271 u100 100) u107 107) 108),Z3653,Z4152⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z1338 u92 92) u122 122),(R (R Z2567 u52 52) u58 58),Z3905⟩,⟨(R Z544 u107 107),Z1584,Z3105,(R Z3988 u84 84)⟩,⟨Z799,(R u37 Z1909 37),Z3388,Z4070⟩,⟨Z1105,Z2340,Z3713,Z1105⟩⟩,⟨⟨(R u71 Z362 71),Z1487,Z2772,(R Z3928 u114 114)⟩,⟨Z635,Z1606,Z3158,Z4010⟩,⟨(R u65 Z849 65),Z2011,Z3508,(R Z4094 u115 115)⟩,⟨(R u71 Z1161 71),Z2374,Z3775,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1223 120),(R Z2434 u107 107),Z3839⟩,⟨Z456,(R u30 Z1511 30),(R u120 (R u116 Z2891 116) 120),(R Z3955 u115 115)⟩,⟨(R u71 Z733 71),Z1728,Z3257,Z4035⟩,⟨Z921,(R (R Z2141 u44 44) u58 58),Z3602,(R Z4123 u115 115)⟩⟩,⟨⟨Z159,(R u121 Z1271 121),(R Z2485 u128 128),Z3885⟩,⟨Z486,Z1560,(R u121 Z2939 121),(R Z3974 u114 114)⟩,⟨Z774,(R u101 Z1889 101),Z3327,Z4055⟩,⟨Z1041,(R u101 Z2307 101),Z3661,(R Z4160 u115 115)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1362 u28 28),(R Z2619 u52 52),Z3909⟩,⟨(R (R Z570 u28 28) u44 44),Z1589,(R u57 Z3117 57),(R (R Z3993 u84 84) u114 114)⟩,⟨Z804,(R u101 Z1939 101),Z3432,Z4077⟩,⟨Z1114,Z2348,Z3719,Z1114⟩⟩,⟨⟨Z387,(R Z1494 u94 94),(R u120 Z2793 120),Z3938⟩,⟨Z652,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z3205 u122 122) u128 128),Z4016⟩,⟨Z864,(R u120 Z2051 120),Z3514,Z4102⟩,⟨(R u71 Z1169 71),Z2378,Z3782,(R u71 Z1169 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717823 ok1717823)
