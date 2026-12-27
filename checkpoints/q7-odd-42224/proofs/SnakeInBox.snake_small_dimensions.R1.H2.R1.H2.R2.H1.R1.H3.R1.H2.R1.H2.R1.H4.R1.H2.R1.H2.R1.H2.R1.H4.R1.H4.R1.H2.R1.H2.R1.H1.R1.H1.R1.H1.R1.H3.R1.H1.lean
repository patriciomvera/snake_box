import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2481904 : Store4 := (node (node (node (node (node (lf 1204357) (lf 7449468967) (lf 119311441666201) (lf 572022031244836926)) (node (lf 151738241974293) (lf 1499191) (lf 123710025179345) (lf 3187075)) (node (lf 2214846487) (lf 106115691372719) (lf 16040960235) (lf 125356540198966)) (node (lf 125906229436549) (lf 15906513101) (lf 9445818464107209818288) (lf 131956831289446))) (node (node (lf 40134926082057) (lf 62126769446959) (lf 9224371956933029675162) (lf 141304359002305)) (node (lf 7822230218758660702340) (lf 106115288719541) (lf 15772475619) (lf 94569274638376)) (node (lf 35736342749209) (lf 35738356162593) (lf 139104396091621) (lf 1572928)) (node (lf 127005875364007) (lf 123709085524113) (lf 1728691) (lf 127005875364007))) (node (node (lf 13758505101) (lf 132503030833297) (lf 139103053717709) (lf 3178765)) (node (lf 963857191877664914) (lf 12953542837) (lf 8707908163813707907236) (lf 100067101294636)) (node (lf 106113677861009) (lf 125908377247941) (lf 1648386740300070958) (lf 1966192)) (node (lf 101716168335497) (lf 6174711828) (lf 7986798679) (lf 101716168335497))) (node (node (lf 14026940557) (lf 12550856883) (lf 140202699612375) (lf 3309863)) (node (lf 7969714099905612644488) (lf 2072757) (lf 1071984270166769830) (lf 109963242962996)) (node (lf 55528894341157) (lf 5369307144) (lf 62129856946225) (lf 139652204838996)) (node (lf 129205167022243) (lf 64877494984726) (lf 2072701) (lf 129205167022243)))) (node (node (node (lf 9463472261) (lf 16040468655) (lf 123709622395033) (lf 141304358756543)) (node (lf 12147925139) (lf 531454995955236886) (lf 141302345474209) (lf 92369177608216)) (node (lf 6375596055) (lf 140200686117023) (lf 9224444023324234498218) (lf 139650191573046)) (node (lf 56628540153895) (lf 15906611405) (lf 974899) (lf 139654083887216))) (node (node (lf 110511187370117) (lf 62126769446957) (lf 123709890978005) (lf 141304224686305)) (node (lf 47832447049751) (lf 106115288719513) (lf 1876069) (lf 105564391079976)) (node (lf 53330676293649) (lf 4362469408) (lf 139104396091565) (lf 123158187999296)) (node (lf 1384489) (lf 1008921229187940496) (lf 16980549813) (lf 1384489))) (node (node (lf 148437157003280) (lf 132504104607889) (lf 9298167940976811344076) (lf 3260687)) (node (lf 13745439023113) (lf 1532085) (lf 1892455) (lf 116559775957036)) (node (lf 11208532131) (lf 1026932878649892996) (lf 140203907735783) (lf 117661166649416)) (node (lf 128105521225897) (lf 121510330785989) (lf 8389615675) (lf 128105521225897))) (node (node (lf 11879587985) (lf 12550824083) (lf 1144036915530088606) (lf 3277107)) (node (lf 7969822190145161560200) (lf 35738356244527) (lf 128108608659625) (lf 125356405981236)) (node (lf 99517145063587) (lf 8560262142083443769540) (lf 508967238280806448) (lf 131955757547606)) (node (lf 1053944579064422562) (lf 119311441649815) (lf 68727664902236) (lf 1053944579064422562)))) (node (node (node (lf 10000375941) (lf 12819226791) (lf 14967087323) (lf 140203773386943)) (node (lf 12147957909) (lf 100617327796375) (lf 8302034753247350751392) (lf 102264782405656)) (node (lf 14966595743) (lf 140200551866543) (lf 68727060930605) (lf 116560715481146)) (node (lf 96218610196643) (lf 1513271053890756624) (lf 2007267) (lf 96218610196643))) (node (node (lf 110512261177481) (lf 91882494582086001678942224) (lf 14832853205) (lf 1157564759124345056)) (node (lf 118207768879251) (lf 864792845495992488) (lf 7248584740) (lf 117659019165736)) (node (lf 106113677910169) (lf 17248559281) (lf 130307497500845) (lf 138551351017536)) (node (lf 26391030841380) (lf 14698586323) (lf 1135041811574325428) (lf 26391030841380))) (node (node (lf 11678236816) (lf 3691421747) (lf 69825364418591) (lf 3227927)) (node (lf 84122774184073) (lf 2072763) (lf 64878568857638) (lf 126455380754476)) (node (lf 11476983971) (lf 15436677319) (lf 140203773485231) (lf 131954818023496)) (node (lf 8560118005452542083208) (lf 9003002018649834406084) (lf 16980599019) (lf 8560118005452542083208))) (node (node (lf 10134659219) (lf 29140413874196) (lf 53332555735073) (lf 3293521)) (node (lf 120407194820755) (lf 35738356211743) (lf 132506789388489) (lf 139650057355316)) (node (lf 99517413531813) (lf 8560262142083443769480) (lf 132507192107185) (lf 126458870415456)) (node (lf 216197523944275980) (lf 972895731106496662) (lf 9445872513900345131228) (lf 216197523944275980)))) (node (node (node (lf 13221666949) (lf 1450033) (lf 16846151899) (lf 1153061708313116862)) (node (lf 117110136316053) (lf 855785096552530070) (lf 9445746396616225063072) (lf 123155503644696)) (node (lf 12819095703) (lf 7084410014100092207262) (lf 132507057873069) (lf 126456320278586)) (node (lf 127005338443943) (lf 132506252353741) (lf 2056403) (lf 127005338443943))) (node (node (lf 900812294115631236) (lf 132504104607919) (lf 15101305045) (lf 3350935)) (node (lf 100615985488019) (lf 549473243359494186) (lf 130307766132933) (lf 131952670539816)) (node (lf 12953329817) (lf 112713432342661) (lf 69826572574823) (lf 1753174)) (node (lf 92919941079177) (lf 14698569875) (lf 974903) (lf 92919941079177))) (node (node (lf 5436088337) (lf 12282405043) (lf 123710025195679) (lf 3227941)) (node (lf 119307280507017) (lf 16980123821) (lf 131407143297191) (lf 100067638165556)) (node (lf 1351717) (lf 5369307144) (lf 1144046262788341934) (lf 125358553464916)) (node (lf 96218878664867) (lf 9003002017000365523092) (lf 17114816731) (lf 96218878664867))) (node (node (lf 12013756563) (lf 29140413874196) (lf 53332488618016) (lf 3285391)) (node (lf 1220749) (lf 69823216705591) (lf 1080992019110461640) (lf 109963377180726)) (node (lf 125906229469349) (lf 1925339) (lf 141303419314385) (lf 126459138850916)) (node (lf 3288719399) (lf 119311441764553) (lf 572024230805094494) (lf 3288719399))))) (node (node (node (node (lf 1335429) (lf 7449600047) (lf 123709622493385) (lf 141304358985951)) (node (lf 10268876947) (lf 34638307581975) (lf 123710025179297) (lf 3195259)) (node (lf 4228128799) (lf 106115691372703) (lf 15906726115) (lf 126456051843126)) (node (lf 6641602578041397330052) (lf 14832738501) (lf 9445818464106941382832) (lf 138553901154406))) (node (node (lf 1188972293469110281) (lf 35737416605737) (lf 1810525) (lf 141304358904033)) (node (lf 1237015) (lf 101717107974313) (lf 15504007331) (lf 98967321215016)) (node (lf 53330676293663) (lf 4362584112) (lf 132507057823949) (lf 109964048269376)) (node (lf 819750800968704162) (lf 132505178546321) (lf 1126034062429536434) (lf 819750800968704162))) (node (node (lf 112711552868493) (lf 106114751733905) (lf 14832804045) (lf 3162383)) (node (lf 963870386419851410) (lf 1581243) (lf 9003056068993060733092) (lf 102266124582956)) (node (lf 123705863905425) (lf 117111747289221) (lf 132507192090855) (lf 2064508)) (node (lf 128104984289445) (lf 696340) (lf 7986667575) (lf 128104984289445))) (node (node (lf 10805715081) (lf 12282388643) (lf 140202699579551) (lf 3195179)) (node (lf 7969822190145161576596) (lf 2072749) (lf 1071983720075411622) (lf 116560312827956)) (node (lf 1315106069726691365) (lf 114912455614661) (lf 62129722499121) (lf 123159664394326)) (node (lf 837765199746654370) (lf 7919558678) (lf 68727732019293) (lf 837765199746654370)))) (node (node (node (lf 10000343173) (lf 11745452199) (lf 1008925627905638600) (lf 140204578824415)) (node (lf 14295408787) (lf 531458844581478422) (lf 141302345441489) (lf 94568200896536)) (node (lf 6375858207) (lf 105015911309487) (lf 1941613) (lf 105565599039546)) (node (lf 56628540203047) (lf 1712209) (lf 1007667) (lf 139654889193596))) (node (node (lf 110512261111941) (lf 35737416572945) (lf 139103322218715) (lf 141304224686273)) (node (lf 1252030385236410391) (lf 101717107875993) (lf 884837) (lf 1376296)) (node (lf 10625756950164884619280) (lf 12953575601) (lf 132507057627309) (lf 125357211287616)) (node (lf 26940786663461) (lf 1080978823225868432) (lf 16443547861) (lf 26940786663461))) (node (node (lf 1302673) (lf 7084346957107568115856) (lf 1826911) (lf 3293455)) (node (lf 18143619751945) (lf 16980074677) (lf 7919747175) (lf 117659287601196)) (node (lf 11476967587) (lf 1026937276964839556) (lf 132507192058031) (lf 123158724870216)) (node (lf 6789194545579406164104) (lf 121510599237829) (lf 8523833403) (lf 6789194545579406164104))) (node (node (lf 14027071633) (lf 6863008549520194945170) (lf 1843297) (lf 3277119)) (node (lf 10671579283) (lf 35738356244511) (lf 132506789404873) (lf 126455917625396)) (node (lf 125905424130211) (lf 7969930299079227113608) (lf 62129789599792) (lf 138552827412566)) (node (lf 1417261) (lf 122609976533143) (lf 8389492828) (lf 1417261)))) (node (node (node (lf 11074117765) (lf 16040452263) (lf 14832853203) (lf 1153061709118554334)) (node (lf 14295441557) (lf 105015642742935) (lf 9445746397716005191840) (lf 1245208)) (node (lf 10671579287) (lf 140200551866527) (lf 68726792429613) (lf 117660227125306)) (node (lf 100616656707747) (lf 123709085556937) (lf 2007251) (lf 100616656707747))) (node (node (lf 110512261243017) (lf 132503030849709) (lf 16980353243) (lf 1157564759124213952)) (node (lf 100615985504407) (lf 864792845495992472) (lf 130307766132963) (lf 123156577386536)) (node (lf 123705863954585) (lf 9445602264933327044768) (lf 139104127393965) (lf 139650862661696)) (node (lf 26391030841352) (lf 14295916691) (lf 1040503) (lf 26391030841352))) (node (node (lf 2214731785) (lf 3959857203) (lf 1576329145188270110) (lf 3277079)) (node (lf 119307280507029) (lf 1581237) (lf 131407277777095) (lf 131952938975276)) (node (lf 12013854883) (lf 15436792007) (lf 140203773452463) (lf 138551887888456)) (node (lf 8560118009301034123400) (lf 8117540287063797563540) (lf 16980599003) (lf 8560118009301034123400))) (node (node (lf 10403111059) (lf 3557179428) (lf 53332622934096) (lf 3244381)) (node (lf 981886983952621714) (lf 69823350956087) (lf 132506789388457) (lf 102266795671606)) (node (lf 95119098552453) (lf 8560262142083443753096) (lf 141303419363561) (lf 131956428636256)) (node (lf 11611234445) (lf 999917878962077846) (lf 2089087) (lf 11611234445)))) (node (node (node (lf 13221798021) (lf 35737416622125) (lf 14967070875) (lf 1148555359906676926)) (node (lf 14295408773) (lf 828762948696850582) (lf 15504023779) (lf 125354526933016)) (node (lf 14966579351) (lf 9371810785588751483038) (lf 139104127639781) (lf 131953878499386)) (node (lf 127005875314855) (lf 123709085556881) (lf 2056371) (lf 127005875314855))) (node (node (lf 17985306637) (lf 97318390276241) (lf 139103322218701) (lf 3227913)) (node (lf 118209782145171) (lf 549473243359494170) (lf 130307497435301) (lf 138549740404776)) (node (lf 15100813465) (lf 125908377215173) (lf 62129856897071) (lf 1835104)) (node (lf 128104447402149) (lf 981902380739747986) (lf 8523800679) (lf 128104447402149))) (node (node (lf 5436219409) (lf 12550840499) (lf 140202833862871) (lf 3309861)) (node (lf 119309428007063) (lf 2072769) (lf 1071984270166999238) (lf 102266661453876)) (node (lf 29140078370853) (lf 5369307144) (lf 1144045712696983726) (lf 126458065109076)) (node (lf 129204227498147) (lf 9003002018649834291348) (lf 17114816699) (lf 129204227498147))) (node (node (lf 7748434236364146507923) (lf 3557064724) (lf 123710025212121) (lf 3309935)) (node (lf 1810573) (lf 96114251522628260181950494) (lf 1049465172316979368) (lf 116560447045686)) (node (lf 125905424130181) (lf 15705260236) (lf 9445818464107210014928) (lf 131956697071716)) (node (lf 4228259887) (lf 119311441764505) (lf 572024230805094462) (lf 4228259887))))) (node (node (node (node (lf 1335443) (lf 11879702695) (lf 123709622493337) (lf 141304358985919)) (node (lf 99516071190675) (lf 531458844581576742) (lf 123709890961617) (lf 3219847)) (node (lf 6375612447) (lf 140200686117047) (lf 16846266603) (lf 131953610063926)) (node (lf 1368103) (lf 15906480325) (lf 9445818463007429755056) (lf 139653412798566))) (node (node (lf 92918464454789) (lf 62125695672361) (lf 68725987057749) (lf 141304358904001)) (node (lf 47830836387863) (lf 101717107974297) (lf 15772442787) (lf 100066832859176)) (node (lf 35736342700049) (lf 4362584096) (lf 132507057823917) (lf 116561118134336)) (node (lf 1035923583082487970) (lf 132506252353681) (lf 16980549861) (lf 1035923583082487970))) (node (node (lf 13758472325) (lf 132504104607913) (lf 16980353237) (lf 3211535)) (node (lf 1253401) (lf 16980123835) (lf 9003074083391570215076) (lf 105564659515436)) (node (lf 123708011454617) (lf 125908377182341) (lf 140203907735787) (lf 2080894)) (node (lf 128105521160357) (lf 119311307530437) (lf 2056315) (lf 128105521160357))) (node (node (lf 11879456905) (lf 12282388627) (lf 1008928926708973726) (lf 3178801)) (node (lf 7969822186296669536392) (lf 1564735) (lf 132506789404901) (lf 117659824472116)) (node (lf 1315106070263595045) (lf 119310502125705) (lf 62129789829200) (lf 125358687682646)) (node (lf 1053937981860438178) (lf 122610110881991) (lf 8389607532) (lf 1053937981860438178)))) (node (node (node (lf 11074084997) (lf 12819226795) (lf 977398781112287384) (lf 140204578824383)) (node (lf 117110136283283) (lf 105015777091735) (lf 123709622460577) (lf 98966247473176)) (node (lf 10805829783) (lf 105015911309471) (lf 68727060930661) (lf 1523770)) (node (lf 1324087980348211239) (lf 62128917192777) (lf 8188248114) (lf 1324087980348211239))) (node (node (lf 92919001391241) (lf 62126769446953) (lf 15101305051) (lf 141304224555201)) (node (lf 87421443301523) (lf 101716973658265) (lf 7248584740) (lf 109962437656616)) (node (lf 10805829785) (lf 17248559295) (lf 139104127590605) (lf 126456722931776)) (node (lf 22542605918217) (lf 1080987069898653840) (lf 16443547829) (lf 22542605918217))) (node (node (lf 1433745) (lf 8855234388183685070992) (lf 69825498701911) (lf 3326223)) (node (lf 17593863946260) (lf 1532077) (lf 64878568857638) (lf 123156845821996)) (node (lf 12013838499) (lf 127008023060679) (lf 140203907735727) (lf 125357748158536)) (node (lf 8560118009301034123428) (lf 119311307415701) (lf 1702429936701104186) (lf 8560118009301034123428))) (node (node (lf 14027202705) (lf 1482805) (lf 53332690051105) (lf 3350935)) (node (lf 12550627475) (lf 69823350956091) (lf 132506789404841) (lf 131953475846196)) (node (lf 125905692565667) (lf 8560226109437932765320) (lf 62129655382064) (lf 139652339056726)) (node (lf 59926672416811) (lf 999917878962176198) (lf 17249050861) (lf 59926672416811)))) (node (node (node (lf 13221601413) (lf 16040583343) (lf 16846135515) (lf 1153061709118554302)) (node (lf 99516071190661) (lf 7010591510958326464662) (lf 9445746397716005126304) (lf 116558433779736)) (node (lf 12819095707) (lf 140200551833775) (lf 132507057873125) (lf 123157785346106)) (node (lf 127004935774371) (lf 132505178579145) (lf 2007219) (lf 127004935774371))) (node (node (lf 756688309946753156) (lf 106114751783081) (lf 123709890928845) (lf 1157564758318907584)) (node (lf 118208171548823) (lf 864792845361676440) (lf 130307497681093) (lf 125355600674856)) (node (lf 123708011454623) (lf 117111747322053) (lf 9298240007368015970476) (lf 1638472)) (node (lf 26391030824968) (lf 14698602707) (lf 974951) (lf 26391030824968))) (node (node (lf 5435957257) (lf 3959873587) (lf 123710025195735) (lf 3178785)) (node (lf 88520954929289) (lf 16980123829) (lf 128108608413863) (lf 138550008840236)) (node (lf 12013887651) (lf 1646665) (lf 1080995317913796782) (lf 117661971955796)) (node (lf 8560118009301034107016) (lf 9003002018649834406036) (lf 16980598971) (lf 8560118009301034107016))) (node (node (lf 12013723795) (lf 3557179412) (lf 53332622934048) (lf 3277151)) (node (lf 1319061) (lf 69823350956079) (lf 128108474212521) (lf 105565330604086)) (node (lf 125905692598437) (lf 1794253) (lf 132507192074449) (lf 138553498501216)) (node (lf 8707655931444491223180) (lf 999917328870719638) (lf 69827243663455) (lf 8707655931444491223180)))) (node (node (node (lf 1122313) (lf 62125695688749) (lf 14698569883) (lf 141304359002353)) (node (lf 14295670933) (lf 855785096552431766) (lf 15772459235) (lf 131951596797976)) (node (lf 14966841503) (lf 9371810785588483047582) (lf 130307900350637) (lf 138550948364346)) (node (lf 100617059360931) (lf 132505178579089) (lf 1859795) (lf 100617059360931))) (node (node (lf 9731940485) (lf 132503030833321) (lf 15101305037) (lf 3293449)) (node (lf 118209782210711) (lf 12819325099) (lf 9003074085041039229124) (lf 139649252048936)) (node (lf 15100813457) (lf 117111478853765) (lf 69826438291503) (lf 1867876)) (node (lf 97318121824393) (lf 1744981) (lf 8523800663) (lf 97318121824393))) (node (node (lf 9731940489) (lf 12148170915) (lf 123710025162911) (lf 3227943)) (node (lf 101715094446217) (lf 1482925) (lf 1071984270166999206) (lf 105565196386356)) (node (lf 55528357437477) (lf 598024) (lf 1974385) (lf 131955623329876)) (node (lf 129205167038635) (lf 1761367) (lf 16846250171) (lf 129205167038635))) (node (node (lf 1220629) (lf 12148056213) (lf 123710025212113) (lf 3342703)) (node (lf 990879889287708812) (lf 106115691405495) (lf 1080992019110232232) (lf 117659958689846)) (node (lf 125906229502117) (lf 14027432133) (lf 9445818464107210014896) (lf 138553766936676)) (node (lf 7449485359) (lf 123709622509769) (lf 572024230804963390) (lf 7449485359))))) (node (node (node (node (lf 10872832132) (lf 12819243183) (lf 119311307448473) (lf 141304358887647)) (node (lf 117108257235091) (lf 531458844581576726) (lf 141302345474257) (lf 3342715)) (node (lf 4228112407) (lf 140200686117039) (lf 16040943787) (lf 138550679928886)) (node (lf 56628003282983) (lf 13758931085) (lf 1007735) (lf 138554572243056))) (node (node (lf 92919001325701) (lf 35737416605713) (lf 191321466445908) (lf 141304358772929)) (node (lf 47832447000599) (lf 106115288719529) (lf 1053968771944571042) (lf 102265856147496)) (node (lf 53330676293657) (lf 35738289045536) (lf 139104396091597) (lf 117660629778496)) (node (lf 1035927981531652258) (lf 1080987069898653896) (lf 16980549845) (lf 1035927981531652258))) (node (node (lf 385055) (lf 132503030800529) (lf 16980353229) (lf 3244303)) (node (lf 18143619768341) (lf 12550840493) (lf 9003074085041038983332) (lf 1409068)) (node (lf 123708011454609) (lf 954875284611965060) (lf 132507192090799) (lf 116561655005256)) (node (lf 128104447385737) (lf 119311307530389) (lf 8523849851) (lf 128104447385737))) (node (node (lf 14026940553) (lf 12550824099) (lf 1144037465621479582) (lf 3260721)) (node (lf 7969822190145161576584) (lf 35738356244535) (lf 128108608659657) (lf 123157382692916)) (node (lf 95119098552483) (lf 128107668971721) (lf 62129789829168) (lf 126458199326806)) (node (lf 1053944579064430763) (lf 122610110881943) (lf 8389607516) (lf 1053944579064430763)))) (node (node (node (lf 13221568645) (lf 16040452267) (lf 1008925627905540248) (lf 140204578693311)) (node (lf 10268876933) (lf 105015642841255) (lf 9445746397716005191888) (lf 100065759117336)) (node (lf 12819112095) (lf 140200551866551) (lf 62129722662957) (lf 109963645616186)) (node (lf 1324114369164197927) (lf 53331750363153) (lf 2056437) (lf 1324114369164197927))) (node (node (lf 110511187435657) (lf 62126769446929) (lf 139103053766869) (lf 141303419248833)) (node (lf 100615582834835) (lf 106115288604825) (lf 827428) (lf 116559507521576)) (node (lf 15100813471) (lf 141300197744817) (lf 139104127590573) (lf 131954281152576)) (node (lf 216195324652584968) (lf 14430150867) (lf 16443416757) (lf 216195324652584968))) (node (node (lf 1433759) (lf 1466419) (lf 53332690001951) (lf 3227925)) (node (lf 17593863929864) (lf 16980074669) (lf 7919689766) (lf 125355869110316)) (node (lf 15235063971) (lf 14362935495) (lf 140203773485287) (lf 126457259802696)) (node (lf 8560081976655523119240) (lf 121510330671253) (lf 17114833147) (lf 8560081976655523119240))) (node (node (lf 7674638256168252833928) (lf 29140480991253) (lf 53332689952801) (lf 3178833)) (node (lf 14698111123) (lf 35738356211759) (lf 128108608430249) (lf 138550545711156)) (node (lf 125906229436579) (lf 8560262138234951729288) (lf 132507192107217) (lf 125359358771296)) (node (lf 59926672416805) (lf 999917878962176150) (lf 17249050845) (lf 59926672416805)))) (node (node (node (lf 11074183301) (lf 8781505959783715651750) (lf 14967070931) (lf 1153061709118423230)) (node (lf 117108257235077) (lf 855785096552530086) (lf 9445746397715736690848) (lf 117657945423896)) (node (lf 14966579355) (lf 140200551833759) (lf 139104396091627) (lf 125356808634426)) (node (lf 100617059377319) (lf 114912724066449) (lf 2056419) (lf 100617059377319))) (node (node (lf 900803498022609028) (lf 132503030849705) (lf 139103322218709) (lf 1157563658807279808)) (node (lf 118209782161559) (lf 1531963) (lf 134706081112293) (lf 126455112319016)) (node (lf 10805780625) (lf 125907840344261) (lf 1957999) (lf 1736788)) (node (lf 97318121824421) (lf 14430134419) (lf 974935) (lf 97318121824421))) (node (node (lf 3288604689) (lf 1378133375436881971) (lf 140202833862875) (lf 3277089)) (node (lf 119307817394327) (lf 1581229) (lf 127008828350631) (lf 139649520484396)) (node (lf 8338730055520019054755) (lf 655433) (lf 1144046262788374702) (lf 123159530176596)) (node (lf 163831125229611) (lf 9002984002601856041108) (lf 17114816747) (lf 163831125229611))) (node (node (lf 14161207443) (lf 29140413874196) (lf 53332622835744) (lf 3318163)) (node (lf 1810593) (lf 69823350956063) (lf 132506789159081) (lf 1490998)) (node (lf 99517145063557) (lf 1925325) (lf 141303419347121) (lf 139653010145376)) (node (lf 3288719403) (lf 123709622509781) (lf 69826438225983) (lf 3288719403)))) (node (node (node (lf 40134926016521) (lf 35737416622121) (lf 16846119067) (lf 141304359002337)) (node (lf 117110136283269) (lf 855784546461073558) (lf 15369789603) (lf 138548666662936)) (node (lf 1318945) (lf 1581121) (lf 139104127639725) (lf 139650460008506)) (node (lf 127005875298467) (lf 132506252353737) (lf 1859763) (lf 127005875298467))) (node (node (lf 11611021453) (lf 132504104607917) (lf 16980386013) (lf 3326217)) (node (lf 819742003801809042) (lf 9224227823600260169882) (lf 9003074085041039229092) (lf 98967589650476)) (node (lf 15101075617) (lf 125907571875973) (lf 1648386740367253550) (lf 1884262)) (node (lf 128104984289447) (lf 753749) (lf 8523800631) (lf 128104984289447))) (node (node (lf 11879456909) (lf 12148170899) (lf 140202833862815) (lf 3260711)) (node (lf 6789122479188201341064) (lf 16980025517) (lf 1044962122311188646) (lf 1474612)) (node (lf 55528894308389) (lf 5369307144) (lf 62129856946257) (lf 138552693194836)) (node (lf 129204361715875) (lf 7919616087) (lf 16846119099) (lf 129204361715875))) (node (node (lf 46732801155093) (lf 9002839869819446395028) (lf 123710025212065) (lf 3252619)) (node (lf 2214846491) (lf 140200686117051) (lf 1080992018976014504) (lf 123157516910646)) (node (lf 125905692565637) (lf 14832771277) (lf 8892402629997261095088) (lf 139653278580836)) (node (lf 4228243495) (lf 123709622509721) (lf 572024230268092478) (lf 4228243495))))))
set_option maxRecDepth 524288 in
private def p2481904 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25c62ce85990a1125be2e385e88d131a240af869a92db0b5c390496b805e0c024b4c15f0ef5259e29284c092cb054c2d1496380fe247a32ac0490c861a0432a49618a7213424afc34d07e5257600e80e08c9319e4324428385060f8a384c5b30e11256e0af86ce92b3206c38649578b6e16e437e49558e2a1c7c22687128a5714ac2c0483b9076168a4a9c4eb0a92160a4a8c2510f79253e05883ee907b0a6414b80b31079253605780de929711341ef4949832e0a5a4a3c5830b0a0e24280837a928b215414d4413882610441f647858b661e124a1c34d0936136c1f985370fb9250603e890d01c50c06181830100a124fe0b0815b0d6924f61c4837a900b090c402493b862a0c5c0284939816e039a49bc54f06f524d622f8050926700b4037493188460efa263c5110e8113062638591098124be28985110ef524b628885ea9257037c494c02d00a1249e1c6856c90c7218c139492589e212f2455c02b1155248e2c482749243171c2f3490b8936242a48fc86304e92476051844b07dd246e28381e4923316940bd84be922f16440cc854b09b9245601881d29113164444449138b8e17f2488c1f90509243e01981d2921b028c1f1463b8cfe18ea485c54909b5203e153880e92130fc41f983b508cd241e2d38445120b0f641e983af081d240e28085829203061414f48ff84a20a2247ec42f084123ee1c7835e90130a6c14c8211101123e6172829e87b716bc13f85a107ad0f4e1e9859307b523de04788f58106001a479c03306dd0f0621283c091e3094413948ef8a161312476c0a70b860a1a475c22906511916322804884e3057c13848e980fa09d2473c2230651239608e846891c716642c7849906fa0f42470c5cf0e89237e08b80f291bb066c14b48db89ca12fa46cc0bb05351c262dc8708822702dc1f8407380e6044a46bc0b70531033e01080ce8f0b16d43c248d5816e234e155829891a313a425f40d581aa072a467c4f70b09233605780069107212c2e885990b1e220a465c193052d23261a084c4918f06142674113822603ca3d4c5a50b2e12743d485f0918b0cfc26148c384a61f22447c49b09d2223a460c8a102f6074425f84c3070a003c1a348bf82f6200a3e6c1330f9922f607180e70016215245dc38d06bd22e605b829a916f126c1a684e709bd22d628887a2916713a40e648a7885e229a458c14104860abc19948af80920bec32486790cd522b628685e4915705ec0e848a9822201a402848a787620f62452c49b0676139c26148a386820dea450c5ab02f60d14261489f8a8a145c2bd489d8a86128426d489b876a0fb244cc0b300a1225e08f8324912b0564139489385e60c8a448c3b107a1223e0b584be911b08dc028488b8a2a127425e48898336137a443c09707ad2216014833d06dd220e3d688829047173c4114883866a0f42440c2490472014243fc51710f521f61d1805090f7149c1bd4879816e208243bc539089a17fa43ac25304e521ce1a984ef069d21c62e385e4835b06b40c6486f822e106c233405586ba01541ab486d825a0142435c07f078518060e681cf0556002402e80368bff18042c385fe90d3172c15c48678a9a08dc2c148658b7e0be414348638b16179a430c42307b1217e19d84bc8acb14e42b2485d893e12fa42dc17904fd0c4e188831300a1216622d861690af0be4399485584c61f6a429c16703952146049884f888a169c1d783d4852b11342fe41f1832e0c2c14a41d783ae07c2426c59d07a9212e2e885d306f5212621f813b108f0e7c2048498908b0c1c18480509087074c0a481d490830bf414c483f83260a6a41ec19700a120ee1348267000d20e60b581d0906f126c25e48358a5e12fa419c5b50b6e1adc1a686b09063148425f482f82e208f40ea482d862e0a62415c385070617c2414c19b03a1209e2a68050904b173c2f848238a921852410c34d07e1207e2e3881d8a26179240dc5c90bcd206626c861a902f16ac19d84c2902b064c131829a9027064c0e54811860a1852407c197101b0c0414e480b840e20260878050900f08d40cb81d2900b08d4028480382d6001a400c3b107a90d2e1b8836f06fa0d2a3ffc5ab0b3a127c3fc83d68ffb0d3426f47fb880e021c07246638d0a198a3fcc087000d1fde30f87288feb16a42d7875e8cbf19e432f47f38a361f5a1e2c59d078a130a3f8c43907a91fbe21b83d48fdb0ebc1f847eb811a001a3f4c7df04fd1f9e1d980068fcb126c27484dc8fc70d1412f87e184ba001a3efc16f0302001a04fc08d013e001a3eec44b0bf11f6e13280068fb30ebc1f747d78a5a0dea3eac3af07d91f4e28585e48fa3021c1d983d48f9f130c25f8385068d1f360a180508c9b06142664639809218e432647cb8262050402847c982b609ca3e3c16104e51f160a881a68f8704d40a380508f830ae42f281ed06451efe292817d097d1ef60af82728f77094c13a47b988521ede21a837a8f6b049c19247b3874a12523d8c3b90b45129e0a784a68f5f094413a47ad885e1eae220837a8f5310ac21d837a8f4f012c02683188f4b10dc2f847a38b9217923d0c3a5048e160a332c0490462190c34086648f3f175c2ec837a8f3b04f409780508f370e641bd479982d205dc003479789da066c0e947958b861e4e05383e28f230cec1e8478f84520c8a3c6c169000d) (ReplayFast.packedGroup 6 0x2ade01c80e6956b038c00580e69567073403281d091b3099446c436586ca0d3a558c5b305e617f2557c4ef069a13824fec5d913f92ab6360815b0d492aae0b084ac955309443e34aa78b320f62552c2af1547090c11a830100a22a86059829c953f02bc3fd47ed816e0fec3f64a9d82c2144c54dc2731533162c2f24a978a1e1b0a54ac553060e1852414c2ab10512a4e1a68a3095230aac05980e6951f0aac3cb4a8d81d204340724a8b8556066c0e980e901ca04344464a898cba191a3d2c5a70f492a1e0138006950b066c155829695070a6c2d083ee904718744114a8189ca29fe24d8a7d8b4a12f215dc4e5057529ee2a184a109b921f64a98a7710f9242e272890a8a570d342954a7988b6188c309485f8b56217a53bc5490c26047430a49358b0218641d2893494eb112c1ef4a73847a15f2538c6c30a261c5a534c27514d2179a537c50d095506ae12881ab06450a1604983d283570a140d5827294db11b42f34a6b845604a41944a6980fa108c1ea49db8a1a276a533c00b002e0742520c3af07111826211807d1481044e05b811307e61684304829894cb14e42654a638846179a1edc09907b52986131819f053d297e1c6847692130254003464187e60fc448485a1023a25da01dc6430c8200ea52ec3af07a1296e04b83d7001e039252cc33d110d295e2c2857b0412156a52ac38d0ad5294e28b837a94a31fcc26247e384fe1f8c1ed4a4f8936137a526c5a107a9292e47089ee906313cc4184a49880e0f5a523c2f1148b048c19242118422084c30a488d848e2232420c2611081290e0af84ae9483033448e8474947f00641a44a3d886a0e6424c415382a6068a51dc42908ae124a51cc683070623f251bc2a906020a5c14c81a1113128d612c82a5053514ae05b87ec873b07840ab428b86020cca053c0a705150906120839d0a5528ce2d5833b145e130a518c45b0fa928be2c8859d07ad28b62a88614945714dc2654a298b7a11342fc4a278b7a0f7a512c5131331288e10981a2944314442f24a1f85ae1b3250ec0bb076e208250dc5230a2a0dea50cc3b904be168a4b1c42512c5283e212892093eb10942f347bf8a6e17e215dc49b0f7d059638686930e6e283c0b2869281ff0bac07f832482cb1cdc169816481ff03fc15d49f18b721bda4e2c5450bae184a0b2c9f102ca285c3908a071386271411189d9133a0ca417383c3019606cc02486610cf6063c29f89f4942f0b743634a15884a1cea0b2c26d02ca1c8210fc21f05ea0c8a509c4eb1423128c0cf84dc941f261c36f4a0d85da244a505c62f0e75282617c85fa940f08ac0928328940b0b7436b4a0385ba1b32500c30505310c9e24d84e7097d059611685c9115a0c9c19481251386179428883c3019606d4323865902c927fe182885893fb0ed42d149fb89e20d1a4fcc5ad0ef927de11186d493e327c43a149f58b6a132a4f8c9f10e6d27ce116832293e3279434949ef8b4a14842f849ed873212524e5c529139527ae2db83e093d31b4c29086ce93cb27941e149e793b21afa4f2c07f13c70b8436f49e181460a624efc127065127762dc86d893b7057c256490185ca24024ecc2ed133918b6316873a93af163412a86f693ab14a436349d38c421d122a0c67d0a812746310862d0eed1fde3fb8732939f187c30e8772864f0bac0908326939b012433d8540939714bc3bd4327845a0c9a4e4c127138f08b419449c582420bac19249c3843e0ba419149c18c4218ac3c449bf8b66172c129858c937b040c08285fc93770bb42fe49b9893e001a334c6690cc1249619b8924936f0cdc27384bc936b0b9429b861492b7056c4ad49b38b960bb414a49b18a0215524d7c071000d069610881a4935b172c14a49ab8eca057436549a98b9626924d3c6fd052b16f414a49a58b7614e42fd49a390f61b4a28fc5330a3e0dea4d0c07f04e912c628784b0933f16741f6499d84460c8a4cdc021117526660ae84ac932f08a42b649958a1612b24c5c15d0369250e2a784da8fb31f644ab48fd8b1e16641ea40dd839e03740e6484d874a188c24c4289830a0a2405181c181c2070407147918b222132343c5ab093a168a1c4c5ab0f210e161c4838507b10096012806e8d0b16ac26246838b1e16641eb46818b2a16841ec467f84a20a1a33bc251050919c62e1898a8cdb174c47e463f8cda18fa024c677009119a633b86708c7b19dc31e465d8cfe197232cc67f0cb1194633f86508c9f19fc327464b8d0a192a321c6810c85173634385cc8c971a0c2e642578cd2095a024c64b0091190e32180488c8f191c024491b89ce250a41ec2ab1079238e21a88e291fb0ec447e4885880e221244fc61d113d07c613081f090cb09544324807854e201a3dfc5ad0f7d245e2768916914b16ac45248a78b4e229a3e2c20b0f89083e107891a93270c1431283329323189c4c7c45b092526361a684da9317029c1f048f3869a23ca324c6490091262629b861a930f01fc3dd4985804a072a4c1c425077d202e1c5835680d301a44054981893e055a4bfc59709b925f63cf837b08ae185a40cc819053d25ee22d839f07fa123a119c24104660142056c0ad077201ea4bcc1db02ad19e6298851d06f5199e204839f0921195e33386790cad25de05e8298882b1054208861692eb166c14b49738a9a1602439c87309b9)) (q (ReplayFast.packedGroup 6 0xd341b7836916522c2a375c5b5024e1bac4198b8f0e9d20ce09386eb0b5616e42db83bd093620cc1d78b9308462e544e485a30bae2b9a5cac5870bcd2e4e1d785ab0b722e3c5a785a313fa175c491807d1723228c1ec4b8f80420d725a7c5ab0df2098c1328007068a026c1ec49c989521c1c13182650652239c003822d0daa0d140bf89cb0d09241e13085a28dd716ac2db85b506761bac3c18767075e0fe45ae875187ae108c03e891e8dd712a4273849b10be033c194822d0446272a067c58709ce126c3e9885e819b1aac1368589019a033c2da86eb04e5033e0668b890b9e16d4396877113921d443c040cd819a033c394874b00420b8c5bc86cc819f2e2406680cf0e42049c4838823160b0b941924907824e09b44e3884f8ef625a425740cf818a16e42db85a70b9e126c06786ff109e1d8a067c49b018a16e42db85a70b9e033c39386f5109f0ebc2d1826304ca001c1a28b04819f126c2db85a70b9e20cc1d785a3019e1d4630e844513dd033e06285b913921d4438280cf04c6099403e8007068a241a419c127069e242c4e387688c1318744f740cd8c121aa435985b71066049c35883af07f20fc405180cc8c13169c1368b4f075e0fe42da884f0e5a1dc430486eb1725182609383f9075e169c19d8b5d0c120f5a427c5b917122d3c1fc83af0b4e0d3441087d5014611845c78b91109e1dbc0af8b93888a2d7a5c8c5a70b9e1cac37a815f16be11041bd854f0942138c14885a2909f049c066c0cd00fa213a5c7c34d075e2d74273844112860dea5a7c5890b6a16dc3b387270ec6049c5a78b8d8f7a1d925a7c4a909ce126c42f88e7169d2e2e19a837a971316cc3a24b879276185c30a8463104d2e162c48b6c97071aec5c0ca430ef92dfe3b08b7d80fe248a5b5c15916d52dee0a481a296f3056c11181b496ef152426e4b758ebe2dce17186c896e30b9442c4b6f8bae0dea534c5870b1229a24adc93f12b61a821e4c59d079213124b1c58916da258c39b4b6d93421d7a5b5c50b097d2da62c4827302be1cf2562c43915130ebc5ae43398b0e2a22015c02b06722b125b3c6a50e021bec138c07f04e122ce45f88b2801705cc0e7800f00160f4a5b2c4e916c100661e8801907a92d8e402832f017a0a7251fc3d107aa20ac51f4b61893622fc4558afc883310642d14b5f8b122d7c1ea4b158942177458a4b5f80fa09da5aec3f9071109c62c4827096b7290c3b249998a1e26625acc33f000d2d5e1ea8b55803221524e5c9cb0daa14943c34b538b0e22b25a8c33b07a52d3e3b2852f0d952b9e573875e969b0bb41924b4b84c20a6a5a4c229168f0b9c1914b45824e23aa46ac26111a92d0e094822f06512a2628685e8831f2a240c74b4182de06043f3415182a2068a59dc423167520c60bc8830967f0964152827e967b02bc14d4b3b823e125259cc22313bd2cde0948638863b17cc18e4afb95ea2bec0284b358eb201fc34d46eb8ef2057c3754b3387861cda01ac0650069247648e85fc9663125439d49698d7225a43764b2f88721242464c16d0a622322596c5c705292cae221837a934f269c37f4b29867a026c1eb48fb8b0e179200fc01f11f52c9e2cd89b6964b0d14340467b8b060e042be45e9884a17a2024c0490cf527ee26284bf070627ea591c515097d2c861348006963f116c4a7c3b7129d2c7617986f696372bd414b8157041a0c6a58cc4e109b6165c2518811152a068a58bc2a90531195632a812a962b077428c85430a112c4e2d58a2f09792c0642f833b080e28ba56dc8e10b4e10bc2f848c18b2223023f7c3af0fdd0e76252839c951713b454549358c4624d2568c5bd1295029e2e180a6935f17041f147fd854e1ff2460c59d135d1f8e2d587e2915722ac4604879880221e2561c5ab15b52a061538b00930b08ec4c249e989ea2b423f7c5a70fdd26de3128ac291b7126c46d48318b4a20c21cec2670739268e24d89b6924b148c492451f8a3e268a4e8c52115011fde4e887f69397272c4f449438942250a588c32306520ba40948646961f02540bb827e951b2a340614b0d80c600e2585c06700692c2619d83d6960f0e341ab4b038336293a569c2fd04c20a5a4c2c17313091ff6277819b069a1ff426f8243046a2c0a3fec19b09de2b4c3fe48ab89ea22aa569c59f033613bc5694b058136241a527c4e9149d2c0e2cf8afe9603201c0cb8235160200340e64b01809a00dc4034aff860225dc0284afd956600dc0e84afb84c2065c1858296935f0f441ea8019135d2be6251819509b911e61db80bb07e90e3e1c7812908f12bde40f869e95eb0a6c08c829695e70b8c3624af18a1e2aaa577c26501812bb616b86ca95d710b42104ae987661e642d0827e95b722841a28adb093a2b9e221843106f52b961eb83d507060d22044c25f011209fa571c197062a0a5a570c5c1099d2b7e0e6800d03a52b760b981d49197098c4654adb9142026c56cc59d07b12b5e0cd829a95ab14444384ad3852e074c01883008a7b16ec17a853d0bf52b460158acf82f60752566c5370ad12b2e39382290d952b2639682290da12b1e39582290d9d2b161a6836e95870c1c2a68614958314342564abf84ca0c0402880b905312af601981d4808b023c02280fc819f049c06747ef87ee1fba55dc4570bb2185a52dca5b000d2ae6131819f0535) (q (ReplayFast.packedGroup 6 0x17642eb85db0b1e03140b283f7114629721afc3d1017e17642eb85b701160dec1af8931078d0d7e2db83d1017e17642eb85990b1e16241af839b96fa1d521afc8a311d20f6205fc5b9006a022c1e88627018a0e6c498835f10b20c1405f435f8b6e0d7c1e3c4350ea90e6e01a808b07a22df42dc80c507360c144ab80bf8df60ebc05f439b8b6e16d431388591576185c30a876706be1d5422f8553068216ac1cd8483124601f41e383d887371f0c1cd439387da123c1c98350817f0fdc22d83ef0c4e21641828309060e02fc3e18075132228ec34387b6878f0ecc1e38051008203f416180f2873710d424c839b00a10f4604585b307a22dfc2d985b70eda0fdc2c785990fe21cb603e892287a316cc04580cd07a22dfa387c9a10ec10f462d985b70eda1e1424d87090b560ebc1fb85a304ca098c00383450ea20062066c08b006a033416d8b8286c30fdc471423f87fa125a066c589019a268411f435f8c4e16dc2da89570ece0c144088abb126d08fe2db823f0b1e16642e785d70bb21d7c3b5837b11460fdc21a83d0847f189c2dc85b7047e1c1c4ff876a847f189c2dc823f0482216418286fa847f189c2db875512ae2a4c3d283050a3625f2066c5b70b661c243c2876d0f16126c47085a516fe10dc1d783f70b462d5c52e408b90d600d45c480cd0bb6022c38888c305ae1b22045c5b5011608fc5218778847f022c5c480cd0b120d7c58585990b1e00d43878a430e9e176c2c387170ef61d3446186250a9200842f286cf0a160d8411f838b0b011c3e5ad872d0b6e276c4e4876486bf022c5c480cd0b9e2e02045cb89019a17642eb85db0b9e16d4451808b0f0620cc38c408b971203342eb85d91146176c2e785990b1e165c045835f10661c521afc0cf0bae176445185db006a1d3c419871b0e1e189450d802106bd20ce2cc858f0f76206c03e88608e9f266c39a408b91461c741bd8ae707b2026c04580071192230c36a40cd819a00d406282c302c911ce1a684e709360ed41db800706f60cfc4d18381098600341b64153915a1dba066c0cd08e616d401a81530ef22a744a94153971216e40a986f7006a2ca43a0472d806a09b4396884e84ef16dc4ab8b290ed1054e23980cd13b61cf2066c5ab08e62e242dc85b70b6a031406687710ec61bfc24d83af1066168c483826504c61c54003834501362d7c48240cd8b5611cc5c485b90b6e16d401a80c50e9e054c38187670f020c1431288110c2e151423080cd04ee01f44518b2b120909de2c4827702b6254e16b86d0819b0c14312861708c20ebc5ae84f1019a2e1a0a9c5ab0b7216dc2da8035018a161c24d80cf14820ebc0a985a30e0a09941318007068a026c4a985e68e9f11cc2d585b70b6a2c643b383af133627243a74b1988e62e242dc849b019e2c644cd86f8963316ac2dc85b716320ebc4cd85a3120e2d3c3878b5f8846206a58cc99b0e9111ce2398b1917012ca6312854910212c6616d803488e72e242398034952716ac220852d1049281e2a7881092d30cec24d84e713a2217c3b487f3075e10bc5ae44738b5616e42db85b5018a0b6c3ba87070f061dac182849b10660ebc2d1875302a609941318787000e0e341a2809b07b2108c573854f0c36112c2394953884624123dec49f0b45054e4db86250936152427285a309ba20440a9472d8c4a0d342a484eb1631033612483a3128d00d62c48035019a268435746b78a9229e2066c0cd171216dc01a86b108b616e435285b50d6e0fdc39686b90c461ef2396c035019a2e242db86b107ee090435d83af0b0e22b45af86b4806b03345c4803516ea16dc393845b0b6a1cb41fb87d5069a2e3c39147bd8a9229e430c85d70bb224ec1bd839b086a123a120c61f165100d62c489a1019a2e24062858912a600d45038969152609045c687bd0eb12e3622d83af07ee1f541a8854916f329e42c78a688483116c31185b90b6a2e343ad86fb0e8e15240108a790c322de42eb85d912761b24120837a971b0ebc1fb8b5f8b5629a2549c5b70b6a16245208b8c92d316dc13685890ed21d741d783f714d209cc2d58968940f16dc2da8587140e188c1cf8a9308b60ff4531848e952716d42db8a070c4616245ca8b8c940f1da43ae8a930f0100d64a985b90b6e16d40668b89018a281c01a8b970ebe1e0c3b587870efa0ebc1fb854902be29e42c785d715ce2d7a5cbc5b50b9e2e5c5adc5b716b52a4e2018a92972f116c5cb4035940e00d4520845b17321d7c38387830f0e0ebc1fb849b09ca15241f78619052613725ccc45b0b9e2e5e3098b290eb615243ae4b2988b60fdc21b87ef01ea124a520c34f0ece242c3b44035940e2e541fe8b29006a29043c34b2996521d6a520c3fd086e29025cac7550ed2100c01a4a078c3e188c3c349538b7216d42c4822d13e60ca413a8a070206032c0c7c1b303fe063a01ac33b073e13c41b98369006a2b141a94035914a254c006803486bf1524272857b07160d7a4b1c54909d615ea066c589019a258c4d0875692c703344b18b7596fa1c924b1c0cd12c62df4357496396ea03344b14b75819a2dd25c9c15f10e92dd62f081270b1226844738b7496531d543ae834d1215033635580cd16d12c2e3de876e93930fe453446eb867a0f4a066c0cd0e762e243758720920f176c4834833875e16ac19d84e707f2) (ReplayFast.packedGroup 6 0x116c2c48075051b26843ad407587ee1f5456283508017162400580750b72032e4d086fa80eb002c384826d018a0acc01580350b0e16e44ab845b04820fdc3ec87070faa0d3406580750e0222b4382823b8a9211da03ac4e9093616ac5b0800500e9032e2dc895708b60fdc3ea87d9075e161c0ca84d909aa135c03a8701115a2de43824075875e16ac450800700ea01c42d189fd14722dba005c589051a2e2400580cb13421c92065c035033600ac2c4839b08b6134c11d854916da1d042c4852904ea23ec1ae83570196158c19445298b1226843a3423b806a00ac1cd85890fca11dc5c2823b0b0e162413a88ad00fe1d7223bc4ed0a6508ee0628b3504e9002e2db8b89051a00ac01a858708ee164c2d5800b0e4e1cc4395845b07ee0fbc29488ad0a921cba005c4770b56164c2c7859117120a3401a819b00561a0422d83f707de1f5405d80bd0e5a15243a5800b16a608ea005c549005600d447d800b125e1b3a3a5c02b006a16243be82730016058436a472d806a2e240cd828d08ee16442d586810056116c2c78a790c360b94396874b0ef608ee54e823b0da51d2e1468b8908ee163c01a819b0b2216ac340802b14f2116c30d82e50e5a161c45684770b1e00ac5c4803503360a342c885ab0d02116c30d82e5064608ec563472d806a00ac3c3878f04761b52340c5b7006a1dac3b286810e1f21cc271447797120a3423b45298b6e1c9c0cd85870fca14a439584ed115a1cba23bc035033600ac23b802b0b1209d41d783f700fa1fc2294c3f709ba284425087b9118111de2db85870ed614a43b28477069e1b46456876909da152427044778b6e14a43b284770d0315245a9876888ef13bc2db85290eca13742cb8b530ed2188c23b453392fe29e223bc39f14ee1e844338050851b00ac2c482710b9e187c14682e508ee0e6c22d86130a922684392875d0f1e2dca269c3fd09de0d344cf84de873716dc1cd4477851a0b942db802b0bc200d412087270e9e1da43c780cc851b16dc015861f0b9e162441188590c2a2aec3b485370a9e0dec14687a513421d52146c50b0a662b2c2b342718b66162438785b30b6e1db4015872d0fdd08ee22d83f70faa0ebc0cd83ef017602f4005861b062a24ec146879d04762614597800700ce214a005c4390aa6134c028879d04762cbc0058067000e059c0e7402b96fa1cdc015822f8b6a1cfa0a9c5b50b6e1d9a015c5b9045e054c5c4802b04e21bda1f3c5870b1209cc5b585e484e300d42c3858903360c14153829d052e02f4402827504e6179c03e81590846072c340800f10a900ae2dc815308ee00d45c48153045e16e41388743054e066c182829d052e166c2ca802b075e18841af861708c20f9c3d58a3e8d07066c56f885484e313a424d88a104e211de16d870684e3066c18282a710aa0a5a117c153171200d406285870b6e255c0cd8305054e0a5c14e85950b361684132875104ee03043b2811b0c2e1884456876a82a71c842da873f0b721bdc5c481530a9200d427683c704e216240cd802b09ba13842c8859f093608bc3a5876f153a1b3411e827302b2073c1f4c01d06b908be1d7812714d20c941f488f882a716e437b82710bc218dc5c48587045e163c2d585e508ee054c3b94477824e277c19282e50c2e112c23b85630e8108be01a8b89078e066c1d782710b0e08bc3b988ad0ede13a424d8a4f0ea213742cd860d14d20fa414f422f806a00ac2d981270d060ca4192822f0e811a0e01a819b075e13a424d8a4f0ea213742cd85d70bb2183449188a3053e01f41f486828057066c1d783f9143a0d3427783ed09be250c23084a3000e00ac1bd4529819e0d3c52742718e4216d45c485b30b1209c43ba87830b4e18742228a4b104a1de429487c70da11dd65c485b90eea1bfc383882305ca1ed23bac03517121d3c1d784ed0a92066c53d84dd09c216442cb87b70eea049c491807d07260c941ea82e507ca186a3dbc61d170e184c12384610ee319ec1bd474f89da15242db89570ed6066c2e7861d1046138453b8315069e223443e42718b6a09c43a787830ee21e04093832905c62b223a7c3af0b722e2401a85890e9e1bfc3ba85cf0b4e09cc3a8876f02c20b8c366475189d2126c56188550b451d3e2dc81270e9e1c1c38288eb05c61b023a7c127171216243a7875106520c9413987430b6608bc3bd81610e9b0b8c369422f83f6049c2db822f0e9a042c324867508a51d3652f84770e9a158c2554751806a066c1d783f9069a13bc41084df1286128c1c988c08e9f00d40cd8b89018a13a424d88b70b56228426e88550a9e248c4fe807d114624141c9c3bd0f5a2b9a138c5b70ec61dac3b4812706520b8c56540cd85c61b2a05fc8a30985022e1db85a2806b1aac01a808b019a02fc5c4862704e216d42dc893107260c144ab87030df6116c21483d18f6e175c2a78612872724c42da86270b0e2aec1e3845b10b218642eb87b70eb21d6c2a488ad0eb909c601a808b1712189c05f8271060a0c1c2dc895708b61f0c24983f716cd09c60628035011602fc5c483930c4e09c442c85db02c909c62db876504e21d521c9c62715760f1c22d88590c32175c1c9837a878f16dc39c43938b32116c31383f706c20e4c2a987c286bf175c50340bf87a202fc2ec85d701160d7c21e837a86bf022c1e8835f017e)))) (q (q (ReplayFast.packedGroup 6 0xc54187831705ca0b5c00380270a521d0216bc78f05ae21d419181590432001c01381ca85af1b0c0288985000d09de05b83fb14b500de2ca859f033600dc42a418f801e1aaa039c779078e02dc0078b890ede208c35c86b300e602dc5308b89080221e450e895f0b42001c231829f005206840c7805080e72c1c356406d806613bc414815910e901162db800f0d62066c1558b890ede0a5c46580af0166167c2ca800709b200dc4c2876515e21b2a007c04500da2e2400786270b72002c4ab868f08b60ffc0a2899112621bec51d83d0808b01b45c4800f0c4e16dc0058305157601141548073016e21641ff853280e701b42db85890f922bb2022c62706be0c1434b837b08b6216430c85db0aa61f0c1b08164801f27c4239836300da2e242c383050552011405b8b1714c21dd42cf85950b3609943018b2900e61d7c3ae800f115a1d62039c5870b121f2450f89f505ae1b52007c5870b121d7c003875d04ea288403e86c901be05fc2f2800f11dd01165c4806d060a11cc15483630b6e1dac13b859b0bb6175c2ec8b17146e0a5c1bd80af00e605040cf8007008a1d541a18688808b24c402246898b6e2e242ed88330e25183e4fa875484ef16dc1b1876b0b0e01b45c4827714422bb2301c0b707f622f2239c3630352002c2c4869f08e610543448272882b002c34c8587082a002c5c485db0d2217642eb88a3106511ce0058b8900da16e434783630d3e1a642c38b290d3a22b434d83e7082b27d434a43e78936002c2dc868f0b6e1a5c2c38589075e16ac2d1826504c609d4003807d068a298c1ec436386c60f9c20a806d035216e42c4827305b22ab220acb8900da18842e78a950b120c1405b82a90f961d2c47480de87cf01b4005858905b21f24345436380da16dc2c482d90f921b2a036c00b00da0f1c1b183ff0d250d8e39d806d06c61de41e383fb082a1cda1b1cb690b4a12a42f083c700da16241b1840104e61f240ac83e70e761156583873486c7002c2c487c905c61a2a036cb890b7216dc2c4877900da115439386f508b62c7c05b83ef07e616842cc83af076a0d8c40c87250f9a0c5c187893b01e624c413a849100fa018407e44558b721de403686f717120f1c22d80b707de0fcc2d085990d6e206417289f30e810d8e2a983150c3501b60368b68831f023c1b1406d8b0e01b40c7872908aa27d43984455831e16243e48af2831f01b42dc818f0dfe11542b1870688ab06a42dc858904e60b8c556418f80da0f1c3bc873b031e10562b18742831f1cec2d285e1016e12a42dc85b50b12063c13987c902b20f9e4e588db0e99063e11689c704ea047c091812900fa038400e818f13e50d8e09b80e0819b18741b1406d8ef22e242dc85b700da1c9c37a84150e4901b63bc8b890b72161c2c480cd08aa1bec3ab80b700da1d7c1f3859310f20fbc3a384630c061d742a484e50f921794364850b0466202c2bf43e78b721bec05b849b1712162423987470c060f9c272875c80db02dc3ab85cf0b4a11cc3a3860300da1d72301c22d04ea0ca403e811f01c2007445d4473869a21e427388b71286067c23944558ef216e45c484150b560ebc4288a690e0d01b62a4861d0a4201b220ac3af019e16ac24d80b707de21542d185d70c06183c20a8a610ff1033e2d58766819b2e242db85b50eaa03345208969019e1daa066c5b717121d8c2d5855d045a03343b58637019e1d2453489f30b3226d452a40cd8b6e11540ad80cc8ef3002c349477585521f2c0d0880c8ee70aac0cd807512891dbe155819b05391d9e1a288868eb702cc416474f83362a9220ac5ab07ae0f5420a88a28e970ccc30b806508c60142396c5d908c2186a384c34502fe1a12381c0b710811c062768a728d031764230861280db126c27289d1131a15ec2be882b00da0ea2317c19900a105d62d2817510690cde19b84c2816b038c07480b5125115a617782210645158e2c389f48a67166c2cc82990c1e0fba294c88d0f2d13660cd827100a2167c2a9870e89af15ec269c06d0af90d8e485852113a20d3c1b1896288ab1624139439b811e001a159c9890ad10a360cf84de84e324ec41e4241832620e2065c02f00a102f61168a5480eb009c155819b053a0a6c3418a6700d2037a01bc4e9115500d60138ab501ca01a400b81ca80570c8c48081ae801700d4015800b0b6a16e401b862700ea054c381845b060a0a9c30b86190b36175c1594075801600ac01b86270b7200d40628589017a116c03a80cb006a002c01b802b018a090405ec627051a255a01bc5b7001600ac01a85b3018a161c38487850eda066c3fe839b08ee1dfc5be876107ee0ebc138878b115a1e242768a7b15021f0c01b8a3d08aa0dea01bc7fd09da2a043e182a703360fbc05e88050f2e2b7c01b8067092d11de153819b11b21ff42748b65117e2a04559859515fd0e6e38482a70f0a066c2db876d11b20c7c23585870c5e1fdc5b187890f1622cc456877e85672b8c57f85550f86090c4c9428d83360c141538075053a0a5c22f8aee84830fdc09f8439132101d60cd8305054e25d430b400b8b12002c2da828d001616d42dc870300561e140a9845b006a0fdc1d787d507de0d4405e80750c4613dc1cf888d091e10a44a34075801600ac3c281530b6a09043c180750ef22d4c3c04075801616d4015878502a6) (q (ReplayFast.packedGroup 6 0x1b1634c85328d3b00a442a4699816e018e07280e300c62022347c4f116011a2e38e8b930ef914a62ea85a70b4511e62d58b0887d70b3c363402b8446056c473802b023e257214ac6bb11861c72117c95b095d0026004874483d31e2457886d68013002439d412d864a0c8c02b821b0ca900261f582ab001204b40f4844b089a1c9c05b8401102a0d441fa84790b4214a400341e9825a07a405180b707c21c9a0f4c12d03d20f7c39341e987d60aac40a81e905ca0a7414c819704ca001c0f8c027011e1a2443680de83d30024200835107d617f42e5870b055609840f888d5061a014440a86890a5223d2096c12d0d160a5409683eb00120d441c181e9089608ba345c4070e6d07a615583f5102a168447b81e88d1300b409b80de845f0aac1fd881511ee07a4130822f0e2114a604781e8825b14a4096460193d2001a096c00907d60ef420580b7055604b4041806d811e01b2096c3bd081602dc1a881e904ca098c00382ab004e037c08f8137025a01440cb8b05053908be2e589ba83d302dc155829b045e07a40c9858687d7180435e873307d61a243b082e10f160fec3b6877705920b7438f86d70b920f7c53688e68d1318043bb83eb05c2260c3c546818646088c50246018c021c820d2c1a51469180639d86ab12960fac30082e10e720fac1528259016e0fec14c875f05ca2484489860f88da0c92300c94b0c020fac1528259141e1dac05b829905ca180e19182dd13ed180617083ea8b1317dc265422b86460c941158654896306d41afc0530ca901d6176870c801301d4004819b146a02bc3cc819b146a036406980b7054a09641af4463889a27aa19cc33904fd0a36042890880131c8439d84b1030a01d41708091054a096400486bd0f160a3423184070ec20b242c44463881616bc13f82dd02b2118c36b428d85c21e2c1fd89830ec1002603a8009051a101c17082a504b20b2423984d905ca0bb414c89550e26028c4f544d98b8e2cb4307428d801212c40cf81a100ea0b841528259045e024420585af04fe0b2416e828d015e001c0c0831b88e6136440f876513661c5a146c091054a096414c828d01bd002625881a100ea0b841528259045e024405b84010532037c164831b05ba012c08a8039001203f421185f992421aec38e89d90da912c603a84b10eee1acc1648a0313b21c52258c075146a02dc05184b107c61db22c4c71f0b9227d2258c075146a0a5605b838280eb1624394873307d60aac03a872709621c2c2e582948963162439983eb00ea0aac0cd8261052e0b94393872905a217e203ac2ab033602dc46c876f05362ae40038037011e009c03a872b01be13b4034872f039605640b984b10d8917e659687308b131cec1f585890de2180437282ab033617e2300c2ab033602dc20088d915721b84003807509da2c1c37645f9889a27ac4d980a316961b6a2c4c3eb0e8a16241c14295889a066c14a85f905ca14dc14b859f0e1d1626155819b016e23643b7829b15720b94127832504ea047c03e8587950e037a1f5c72107d61cea2b1c94b0d6114ce4a587388a5310041c1cad10e710d861c1836088c7088c0d843eb88c60fac29487450e6e0fec35582cd0d8e088c1948743124211b451387388a531d1439b83fb08e6248423bc70d05da2d34236891288e71dac4d9871c87d7118c17182d107d61bc435189e70db50fae1f584770d790fae1f5873707f611cc26cc6cb13661b0a23bc6af0d4e0fec4d986b088e7230c3864463882a0d8c3a2441585c60b441f386f10d7a0fae36b88c30e3d0f9e38685cb05da2d341e385fc87a306140d843c788da0efa1b1ca0f0e850d864e88521068e006c46d435f905209fc27785af08150ce6025810f01be0b5e0068038851b0244164827f063600340258038848f0aac0cd84ed09be167c14d8af501b214a2117c0d7026e20220f4c3b7017601ec4378478831f0a8c0cd8259094605a458d40ed89460a32005c00b045d01ce3fd80e5012e01b642a883f000d002e4f8800b1712063c0cd83c708b61de405b82ab07fe2a0a005c5b900161bda007c0ed00f5002e00780731712002c2c3818f033601b418282a7053a0a5c05b84770b361a7c34d8b29115a1a72036c18f0336003c0398b8900da02dc155876f11b20a6c18b85950b42098c01b827705ae1ca439880070e561c9401383390a521cba036c18f0336003c0398b890016161c2c4869f00da1a6c456869d0a9213b453d8aaf09c2284426e85970b3e2a741af893b0d160c3c18a824704e617940f481590a1618040fa435f8c360fac14f406d80e6002c34f8699082a0f9c2b18694808b18ec011c35d00aa008a007c5b7001e1ac40cd80730ed6002c34b8b890b0e0114187871300da0d3c52786d10ec9011600585b70d2e003c35882ab171201143b7876901661364016852880e701cc2dc8b8912ae003c35283610e0a002c347835f0df22c1c37f43618b9e1524276861d14ee223433d868114a615f21afc401069a00cc27788f312860dc41be837b08c2226a039cb890b9e003c2db877900e618841828b2910220aa454a853705b21f2c19982190e9e093403286b10d661ae405b80e70802295435640738ef22e241e380b700e60c5c0c782ab0336236414d8263006e0b5c003872b004e24ec29489850e5e1b141a1c50f09550b5e0cd82ab1712) (ReplayFast.packedGroup 6 0xf84355828d0b661e04235853d0f4a20d42c4810487c316cc2e386bb051a17d43b5434b851a05e4416835304fe0d2c04283e08d231a4443385ad0b661e0423582c90f86087c12c82f705da024416e827f0d860564258c2230962239a348c69110cf172c2e382c90e391a462d9878108d60b2434888618e2e1fe617687c28d231f0c176871d144a1fe205dc691018a0ef43b186df05c202ea42ec70d0b96275a428c2a311b91fc61518ad6817715742d9850c801f02ec00746918b661a443c0846b0aba1fc442846918aba1a42429c5a50b521ba2080c101137a162c143417589d205d2428c32304421e3c28682e3109d17f62fe8718909f1b0c2fec1050b9617f2082c3250646015c08247518b561d42420c26115f520e627788388f1316ac3c4467f801619fa19cc119067120fe00581aa848f1024123428d854a0a322dec5bb14c90c6e2d5831a882b16f420a4277875e09da3b9c4e90ee520e620088f281d7099407548358b820f7a419c40714b120b61568b0e8a570fe429543c58b560f12381c2a90e050f262c983c88f13127c4644677801619da1c3c5ad0f1100561c3801482a3082c0a84175893605d23fbc2d10de51fc603a869185a214322b0c0590ad90f9e20483e68a1b1d0c3a085610fee0ef428680c50ec5143617987f10dee0bb417288710a1a299441686910e321c5c155803711b920b61728a6504c220a63498819950a1cfa408ca6f0e7905c60b886c6901b0b1c36047fd858e1b1a3fbc7f70ac11fee16686be8ac3171c2fd85610bc91fde17687f687cf00cc1f347f795aa1fdc36d87f985ba1b0a3fbcad50d8e0b1c36f47f18e861d043f889f30d551fc617688710a221fbe36382cd0e191f0e3e185fc8fb70b3436347d98a5e1ea40ba46798cf212fa082c1050ca915862b083228f9b06140d747c3843e0c94082822a8f6f028c05b83e30ed503ae05c80eb00f5197e5338afc848f0ffc1a7824687cf04ec1f34653805a03a201ac03510a911461408451099e14f4329865f031917d62fa83de8f63169431484f30a421ea425e445185020f7c1f1845101550d2e204803309ea0d2a146c25907fe02dc34c8815051917d62fa84ca8f5712bc39e43e1800e127c1f043e987d2037a3d2c765103e0b7436547a1802e001a266c3df0bee13323ccc2c90d4d1e3646580068f1305bc42e47818e7617cc18f83bd0f021e164c187428f030b843b386de8ef30024349477783fe13323bac5370afd0d864f7836113a11d9e00487638e6e21ac34947578b32177c2ee8b9086370cec18d88a4801300243a2474d812e1ffa307c227065110562e3873287370c9402b81fd137a19521b1c167032a073a004c0090e750d2612f808504fd03de4f78521088e0e6a004c72106c6105400483490e9a03dc3ab860f0e851d5e38385c705921be44d346b38b5e2ba207bc5af01320fec1d783d501ee1aca3a6c6df00120d243a5c6f70da3094439446b3855a026407480e3004e1b4405887e086930d241b1885107050d261a4836380121acc1b186fb0e4a183c3af436386c61ace39b87210d660efc179832508da2ac42e5874785a21c32399c2510b19105620a873a8cff247433f4415882a1c82394c7430c07171c2c645f98946099c2944415882a0e0a2b1c01b000d105639484150ac6180c36f8099075e16bc1ea842305920b742fc46cd885e228a2b1c7330ac60024366473380121ca436686a50d76183e2e382f31242183c55846cd8d9a1bda394c60310a2105238fc2690f611b1617086c48a3f145c28f46e782462cda366c2f303551ace00486f68c07002430186ff0d661ca4179899d03561b3416e86e68c07180c1a4c3fb0705005600a83488c071cec20ac6ab0e4210540048b1c882b1054301899d05ba1b22301c2e1141e180a20ac7210e6e10541b1400f84d2003a387c4df09b60524511405980b2195237cc2f305da1bca007c3b7001d0dbe572801b07ad0026004874480db096415586d100da0dba0c7c0af031e001a368c033004e02642d7827f02d205e434ec7e715c90f9e04880e886df02642d7827f161e1e321a5c2ab00da0dbc1a582ab07cd0f860bc84f304fe02543e7406d810a02bc072400980121cea015c4e9117e20a2004c009005601b434e819b05561ce422683e101461dbc40a829b006a1f6a34ec19b055602dc46c876f102a00d4003468b80660cec27a836e87cf09045ac439b92320d1c25e406d80560f9c01982ab001211dc03682ab006611dc39c844d13d6028c40a839b01c919060b084ae87cf00ac155800906a20f9c1c1406d855602dc036869c88ef02bc04180e488e7127428443e7816e1902015c73b00561c82083c10707c100ae0158093005601f4599402b80561aaa18dc18102de1f9c1eb402b805600241f38259054a1a64170847304b2283c490842308ee16bc1e9827f07aa0b7400d83b3063613660b7800688ef1364176871087cf14cc0158009016e0f9c1b18737075e0fbc22584770db628343774477875e1b4421183d50b5611dc34546d192421d0a1f3c00910a21cdc01583e68d8b0b8c35f422f85c61b1a015c0090056098415286c48057252c36f82d10e72098400480b700561b44507892108461be41d783d50b560b3411786ce8df30b3436446d1859a1b5234ec0b70c821a64072869d06a10da619d84f106d1))) (q (ReplayFast.packedGroup 6 0x1b7c1668205008217140954205840a0b1c1464205856e1d0402082e50bae1764164837b068e0b3c311859b0b8a163c2cb83bd018a0bd4225860b040a0a7c05189eb02ca1ac2102c20505ba24940b2830a86971f4c2c0430b8d42207435a42cf8b36175c2ec85c505462b8c2f385e50846142c185879b0c460b3a185c45f0c16223449a42b785920adc38d82e70e090ade02082c905ca0adc1854233846616021a3c5d70bb20bdc1bd430b8c461bcc3cf82f70e2619c422582f485ef188c22d82f5873210f41674205887a0e6420684990f3a08140d0867b0b02148c27d42cf8c3212542a6879c80830104166c1210e89010616482e5051a0104163c5c9142a179a020c0410b921d04095c5e50a22285a020c5c9077a031431182c710b2185c30a8abb089615142f385e50846142c1668329023e0594426840d023e0e94120804b06f61ac4020812a859b0e9431182190b0a0ef409e8165109a0c2c20642c78c46185c30a845f104d0aee2e489d6856f0b9c37b428d85921c32095c88d025509062db83de843f176c3a2412d8c461852090c12d020a16cc120832502420c8c02b821f13ca143405d83bd018a171c43885fb0a1607f40b283c300fa199440f873d0d5616cc2d684f302f212fc2cf827f05462172120c075043f0b24082412d93ca1d0a095c03100dd04161de80c501ef1d8c36f404781ee011c34a8105043e11ac2d982d105c61b0c176884e820b03dc111804705a201d419140f7808e1a4c05d803f0d2a11ac095851f048203dc08285cb025a18a416884f30fb21b0a120c12b008e1a4c05d869508d60adc08282bb0b9604b636982cf0e3504ae0238693017600fc34a812b01ee1d04192803f0d2a11ac2d9843f08a217144de812c81ef17cc17282ed01ee0b4437c40f7851a169429086290f520b4435387b109e60aac48c80f7068e166c2e8839911ba295a095c0470d2602ec01f869508d6102415b83230696086409587810d7213d401982ab048211dc30042b785da1e04146c2d10e3504ae3c08704808f1d0c02382c7051a04aa115c2330d8d04ae39a82f505ee02ec34a846b06ae01543214047808e04ac34a846b0d4208ac17682cd0d4d0a362d9850d0d261a5414682b6858f171c2d9869508d61f0a15bc5b31242108c48983250896047c333428d85da011c3498695007e2484211828d0e1a0bcc17284090b8e1ce415b82cd0d810ade2d98261016e246c14f8185099e1cfa146c5b30a1a1a4c34a83df0276112c33340478d2a11ac02382ed0e1a0bcc3498695051a0adc16486d8856f0adc36f428d8b8e04ac2d982f505ee1a54235858d0d560f0c13784b0846322dc39f422b8b8e02ec082412b8e8604ac34a846b0519011e2d980471225063e013885482571a4c17982ed05ca16cc37b870d04c20aac46a882907c21ce2082c5b30461011e08280470259040615684f70ecd00fe39b822b058e00fc0c7869508d60e6c2d980bb06460c9402b812b0202162c48886548a3f0b8c350439b84560b1c34a846b069716cc1928101025904ae02b85fb137a07f4095428d8b8e16cc48985fb051a0c8a115c03f0ded063e34a86f708d616cc10f8325020208aa01fc73d007e0b1c0c7830d85c612bc0b086c6831f0b8417186bf031e0c8a185c4f70d550b7e16f86c685770e7c204862906460c9410c811f108e125c215844b0bfe14dc28f8580831f12ac0f784ae807f1cf434985b3058e1a54235803f031e0c8c52186570e3a172c1cd85fa851b07f4082418f8b66143436f82a505760a340c7873e807f1a4c163869508d61e9452186570646086435d813b04da16cc286834b06160c3402883a5126600fc38c86d486971aec155826111aa23743b5834b0f05195e2d980bb0b8e207c118c5fb06460c940fe8057137a04ae118865702551e9636f86930d2a0ade152828d057616cc28682a5056d0b1e176870d05a20b1a3c0c62910910ade15b873e8d2b16cc2f9831f00121e0434a42bb854a0a3415d4767806620ba163c73d0e6e0b1c38c82ed0e1a1d0c2d985c70ff60f0c2c6826f095d1c6640f86410ddd0b1e1798767058e203437c42c78ece0bb438c8711058e1b2238cc25905da0b9434982a5051a0aec164871910a21a9a3b3c2f30f4a2bdc3b3881f0e0d1d9e17282590ece0a9415d881f0f06214435d47a5903e1d7a3ccc2c90e251d9e14682a515ed17e611486b88a5317e4294468784aa23b2294cb210a5119be2ee86868c87190c33783908e9b148c25e46eb8bbe168a348c5df1145193600587668bfb172c48e88648bef127459145f5867613d42c4c8170e9a28ca29ec0970dd5114631489ee87d30d1404b83d287cf126c27288db097a03b42b143e185ca0f8c41a80a30bee193414e434b801617d422842478066009c572418f863e17cc04885b30f02096435582470fe22a2c013818e856f024415b8799048e066c545802d10810aee15d8742812b02540c0827e85771a4c2d9850d04b21e0423585c707d216b416483e1057602441f3827f02b20d2a1f4c5b30b8e1e0423582c910c2171c2d9881f05ba0f9e3fc86c287c31c6417689c30bf90d2e111899d11ce087c17282f706be1f3414b428d8b661e043498691051a1aec048813b07ce1d4c3db83e8851b1a4c34885b30f0214342648259077a0a342d6834b0d550a3634885b30f02) (q (ReplayFast.packedGroup 6 0x1cfa295c52b0e7d1f3655c873e8e9f1d3c39f41538992054a3e2c7e50e7d00de01b873e8d071a0c39f47018e021cfa3b7c76f0e7d1f0e41b873e8f83258c39f47518ea21cfa066c0cd0e7d03b6076873e8f7320e439f47738ee61cfa3dbc95f0e7d1ece459873e8f632d9439f47a9962a1cfa3d2c8790e7d1e7e527873e8f3b132452b479b931a1cfa3ccca7f0e7d1e5e530873e8f27236c39f478393a21cfa3c0ca770e7d1d9e485873e8eaf28dc39f474d93461cfa193c3270e7d1c66509873e8e2b284439f4705922e1cfa37fc8890e7d1b0e447873e8d83229439f46bf90421cfa0d0c1a10e7d06660cc873e89ab135439f4195832a1cfa0cfc19f0e7d0d361a6873e8a97152c39f45538aa61cfa2a7c54f0e7d150e2a1873e8947128c39f419b83361cfa276c4ed0e7d13a6274873e89df13bc39f44fb899213ea273c4e70e7d13ae275873e8d6f13243e24555899215520d3c4c9034d138e271873e89c3138439f44dd89ba1cfa26fc4df0e7d136e26d873e8a93152439f455989921562250c4a10e7d126e24d873e86a713241a9455b8992156a27cc4c909f10d4626483508d431e5c39f44e589ca1cfa27ec4c909f91a5628a857a8d2306d419443cf806602dc338880f0f950f2e1e583cf01d105fe0bf84c48d1705ac40940d78f96035c4074685880e1a2a33ac033055e0752338c401127119ae15382450c4a264c45887cb164e09c2333c027159d07360c981cc8caf0ebc1fd83d48b130cec20385888c7f18fc33e46558c3a2092317c50b12dd183e1c2879e8c1b203c3e580de8a27144c255435f810a25320d2c2a504b2001405781a50531011e0208046836b0c8c0d881b5020607fc1af460b8b561d5a304c15b0a222a6a300c49b11a101ce01983fb055602dc03945ff8836237a1f8c3b701620fc22fccab5156d176e2eb8a2c8b3f17d427a88a11005147e00585b70dc913fe0ac827a89a314ec0c384d089630be42fe44a78b96282224ac15b036111de30a820d0a1111d62e4858c87cb0f941a744538bba1a42228c3a30b050fd6081835e87c3159c2b6853b00b10e6e12987c686972b64342432184b20a8c42d42fb8fae131217bc2bd041a078a0f9c1f3057d0b7609384750216192433a84530b6e192433585e70b921e4c17d42b9951a0392096c22702590ace26f84e30a9213fa146c5130959081611185f883db179c2f585c914e105963ef88a4825b172415c80ff064617940fb81ed0cc904960a187cb0011048637b81650d8e0d1c090831f056618dc096820505e20bbc17381250aba0ebc2f9870d00921b7c2ed8aa90e7a0bdc2d584f31586126c41d412d85660a343da812c851b0b9c1464049809214fa159c62307ee116c16e811f0e8214442f285eb0b8a108c248838b0f1e0b9419082b28243048437b41658f2a1ce2092c1250c1d0486090834b0d8e059439d434b840a0b9c23b82e50c2a14dc2a482f78b72132c39f42dd91d61d02096c2dd05921c52090c743068e048409686f685bb172412a82e70f8108ee177821b064504b64ab87930e710486090812d0d8208ec17282e710b2176c361423b84760c92096c23b025a17242f2851105c61c1211dc11f08720b72096c45b025a14442f585e50846171416e88590c2608543ce412d8e360bdc192412187ee116c1d783ef024227143dc82dd025a123c0868351074a18bc11d434780821cda17bc5db16e10b8e173832485bb0fdc4c742c791461d320e6c16b03990ade2e7860882cb2d143a0412187ee28c2020c12100821d1208cc30f0e190226411873e808301042db8089056d041642989f90ddd030637285a90ed5010639c8041020901de5378740808301dc2d48743008201dc2d688110e81010622880770b1e01042c986b70c4629e442c8119112e030208cc54d08b6188c1a883f5023201441d2832516760efa03bc04100ee059430f82058f6a1cea0b2c20502ca01dc168898707c21c52102c16500ee0b441718205130e01043c786c2840b01dc16e8741087e209428b82c706f6081449d8457027a1eca16ec16500ee0b444d082cf84a2094c37942b780820c920b2c1650dbd08fe087831882cb0b8403b403180620db203bc077020904b6311897a8183188c1cf845b047d01de15b8743018a0b240b2804100ee16dc19280898786031c1f1407785ba01dc36380410f1e1d0203bc3470b9211443118077062e0e6c49d845b0c220e94358888d069501de3118259018a0bdc35882cf0546214409686170532151422f80c100ee02242d18179094d0bde31182f6868f0b241f087150f32188c22d839b068e185a185c52309e215ea15bc743056e0b2424a82dd09620c2c39c449587c21bfc24a87148617188c18544b1808212c424a86c10f1e1c12258c6c30f1e1c6a185c45b05ee0c2c2e285d90bae18341bd87d309610c2e17b845b063e0c2a0b2c3bd02c9143615186aa87370c5449d879d0f66108c216839b0b8a179a24ac5c90b72275a185c613042a151418c879d022a0c2c24a837a85ef216455d82f716dd12c6185839900d2160224ac3b515d511de2ed870c88a31cec1f0c0410f690e6e309854506f60c2e21e89ec85eb20ac2968a7e808321ac02042cd85ce1c1a163c527088e209215bc7950ded081630e8abb06f6149c21d88248083278c020412b82ba06c2020c74310d6) (ReplayFast.packedGroup 6 0x7bc3db81850146226a45dc403073e126245bc3750732239459848b3880a10dc3e848ad85920b4c3854235846a1f2a1f6c49b09d222841f680069157126c25f46b989d2139435c48a78066101c07448a587ba16e4299408b94160514199406184be022a02ec06100ba0db244ec3fb019d226e00588fe912f0e7c09d84090931223e27a88168d130c044a48afe891b282c246466782f217da2afc83507c62b8426584ab00aa0d5c08482010abe01220e8c4f7073e0dca092c671016e049440441a782f216b41568003004e199c04a81d1046e069a075c0af01061a240758050869316b415683488ee7169c21b85f080571dcc057802a827b04f4028437d897a0df42bd487d87fa21f2441c457108121f61cf845b10fa132444184968eb709643ad45db840e176a226c43b0be10f7e22683de91130bac5224413847a233a0a3c34d082504d609a814700a121e603889ee86e30e7c1b8486b8b6a133a246c3a5091a0a2a424c4f710d51ea621584e188760dea1f9c49b0a8617dc44585150bba14243d483cf0296158a118c409016e08c41a683f3034221e2017c0b70552051407384e1005e0c0446b47eb9416051c09a8848817f16ac2fb80be87130ec421483888f5b0cec544888b08691b1612c85a28d2b150c34a43a3875e0e8a21ac43508520dea27fc45706f5107e0578a3480e30b6c038872088330e6424c43cf800200140c142fb8fae066c46c834e80e301c4470827d808e1cda0e2c0470e4101c62e985d10b2e16944518a5100e217442e988a30baa16642d28159038a212c22083d905f609f435388750d450bee0b787ea84fb16942e885d311461664425844107b201f40ac88e10baa09f416d872104f61b6c4ec86c4838b174c2e88599002e0dec22083d880e317442e988a30b2e10642e885d31146165c2d282fb09e613a40bd816b037607140bc85d10f5a17442e988a311c217542cc859b0b4a0f6420f86db0dda001c29c807105360f3c36c441f80fa13fa20cc7f314f9105e20b8418883b107420f85a2910f01043494425884a24b210ec53b043a15aa0f6c42503d9220e09a805090fb0e840a38496869305e41a448798802117402880cb07420dc2439c399086a123a437c3a510890236201808c90bf139c24d885e87470d341d1406b892601ac247486d88b62712435c39f0b09219e22d8612909f123c24c8111028e212602888810a96160a3dec409028a1262266c5bb099917f62df85fc87bf16ec1ef473b863e25b2163c375058d035615780d48beb101c2fa400f89ee003a329c2af0ca5129e2008848879f16fc253439585520f3a185c395061518c62018882899318942644125809a049229ec4070a790026315800888d711ac318463388d618ca205c46b081511262358448881f11ac207463588d618d231bc46b0c6d0ea623583a8875b11ac1d643a788d60e9a233c46b08cd11962358464892f125c39d449189221cea249c4930e75123e247873a8933126439d414382861cea0a3c1470e7504be097873a826704cc39d4135826a1cea216c42d0e7510ae215873a8913122439d442988521cea0a2c1450e75120e241873a87ef0fdc39d43ff87fe1cea1fec3fd0e751026204873a890f121c39d448189021cea242c4850e751236246873a874b0e9439d448b89161cea1d0c3a10e750e7e1cf873a88ff11fc39d447d88fa1cea22ec45d0e75117e22f873a88b3116439d445788ae1cea22dc45b0e750e661cc873a886b10d439d443d887a1cea21dc43b0e75188e311873a887310e439d413b82761cea09ec13d0e7510fe21f873a88f711ec39d4405880a1cea21bc4370e7518a6314873a8c3f187c39d46278c4e1cea09fc13f0e75100e201873a8013187431480088ef3146c42f464d932a17c2305c5a50a5a1d320f7c34d09bd003e122884e80131c8400487430e8a1cec0078127169a1d1a007c00b0ef1002600580090d26193439d800b0e42049c19487b50bc21d144df85330e52248417988710e1a0ebc12784230dee1f6c5a288e7153a07bc3a086ab0e7a09ec2d584f300fa2b0c007860b0f7a001a432c33b080e1ffa06ac7cb032e0354407486189ee2af242dc2651679216612c82a304fd0a8612c82a104fd214e12a84748ca70504329431b880e0c6a342ca990f9117d619d85ab0bea1a140b5817b06a6001c1d7808707ad21464db8050909f0abc48743c58b560cec51983c507b1213624d85a2811b0594046831a90930d341f848478a421e4a04ac2a504b2025234cc3fb0d3121062a486128d7f0fe435f4839805a039a41bc5ef066520b6180883c8b3f101c2cf482b8f96039a414c4a304c6168a413c07d114d01ce03983510fd9208e2ae89cf0b9e0472410c0a3135d04762a484ed0c2a184c2be84d7023a0c4c103893b063119ae182866a903b169428d88249027089424a432f855e0cbc5508804836b0ca40ad81b4901b0ebc2d144e190aa02dc1548ab487db065427043a387f20fb2018c4f7074600c239fc4ed0336137a264c54d060e18620d2c4c903491806300873e85670acc39f416582ca1cfa401cb770e7d1fee26489b085eb0bd439f45298a521cfa3fcca8f0e7d1fc644e873e87cf0f9c39f47e595f21cfa3ecc8dd0e7d1f5e581873e82eb05d439f431b86361cfa1b1c3630e7d0d861b0873e805700ac39f470f8e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c42d8012801f035c01282ab028220140e9801b077a00440e3814d02d605a40a78031001e19ac20588d5091a282c180893305b603ec2d88b31082e11a2018c01102d205ac0b380250556050440281d3038e13e420488cb05ca0c1417e832f01b200c44d688770e3500c60f486f08027035c01282ab028220140e9801b077a071c00881590062001c0bd801702e6044c051801306022354199840b09ee017416d8ad303da1b3c57886d480bb1b4c3b4877b051a118c4e08786802705ec009836708160e9427c4031800e071c2da801102ee005c372890d022500960128011032e01b40c980af0f420cc2012c2ab00360ef400881b700da02dc1498193015e158c0cb80b300a2071c1a9803101a61f2c19981bb05860b6c012862708160db402e839701060de42ec85550c3617fc25b80fc810703cc22480fc804b0aac199801108d6122c003801380260092018c08b0062102a039c3050e8901b6089819311ed006e03681490036001c05780830225006e0368073100e1f2c00881c7055605ec00d80170026044c19880b3016e2014028835303a6009414988b10916102c018814480e7052440387cb0022071c1558073037203542b180f902ee05ec00b801302e6044c0de80b3100a01440e98025030a0a4c45881c30cd60e9c1ba837706fe11942aa861b0b1e2a9a0e1cae10dca1db43b286cb103e2bc43b5862b0ed1052600882ab02922a8c421414186062a8207cc1b9000d03560e3807306a606e440387cb0556101c4428a91000e2014421406d838e004415580d5072a13dc27a8353028a090c2038a9f02820dac1c581c3042e001c329807d00da00440ac81c702ce0a2c17282fd05220cbc07c850f075a1b5a07cc01102b21bb407c871a875b16d429c87aa865f1dfc3bd89a90e2d0a46256877f0aca1dea145c2ab1195085e180878c831f0aac0c741c385560c143c6414185562a7c27a80110376070c2b1814b0516050418288ca82830e540088159052205043e58301042e14dc16184af0efe1d9438b85cb14510a461558093114d0a2e15582908487035427b84f50eba090c3ac427988d21242121c01102b212b4560850f0ebe0b64364414586a605dc00d801702e605143ae87590dc62bc43644145880e14f40de865306d60dfc1d640d5802206ec0e181c70556090c06a827902f6005c00984f9022619ac05b87610eaa0f7c0a2808b01d20c04246893284f300440e3800702ce05ac364875909f219ac3b0881f05b61d7a06ac1c70556099405788d9101e0a7450087550f960b9417e876101ce1c441ef85cb01aa26943ae42438372090c1458007038e00440b5827909f10a2e0e383510fda1ce4155828b0523024c0de428b87be071a121c0110556005c0de81c7002205ec27c824304f319ac3a24271840214fa121c1c7002205ec1a887ed02b20f7c11ac4af0ec906f60a2840501d106e605780870225063e407882a82270aac30640f984a609e206ac3010486203c3e582ab007a037c24680f9126500f600882ab037200b4180829c80230aac01e8113032603543a78113007a0044155802d037a0a2a06ac113032e004406a411380220aac55188ce81ab02cc14988b100a100f611a80d48023071c0c7803d065e065c3e5829106a60cc40c9801104e2044c3b64291855602dc41c8688822701f41558a010c4e188408980af0ed6001c1e080970ea909c60e3832f030a2b82008c271038e20840084271865e065c3e582ab007a039c0168301002217cc0e3818f04e20f7c5058290802300f419781970f96063c155801101ce00b434487388023071c2da803d065e065c19887cb0326061415580af016602dc068880500a2001c0ea8011004a15e44b0876886631f2c15586531132038a197c18f05560cbc0e5802d105909c61ef862c81b31da43b689a90e2500f606b818f05560cc406c8033081219d41b388610396064c46e8271140224cc057803c81b3063c155832d11ae0cc406c83bd0816189c045862d05230aac46b81c70f161d1443882910ed214445764291838e16d415589e107c503661558331038e035c14883cb015e02cc06c81cb03aa065c0c984f900a215e4499803d807a001a1e5c32d031e234a148c32d0662063c155829103aa00b441e4291831e0aac1968299052213cc0c782ab065a235c19880d7038e02bc05980d901a6072c3458185032e133420285ab09660f2c26284b7106e165c24e846b0aaa186a25bc41108c912ce4648006852313cc0c782ab065a235c19881c70bda12dc25982910166036406981cb030a065c3fd84cd080a11ac46885990c1d23462d1861b07621192266cae10ea90a4646b8a01053a11ac0c284050ec21d7c3ae87550b8e13344d2418f8556063c46881cb01aa0a4446d80de8f171e1c2de878a91bb0b6c23548db84c623da46ac08b081213e2468c18f04c60aac402813101661d3e47b80de838f0aac0cd874f038e072c013802d0efb21543ab41c78e9e0aac3be802d038e1a0c3ab47ab8bf612b42e58a968efb05643d546cf8efa1c5c367892f0f451eae01587aa919f0aac0e580d5005a0a2a413c82704f50f1627a83c4919316ac0bd8345069504ce0a1813300a1230602083bd11c201c401f4313877a011a10ac6130c2e24ec1898215047d22f60a183a1092d07e60fc86649137128c0ca81ee8f6f) (ReplayFast.packedGroup 6 0x1604119888d03c613ec0e98210896f18a42e78612840f18a4293843b0b02106410388a88967002c4ee44b18d4a1ad455486a288f3026423c8b410b110fe605780e484ab0ebc1fc8478825b22d41738255025a2d1a1b2c0e306ca037a252c5ad0fd112563e68006891b220c3a2448b8e8a12a423ac3bd08d700fc390428588460a12227c33f0f7107662d5833b0b3e021c1d98a48833b291c32340e78fae13a424d87511142039a016c13301d2038c0168898818706740ec8980807300e402580c288931a7c3b586870e39104e5c9870c82ab055417b42718aba1d9c570827109950e4e211891f0725104630f877288170ebc35f40eb81d6129c00340d38b66171c29b854b0bf60b9406943cf847a2122182c45706090d7e152835e806b012c01a436994160bea146c403073e16ac278833b06d2063c146888b06f60d4c291874c851b16ac3d6418d851e0a3425e8b13002e1ffa054c0a903190f2e26786ab03121bda08ec5f315b604720edc4a503b61422105c4f30bed07fe3ac81ff0e55004600886c683d707ac105406d80da1b1a119c2330d8d0ede20986c6875b1c2436343a983d60f3a1b1c3630d8d0e9e38086c685ef07ac17b41f383e61b1a1a5c34b0d8d04860f581208203040436343978cf21b1a0bac1750d8d0e563c486c6871307ac4d5437f92da1b1a1bec82f0d8d07660ec86c683bb077436341db83b61b1a1b8c1eb0a690db628e86c6830707ac0c1424b83d6092a126c1eb049907960f581e483c707ac0f141e783d6079a0fac1f50d8d010e02186c686d714c436343678a321b1a11ec23d0d8d0d860bc87e2869712944bc43398e761b1a0efc17904b609fa0c8c4a50322077c0ab4131855e013c09880b4866f0b9c42b4331873e13c42c2432f8b56167441988648443142c29782210acd08962dc84ca84430894363408b9686222458882210c8d00de0458036860b08a4475878f023e0b94598861907162b3206bc5a701ad07de0fb8664860716b40bc83368603148c1be417d82fa1b1a0c0c18109ce2312073c3af07661f9c1a788bf01cd0a3e29286c684231d9437286fd12a21ac2095c39f051d0476180837a819b173c31488410f02152422d8457019a21fc3748773023a1b8c35183bf084617c42c8805d030a084402883a50b0208cc10c812b0d8d0c062d384410ca90bf61cf84090fd60bec208849685171e0c2d288790d9a0a2a17dc39f0f790b6650587eb0b0a2cc422c888082db05b436342bd88f22d441d8893c83ff010434d41d794d6056c11181d704460c8c0ff849483af0ca4091887500771914331803b03ad0a76005847485271a5c0208754806f00dc3ec4107889e041a141c5b905062b82148c39f0c46123a147c133092d049605b859505522c5c500896b02490a364b386c6851701c41b0417f82fe1b1a143c2fb03361ec2107c7f30ee5081e10386148417083c0f1820b09b9099e16c86c6827b0ebc09e424390961dca11ac3f70fa9085e00987ed0d6108061008329148e089c3224201824604a432240f38cba03ca0fec2030eed07c607980230c7a198203ac0750e8907b61708742823b1e042a484ed023a20142be413d87ee12c2097c12f027907a603087e083ab134c1d440e581c62c34072416984b216741d783b307621f7c25f84c511460cec1a28007069e13f40cf81691301074e251819f0e3200f20e6c16b01cd071e16d8720837b0f640de83d283871f2435541bd875e103a061c3b3075e030a08bc41b022e11920ddc3af0cfd06e61d783f707a906de311886c831f100c1c4418d85e20a1a0bbc09907a505ce2a28509057a185206ac2ad0066035201fc041007d016e02d864282d3141c271410f8b9216ac3e9810e82cf187c549414f893e099c2d1414d8b2a29320a4c00910f1036603880d8828b032c33840358812013401a410d821a0142045c19b09de022a0a0ca0b1091044e31284c9026a2cc2087c8750f76206c0ac807d08460d2a07dc5a50c3e10fc41240f9840607f419140f38996133c100818c81d713bc44d40e7893e223a06cc5a51099035e217889081ab13d40ea40d3941604d4199408b854e0c0c180880512290216250850881071074210402589ee0092036c23d10c1018e22b842b16610176401854909d600f61a784e2806b01440658143121a039a018c2a504b2018a013c0b3054a09640628031006a009c14c40358b5e16b401f40278062009c04c827c804f043c018802701660a9412c80c504fe0ce406f80e30052101c26c803e80630a943ad8744804f0a943ad80b3009609640008085004e037c0718039080e0a64172827d0d021af2013c04b10110096019840906e1006e210837a8027006c009873880371ce405b82ab102a001c39c80b7055607c439c8027004a0fec018801b055603140cb8315040e072c0bd803f0e89009639c82ab006a22e4012819a806b00c439c80b705560a3c01a40318e7202dc3b782ab053a00960c2886a80370034390401384ca0aac45c83b7032e03aa008c02715b9003e15582630326073457a888c801b071c007803d014602dc008800d02d6004a006c011001e00f4057800d000d003e00882ab004a003c05b88d9022620543d0400f8022003c0c780af00361e8400782ab027203a200dc01102d6003c0c780a3038e004e2da815907c608d2007c0250556)) (q (ReplayFast.packedGroup 6 0x11b44e340478e6e011c3a287410e86094c11787c70e7a24c415b40c793061cda052c2230369004611e84ed002102160ee808480bb188c3a2405b8326002c02087370e7a16ac08380f30e820a3439a80f900ba1ce41f180a5018e0324194832506b207ec02d40f980821cdc0c9873d020e03cc3a0828d0e6a002c2d5827504f61ebc2c58159022a015426584cf06ba0d5c07c81ad0cd20e42079c00b020e064c39e80410e6e17840e285110c122b542f285eb0d561d142e28427024219cc14080f301cd041e0838741168a07163f781bf84a60a72083c00b0f6a049c19481fb03261cf40208737037e1ce429981070f2a071419d810f0e1a22bc11387da838b1d1439c8735069e09c433e80550c7106fe09383290432064c39e80410e6e178418f81c50e6a06fc3a2863310e2142c0e484f303a70d7401086aa8393202c2c241c58b560cec2788a8904aa222c03e8392837f002c093832904321ed417281930e7a0d741ab802107161aac27981bf0e5a286c2bf41bf8a6e132c2a441b78016180a0c9ca9d0326094c3f7419380162a742c685c90fdd05fe1f1873882e7116c3a2415f8c3e09e20abc1d50af5054e1d8840508520f520a1c49f02de205a05cc36d075901ee50585ab0f860d14455849b0a96150c09a88a3076210a416c83a500a2116424983f7079a0d3c387885507ce02e420e807a823b054428441158fa61e4a089c50b10e104362d783b10ba61b12082c2610dd503f62e38a2881eb0d3425387a50b260ed450d83e6819b117402840c18326197a053c5c70b6626ea050c1a109b9022617c85fc80ff0cfc0bf405d80fa10e40dc400380ba0b5436f805d04ce000c0b082c500c721d43864003800610ac31488790e79017602e8629000610ac43c82e106ea090c4ea850b0dbe2aac39e403f807e1cda001c0890432000c08f8329038d017e0ca815680370a5c14c81a10219000e044800305b621fc314807f0ee617542e28597086e090c1cc801b00c6017c24c8b31080a0fdc22583e508d21a4c45b804f0096046c050873f0532092c16f82b481431d1406084e3030a029c05040c18e8a16cc3df40a795621bda050c70b0e4e1bd419b80a6811318a4001874510fe01fc21b87730b8a090c1cc805f0b66160429b80890fba2cc2044c54b025d01fe16d805d80fe017202fc05f00ff18a416d80030e8a21e421b806b838a1cda034c46b0e6d017e02f85170c520b6c1bb824300b9017e02f82db0c520dec293806300bb000c3a2805d09161cda031c6310ee5017e001874505b618a402f837b0f52149c1cc801b0f3a13ec03187370b4e1dcc2e285d505c201a40e3806b0ab604bc2c088b7043207240df8323052e1be2035c0030e8a18a41178527073216cc11b85810a6e17ec17686db0c821c5a034c3f7037203d420c406385b6000c23a874480bf18a41bb851704861cdc314851706ee090c001846b0e890176395803f0eb1010e4618710803716542cd85f08007000c021852709fe018c00d8629022621bc050404380be000c3d486290036010c02e85cf13de044c17d845f110201442c085850a92184445884fa80c7000c3d4405f80360e9442285cf0c52017a02ec01b0b9e18a402e83a5108a017e050845f10a1017602e801b0b9e10440018629008604d43d481130932116c206405d873e18a400d80430f8221f40a9805d049228ac2c0405d8c52006c09a80630006014422f84e10225010e11c89728037173c00d805d08760e64021820708b614dc2a481530995010e00d85cf0c52010a02ec01b0006173c314837b08ae10ac021c49300d6085200dc0030036115c43d86290b9e006c23d89ef0902116c20886550b52010c349840d03fe0d1c36e872500fe09ec0af8161076e1aa2021c5e10036116c31485cf08f627bc32a85a90086208c2c8805d030a117c24085490466160410c805f011203340b082730362094c258830f0d4d017e08286b5127e06c2021c01b08b618a42e7847b13de19542d4804307d6017c3b286410dc9010e314801b08f619542d485cf082227bc240848308ae117c22d80030e6e03043b2837b00d21c4c372854d04a609cc028815f02c2010c358822b1265030600d805f889620d200dc0030b9e18a402f8399074a121405086130ade153432a80510b26045400d40a18b9e185a02fc72100be18a400180a100821a4c0a187a91661028600186290142047439b40a180be013431480030a4e0dec097806280bf000c3d485cf0c52085459840038b9e18a42a28613087e18a42a285170182160422f85cf0bb6014402f88a9111a2204119889f082206dc4f786550b2216a4284861502e60bdc18c80050006074c2ff84fb01fa225c05040c188be145c2e7862908fa0e9432a80510b2211da034c6290b9e219c0348749018212da034c6290b9e219c1de839f041a145c44f858109e213dc3b286b100d2117c1198389095d01a62e788670c3201a41958211092d08361cf86290b9e219c3d4820d02260a44108c72708120a4a106c39f0c52173c433845f08ae0dec29382070b02102444082930e4d030622b845f0c52173c43385e106aa0d3c10687a906f627bc29383990eca19542bd8581046616440608219111a058435884fb07a20aca106c6290b9e219c1aa845f0a2e10fc4f786550b2216a4284861502e6083402883a509ae) (q (ReplayFast.packedGroup 6 0x8ce1198391820e1c82119c73d00421d0c11980770e6e05cc1ff813b1262124a119c3910e8629bc3a084ab0a160f3c1d3873904661cd20fcc2b312ed065e0cb81f8874f09e41d3407780ba01da15dc2bb0e190ede20986de872301743a08a6f0e850bee0b3874283f70c0c17f81fb05260acc0284287850e0bea1a3c23904f60e42027c04f076d008635583f70e7a0ff43908223144a1a4c02d80410e6e10e41a3800300ba1bbc3fa809d03721dac2db80210ea6100c1cf8a75091d0d1e39083f70e7a0ff45128693068e0b844cc878687fb0fdc0a3c721142e051a17dc2b505f50fe61168690864308e419043f78e7a031439083f70d5605741118690866f147c19b84b287ef1aac1f9ca1707b71cf452186de861f087c18743d184aa13ac1a6867b07310c4e1e7803307120c4c0e843cd852604ca1dbc2f702550cde05b8336876b098441083b4863f098418f4245848a13b417a83b681130ebc1fd8088877f140c280879a85af0ff40b987b680cb019416b43b784f2160c33d83a507310ed6137829883f30ad414b4137854a216c1af81a10195006e09b8051056a006a042c83f0cee07e419140578e4203fc39e88710a16150c40f80851486157402b870c87330adc173c0f105d900661a3825b04b2006421183b507320edc1df82e6878f09ec28443bf86520c94113821b0df20b7416643b780320104222873687330d1c16f8019068e108c12c825b07322564166c2cd0e390ed60208737024e10e21ccc01900821cdc3da843885cf010421c873683db285c28981ec80330d1c50b8399068e096c12e825f000e010439b809f0b42165400c8b2504b2093c1d1871d0e0e0b9c19288ed024e0fdc3b543a38a261cf21ccc2e1068d04761718239023a138a1cbc4db07220d3a010c02113150cce124825506650c3617682fd06660a4c12642ed84f2095417e41f780e60bd419940eb889e03aa07fc30d0e85015e12985cb05da2d3419180ff0f8e21a402b81f6861b07b436f830d0e79051e1a386928237051c08d4393871215f4243857e872305cc181438980060e243a1423582e608d21c4c42306df142c2f542bf813216bc359836f07b50ade15f82b700a10e1602e837781e212341bd43758b5a126c362436d80e60bfa078c24104720dea056c37b01e202b21acc4a312c9046e205811b07450a2e0d081e282af000c038828b0a421394103854302ad0d562d3842f0c990d362758450868f016c36f4337875e0fdc0b983ee865f1014049843907a90b1e049865683470b1c13781a2865710a4400431988622002187c26f05f9046e08d830e811f111c18c40298052023c074432189420b8c18184e302e60d3a18fc26f10310c66219837a862f10f41bd43158a6e086413c4313873e22ec27b848f0222045c446890317150c462f98634861f17cc23343098be61562183c5f30aad0c1630d87448607184c3a242ff8c2e1d1217ec6150e890bee30c874485ef117c3a242f58c4e1d12171c54f0e890b662a88744858f0c443a242bf86121d1215bc3070e890ad618a874485670c5c3a2429d88c21d12149c5530e890a4617f8744850f15343a2427b8a8a1d1213cc5490e8909c6303874484df0c3c3a242558c4a1d12125c6050e89090e30e8744848317643a242398bae1d1209ec5bf027908ce2e0855e814b016c052415f82be12620b4c59302d103ee00080fa831b16ac0c6423194160bf2115c10b050d08662e084ca842b13941f9420f80e2083a054c5c3015100b6155802c82571024095421182da0e5a0d3c4f3034d08362738230840f169417a41938b5e064a100c5df0e3d02162ee808483ff101c23c40c382da030a01bc2a7006d077e2d681de8303126c0c0400f89e6003a06ac17901a905061228140805f102401741fb881222f20f2c4e50d290776279866683b312743bc418b8ba2062a05cc49d017107562d388b2812b16b404a41c98b4a211a0dac5ad064106b627a8302833b108c2f54193813e0e120c5c51b08e505de202817682cf000c3a04121865e076208cc9270ac1042e00987d707ba0d3a07dc08707f1022e129808b04e619640b140758ad2067202dc05b0e8601d43a0810b00821cdc222814880eb01d402d878f022901d608c818b05a201d409080410e6e10e4085861f02ce03ec40e837b0a160c120c5c05b0e8504865a2811980b6045208bc4570e89042e08586410e79042e39e822f0215045611787428217064c3a14107910e1cda07cc61f0e8903ce2328117009e079415f40c78b560ddc16340ab89ca12742a184dc808f1cdc06386df0016032405585f3008e03cc07c816107860efc37b873d04de108c2c682b70e8223ac2b48b490dce173207cc22f019103ce02386df11e21bda023c0c90dbe011c117873700821a4c12080130d56230c3a340c9818e1d0a023c0c70e86031c36f804708961cdc46080ab019203cc3a080090232185a079c7370dbe02ac06482810be6031c02380f30f1e23ac1148b43021622bc101846f0ad503ce36f80c7008e1fba064c7370dbe031c0648741045e0f1c47540c98e6e011c3fb80f30cee0bbc06440f3918202ac22580091082062c064c2510016163405585f3045e192c10040ab86261d12023c737008e02ac1df86f708da0b8a055c00b1112010414086930192004c045865101560f8a064c3bf0d56) (ReplayFast.packedGroup 6 0xd7642f800a82d305a4005410f821e002a038c07100150c06180800a834f069c00543558d72002a0c7c18f00150836106800a869b0fb400540bf817e002a0f2c1e5001507760ee800a86930f1400543458692002a10ac215001500ae015800a83b3076400543438bea002a1a0c88b00150236046800a812b0254005433f8c16002a0e4c1c900150cf6274800a86771f1400543378c02002a19ac49b00150c9e3cc800a863f1b0c0054207840e002a18ec32700150c6e3cf800a862b139c00543138d82002a185cb5100150bee272800a85f329f400542ef8f26002a16fc3e7001506d60da800a857f114c00542b58616002a157c66f00150a9e1f4800a85370e1c005428f8fbe002a13fc68f001509de3e7800a819f033c00542678792002a12fc8a30015096e544800a846727ec00541ff872a002a0fac831001507ce3f9800a83df228400541ed8a2a002a0e8c51b0015073e261800a82d705ac005417b82f6002a0b7c16f0015072e278800a837b0cfc0054163806a058a0ddc36b001506de296800a833b12d4005419b8682002a0bcc4bb001505de1a2800a82e312f40054165897e002a0aec4c50015051e260800a827f1274005413d851e002a098c4f300150416290800a820305e400540ff8b5a002a07dc5a5001503b619d800a81d316ac00540e3801613942d5833b10be101c44582bc81a3002c2d581bc8193002c2d583b1020900de0058037054e08aa034c00b013216ac0a98511016a02a424d8069069e06740bb88a305c6047425c84da816b002c04c831a815b002c24d84e504f2020c0ff84db0b42097c12e834f113a001a054c00b0132126c2d584e911420ab40bc83490fc209fa053c00b07f60abc04981390262038c05a8805016206643d940838016126c2d584e504f2031c07884db101a168c1a783b302c901be00585ab0482045c21483b1010501b6005849b09ca031c3f8838480d3002c24d85ab04b6087c406403f8016126c27280c704f209541cc80f109ba136c181804d04920d345bd834f053a02fa01ac4a90015004600682a907f614ac05b80fb0f9a09da005c0350022002c39e87370b6603fc0a3809301521b7c52181b70d56093c12886f705561a642994035877a00fa017c3ab166100a6154813f081200bc01486e5006a1df2008c1ef001601a400880c907e50046008873d14de03fa02bc13d0e0d00562ca814d16aa2972008c6ab05f61d04064800b0e7a08f40f785b3028e10140088015073e13dc01981d1066a0cf4390806d06c6001c04380d100ae0dec2148801029a23f438280ad02660c74248806f0896106c05381f30e1903460a380150e82032408086de80db12bc0ac88c7039d00560088147080a03243a0823d05f607b403685af013205c415682bf02ba1acc1ea801506fa072c1c481f50d6e13b2036c06d00161b7c37b84150e7101b600584050b8e1b7c37b82f3037500460a3840501921d0411e82ab002213dc019806d153e08cc0e84011828e004c1ee82ab019210143a0823d069e03a427687f90336004437f80ed0d060a6c068869c81d30a04062800b0b6603a20a3c1ef0192051a123c6df00b61c820f7c0c9067100fe005803f03db03241bf413d8e3a0be409e844882c31e6c1df81ef04260c1a0aec0990d66091a064c3a301fd008625082e309b9002e0058021067102162cd8756808b1abc00686fa8043002c16980450e79002e390808505c2002c39e802103da1d02010c0850042011c2d384450e7a238400582430be2142c0b0408587ee002a03bc2c90599011632086de801708bc39080770e861c840ae80210e7a204406486930e82002c255823d142e1b7c02285e3010a1cd437b82ab04cd011640d87ee80171a4c50b84ab0e8208f40d486df0016011415a86f706ba07c4155801d0d410ad62f1808580161cca022c38f0352002c40d80450dee1c340f8831e808b291c04282ef008a191a133c407006613dc4308a9f050a08ce421856282bb057435541f996721c820aec1f905c21cf4119815d0e4207e44708021008e169c22289990e82090c2f8835510fd08ce0fc82df03f21cf41f583b683f31aac0fc8742807b16741d7803c83f30f6c39e8a25142d051605b8ab510aa235c0fc82b5028901be02880cb00dd0086010823305aa1b7c39e823300420b1438682530f8e099a119c2330e85058625681610dbd08ce010873d04660b4c54e86de861b22d436d42fd916a1bca16cc23905c60bf215bc3a10f790a0e08b837a846b0adc18642338672008639e802100061d0411782e103db2bc436f40a983da1cf2010c74300421c8439e851300ef016c50b86de80431a4c010873d015201dc36f823315e21d0402e8a9d0e0e004c18a830f07361c32119c0a900ee08cc19b87430466008439e8a6f0e820174141805d047a06a407483a7079e0e041b3837681d307c439a40a98466101401085af055a0264359824707aa03a421a8133091211fc11c82d9060501de03b86df15521cf203bc7430e7a01dc36f872104661014010873d14de1d0414180a902e608d41a3887306a20dda141c405062502a63a0823d069e1ce405483a7079e0e040788342815309440548735050601540424343891a09e427687f10ee108ce11980030e821cf41a1822f04670fdc11943fd85e204621fbc3a30e850f3e13c84ed0b05)))) (q (q (ReplayFast.packedGroup 6 0x1ec086872104da005c3a08143014a1aea03dc05b007e01b4037826d002e043403d80878e82029c14a4017821a00dc19a827905f61c5426d8087069e0c4c00b80e2810f00dc1fd80aa80f701bc136806d00d200fc02d803701d20cd413080c904de087c05a880d0c6e0b6417f846501e602cc3cb406f80da01a4073803e80db1d0c02d803f006e01ec36f816901d20cd413080c9043e168c0b680b906c606ec1bd40698e86016c01f8339058601a4039806d021a02b2036c33505f6031c1734069807e016c03980e9006e1b7c04c809504b20a8458b816f119900fe02d806f007e01a4036808700b600fc04d806900de0b3c37b806d006e23c405881590266073c0bcc199067502c619a833d03de00dc090806d080a23c413a815900fa073c120833b0fca0d3c00380b10381053e1908315004102b63a080a78c1206c2036c2fb00d9026e034806f00b609b405a809b010f1d040a1874280d300fc037805b006e1b7c3a180ad0e8214443d180690e19005e00b8182807f01bc02d803f0e86029c136814f0356021c3a081718a2205f2043c03701d20cd413c82fb018e136c26e80f1069e0fec1d7880d06b207ac1358087129e0f5c14e80bf06f605e4284414f814e09b405a87410c121aac04dc21f01d20cd419e81ef0136073c0b58170816b087c01b80e9066a09e417d84db09ba026c0a783b103f2064c0d1840707ca0c1204dc33509b600dc074812103de1f9404d834e814f00dc36f87430e4202d405480ad040a1cd43a08511124d00fe3a1806f00b60b0c14882cf007e029c3a087c9036322d435341ab806e03b4203835d050a0dba053c741067a00dc0908335014e0d3c26d81cf02b223c417e403f806e0cd413c82fb007e136c09080a7069d01be0378742832703a41d8820103f2033c003406f838a01ba0bec7a30e1905c63f3883a82d306fc3864113822e10a4249409b96422032037c6df0dee1d0c3fe85b90575016e02d806f0136044c3a1414f81d20cd417d80c70429050e30486aa8227039c115810d04da03a4089814f028602ae17d8335018e043401b80e9016e0ebc1f780cf10aa105c05f837b0306067c055414f821a09b401b80e907f6050e438834f0a16020a089c03701da101c1ae82850c5d043601b81210215039e01b80e90dbe1c8405480990d5602541118b3f02b205bc00381b1030a107a04dc743006e016c0748335013621c4285836310aa05b4197409b8b8e00dc2d980e90bce023621182c70a6501ee074809902fa2cfa037c74300b60a4419c806f022600dc136800d00f608aa037c11304da03a401b8011001a0d741a7806f0c121d04041c2ef07520b7a037c3350d6203f429b8ad506aa136a02dc6f70b66016c39082f300de1aac04181ab0dbd020e37b82f30b6621744ce87fc80df00dc05486d10dbd016e2d986f710ba1ca412882c10dbd00de349806f00b61c8416d803680df026c04680370d26020c038833501f201bc3b9810d03e5020e04d80370d260cd416d8083036e07440b840838136023401b807101ce0d740b48243029d00de046809b01d21a4c3a180830dbe016c39080370d56055c1ae850b0d0a1a4c04d808d01061b7c02d837e810703a412c808302861cd40c981d280db0a34036416d87621f9c0ff819f02da0d2c1bd408d81361a4c046807101ce1aac15786df04b6055a157c08d013609a619a810d03e605a2046c0e901361a4c046805b0e4200dc355826902af2e3c39a408d8e861a4c04d80e90dbe285c148887115aa142c3a0835d05de055c046429185a61b7a0e4ca210e8105c61bd83b1021a036400c86dc82d301c4073836b076605a414781c880f70d74074833505f601ec17781710e2a0ea42b14215842a0dea134c35d038f142c43887428137026c3a182e1038d01be03880f90ee607cc037801905b61b7212dc0ed062a0c4c19f81d902b2209c1bd42438486002a0c7c35d031e0cfc0e8837a838f1a4c36f805b038d053e351868d0dc2266c376408d811a04040e9873481371bdc2dc869301d20cd442987950e1a1ce41d7825b043e168c0a782690032001c390809b01ea0a44211844308620bb41bd8741125a02e212dc7950e720ebc2dc88530e1a178407483350e52093c12882af0b461b7c2ef82bf013a2cac1ec413182621d02036c335018e01740368385068e0d3a120c33d066a01b40e784da81df1f9c074824108620c64003840f01de0a74210411b8236096a0e7c33d066a03a419b81cf0a02066c1b8422b898e21c2066ca0b05f6213c24983a5019907e62ef814e83270a8c115414381d20d741898315028606040be87e706d6064c282837082af1a4c0fc80e90a1a08ac355400b82ae002a1bac9b9001503ae075800a86d70dd400540c7818e002a107c20f001502e605c800a851b0a34005407b80f6002a03fc07f0015062e0c5800a81eb2c9400540ab8156002a045c0f5001500d601a808a8217042c00541438286002a105c20b00150d9e252800a81cf039c00541218242002a0c6c18d0015030e061800a86c30d8400542218442002a0bec17d001505d60ba800a86630cc40054363875a002a0d6c1ad0015077e0ef800a84230844005416d82da002a15ec2bd001508ae115800a8303060400541498292002a0a7c14f0015003e007800a839b073400540d581aa002a06cc0d90015) (q (ReplayFast.packedGroup 6 0xa417d89f5015100a650780170502004402287c9007a094c3818710802b01bc00b80150e860c54017806300e604e4154800d00520bd40fb833905b2093403d82b68053018c01480370e82109419c4037801a0044054833880530aa409c805f0a3e018c00886e3067200dc014405f8802051201bc4250dd900563a1806f002a01b43a08ad50671005601b806f141e16cc18a8017055200340088335007a022c09280b7094e0054054807f092900f609c80170552004419a875501fa14dc26d8b2d05ca118c0518b1711b60d9201bc5b300de005c014806f002e004437185c7006e17a42888338806f1d040458ad10dc900be19a82930141008609a83ff0199005e00b803d012e059c16a802f013603e40558021006e0dec07c816700e2045c17f86ab05ca27ca010c0f900f2053c26a802080b703e4038842b022e124c1e68302806f03e405586a9006e0dea010c2e3004205440c5403781f201c407d842b022e17c41818537044100be00b803d012e0b54001807101f60cd40ba8037036e074404d80f900b60b2c0f3805f014e001c0c0837b0856045c17f87a7047e00ba053c07101f628640f9405f82020cd412e805e813700f404b8011002e0b5404d4097802e00f4001809701f202ac05682d1014e1e9c05883ab002e03e4055807101f6004421f85f103a21c841bd8107022e04ec59840b1802e00f404b8011015a03e4055807101f610fc2f881d10e420dec0838117081204ec24940ad85b600f2055c07101f606dc22640a781f201c417f82d90505025e0088017007a000c04b804a8137000c0254097807a12cc162885c807b1d0c01e82c9007a005c04b80410e8205c450b4097807a020e00882d300d5010613c82fb00ba026c1cf82b503ca0e1201ec017007a025c36f8083056202ac05387410d561bdc00887370e4201044f989c70ad20bc439a83f500b20d6a055c4b30dee0c54008833505ae1d8c09d840904a209d44a0873881531abc304875c814f0bec04d4097802201ac041c03d0dbe0ce437b8251038501ee216831680db0c545058369073e08c40f28316807b005c19e806d00f6020c01e80c5012e029c3a1409b8152026a053c0a70b8a0724054c58f066a09e402e830101e1029e04d87410e421bdc11485110e6a23ac11d83fd0f1d026e19a827900ba0e5a04bc6df018a06a43ed82cf0e6a09cc044c163004618f432d403d807a020e00b807b058609143a0833902e21d0a03dc4b30e961b7a036c01700da1b7c02d806f081200cc07584b30dee04bc128827500fa0384051817e80df004407b406d802201ac0e38017067205043a08ad50e85005e00b82e100d301a4008803e80d30b6c00b406384f209541e882b504920e6200bc785002d016e149817880971cdc3a080bb0e4100fe0238720807b00441c8403781fe040419b401780221cda00ac335062a0582008c06d007e01c401b80e900b604340378017002a029c0088437080a0754001820f054e18b43a08721040a001c131819f105200f429b8329023e0c8c2b582e507160a7c059815e802b09a401f4011807e01c402d801700de01b419a80a7002a00441a784410096098c130837b03a20b8c284828b09c5012e01f844100e201bc036833501b207cc1bd826705c61424271814b0342078c2f7830e802f00dc074833507f60ebc40680cf10a9004602d806d002a005c0088741014e043401f803700961c84102832305ca01a4037803701260b44074833501b207cc03d87e702ee05740ac806280f700dc0cf8797007a0a5c17180db04be0f4a025c6dd0d4601ec4f989c704061b9c2a04011807e01bc086806d00e200dc07482a90022274c1b684650222012c11a4015807e111400a407b8dba1b8405e86a2802b016c01b801500d3098c0344015807e016c03780e900da04340538071002a0d3c03d82c503e617c41968037069e2c5c05184630dca085c461871280f701c40f985f101060c4200ac03701d20cd41fd8015101901be038803701d20ec4217882901b201a6132806f000d016e01f803700b601a420280f9041e04ec0894079866a074408e406980b600fc053824300da01a403d8721040a1d045a183290646048c39a838d0ad6080c4e6406f812e03d2034c05b007e029c034834f066a0cf426d82e300de097c19381b706f501be02d803f066a0cf40f78069014e0d3c18d81950fce036426d853700f6090c3a0806d000e01e433682710112142c39082290acd01a601b803f01d21114163405b807e016c0c7800300f601a41a7806f00da1c8410288930ded00e615380e907aa0ae401c80e480df00dc21b8405054e000c0ea80e9066a0cf403781f3066e0c7c2b182f880df0cf401b840501d20de41958007069a06540b5806e80d300dc01f843701d20b1a02dc383007e01c401b80e9066a0fec1d7880d019e07a404d833501d200fc038880d049e016c01b806d038601a204dc03f006e0fec08d807b00e203a4054833d0dbe002c188820701360dec0e884450be1026e074809a814f00fc01b80ed080e0c5419f81d901ae0dea04dc42f058d0226036803f00e203a419a85f115b611041bd82e305b20554284407b85b600fa037c3070412037202dc03707f60ebc067805a80db08bc01f400b8012002a034c6d90db6229404486e480b70cd4294403f80b600fc034806d00de) (ReplayFast.packedGroup 6 0x1b7a013c027005b005421c4027802200543a0828d003e06a40748153005610143e882a711fa0f4c0a68791000e097c0168027014a00440f68015080a03a4061821103b604cc2b985750931009e01082b1004d00b60058021002203a400a84050fa20a9c003814d03721d04146801f035200ac2da86e10dca20d422583e306ae028c1c580e509220ac408f813311ce030a00fc011001600540748153003e000c21b820f0e8206e407c8539005a0864358402d8016004400a843701d2054c20283d304be000c3a0820f01f20f540a681f303aa0a9c0038071005605ac0c8802d061225c40ed81e104521be4191401f803e1aaa014c011001600540748153080a00bc3e882a70f2213f41088006803f007c008801900160d0c39a85b503e1007e3a180110016006400f86df11e205641a18029084624b404487348053002c0088251002a03a40a985b5080a1f4415383d3029a001c12f819102660a241ce8168803f1aac00880150e8203a40a984050262007c0ac816b02f61b7c3f383d507ae108c12f88f110c61c1c01682370a8e0e4a013c011002a101407487d1037200e200fc7410262004400a80e902a6101410580bf04be28ba00ec2ad06c1005600a874305c2002c013801d005608b436f8329024604a400f815b1186204c0c3803a803f005408a401d8022024c00e80270052007c222802f001608a4194812902461cd41c6821d0062191a017c011080e0c2a014c0110016009c00e8015077a08bc37786bb06860d4401a871d00521c1c10b82ab0b7a0ed2014c01916861ebc03a864f0101009e3a0801f088a052436f401f802a1d0a00ec021002a1b740148731088a0524583872e802b005400e80210e42285c11485110bd60ca42388996803b005400e802b001616d413685e1142e26744738a6b0246132c26781fd0312012432489d904ae1ca200ec011002a0264355801b801600443a08345034e0ab43f08366802b002c00a85b5003600ac36f89f31686271c09184cb037e133c2688539031222ba00dc0110016005400d86df02860d0c22a401b802a1b7c22a801101da048408787db0d4d00560088093002a006c010872103ae1b7a00dc00b002a006c2da801d003e252c26584cf07c620d40c38109009100763a0801d004e1ce2014c0210022002c35483430e4500560158029003a004400c800b0b6a1d0400a8735005e07c2018c63b00470064011402f801616d4523823b099601540244029803a1d04013873900361aac005813d026208f41ab838b0eea086200dc0110e82006c39a40278016004400d8351027a03a41d783fb019e0fc418c83d7000e097c13d823903b50076005801101d216ec0468920803303140084017801608a428888eb0646040c1f040118056041c01482e10e8600a40088017004e00a401b82c9013a06d437b81a9005604b438640118d2600dc014809d0056049c1708011005200ac19288e70d7606d403b4011805200ac00c8127006e027400e87b5168a239c19487410436089c16e842300220344355801d033603c401480ff020204c40ee802f06f606741d885a280230044355402f813a007414d814702ee03bc12f401d803a00841c88031051a009c018828d000600a42ae8101026200bc01f82a3007900fe1648056805f00a42ae813110e2142c14d809f036a002c2dd802e807b06d4060809e806f285c01440318d2600a40158031142e2ce43554031801602742dd81b5005f0b2442e402b80421c82014c6930042091a00ec01d0e8100861698020804f1aac0ab869280430b6c36f8743058605a200ec5bd0015006e20380ed0396063200bc403087202741854015839603a40768407012609fc1a082bc8023073407680e906920f640bd87e6801b2cfc01880af051d002e00582e10019002e00d8021003a005c0378015018a0044006807101f600a4005874100d210fc01380f90be2142c3908205065202943c786ad0ace080c081811880531cdc03880fb0dba1a8c3708047044610fc0b380bb01f20b442f886db0a16267417482eb02320ca200dc021003a005c0378015001a01c407d8011062a006c390804704fa102410680f9005e016c0fd83bb05ee20a40658051000e0e840de8372804f002c008804a804308bc006401d85b6003200dc0fb04ca0ea406c831d077207ca006c017001a096407f802900420054152809501222cfc1698a170d5605640b7802b0e62001c0138223083e02bc00d818501be00740d7402b801a03fc00b802101222cfc0ac80150d560314014802b00821d041fc8a17006722d4456402b8022003407f8017004202441698737167e05bc00a8a17012a0a940148259066a1c84013801b084a1d0413c82fb005e136c0288007015e04dc1af829906ca019403380610496160a014c083001900860068011020e0b4c390400d8042005c0378011001a1b7c01f80410e821d0c00a86ab037e1c3430487da80430034008806a802b042c019802a801b005c037800d0272005401082c30672021c377830d0dd9008603982a905da0ccc0424015802a01bc00b86df00521d0c19c822b02720aa41408011066a0bec1618037126200841a784db01a60bec19a84df09b6084c15482490ae21d5c55f859505bd0086154800d016e0ffc010804d0bf100de021804480531d0c36f806f002e003400885c70672))) (q (ReplayFast.packedGroup 4 0xb600881a50015009600c83e10015008e00c8058802b02ec00a4021801a09da009c3c10029003e29d800a80130ab4008400580421cc2001c4250029000600680210e82003c0008005004603ec0018105008e1b740a480290012060c119813f011d002600680210052008c3a08003008e1b740048149001e0014098802500160044016801300461d041ef8002805b003401080230e82000c02386dd0dea0944016402580e20414168808f027e09ec1e3857d046e078a011c00d0022003c0158047004602bc132801f0dbe09f40128011005e0aac03e8197053204ec159892a801f003c03e802f87860052016c0fb0292023c44a820a801f00340148741004600ac023800f004a1b7a007c00d00160044023827d00ba16d400982ab001e20d4225828707c604cc05185868047003401486df0056011c0118025814a1aaa011c00d04fa1d04011801100ba013c012888d07120cc2011c00d001606a413e85b50e6a1bdc265823b004618fc29f40258022002c02e839f08120094247817306a500a6117801f8dbe07143a1401d801a09f200ac737001b0044005801f003a02642da8015080a03a400683ca803b004404c8015080a0072013c00b04460c8c0818225031208ec0d980530091007e0088093005a00ac00f80270aba06a400a8029014a) (q (ReplayFast.packedGroup 3 0x40088007000a003411480ff0202002442c81df059a004e2888024801700340018742800b001c006800100660012003c00b000203fc0088013005e00e40b7802d000d004e015800d003a004c47380270ded004e355800b8e82000407f8031020204c4105800b00360dd403e81f5004205943a18035035a15dc0098237111a0dec22c8036801b285c000c02b000200a4114800d002a005c07c807101f610fc2f8850b06460ca4007c5670ada040c0078022802f0004015800d003e1d0c00c801680230244008400d801a011a01ccb3f002100de0958010806b0354008400b8022069c0054031868a0042017c0950021) (ReplayFast.packedGroup 1 0x82e10e86003400380050452002428883230006003c4734009800e0014006822906520c8c081800b0012004c35d40098206))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2481904 : (runProg 6 (evenMask 217) (s2481904,get4 s2481904 0) p2481904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h14 h28 h33 h44 h52 h58 h64 h94 h123 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u78 := (R u33 (R Z3966 u14 14) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481904 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1148 7),Z2258,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R (R Z462 u2 2) u9 9) u14 14),Z1341,Z2466,Z3866⟩,⟨(R u7 Z710 7),Z1584,(R u101 Z2729 101),Z4044⟩,⟨Z910,(R u101 Z1934 101),Z2909,Z4158⟩⟩,⟨⟨Z161,Z1191,Z2325,Z3294⟩,⟨Z490,Z1421,(R u121 Z2525 121),Z3980⟩,⟨Z764,Z1614,Z2790,(R u33 Z4065 33)⟩,⟨Z961,Z2055,(R u121 Z2944 121),Z961⟩⟩,⟨⟨(R u78 Z288 78),Z1224,Z2372,Z3372⟩,⟨(R Z541 u67 67),(R u94 Z1527 94),Z2590,Z4000⟩,⟨Z801,Z1755,(R (R Z2832 u39 39) u53 53),(R u33 Z4095 33)⟩,⟨Z1004,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u57 Z3013 57),Z1004⟩⟩,⟨⟨(R u71 Z364 71),(R u121 Z1274 121),Z2420,Z3505⟩,⟨Z594,(R u94 (R u78 Z1545 78) 94),(R Z2645 u123 123),Z4022⟩,⟨Z882,(R (R (R (R Z1844 u34 34) u44 44) u52 52) u164 164),Z2863,Z4139⟩,⟨Z1067,(R (R (R Z2193 u41 41) u44 44) u171 171),Z3158,Z1067⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z1165 71),Z2267,Z3247⟩,⟨(R u78 Z472 78),(R (R Z1365 u28 28) u155 155),Z2477,Z3940⟩,⟨(R u7 Z723 7),Z1589,Z2748,Z4049⟩,⟨Z926,(R u101 Z1939 101),(R u57 Z2922 57),Z4164⟩⟩,⟨⟨Z182,Z1197,Z2356,Z3304⟩,⟨Z512,Z1426,Z2541,Z3984⟩,⟨Z778,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2794,Z4072⟩,⟨Z970,(R Z2059 u103 103),(R u121 Z2979 121),Z970⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1228,Z2376,Z3386⟩,⟨Z548,(R u94 (R u78 Z1532 78) 94),Z2594,Z4008⟩,⟨(R u65 Z840 65),(R Z1761 u97 97),Z2837,Z4106⟩,⟨Z1014,Z2148,(R u57 Z3112 57),Z1014⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1280 121),(R Z2434 u103 103),Z3559⟩,⟨Z598,Z1555,Z2677,Z4028⟩,⟨Z892,Z1865,(R (R Z2883 u64 64) u184 184),Z4143⟩,⟨(R Z1075 u69 69),Z2205,(R (R (R Z3183 u30 30) u58 58) u190 190),(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1172 71),(R u101 Z2304 101),Z3257⟩,⟨(R u78 Z478 78),Z1381,Z2483,Z3944⟩,⟨(R u71 Z740 71),Z1594,Z2768,Z4056⟩,⟨Z944,(R (R Z2035 u38 38) u39 39),(R u121 Z2932 121),Z944⟩⟩,⟨⟨Z186,Z1205,(R u78 Z2362 78),(R Z3311 u124 124)⟩,⟨Z523,(R Z1442 u124 124),(R (R (R (R Z2567 u34 34) u52 52) u58 58) u178 178),Z3991⟩,⟨Z790,(R u94 Z1647 94),Z2798,Z4077⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u121 Z2096 121),(R Z2998 u124 124),(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1239 57),Z2401,Z3425⟩,⟨Z574,(R u94 (R u78 Z1536 78) 94),(R (R (R Z2619 u35 35) u52 52) u179 179),Z4012⟩,⟨(R u65 Z849 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2847,Z4110⟩,⟨Z1020,Z2164,(R u121 Z3136 121),Z1020⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z1309 u28 28) u30 30) u154 154),Z2450,Z3694⟩,⟨Z638,Z1559,Z2685,Z4033⟩,⟨Z901,Z1869,Z2889,Z4148⟩,⟨(R (R Z1097 u30 30) u150 150),(R Z2220 u123 123),Z3205,(R (R Z1097 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1182,(R u101 Z2316 101),(R Z3262 u123 123)⟩,⟨Z482,(R Z1390 u123 123),Z2487,Z3953⟩,⟨(R u71 Z748 71),Z1600,Z2783,Z4060⟩,⟨Z950,Z2051,(R u121 Z2940 121),Z950⟩⟩,⟨⟨(R Z190 u67 67),Z1217,(R u78 Z2368 78),Z3328⟩,⟨Z531,(R (R Z1469 u30 30) u157 157),Z2579,Z3995⟩,⟨(R u78 Z796 78),Z1751,Z2811,(R u33 Z4087 33)⟩,⟨Z999,(R u121 Z2109 121),(R u60 (R u57 Z3003 57) 60),Z999⟩⟩,⟨⟨(R u7 Z343 7),(R u121 Z1265 121),Z2412,Z3491⟩,⟨Z581,(R u94 Z1541 94),Z2639,Z4017⟩,⟨Z864,(R (R (R (R Z1840 u34 34) u35 35) u44 44) u164 164),(R Z2857 u103 103),Z4134⟩,⟨Z1050,Z2168,(R u121 Z3143 121),Z1050⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u94 (R u78 Z695 78) 94),Z1566,(R Z2694 u124 124),Z4038⟩,⟨Z905,(R u101 Z1901 101),Z2902,Z4153⟩,⟨(R u7 Z1135 7),Z2251,(R (R Z3232 u64 64) u191 191),(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1149 7),Z2260,Z3240⟩,⟨(R u78 Z467 78),Z1358,Z2468,Z3867⟩,⟨(R u7 Z713 7),Z1585,(R u101 Z2732 101),Z4045⟩,⟨Z911,(R u101 Z1936 101),Z2910,Z4160⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),Z1193,Z2329,Z3298⟩,⟨Z493,Z1422,(R u121 Z2529 121),Z3981⟩,⟨Z768,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2791,Z4067⟩,⟨(R Z964 u67 67),Z2056,(R (R u121 Z2945 121) u123 123),(R Z964 u67 67)⟩⟩,⟨⟨Z289,Z1225,(R u78 Z2373 78),Z3382⟩,⟨(R Z545 u67 67),(R u94 (R u78 Z1529 78) 94),Z2591,Z4001⟩,⟨Z802,Z1756,Z2833,(R u33 Z4099 33)⟩,⟨Z1009,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),(R u57 Z3015 57),Z1009⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1276 121),Z2427,Z3519⟩,⟨Z595,(R u94 (R u78 Z1546 78) 94),(R Z2646 u123 123),Z4025⟩,⟨(R (R Z887 u2 2) u17 17),Z1845,Z2875,Z4140⟩,⟨(R Z1070 u69 69),(R (R (R (R Z2194 u35 35) u41 41) u44 44) u171 171),Z3166,(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1167 71),(R Z2270 u124 124),Z3251⟩,⟨(R u78 Z473 78),(R (R Z1366 u28 28) u155 155),Z2478,Z3941⟩,⟨(R u7 Z725 7),Z1590,Z2753,Z4050⟩,⟨Z935,Z2011,(R u57 Z2925 57),Z4167⟩⟩,⟨⟨Z183,Z1199,Z2358,Z3305⟩,⟨(R (R Z514 u3 3) u9 9),Z1428,(R (R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58) u178 178),(R u33 Z3985 33)⟩,⟨(R Z780 u14 14),(R u94 Z1634 94),Z2795,Z4073⟩,⟨Z971,(R Z2060 u103 103),(R u121 Z2980 121),Z971⟩⟩,⟨⟨(R u71 Z320 71),Z1229,Z2382,Z3388⟩,⟨Z557,(R u94 Z1533 94),(R (R (R (R Z2615 u35 35) u49 49) u52 52) u179 179),Z4009⟩,⟨(R u65 Z843 65),(R Z1763 u97 97),Z2839,Z4107⟩,⟨Z1017,Z2154,(R u57 Z3118 57),Z1017⟩⟩,⟨⟨(R u71 Z369 71),Z1282,Z2435,Z3610⟩,⟨(R u78 Z626 78),Z1556,Z2679,Z4029⟩,⟨Z894,Z1866,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4145⟩,⟨Z1076,Z2214,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1174 71),(R u101 Z2307 101),(R Z3258 u123 123)⟩,⟨(R u78 Z479 78),Z1384,Z2484,(R u33 Z3946 33)⟩,⟨(R u71 Z742 71),Z1595,Z2771,Z4057⟩,⟨Z945,Z2048,(R u121 Z2933 121),Z945⟩⟩,⟨⟨Z187,Z1212,(R u78 Z2365 78),(R Z3313 u124 124)⟩,⟨Z525,(R Z1443 u124 124),Z2568,Z3992⟩,⟨Z791,Z1657,Z2799,Z4078⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u121 Z2100 121),(R u60 (R u57 Z3000 57) 60),(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1242 57),(R (R Z2408 u39 39) u45 45),Z3427⟩,⟨Z576,(R u94 (R u78 Z1538 78) 94),Z2626,Z4013⟩,⟨(R u65 Z851 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2850,Z4112⟩,⟨Z1021,Z2165,(R u121 Z3137 121),Z1021⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3745⟩,⟨(R Z651 u69 69),Z1560,Z2686,Z4034⟩,⟨Z902,Z1870,Z2890,Z4149⟩,⟨(R u94 Z1110 94),(R Z2221 u123 123),Z3211,(R u94 Z1110 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1184,(R u101 Z2317 101),(R Z3263 u123 123)⟩,⟨(R u78 Z484 78),(R Z1391 u123 123),(R u121 Z2516 121),Z3954⟩,⟨(R u71 Z749 71),Z1603,Z2784,Z4061⟩,⟨Z952,Z2052,(R u121 Z2941 121),Z952⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u14 14) u38 38),Z1220,Z2369,Z3353⟩,⟨Z535,(R (R Z1470 u30 30) u157 157),Z2586,Z3997⟩,⟨(R u78 Z797 78),Z1752,Z2813,(R u33 Z4089 33)⟩,⟨Z1000,(R Z2112 u97 97),(R u57 Z3010 57),Z1000⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z1268 121),Z2414,Z3495⟩,⟨Z582,(R u94 (R u78 Z1542 78) 94),(R Z2641 u123 123),Z4018⟩,⟨Z875,(R (R (R (R Z1841 u34 34) u35 35) u52 52) u164 164),(R Z2858 u103 103),Z4135⟩,⟨Z1056,Z2169,(R u121 Z3144 121),Z1056⟩⟩,⟨⟨Z436,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2462,Z3824⟩,⟨(R u94 (R u78 Z698 78) 94),Z1579,(R Z2697 u124 124),Z4041⟩,⟨Z906,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2906,Z4154⟩,⟨(R u7 Z1137 7),Z2253,(R (R Z3233 u64 64) u191 191),(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1161 71),Z2262,Z3241⟩,⟨Z469,(R (R Z1363 u28 28) u155 155),Z2472,Z3868⟩,⟨(R u7 Z714 7),Z1586,(R u101 Z2734 101),Z4046⟩,⟨Z917,(R u101 Z1937 101),Z2911,Z4161⟩⟩,⟨⟨Z179,Z1195,Z2341,Z3299⟩,⟨Z500,Z1423,(R u121 Z2532 121),Z3982⟩,⟨Z775,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2792,Z4070⟩,⟨(R Z966 u67 67),Z2057,(R u121 Z2977 121),(R Z966 u67 67)⟩⟩,⟨⟨(R u78 Z291 78),Z1226,(R u78 Z2374 78),Z3384⟩,⟨Z546,(R u94 Z1530 94),Z2592,Z4002⟩,⟨Z803,Z1758,Z2834,(R u33 Z4101 33)⟩,⟨Z1011,Z2145,Z3105,Z1011⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1277 121),(R Z2430 u103 103),Z3545⟩,⟨Z596,Z1553,Z2674,Z4026⟩,⟨(R (R Z889 u2 2) u17 17),Z1853,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4141⟩,⟨(R Z1072 u69 69),Z2201,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1169 71),(R Z2273 u124 124),Z3252⟩,⟨Z476,Z1373,Z2479,Z3942⟩,⟨(R u71 Z736 71),Z1591,Z2764,(R u33 Z4051 33)⟩,⟨(R (R Z938 u3 3) u17 17),Z2028,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185),(R (R Z938 u3 3) u17 17)⟩⟩,⟨⟨Z184,Z1200,(R u78 Z2359 78),Z3306⟩,⟨Z520,Z1434,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3987⟩,⟨(R u78 Z785 78),(R u94 Z1636 94),Z2796,Z4074⟩,⟨Z973,(R Z2061 u103 103),(R u121 Z2981 121),Z973⟩⟩,⟨⟨(R u71 Z321 71),Z1231,Z2388,Z3390⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u94 (R u78 Z1534 78) 94),(R (R (R Z2616 u49 49) u52 52) u179 179),Z4010⟩,⟨(R u65 Z845 65),Z1799,Z2841,Z4108⟩,⟨Z1018,Z2158,(R (R Z3129 u45 45) u53 53),Z1018⟩⟩,⟨⟨(R u71 Z370 71),Z1288,Z2439,Z3613⟩,⟨(R u78 Z631 78),Z1557,Z2680,Z4030⟩,⟨Z897,Z1867,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4146⟩,⟨Z1080,(R Z2217 u123 123),(R u94 Z3199 94),Z1080⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1175 71),(R u101 Z2310 101),(R Z3259 u123 123)⟩,⟨Z480,Z1388,Z2485,Z3951⟩,⟨(R u71 Z745 71),Z1597,Z2780,Z4058⟩,⟨Z947,Z2049,(R u121 Z2934 121),Z947⟩⟩,⟨⟨(R Z188 u67 67),Z1213,Z2366,(R Z3315 u124 124)⟩,⟨Z526,(R Z1446 u124 124),Z2573,Z3993⟩,⟨Z794,Z1749,Z2803,(R u33 Z4079 33)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u121 Z2102 121),(R u60 (R u57 Z3001 57) 60),(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1248 57),Z2409,Z3469⟩,⟨Z577,(R u94 Z1539 94),Z2630,Z4015⟩,⟨(R u65 Z854 65),Z1818,(R Z2855 u103 103),Z4132⟩,⟨Z1022,Z2166,(R u121 Z3138 121),Z1022⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3754⟩,⟨(R u94 (R u78 Z690 78) 94),Z1562,Z2689,Z4035⟩,⟨Z903,(R u101 Z1891 101),Z2891,Z4151⟩,⟨Z1125,(R Z2222 u123 123),Z3225,Z1125⟩⟩⟩,⟨⟨⟨Z141,Z1186,(R u101 Z2320 101),Z3292⟩,⟨(R u78 Z485 78),(R Z1392 u123 123),(R u121 Z2519 121),Z3956⟩,⟨(R u71 Z751 71),Z1604,Z2786,Z4063⟩,⟨Z954,Z2053,(R u121 Z2942 121),Z954⟩⟩,⟨⟨(R u78 Z284 78),Z1221,(R u78 Z2370 78),Z3357⟩,⟨Z538,(R u94 Z1475 94),Z2588,Z3998⟩,⟨(R u78 Z799 78),Z1753,Z2824,(R u33 Z4091 33)⟩,⟨Z1002,Z2117,(R u57 Z3011 57),Z1002⟩⟩,⟨⟨(R u71 Z361 71),(R u121 Z1270 121),Z2415,Z3501⟩,⟨Z586,(R u94 (R u78 Z1543 78) 94),(R Z2642 u123 123),Z4019⟩,⟨Z877,(R (R (R (R (R Z1842 u34 34) u35 35) u44 44) u52 52) u164 164),Z2859,Z4136⟩,⟨Z1058,Z2170,(R u121 Z3149 121),Z1058⟩⟩,⟨⟨Z440,(R u94 Z1331 94),Z2463,Z3825⟩,⟨(R u78 Z700 78),Z1580,(R Z2698 u124 124),Z4042⟩,⟨Z908,(R u101 Z1932 101),Z2907,Z4156⟩,⟨(R u7 Z1139 7),Z2254,(R (R Z3234 u64 64) u191 191),(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1163 71),Z2264,Z3245⟩,⟨Z470,(R (R Z1364 u28 28) u155 155),Z2475,Z3872⟩,⟨(R u7 Z722 7),Z1588,(R u101 Z2742 101),Z4048⟩,⟨Z924,(R u101 Z1938 101),(R u57 Z2919 57),Z4163⟩⟩,⟨⟨Z181,Z1196,(R (R (R Z2351 u14 14) u38 38) u45 45),Z3300⟩,⟨Z503,Z1425,(R Z2537 u97 97),Z3983⟩,⟨Z777,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2793,Z4071⟩,⟨(R Z969 u67 67),(R Z2058 u103 103),(R u121 Z2978 121),(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z314 7),Z1227,(R u78 Z2375 78),Z3385⟩,⟨Z547,(R u94 Z1531 94),Z2593,(R u33 Z4003 33)⟩,⟨Z804,(R Z1760 u97 97),Z2836,Z4105⟩,⟨Z1012,Z2147,(R u57 Z3106 57),Z1012⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z1279 121),(R Z2432 u103 103),Z3548⟩,⟨Z597,Z1554,Z2676,Z4027⟩,⟨Z891,Z1861,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4142⟩,⟨(R Z1073 u69 69),Z2203,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1171 71),(R Z2274 u124 124),Z3253⟩,⟨(R u78 Z477 78),Z1378,Z2482,Z3943⟩,⟨(R u71 Z739 71),Z1592,Z2766,Z4053⟩,⟨(R (R Z943 u3 3) u17 17),Z2029,(R u121 Z2931 121),(R (R Z943 u3 3) u17 17)⟩⟩,⟨⟨Z185,Z1202,Z2361,Z3310⟩,⟨Z522,Z1437,(R (R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58) u178 178),Z3990⟩,⟨(R u78 Z788 78),Z1641,Z2797,Z4075⟩,⟨(R (R Z991 u28 28) u148 148),(R u121 Z2093 121),(R u121 Z2982 121),(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),Z1235,Z2389,Z3415⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u94 Z1535 94),(R (R (R (R Z2618 u35 35) u49 49) u52 52) u179 179),Z4011⟩,⟨(R u65 Z847 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2843,Z4109⟩,⟨Z1019,Z2161,(R u121 Z3132 121),Z1019⟩⟩,⟨⟨Z386,Z1296,Z2444,Z3689⟩,⟨(R u78 Z632 78),Z1558,Z2683,Z4032⟩,⟨Z899,Z1868,Z2888,Z4147⟩,⟨Z1089,(R Z2219 u123 123),(R u94 Z3200 94),Z1089⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1177,(R u101 Z2313 101),(R Z3260 u123 123)⟩,⟨Z481,(R Z1389 u123 123),Z2486,Z3952⟩,⟨(R u71 Z746 71),Z1598,Z2781,Z4059⟩,⟨Z948,Z2050,(R u121 Z2939 121),Z948⟩⟩,⟨⟨(R Z189 u67 67),Z1215,Z2367,(R Z3316 u124 124)⟩,⟨Z529,Z1447,Z2578,Z3994⟩,⟨(R u78 Z795 78),Z1750,Z2806,(R u33 Z4085 33)⟩,⟨Z997,(R u121 Z2106 121),(R u60 (R u57 Z3002 57) 60),Z997⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1256 u9 9) u17 17),Z2411,Z3472⟩,⟨Z579,(R u94 (R u78 Z1540 78) 94),Z2636,Z4016⟩,⟨Z859,(R (R (R (R (R Z1839 u34 34) u35 35) u44 44) u52 52) u164 164),(R Z2856 u103 103),Z4133⟩,⟨(R (R (R Z1049 u5 5) u17 17) u53 53),Z2167,(R u121 Z3142 121),(R (R (R Z1049 u5 5) u17 17) u53 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u94 (R u78 Z694 78) 94),Z1563,Z2692,(R u33 Z4036 33)⟩,⟨Z904,(R u101 Z1892 101),Z2900,Z4152⟩,⟨(R u7 Z1132 7),Z2250,Z3231,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨Z160,Z1187,(R u101 Z2322 101),Z3293⟩,⟨Z486,(R Z1393 u123 123),(R u121 Z2523 121),Z3958⟩,⟨Z758,Z1606,Z2788,Z4064⟩,⟨Z958,Z2054,(R u121 Z2943 121),Z958⟩⟩,⟨⟨(R u78 Z287 78),Z1223,(R u78 Z2371 78),Z3359⟩,⟨(R Z540 u67 67),Z1499,Z2589,Z3999⟩,⟨(R u78 Z800 78),Z1754,(R (R Z2830 u39 39) u53 53),(R u33 Z4093 33)⟩,⟨Z1003,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),(R u57 Z3012 57),Z1003⟩⟩,⟨⟨(R u71 Z363 71),(R u121 Z1271 121),Z2418,Z3503⟩,⟨Z593,(R u94 Z1544 94),(R Z2644 u123 123),(R u33 Z4020 33)⟩,⟨Z879,(R (R (R (R Z1843 u35 35) u44 44) u52 52) u164 164),Z2862,Z4138⟩,⟨Z1062,(R (R (R (R Z2191 u35 35) u41 41) u44 44) u171 171),(R u121 Z3150 121),Z1062⟩⟩,⟨⟨Z456,Z1338,Z2465,Z3854⟩,⟨(R u7 Z707 7),Z1583,(R Z2699 u124 124),Z4043⟩,⟨Z909,(R u101 Z1933 101),Z2908,Z4157⟩,⟨(R u7 Z1146 7),Z2256,(R (R Z3235 u64 64) u191 191),(R u7 Z1146 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2481904 ok2481904)
