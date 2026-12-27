import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2446896 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13422420040) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959857203) (lf 139103322218715) (lf 3522821)) (node (lf 5435957257) (lf 139650460467374) (lf 1062977070778040516) (lf 3490133)) (node (lf 1253401) (lf 1053962173398220994) (lf 130307900350637) (lf 1597575)) (node (lf 99517413499043) (lf 103367511432038939215151174) (lf 8523800679) (lf 125355869110316))) (node (node (node (lf 9463472261) (lf 15301640271) (lf 9463472261) (lf 9463472261)) (lf 1482805) (lf 8265136760400524181660) (lf 3293463)) (node (lf 10403111059) (lf 97926090784102505085681668) (lf 8781695141208057757862) (lf 3228003)) (node (lf 10404368998033204142098) (lf 778319) (lf 62129856929895) (lf 17046683655)) (node (lf 10847144907794593103878) (lf 5973401673) (lf 8523833451) (lf 126455917625396))) (node (node (node (lf 1368199) (lf 139652204838996) (lf 1368199) (lf 1368199)) (lf 12282290327) (lf 12986944728738600517712) (lf 3391797)) (node (lf 46731190509573) (lf 127008023060679) (lf 132506789404873) (lf 3359091)) (node (lf 990878240020267148) (lf 8265082710607389065360) (lf 132507192107241) (lf 126454038577176)) (node (lf 1400875) (lf 123709622509721) (lf 139105067180253) (lf 139650191573046))) (node (node (node (lf 9887797121270329483268) (lf 131956831289446) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 68723570860085) (lf 15369789603) (lf 3227973)) (node (lf 6641530511650192507012) (lf 8560262138234951729288) (lf 9224444023324234498218) (lf 3441021)) (node (lf 15235063971) (lf 12544200349672429731908) (lf 2056439) (lf 125354795368476)) (node (lf 90673421238059478307651620) (lf 14832853203) (lf 1024097) (lf 1695939)))) (node (node (node (node (lf 1597573) (lf 123158724870216) (lf 1597573) (lf 1597573)) (lf 3691405331) (lf 139103053766813) (lf 3211529)) (node (lf 1187977) (lf 811075) (lf 1062975421309026468) (lf 3490135)) (node (lf 10330573028832560988168) (lf 14027432133) (lf 132507057823917) (lf 14228185172)) (node (lf 15369347237) (lf 8191327264458147414166) (lf 7986667575) (lf 139649520484396))) (node (node (node (lf 10000375941) (lf 16107044943) (lf 10000375941) (lf 10000375941)) (lf 11363464594523139899412) (lf 9298167940976408625308) (lf 3522841)) (node (lf 1220629) (lf 125908377215173) (lf 1908841) (lf 3457381)) (node (lf 102265051635858) (lf 1827023) (lf 140203907735787) (lf 98966247473176)) (node (lf 12282355879) (lf 6510288981) (lf 8255135803) (lf 102266795671606))) (node (node (node (lf 40133852274697) (lf 131955757547606) (lf 40133852274697) (lf 40133852274697)) (lf 3825655833) (lf 15101305049) (lf 3522869)) (node (lf 99516071190675) (lf 1646665) (lf 16175145189) (lf 3252619)) (node (lf 1843357) (lf 5704933395) (lf 132507124990160) (lf 94568469331996)) (node (lf 58827831877675) (lf 119311307448473) (lf 139105000063196) (lf 12482895930))) (node (node (node (lf 918820095555379332) (lf 139654083887216) (lf 918820095555379332) (lf 918820095555379332)) (lf 33538661785629) (lf 8634112179769926238370) (lf 3457353)) (node (lf 30238247673875) (lf 745551) (lf 68726792478765) (lf 3277185)) (node (lf 1351717) (lf 119311307530437) (lf 2056419) (lf 139648446742556)) (node (lf 1062944631225090188) (lf 9224371956933029675162) (lf 3195139) (lf 15033172035)))) (node (node (node (node (lf 1597587) (lf 138551887888456) (lf 1597587) (lf 1597587)) (lf 12550840499) (lf 139103322218701) (lf 3211535)) (node (lf 1543675923) (lf 1859779) (lf 61029942616103) (lf 3211615)) (node (lf 10268893321) (lf 14832738501) (lf 139104127590605) (lf 15301640199)) (node (lf 99517413499013) (lf 9076798001593970114710) (lf 16577781975) (lf 13087703092))) (node (node (node (lf 13221798021) (lf 17046683727) (lf 13221798021) (lf 13221798021)) (lf 12148162708) (lf 123710025195735) (lf 3522845)) (node (lf 46731190509587) (lf 125907840311429) (lf 7584161895) (lf 3408231)) (node (lf 51131384569883) (lf 53331750363153) (lf 140203773485287) (lf 13087473688)) (node (lf 11208532105) (lf 5973385241) (lf 16980598971) (lf 13893025846))) (node (node (node (lf 13490004101) (lf 126458870415456) (lf 13490004101) (lf 13490004101)) (lf 11585104750433446281258) (lf 6913040483) (lf 3506487)) (node (lf 117110136283283) (lf 99135754527523827993837576) (lf 7449976939) (lf 3449251)) (node (lf 123155772539024) (lf 14698586323) (lf 974931) (lf 10469531676)) (node (lf 1053937981860438178) (lf 1008925627771322520) (lf 1148555360443678942) (lf 123157785346106))) (node (node (lf 647215) (lf 11658900734477227884572) (lf 55531981545509) (lf 3260747)) (node (lf 84023517438318590189256710) (lf 1679555) (lf 68727060930605) (lf 10470088732)) (node (lf 29140078338053) (lf 121510330671253) (lf 1859763) (lf 11543273516)) (node (lf 11745452199) (lf 68725718605853) (lf 3293443) (lf 15435874371)))) (node (node (node (node (lf 2483200005) (lf 14362001487) (lf 2483200005) (lf 2483200005)) (lf 12282388627) (lf 121510330736797) (lf 3358995)) (node (lf 10134659219) (lf 55530236715013) (lf 108203214755541699262988326) (lf 3318163)) (node (lf 1269787) (lf 14832738445) (lf 8855504637150434525356) (lf 16107044871)) (node (lf 1368103) (lf 5973401685) (lf 1693418338057388088) (lf 116560312827956))) (node (node (node (lf 319495) (lf 125358553464916) (lf 319495) (lf 319495)) (lf 1499191) (lf 1008928926708973774) (lf 3211559)) (node (lf 46731190542357) (lf 8412670172895966150788) (lf 7584161865) (lf 3441003)) (node (lf 10478164998020038557708) (lf 132505178579089) (lf 9372022478413690945710) (lf 116558433779736)) (node (lf 127554490237064) (lf 123709622509781) (lf 16846119099) (lf 125356540198966))) (node (node (node (lf 7379382255801213173892) (lf 126459138850916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11585104749883086422042) (lf 6913024035) (lf 3244349)) (node (lf 99516339626117) (lf 119311039013063) (lf 16040960235) (lf 3187075)) (node (lf 87650737709102135901454371) (lf 14698569875) (lf 811091) (lf 13892812828)) (node (lf 24741897609229) (lf 6376087579) (lf 1040497) (lf 138550948364346))) (node (node (lf 1695919) (lf 1499311) (lf 13134568226422340206628) (lf 3375445)) (node (lf 118209782161559) (lf 1925327) (lf 132507057873125) (lf 12080701492)) (node (lf 10773132750418740527108) (lf 990909030104334484) (lf 1040503) (lf 13892943916)) (node (lf 16040452263) (lf 68725718556701) (lf 3416479) (lf 16912449603))))) (node (node (node (node (node (lf 1106053) (lf 13893173320) (lf 1106053) (lf 1106053)) (lf 3557187619) (lf 123709890977949) (lf 3547567)) (node (lf 9731940489) (lf 565315) (lf 1062977070778040484) (lf 3539285)) (node (lf 13745439023113) (lf 1679437) (lf 139104127639725) (lf 13422878792)) (node (lf 125906229436579) (lf 103367511405016791359471638) (lf 8523800631) (lf 126455380754476))) (node (node (node (lf 10000343173) (lf 15302516836) (lf 10000343173) (lf 10000343173)) (lf 11363464596172608782372) (lf 9298167940976811344028) (lf 3375385)) (node (lf 12013723795) (lf 97926681079912863791333380) (lf 9076843046387410583718) (lf 3375461)) (node (lf 120407060603027) (lf 909391) (lf 61030076833839) (lf 17046757502)) (node (lf 11745419427) (lf 48934106505241) (lf 8523833435) (lf 131953475846196))) (node (node (node (lf 1630343) (lf 123159664394326) (lf 1630343) (lf 1630343)) (lf 1107986125593821334) (lf 123710025212113) (lf 3424565)) (node (lf 46732801187861) (lf 7896134315035445444742) (lf 16175145191) (lf 3391859)) (node (lf 2080595991) (lf 1728595) (lf 1085498367919587536) (lf 131951596797976)) (node (lf 32438747504683) (lf 119311441666201) (lf 139105000063196) (lf 12482797626))) (node (node (node (lf 95118293082253) (lf 138553901154406) (lf 95118293082253) (lf 95118293082253)) (lf 33539064438813) (lf 15772475619) (lf 3211591)) (node (lf 7822122132367603810436) (lf 8560262142083443769480) (lf 1941613) (lf 3539325)) (node (lf 11476983971) (lf 12544200349672429731860) (lf 2023651) (lf 126454307012636)) (node (lf 90673421238059478307602444) (lf 16846135515) (lf 925793) (lf 14227767363)))) (node (node (node (node (lf 1204359) (lf 125357748158536) (lf 1204359) (lf 1204359)) (lf 3959840803) (lf 123709890928845) (lf 3227913)) (node (lf 14026940553) (lf 1614019) (lf 1062977070777794724) (lf 3539287)) (node (lf 10330573028832560971784) (lf 14832771277) (lf 139104396091597) (lf 14362402902)) (node (lf 12148056197) (lf 9076798002144061571222) (lf 17114783975) (lf 100067638165556))) (node (node (node (lf 13221601413) (lf 16107823216) (lf 13221601413) (lf 13221601413)) (lf 11363464596172608667668) (lf 1826911) (lf 3244315)) (node (lf 15944596496403) (lf 117111478853765) (lf 62129454243941) (lf 3506533)) (node (lf 119857237680274) (lf 1958095) (lf 140203907735783) (lf 100065759117336)) (node (lf 15503581351) (lf 53332287332377) (lf 17114833147) (lf 13087719478))) (node (node (node (lf 9740205138888510980100) (lf 138552827412566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3825639449) (lf 15101305041) (lf 3359031)) (node (lf 117108257235091) (lf 48933166964805) (lf 15638241481) (lf 3375481)) (node (lf 1253521) (lf 5839151123) (lf 132507124957392) (lf 98966515908636)) (node (lf 96218878664867) (lf 123709622395033) (lf 16980476124) (lf 13893058618))) (node (node (node (lf 918828891648401540) (lf 139654889193596) (lf 918828891648401540) (lf 918828891648401540)) (lf 68723570810925) (lf 1876069) (lf 3490121)) (node (lf 30238650343447) (lf 876623) (lf 68727060930661) (lf 10200743943)) (node (lf 29140078338083) (lf 117112149942421) (lf 2056403) (lf 98967589650476)) (node (lf 129753983303820) (lf 1810525) (lf 3227907) (lf 15033983072)))) (node (node (node (node (lf 1597603) (lf 139651399532616) (lf 1597603) (lf 1597603)) (lf 12148170915) (lf 123709890863261) (lf 3244303)) (node (lf 1812111379) (lf 1613893) (lf 56631493189671) (lf 3244383)) (node (lf 10268876937) (lf 15906480325) (lf 139104127590573) (lf 15301927012)) (node (lf 125906229502117) (lf 1777753) (lf 16577781943) (lf 109963242962996))) (node (node (node (lf 1105927) (lf 17047347326) (lf 1105927) (lf 1105927)) (lf 99517749035156) (lf 140202833862875) (lf 3359011)) (node (lf 46732801122323) (lf 125908377182341) (lf 7047274569) (lf 3457383)) (node (lf 51131384569877) (lf 132505178579145) (lf 140203773452463) (lf 109961363914776)) (node (lf 15637733541) (lf 6510288969) (lf 17114816747) (lf 116560447045686))) (node (node (node (lf 10268844169) (lf 131956428636256) (lf 10268844169) (lf 10268844169)) (lf 11585104750433446281242) (lf 7181475939) (lf 3522871)) (node (lf 99516071190661) (lf 99135754527527676485877768) (lf 7449960547) (lf 3473785)) (node (lf 1335331) (lf 14295916691) (lf 974899) (lf 13087506460)) (node (lf 1053944579064430763) (lf 1794139) (lf 1040509) (lf 125356808634426))) (node (node (lf 9961593105864873607174) (lf 1532087) (lf 59930430971973) (lf 3342667)) (node (lf 84023517546408279781031942) (lf 1794253) (lf 68726792429613) (lf 11543085063)) (node (lf 55528894341157) (lf 990910679573217476) (lf 1728691) (lf 13087637548)) (node (lf 1433771) (lf 53332555767837) (lf 3318163) (lf 15436636262)))) (node (node (node (node (lf 4630683653) (lf 14362992726) (lf 4630683653) (lf 4630683653)) (lf 12550824099) (lf 139103053717661) (lf 3490067)) (node (lf 10403094675) (lf 55531042086981) (lf 131407143526567) (lf 3408225)) (node (lf 32437673631771) (lf 15906480269) (lf 9298240007368015970476) (lf 16107233392)) (node (lf 30239724199971) (lf 48934106603545) (lf 2056315) (lf 117659824472116))) (node (node (node (lf 581639) (lf 126458065109076) (lf 581639) (lf 581639)) (lf 11437512781245968695334) (lf 1144037465621479630) (lf 3309863)) (node (lf 29138736029701) (lf 1630279) (lf 132506789404901) (lf 3211631)) (node (lf 121506572230805) (lf 132506252353737) (lf 1974385) (lf 117657945423896)) (node (lf 127554490237064) (lf 119311441764553) (lf 2072701) (lf 126456051843126))) (node (node (node (lf 24740957921293) (lf 131956697071716) (lf 24740957921293) (lf 24740957921293)) (lf 1126002723126591642) (lf 106993846205060452603936802) (lf 3547567)) (node (lf 117108525670533) (lf 114912455598217) (lf 15906726115) (lf 3219847)) (node (lf 11208532131) (lf 1744981) (lf 811059) (lf 116558702215196)) (node (lf 59926403964965) (lf 6107586587) (lf 1040481) (lf 139650460008506))) (node (node (lf 113261375783046) (lf 2089143) (lf 13134550210374361710628) (lf 3391829)) (node (lf 118209782145171) (lf 1794243) (lf 139104396091627) (lf 12214919222)) (node (lf 11611185315) (lf 990910679573102740) (lf 974951) (lf 116559775957036)) (node (lf 1958063) (lf 68725718491165) (lf 3449251) (lf 16913031292))))) (node (node (node (node (node (lf 1204357) (lf 116561655005256) (lf 1204357) (lf 1204357)) (lf 3557187603) (lf 139103053766869) (lf 3383707)) (node (lf 1187981) (lf 581699) (lf 8707908163813707907236) (lf 3359063)) (node (lf 10330573028832560988180) (lf 6241755205) (lf 139104396091621) (lf 1105999)) (node (lf 12148121765) (lf 103367511432038939215052822) (lf 7986798679) (lf 131952938975276))) (node (node (node (lf 11074084997) (lf 15435874383) (lf 11074084997) (lf 11074084997)) (lf 11363464596172608782356) (lf 9298167940976811278492) (lf 3408153)) (node (lf 12013756563) (lf 117111747322053) (lf 9076870068535266164902) (lf 3391845)) (node (lf 120409073885339) (lf 1712335) (lf 110620845065368920025317422) (lf 85772107743256)) (node (lf 12282290339) (lf 5973401625) (lf 8523833403) (lf 138550545711156))) (node (node (node (lf 1122313) (lf 125358687682646) (lf 1122313) (lf 1122313)) (lf 31339772813337) (lf 15101321437) (lf 3473717)) (node (lf 46732801122309) (lf 8486430125394151096454) (lf 15638257865) (lf 3473779)) (node (lf 1286297) (lf 5839167571) (lf 132507124990184) (lf 138548666662936)) (node (lf 58827026571307) (lf 123709622493385) (lf 16980590828) (lf 13087752250))) (node (node (node (lf 112711552868493) (lf 139653412798566) (lf 112711552868493) (lf 112711552868493)) (lf 68723570860077) (lf 15504007331) (lf 3342663)) (node (lf 1237015) (lf 8560262142083443753096) (lf 62129722712165) (lf 3359103)) (node (lf 12013854883) (lf 12544182333624451366932) (lf 2023635) (lf 131951865233436)) (node (lf 95119165653132) (lf 14832853147) (lf 1729451534465237088) (lf 14228676692)))) (node (node (node (node (lf 1335431) (lf 126457259802696) (lf 1335431) (lf 1335431)) (lf 3959840787) (lf 139103322218709) (lf 3244301)) (node (lf 1712273) (lf 1630403) (lf 1892455) (lf 3359067)) (node (lf 10268893333) (lf 15906513101) (lf 139104396091565) (lf 15033171975)) (node (lf 15369412773) (lf 9076770979996205891734) (lf 17114783959) (lf 102266661453876))) (node (node (node (lf 11074183301) (lf 16912449615) (lf 11074183301) (lf 11074183301)) (lf 99517816152213) (lf 105784551419033653416149022) (lf 3277083)) (node (lf 29138736029715) (lf 125907571875973) (lf 7047274597) (lf 3539301)) (node (lf 1286173) (lf 1712209) (lf 132507192058031) (lf 102264782405656)) (node (lf 15503646887) (lf 5973385289) (lf 16980599019) (lf 109963377180726))) (node (node (node (lf 9731907717) (lf 139652339056726) (lf 9731907717) (lf 9731907717)) (lf 1531963) (lf 1013431976714764496) (lf 3408183)) (node (lf 99516339626131) (lf 57729259970569) (lf 16175145161) (lf 3408249)) (node (lf 1843353) (lf 102157552558725185994768402) (lf 132506990739664) (lf 100066027552796)) (node (lf 129204361715875) (lf 1008925627905638552) (lf 2089087) (lf 116560715481146))) (node (node (lf 647185) (lf 68723570810909) (lf 57731139264581) (lf 3195211)) (node (lf 47832447000599) (lf 12175328519692063703106) (lf 62129722662989) (lf 10201653272)) (node (lf 55528357404707) (lf 121510599237781) (lf 2056371) (lf 100067101294636)) (node (lf 129753983254668) (lf 53332555817045) (lf 3252619) (lf 15301640259)))) (node (node (node (node (lf 873787397950718084) (lf 14227767375) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148170899) (lf 139103322218653) (lf 3260687)) (node (lf 1812127763) (lf 55530505183301) (lf 108203214782563847118798918) (lf 3277151)) (node (lf 119307280490633) (lf 13758931085) (lf 130307497500845) (lf 15435874311)) (node (lf 125906229436549) (lf 53332287348821) (lf 16577650871) (lf 12080242740))) (node (node (node (lf 73735) (lf 117661971955796) (lf 73735) (lf 73735)) (lf 99517749035156) (lf 140202833862871) (lf 3522851)) (node (lf 15944596496389) (lf 7822338331541218279556) (lf 7584161893) (lf 3539303)) (node (lf 10478164998020038606868) (lf 114912724066449) (lf 8855513644349823500462) (lf 10201194520)) (node (lf 11141415048) (lf 6510288921) (lf 17114816731) (lf 117659958689846))) (node (node (node (lf 13490069641) (lf 138553498501216) (lf 13490069641) (lf 13490069641)) (lf 11585104750433446215706) (lf 6778806307) (lf 3359035)) (node (lf 117108257235077) (lf 99135754527527676485861384) (lf 7181459499) (lf 3506553)) (node (lf 2617548835) (lf 14698602707) (lf 1007699) (lf 109961632350236)) (node (lf 1053944579064422562) (lf 6376104027) (lf 8523849841) (lf 126456320278586))) (node (node (lf 1433745) (lf 1532079) (lf 59930162274341) (lf 3195219)) (node (lf 100615582834835) (lf 1925325) (lf 59930162339885) (lf 11543830572)) (node (lf 55528357404677) (lf 990910679573217428) (lf 1126035161941164210) (lf 109962706092076)) (node (lf 16040452267) (lf 68725718556749) (lf 3326211) (lf 16107044931)))) (node (node (node (node (lf 4630814725) (lf 15033172047) (lf 4630814725) (lf 4630814725)) (lf 12550824083) (lf 139103053652125) (lf 3178773)) (node (lf 12013707411) (lf 46734412128261) (lf 9076870068535266394310) (lf 3490145)) (node (lf 32437539397651) (lf 663631) (lf 9298226494919463764140) (lf 16912449543)) (node (lf 56628540137507) (lf 6510288983) (lf 8523849851) (lf 123157382692916))) (node (node (node (lf 1122439) (lf 131955623329876) (lf 1122439) (lf 1122439)) (lf 11437512781245968695318) (lf 1144036915530088654) (lf 3457325)) (node (lf 46730922074117) (lf 56630687899719) (lf 128108608659657) (lf 3285391)) (node (lf 10537312397) (lf 132505178546321) (lf 7584194665) (lf 123155503644696)) (node (lf 15570616456) (lf 119311441764505) (lf 8389615677) (lf 131953610063926))) (node (node (node (lf 24740957888517) (lf 138553766936676) (lf 24740957888517) (lf 24740957888517)) (lf 33539064504365) (lf 15504023779) (lf 3178821)) (node (lf 117110136348821) (lf 119311039013001) (lf 16846266603) (lf 3391869)) (node (lf 11476967587) (lf 51132995625029) (lf 679987) (lf 117658213859356)) (node (lf 59927477723173) (lf 104576584825608357357961242) (lf 8523751521) (lf 13423370312))) (node (node (lf 1187857) (lf 2089135) (lf 13134568226422339960868) (lf 3424597)) (node (lf 819738705199775878) (lf 1925315) (lf 132507057873069) (lf 12482723847)) (node (lf 12148056227) (lf 1761367) (lf 974935) (lf 117659287601196)) (node (lf 1466419) (lf 105181121531399715726917660) (lf 3482023) (lf 17046683715))))) (node (node (node (node (node (lf 1335429) (lf 117661166649416) (lf 1335429) (lf 1335429)) (lf 3959873587) (lf 121510733455517) (lf 3178761)) (node (lf 14026940557) (lf 680003) (lf 1044961022799544484) (lf 3473751)) (node (lf 84628054252196339615170568) (lf 7315497029) (lf 132507057823949) (lf 1695879)) (node (lf 11611185285) (lf 9076798002144061571270) (lf 7986798647) (lf 138550008840236))) (node (node (node (lf 13221568645) (lf 15436734566) (lf 13221568645) (lf 13221568645)) (lf 11363446580124630417428) (lf 9298154428528259072156) (lf 3490073)) (node (lf 7748434236364146507923) (lf 125907840344261) (lf 9076870067985174806694) (lf 3424613)) (node (lf 120409073868947) (lf 1695943) (lf 132507192090855) (lf 94568200896536)) (node (lf 15503515811) (lf 53332287332425) (lf 8255266875) (lf 139650057355316))) (node (node (node (lf 40133852209157) (lf 126458199326806) (lf 40133852209157) (lf 40133852209157)) (lf 3825655861) (lf 123709890961617) (lf 3506485)) (node (lf 83418980732527781374738436) (lf 8486466157489704943750) (lf 132506789388489) (lf 3539315)) (node (lf 1286289) (lf 6107603027) (lf 1085498367919587536) (lf 139648178307096)) (node (lf 32438613270563) (lf 123709622493337) (lf 16980590812) (lf 109963645616186))) (node (node (node (lf 112711552966797) (lf 138554572243056) (lf 112711552966797) (lf 112711552966797)) (lf 68723570860061) (lf 15772442787) (lf 3408201)) (node (lf 17044108140563) (lf 647245) (lf 59930565189677) (lf 3383707)) (node (lf 8338730055520019054755) (lf 12544200349672429617172) (lf 2023603) (lf 138548935098396)) (node (lf 129753983303844) (lf 14967070931) (lf 3162371) (lf 14362894422)))) (node (node (node (node (lf 1335443) (lf 131954818023496) (lf 1335443) (lf 1335443)) (lf 12282405043) (lf 123709890928797) (lf 3162383)) (node (lf 1204243) (lf 1728707) (lf 57731273482311) (lf 3277149)) (node (lf 119307280507029) (lf 14027432077) (lf 132507057627309) (lf 15033491552)) (node (lf 15369281669) (lf 9076798002144061472918) (lf 17114783927) (lf 12080144436))) (node (node (node (lf 13221666949) (lf 16913129596) (lf 13221666949) (lf 13221666949)) (lf 12148162724) (lf 105785658223678075989245982) (lf 3490077)) (node (lf 46730922074131) (lf 125908377247941) (lf 57731273498697) (lf 3359079)) (node (lf 51129237069845) (lf 62128917192777) (lf 140203907735727) (lf 10201096216)) (node (lf 8486322024707295297670) (lf 48933972287513) (lf 16980599003) (lf 12214460470))) (node (node (node (lf 10268778629) (lf 125359358771296) (lf 10268778629) (lf 10268778629)) (lf 11584825526706189451290) (lf 1859683) (lf 3473719)) (node (lf 117108525670547) (lf 99135754527527676485877828) (lf 1925227) (lf 3424633)) (node (lf 1843345) (lf 14430150867) (lf 974947) (lf 102265050841116)) (node (lf 837765199746654370) (lf 1008925627905540248) (lf 14093884496544902529118) (lf 117660227125306))) (node (node (lf 647199) (lf 68723570745373) (lf 57731139264549) (lf 3244363)) (node (lf 47832447049751) (lf 1695949) (lf 62129722662957) (lf 10469212167)) (node (lf 55528894275619) (lf 119311307415701) (lf 1859795) (lf 102266124582956)) (node (lf 3154468903) (lf 51133398294557) (lf 3285391) (lf 15302418532)))) (node (node (node (node (lf 4630585349) (lf 14228774996) (lf 4630585349) (lf 4630585349)) (lf 12282388643) (lf 139103053717709) (lf 3326223)) (node (lf 82814444134824463330082835) (lf 55531042054213) (lf 108203214782563847118798886) (lf 3293535)) (node (lf 972861642219094152) (lf 15906611405) (lf 139104127393965) (lf 15436144742)) (node (lf 8412526040113556504708) (lf 48934106603593) (lf 860249) (lf 13893009460))) (node (node (node (lf 188423) (lf 123159530176596) (lf 188423) (lf 188423)) (lf 12148048020) (lf 140202699612375) (lf 3309861)) (node (lf 29139004497941) (lf 8412634141899923931268) (lf 7047258185) (lf 3359083)) (node (lf 85837127663780156267462668) (lf 132506252353741) (lf 9372026984762365821102) (lf 13892780056)) (node (lf 15570616484) (lf 5973286937) (lf 16846250171) (lf 123157516910646))) (node (node (node (lf 13490135177) (lf 139653010145376) (lf 13490135177) (lf 13490135177)) (lf 94905178115550791936065562) (lf 7181492323) (lf 3391803)) (node (lf 117110136316053) (lf 114912455614661) (lf 109412288176133265261609002) (lf 3539321)) (node (lf 2886000675) (lf 14430134419) (lf 1007667) (lf 10469629980)) (node (lf 1417261) (lf 6241869851) (lf 8523849825) (lf 131953878499386))) (node (node (lf 1695889) (lf 2089147) (lf 13134568226422340206660) (lf 3342675)) (node (lf 118207768879251) (lf 1794255) (lf 68726792233005) (lf 12080021511)) (node (lf 55528894275589) (lf 972894631594852500) (lf 2023543) (lf 11543371820)) (node (lf 1433767) (lf 51132995575837) (lf 3350935) (lf 16107724912)))) (node (node (node (node (lf 78582687194285503361908741) (lf 15034081376) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6863008549520194945170) (lf 9298167940976811344076) (lf 3162391)) (node (lf 14161191059) (lf 55531042021381) (lf 9076870068535266394278) (lf 3514795)) (node (lf 50031738724379) (lf 647239) (lf 1957999) (lf 16912539772)) (node (lf 56628540203047) (lf 53332287348761) (lf 8389615675) (lf 125356405981236))) (node (node (node (lf 1237127) (lf 138552693194836) (lf 1237127) (lf 1237127)) (lf 93696104703966975552176150) (lf 1843297) (lf 3375413)) (node (lf 46732801155093) (lf 98530627489893313900199942) (lf 15638257893) (lf 3482023)) (node (lf 14832345237) (lf 132506252353681) (lf 7584161841) (lf 125354526933016)) (node (lf 15570600072) (lf 123709622509769) (lf 14020088513050138345532) (lf 138550679928886))) (node (node (node (lf 42334217805837) (lf 139653278580836) (lf 42334217805837) (lf 42334217805837)) (lf 33539064504349) (lf 15772459235) (lf 3195205)) (node (lf 117110136283269) (lf 8560262142083443769540) (lf 15906726059) (lf 3416479)) (node (lf 12013838499) (lf 46734814781461) (lf 13651140118577370775602) (lf 123155772080156)) (node (lf 59926403915789) (lf 14967087323) (lf 1024113) (lf 1597519))) (node (node (lf 1140957193) (lf 17114259631) (lf 130307766132901) (lf 3473749)) (node (lf 963853893275631750) (lf 1925339) (lf 139104127639781) (lf 12483354682)) (node (lf 15369281699) (lf 52232641470487) (lf 974903) (lf 123156845821996)) (node (lf 3691421747) (lf 123709890978005) (lf 3514795) (lf 17047249022))))))
set_option maxRecDepth 524288 in
private def p2446896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15fc12389b9876616621b5c36b056926de4af85c5062225824dac887044526ce05f822a93631b9c34249af84d6088a4d3c31709be0c0230ec09b07ca04aa063c001018e179c36c861c9313117415484bd090d261e0c782b3090d258e37887530eb2261c25489630ebe26243aa84b90eca12cc3b184b70ec211744d3833713561da42e987670a0a15142938895060226b62d785c2935714ac2c5887d093a174421a82c2935310d42e849a7930e26243aa84b30ec612dc3b084b90eca12a44d0854d0ed214144d2c5d30ecd2686295854a9313261c4b1875f09521d643a989890eca12d425887610ec626842ef85d90ece1da42d581cf112a171a0e7c5ab08ba14c427f849f09c2120c0d381ab04ee06240e74989930e258c3af833b09521d64378854b0a9a26943b184ad0ec214143b385d313121da24d2c7590de2268e29688c09343162c4ce499f89f6150a4cec5d90ed1266e29384630939266621985d0932b13e44c9c45f0901258e2f189630ec9262e06a837692c7258c4c585ab1325263e44e898e9317261c4c589938bb61da24c5c98b0a561d8c2568761131b14142e2498b89521d64378827d00f615142a58505067a1d8425b8754930f261c2bf874d0af209ec3b449878eb21d4c2cc8393130e1da42ed85d90ba61d7c3b28767132626343aa814d0e4a0ec41d2875b0eba10341a7843106e6262c1528994932f13342a6498d876e26324cac5ad0601264e1c989930eb61034226814d06761c941db875493270ec44c6498f854a0dca4c3c599130e1d741ce875f074a26360a68724931710342e184fb1315261e1c987590ea61bc44c3875f0752178c2f083b3076a1d6c3b287670eaa1c941a785ab131a10dc4c784fb0a5209f42a48991867a01ea4c7c89d060225341b9498d8b560d3c2c687590ea60e2c2e880f70a5209dc094889d07d2170c4c5c50b0601261e2c687590de210d44c387650bbe1d9c2d585d103f623024c3c7590ea61bc44c3887d0ba2262629788c0930f0e4c19b844d029a102c39283b10eb52616228847893070b1c26282c292bf172c2e384fb0a16257a269c2c1128e15bc25144d189a2134c23b42d185a202041674981817e0ebc112855d06c925fe2d2825092fb2294111497b83f206f24bcc6e10cfb1b4433e49778b0608f24bac2a9090125ce160839092e31184241496f8cda0bb2317c5ff0c5d25b62ed87da92d709d403d49698b56171a4b3c0cd04612596118822f019a21ea4b1c5e10ecd25862d6895f8b5e0c024aec5ab11d5256e13e807a82b706f40ad81be92b306941214957831206fa4aac45d0901254e28685ca92a31414241494f89c60fac2e1494d86260c442e1494b8a0a25262d585c2928f0b042c8838c928b1b4c4518936928717643a34941830a06fa49fc2a9090d24f60d28217048524ee46c8226927307fc1238226926f1144256847a926b0054499c28b051a0b82498c8a508f50c6e0f281e7063601a2497c6a90d7e19fa496c1a9037918c630186309257178441f463d8d7e18f2444c8890d4924a636f86a4924f17843d2490d87522434488492582fa08ba491c26f04c61f62490c213045d247e28685c48c430d441ba45f38be6188215cc2e305c20c2415c491d8b8a172c2d6889c91ef15bc23088f706ed246e1cc834506c9246628489178676153248ac58d0715244e13683f90b7d24461f983a906cd243e10a80c90461243647e8598921723f41b34909830a06d2483c6cd0b31241628985c49207062426581b8822f0f24065811692030a9c24448ff86ca23f644b86cc91f706143c048f9842208ba3f2c7e5002923de06580148d4f1b4435347c58f8a1bfc00a48f5831a08da479c14d109d238e2b688e291e316342e8461f8db2187a477c3110b9523b62b884868c47041432586e70c45184603982ed0c221b6c33640ff81fe090a1b4c56f06d2121a475c41b0b8d23a62d585c48d3b1a7c34e48e7869e0e32472c21501a208c2329c6030ca51b9637386e491c708bc11880d110f51b3e36886ce91c3117425f849e8143028407e48df869e0e2a46ec41308060c0246dc3a5100d2366301864891af0d3c1c348d58c82234e36f862491a322ec323488d84f62232467c6c10abd183e039804b0c1e1b6430348cd81ba08d230bc06303d917de03985f70c2d232e13588c982e6088a463c163035d23160a3807a918706640db48c1829e01ea45fc6490b32180c36b488d80f6014c44648bd8bf61b8245dc5ff0d0122e61008224916f07b40f5815d03a91b7636f86dc916b063411948b391621b2a357c6e70d5d22c6373864a915f13240df808b0a9922b60b084689157000403985e90db61842454c001114f17b42f548a58c8a228e35f86a891430d541c8489f83fe089244ec405082e0c0244dc0e504792266185854c912f1b7c33d48958802104418048938536224600082ed0bd61b24337488f815208ca446c1bd037e056c0d745fb8bf6190a445c33f0a9517d600085f70be9222636f86cc910f1b34442c6df0c81220e2f08810910306140f6487f830a08ba43ec5b30b6a0c0243dc17d0316005243cc4c3035a06f217ec2fd002921de204841d060121d643a839d0766201a43ac84307422022439c39d076a1cea438c2a906e521be43788590962216a437c4b5095a2182436c22f04620324069817d0029) (q (ReplayFast.packedGroup 6 0x1f6c10085ad0ffe20cc4b089c7044a19042fc86250216011436685990bc615ec2bf886910ca21e43e046058b5620cc3ff8067108225842fec51112390ef62d588330b5a1ffc0338841113a25842d887db0e4615ac338881310f61e9c4e389d7029a215c1de885f055e0de435480a901aa032c3e080150c0a26ea1dec5ab0ffe20cc4b08067108217f43c48671102616b444e814d10ae0ecc4eb85b10fb621ec3d389c7040205cc4e683bc8d5315ac1b9886d06f117f628b891c877b15ac11186450bfa1aa4352854f0afa11ec4268293077a0dca43dc5ab106616b43ff8067108222744b0856b01ae0de4189891c8ce316ac0338841079219c2302c2010b3615b42b486cb0d9a18142fc86550c820894114824702d21f040d289df02cd21b639187ff01aa032c00a856d0ac2043c4ac46a5936a16622f5c5e310d10cd6459859880cf16ac2f5881300ce1c8c3ff856d10da27a43a3822f10be05a40c28789066a1f041d882490afe1a9425484cd098a166443489f310c91a962d585b100ce15b4117833513d2217c3ff872312ca05a411880a90bd6204c436874707621f04124887b106625844f685690ac206f402280550502042c0a881fb0c4a26fc24f854b0bf2138c432886f0d4921ee0fb8280866b019c2b685ab04621ffc391822f10f602642f58813106625842d6856104f2090c0d681b30a7201ec19a89f093e71b3427785f90d4b1a944c249f18a96053c4f7c8690bc6215a4f6c30d0616172a4f5c57d068a166447e836293d315b44f3c18d045d278e25d84828bd716ac3ff883312c217ac42f851100ce15a42e58311031a12222f5c4b70bd521de43b85f90d9a16642a7855108f624bc1b245eb875a0a5c03385ab0ffe20cc4b083030e461ff439088310b5a279c4f1816910f627a436685f90d4a17ac23e876909c627624f4c3ad0ada15842cc89d10afe15f443287c1109a06b44be49e78b5615b43ff872300ce25943b483ad052e0b241ad883312c20c0c3fe8721106215ac2b0886d046208bc3a3816910f609242f580990f8217e412182790d6206640d68865058a15ec2288499057a21341c688c107a117b62bf87c08bd71a9433d887708f60304058855908a6115400083610bd60fbc2f689e58cde0bb24f1c06713c315b411749df838209424eec3eb0b9521de33d86a510ed234e469867a9393114423b495f818624061f983a690ef11ec2ac8364874f0e9c2ffc29706cd03d6149836680cf16ac3d387ff106625842d887db0b5a15a44e680f510ee17fc4af86cd0bf219044ee89c902d2019c480885e9393080411380bf1391019e0b4817300cd27762d885ab0fb608043ff883312c216b44ee495f8b561ffc419895f10d227342d887db040225842d689c70b96138c288851710be1e2425a8173044619142fe86a908f2153c2cc85e3076204424edc57b10c917fe2d58813075a1ffc2d6883301ea21dc3d389cd0b621f6c10089610bfe257c43484b90b321b342fc864113b627762888517138e217c464878893b716ac07a87ff106616b44ecc8770b95272e25f848292fb03ec12145ff8b56153c40987ff0b5a20cc43b89cd12be21a425c85cb0b6216ac3ed82010ffe20cc4b085ad09c6144428b89c710be1e2414b817312fa11da07ac5ab0f4e27342d887db04021ffc41989610ad21da412f80c3044a190432385f90bfe1b3434089cb10ca03d440983ad13ae16642a8836505260a5c42f8511097e12024ebc5ab0ffe20cc4b08569095212dc25c885f10d2144424089d58612153207ac5ab01ea213426282c10b561ffc41989610b5a15a42b084a3093a07e429b89d38a160ccc2a649cb8b561e9c2d887db0ed2097c0618201139a089432085f90d9a1ffc41989610ad215ec4e8881313a61d1c1d88599095212c4256886910be142c4e549d38b561e9c07a884d139a16c43ed876904be030c10082250c8217e436689d11026191c2ff86810ffe20cc4b083c300ae053442b85e3122221a41498333099a0b924e8c57b075a273e2598598939b16ac4198723048e092c3e0874704f2052c03d49cb854e120207ac5ab01ea030c05f8769139305143a340f58b5616b42d887db0ffe20cc4b089c7073215f410080f50a16144428b886910be1e2425a8173045219042fc86cd0b32178c125811190ae05343a340f58b5603d4088885e81eb16ac2d887db040216b43ff883312c2271c4e4824b0e8e091c3e0834507321c8c2b480f505260d9434085ff0c8e08a40b48483099221a42f1814d10ad04462d585b10fb608042d687ff106625844e389c904961d1c12387c1068a0e642be859b0ada15844e583650cf21a0430285ff0d82191c2af822908a205a443281ad048604440da49cb8b5616c43ed82010b5a1ffc4198961138e27241258747052e204c0a688570bc621a4199899681eb15b42b48561091212040bf81b3031e090c07a801493930d141cc857d0b3615a4112863f0c82191c30285f90bfe1b0436686810abe166448d846d09520a4c240885e938f20cc3ff825f04ba1da43c48877131f145c2e546718b561ffc41989610b5a15ac4c7406780ce1e222f7c2ed0bde19c2033c06703d927162b582a507760dca4e1c1f102c60752313c69f0c4d22562b4845f112a170a4e0c2ad090d26fe2e585c50b5a22524dec45d0b220b0425e84a29377) (ReplayFast.packedGroup 6 0x288613682610e9d286e2dd835b084e287450d8a1f8e0627f44094a1d84ee21a250dc3eb04ee28661d681ff048e15fc3b4826d018613dc112885f0c82191c28486df0d3e1b34340859913a20d9c254844710c92846264854c888f0a4c2234a0f833206f220fc46f13e20d6c2f085df0ba61edc42988570afe091c507873d017e09dc3e88261083e1aa2507c5bb1419280e295854493e30eb41d488089343164447046bd8a12062424545658a3e15121c7c07505010e261c48565071d109e17782f7084d185635e86148bdb15e42f648dd87520ec439e47b58afa15fc3da46c19406283a2dec24704961caa237c5e10ba611bc3e086fb0f6227f43db448589822682237c5d30bc2044423787890dea1de44fe877e88df174c2f0846f090a1c3c40f88570b7a1a1619e895a8b7b16ec1ad84230bc2174c42b84cd103e1c3c2a5852f1189121624285d30d8216f442f86850ba60fac2018769029a13dc1d887468d0b1ffc34245bd8b761b042de88dd13f92466096842691bb0ec41ad8a0d0dd916f624285bd0e26208c4fe45bd867616f41f584f70d8227f438088dd0de11b06266887c8d0b0cec50845bd8a5213f42a444f784da030c0ff82470afe089432086430c8e1b7c368869f0d9a1b84340859906c60d9c2aa84730b7d11be24285df0bc20fac2dd885310b6246427b846f1092112c4f844f78bbe178442980c302921d92237c34503fe091c2bf89eb06c619e434086e70d3e1b043238227044a11bc2de855e890b174c2ef85e1090a214c22585bb0bbe17842e9848510a624640ff824707d627c4424834509ee0f2c3a180bf06c619e4325c6e70c9617e227bc5bb06b617842e984850bbe27c4424891907d613dc1a282470afe02fc07689eb06c612a433c867b0dce1b7c34286250706041c15d804505c527c62ef85e110a607fc12383eb029a05243a18765017e27c4136822492330d6c1d884f7941a1d0a242c509098e153443e8919067a1c3c4ad885686bf15641af847a888f062422e84848223111c27b8110942f0d141b14a158a3e152a509c027090d04462f085d3022128462668a0f8a96153418b84d9060128360a2814d0845282e2ef85d310d1282625884b91019276e2bc89da940f09e403d49ab8a56162c25d845d093e274c020828d064e268419b89aa940b15ac2e84a0385160a3416f427f84fe01ea500c5df0f7927fe4d886ca89ef13dc223814d0dda1cdc4fec27d118127e626489f389f2226622f848289ef178427b487d86560c942a54807868a0e0a337c1ab0a66127a27bc44709ee1cf2330c4c7090113de2dd835b028a108a214c5df10a5108e21482f30845111e1d880bf0496111c1f5826b09d217842ef8853083e089435481ff0fa213c613987b6883f0fac2e98857103e1c3c3f5835b0b76190432186470dbe1b4434f86cd0dc21a042cc8363095215541a285bf1086138c2c6841f13ea0c2c43e85d104fa14ac03d8851067a2744404441f886e226420f44e98aa615444e44447849602fc1d8826b07d613c432086430c8e1b7c368869f0c4a1b34370868106ce0d8c1a185510aaa0d141a385990b7e177c2e984a909c613cc27b84e90cc221a422384430a99111e1d883eb017e191c34f868106c60d14426824b0c821b7c36685510b3212a41a183670c4a19bc40984b3059a2194083859101ca1534223838a8cdf0cec4f846618952092c05f83b1050627cc403882910b62124176858d0cde1b2433089f90546203c00b83bf020e27ee072838a93f312a414984b312aa21824f8c24b0c821b7c36683b1017e191c34f868106c615442cc84a9077e27c2403c4a9100e15342c6832506760cdc223838b070e00fc14682c510fa14ac2e84807895221143f3870b103627d419d82c3100e12cc42389f788ba274a4fac4a90a9927ce22184350a9a2122278c26b07d6089435485530aae15740ff85fd06c6138c278867b0dbe1b342cc84a913e61f5c13987bc93e7112c2a649f1817e190432386df0d3e189434088e306ce011414982e493db117422f853893bf063c24146d980aa06f2114c20104c208a22f3c6d90bce00024ecc6c90cc1275e02b81bc8c171b2430548fd91fa0d824e9c58b0a5612724d3c56b051e171c2e283e1134d273628585c2936b167c2df85df09c626d2089c0890046044c02c49c9844a23441b149c7863201a24dfc37906f60d3c1e746738ce60bb24dac54d10d125e61d580bf11ab042c46a822492cb07fc11f4961816e097c1124959880a0fa248ec2330ae60dda471c24b017e042a45cc05705c122ae2aa8362913b07fc4d7487b81d603a4455486d83fe089a354c261117119c614b89c88c53089c302c55d06c517f62df897906c517e60768589047903fe0d280fe877b16ac41987ff00ce21044b083bd0bfa217a1dec5ab00ce210441987ff123a16ac2d685b10fb61ffc41989610c0a1e9c4e382010bf2215c1de874700ce210444e856b0a16145c18988690f120dcc0b983930772213425a824b0afa1a92302c5ab0c09180e30186288bf316ac2fc87a70c0b1ffc03388410e46238a2fcc5ab077a1d1c41985ad0ffe019c42089610c0a0a94189881313ae17e405b89d90ed118162d5860510be20cc2d687ff00ce210444e89610ad60de405485f9095212d425b886913a6204a2fcc5ab077a1d1c12583b50b62))) (q (ReplayFast.packedGroup 6 0x29163c285050f01290e2d685af0d7d290610089b492af1cdc2d685af12ad0ff618283fc947f083c11849d98a26216a347c9d9054518e614782910ae90c161b1830506c90ff62f7868f07f90f762f4863887ab0d1c08f83ef07aa0f7251ec3d5085928ee28985c887ab0d1c1ea836294731394229847887db0d1c1f683628cc30a9c3304a37854e12f42404a358b5a13fc2e446f580121bd212bc11d04ad17de4288a35108d17c61f7836281cf02fc10081c7038607244f28673115217dc1a4811d01ce17c251ac34514492236004888c94670cdc2a64a319252199a517c6ad08f528b628884ff0d7f1e5c35f4a2b81ca041a514c7b10026002400886c2944f10ec1c34a25875602e41f98362944706544e04a21841e08ba29bc49d094607e429b4a1f852e11ea50cc6470c4e0412456c451093105860b085748c0300244564459838e11643004097869203a404b4a0d8ef21e14285896f801225ba4f6c0110d4127ae1a48362936f1e5c2e585c709f6142c2d786bf8026004400486be91b71f2c46d49b5817e08924c2c213030208ba4c1c2130d8d236e4c188da92cf08544b349838b8e172c2d685af0a2e00224b7c01100261a624acc169045d255e00980110d89236e2e385cb0b5a16bc28b88ad802600443e2488d8026004435946f580261bd233ac6510cea0e0a43dc48709060c4c15a45838b0608ea3ffc58b0a6212723fdc33f0a991fde36283a50d711fce36483b50d891fbe4398843074a1cf23f5c1ff0e120894442864c8fcf16e41f447e58e8e0edc40947e18fc2236c39947e187420edc39d47df8fba1cf41db88088fbb0ed41d987328f570e241c5859105891e4622f85748437087410d82fa8ee7080c10288a88ea70c5c18983788e63114c27b470983fe08f2383c1ff04751286250856309491c0609382fa8deb004437346f184fa22320e7c4bf039d005638d80148d931c3c36446c78e3e1b1a362c6ed0d891b0e37d86c28d7f1be435f46e78e121f9235cc70b0d711ade38b86b68d671bc435946a18e261a8234fc7230d3d1a6637a86988d2f1c0c34b46df8b5e25621b5c02f06d51b6e193895686031c1c18046898e0a1a22146c04305191a3602088ac858f0c9c16342c3864e0b0a162c32705890afe383868c850b0c7c14282be86031c04180401380260c02004c009060100460088300802b1fdc00a46c98fd60052363c7fb00291b1639880148d871eac00a46bf8f22005235cc7e700291ade3f980148d671d4c00a46a18fde005234fc7ff00291a663b980148d2f1f7400a468d8fc20052344c7df00290bee17d8014851b0a3400a428f851e0052178c2f100290a2e145801485230a4400a40018d32000233bc6990d2d116e364845a8c271b6c309465f8db625ba2f4c6db0bd1196e36d865e82b3196c0ac401f8cb6007a30dc6df0c35195e36f86568be31a7c2f846758d3e1a22335c69f0cd519a635f86b28c6b1afc33446198dce18621eec6e707b918063738600812f1b9c04b455f8d8a157a319c6c70abd186e361855e89af1ae426b46198d6e135a22dc6a108b50f7634683dc869b19dc1a646138cea0d320acc63502b118063198158812f186404b45f18c36025a039c61300e5007e300801e800317c400046c190fa1b0201bc03710f5073e2c581ce85db0c8c1764933873227aa47bc28b136d183e14888f6857324cc15c4035806a183a471c3b111c52256148889489a7164426946d9899a1b62337c58b0cdd25661a8895886d70a2c1b54977895a26124abc28d1305233e1038976918f13244ab41a1807206821a6c2870699116e144845a85470a0c151442f864210ba216c32108590a8614182a0809700d402542bf80760afa079c03701e503c601b80f091730cac4f642b585160ad202cc03d00b10d06192834081fb00fc07e48ad83e2231a29ac32b0a6906be02081ae88770ca421d42b785160ada29bc32b0a6d187614888ac88d30a44234443d865210f221cc32908710b1e14682c685870a341614539865614e2162c28d0589044e01e8112827704ec30e40a1807e0282453c59105821272368c2c11171185630a80728bd317a400046bb809a06d233dc6d3114611f2336c2530c7e195637386548c931b842df46438ad2127a315c55b08f1149621a833b077e113227bc6e7119d108e0908001114e18aa176c2ed0a4a19b436d86ba8223044427b8a0d084519062cc86058dae1b3432d86df0c9219ec274c6050449109e18b831903d5108e2dd835b084e108c1f58273144209cc13d85d314161c8c3a387db140e0ec405f824b067e13a435486410c861b7c36886cd0dc2166425489b4941b16ec1ad8a0c89ef052408885e108df174c13d8856888f0c2c18b8548883f1424245411182220fac237841f088e1db43ba824703fe0eb450c874904da030c27b85d30bbe08943c087890f0a19044d586df14461e0a50dc4b70b3128660a4841e8d03174c3c44447883e11bc1ad85bb0bbe174c0a48427088e1bec4fe87c0888f0fac2bf824703fe286c5108a190fae203c3b2859f075a030c27b822510b6190432186470dbe1b4434f86cd0dc21a044e885990b7e0d9c43084a909c6111a50cca1b0b760d6c2138a1f144207fc12383eb075a286451286f1018613dc11287130c8226ac36f8a230e2d28962dd835b084e27f2511c6cd13a1) (q (ReplayFast.packedGroup 6 0x23b4119433186620b5206cc2970cf903363b080d901992c8e13e88c49643242437c467d8b7e1b8433e86a714dd2c7e0be818b051d2c5e4c382b3162e117c20c840700112c761bb837506220ada58dc03f0082090a58cc1b7004a06f258bc98701b615bc1bc4b15835a090a589cb130f4a09743c34b1384c209943b54b07960e06f402a8a069623063c0df4b0d82fa062c34f492584262492536c0d9161d033635080cd0ec11b0e4b38b0d04261b0c5368b0f831608da586c74d12ce08bc118817d14d925460c68950961706bc36c4b0986ea0dcc068828a960f00f402081bc895711442558478960b0cac19485d09607136429c4b0180ae06fa57fc055037d2be630a862d0c2204842d3825291ef141447b85c50ad2122210bc21705192bd606180b70e7125f610c897c95c311740c7817f051a128a446c85f102621044af87a68eb31d644464adb8bc62b5e2ec885695a708042cf866d135d12962c884c505821292568c07905012b0628988e894ab16d42c68a54940b0c9c194832b0b1a28141c84a9783062482450c26304a51ae617d86b9051a00fc2c688a08f9f004c3e74a8b86b2026c1f44a7b83fe15fc35247cf80220024180821f0c711bfe06189328dfb0d942ac847689cb11d4272834706c9156e2a9855b15f2166232ec7cb0dfe1bf43e885e30bb61f5c3ed865d07660ed43e3872d099a1a14378465d8f9e1f6437e87d10bb6178c3eb87db152e29ec3ea857b095a1974266859915161f340618b0102e62b843b7850d15b52a5e1238ad095171f3c3ec86fd0fa2178c54587d68cbb29ec3ea84ad0dfa1f442ed87db0f9e1f643e38ac10dae1b3446c889712be1f3432e8ad103fe091c3e787d9044608940b980c30ede2a5c3e64ac9811606f2560c9bb15a129ee37e87d10bc61f5c2ed87db0f9e1f643e586ff09861a1450187c704f6143425b87a90ede297e2bf824703fe09a457a49a3833206d2498c45314bd236e0d686d9140d1f3e37e85e10fa11f0e1238a7a8dfb1bf41258ad28dfb1bf43e189a30faa11445698ad715fe1bf43e1859907260ec41d287cd0f9e103432e834f11b62b2449849a395fe16643e586ff13461f5c2ec89fd0fb5268e3e586ff098623040a6852d0e5a2bac1db87c68f871f2c37f87c28dfb2b5c3e586ff0dfa1f0e25484b7095a12d43e387d50fae268c57546fd8dae23640a6872d016e1bf41d887cd081a197446d8ac904551bf63668897016e2c040b9816f02ee1dbc54b87cd11b61f2c37e87c30f920fac208840106c60d9c3008349068e0a6c5604b018d9a24a444b86d711b208ac113865d0ab615743e6847906c6138c4ee4aff8afe15e43d4827b0fb52bf62718af895f70a5c1d688768cbb09a454b876e8543179c32e82a095f3222423c4931881a0dd41b980a9052624c41154ad795ae1f6223dc2230ab611ea57bc16f11512bd60b986a495e712ec4aa4af1852e246a577c1ed03ca13f40ea4aed8a4e118c4534aeb8676152a4c8c99109092ba62ec8ae7877a171a342c68509092b6e56d854c95cb176c1de4ae195c22b8c3ec85d30fb614a42a54ae389f62a82570c33b0fa2176c2f087db0fb22b7e2d58add89f6171256dc7cb0666180456cc5af0b8915962668564954b0f7c55285d093ef12ec4fb4ad78ba61f6c2f087d10f961bfc4fe4ad592ee22242cc4ad3829a1cb2568c27b0f5129ee0ff82228d17161c07683a3057a1a2c1c1855d0ab208fc53d84988d17161c34586870ca619a411f855b09312b3e21a838707120d5c07e4acd8aba0e0a565c58701da0af44034ac982e61dba518c47714620b3a563c45d08c206ba562c89706c118ae315822295870fac1b14ac1899e224255fc8d904452af60f284df03a92aee1498476957302a41bb4ab78c461c2255ac38d1567026407e4ab1868a0e02557c34f06e52ab62318574955710141ba498b8556262a554c5af154f10142e34a9391b61dba545c7cb152613ec2858a8b152a1802552c27d0a692a8e0a38a06954316b42e24a9f9176194254ec0bf0fd52a6e23b892f925e0d8254cc17304552a5e54988db0a062a2a54ac5af0b8d2a4e2e285cb0b5a2a2a07fc21301fd2a2e3e5840515152a4628285c511ee15a42404a858466247410a821315092a3e22e84a2951b0ef45274a8b882e1802544c4c912a12a1e1e48376950b0acc1454a818aa20d141a484990bd2198c14241f183e22a02541c177044d2a060b181d094ff061447c4981910a225c4c04a7d805a038a53dc6690c9d29e61ba8a77805e0ada53ac21704320a2a538c2a914e2121a539c43511ad29c62b7837694df11dc2ac836094db1d3406c86c281f703ec1ab894694d7083c1194a698736285a52ec81d14b9299e40482c110852996229847694c7081c075823c94c314a42d985d094bf279422a88a88327064c1174a5d8e1a1fa43084a5b876e201252cc75f019a03643644a57842a1b0a3f6c28705060d82388c8210fda1c443084a5586aa15d24b9c59112e51486290849494a715542d385a9060a19ca276c20704a5139627684e508ea19cc2fa8349015e0d92528c82f0026002400886c68deb205c37a49578b5e16b439b800912ad293e28285c2949b16b42d789ed949227b2525c50d0a2e291a524c5050a22291e41580130012004400a49ed90b6208c2858013001227b24ecc50d13b1) (ReplayFast.packedGroup 6 0x23441b2464f86e600bc1ba458386e60dd44a68a7686532b2c0db4325877621c218dc375005e29d217cc83f0ece10642038a5082c7106c20284170eb100860b180210652008418d84b1096a209c41182f90b162dc218dc31b102e0c94010814d0e6e0ec42cc85d9049220cc13d87b08637160c18d882f004210345744637841e279a192c325106609ec3d886cb11620c6c41782770f96081c2d58b050b1a206c2af8737029a160e40f85e30041157e12485f8865709a444f43298bc6207a193c18b05950c962ec802085f30c9c19582f88637177c01042f988ba12fc24e42f7848e22720bcc0ed15390006000863702f10bbe1a9828e8597034c11b4021804220ac192832b0a910afe0c3802903d909060c2823683e3081c2c141d3944229f451f4163864e0cac2bb85790af615fc2be8833104e1ec440d87c3140a15a412084a682bb0eb414b867b0b3103e6072839080f316345674077925219c2010c82b01f2142441182f7148a2d240ae84e300f22bcc41381d30f62058c0f8802102d206144bb87970d5a07fc55f402183ca01dc15f831b004206d215fc5e10292207a0b1c82b01f20bdc5228b4900f2174c41982770f9609840b141f1848e058e3cb818516ed01e641580f90a12208c17b8a451692057427180790f2e074c19583250a96133440184c3104e12a40b181990f62091c38384510c9a193c45889290cd21b2c23b88ad0596166203cc07903a7174c13d883280f30cac192854b0366130c03c8077035e001c11b81e5027a0c6a0b1c57b0afe209c0d687b081f30afc0cc877902ba138c415832705f20c9419482ef0656058c2a588230a3a12a426184cd0366209c401845103a615ec3e581f10f2e05cc100825d12ee1a8c35688a30d5e236424c8223057a091c125881b0f621cdc07c8595140a0e4441983430b4a157a0f8c22f0ada07c215fc77910560afc17c82ef02c61472568c4c910fb06340db42bf90562bcc413815d05ee0be44f681d3057d1f0e2c78b04857f2bcc41384e3064a0cac2a584a9099a1f2c22881f10ada15842d583bd057e1e5c100817304ba11e435688d90446092c39b814d0f850afe492822f04622b440c5824301320afa0f8c8030f9611442e383eb10fa1e5c0f88567041e2c14568487d88a208040b9825d08f21ab446c8223048e092c3d8873704f6053441987c38bb6207a0f8c925045e08c40b4818b015211e415f86ab121e239445d8737102e0edc2ff41d389c616c40e987970422096c2e3813b0461074e0b985b108a20bdc17c832505de0cac25684790d5622ec2a58277099a20cc40185db103e05243ac85c707d6103440b80c3075a17fa0e8cb510c890576271882b05ee01e417c815d148a28344f681d303a207c4579882705ee0be4177892504ee1e5c41981730bb625dc40f86ad029223643ac826904e61f0c3d84163899221f20aec82f1056057413b85d31065057603c82f903aa001c0ae816316e52bce2618af296ef06dc11b890916eb13340894b73905e01dc0da81b7099a01640a685e1103d2dc62ec883296df16c42e34b6d82fe05ec28c4b6b828e25aa5b4c5d910c92d9e3f680b30bd1179e2f3860696cb05a423c4b638b6223aa5b0c1ff0bf12d7e28b850300252d76152841906e505062e283170b8d01ae0a0808500d52d6e2028417145126b628989ac89cb02fc54184e5044d02be05789ea8d8704b43614b59882a2d5e03385c696ab1ec40a386fb12b61f040a485db0f6d2d4e2f087be968b072c0f2430d8a960c342a249bf86f226fc2638b4496a3228c4bb4b4f852e0eb437e493b92761b5a52bc4fb0b9522f61098a5681b313cc06c4629912e18a2114c59f045222f42df4b4d89f628a25a5c50709f229425a4c50f09fa29425a3c3f301860d141ca89c8968b15bc2404b3d877a2a0620285c2850f0a1c5404ae18ac22b82552c5b515492a761228a9c81ff003407f44598496116204bc0af012d2cde020804309412bce193832b09412a062ac8a8095db2c1403d4ae18ace2cda552c2ff15492ade1228ab687ab16a41ea42a18016281a141c283054103fe00780fe944f16545134acb897e2b824b0c24714f50e5e1cb8aca88b308044b042098416116204bc209012d049e2dc81268ce312bc33849a98b1a26a24f1c45d13c528de22e8a368cc3141c3304a0d948a28324bec59512f9292e2608aec949314145794a458a06292a4ecc4ff149125be4ec8a448fff118c3ff46db8ef225ba300c7cb0c01199602186da858f010c16342c580860b12270c5610ac607cc0fd84e08ca720cc0048b3c8a430d1c1a485f50cca19cc14285208c6717e43298632925f0a5c2b085c50b8e138c1f5892f0ce12d0e15483769683140c2e2439f81da0e7c0824b3f87fe102c0094b3d9066004c008869e9677259c4928a6d0d3d2ce622884af08f1087613a825b02ba0742093c127043a003c17f8b3784b609d40e84b358ac6120a599c1ad0b262a3a1b2c0bf052e0d9255dc4e315752c1e0d684c5160d2cc6265848093270aa42658992951f12fc5474b2f8b5a2cb627f85c496570fac1d344e582de1392594c92d03522ca401281b68587010c1614b2980ea01644964b27883a172a255c17309de12aa026c04d037d2c9612582490f15287e01181be920302e448048ad895e22b2476c4af08a2287a013c023004e)))) (q (q (ReplayFast.packedGroup 6 0x1b420bcc58902f108a6130822894f3117453c498b8792262a460c4bf118126b620489ac8e1303ec384470781f61c1a5d8c43f17612dae2068b6a95971634565431b8b160c6a5a4c50d16912d2e2828b4a917b083c45e4bd780a606d2059c0b30b47081411243fd8b42168c2aa83fc97ab14345a9446989b611a2272c885112e13925e9c1ff13692e5628886da934f004400489a6913b1dd444e8b9497a316b42d78758931f10444c74bcf882a2dba5e6c2510343055c0d041a9835228be2a5854d09f614e200fc05d02ea011c00f8a2e9797133457f807a97931324282879709012f1e2718976978b05f43634bc38a0a1e5c5444bc183161aca5dfc34507320d8a4b8c18502fa062c34c4447830625c215ac01d06cd00ae01582b4884f14242a64319884e0c6422388b783ea22da1fec3fd11552ef60c5817d00292eee10a86989527171c2d88a92977307d429c4bb78a16172a5dac17d03161b12449c16f11252ece02281b896e3293c5b88a488c5322143144bb1876a237439c4baf924a243c58682cb0d3d2eb606a860e975712a40ad4ba982f6069c0dc4ba7842a03241194ba5921e1b224f7c45f13dd2aae1a88aaa89a312dc2684a79897e121a1a6c5f506991ed6119818d0f6925462618950925f29e455744af895e24ba4a8c45d12a12346062829f174623441b34ba3818a2a0a5d0c925121e1b9c5c482ca966b062459a412b8256096a4f5c0b313d52e7e27d86f4973b060c0ca86b696d710145b54b9b8186227a5ccc2af06f12e5e1088230972b140c00880090d2d25163c082970ee91b4e4e88297128918d631a86d297272b6c4294b9180ae2e3e15484cb05c1277e4ef82b5090129761a1838087f70fec52e43078552131c16f4283860e0a0a2eec5dd0f452e362ee8014971705f40c586c8971305f40c586e693ff27fc1c244e9910a225c2744b8787e61bfa5c2c41d0ca52e0e28586be942f0fcc0618a1696ef19743e94b718622278e5248505056a00c44f14b538b62171258ec8d104551ed6119818b163915de06880df0c7103ee07d857b0afe1eec13d89da81f715fc07d85771706053439545778afe2e0c3db8b5316e215fc2bb8b830f6a1edc5bb852b09860c345658b4d0a892e0e13d8b709703105c3e74b7f8e7a2df62f08744805f00bc2434b7b8bc61d0a3e7c00900261f3a5bcc5b30b6a004a551c50515452dc62bc80fb0bda2d763a38723165309e45794b05867a1212324c3f90c912bce0a5807a959716d421b85d0954712ec2a24a01835601ea4d5c2a7090d1f3e00886c48cf7002400880130d41154e289848886cb16d415740fb849615ec2bf80fb16e21f3c07d857f0af204042a88553154609ec57987ad165219ec3df8acb0f6626d432388bb06ca1ee44d58a00959715dc07d87cf15460d3c582467b820215e43e7857f01f62a8c594827b15e61eb42a885530b5627f456587b30cf61ee2594c27b16521efc13082770f512ca613d8b290f6609dc3d48b5904be1d32594c9fd02921efc136874c81f71f3c2bc81010e4617b44ed88ad01f621ac2ef886909862ca43bc40fb8af22d7442085ed13b60ef407d4b5d8af217b42bb89db04e61f6c2be884d115a2de45ae885f102615442a9867a96f31c8c12f88230ed12d760d6897d06512bce1df8af28a6314ac2984a5b8762296a298c4c30a6119962538665093d20ce1ff88328c87130c29584a08a63190c4d4431b8a62118c25340fb8af215f442687230f9e15dc20683b9069e0c6c557864f16ba119414580fb0b052d565aa874c96ef178c3de4b738bbe20f25b8c27b0f751f3e3e7857b0afe2dcc3dd49ef89fe12223e7c9ef0afe1f3c13d87b68f9f17842bf8b7113de08842bb8b730f7e16ac2f187bd098614ac501830d09f6174413b84370f9d2dce13d89ee842f15c40d684a31632085a5b8caa313dd1e462d9879096bb12fc22e898716ba15d25b5c417157d2d7e5af885b096e203a5afc4b9096a202a5aec1ad042e2a3a5a8c35b02c60be259fc5e110d527be4ed85ed115a06b408089ef098606f458c808900b127be2bc89ee96470d3c1dd8b5c962f105c202865284330d5c2ba42178432085a419c40b077220cc0048011051a235a583c39313912c161dc89910f852bce1608078959715fc2bd85771596252455184350ba209ec13b87bb08ba14c4514840106aa29541f48acf814a04a24a4c41112912b2e20a85c6863710341a783b90aea0c6c5574abf8022002400986c8954709ec3da42af85660abc54ec30115230044009828a94fb004400980090d6d29de20b89498a22252253ac4610ae9281e15785150915281619e86c093fb16ac20685c6934f004c34b4991807e010c1c6496b858a0e1a4adc3bd11d523de41b84150eb5236e42b84150ed123161ef85d0918311740c48486875f14ac24f4365875e0d92192c34f064900860108b6a915b0084583489d80422d7a44ac021164520ce0108b3e905f008447b47cf80421f3a150c021054120ae0108b16904f008446d482380422a8a40fc0211321206e01088c48d0b0084342481780422a42004c0210011004601080108027008400948038042281a13fc02104fd1f2e010895a8f8700844fe47b18042269a3cbc02111291de601088c08e6f00844b546f180421bc203dc02100f519ee1d7867b13690ca625f83288cf7) (q (ReplayFast.packedGroup 6 0x1eec5948740809f013c588496b834a302a378c1810f421bc4431850512d62d4c3b18a8d84be1f52378c1810f4209843ea82770bae219230bc8590de21d8c30b896b8a0a2c9c5b485c48de31bc442c492d8f7609cc3ea46f18de22034263896b0e82015c0de815b125a06bc4bd85450a0a185a496c0570e2e24b4579496b83021e84378880d098e1c5c1da80b70bc2218c2828b530a9a151460387d5066608045b488d5008a176c4bd815b037a2194576858f035d1bc62ed81810f4213242f088630a0a2d4c3ea82010a8a1534164843f0e2e21945468529061629f459e83df07c220ec4ef8b470ac6211c378896a952f131c4ba49a380ea05424c7c41108022da45968a7c930b047404b45f781d61b5c3018104864f03ac0824181830221641938a9711ca2e7455e43278302216454b8327186a1eec4f3818d11ea07f410a86b717b2008c25484cb14b615fc12485990d9622c44d1823a8303261443185f70f06060441d8b0b10a2263c5b485c70b8a10042818a7c96d316bc2d68a7c9617178c2ed886100ce247a2fbcb690bee26144318ae50b8d17de5b4898510c62b945b4898510c617142fb84fb11a517de4c2886303ae17140a0832716d20ed461a87bb049215fc235871714fa146420484050ec620ec05c894f101a17dc10985db10ca09f458587ca8bef30d43dd8763049220ec2fb822f0c3a295418ac5db10c904ee1088b9711f204ec18a821c96d3261442888630e2e1de413e8c390b8e172c2d785ad14fa142c5b44c398822100453e85ad0b8a13ec5b44985987630e441d418191ca06044c28abd957a08da61dcc3b0ec61c5c2e9889510c930ee19380b907f20ec461a87bb049215fc61e8c3b0b321b2c36688b1112e0d8c1b3855d052e08ec40681990db2177c4304c3d88d61c5c254886f096e20342f0885115d607ec3bc4c3b8e2e1f2c61843278e82243c49283270d6d234e2f188608bef10fc42385f711a6307a61cc8e5124a1adc0c58c3781be08da61ac71704f621942ed885104f21de255ec0df0d6d185e2f08862832301ec0318abd0c2d06060c881810d6d30ce431826d02921d8a5b4cb6910c130c62e988649403092415e8acc8b47162c50040ad815a168a4e5c45d139519e633c88b116c12ace07d82010b4a13da07bc35701ee0e323dac14b0e6d034610a80d10f6904360868ab297231ea41114a9185560a945484b6796ce132c5c8898702fe0a325edcb2501da2f6a617c56f08ce2a723a9c40d15cd0ade2b585af0b5a0de43a98009056d30b605b839e9857131c40b4c29867a152a613c5b70ae930962c8834f0aea084c58442ef88ba2624438898702fe0bba611c393075a2d3439c4b81880a2e024ccc5b513313086100817304ba088a60fc0b9073d307644286cd18370ed42cc4a1b876e286a60cc4c3075f162c1d74c1785e60bfc28c4c1587722aba609c2f305fe1472608c40d06e52ab625b824b076e1a92213c4c9084d1e460ca8aac86cb0de43c883650ae92ab60c1828e94e71adc25686a082c32de40b04a018b662ab24c8c5b507d120ce0c684c9037d14c60a7827e8a4b0ee421a834f0b1a26445398a611066149422682c5067e28042984c0f8a0e153244cc8e512e1140628088988dbf10dc36f4a199432227a606c4cd03120aa420f4bdf855e2f7a360c30b0d81302e0bf81b697df0c5c28d4a73877229ca57bcbef113d29160bb8af691671664459855e941b291450684fb0f092ade0768ab689cb02fc44b892909ca1bf2604c19d00010e2e1aa84370715260607d83b1096e0a5c2cc89810d99253e25b85990d9a225c494894e92d70f444b5429d853a0e7a44ec7750a2e2272603c33d132d03d61f580f4980b02240de4c0388020c02600c4a90b311ea60ff82010f512f861aa843717c12ffe55f84fb10a52ff64ec89ed09f6216a566c5891599253e25b8297169e253c1b3468f8d1e1a4a5fdc20f10fd2fe64b8822e97ef08044e44bf5896e16644448b4e929b253428889548be705042e284d9060217ca5f9c34706c517ce00885f288271d9c209885497e30fcc09a4bef81da286214ec8d314d102f605e829c8417082c0e3897e97cb13ec3ac43158b6e2f92015c315005528ce51989de97db16bc2008a4e818b03140b8822a8ee722a43b9816b135d2fae3a78bc111f1285e50b85ca97d308ec11e819f033a00da54ec64f06e60a9454e4be78ade11945844a6d815a0254082496794da259c49286e697cb137c12d4b4d8ad616b42d78b4c97c716b45b54be1872202841f44bdf8a0e12025eec0df01a21b22566c0ed116226c45664bdb816e1faa5e2cbc506e92f3647280df0d8d2b3656685f89613193c5844bc586e6193c067828a975b037c068801496cf0aa4265893f175a29c2018c03105152d361578372962b142c5a64a178a16255a498c0df01a21b1224cc4b3095a202a01dc18b178900e601d803909311b462c98b148c17182c02545f38012004c31c40f18c7617cc0784521840e16945e681f0853b0a741b341a9868a148205ac1b30351007e05a801e8c6703145b3415d896e05721cac395142d167626286d08a43154429043fd8b3a0ff214cc5890c6506a60d681a8803f0a6400f4289851224c25ecc18f143d2b4e1328ad2956f03ec55b47eb81f61faa352c0fb0d49085e2b382168a63163429846d18786) (ReplayFast.packedGroup 6 0x8a411c8043072601e43fb4275808200f40da81690636003427180330e3e177c38d85e10e1e000c00585d30d3e010401e818d0e2617cc0de8541098626a4073827512ed0c6e019871f0bc21c3c1ac8228862b010401e897702d206d213ac70b045215fc0068003001624a436682750b3107460ff8247119205cc0e84033862a16b401985c6807f13ec2e14033801a002c00183e30e1e103437383eb062a185c35982290086010401f853f0e36176434f831b01ce12c401986f903fe091c29e86ff0e1609dc21a87c5094e0e2412f8b06806714fc38d83150086010400680030016176434f831b01ce12c41f1870f081a1b9c1f5822911d2149413b84e309fe1f14389845100660d661248358806708a41038345073215fc01985990b5213dc365453f95c60c521f1c315001a000c00585e30bb61c6c56f869e862b0034001800b0a7e0f8c36485e3062a1c6a1f1c40108220c0218ac00d0016000c29f83150dce010401e861b060210041f183df0d92176c1d4869f094e18f42828713037a150426184cd0ba2039c25787028be70034001800b095217ca019c0030016003430b86b3045215fc38280330b3224cc36680a90162030444b892906c20a6c11b828916c918f629f83e30b89186e006800b000614fc18b84110d92176c474869e862b101418a453f92d21c8c2ec871b0b8e16bc29f85ca8c2f0034001800b02921b242ed869f0bc21c7c1de85e30e36171c56f8409083a0c022f9ca730a562cda2a9c58b0a56266229fc50b060114f605b83588a4b1c2c006800300161a7c21a8524894f010c01f8343068a129c38545258e16010c0068003007e002c34f80670b1a1ae41c885d10ae617ca253c58d072111fe0548b96817702ec54143fd8a56129a114c6fb0452163c39183fd0ba61c7a1fec6fb0452163c39185610bb21c6c2ed85c70b8a050438784fb180509d613a87f6832f06f40da847f032d0c5620b830084530034001800b0df60c54006800b000608a42ed86c884531bec114856d163508a637d8229001a000c0058314845308a41acc14d0dd908a61ac83fd0a4a1c6c11486f90af2003400580030dce010401e80bf04960ec40de84c9099a1c4c4a787028a4b1764006800300161a7c13d86fa87fb1bec006800300160ff436485db06290ff61ac840d0df6010401f824307a715b42e343598df61c7c00680030016174c18ac27b0d3d09d61ce814d0e1d08a637d8003117a2c6a0f1c8bf1735039e0738315029a21420f0c40d16dd06060fd85388223225c1ae861b0b420ff44488131012d03d644b862906ce2fcc4f581771125039e073831510a206043d080f51866103430b40f581ce0c5442880f510c610340f088610222141426481e2822304443ea80e70e8206043d0831510a205243b1845901ea218c0f088610452169420689530f0618fc372820101f621640b98aad101a0f1419d84cd089a2bac215851f0b9d08a618a875310a103d60c087a10e820c5442881490ec602dc07385530e2e177c2e9886110ca14c429280f483c72f24527854d06122da20f0c31510a217644fe886482231c5c18a885104ea1de207ac7bb108e0e9457b40e79076234c3a083b103021e8405f8553062a214407d892d02d206243c1811110c2177c431898f0de217642cc89b310ca2d64033853d0a7e2824323864512921d8c45d863d03c2078c02d805d00be039c53e845f09fe170c07a8b3081cf0c5442881810f4220943f8871507a61004073897a822320ec469892d031e05fc35b81690e8206043d080bf062a214438b84c90f2e218c08885d310ca1fec27184f90a0e29f4219835913221c0409187d50ec60fe411447fb8ff61f2a3cbc5050f2e245c519492d91a60c544288a8d178624b42648863036e0664618874103021e842a9831510a21c5c29887bb17a618fc4588706951b234c3a083b103021e842a980fb10c2177c431898f0b32282443088d30bb2219438b84cb15fe1f2a4c7c6f10e820ec40c087a1017e154c36b860511b20fac520897b96de1f52469c8d3125b0c5442881810f421c5c0a487790ec609d454648d390b21d042a9831510a206043d0871713022034496833b099a234c2a586470c4e1de4471804512f524b63a083b103021e842a980fb10de166436b88d911a71d042a981810f422f4c520892c8de30c54428898f0c2d154e3a0818104961e8218ac31511a504960c4855280d70494035461783021e842e38b6f0b962da43ea851704ba1e0a1d3c20104c2088a18ac1810f422c2c18a87d5074e1d8c2f0826910c62f543c143a78e2e0c5401087d4862b0e9c40684cd161606043d0825f04c209743b188630f06254c2868409083a151453e852906290e9e3788b0b0f76185c0c087a1096e26ec366889716061f5412f826104ba1d8c4318783028a254c3a083eb083620ec05f83a696072cb45818762965b1c5c58587b50e8206043d086f10f76185c25b89bb0d9a225c29d85e11202218c41d81810f422d8c2d887630b8e17141348b11880a2832585cb0b0e82176c43286f10f7606043d0824701f61c5c44a87630f9602dc44f863f110a22c43668707183606642548c049617176c432871702961f2a581c71700412bb612584b70ab62ab255ec33d00ea13342a58b03180d1bc613d83148c2f2164378861703021e8438b82470496))) (q (ReplayFast.packedGroup 6 0xec405f810101f608e40ff84bf10ae03d43c184530a0a142c2868bff109e1dfc50d84ad02e62024436863f11621b9425287d1024e03f42b2855f108515961aa86170b5e13961ef85c6894b03ec2d2825d03e2233c0bc819901ca210c25283550a3e1b9c30b4453849603ec05f83b101ea1e0c2548453102e213a23ac3f70179114e12580fb017e0ec407a8783095215142a68a1b095a2024251833315b22afa07ac70d0fd2207436586d70d9a236444b893902d220bc42781730efe254c28683eb03ce03d41b388ab0382114c14b84751012159430c44bf83fe092c1d880bf01f612fc49c8169105e213c0b9877f12a614341f584e50f061b3444b87cb06ce301c14b880889cb12a42568526897f221432586cd10861e0c25487cb097e12b4259884f1012141460344bf8a7609d4293830d15962ffa0c8c68d049620dc07d885510a623043db81ff15b61f2c13e827703222f4c0bc863f110a210c45886cd04761e0c0cc84b9096212d440484bf109d06463e8807d03fe092c1d880bf01f61c343f4881d04ba097c431877f0ebe213c25a87830d961b5c36688b111b2139449c8ba3052e05a45f488090322118c02a86ec8c97192c31f48c1914e214a45fc201117b09cc3e8468d90aa1cf434688ad91122e4a453c27b15b51a36346889580061eda449c0530fe11a360a2875f112620dc07d824703fe2e6c41b881b03ee1a344f88057099a06f2449c25f0f6a1f42346c63f110a22c4366823b0b32066425481bd00ae202425984b7109e141434689d50a71222613e881a90f314d4404486f84d22a62432c4e316a519862b485af0b5a198455f486384ba097c3bf875f0a26241459389ad0b5a2afa430c0d3121e005242cc34f093e15d20f0c1e110a5214620b8405148d211e50588668007000c59447c380061f0a0c8c0030321039e00180e68f23000c3c8471580061c5241dc003152100c60018030904f000c5b347b580061ed2298c0030a6120960018bc48e0b000c382482380062f2a40fc0031611206e0018af284ff000c13f4577800615da010c0030041203600188949007000c58f47ff8006208a2c9c0030b25162e001858a8ff7000c40d4535800614d23fbc003150918e600186388e03000c380421b8006086a145c00305150a46001829085f7000c17d47f3800624d217ec00305f90a3e001828e85e3000c17847ab80061eaa3f8c00310051f2e00187ca8e6f000c39b460f8006183a03dc00300f51f562f088668f8b0e844e747bb81f615fc3d1820f0f791e862068c148f070ec42cc4779883623ac52685ca8ec70eec1c34741816e0412391c0fd07191b9e21585ce8d8b000c362828b051e0e4c1d887f318221b9a38fc8ab0b7d12362ab855d0bf9060624681808e37123455e42ef891a2ee2073c2ef01cd1c5e4e580e68e2b309407345a38b46039a389cc1901cd0ebe1d780e68e1f2534073470b9342039a382cbe701cd1c0e4cd80e68df712345174469891a11a2368c6d101cd1be659980e68de329e407346ed9752039a35ccb7101cd1ade4a880e68d1b278c073468591c2039a337caa301cd085e10b80e68ccb2c140734643891a276a31ec8c101cd16762ce80e68c3b199407343298652039a30dc8ad01cd185e4b980e6894b129407345f3951e039a2c9c82701cd16462468aa48b17207c0734553914e039a29bc53701cd14fe4aa80e68a7b292c07345399492039a29ac68501cd14ce4fb80e68a5b299c073452b946e039a293ca0301cd14963ff80e689a719bc0734485890a039a262c9d301cd130e4c480e68983134c07344bf937a039a0e7c1cf01cd12f64a380e6835706ac07341a7834e039a160c2c101cd12ee29680e6894f14cc07344a38a4e039a232c46501cd06b60d680e68943162c073449f8b22039a24ec4c301cd126e25f80e688c71314073445d8b26039a1fec4bd01cd0f8e26080e6871312343464359891a14d20d7c48d035d0c6e25080e6862b127c07343018946039a163c49d01cd0b16246886e84eb14ac07342298936039a0cbc48d0c3901e623180e6808711740734041891a0b1a01ec48d0a7100ce24682c4801b21e4073400b8976039a001c03d0082002c00680030636010c34c8079045215fc0cb85990dae2364590831b00661c7c2f0870f0006002c00686170d6608a40ff826d0a7a08920cbc0330e3e177c38d800b001a000c0cb85d30d3e12a41808a030e2d010e03c80330e3e177c38d800d0006002c2e9869f00860104321819701ce0c04001800b001a185c35980330e3e09bc13a80330e3e177c38d8229008200f456884c903721be40b48a7a860300cc38f85df0e36178438784a90966245c381427580661c7c2ef871b001a000c00585d30d3e08a42bf87130be613cc2cc88890629065e019871f0bbe1c6c00680030016174c34f82290afe138c13a81970b6a16cc18085070e2617cc03c835901ce0c5449486cd063616621acc5610ad200cc38f85df0e360034001800b0ba61a7c021804107f901e6019871f0bc21c3c0a6807884eb138c019871f0bbe1c6c2f0870f001a000c00585d30d3e010401e84fd0a1e142418087130aa6039c59080330e3e178438780030016003430b86b30452091c136853d113e19144518314832f09d4020803d001a000c0cb407980661c7c2f0870f001a000c00585d30d3e) (q (ReplayFast.packedGroup 6 0x40058713109e113c2798173119619144518479096e21e2005c00b00860eba035c0930fa207fc000877f04d6193444289af02d223244278225012a214c264810901521cf405b875f00d602fc41b406b899227cc415812f05e6101c035412f957e0abc2838419137d04260df80530e6d031e1548a7106d20de204ac5df0001024e000877f04d607fc3268885044a02a44d7816b02e205a4464884f0ca2189c36e8657103a1fa4386859f04a2094c0ed81c9012616fc2fa83eb07ae04bc339842306060fd40a18837018e10a426489f3157e18841c98109008a06fa048c0010ba6215c13b87d10b3e1f2c12381ff0efe09ac048864d110a195c1128253025e051c3af409180fa1f4400085df10a6174c42b85bb048e07fc11c80fb0efe08f43838199072e0244075814316fe2b4c0b48bd6812300043e8859f04d620743f4870d00e6025404883d70cd90e5e0cc80010b76067c090c4a10e26127413a868500f2149c186851c812b00043e8859f04d620743f4870d0c2a01cc31680910c7e19541288253039202541fd8120812309ac5c88225003202443b94309808615d2093c98701ed04561b7823281ef084c10a86c881eb0b0407b40d591fe166205ac2750ba101361dd84bc8003215406a879d124a085c41b830914b204b407a88dd0e7a000442989a300f602240468833109e013410a809910fe08bc0b4811504f6003438d80b5101225f41218843068a12ba08ac07b10a61edc1248115093a15342a5850b17fe09d40938280822b06bc36986d91011013606a879d124a0c2407a8a59025a085c0e980e31716013435d81af093903d606a879d01a62e92000c1150f6e15fc06a879d124a085c41b830914b204b439e82490002213c4f385670ae608540718bd90952126c26580f510120f4401986cb0e4626c41cb8842800303543ce89250612296409682170002138c277877f10fe0afc10a80e2800303543ce8855124a04543db857f0e7a092425a80f50d9a24a444b86cb042e20dc46e830914b204b4054870d103a1bf414d829f095623e411787d103fa08541ea80e3004600a44c2828908f200040b6877f121207b4270c50313860792000c8370e7a1b2c4c286cd112e195446e80d50e1a1fa440e85f51122000452981c904c60942255c6fd053e0a6c38687e9103a05a45c58a3908f2023c2ac84550be22242184c0d504ff1e741188237042a2e2a10bc8e50d922e2c61b40f58e7a16643c183930fbe20dc47286c91716037c155891c81ab215407a8aa90d1a1dfc07a885501aa085c3db827f10a62b6c39e824b01f616ac4ae875f04d202dc44f8645110a228c36683090b3212a425884b5109e1c3c0e78abe86131cf41c987df0fde0edc1d2834f021e0c2425588d311c10c26231852d0a4909fe3db81ff0e7a092c1ad80fb04fe0c24475875f04d202dc44f863f110a22c432a86af0d9a16641c987df0fde0edc1d284cd069e043c46088d316a6264c2a287d1109e147c2948451092a215c55982850b4a233c33188a101d2047c30943098f6e1cf412580fb044216b42d88b6b157e1f442858b2704ba1d7c5ed8459108622144e286cd0fbe166213fc4a904fe15a42d685b1157e1f442858bdf04ba1534427833302e62ab4404427f84fe213c25688c116d6273455f427f895214ec4ec8a4f0a8a2dac48b84a2842f1cf4125877f01f609fc42187ef0ffe1d7c05b83090c8e221431386cd0b3212a44538853042e1f142568809109e2ff43308565149d0c2639e80b70efe09a412588bf044909fe39e824b069e09fc36b88d906121d7c20d82730fa2080412e8c21044a213c0548a3517310c2622c88bc84ff0d3c39e824b01f6229c42987ff04e61d7c3e880b708b218fc32386af0c4e0c241c987df021e186c26684fb1326245c6038545109e09fc28f8451144e0aec24a430990a60d3c2cc84a9042e12cc2568809109e2ff41dd8993021f2dac54e40d58d1a215407a877f01aa0a4c0878abf055e0c4c184884f02e6000c3db824709c2214c2a68b2716a612743af87d1126e229430c410f81aa1dfc08788951182214c14984e1109e073c56b44e183fe091c0b984b509de11f435688d911921764134895b0ebd043e3bf80030f6e043c3bf88d3154103563bf80d516d6106c3af826900061edc1238863115a234c48b86ed125a00cc43a834f06ee02a43f580e516a60e342c684e1050124b60ff824700ae264c42788c903a218fc27788b110a61c1c2668a0e922f12cc256880911c3264c42748ad96d622b4460c49d1181234e27184ff03a2213a460c4fb10db128c2a2486387260f243768809097212dc25988530a72213a06ac77f01aa171a413c3c9104d1bb607d82470b321b5c46c81ff12c223240b489ef109d045613d8ad6821f09a40a2875e81ab03ec2b585610b5a16c45b58abf0fa20dcc1bc825d0726043c05480cb022a0354178893d0f6e091c44f88850d9a2eac2cc468d81ea21543468b6b0cde2ba4429468d8b5a2d02337c50d12a62f8c2e246198402097c111456593262daa25fc459110e286a252c5af1501114e13a866e83231b344ee862881eb1a341258837076202fc07d8855032203d43db87ff0ebe09cc3e884590c8e221431386cd0f0612a410b84ad0966213c4048505180e1fc210bc1ad08ba085c0068243008a28aa07ac53b0496) (ReplayFast.packedGroup 6 0x114c13f42d990620b240a98369102a0b64410849b0086261c243853f02fe1a242f188290a6609d44ca850705862b2c00842d985ee12dc41882d90dae23640a9849d0bc220b413d82770a4e1ebc3e4850d048e30843bb436987660c7c18e8369104212dc14b8371859e19ac36a82d993760b621b4c1530bc220b429c82f6864703ec0bd83230bb60002191c321063e0f1c3d0840d103229741b9416b8c6a16620a9c16b000209fc191815310510c8e0b585e300010bde2f1882884ff1784416416b84fe05aa135c26b04ba09a441687c9179e1d5a16cc27b0f5d09fe0d2817b02a7054c2288821042f132440b41a58bb220a20a9c1a502a505662ed81c682a7085c41480fb02b2208425681210d5e1b2c2cc815302f6176c000827f0eee19bc40a83b1029909fe0ac8821095a03ec09086b112521ad446c8173184225dc43287c882a7056441084ad01f6048435a88d9106209fc41685e1000205243ab815304da227c05b814c84ff03ec0ac8821095a048435786cb0b3220c413f88150ea6000460d88890e6909fe1d4826f8f86000210bc0fb02b2208425681210d5e1b2c13f415982b220a407d84b102421abc365826f042e1cd213fc5e3000209bc0a6c14d0e6909be25880fb0496306c3c185df0bb2000440a82658ea620b210bc159105207a62f181c7829a00020d2c24b048e1cd400187ae82b313240ac881702f7174c416415990621f0c41880010bc205620b5c7c310610566416850511d1054e29887ae824f0edc4e74121863e0c8c24a409585b20b5c1bb408785520f243074007801e001c070406b91260032000c2f700021cf403582490f6d01ae03580010e7a092c5fd879c80030004214816b111200040ac87d1024205a403581850f3a0e9c32288a3010e213c0b580950ebe1cf409388090f96301c5e386648243048403a8087109e05ac0ac87d1012a1d7c03588231012222439e81270f3a24840428aee824f03ec25f41218f9605aa043c16b02b201ac0c485090992109c2a285290f96021c04581e9138606e207bc49f05822ad204ac09500421f4204ac06b0242061c0bd86c9028a1cf43ff87b7040e000409380f70f3a05a41d3863f116217e4421835701f608f40728645114606244278261155a177c4048853012a07ac271850f09fa25dc2e98abf0c2e10dc42b409580d6025400041218002049c090806a824f07cc3fd40f780d60614120812d01ee2962090c1e5012b018c3e5809481ef1fec09e8b4481b31334580409380862a5a035c06b01b2024c00085bb0ba6048442b406b82b21f4406c815301520bdc39e806b0f3a049c41b83b1012600043bf81c70f6e174c103885702c2127452c852709c6069432680f6838f03640d64159800209dc04a40f781b20bdc39e8199035a1edc2bf8249047503660a980a9024e20dc04980010efe03dc42780d909e612b422887d102b21b3444b8929169e11e44048169099a2bfc39b415981ee03643e8884f095a15ec17b873d024e20dc3c1824909e103de035879d0126054c41989e7004603da06cc77f000209942cf8153024e20dc035879d109e13cc06c815902d205f44bb8a590d4e19220acc093072e054a06cc06b0f3a12b4000877f02a602a417b873d024e20dc1d8870d033203643af8a5903461fea06cc45109e609942cf83f9034a19f406c85fd0b7e1234358829f0dc60a1c0e3816d02b1069636e889704de060e1fc871e82a701ac13f412780d61e74093875f01ba0a9410b412782a600043bf84f3109e138c049806b0f3a1324223812682a70004035879d01260bdc39e83690426054c0c18461034a0dc440484b309922b444f9848712d6066415787b70492174c345885714aa210a1b8c4c7127d0696035879d02c2024a0a9c15302d505860be81a7093a06da0a9c84f06d2054c3bf800104de01ac3ce835b01260bdc39e87e90e1a05840be82a511f21f442cf83710af612b422883af033206943db8249040e166436586cd116213dc49486dd047e25dc2df80e901da05d41f8834c875f024c1cbc1b516ea06da1b8c465034e1c4a152c21302fa08ca0b0c09300d61e741b48213001e000409682f70b760e4c3f787df069e16340b082a506e60dc42128333062e265c04943718b1a0e5a152c58d069e003c1b882a516f215d46178397871609ec07e416184260ddc152816104650da603582170f39049e049806b0f3a063426483690ae2049a1b4cbdd04650c0e26589c085ef22240b5c095000104be256859280d701ac3db846f0001042652a82ae812710a4000409188c20a42035c24700021dfc035809102d2177c42980010e0e024c0b5884f033213240db409180021dfc07d81ff00d608f4383809302d6213c0cc82f7110a1b342ef8853025e16642e984b310ae202404884e3180e1f2a048c00101f61dfc17b88850d9a07fc035823d0e0e066404985fb0dc205ac427812f0ba6215c2ef885309921664259880913ae1cf45b088430c8e22ec072826b021220dc05f80910e3d04262c6832507760e2c084416b84d613cc0e8412f8002177c42984c9000204bc18189d702d61fba181c00110ea05ae2c68094825f0e4c00085df10a603942e98857025e27c443a803311ce20da097c39313ae1fbc46e838b106e0c94084ca050f95024e00085df033200044298093012b174c42b409383fe))))) (q (q (q (ReplayFast.packedGroup 6 0xb62b4802d014e14444778488814f16bc2d685b10ad2004400980090c020a2c12e84890a261b6a016c3bd0b5e16b42b4846b005a0044009800905160c74244402d805a029c2b4824b077a000c544839c814f15a40168247077a2a242ec87bc805b15a428884830952122418882a7052600b41de85790b62029c08c8225110a176c366859914b6071c61187328233157410087cd0f8e0eb406a40a78a2200b42d880a704022c9c18f40a78ad2144424482b1005a0ef42d88a89164e02a42cd856b0ada15a418f81c102961fc408c80a70d9617644b180c31079070657a8963110e090a08cc74d01861eca053c6551162233c0f880e504a609440cc81190382059c05382f0863f1f34061874e84871d6c4da87248367105c1bc402d8b5a16bc157856b0ad206cc2408487130e144428285c116da06340088379063e00b20d9c5ad0b5e0abc2b58569099206cc24485110b820044009800906f20c7c4f4802d81c204b401641b38992126c0c7817f0366063412181010641090e1de824307cf176c16942438b56190c2d685af055e0ef42b58b4d06f20e4c12185d90f45090e0b480a9095216c42b0856d005a0f9c096824b01c2166404c86d7048623643d4822687cf16b42d782af0ad2058c244818f02fe0c8626483bd06420c7c1cec5d90e850c862d685d910a10c7e2d685af055e0ef42b58b4d06f20b640658b8c82c70ef42d785ad08d60c72016c02d0bb20ef2016c5ad0b5e0abc2b5816306f215a423589ed0912120401684c902fe1d9452380cf05e10c762ec89ec85ef1764407418384ce060a175c9b1116215fc1d8834501da13dc1c18493047d043e0c688fa80d701ac41685e100d620b40a787cb021d0ba62f0833a85cf0b041df82de84d70cec24241a5831a2e9a084c34f0b46010c084417b867609fc1fd82c10a7a20ec16f415387be0f9c1b9414d869e24ba090c337070a0002087c5d3106101be1fe804312e901b62c6839714c100fe0878125007d01ae03681a500d601bc2d6844680e30e042e5406f80d62b74221406d80d601b441883bd11d20e5c22184d911e101ae036806b02a61e5449285db0bc620c41de882911d209ec0a0827d09f61f2c0d7817b180a1504565406d80da20540a685db10620ef44748969028209aa036c14d05ee0c7c190806b103216140a6839d15621a1c33482eb05d20b9c038806f00da0c7409085db08a20ef44c68710863b01ac17582e905ce01c4037806d0889053603588190b0a0bac17482e700e201bc0368321063e071c39a83a5063a20545588687136219a4365814d105211243c18445895212b440b8710829b01ac17582e905ce01c4037806d09621764090814d10610c7616985c70b9616b42d783bd02f617642858828859f0cec2a6414d88a21c442d588e909fe110a035c06b106216ac0a68801063e0c740a085c50b8e138c1f5826b102a0eb42228821096e0a5c1678a310cce15645624445829a01ac41885ab028217142e3826b0d7213fc41485e3088509ae16984050bc605ec27d882880d701ac0a68801063e0c742bc84b70bb220a42ed84450892166436a866b059e0a5c40a82d314ae171c2e585af04d511260e3814f0e6a09243f887ae888b0edc0e3873480d70bac17482e700e201bc0368711029a200403587950d6e0692132c465034e040a0a6c14d087e205422285d910520f8c19d82650886111e2d7817b07022eda222c83100ce23a42e384a1088613641e285d08887171c0a083f102f510fe092843b85a6171a21cc14f00f612ec2a544358b0e2fa2219c2450cf110c61108bda87470e8c5004429848a2bda212c2451431043e13f810e81cf126c07344218b0a1f1220cc245185903d61e180f4882b09145b04411848a2f4a092c27f0249103e26486bc881b0b4c47b43d1887e0f421e6c43f0799054621f8150881710fc2124403887e10821e7c43f079d0d0621f8340880310fc21d43ff887e10e2000c44d0001053e0a7800087f710c400043f5880600021f8c40100010f5e1ff80008797112400043b9877200021e0c3c100010efe1df800087930f2c00043c78896000219fc33f00010cee19d8000878b111400043af888600021d3c43300010e5e21a8000866f0cdc0004385881600021c0c41100010dc620780008647105400042d9878e0002169c40d000105260a4800084ff0f14000426b8a1605ea132c4a3133d05ee009801100121a220a6c5e3105214d42ed8830824b15ac2d685af021d040e24f82c1060101ae13f8001029a040c40a806b097203ec12580bf0f061b5c46c8125105a05ec354883104ee1f22092c153020620541d6831d063e01ac25c824b01f61e0c36a866b059e0a5c410804305261b5c46c80bf04fe000409286f10eee05a4135822a820701ac13f80010bb2177c132406b84fe00040a98829093a01ac418827511161f2a035c27f000201ac1db814c80d720a407d815304fe000403582d90d9605ec36a866b0dae23644d8849d06420c7c18e88c106e2208425b82d3059e0a4c14b881506461e84337873510321ddc1c0838502e61574081822686e31e5c5e48bed055d0b6624e85990ba612dc416882117922fb446082af0f2d01ae0a9824b048e1cd403587ae84ff176c17b883102a60b6425b827f10410b6616c829310620ecc18f831d06e10da631a82ce84ff) (q (ReplayFast.packedGroup 6 0xc56021831485df03ec4b242e98ae608543914281877a0a042e242e78992277a140c4fb15ce10245c24197816e092c2f0886b032e217c14082e708b21f6c43787890a062c5c5b742e7849603ec1c98647110a189c36685990bc6286c25688691026164c1dd87c108322132140c5e110d60ef42e241978bc221ac01685c50bc221ac28285ea830703e43d34155899624fa07cc0f90ffe05540c1886a82ab1da407c820f175e1d1c0aa86371442249442081d310be05a451f8067013e026436880a7050221342ca857508d2065c2e482f505dd0a060338345144a19fc4518bc70b89060e2f080a701f303e4420815591ca24945868c370d3d03e65d7874707621f0407c8baf0e8e217c59d87690172063447c87db02aa225c36e82e70992205c568886b0502138c0c142e790d2121442f802d0b8a171c0a084ff0a72194a0aac15510d2282c2f1886b005a17142e3814109fe0a261f8865282ab18945d7874716761da405c8833008a092408540f98f822ebc3a3847d052e09242f680f910d6204c2ef8869051212b40aa878285131784237415588fa0a5c40980f910d6055414484e309d621a42f082ce8513177c43484970a3e0ba42a54155899a282a07cc0670a2e2ebc3a38b3b0ed202e403385c707d61714271847d052e204c14f829b0f821ff43908897125202bc5f98363051215742a8824909e61b2c45886af01f212a4266846308f221a40d48155047503e65d7874700ce11f414b88130b8e0fac59d87690172225c534884d09e61b5c30187c104920d8c1a189290b8a138c0a0892505260d6c07c897702d208dc117809d143e1a7a07cc49f058203e41df82e7075e0e1a07cc40307be03e4082447d89a621ac033847d0a2f1b34279c1410b8e171459d87c1175e1d1c12485ed0b3212d425688691182143432983f109df04ec1c7815089a7178423e86cd175e1d1c3e082490bda166450d8a0b095212b4240881288fb225c5d7874708fa2cec3b4447d81720d9c1f583f916ae21aa22ac1ab03790bc627a84e709a500661d684b7052e11dc5a7847d14ca156422a801901620d842fa83ef07ee0bc226dc5e1038d030644b892906c20d9c1a3834901820d7c269c16d088512fe44b892914dd1216505886a8037007400d822a87ff117c088433d85a6170a187c17312c10036187800d07fe210419e883f090a23a219ec33d16e5121627f84be87ff0cf41d0c5d910790c3e187833d801a0cf442087cb011220ca19ec00d042e1592140c4830a8a07e445c406587fe02d2006c00d0b760cf428b8065093a174c42084a104ea149c186851d09b6298429284d30b160b0c2f08396801b14f441f85170742040428b833d093a13bc03a8089011a14c4006854b04ea0a021d0c53b07410e361f883810de90cf65d08739090a0cf4124827b0f650cf65d0838d100a145c279833d09de0cea279c4850a2e0e3440284cd17421ce441c84ad0af615342a584e30a3e125c60d826e892f12b4228857b0d961b343578929092e25dc0b488c2890b21042ed848489df259c0a844858a2e0e3440284cd06760b3c2a584d903010e365d087390a2e14ec2c3838d107e0e8624285ad0b5e13bc03886f4871b0e343d982490af620e450d86cd12521b2c45882c9074220d4019845100ca1dec2798b390ba605a442088f90b1a0e5c3e682070b3e13dc1a1889b0721161e2f0838d0f661ce4124857b1072286c36588b1095a1144032877b0fc6259c3ad8531003e1f340a8820707a301f421a438d874220d42ca82c90066288451f8003014e0f445c48099013e0e321d0c3a10b0e09ec4204587874216162ed80a68acb174c41f43a190721ecc29e82bd074215ec1248a1b159a1b2a29ecba10e7114c6032883f0b6214865a9813b0b8d145e187826f107a176442043d9840e169429082530c760f6433b842c823f047408f8442861f178c41e42ef85fe100a034c397070d0196032851700d104f60f681e7010a07ca034c185048207b40148085027a01a2032c531107e177c41e85170aca01942a4830f1101019617a8a7f0a2e14f4032818503ce12743e582ee8acb20f417a851714fe15142a6830f0a7b22dc0f545318a2e17141de85cb0b5a16bc37a85db0701145e298883f0a1a145c281883d0dea16bc2e385398bc60fc2298c5d3108214b62f0826e8a270efc000450f829e01ea27ec3fb000113c60168a4e89df142c5cf4485907a17142e3814109f6121225fc5ab0b8e050424244af86760b8a0f9c1f300f50b3e26682ce895701540dc4493829e1cda246c02d0d7112161f886f489030cec21c446f86760f8c21c445386a20f5c438444f85520c944ca844d870a0f5c329417b869e127c160876307c605ea225c4fb162d02ae08e80ab026902d625080b488931c1438a4447915201ca222c2010c960892088c48109060a4c0b48b1d06cd01ae0358110888701ac448443580d610d2144c06b051106a603581a8864301ac57c431f80d6184218ec06b0bdd0c46035865e85e301ac33942b180d618520e0c06b13c901ce0358072806f01ac01b403580d600d20b1c0bf12761e0a016c1c1005900c637c81ad12fa0b0a016c163005a0ef42d785ad0ad200440098031090213242ec8a468383058c5728070823317643c240a7829e1fc2016c3bd0b5e15a44f0802d145a120c2ec84c90f45) (ReplayFast.packedGroup 6 0x23945fc41b38366176c3c486010b91003e3b5826b06b6003c46642ab836609fc2ed8789055618043c342ab8bc209fa102c205124a239434c4203869e03dc55582b2836706cc101426b8ae6081408341b383661842102c2ab01be0dda0d9c5ab0bc610ea036c1b30f1201b43c280938bc609ba036c1b30f1201b429d860080db06cc3c482050f0e17842ef878504d608143c385e10bbe1e140d9878900da024c02082de81270aa415e87870bc2177c13f81190f0a131c4ca806d06761b6c18385070082024a15ec5ab0c2a1e142f1833d0232160a15ac4ad096a14d43c2420583661e2415a82bd0f0a09d410287870bc21f2c19f8616857b081430842b58c321db412387750cc212cc2bf85990dae236444f82b502921d2405b85f0856b1724102c7750cc206cc3c486190eda091c2bf895d0e9208142cc86d711b2227c05b872709b60b4c2f18600840b1e2425b84b909661e043c281cf040906ce2e9878703660ad43ba84b7097212cc3c08785005a13c4460840508f50ad625482b5057a1e0425a878505a3176c24042bd855214fc2c185db02310ad625884ad0f0a18543c042b3893e10020d9c5d30f0e0f9c15985d30f0e0ad436b88d903650ad630c876d048e15fc2ec85990bb61e141c9812506760cf40e38001141a184c39341b38ba61e1c30c876d048e227c05481b30bb617642fe42b38ba61e1c1f387750ba61e1c090c00b0b5a171a036c3bb06760e5c03681210cae0002094c34f07720dd208cc27f08a5043e2c183f10c6d04264f585e90c660ad449c40e784fe039a007c77b0c56003c1a985ed10490296475864b0f0d002e54986190eda0b6439382490afe002c3c08a1b0d9622c416481090efa199c05241098c321db412480ed119e1992052c2830772053418985ca80170424052876f001618643b682d90e4e0924164857f021e1dac09487870bc2177c14187850efa0b0c08c8532825318643b682d90e4e0924330857f12961e1425c85990dae236422c895d0e91043e4b4800b0f0e043c06e83790ade0d4c1a887910db60acc244410f8f0e002c16c87270cc21784141877d021e002c3c380a50bc21b6c1a885b5074e0de454581291321043e23586190eda09242bf82b30c76166436583a3021d0ace2838634814b0294157c2770f11086e2f187848233049c1d186ca8017002c15740a186a20ee41fd87ab01421f9a005c00b021302943c4410784262eea052c5d30f0e011e278811880170d4415982930c321db416c87270cc216d400580a906de011c0528575013a086c34c876f04261dac07080fd07161df4076895d16261092052c3510c321db416c872704921984164857f008611840198699156a2a2c3be842b01da0af44ff8126808f18643b682490afe1dc437984a10b1a12cc3be80ed057a1a2c0ce819f02121b2c36b86d50bee26c4301866b0706041c168834b008e111a005c2b305b21c9c310800b014a128408486510d95042630c876d049215fc09340a58c321db416c87270c420ee43be85b506a20e9c1f482c9058609242bf832f0d321c04052876f06ca081c084804311621b2c093432f8c321db416c8727049215fc230836503fa059408488b10d96049c2f941098c32157c3b6400b8b6a0d4415982930c321db416c872704921984164857f079e10dc2c683e917c20aec0198109014a1a640b2800b0f0a12e4197836918350b6616c87850c22136e332811905b30b2429d84db09e218043c485db05b2155c50685ca8ccf176c332c9690f11136e26d87868cc30edc1d985f08cbf19243c3465787ae1b6a328c6190eda0ee416c877d07461c9a325c5e1029119262f0864384de1a02087c10f0e2d18ee3c084a9021e122a31bc02d0b8d18d62ef87848c5b176c3c4462b92e21daa30ec3b1075217c230cc27b0b0a1e2230bc49d0a95185627884c70552105c20289950db5184e1fd83a50ef910061dd84008c23177c3c3447b941a1b6c20b85c285070ee455742238ba61e1a102c7890a0a29dc59e86da840717643c4401b844611ec3158203040a006c141460f882e1b6a0d9c56b0b5a16bc41d81b30db518062d58969162217122fec2d304fe0cf43108a0c84cb118c13245f588c205522f8c1c70e4d1006160840111ad17be03c8c268bdb106c1b885c98bc21e1a2e0c8e501be1a622d1c02d0b8a171c204858389fe2e522abc4050b5e0d442c142df84fe133419d82cf0a960b7c60984d9107511261dc844884ab133412a44af8a2213fc00843c98ba61e9212ac057079212ba127c24f0aae09522cac5e30791162e02081ac8b0f176442d455d84f614c22acc5d3102114f642384858bb21212298c5e30a4b176c4344517848e1faa281c07909b2216430e406987720d3c2c68068818f132c06344f386a60a3a275c17f031e0052269c96f0b8913061c083f1148d044607d81110952190218ac1990952147c248849f062911fe25482c516be0efc260440d8bb605220acc1590e4a092407689630d9622c420687090e9510364d281590e4a03b412489630d9622c4467874f0d9a225c2ed85b10b8e0fac206847f177d125e3a582cb921e24943598bc1059511f619d8542883308444f34303831e0c0a1d7c043090509863c586c30e990086130826d0fb600843b4431b8936053c21c833b00f612ec0d5831b0e160b0a10cc2150431))) (q (ReplayFast.packedGroup 6 0x2fd2023c34f079d007630c876d048e0924083876a801f1d24002800f0ef619243c380470ed6034c39380b9003a0c4c3c085e3005a134a023c00f0ef61d2400286490f0e011c12f876f0b62030c03083130bc6134a030c0050eea19243c383ad0c321db42bf810f129e1e02007c74900c21e1c023800f0ed6097c3b785b10876178c553812080c3011c136876b001f24942e08899046d001632f806d000a1df403085db00d61dec007876b0be218643b6857f048e0e642cc86cb11621052036c0610bb6043c3c084a9096a12b416f40618f12018403682b5021e1e02036c061000a1df4035877b0c321db4007876b048e01b41f583230dfe1d22036c06b16ae1dea030c78900d61dec033800f0ed623a42e38061081208d2030c061008d01ae007876b008e10fc2ed878912ba01863a4825f04ee1dba007c00f006f08dc118821512e1003e002877d0c321db4054892501a61704393877b003a09242ed878912d20fac14e4005800a0eec1e187270c921e1c007876b02ba00141df862d000a0eec3bd83c30e4e1d2405c86490f0e18643b68249077e15fc3b885ab11d225a40bc81410f9609dc23582b5080601f43b78783121a305c10386cb053e14d44588434801f00141df8047001e1d2412f876f0bb60aba007c12d000a0e4c1dd877b0c921e1c1e18727077e168c3c0800f056a18b2007c0bf0c321db40ff86490492011c2bf87710de61e0c0b186cb0d9a05dc0b788b10caa225c1f6800f015e22ac522865904e2298c21185db0f1207fc3e58707047a096403e81ef006d003e30c876d0afe09243c186cd1252225c0ff81630d9602fc324878707d6172c27186fd08e20d7427b859b0b8d001632f800f0ef618643b6857f00da1d24052872704920ec405c8179000a12b43c186cd112e01841a1856b1586171a030c0610b8a0ef42ed82b280c3138c03583bd0b5e0182035c00f0ef601b43a480a50e4e05e40028451095a18643b6857f04921e0c366892908f205a423b829f0536225c36b86030d9602e41d880470ee21bcc07b876b03fe05bc0828a2506c609bc1f7806b0f11041630c876d0afe09243c186d70c061b2c35780b907620b243b886f3050e06a40cc8785021613345d940f78ef61d2405c83b10c321db4124801d0b8e050411784030ace04141ef89fa800b003c0368749014a05e423580470c32127c160846301ee1dac12f876f02561c8c002873700aa0ae2095c5b10ae60d541ab87b1025503de160849f05d208bc118897106ae03da0bcc781021e30ac10d40a580da1d2402387b50ede097c069876a80db05243fd85db04fa1e22030c5d91419003e030800f11d616b42d780a4801f011c030800f04422c4c3b7806d0b7216dc052cb230db501b605280618e920d3c02380610ede097c102876a80c301842d8865e80c31d24030804704da1e1c5b785c5087e101411a406184d61daa023c179044601b43bd861d02f218643b680610ed6091c2bf804706961e141a881e30eea0aac44286cd0b3212b416842ab80c21dac30c876d048e01b4155877a83c701843b586190eda011c123806d0ef615fc1b484b703c61d221a8c34b0f0a01843b586190eda091c036877b0afe12a426685990eea1b5c1b488d906c90d2e2ec8178808f18643b680610ed6091c036877b0f02011c36b88d91736168c3a440478f0205e430c876d00c21dac123806d0ef615fc2cc84a9008e176c2ec85a307d60e041f8896f0e921b6c06183fe82f318643b680610ed6091c0ff806d0ef61e241a5877d02f21d245a3826e82f301b43bd834b0efa01843b586190eda05140bc872686971e2430c876d00c21dac123806d0ef615fc324878700ce0d2c3ba83ad06a20e5c1b487491736221436689d10b3202d425c878486d318643b680610ed6091c036877b0b4605143c089810e4d0d965cd874886a3178c30c876d00c21dac123806d0ef61e141a886d711b20aae5cd841105550d4612389bb13a212a425b896f0a4d0d2e32487870c321db4030876b048e01b43bd857f04de0ea41a5889f0bc622143c286cd0a6a16643e584ad12de301a1a5c0610ed601b43bd80c3017e0aae3a481450e4d018632f806d020e00741558061065f178c4b742ab80da041c155801c80c301b43bd86190eda041c124801d02ba1d2405c8313059204042bf8061096a12b43c28a0d0a6a16bc27785c680c30fcc05c83b10f06243436b829b053e180c318810b027201fc030860b0c190c4e23586190eda15fc3ba8945096e24320aec01d02ba102420e86db0b5a0af62e282358bc628320aec667003b1dec1d886190eda09242bf87710de6043c3c082b309c600743ba815d143605a4366889712522fd400c80a90e9208d419183d2803b1dec08787810566138c00e86190eda118c15e82d9096a0b7e240878485b30ec4124857f0f061b2c458823d03fa25642ad42bd820218643b680e501da1df41df849f058212f41748357100608ba00ec6190eda0924110857f0ee21bcc25684510f061b2c36688b1125225dc23b8169003a08bc0fe823d047603a460442b380e2172c2e283f10b5a1b6a087c10f005a1712083c72701a7243c4b88237045e034c08342ab91d218b2036c1b300d9048650685c50b9616b4307406d80da1dd409086430f0d04861698120801716b4005406d80da1dac155826b84d6) (q (ReplayFast.packedGroup 6 0x97c11285fb0dc2167c1fc85bf09c6191c45d829907620bec1b384a9052611cc29f885a80530a64014849b02b900a618981cd0e86092441e80290afe216c120880f00ca0a642318313039a1d0c12482d70eca20f405c80290fae081c2bf826f04ce0afc2e385690ac216b429b82bb058208a442442bf87d6130403c84d90aa621245348a9f0abd099e2e285cb0b5a1302120c2d70eca02e41d88a1b052e1b3444b8bf506ce138c1f583f90b96219a0e6c029038d0196137884680530a64189883d0752176c3ea88690afe0b5c3b28067039a01943a1849b08c602e4124885b129e203a00ac7d705ae1d94131826705da00144338215042609040c28015004600a415f84e112110a6616888690bb60b4443483130afe20f40e3829905b21d0c3d1856d0492174c433802d0b5a216c16284c1045e11443c185cb02d22bf216cc7d706260b4443485a5040e15fc41e82d70eca1fd438c81c70e860ec405c82490ba6219c14c87a30b8e0fac1f884c10b8a133c59784e317fa283416282d908a2098c3c180e90d961b3432a84f7112e082c1a3836705360a7c2214299907a0b4443487d705ae1d9418981c70e8609241d885d310ce02e414c85a50afe1fd438c825f0a2e0bec22c80eb01d20b1431f8647034622c432a86e511760014383817907aa082c24881c90b9e28f43498691115211d41884299907a0c4c3eb820705a221a42d28329068a0e642bf824904520bac14c86cb091e1662168c26f068615b42b382d70bc20b44433434b83f60d62168c5c70b220b421a1c83d05ae09bc1a187a30faa173403389e711d221fc60b82d0868720f413783a905ae1d941f985cd0fae0c4c2bf87f504be030c1238b9b17ee081430284e90c8e17841a3884913a2166434d862f1176219c40784a9058a12b44888ac1052600141a1874300ae0f0c172832d027204d4220805f00ba046c347842e8687030c12f82471736191c45d891107520fcc31784e90c4a193410388e30272005c02d84348653071c3a143138f7a09ec2c2886885f703ec17d43098bb609ec43442fb84961164443878285db0b5c3b2826304be001443f87a285d32d7c162861a85bf0ee448a42d78292203429241cd924a243c43081cc857324944728bad039b2ef411b41a3805a24120b3c467034607340b341e583ca001201fc03f0e510a260a08288810f15bc4c58086856f00343cc42b585a613c44248325101d01b615c82b70b8e0f7c15b82ab00da0ad43a380b516f50ae615b82ab056a1d1c13e87fb05720b42036c2b70b8a171c1ef806d0e860ad43a385d10a820192036c2ab0a76164403642d18b8e050420142b9924a23944988bb5046d0ade2d58747056b176c15542b3855609ec03642af840e13da143c28707390aae143874304de250a143c287142e171a143c28709f60e044ab85c4853b06344d5428787e20a1a148c3ad0c0a2742143c3810f9d06560ca83fd138109c613f887084d728ec00242618a1200120cdc19b0e0d09660cc84aa838b148c0e284d6847b132459a4235894216ac184422d87ea06ca114c34501da17e41cd867483831b940e082ed063a116c2e7869515660dfc21640e1813a0382111c01300120044146421b88ca0a42102c20104be2d1a0c4c1890009078e2a5830d00eb0d0456480750116056e0ad81ae836706cc1c0841283672944191875882f3081c4bf403f87260ed41d2879b07621e641db879302f206a43d382d3069e17643d1833b09fa00fa0d4c2d3155e16341cb88d705ae00020bcc3b5079209bc3d3413f883e0012018c031035a0ca2095c4fb1705043620b89cc80cb23a4492812b12d20c5c0ae810d0942019411b8231031615c410a828d05fa131428c410d84f624943e5827d035e3012032c065045e062c4b4813f0b5609ec4748317124a15dc31c87cb04fa027c0a78c05035e15d420182291189019613d810d12d204fc0ae812b045a287c11682150ace22244b488e9062e24942d582fb01c60a3417e82d306da239c28c806504fa06bc0db415d924a06344f388f50ae208545ec828b090d04ae1208941022601543e5412181ee0982087c4e30b89041e2288297053606a2082c24b048e1c94001874c81271764049876881ef092412384970e49037622c8b76811b09cc053827b000603e43a387db0f4e03ec06e82810ed209e43f8808d0df612a422c824b1839037613d85eb014d034e05b886e81830ee446b40af89ce13d4188406189ea139c44b84b7052e1fb4060400f801e002c030895d081a204a052c17f0be901b62ed874680c30184007406b8b7a2c943944061887e176c4ad400b8016003e0a387cb081a2102005c00b001e05143ff85bc801f0524164800e803b12e42cc400b85920524005800f803a256c00780dd0bb9011e1bc804706f5007620d89b701ba003e20d86370b960adc475400b8292001400585e30ef1002e4ae8b6312da12dc61088850d9a03ec4dc4005800a1dd400e800f0cbe01b419180610ef6002c21d40618cbe0074007806d0646172c271810f0f0201ac00287750c321db42bf835b00c205743b5406d80d6007432f800f00da1dac0d9815c80db197c00e800f00da1dec4ae862c80db01ac05f865f003a003c00287750c321db42bf85a30f02286c03086cd09c6225c59585ca80d70294393406194361b3444b83b7017e) (ReplayFast.packedGroup 6 0xa6428384f9089a194c133827302021f04050842910990afe125889f057d0b1644f87db057f09cc3e04271815a204c12580fb08d6286c36b88d904e2096a158c24b113e0a1605387c082f70ee41eb814c815b0d6c14c824b01f61ff439082c906760ac442f84cd057e0df40bd84ad08a2166436586d70d9a1abc46c8929015a006c0b781770bd2198c1428a1509290afe13f833b0532092c07d82bf0dae099c30188d9109a0a6412584290f8208ac0858169008a0b8c2c581b8857f0ac442f82b98b320ad6256846e856309fc19d84c705520c1c08c844f132a194c02085070a550a6608083b5074a0ec43f2884d10820a64263844e853304043f283b5076221041d2884d02f6217c19d81490ed209c432288a3099a0b3c38d854b09c601ec0fc897702d206da138c49301b9099e05b825b82921da2129c1ff16a9045608a8486848b02fc122844482b7056c0de423d8afe092445940b1869202c41b14107853e041a0d1c5ad043d00be2b7809f005e0a3a002c1a30009075e11e8004801f075c007400b83ae002a128c319000909060eb8b1284772f54002413d827a001211ac63d000904ee0eb813a843f2d04002421d83ae2fba0fec1d7182507be213800483db140400241eb881e00120f3cc0d0009078648f8004839f281c00241cd969200120e5c1d7043907060eb8ae0837721fc002419394fe00120c3c193000906164a9800482cb231c002415f920600120aec9090009018e031800482af072c002412583ae146a08ec1d70a39045e0f5800481e3145400240ef83ce0012051c1ed0009013628680048063061c0024015830a0012003c007009a219c2d88015042221fc2904015802a176c0184015800e1e8c0268867002a2d4a032ca1b052e242a00ac0650e860134433800703c220f41d8801504e61ef40ff82d70eca02dc124857f0b62028c1f88bfd141a253c134830f101e12a415f40a3800e01345b78866802b013400a886680cb1ed4003404d800e174c50e403190d209dc003402987a21cda00ac0070b6200543d18b97042221fc47c8bbd0136096c10e84df16a5005600382730f7a0b5c3b2827710d2176c1338b6f09c60fc45fe8a0d04d20742003c007002a0c243de401580ca1e8c12380fb0062005400380290fae0b5c3b2804d01460ed42f08459016e176c2148867110a21a442486cd0b560d3c2c68c1b024e15d4162880f08be214419240a3800e028c298404d800e17842988867009a028e4448742809b01943d1824701f600c400a800700521f5c16b8765076a116405b888508521094366884901ca16641a7804d046a2d7a032c2b9005100c6014811d05ae1d943eb87bb000e0054032880f076600c43de80a30e8609242f088670052116405b85db110a10a443486cd1092286c093885b039e29dc5238acf0dbd00563eb82d70eca097c00a87a2814703c40034065805203bc03280a3024a1d0c02b8116824b00c43de80ef00ca08543d182470fae0b5c3b2825f014602743dd8573000e00a41da8459016e10a444288490d9a01341dd859916860b12077c15f00621ef410987a3048e1f5c16b876502ca1eec0fe800701de1d0c02b81b481df097c1da8459016e235444280450d9a30040dd4065806200a415c821e80631574003c0650f7a09ec00380290062203c13f81250f4603bc25482e9168629c41a984ea824b01943de8007147d00c603287bd04f6001c1648031147e1e8a003c0650f7a00a4003827b023a00c643485790fae203c001874305ae1d941258459110a1b3450d812710b61174018400780ca1ef4014827b024a001c5d687a301de12a417482710ade261c27940ef80ca1ef4001874305ae1d943eb8459110a1b3432288a3049621a42bc82c9005216641d280ef0c35001e00182d7124a001a092c0650f7a09ec01482d3108d01960148065023b0ae43d1411b831a1fda032c06505ae1d9405b832880cb0ca43eb8207048e0b5c3b2825f044a18fc458802900ca21a408d855f1091046e1a7839705be039428b40658fae081c12382d70eca097c1128645114618fc458857f047200a42e685a503e2233c21880e510920ee41a78065076e203c25e80ef901e21241a783b9108e165c15a82d3024a216c2e1837308a22aea032c34f077206642e68225110a1b3431f86e50b32211c23f82d3062a0c942e7842b0f5500a63eb82d70eca1fd438c883d062608e42bf8207053200a43d1825f0186091c112863f0c8e22c432a86e51176019407783b105f6298c1ea811b023a055c2d281f1119e10c40cc80e510920f6423f83150b9d055e38c88690bca1ba4158807d0f950476103823b03de05e412885e50aaa169c37483050639046e12382070186097c112863f116215fc531898505f6191c45d862f07e624444bc8139059a005c03f80350096066c2f340ef8e8603bc078c5db023503be3a180290f4620f43eb8313040e091c16b87650186097c11288850d9a191c45d863f053215fc3fa80f110920e641a2891b07aa166418280ef0237222443440ef8caa22c42d281f1119e05e455981ef02ae03bc23684d5038103c63a180290f4620f43eb8313040e091c16b87650186097c112863f0caa22c414c837d111221a42d281f1119e05e412981ef0342046c08e80f080cb178419480290f4620f43eb8313040e091c16b87650186)))) (q (q (ReplayFast.packedGroup 6 0xb416980b3101e040423080e100ae1764002400f94b60ec4007809a802704140028559020a00141da82f300260bda070c449069e04a432780e110b104161da826e81cf12d425c885d01ce204207cc3fb0a2503de05c80b70f3103ce00980e387e22a52059c0130b5e10ea041c49d0a8500661d6889712520062026c17505e1004e026853b00260b4c2788083096612b45fe82cf1015020e00982d3009a12a446084810b9614ec28580e313d9004e026853b01662304079850b13da004c0048011051a12dc34b8255010503ce05988c1009a12a4167854d091a0cdc33d80e3896e269a059c04d095214ec25984ad17fa0b3c2a6880b066e02cc4d3404d95c6013205ac0c3048e227c44389d0816713ec17a845f05cd027e32a817880e302e41ea406187621e0c05f8190809b013403085c50b9601c42b6832305a600240088231038e038a030c04d00e21afc030824b048e0aac0018a2880c3013416789a700220024009826f000a15e403081c7050e1b1409386cd112e0b3c4d385bb0b96085c1f581b305a60e3433d80b90bfd0186026849d0a8a12ec287404d84de00142858009038e0a1c030804d01071274237850f029e016422a40618492029c58a404d8a1600240098011038e1b1429d89ed009a138c030816902e61afc11782370ada052421d80e280cf12b4030c57b15a90096096822c803b15c40128a128033018400c4017910e21ba002c00501f21e9c05a824703fe020c3a3801710d212d407d809f02c605cc00e80b300ce087c14485c6813f210400e80b301e50076041809e800b02cc0418747002e21a405a80f90f4e091c07d885f090a0ef400280f710820314007833d004213fc28880b70ca6227c08c888510261f94366801c81ef020c3a3801710d2121442f863701061d1c1d880f90f4e02fc00b8869090a217c00280b3016a091c1f583f10702236c329826909fe117c08840b3810602ca07ac2ad0b39032e154882701960d4c54340f3877a10ea01ac3c3093e00d2041c1c70bc221ac041885f0bc6085c00340838a6203cc42083a908d6178443580b501f21e9c12380fb0502008406183f30f6a1f6c102825f109a2e6c30286470b3222ec256888d01062442079c5e110d614c41de85c50896171a062c269001e0082059c0b30e8d02d614287c116ba02ce00b80ad8bc6001a050c3710041027e3a380170a79026e016841b04d5024e1d480c307d902360a48021812602343b485d30ece00843ad809b0b8a171c27d8b5081371d9c010875b0b5a2f445a88bb6811b09bc2f080210eb61d9c56f8b5112d101fe24e830c80d3084c53a405780d20ee40d48032806b118c02b826501ea1fca010c0210ece177c01a8765093a00843b3807f0ed209d42a587cb0bc20cfa03fc9a50043008403f82730e99020e149859c80ff00d4010808d0e9607fc010807f12c61b5c46c86cb116200d413b87370e0e1da40cc809b044e05a42ec8765105e12743b081b902e6020c02680a2813702fc0a58724811b16c41268211172e23e4492819317d6027c04d827703961da42f78159093e1d7203fc07f01ee1d3203fc273004100c62d3873080431d3c046876901421d9405a807f0e9a0084090803501421d943a7808d0ed202d403f874d00421d2c4b186cb116207c40cc86b70ec200c424e8b19037a022402c815108dd008601a87510dde041412e80210d961b5c458865511b207c40bc820b018a02cc0e183dd034101fe0508765016a1d3c056874b020a01fa05ac185034601341288bd10b8902b6001803506b6083c51f81d301321b42050c99d011b00d42d5808d0127024c3b2408d816a25a42e2814107be2f9201ac0350ece174c01a87670a5a1da203fc25d04020d6c4b186d711b2000c1214035806a00b410b8637165e05043b285390eb100d62bd8761095a024c3b2803500fe1d2c3da8273020a1c94129816302e608ea03fc0350b62024c3b28b6f16a604ec11d4035806a029c2ed808c806b024c3b280350b8e172c2858bd0806b1d3407b89630d9a24a436b88d90ec2024c3b2874f006a138c02689770ce230840b487550e96248426681b703ee06ba01ac8e90ec2024c3b280310b7617141c785af0b5a05440d940318e9e000c165874d0e9603dc01086d711b23084026818511120e3c0f9813d022e00c44e34021848e258a00bc183002e00844358281077a1da413481e0802f028459f82810ed202dc0508299049603ec3fe8721030218fc3238885015a22c4313862f11761b34420874111c62fc4488859907e60e545368143059a005c09c807f009600d430486070bd2187c0cd80f2830302dc1258459058902b61de824b01f6191c44286270d9a1664056885f149e141458b89931182049c40940ad85021da40cb80b7049603ec0808a1b095a204c2c987c104060e7c42640a18142210414c824b01f602b442f89811026060444286cd0571060605f82b0815b028442080bf044a1f6c15f81810142210412588850d9a02b20c0c4c910260cec167854b09f206042378812844b0284420824b148217ec3708225059e138c282886b0b3e244c12d4225849602844208a41110a1b3440980ad93a20c6a050c24b01f602b4409827110be02843ed820104ce089444286cd024e0c6a168c337181d0286050827110be13242a6833f0e6d0286138885f015a) (q (ReplayFast.packedGroup 6 0xc39f40f58342152c19f823a81db177c42d40e78bc216ec0a78203047503460c5817d0d4102861e4809d8bb6025607980878bb2001a041c571144601be10a898280a7110c08f85a9114100d6001874508b209cc3ec402f90ba00d40f480431022132c081884b0afa00bc3a283a500a620fc30d87bf049203b42cc86cb136203444034053898606343d2861b004a05e43df403590ba010c40884cb005e06640d381ad0f7e00d4425809d00a61d14076806f107e130c1548987014206340d882e509e61e9404a80a90105014e0d681a7005e021c0298229038e1e9441f8b87028902762ca81ad0f7e0664017874501da01bc41f85e304fd01be3a282490afe01ba01ac85d005e00d42f183be806b06b43df80350e8a092402181a701ce0b042bf8199014212f441f80e500df1e0c36588b1047e0bbc10387a508321f62017c4b5096212e442e80431022178c0f4874500de06640d381ad0f7e00bc3d2809d0106212c24f83bf0582039c1c385d90231039e1ab8303051d028626181b1171d020e12483a50105027601787a503d21d142f180b7017e20fc05080e6810703b431182ee805f12c40f4806f034e12e440884b510ba010c254853b031a04e40a183af0d8e08540c38233024a00bc26e80830ae900d607a803480df12c425a885d008612a425c88110206212c2f1853b0e8a21f43d2861b004a1efc09b883f00de0aa4052898704fe039c11a86c709e62d0c10e809d0106060a09bc24b00860564068c2bb0602020e2ec819a80a706940a186c6804f24945e64025840207fc3ec82730f7d006601082ce802303cc3fc871d00420fac013883f002206842518579004a00641678810803312dc1d68019120d00460798027107e11ac3fc871d00420fac008857903ca20440ec84b7075a0a5c2cc86cd112e24a41b08367068e0d24026835e802303cc013883f00420fac0f28811096e0eb414b815d109604dc2b58197032a00441858082804f03cc1c283d714a2128c1124021804e03cc18b8021041a0344528402781e60084106853b016621740e680fd00a6138c1f5881103b2028401387a504d205cc0a881c70e8908362e980fc80430f5c07e805309c60fac079853b03f6174c01381d904c2008418d41fb846e07ec28740fd838a143a008c011044604640c9838707220f040d980fc80ef06a42874021902202cc3d2802104d201da0fbc07d04750766408885d107e12dc1d68297097e1b342cc854f0aa22a6a0aec57d068a23f42cc41378232064c00240df8232064c06040d189b208da03bc3eb07ae008441f80c30521009e0e385d301e6014c06f8221004e0adc1eb80a10b020c5c271853b0e8a1c743fc80b310ba204452881cd001e126422880671436007c267816d0d961b5c36684930caa18c449487d9124611dc2d28295023e01dc276820c80ef03cc249892302d20fac53580a9026e0764127402781a201dc264818d1066009c10d407781be12641ad815d01be160402984e301e616642e986cd00ee217206fc49d01bd06063a2885d1022166405c86cd112e06020b3c0d1046d057652d83ad0e65037e068821e80ef01dc40840d189b2150418b80f301bd014e18b80f301a2150426c805301bf037c0db81f90a1d014e06884d90a82029c079806b00a608b40d0405383f600f40ad80530475034605380d1044d037e0c6811d00290346068831701e6143c1e3854b03ee0572068c31701e60bfc04689190796029c0e3806b046e037c06882fd042605f40b3850e8477071403d4237899a0cec2a540df89ba0bfc053831701e60f1404681c7123201ac06f818b0466159c00285d30e8a09243df422d8ba608a63df82470f49089e0e3806a844b127410fc3c70a95086e2a581bf067e0162108c7f104f20cfc01e854a82bb1334568811d006e044c0ae420d8ba61efa101c5d310b9074e0cd8569032e065411182c68013080c0d0819b077a001427282030342066c0e2807b041a230400482230022086c0e9420d8a160ce42a44205936e105c2028a43025617120e5c1cb0b95080e2ed80f283e70f8c61441e587c611f20ebc34b0009074e24e82c6825b04b4205402187ea0082031c0630041036e06d8020828f051c0104145828a0082067c0cf0041072e20e80208247048c010403d8b9a00f20e4c5cd087900162e88004838b09f400241c3886e00120dec4a7000906e613b8004836709ec00241a98a5e00120d1c5290009068613a80048337128400241978b6a00120cac5b30009064e2c680048323163c00241858776237a030c0fb00c1060e26e850283030eb45fa40e78962039a0bcc3a5047905662c4822882a30edc576412187e604820a6c4570389013e264804e824f15ec09340d186a603420a5c24b1301052600a81e48287010c0ca40b388d602ca09dc26103ad003e1db800e8273132c14e413581e6001a065c8870655021e04380ca825304d409c805d023d048605c813882330e5c002411791120012005c0b7017e002c01041118bb6174c079885c80e701cc18f88a90392083412b41058fe20cfc2a640e185b6151a059cbfd1696219a04dc409004100960128020813303cc4084057880e0082009c15d13860792007c00f020a0012007c559076a296c08087e10726004c169814d001e00b41a7864f0252015c36280990f560fec257833c80af) (ReplayFast.packedGroup 6 0x15401c803f0f4a20fc0308745049603f407d805500ce1efc01a86830dae257c60d8811095a164c06f403591b200d2033c7f90e3a178c0038067095a12dc02d40678756092c1f981ff11a2047c06180fb0b3224340b186d70d9a1b5414b816f11b2180c44b869d0212042c1938093009501863d283f30186000c114806100ce097c0dc80e680cf178c068805b000d01861d483f3018603ec3fc871d095a166448686cb0d9a0a5c35788970c5220441b1816902de041c06c8006807f03f400583bd0bc60462012c3df03ad006e1e8823a80130024056400b803603f405680250016066c0b081a1093a02d42a2830d0a96047411d81d301161c0c03c81bf0586062c10c82fc804b03f4012801b124d009601f801b001603f402a80250496178401dc03b0e89009613481730bc6001c2f0805b004a12dc1d986a480b7068405a8810807f006c07e8145007e092c5be403f828a006c02a800b01fa02b40b9803f0bc21d1401281b9076a03b4352403f896e00c201dc003045100c60d080b51105006e00580090206001a005c0550062002c08b80fd015a17840d987bf002e00e42bd84ad16fa0ed42f087f90e3a08e412485990dae180c00d800d00ce138c01d8811095a114400f83b50af609242cc80610d9500ee02d803f06a600ea033c3b50af612b412485990d9617843fc806702ea018645881f700a5016e26681bf008a0144085806f111d006e124857b076a12b42cc86cb1162298c36a869d0d9a225c36b86310c06098c1f980b9024201841b3805d00ce05b400d4053840e10d201fc4cd0a8a15340d4815b008a0b7416d8ab9021500c6005805501fa045c05683bd0b8a13ec01c8031076a0ef42e284fb095a06cc27185c7124a08ec0e28089035e06d436c816900ce09245ad87ad01ca0032018c57b03660ef42e383eb0b8a138c0a0872f0dd601b43958b810f9e24942b38193176200341f2822f0e7607040b4834500621cb201cc1470475002e08b80fd00aa002c493857b095a17843a2824b18361b5c46c8c21002f06e43ec400b81fa02b402a80fd022e002c00b8729007206cc5924039836603f408b80550016005c394803f0f16016c271803916a61e3201cc4f509c615ec2568c1b0daa1a7436688970dae180c36588b10f1e0ef42288a6300c21e640868039099a1e4c00f805302da0492030c3f31202307c05c891100e2042c14f80af0095016e02a80fd022e002c00b878b0af61ca42568c1b0daa1a743668929112e1b5c301803f0f1e1bdc4bb816d02ea081415b80f707e6240460f80b107da042c19385e90095014e10382630dae18c436586550f1e1bdc25285c30d7e0fac26780ab00a500e62a284a50071006e13186cd112e1b5c31886cb0caa1b3c1f9812101720a6c03881291156016c0a68072802f15ec256801b076a092c05b80170b31006e2f1800704d20ef425682b30e56297c0e883b31762138c399810d094a133408887ce8017002c05683bd003500e60d186be803726dc2e2809b0255002e2bd84ad08a205cc08783b50496306c03086cb0dae1b3406286af11b224a411580390016006a087c173077a0acc2de8b55021e0974062872d07522194033410f821e0742099c33314a103962288901052e1a0c33f8631114623b423b81df03ba0482040c0e50309012e3048691009610bc0408440806311442568a9b053e0a6c10389770d461aac01884f7117616a405881250885018612584ad00ce138c030411983c2001a081c5e301f9037e06f8054809b1d1441f80b90ff21c7402a88110302013457d40ed84821f62073c65d0f19037e25a800681a303ec25b83ad0c8103361cc857d0b321b3444b829715e204cc0ae40c985561d1202ac0cd00a902d60f9823a80ab040c0d987b901ce015403bc077046d015607380ed01921e7c123805510ba03441368119113e2214366880b006602d421080df1071046606880c90f3e02dc479873e81bf037c42240ed893a03d2073c05501da2172068c08d019b01542f0885c80ab033402a883901a2039c55485e317f9015602a81b30f71015608b873f01921e7c08c80d1049603ec11c84110bc6221442d86cd0012306c25484990476071402a815a8233034406480e70f3e0464134832e8233039c064879f027209743e981190a762ff404d8b6e82330464068413981a20cbc0734125833a082208fc0bf086629a2088c1a30a89039e55080e710722b6433d84170b860ef42c380e710722b6433d84170b8604441de40e781ce03362ed80cc81cf04943dc8ad90cf6072c5a987d3077a170c1f58381061603243cf80e7075203243cf825f018603ec08f412581921e7c56c867b03962d4c3e9825f018603ec08183bd0b860fac1c0830b048e0ea408fc6050bc616644fa885a820704442c340e78496040a064c0e710ba0324068c14f047603360798586819303240668925161e08c410a86a0819b249406640c98232044408f80e710ba002429d81250d06180c1de81b30b8a171c3dc8bfd124a10141f08231045e11a441c80d10aea03240c9873f108a04de1248c1e824b039c42e81190a76002408f8111077a17142e38bfd07d610141f08839124a08c423480a90aea2efc0c98844823f0444073885d0ada171c29d85c517fa0f7c1078213042a159c0048005035215040d780d1036d04662f1885a8207))) (q (ReplayFast.packedGroup 6 0x27c1dd801500121d143d280b7076a004c2ed81930bc6219c0558269001610940a98080804f0084063400b8d8204b2004c08d028a0024005401b832e01a2004c01300420024039857100cd002e00580198bb606ca005c027001601ac00c8005075215ec00985e10e3a1fe43a287a50f7e1f6405f87a90482290412285db0bc618fc323884b000e22c445d8a6307da00ac03280610d8e006c059854501ce068c099401b800a0d5c0478a410c8e22ec31f86551162065c0e181230476006c1f4870700fa0fac0cf80bd064100ae009823b04b21c1a00cc0270026035400c85e1005602c4528402b805602b406a803901de028c0ab806300f500ae17f80ad000a035400980af007203bc1c481d500de07d407040278bb606e2005c00b1255006606a8013009a0062005c0a50bc2009c0058b5100ae02642f180b28017029400a80c506f201842794005813a0014005850e801b00e4006400980e60224492821501260a2a002c0090009006600c803a8017066c0de800a801b01e401580a2801706ac05d4005801a027400585e30336010c43381a1093a01fc0e98545000a0b1c05981c30585002e164800b0062219a04ec09d019103b601b80068193174c064809081d302dc19540c98bb60322048c5d910cd0006563800081070244000402f81060002005c00b005d007600e8000816702cc00040e794220002072c9f90001038e20c800081bf22d400040dd85a2000206dc115000101a6034800081b3046c00040d583120002069c13b000103460e78000814b029400040cf965e0002016c02d0001033610b8000809f013c00040c986360002063c155000103160638000818730ac00040bb8d0a0002021c043000102e64198000816b07bc00040b183da0002057c1eb000102ae0f38000814f21ec000409f864a000204dcad1000102664c98000812f2d2c000409397b20002044c8f500010216278800080f304fc000407393ce0002038c165000101be0af800080db13e40004067890e0002032c17f000101860c7800080b70ab4000405580160a8a028c507000101360788000807f120c000403b8916000201cc261000100de2648000805314140004021831a000200cc2a70001005615480008027132c0004011915e0002006c5df0002001c24d85d30bc203d2005c46b0003004c046800b001a00042b28001001a002c07983a0801b00fc0e3800b0192003412485d9026a00ea006c00d003201540058579038e032405c80210052004400a40298762019200ac81101c6227400a40218042004600881fb000d005600a813c80430fac0e380c901720ec40068019001615e402a8021002212dc57d813502d20604271813c804300a44084019807e071c06480b9001a015401b804d00320044003803901e60cec4cb8021039a03e4425811f126604bc3df4019806e004400380390676265c27180f30ff21c740e3804d0192015405387bf056a07fc1fb83ef01720ec4005857900aa1e0c00c86cb0dae1b340bb816f11b2225c49484110dfa04c41ae8471012e13dc2d08442809b03240538b24806f071c06480b90762002c2bc8055009a004401c803704960192026c1c7019202e41d8800b0af201541f783f70022001c01c803701e6092c0a584b7052e286c38e87f915f6033406a86cb0dae1b34053817702de15541a486e50c06225c49487bf088622a419384d10d2628f42e74039826a1e9201bc099101d0006008800080530f4c0dd4027819e036c36340018016174c00381c701e6003401387a500aa1d1405387bf03fe000440884b7005200dc24e800d009a05ec01c81cd10d9013619b8438807303cc0bd8a508053015407987a50e8a092c3df800b0af2204450d86d711b21b2c45887f9005100de0bc884a805302340ff8055049602ec01480dc800303cc05387bf001a009c3d2833b011a09fc16780b70042073400083fb10960e9455b4027804e00da00fc05105c1006612581630762156a006c00d00231764005400d807e001c00980f3007600e4009801f02c201540798019001a013440884b709261f640308249040e00440bc884b07720d3c40f401f802603cc005803900320034026881100c2003c249808d12461f643fc871d00aa1144256801f007616942bc8249040e16640bc86cb1162195402d88cf041622841ed80e90699013600980f30072002c19d8237059e059c13f81fd09b2000441d828303910066009849301e6023449187d900c20064237803b00aa204414b84b701720ec4080800b0af209243c1887703021b2c0ed809e8033004c046806101e6124c3ec803b00aa12b422883b106b6002c2d2810101e615e412482070f0605e4365884b0dca261427b8347009a0cec11b8019077e147c373800080c3004c0e380c880b71694157403f8ba6002a01cc00b002600e43d180f3079100e600585d3007e00e400980070192092c02a800b0af2034c44286cd14361914451817301e6204419d8055059e13342718977087100fe00981c68077029c3df4039811a004e2ed800b81fa17840058039002a06e411d813d010a02240a484df002500e601f80610f4a00e4125803a807300fc03080390f4a019c02d86d711b206e406e405b80ce015401f80610f4a03ec07e8c1b143612b402d80de80cf00fc03081170e89018600580fd077a2aa415e403f81fa) (q (ReplayFast.packedGroup 5 0x3400080090042039404d8037017228fc00b80230a96022c02c40018002071c0058001801e003400880010f7e00b406685c7019e050451480150025000600780fd0bc60014008800f001a002400e8007096603343a28249004203b404d819903c61a2c0d4884b000206bc0c9803f00ce0a9404b805106d6006a008c5df000e003405c800d0012044c044400f8bb2004400c800f0f7a03343df400f8032003a00ec00910220334407400f800a16040068009000e033440887450966038c04d800f04921f640cc833503e1006600c85d5002100662ea85d7001a0024003802101da039404d80b9002e086c011801d01bd005e00f80048023003448780210012001c076804f0106019c053828b01ae036410980da801b003407e85d9001a071c008800701420064002800d01e60024076801700d6174c40887450f7e02dc0658126803300340464017800a08440368104802300340e38005000e003400480330022003c3f08733075a03b406980d50e72037406080e507f61f3a008c0a1001a174c002800701e615ec00488110e8a12cc125816b015e02d4149832d05aa0114038400d8bc6176c0d98025001a000c00685db000e001400480ed03c606a440d400d8032001400680090fba15ec0358011124e220c25985990dae23642f0874501d21efa008c00500d6003400487dd0af6176c493888304a612cc2cc86d711b2001c00885e10e8a26d41208016802301ac4938009001a220c2ed85e10f7e001441f87450ff200243ee857b0966166436a866b0dae236436588b103721f6412e8961113e05a40b880a901ca014c17c804906620a4c023400d80220d6c00640118faa24ac01c800901da035405a801101a20d02006c009001900960028009000e03b401480850a9a0c2c03a400d81aa001c076800c8027001417f802480130024009809501f900562b380728027178c00380c30013004c00a8091001207ea00fc1f9007900562ef80070ba6002403b401381fa0026004800b8bb6045a004c005001217843a2800b109600540208013004200bc57f8233004e02a441f83cd07e629a43418603026e1efc2ed8191054203fc363805b003d009e01080a5004e158c2b485710aee08ca00ac00b0bc21d1442588730f4a002400a883f07e6047c1ca87bf006a1a0a00ac7a50012005400c87be802b02dc2148269015602b2005c5e10016004c0108aff0bb608ea005c01900121d143d280b704960ed41be82c90f7e07fc005883f07e6176c2f18015065609a4323842511aa272431788bb0d3a03ac1a3812106ce017402f804b0cb6015200ac86700120354057802b0526193444b89108017) (ReplayFast.packedGroup 0 0x2000c00081b3010e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446896 : (runProg 6 (evenMask 217) (s2446896,get4 s2446896 0) p2446896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  intro h58 h60 h64 h84 h88 h92 h94 h96 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u95 := (R (R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96) u128 128)
  have u79 := (R u95 (R u80 (R u71 Z739 71) 80) 95)
  have u16 := (R u80 Z758 80)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s2446896 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4103,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1242 57),Z2358,Z3338⟩,⟨(R u7 Z341 7),(R u95 (R Z1605 u79 79) 95),(R Z2588 u122 122),Z3713⟩,⟨Z546,(R u101 (R Z1904 u69 69) 101),Z2786,Z3914⟩,⟨Z895,Z2191,(R u57 Z3010 57),Z4011⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4120,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1288,Z2377,Z3428⟩,⟨(R u65 Z424 65),Z1734,Z2643,Z3769⟩,⟨(R Z621 u5 5),(R u37 (R u7 Z1973 7) 37),Z2807,Z3937⟩,⟨(R Z940 u20 20),(R u60 Z2231 60),(R u57 Z3116 57),Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4139,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u95 Z1384 95),(R Z2457 u16 16),Z3564⟩,⟨Z458,Z1799,Z2679,Z3833⟩,⟨(R Z703 u94 94),Z2059,Z2886,Z3955⟩,⟨Z1023,Z2256,Z3192,Z4049⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4158,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1507,(R u121 Z2523 121),Z3635⟩,⟨Z487,Z1868,Z2748,Z3876⟩,⟨(R u65 Z847 65),(R Z2138 u58 58),(R u121 Z2935 121),Z3974⟩,⟨Z1098,(R u101 Z2307 101),(R u64 (R u60 Z3276 60) 64),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4107,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1251 57),Z2365,Z3352⟩,⟨(R u80 (R u71 Z365 71) 80),(R u37 (R u1 Z1678 1) 37),(R Z2592 u122 122),Z3722⟩,⟨(R Z571 u16 16),(R u101 Z1932 101),Z2792,Z3922⟩,⟨(R u84 Z903 84),Z2218,(R u57 Z3015 57),Z4016⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4124,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1313 u58 58),Z2381,Z3439⟩,⟨Z440,Z1752,Z2647,Z3780⟩,⟨(R (R Z646 u69 69) u79 79),(R u101 (R u71 Z1999 71) 101),Z2834,Z3942⟩,⟨(R u84 Z948 84),(R u60 Z2235 60),(R u57 Z3124 57),Z4034⟩⟩,⟨⟨⟨Z159,Z4143,Z159,Z159⟩,(R u60 Z1404 60),(R u80 Z2474 80),Z3570⟩,⟨Z469,Z1818,(R u84 Z2686 84),Z3854⟩,⟨(R u96 (R u80 Z800 80) 96),(R u57 Z2074 57),(R (R Z2909 u88 88) u128 128),Z3961⟩,⟨Z1032,Z2264,(R (R Z3209 u94 94) u122 122),Z4054⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4164,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1517,Z2537,Z3656⟩,⟨Z496,(R u37 Z1879 37),Z2762,Z3890⟩,⟨Z864,Z2145,(R u121 Z2939 121),Z3979⟩,⟨(R Z1125 u88 88),Z2325,Z3319,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4112,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1268 121),Z2369,Z3384⟩,⟨(R u1 Z389 1),(R u101 (R u65 Z1704 65) 101),Z2601,Z3752⟩,⟨(R u80 Z577 80),(R u101 Z1936 101),Z2796,Z3927⟩,⟨Z907,Z2222,(R u121 Z3039 121),Z4021⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4130,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2409,Z3458⟩,⟨Z447,Z1757,(R u60 Z2652 60),Z3786⟩,⟨Z662,Z2029,Z2843,Z3947⟩,⟨(R u84 Z999 84),(R u60 Z2239 60),(R u121 Z3138 121),Z4040⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4148,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1469 u31 31),(R u57 Z2490 57),Z3578⟩,⟨Z476,Z1842,(R u37 Z2703 37),Z3861⟩,⟨(R u80 (R Z806 u79 79) 80),(R u121 Z2096 121),(R u57 Z2921 57),Z3966⟩,⟨(R Z1072 u69 69),(R Z2275 u124 124),(R Z3258 u128 128),Z4058⟩⟩,⟨⟨(R u7 Z316 7),(R Z1524 u32 32),Z2551,Z3666⟩,⟨Z515,(R u101 Z1890 101),Z2768,Z3898⟩,⟨Z881,Z2161,(R u121 Z2943 121),Z4003⟩,⟨(R u71 Z1167 71),Z2339,Z3325,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4116,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1277 121),Z2373,Z3401⟩,⟨(R u65 Z415 65),Z1728,Z2618,Z3756⟩,⟨Z599,(R u101 Z1940 101),Z2802,Z3931⟩,⟨Z917,(R u60 Z2226 60),(R u60 (R Z3076 u58 58) 60),Z4025⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4134,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1341,(R Z2430 u79 79),Z3500⟩,⟨Z453,Z1763,(R u60 Z2664 60),Z3805⟩,⟨(R Z678 u16 16),Z2053,Z2858,Z3951⟩,⟨(R (R u84 Z1019 84) u88 88),Z2250,(R u121 Z3150 121),Z4044⟩⟩,⟨⟨⟨Z189,Z4153,Z189,Z189⟩,(R Z1473 u31 31),(R u57 Z2503 57),Z3601⟩,⟨Z483,Z1849,(R u101 Z2729 101),Z3866⟩,⟨Z833,(R u121 Z2109 121),(R u57 Z2926 57),Z3970⟩,⟨Z1082,(R u37 Z2291 37),(R u64 (R u60 Z3269 60) 64),Z4063⟩⟩,⟨⟨(R u71 Z332 71),(R u96 (R u95 Z1584 95) 96),(R Z2563 u58 58),Z3707⟩,⟨Z529,(R u101 Z1896 101),Z2780,Z3904⟩,⟨(R Z885 u20 20),(R Z2168 u122 122),(R u60 (R u57 Z3000 57) 60),Z4007⟩,⟨(R u71 Z1174 71),Z2348,Z3331,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1244 57),Z2359,Z3339⟩,⟨(R u71 Z361 71),(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122),Z3715⟩,⟨Z548,Z1905,Z2788,Z3916⟩,⟨Z899,Z2194,(R u57 Z3012 57),Z4012⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4121,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1310 u58 58),Z2378,Z3432⟩,⟨(R u65 Z427 65),Z1735,Z2644,Z3775⟩,⟨Z632,(R u37 (R u7 Z1974 7) 37),Z2819,Z3938⟩,⟨(R u84 Z944 84),Z2232,(R u57 Z3117 57),Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4140,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1391 u92 92),Z2463,Z3566⟩,⟨Z459,Z1813,(R u84 Z2680 84),Z3835⟩,⟨(R u7 Z716 7),Z2064,(R Z2906 u128 128),Z3956⟩,⟨Z1025,Z2258,(R (R Z3205 u122 122) u128 128),Z4051⟩⟩,⟨⟨⟨Z287,Z4160,Z287,Z287⟩,Z1508,(R u121 Z2525 121),Z3644⟩,⟨Z488,Z1869,Z2753,Z3879⟩,⟨(R u65 Z849 65),(R Z2140 u58 58),(R u121 Z2936 121),Z3975⟩,⟨Z1102,(R u101 Z2310 101),(R u64 (R u60 Z3281 60) 64),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1253 57),Z2366,Z3353⟩,⟨(R u71 Z367 71),(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122),Z3724⟩,⟨(R Z572 u16 16),(R u101 Z1933 101),Z2793,Z3924⟩,⟨(R u84 Z904 84),Z2219,(R u121 Z3036 121),Z4017⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4125,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1314 u58 58),Z2382,Z3445⟩,⟨Z441,Z1753,Z2648,Z3782⟩,⟨(R (R Z647 u69 69) u79 79),(R u101 (R u71 Z2000 71) 101),Z2837,Z3943⟩,⟨(R u84 Z950 84),Z2236,(R u121 Z3132 121),Z4037⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4145,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u60 Z1410 60),(R u80 Z2476 80),Z3572⟩,⟨Z470,Z1820,(R u84 Z2689 84),Z3858⟩,⟨(R u96 (R u80 Z801 80) 96),(R u57 Z2080 57),(R (R Z2910 u88 88) u128 128),Z3962⟩,⟨Z1050,Z2267,(R (R (R Z3210 u94 94) u122 122) u128 128),Z4055⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4167,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1518,Z2541,Z3658⟩,⟨Z499,(R u37 Z1880 37),Z2764,Z3895⟩,⟨Z869,Z2152,(R u121 Z2940 121),Z3999⟩,⟨(R (R Z1126 u88 88) u94 94),Z2329,Z3321,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4113,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1270 121),Z2370,Z3385⟩,⟨(R u1 Z392 1),Z1712,Z2610,Z3753⟩,⟨(R u80 Z583 80),(R u101 Z1937 101),Z2797,Z3928⟩,⟨Z908,Z2223,(R u121 Z3040 121),Z4022⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,(R (R Z1338 u92 92) u122 122),Z2411,Z3477⟩,⟨Z450,Z1758,(R u60 Z2655 60),Z3789⟩,⟨Z671,Z2049,Z2850,Z3948⟩,⟨(R u84 Z1000 84),(R u60 Z2240 60),(R u121 Z3142 121),Z4041⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4149,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1470 u31 31),(R u57 Z2493 57),Z3579⟩,⟨Z480,Z1843,(R u37 Z2712 37),Z3862⟩,⟨Z811,(R u121 Z2100 121),(R u57 Z2922 57),Z3967⟩,⟨(R Z1073 u69 69),Z2276,(R u64 (R u60 Z3265 60) 64),Z4059⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u96 (R u95 Z1580 95) 96),Z2553,Z3670⟩,⟨Z519,(R u101 Z1891 101),Z2771,Z3901⟩,⟨Z882,(R Z2164 u122 122),(R u121 Z2944 121),Z4004⟩,⟨(R u95 (R u71 Z1169 71) 95),Z2342,Z3326,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4117,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1279 121),Z2374,Z3408⟩,⟨(R u65 Z418 65),Z1729,Z2633,Z3759⟩,⟨Z602,(R u101 Z1941 101),Z2803,Z3932⟩,⟨Z928,Z2227,Z3105,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4135,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1363 u31 31),(R Z2432 u79 79),Z3505⟩,⟨Z454,Z1765,Z2674,Z3820⟩,⟨Z685,Z2054,Z2859,Z3952⟩,⟨(R (R u84 Z1020 84) u92 92),Z2251,Z3158,Z4045⟩⟩,⟨⟨⟨Z261,Z4154,Z261,Z261⟩,(R Z1498 u94 94),Z2511,Z3620⟩,⟨Z484,Z1857,(R u101 Z2732 101),Z3868⟩,⟨(R u65 Z840 65),Z2117,(R u57 Z2927 57),Z3971⟩,⟨Z1083,(R u37 Z2294 37),(R u64 (R u60 Z3270 60) 64),Z4064⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R u96 (R u95 Z1586 95) 96),(R Z2565 u58 58),Z3708⟩,⟨Z535,(R u101 Z1898 101),Z2781,Z3906⟩,⟨(R u84 Z891 84),(R Z2169 u122 122),(R u60 (R u57 Z3001 57) 60),Z4008⟩,⟨(R u95 (R u71 Z1175 71) 95),Z2349,Z3333,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4105,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1245 57),Z2361,Z3341⟩,⟨(R u80 (R u71 Z362 71) 80),(R u37 (R u1 Z1672 1) 37),Z2590,Z3716⟩,⟨(R Z569 u16 16),(R u37 Z1910 37),Z2790,Z3919⟩,⟨(R u84 Z901 84),Z2195,(R u57 Z3013 57),Z4013⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4122,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1311 u58 58),Z2379,Z3433⟩,⟨(R u65 Z430 65),Z1749,Z2645,Z3776⟩,⟨Z635,(R u101 (R u71 Z1988 71) 101),Z2829,Z3939⟩,⟨(R u84 Z945 84),(R u60 Z2233 60),(R u57 Z3118 57),Z4032⟩⟩,⟨⟨⟨Z141,Z4141,Z141,Z141⟩,Z1397,(R u80 Z2465 80),Z3568⟩,⟨Z460,Z1814,(R u84 Z2683 84),Z3839⟩,⟨(R u96 (R u80 Z796 80) 96),(R u57 Z2067 57),(R (R Z2907 u88 88) u128 128),Z3958⟩,⟨Z1027,Z2260,(R (R (R Z3206 u94 94) u122 122) u128 128),Z4052⟩⟩,⟨⟨⟨Z289,Z4161,Z289,Z289⟩,Z1509,(R u121 Z2529 121),Z3651⟩,⟨Z493,Z1870,Z2754,Z3880⟩,⟨(R u65 Z851 65),(R Z2141 u58 58),(R u121 Z2937 121),Z3976⟩,⟨(R (R Z1123 u88 88) u94 94),(R u101 Z2311 101),(R u64 (R Z3288 u32 32) 64),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4109,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1254 57),Z2367,Z3375⟩,⟨(R u80 (R u71 Z369 71) 80),(R u101 (R u65 Z1698 65) 101),Z2594,Z3733⟩,⟨(R u80 Z573 80),(R u101 Z1934 101),Z2794,Z3925⟩,⟨(R u84 Z905 84),Z2220,(R u121 Z3037 121),Z4018⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1322,Z2404,Z3446⟩,⟨Z443,Z1754,(R u60 Z2649 60),Z3783⟩,⟨Z652,Z2011,Z2839,Z3944⟩,⟨(R u84 Z952 84),(R u60 Z2237 60),(R u121 Z3136 121),Z4038⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4146,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1447,(R Z2482 u128 128),Z3574⟩,⟨Z472,Z1834,(R u84 Z2692 84),Z3859⟩,⟨(R u96 (R u80 Z803 80) 96),Z2086,(R (R Z2911 u88 88) u128 128),Z3963⟩,⟨Z1062,(R Z2272 u124 124),Z3211,Z4056⟩⟩,⟨⟨(R u7 Z306 7),Z1519,Z2544,Z3663⟩,⟨Z503,(R u37 (R Z1888 u5 5) 37),Z2765,Z3896⟩,⟨Z871,Z2156,(R u121 Z2941 121),Z4000⟩,⟨(R (R Z1128 u88 88) u94 94),Z2330,Z3322,Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4114,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1271 121),Z2371,Z3386⟩,⟨(R u1 Z398 1),Z1724,Z2615,Z3754⟩,⟨Z587,(R u101 Z1938 101),Z2798,Z3929⟩,⟨Z910,Z2224,(R u121 Z3041 121),Z4023⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4132,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1339 u94 94) u122 122),Z2414,Z3486⟩,⟨Z451,Z1760,(R u60 Z2658 60),Z3792⟩,⟨(R Z675 u16 16),Z2050,Z2855,Z3949⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R u60 Z2242 60),(R u121 Z3143 121),Z4042⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4151,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1471 u31 31),(R u57 Z2497 57),Z3589⟩,⟨Z481,Z1844,(R u37 Z2719 37),Z3863⟩,⟨(R u1 Z814 1),(R u121 Z2102 121),(R u57 Z2924 57),Z3968⟩,⟨(R Z1075 u69 69),(R u37 Z2278 37),(R u64 Z3266 64),Z4060⟩⟩,⟨⟨(R u71 Z321 71),(R u96 (R u95 Z1581 95) 96),Z2560,Z3699⟩,⟨Z522,(R u101 Z1892 101),Z2772,Z3902⟩,⟨Z883,(R Z2166 u122 122),(R (R u121 Z2945 121) u122 122),Z4005⟩,⟨(R u71 Z1171 71),Z2346,Z3327,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1280 121),Z2375,Z3412⟩,⟨(R u65 Z421 65),Z1730,Z2641,Z3762⟩,⟨Z605,(R u37 (R u7 Z1962 7) 37),Z2804,Z3935⟩,⟨Z932,(R u60 Z2229 60),(R u57 Z3106 57),Z4027⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4136,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1364 u31 31),(R Z2434 u79 79),Z3531⟩,⟨Z455,Z1773,Z2676,Z3823⟩,⟨(R u80 Z689 80),Z2056,(R u64 Z2870 64),Z3953⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z2253,(R u64 Z3162 64),Z4046⟩⟩,⟨⟨⟨Z264,Z4156,Z264,Z264⟩,Z1505,(R u121 Z2516 121),Z3632⟩,⟨Z485,Z1862,(R u101 Z2734 101),Z3874⟩,⟨(R u65 Z843 65),Z2122,(R u57 Z2928 57),Z3972⟩,⟨Z1094,Z2299,(R u64 Z3272 64),Z4080⟩⟩,⟨⟨Z334,(R u96 (R u95 Z1588 95) 96),(R Z2567 u58 58),Z3710⟩,⟨(R Z540 u79 79),(R u101 Z1899 101),Z2783,Z3907⟩,⟨(R u84 Z892 84),Z2170,(R u60 (R u57 Z3002 57) 60),Z4009⟩,⟨Z1235,Z2353,Z3335,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4106,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1248 57),Z2362,Z3351⟩,⟨(R u71 Z364 71),(R u37 (R u1 Z1677 1) 37),(R Z2591 u122 122),Z3721⟩,⟨Z570,(R u37 Z1911 37),Z2791,Z3920⟩,⟨(R u84 Z902 84),Z2217,(R u57 Z3014 57),Z4015⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4123,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1312 u58 58),Z2380,Z3437⟩,⟨Z436,Z1750,Z2646,Z3778⟩,⟨Z644,(R u101 (R u71 Z1997 71) 101),Z2833,Z3941⟩,⟨(R u84 Z947 84),Z2234,(R u57 Z3123 57),Z4033⟩⟩,⟨⟨⟨Z156,Z4142,Z156,Z156⟩,(R u60 Z1398 60),Z2472,Z3569⟩,⟨Z462,Z1817,Z2685,Z3841⟩,⟨(R u96 (R u80 Z798 80) 96),(R u57 Z2070 57),(R Z2908 u88 88),Z3959⟩,⟨Z1028,Z2262,(R (R (R Z3207 u94 94) u122 122) u128 128),Z4053⟩⟩,⟨⟨⟨Z293,Z4163,Z293,Z293⟩,Z1510,(R u121 Z2532 121),Z3653⟩,⟨Z494,(R u37 Z1873 37),Z2760,Z3881⟩,⟨Z859,(R Z2143 u58 58),(R u121 Z2938 121),Z3978⟩,⟨(R (R Z1124 u88 88) u94 94),(R u101 Z2313 101),Z3317,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1265 121),Z2368,Z3382⟩,⟨Z387,(R u101 (R u65 Z1703 65) 101),Z2597,Z3746⟩,⟨Z576,(R u101 Z1935 101),Z2795,Z3926⟩,⟨(R u84 Z906 84),Z2221,(R u121 Z3038 121),Z4020⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4129,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2408,Z3456⟩,⟨Z444,Z1755,Z2650,Z3784⟩,⟨Z659,Z2028,Z2841,Z3946⟩,⟨Z969,Z2238,(R u121 Z3137 121),Z4039⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4147,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1468 u31 31),Z2488,Z3577⟩,⟨Z473,Z1839,Z2700,Z3860⟩,⟨(R u96 (R u80 Z804 80) 96),(R u121 Z2093 121),(R u57 Z2920 57),Z3964⟩,⟨(R Z1070 u69 69),(R Z2274 u124 124),(R Z3237 u31 31),Z4057⟩⟩,⟨⟨(R u7 Z315 7),Z1520,Z2545,Z3665⟩,⟨Z512,(R u101 Z1889 101),Z2766,Z3897⟩,⟨Z873,Z2158,(R u121 Z2942 121),Z4001⟩,⟨(R u7 Z1141 7),Z2336,Z3324,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1276 121),Z2372,Z3390⟩,⟨Z410,Z1726,Z2616,Z3755⟩,⟨(R Z596 u92 92),(R u101 Z1939 101),Z2799,Z3930⟩,⟨Z915,Z2225,(R u64 (R u60 Z3069 60) 64),Z4024⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4133,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2420,Z3495⟩,⟨Z452,Z1761,(R u60 Z2661 60),Z3801⟩,⟨Z677,Z2051,Z2856,Z3950⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),(R u60 Z2243 60),(R u121 Z3149 121),Z4043⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4152,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1472,(R u57 Z2499 57),Z3591⟩,⟨Z482,Z1845,Z2722,Z3864⟩,⟨(R u1 Z823 1),(R u121 Z2106 121),(R u57 Z2925 57),Z3969⟩,⟨Z1076,(R u37 Z2285 37),(R u64 Z3267 64),Z4061⟩⟩,⟨⟨(R u71 Z322 71),(R u96 (R u95 Z1583 95) 96),(R Z2562 u58 58),Z3706⟩,⟨Z523,(R u101 Z1895 101),Z2773,Z3903⟩,⟨Z884,(R Z2167 u122 122),Z2999,Z4006⟩,⟨(R u95 (R u71 Z1172 71) 95),Z2347,Z3328,Z4096⟩⟩⟩,⟨⟨⟨⟨Z61,Z4119,Z61,Z61⟩,Z1282,Z2376,Z3422⟩,⟨(R u65 Z422 65),Z1732,Z2642,Z3763⟩,⟨Z609,(R u37 (R u7 Z1971 7) 37),Z2806,Z3936⟩,⟨Z935,Z2230,(R u57 Z3112 57),Z4028⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4138,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1365,Z2435,Z3563⟩,⟨Z456,Z1787,(R u84 Z2677 84),Z3830⟩,⟨(R u80 Z691 80),Z2057,(R u64 Z2877 64),Z3954⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),Z2254,(R Z3183 u58 58),Z4048⟩⟩,⟨⟨⟨Z267,Z4157,Z267,Z267⟩,Z1506,(R u121 Z2519 121),Z3633⟩,⟨Z486,Z1865,(R u101 Z2736 101),Z3875⟩,⟨(R u65 Z845 65),Z2126,(R (R u57 Z2929 57) u58 58),Z3973⟩,⟨Z1095,(R u101 Z2304 101),(R u64 (R u60 Z3275 60) 64),Z4083⟩⟩,⟨⟨(R u7 Z335 7),(R u95 Z1597 95),Z2580,Z3712⟩,⟨(R Z541 u79 79),(R u101 Z1901 101),Z2784,Z3908⟩,⟨(R u84 Z894 84),Z2183,(R u60 (R u57 Z3003 57) 60),Z4010⟩,⟨(R u57 Z1239 57),Z2356,Z3337,Z4102⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446896 ok2446896)
