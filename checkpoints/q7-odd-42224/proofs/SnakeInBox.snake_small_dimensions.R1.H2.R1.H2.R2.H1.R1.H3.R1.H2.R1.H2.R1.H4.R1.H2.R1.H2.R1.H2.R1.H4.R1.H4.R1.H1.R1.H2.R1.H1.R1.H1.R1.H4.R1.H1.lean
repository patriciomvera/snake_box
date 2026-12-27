import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2296097 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1107989974220062870) (lf 9372026984762365821102) (lf 16913129596)) (node (lf 15944596496403) (lf 1613893) (lf 1144052860462170336) (lf 15944596496403)) (node (lf 8117414157133615939732) (lf 121510330785941) (lf 3391869) (lf 8117414157133615939732)) (node (lf 1044931881915957384) (lf 1826911) (lf 13087703092) (lf 1044931881915957384))) (node (node (lf 13221666949) (lf 68723570810925) (lf 1126035161941164210) (lf 139652339056726)) (node (lf 117110136283269) (lf 8486466157489704943750) (lf 3490073) (lf 117110136283269)) (node (lf 106113677893777) (lf 9076798002144061571222) (lf 1597575) (lf 106113677893777)) (node (lf 16040468655) (lf 13134568226422339960868) (lf 126456051843126) (lf 16040468655))) (node (node (lf 92919001325701) (lf 139100905971885) (lf 16712016089) (lf 139654083887216)) (node (lf 7896026205551422750854) (lf 1925315) (lf 3195211) (lf 7896026205551422750854)) (node (lf 99517413499043) (lf 136904298930391) (lf 12886147096) (lf 99517413499043)) (node (lf 106114751733905) (lf 57731273498665) (lf 14362869846) (lf 106114751733905))) (node (node (lf 1302673) (lf 140200686117047) (lf 1720444884026638398) (lf 1302673)) (node (lf 972865490711134344) (lf 1712209) (lf 3457383) (lf 972865490711134344)) (node (lf 100617059377319) (lf 1810525) (lf 10469802012) (lf 100617059377319)) (node (lf 103366241173652) (lf 7449960491) (lf 2031811) (lf 103366241173652)))) (node (node (node (lf 1597573) (lf 34638576050203) (lf 13577312605488242360368) (lf 14227898452)) (node (lf 99516071190675) (lf 117111747322053) (lf 3252619) (lf 99516071190675)) (node (lf 10805829783) (lf 990910679573217428) (lf 3359103) (lf 10805829783)) (node (lf 102816082665643) (lf 9371954918371161129118) (lf 12080414772) (lf 102816082665643))) (node (node (lf 581639) (lf 106115557187757) (lf 827477) (lf 16644833376)) (node (lf 30238650343447) (lf 99135754527527676485861384) (lf 3424553) (lf 30238650343447)) (node (lf 8265006124671624773776) (lf 1777753) (lf 14228185172) (lf 8265006124671624773776)) (node (lf 1450033) (lf 1612345848116068390) (lf 139650191573046) (lf 1450033))) (node (node (lf 110511187435657) (lf 34638576148527) (lf 16980598971) (lf 110511187435657)) (node (lf 84628054252200188107210772) (lf 14832771277) (lf 3490135) (lf 84628054252200188107210772)) (node (lf 99517413499013) (lf 136903762043033) (lf 123155503644696) (lf 99517413499013)) (node (lf 12550840499) (lf 62129454227497) (lf 16107700336) (lf 12550840499))) (node (node (lf 82209907429036952849055752) (lf 9371810785588751483038) (lf 17114800369) (lf 82209907429036952849055752)) (node (lf 102815008792731) (lf 123709085556881) (lf 3285391) (lf 102815008792731)) (node (lf 127005875364007) (lf 139103053766869) (lf 138548935098396) (lf 127005875364007)) (node (lf 1499191) (lf 68727060930661) (lf 117661166649416) (lf 1499191)))) (node (node (node (lf 1597587) (lf 9224227824150620029098) (lf 2023635) (lf 138552693194836)) (node (lf 86321931657349) (lf 1630279) (lf 3211535) (lf 86321931657349)) (node (lf 12819095703) (lf 1761367) (lf 3473791) (lf 12819095703)) (node (lf 90673421238059478307651620) (lf 12986944728738600452128) (lf 138550545711156) (lf 90673421238059478307651620))) (node (node (lf 1630343) (lf 139100906021045) (lf 16712130791) (lf 16107044964)) (node (lf 100615985504407) (lf 7969930299079227113608) (lf 3424567) (lf 100615985504407)) (node (lf 15235063971) (lf 53332287348761) (lf 15436144742) (lf 15235063971)) (node (lf 62125695672337) (lf 9076870068535266394278) (lf 138550948364346) (lf 62125695672337))) (node (node (lf 24740957921293) (lf 69823216705567) (lf 1711436585126035516) (lf 24740957921293)) (node (lf 84122774184073) (lf 13758931085) (lf 3440993) (lf 84122774184073)) (node (lf 810742502202318980) (lf 136903762026649) (lf 16644243480) (lf 810742502202318980)) (node (lf 12282388643) (lf 136904835915977) (lf 13423370312) (lf 12282388643))) (node (node (lf 14027071633) (lf 12953559217) (lf 16980582641) (lf 14027071633)) (node (lf 981871590655615122) (lf 14698586323) (lf 3457393) (lf 981871590655615122)) (node (lf 89464347790445215167578120) (lf 139103053717709) (lf 16644374568) (lf 89464347790445215167578120)) (node (lf 1396149973036613654) (lf 139104127639725) (lf 138551887888456) (lf 1396149973036613654)))) (node (node (node (lf 11074084997) (lf 1548349) (lf 2056371) (lf 126458199326806)) (node (lf 117108257235077) (lf 98531217821735768159698950) (lf 3490065) (lf 117108257235077)) (node (lf 53328528744465) (lf 12617996333166656798742) (lf 12080701492) (lf 53328528744465)) (node (lf 6936768500368374268044) (lf 15101272273) (lf 116560447045686) (lf 6936768500368374268044))) (node (node (lf 40133852274697) (lf 106115557138589) (lf 16577781975) (lf 16644882534)) (node (lf 118209782145171) (lf 1679555) (lf 3227975) (lf 118209782145171)) (node (lf 24741763391493) (lf 53332287234073) (lf 16912539772) (lf 24741763391493)) (node (lf 132503030849705) (lf 9076870067985174806694) (lf 13423345736) (lf 132503030849705))) (node (node (lf 112711552966797) (lf 106115691405487) (lf 2089087) (lf 112711552966797)) (node (lf 119307280507017) (lf 1712335) (lf 3375461) (lf 119307280507017)) (node (lf 56628003282983) (lf 9150593986187843240136) (lf 102265050841116) (lf 56628003282983)) (node (lf 1482805) (lf 136904835670185) (lf 1597540) (lf 1482805))) (node (node (lf 10134659219) (lf 1614019) (lf 16980385985) (lf 10134659219)) (node (lf 88521223397517) (lf 8043744303020015894674) (lf 3252619) (lf 88521223397517)) (node (lf 128104447385737) (lf 9298167940976811344076) (lf 16644407340) (lf 128104447385737)) (node (lf 855784546461073558) (lf 69826572574827) (lf 1695844) (lf 855784546461073558))))) (node (node (node (node (lf 1106053) (lf 31339772813337) (lf 1974385) (lf 17047347326)) (node (lf 15944596496389) (lf 55530505183301) (lf 1144052859925168320) (lf 15944596496389)) (node (lf 8117414157133615939724) (lf 121510599237781) (lf 3416479) (lf 8117414157133615939724)) (node (lf 1044931881915941000) (lf 69825498701915) (lf 116560312827956) (lf 1044931881915941000))) (node (node (lf 13221798021) (lf 68723570810909) (lf 1024101) (lf 15033204832)) (node (lf 7822122132367603810436) (lf 1646665) (lf 3522841) (lf 7822122132367603810436)) (node (lf 106113677861009) (lf 9076770979996205891734) (lf 13422878792) (lf 106113677861009)) (node (lf 12819226791) (lf 1892455) (lf 131953610063926) (lf 12819226791))) (node (node (lf 110511187370117) (lf 139100905971869) (lf 136905708339416) (lf 16913465468)) (node (lf 1253401) (lf 1925339) (lf 3244363) (lf 1253401)) (node (lf 99517413531813) (lf 123709622509721) (lf 13087473688) (lf 99517413531813)) (node (lf 132503030800529) (lf 62129454243913) (lf 15033958496) (lf 132503030800529))) (node (node (lf 1433745) (lf 140200551866551) (lf 17114718399) (lf 1433745)) (node (lf 972865490711117960) (lf 62128917192781) (lf 3506535) (lf 972865490711117960)) (node (lf 127005338443943) (lf 53332555767837) (lf 126454307012636) (lf 127005338443943)) (node (lf 99517749035156) (lf 1630363545496281130) (lf 16913031292) (lf 99517749035156)))) (node (node (node (lf 1204359) (lf 1414164371881812010) (lf 13577312604388730732592) (lf 126458065109076)) (node (lf 117108257235091) (lf 117111478853765) (lf 3350935) (lf 117108257235091)) (node (lf 12819112095) (lf 972894631594852500) (lf 3383707) (lf 12819112095)) (node (lf 102815948431523) (lf 1843297) (lf 126455917625396) (lf 102815948431523))) (node (node (lf 1122439) (lf 106115557187741) (lf 827445) (lf 138553498501216)) (node (lf 47832447000599) (lf 119310502125705) (lf 3522857) (lf 47832447000599)) (node (lf 11208532131) (lf 53332287348821) (lf 14362402902) (lf 11208532131)) (node (lf 62125695688749) (lf 128108608413863) (lf 12886425658) (lf 62125695688749))) (node (node (lf 110512261177481) (lf 34638576148511) (lf 16846250171) (lf 110512261177481)) (node (lf 84628054252200188107210760) (lf 15906513101) (lf 3539287) (lf 84628054252200188107210760)) (node (lf 810742502202319010) (lf 123709622493337) (lf 10201366552) (lf 810742502202319010)) (node (lf 12148170915) (lf 57731139051561) (lf 2031808) (lf 12148170915))) (node (node (lf 9731940489) (lf 12953575613) (lf 17114800353) (lf 9731940489)) (node (lf 102814874558611) (lf 8855446076609906966728) (lf 3375473) (lf 102814874558611)) (node (lf 8486322024707295297670) (lf 121510733455517) (lf 139648446742556) (lf 8486322024707295297670)) (node (lf 34638441930791) (lf 62129722662957) (lf 13422592072) (lf 34638441930791)))) (node (node (node (lf 1597603) (lf 9224227824150620029082) (lf 2023603) (lf 139652204838996)) (node (lf 99516339658901) (lf 56630687899719) (lf 3244303) (lf 99516339658901)) (node (lf 14966579351) (lf 1540282755513507910) (lf 3506559) (lf 14966579351)) (node (lf 90673421238059478307602444) (lf 12986944728738332016672) (lf 139650057355316) (lf 90673421238059478307602444))) (node (node (lf 1122313) (lf 103916399599773) (lf 16712130775) (lf 2031716)) (node (lf 118208171548823) (lf 8560262138234951729288) (lf 3277113) (lf 118208171548823)) (node (lf 12013854883) (lf 48934106505241) (lf 16107233392) (lf 12013854883)) (node (lf 62125695639569) (lf 8781695141208057757862) (lf 139650460008506) (lf 62125695639569))) (node (node (lf 24740957888517) (lf 69823216672815) (lf 16980599005) (lf 24740957888517)) (node (lf 119307280507029) (lf 15906611405) (lf 3490145) (lf 119307280507029)) (node (lf 1368103) (lf 136904298930377) (lf 138548666662936) (lf 1368103)) (node (lf 12282388627) (lf 136904835915945) (lf 14228676692) (lf 12282388627))) (node (node (lf 14027202705) (lf 12953559201) (lf 16980582625) (lf 14027202705)) (node (lf 981886983952621714) (lf 14295916691) (lf 3482023) (lf 981886983952621714)) (node (lf 89464347826477860678565896) (lf 121510330736797) (lf 138549740404776) (lf 89464347826477860678565896)) (node (lf 105015642841239) (lf 139104127393965) (lf 139651399532616) (lf 105015642841239)))) (node (node (node (lf 13221568645) (lf 68723570860085) (lf 1859795) (lf 131955757547606)) (node (lf 117110136316053) (lf 127008023060679) (lf 3358995) (lf 117110136316053)) (node (lf 106113677910173) (lf 119311441649815) (lf 12214919222) (lf 106113677910173)) (node (lf 8707709976289488486540) (lf 15101206689) (lf 117659958689846) (lf 8707709976289488486540))) (node (node (lf 40134926082057) (lf 139101174472885) (lf 16577781943) (lf 138553901154406)) (node (lf 118209782210711) (lf 1794253) (lf 3342663) (lf 118209782210711)) (node (lf 55528357437477) (lf 119311441764553) (lf 17046757502) (lf 55528357437477)) (node (lf 106114751766697) (lf 1908841) (lf 1572943) (lf 106114751766697))) (node (node (lf 918828891648401540) (lf 106115691405471) (lf 210015244632158) (lf 918828891648401540)) (node (lf 720660063086346376) (lf 1695943) (lf 3391845) (lf 720660063086346376)) (node (lf 56628540153895) (lf 14967087323) (lf 12886179868) (lf 56628540153895)) (node (lf 99517816152213) (lf 1117024664621465800) (lf 15436636262) (lf 99517816152213))) (node (node (lf 10403111059) (lf 1630403) (lf 16712081633) (lf 10403111059)) (node (lf 121508719763613) (lf 1744981) (lf 3449251) (lf 121508719763613)) (node (lf 792726454291169416) (lf 9298167940976811344028) (lf 138550008840236) (lf 792726454291169416)) (node (lf 1107989974220161190) (lf 69826572574823) (lf 2031695) (lf 1107989974220161190))))) (node (node (node (node (lf 1204357) (lf 31339772715033) (lf 13577312605488510992464) (lf 117661971955796)) (node (lf 46731190542357) (lf 55531042054213) (lf 3195139) (lf 46731190542357)) (node (lf 8117414157133615890572) (lf 121510330671253) (lf 3473789) (lf 8117414157133615890572)) (node (lf 32438613270563) (lf 69825498701911) (lf 117659824472116) (lf 32438613270563))) (node (node (lf 188423) (lf 68723570745373) (lf 1024085) (lf 126458870415456)) (node (lf 1237015) (lf 99135754527527676485877828) (lf 3375401) (lf 1237015)) (node (lf 123705863905425) (lf 9076798002144061472918) (lf 1695879) (lf 123705863905425)) (node (lf 16040452263) (lf 1612349146718330950) (lf 16644489270) (lf 16040452263))) (node (node (lf 110512261111941) (lf 9298023808194401632412) (lf 16980599019) (lf 17047683198)) (node (lf 18143619768341) (lf 1053962173398220994) (lf 3391829) (lf 18143619768341)) (node (lf 95119098552453) (lf 136903762043081) (lf 116558433779736) (lf 95119098552453)) (node (lf 8855301943827497320592) (lf 62129454243881) (lf 1572964) (lf 8855301943827497320592))) (node (node (lf 927837191354318982) (lf 140200551833775) (lf 17114833145) (lf 927837191354318982)) (node (lf 32437539397651) (lf 62128917192777) (lf 3539303) (lf 32437539397651)) (node (lf 127005875314855) (lf 53332555702301) (lf 131951865233436) (lf 127005875314855)) (node (lf 846776247694688404) (lf 16040960235) (lf 17047249022) (lf 846776247694688404)))) (node (node (node (lf 1335431) (lf 1414164371881811994) (lf 16175194289) (lf 131955623329876)) (node (lf 99516339626131) (lf 918844288368394372) (lf 3449251) (lf 99516339626131)) (node (lf 10671579287) (lf 990909030104334484) (lf 3408255) (lf 10671579287)) (node (lf 129205167038635) (lf 12986944728738600517712) (lf 131953475846196) (lf 129205167038635))) (node (node (lf 1237127) (lf 103916399665325) (lf 696373) (lf 139653010145376)) (node (lf 100615582834835) (lf 128106595131529) (lf 3391789) (lf 100615582834835)) (node (lf 11476967587) (lf 48934106603545) (lf 15033491552) (lf 11476967587)) (node (lf 26941055115281) (lf 131407143526599) (lf 12483067962) (lf 26941055115281))) (node (node (lf 110512261243017) (lf 69823216705591) (lf 16846119099) (lf 110512261243017)) (node (lf 84628054252200188107194376) (lf 14832738501) (lf 3375457) (lf 84628054252200188107194376)) (node (lf 774711505958748292) (lf 136903762026697) (lf 126454038577176) (lf 774711505958748292)) (node (lf 12148170899) (lf 62129453998121) (lf 16913006716) (lf 12148170899))) (node (node (lf 11879456905) (lf 12953575601) (lf 17114800321) (lf 11879456905)) (node (lf 120409073885339) (lf 8855446076609906966672) (lf 3408241) (lf 120409073885339)) (node (lf 1384489) (lf 139103053766813) (lf 12886278184) (lf 1384489)) (node (lf 1396149973103861798) (lf 68727060930605) (lf 131954818023496) (lf 1396149973103861798)))) (node (node (node (lf 873787397950718084) (lf 9224227824150619963546) (lf 2056419) (lf 123159664394326)) (node (lf 117108525703317) (lf 98530627489893313900199942) (lf 3260687) (lf 117108525703317)) (node (lf 14966841503) (lf 1540282755513507862) (lf 10201653272) (lf 14966841503)) (node (lf 97318390292621) (lf 12986944727638820388896) (lf 12886392886) (lf 97318390292621))) (node (node (lf 22541666164741) (lf 139100906021037) (lf 16712130743) (lf 16912449636)) (node (lf 118209782161559) (lf 8560262142083443769480) (lf 3359035) (lf 118209782161559)) (node (lf 1351717) (lf 53332287332425) (lf 2031623) (lf 1351717)) (node (lf 106114751783085) (lf 9076843046387410583718) (lf 1572931) (lf 106114751783085))) (node (node (lf 95118293082253) (lf 69823216672799) (lf 16980353213) (lf 95118293082253)) (node (lf 88520954929289) (lf 14832738445) (lf 3514795) (lf 88520954929289)) (node (lf 30239321546787) (lf 136904298930329) (lf 139648178307096) (lf 30239321546787)) (node (lf 12550824099) (lf 128108608430249) (lf 14362894422) (lf 12550824099))) (node (node (lf 7674638256168252833928) (lf 869299194305052832) (lf 16980582593) (lf 7674638256168252833928)) (node (lf 1286173) (lf 14698602707) (lf 3506545) (lf 1286173)) (node (lf 92919941079177) (lf 139103053717661) (lf 12886310956) (lf 92919941079177)) (node (lf 100617327796375) (lf 1080994218401956012) (lf 14227767375) (lf 100617327796375)))) (node (node (node (lf 11074117765) (lf 33539064438813) (lf 1859763) (lf 16644751446)) (node (lf 99516339626117) (lf 7896134315035445444742) (lf 3375385) (lf 99516339626117)) (node (lf 106113677910169) (lf 9076798002144061571270) (lf 1572871) (lf 106113677910169)) (node (lf 8707709976289488437388) (lf 15772475619) (lf 123157516910646) (lf 8707709976289488437388))) (node (node (lf 84122371432581) (lf 106115557073053) (lf 16577650871) (lf 16644964464)) (node (lf 6715326495144419672198) (lf 1925325) (lf 3375433) (lf 6715326495144419672198)) (node (lf 95119098552483) (lf 136903762043093) (lf 98966247473176) (lf 95119098552483)) (node (lf 97318390276241) (lf 62129454243941) (lf 1695936) (lf 97318390276241))) (node (node (lf 918828892453707908) (lf 106115691372719) (lf 210015244632126) (lf 918828892453707908)) (node (lf 972865490711134356) (lf 1827023) (lf 3359079) (lf 972865490711134356)) (node (lf 100616656707747) (lf 14832853203) (lf 13087506460) (lf 100616656707747)) (node (lf 103915996881045) (lf 1080992019110232232) (lf 16107724912) (lf 103915996881045))) (node (node (lf 14161207443) (lf 1728707) (lf 16712081601) (lf 14161207443)) (node (lf 6936696433977169445004) (lf 12544200349672429617172) (lf 3219847) (lf 6936696433977169445004)) (node (lf 1044931881915957412) (lf 9298167940976811278492) (lf 139649520484396) (lf 1044931881915957412)) (node (lf 1107989974220161174) (lf 69826572574767) (lf 2031823) (lf 1107989974220161174))))) (node (node (node (node (lf 1335429) (lf 1405154423445291048) (lf 13577312605488510992432) (lf 123159530176596)) (node (lf 86321931657363) (lf 55530236715013) (lf 3227907) (lf 86321931657363)) (node (lf 6375858207) (lf 990910679573217476) (lf 3506557) (lf 6375858207)) (node (lf 58827831877675) (lf 69825498701855) (lf 123157382692916) (lf 58827831877675))) (node (node (lf 319495) (lf 106115557187765) (lf 1024053) (lf 131956428636256)) (node (lf 30238247673875) (lf 99135754527527676485877768) (lf 3408169) (lf 30238247673875)) (node (lf 123708011454617) (lf 9076798001593970114710) (lf 14227767303) (lf 123708011454617)) (node (lf 16040583343) (lf 1612349146718330918) (lf 138550679928886) (lf 16040583343))) (node (node (lf 92919001391241) (lf 1564735) (lf 16980599003) (lf 139654889193596)) (node (lf 84628054144109948558278664) (lf 14027432133) (lf 3424599) (lf 84628054144109948558278664)) (node (lf 99517145063557) (lf 119311441666201) (lf 117657945423896) (lf 99517145063557)) (node (lf 12282405043) (lf 62129454227529) (lf 15436611686) (lf 12282405043))) (node (node (lf 1187857) (lf 140200551833759) (lf 17114833089) (lf 1187857)) (node (lf 50031738724379) (lf 62128917192721) (lf 3457387) (lf 50031738724379)) (node (lf 127005875298467) (lf 68725987057693) (lf 16644276252) (lf 127005875298467)) (node (lf 103366241058964) (lf 16846282987) (lf 116561655005256) (lf 103366241058964)))) (node (node (node (lf 1335443) (lf 7010609527555859234970) (lf 2023651) (lf 16644735060)) (node (lf 117110136283283) (lf 954875284410613892) (lf 3547567) (lf 117110136283283)) (node (lf 12819095707) (lf 990910679573102740) (lf 3441023) (lf 12819095707)) (node (lf 1417261) (lf 12986944728738600517664) (lf 16644472884) (lf 1417261))) (node (node (lf 1368199) (lf 103916399665309) (lf 17114800375) (lf 15435874404)) (node (lf 118207768879251) (lf 8560262142083443769540) (lf 3359031) (lf 118207768879251)) (node (lf 12013838499) (lf 53332287348809) (lf 1106020) (lf 12013838499)) (node (lf 62125695672361) (lf 9076870068535266394310) (lf 16644522042) (lf 62125695672361))) (node (node (lf 7379454313395251101828) (lf 69823216705583) (lf 2072701) (lf 7379454313395251101828)) (node (lf 88520954929301) (lf 15906480325) (lf 3408225) (lf 88520954929301)) (node (lf 810742502000967812) (lf 119311307448473) (lf 131951596797976) (lf 810742502000967812)) (node (lf 12550856883) (lf 132506789404841) (lf 17047224446) (lf 12550856883))) (node (node (lf 14026940553) (lf 12953575585) (lf 17114603713) (lf 14026940553)) (node (lf 120409073868947) (lf 14430150867) (lf 3441009) (lf 120409073868947)) (node (lf 89464347826477860678582308) (lf 139103322218709) (lf 11275108392) (lf 89464347826477860678582308)) (node (lf 1396149973103861782) (lf 68726792429613) (lf 16644636744) (lf 1396149973103861782)))) (node (node (node (lf 10000343173) (lf 9224218816401005428890) (lf 2056403) (lf 14362116182)) (node (lf 99516071190661) (lf 98531217785703672605851654) (lf 3326223) (lf 99516071190661)) (node (lf 53328528777241) (lf 1540279456911376406) (lf 10470088732) (lf 53328528777241)) (node (lf 103915460010125) (lf 123710025212065) (lf 13087719478) (lf 103915460010125))) (node (node (lf 22541666230281) (lf 106115557138605) (lf 17114783927) (lf 17046683748)) (node (lf 100615985488019) (lf 12175328519692063703106) (lf 3547567) (lf 100615985488019)) (node (lf 24741763391523) (lf 53332287332377) (lf 2031751) (lf 24741763391523)) (node (lf 106114751783081) (lf 9076870068535266164902) (lf 1597632) (lf 106114751783081))) (node (node (lf 95118293049477) (lf 106115691405495) (lf 1139548160517701820) (lf 95118293049477)) (node (lf 119307817394327) (lf 647239) (lf 3539297) (lf 119307817394327)) (node (lf 30239724216359) (lf 136903761928345) (lf 100066027552796) (lf 30239724216359)) (node (lf 12550824083) (lf 136905372803241) (lf 15033983072) (lf 12550824083))) (node (node (lf 1234000593027235859) (lf 581699) (lf 16980517057) (lf 1234000593027235859)) (node (lf 88521223397525) (lf 14430134419) (lf 3539313) (lf 88521223397525)) (node (lf 97318121824393) (lf 139103053652125) (lf 11543543852) (lf 97318121824393)) (node (lf 105015642742935) (lf 1957999) (lf 819279) (lf 105015642742935)))) (node (node (node (lf 11074183301) (lf 68723570860077) (lf 1728691) (lf 138552827412566)) (node (lf 117110136348821) (lf 8486430125394151096454) (lf 3473689) (lf 117110136348821)) (node (lf 106113677893785) (lf 8191327264458147414166) (lf 1572999) (lf 106113677893785)) (node (lf 12819243183) (lf 15504007331) (lf 12214632502) (lf 12819243183))) (node (node (lf 92918464454789) (lf 103915996946589) (lf 16712130777) (lf 138554572243056)) (node (lf 7895918115861830975622) (lf 1794243) (lf 3424585) (lf 7895918115861830975622)) (node (lf 99517145063587) (lf 119311441764505) (lf 100065759117336) (lf 99517145063587)) (node (lf 106114751766673) (lf 57731273498697) (lf 14228652116) (lf 106114751766673))) (node (node (lf 9961593105864873607174) (lf 106115691372703) (lf 210015244501054) (lf 9961593105864873607174)) (node (lf 972861642219094152) (lf 1958095) (lf 3424615) (lf 972861642219094152)) (node (lf 127004935774371) (lf 14832853147) (lf 116558702215196) (lf 127004935774371)) (node (lf 103366241173668) (lf 1117024664621220008) (lf 2031683) (lf 103366241173668))) (node (node (lf 1220629) (lf 1859779) (lf 16711950529) (lf 1220629)) (node (lf 8117288054694580748428) (lf 121510599237843) (lf 3375485) (lf 8117288054694580748428)) (node (lf 1044928033423917192) (lf 9298167940976408625308) (lf 12886376500) (lf 1044928033423917192)) (node (lf 1107986125593821334) (lf 140203773452463) (lf 16912449615) (lf 1107986125593821334))))))
set_option maxRecDepth 524288 in
private def p2296097 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xec1e68172819310a43194001840a03340648037000101a61258249004a064c0c8805304120614243800100d106b60d68051032516de21685be8b2f11d423285ce8b03004c008800909e5157623a85408a87027404684fa8a77072c0a081de8a67072c28a452b839a02340f042a780760ce4153415782ae14aa298c013002213ea296c47508e6170a295c155000114960d7840a8953102c25484ee84ef0b5c24582768a4710c421986188a43043403d80c0837706ec13a451b863e0c8421c829885a7075c0ea82be859f0b4c167830c837f00fc03a41b5845206d40df825b00ca03a4107440f883e0c321d9c3b3081e0eda077c0ef057d146621d865a85b70b6c33040158a66005228bc52d0ab9145629c85428a17145428544fb8a6e13ea27cc51b09f113ce28f84f289e3146427844e78a52174a270c52b09cd135629884e08993145c26a44bf8a5e132225cc53b097d0e6e29184b885db0b6c1cd42c58a4a0b1213dc03104f50a8616d82ec853f0b6c150429d85b60a7214cc2db053d09de16b8276852f0b5c14b429585ae0a5213bc27705310a5e13b8296852b09dc14a42c58a420b12009c0130589002600482c48023004416240158bba00522aec5d70029150e2f180148a17150c00a44fb8bc2005227cc597002913ce2db801489e3160400a44e78baa0052270c5db002913562ae80148993176400a44bf8bca005225cc5d100290afe15f801484f709ec00a427d84fa005215cc2b9002909e613c801484ff09fc00a44b789f212e2255c4b70955126e27d84be80bf135402f449989aa132203bc4f300ed124e27984f087c713cc27040698a1601a203bc4e707c501a624d807680bf126403440258926017a000c02500010a3e345828e8cc309ec34b439b84f61ae2038c07107350a660148298852f00a414b429580520a52200c4350cc10e260e5869c85db09ec348404f8056013a16cc2d905d90bae16c82ea817f00b405f40c1805a030205ec02d017905ae017816a85bb0b741c442f984fa0be2146c27905190b7e16f8400854309ec150429d84f60a7214fc27b053d1bf61fd83a6842b085402f46fb807e05ea25ac50b09691be60de806489d3062c108449587020c72192c43d017607f216ac2d305aa066a18fc31f08220c9220cc43905360c9210ac4e90929083e10a8419041d1bde16f82db076d1aa60fe81fb01621aa237ac16103f51bce1fb845c86bb0d741ad831c84bf097c12e80648a0700bc01883b684cf0704281426584ca099c03246f1816a0382263c04700e90fbe1f783ed0c610dfe172840a86f70dfc15d837a891b02ac08b8315071e123426342f586460c9417a83888ddf072411681e48ddb0bbc19d83088d0b07fc0fe81a30d091bae0fc817503c51ba60f1841f061502a611c81e6814f0d5c1ec804d0565000605480a700011b9e1c083268dcb057433846e3815607ba36bc29307511b2e0df81b500c91a1e19c86d689470ce436544a18d0e1282247c48f09451b8614983a48dbf08ec04d81e08dbb05940fd46db80f20782254c4fb09511b6611d85ce8daf0b941ca46d5817207fa369c0b506451b461ab84428d8f01ec36342fd86c60cd414282fc8d9f191423a85ce8d9b02d40fe46cb822e00ec06640d581aa05ea09cc13902e51b2620b828906760c1a363c10d01e50a9e1e682e5054d1b1605a81fe8d87056c0f641518782056c0b7414b8296001c0a84679844e19e2360c0b100c91afe1f38420837306e403246bd81320c2a35dc3fb070a118235cc2a107aa0a7235bc1a5034206021cdc10907351ad612681ee8d670fec20246b1886e07f2357c18b042d096e12c825a8d5b0e1422f468d8d1a170a26ec1810256060a260c4c109b91aae1ec86a68d53058403246a7886a110a352c42d084e1842351c58f085a183a34ac6950b061a8621485888d2f00c434b469f8282079234ec1410d311a6e0b2817e8d3309040ef46978d22110a34ac42b085a1822349c29b08720c8a348c43108660a821cdc39b02511a3e0ae81d103fd1a3623985cc8d1709e413d82b284b7096c032468382c21a0c12e868988260802343c4d50a0d1a1608580648d0709740fc4681836e05840c04503836e019226dc50309b519fe09f81de858f0bc4184428f856a0acc163828e891b123426844ad8a0612b2267c23b03c113161ca84cf098919f60e6808903c119ee1a7808b01bd19e60e481de8ba7174c00a46778c66185c21984428ceb15fc2c884750b1d19ce22d84fd8a121332260c50b09d51246126845e856f017c15b849109fa1302338c1fb03fe044405f466f8be2108c2f544d389aa134a336c3510885140628084cf8a06133a335c2ef06451936228864d09d919a6203845b0ccf14242754665839a023c0f044df89f6137a284c50b0a11198e26f84fb0a1d19860e381fc8cbf1124210465d870a0e3a258c50f09f612c232dc1c702ca07ec1da83b7073a069c20046598be211d42dc4657862a195628784fb098d194e0ad83a68ca30bbc18e44bb81160bcc1844497813e0792245c4bb00be122c24b464f86ce0e3a326c5030a0112be28584dc8913142c2574485800a003c0a640018002017c24284fd0921121e0008489090d192e28184c48987000415b848709f2130a324c2370286077a1b2c3cf02ca0602160c2c100290b8e17183650729) (ReplayFast.packedGroup 6 0x54c21f8688881b188c2c381df04761032344c3d908fe0e9a33bc4250c0d193e30f8625884a181230ac363091915262d384250b310e9e2198431086a15242d0859b0b3a0e9c2cf454988ea10cc21884130406152431286150819189621984088c2b10c4055831f0a9f108c31d431f870a0fec19b831f09c5152631a86770c5e162431183fb03be1c3411c838d0ac114660d483d902fa054c1948443085e10c421983ad08f6171433b847f0662188a289c47f0c5911ee19484430866125c1a0847f08f5140e2188523066218920f8c24d03e1125e23a852d0662170223dc40906621036211862a8813108c30f43ad8a8215542a3854d0a9611fc23e85490a9e0e9e1fd870d0cc60cde1de83a686370c6c23f85bf0a820cb42e0431b86360cdc30383310c090cde19b832d0c290c6e2a285490656151a0e2c57f0406150205bc0b703f9069e1ec804d0305012e1ec804b030502fe08680be833f037400b80e082ff074413d40b982ca0f4c05c831b033e05fc0fd81f9083a00b41da829d0e6a1a520bfc3d3088611ec0b281a7075a0ed4018829d092e0d5c0bf81810ce210340e243ad82ca0f4c1d68409056e10340c0447b82ca0f4c1db83b10a060a7420e83570ce1067e18d80b907a6110c0b286f7000a002c00781d303fe07ec088847b076e125c0bf8181029e067c37c447b82ca01f4231c47d08c311c41c1c5c50683108c2e6407d83a607ec0d3846303fe01f420486bf05bd0c6e0b2831b03a61b5218dc3d308860e0c0b2834102fe060435b840d02ca10241da831b03fe07e40e2c1d1039e09b413d872f028a01840e24409883a0e740fd846305bd0e0e0b283d3076e0ec418d841d03fd0d061c183d308860d041a4833d0652059437b802b056e0c6c0ff81f9083a07441d8827b07ee006401f817d04be06a420685c30ab617242e285410b7216fc1e38408856f00ac0b283d30dee0edc1da8415083a0e7c0ff81fb0bba04440d3803f00c902e61e9844302ca1bdc0e381ff03f600b408880b904c60c6c1db83b508c6069c20a839f0a3201942ee81b9007e0d92131c165038e07fc01683d3088619c436880d9053a1a6c1da8147027e10542ee40b982ca071c0fd824703fe00b41e9844306521bdc03c80b9015a1c1c0f0865b0286098c15b8181092e0edc28c83f708f611c42ad85c30b9e17342e08385071a118224bc2ab05390e3628984d30846152c3118617022e0e14327426388ca098c12242b7838e05940fd81ff022206e40cf807903c202e41e9851904d20a7411882b709050c4e21883d3088507e634481f8847f0a4c19783850625083610e820c840308fc24b41c185ca0e320dbc1c1036e097c03280b104011d16056867a8e8702d421e833f0cd505a621d81688e8302c4070410981c6042406f41218242046c032473f867a110a24fc2ef067a0c220d9c433067a1cd4221846d07a60a642ec4119823206cc065840b0926127a1c1c431070513f622f84fd071d1766177833d08660ac4335872502260c241ad82dc8553176422e424988160924154473d852e0fec2ec473b87f61424386473988661cb239bc11f012a037239ac3d90e670d34221473185ca0f0c35943b787a60eda397c463034e09a2396c34509150e961de83fb07491bf61de86fc8dc30fec370472b87a21ca621884428e4f0b941c9472586460c74089807901790c7e24c831485eb0c7c19182f5083e0454192469982861a6232bc1fb03fe091c052865708c11c8e1778306854b0e140c8827705060a92390c09303c11c7e27e83928e3b0e74210471b81320c2c00d80de8d7b0da4184428b85161af238cc6670d751c5e1f5840686270e94271849906251c5611d86fe8e27072c37247118bb21c322d7c48b082616ba360c1c70b5f11540f045ad8b5e16b421186c08e1f08ec2d546c18b6211d42d544e9814a0e0428d448b87b2110a158c433067a19420e1c1d509d106e60e181b8852b0a041584159838e07ea066c3a7074a0564245829481070c24010828c806b00d404180cc82d3097c0fd81fd02d21b022acc2390ab1101622d866708091c361c2845a8e17081437146738ce60e32384c557013a13e2383c1c703c51c1610285948e0707340e584fa8dc70934361c6ad09621b8a358c24d0d8612c414b44e78ac6023426a4487813a023427341ef849a11720b7c2610d6105560e684f8827304dc2438035027104de09b815502dd055e0f6815703dd1c0611d82430ab51bfe0e381e08bbb09f413f842080bf046401b81b305ce017a1c3c3870bb90ff612783fd08b91b6e04e86b98292079a34ec4750ad91a5e2e9868a8d2318fc23e85cc8d1719a43084409822e0d8c1728408856f0d4c15b4669885218d2330c2470801196e0e381fb03fe19c413586da8c33191c23685cc8bcb10b4308437f879a0dfa2e9c5d30191178e1fd845a8bc318f423b85ca8bbb094422f45db878a0fec33445d98cce101a2e9c5d308ea16fa2c0c5bd0b01175e21784350b5102ee05d8322896f07ec0ff811100f202fa142c285055102ee05d82dd0639102625b84088bab023427945d388ea174621485c48a6306bc2ba43af838e077a0d2c3af076a069416f44b789ea134c1ca4383868a0ade1e88442852f0fec22e424b804a12dc14b4249893613ba104c0090a610326064860e83230e0c1c382b682e7)) (q (ReplayFast.packedGroup 6 0x45c05c838f0b8e1cec26640a383b205b418d81e9040e12cc1ec86a706a60ca421a8735038e188439c8475014608e4113826b017216b40fe80a503520c5430886050bea149c305855f09aa0e141fd8367049e094433982e704290c56212861f0c760e141fd83150caa116a0d4c607084a168a051c3d9063610d423a86a706a60ca439a86210e720ebc37f8147035202e4051800b0cb6109432041a98dfe10d40d484250a510c6e18d838d0c3110362cb8646871b0c6c1c6869b074f11b430d438d8e6a10bc313431f827e051c25c431b863e16bc18f844f0c421ce40ec83d909f21a241c686790b5a093423f831b069a1cd420981df04e205f40a983a7081a0cc423d861686370c6c30284d5047202a40ef81cb090d13562af8607022e13521c6c38d0e6a14621c6c147027e104c1c681e10a06023c28c4503884612fa1c6c7390472089c2d6824d086211fc2ea86150a06148c2b1838d0d59185621182970c2e1584198838c89f3109418f4497839619fa234c09d0d150c7e39c84f9063e1cd4245831b0cc20d4c2d184690cd211d42e083850c2a1c042ad81df03ce14ac0e5809d09e50c7e31084f9008a192423a84130c921a6439c8497086217042e3857501560fec34685c5077a0c7c1f581eb0e32101a324c43108261ce430f85cd0c7602ac1fd847f0b4618d419883bd063e07ac35d85110926101c1f586490af513e62ca84e788ea169a196c4230b4d098e11781e080f3071c21a832d075e078409f814700f213e415b84e7017214ac13144f9897e02342b04079870a0cb417d80f506c6028c03c84f88da311240e4823104251a2e0a381e68c43118c2aec6250a93108c31845298a72023404e87130a2906a6294808d0e26121a022c0450352152228bc4290c190aae28b862483530f6431080450d4e0d4c19484350e5a071c0d4855d08060aac345865b0b8a171c32b84590906170415b852c8caf165c2e642b7870a0adc1fd81530cad196e0e3843508da11d432d85a30c8e18d430f863b02a60ada345c045086a1cd433bc4230c1310943044621808a188421383368c33165c30c4337886a1cd42168660856f0fec19b831f09be029428781fd048e1aea155c3d9086a110c0b2818105560ecc03e82b68a931524312c62508fa11d431f46258b9211c42e64549886a1522310c675086a1cd431045af8846167a200c3450ce9011602284010b5e19d2200c401008a071423a82030b5e169a2d4c593040616a22d7c045068b109c2118588808b0d140228147027e0f640d4855d08021894330834d0b5e13cc23a85148cc316fc23a86108b5f0f642218433085e10442eb808f0cca0d842d7861f0b4e1734323847f0472089c2d185690b5a0cc41c286d08c4b189423f86888c4b1894320c34d0a311896221842f086210cc2ea86250c57108c30b46258a321894313c4230c6d18961988423097e167c31785c50cca11f411c82270c6215842d6838d049a0a5a2ebc309060e023c13c45d58846188a1a2c04508020f641a2842505f6110c219831b08d20e2c23f868c868b0114200832906a60d14212846985f6168c34584750b82051c09f84750b2e16542798385039a11a430a855a8b4714b4315459d8b32080c2c145658b0e080c2ce455d805600bc0c0451988461822234c1c5027e051c12185d503c110fe2368540880315742a984230a9505ae2ae8552826713740b54045808a04cc1a68545080211d42128552880301142a04133808a1ce40d483d902fa054c2a083d908da1ca41d640458266011405bc04b0b9211a42e7404b88da1592022c3d9087e06a40c181330a3201140be804b080202dc2a4c7350a2f109428b40b7816e173228bc5bf08fa183226ac6070c22157c1c2836709f9100623a84710b9104ce21f87350a320f640d48183008a05f40a984030b461164200844309620d4c26a872d055604cc0ef81e30462090c2d680a300f216fc2e0852d0e020e140d2811706c6165427cc66109f9135621f84010e6a16dc2bf44b18bae110a246c353088510062d1843f0e6a14641ec81a9030601140be8153009611d405b862708861cb433c847f055616b409981df03c608e413580a300f210042a486250cee0696055824d03e212c4356413388b2100c0178153083a071c09981cd0a2e0b0427084bf09f20694055831f09a902de23a8735016e1cb423f861f0c560e142468133039a1452246c61108fe18ac0ef81e3047209ac2b480a306c601e424684010b4d02de01786010b22080c2d3815d02c214540e980b68c5b166c10185848c4f1cd42138621884a160a05bc25f016d168e21f85a30b9e11d432387350c37109430945d786a6120a2d1c43f08ca163623687350b7e10942e644a1839a13ca0e2c1c50b2902de05b8064887f14641ec81a9030600cc209842f086610fc2eb8621040602ac2e7859303be078c10c823b046e08e403f86470afa15ac2c683ed08fe18b41b3811708a21284063458d885e173c2b2c47d0c8110fe21984350826146421f86b708fe11d423e863f0b46186c3138203070a16340ef8239044e15942d683670da3045c12684fc8d7f168c101858c8d6f11842e446898846171221fc433086a14640d483d902fa054c21f85950b8202ac344847307051a6e21285be8d1310cc2e084310b8e170c18f85c4887f14641ec81a902fa) (q (ReplayFast.packedGroup 6 0x4a2195c54506560cd42f445458c0a0cbc2f3403d807a038a29fc04900c914f61e983d905310bb61dc82ed07610c8e20e8165076a07ac0bfc1d302fd059e0b381aa854b07441524031805a00c419144df86e2160205ec2ef017a0c8a003c4df000d099e26f8266836f137c0db418789be061a17ac4df05e9048626f812082d3137c0b441b989be06e2004c4df0011004626f801086bf137c36541b589be06d2009c4df0025097e26f825e84cb137c132425b89be1aa20dec4df0379088626f825a80cb137c03241058afa088432340f381fa04141af80f285ab01640cc82d5003e0412010c30700420c22294c36906e20822037c06f00e60602293c4770c85148e23b863c8a030f4c218866c846b08d422b424384861402146c023051906ee08f81ba8a2f051c27344df89be17f2289c15b0df9143e08f82748a03024c37f44df89be16f227cc2f304f9139e04b81e689bf11d430084230bf102a604980a889ab10f436644d184620782262c3530e660642260c42b0afd12ce211856e800f075400381410466077a258c16703f5128628b8630800f001c34a4495895e14241d285e3052212520d0c1a105bd123631982018846190a003c1d50402001c23d44878c56187a12cc17305ca12a20d8c5c30b9216e40d885ce800f00340038259046611241ba845707e60fc400942018282080223dc3450b2211ae2158634879b11ac1e483cd0bd511ae31883cb0bd9117621385cc83db09340f6432d8392078212cc23301da113416986ae842b03d410a85990cca027c22e81e102aa008c2cf840f06ea0cb2107c259041d085610a85a488bb079c0ef81cb0e1105560e5815488b706240cc42e78282052428a40bd85de19443928113049e001405e42b7808e036a08cc32b056d00de01b8118817310ec05c4069843a01a208cc2e7023104e6102813882af08140ab407d887601f205dc43d017506f6017868480f3003403c4145837a051201cc0c3007110fe21e86d2876f10c41db4277805209da217c09f090d08262fe820885db00c417642a180620a8214fc031053d0a660188298820308cc082810100ae03ac25c438d8c0600241c6432584720c921fcc6d903510efe04b814703c5042608480c0877b063410b43ad8846191a038c04d01c60ad403880de874f109c32343958db2191a1c9c42f0b2e189c323438f80c2011c06080e0871b180c009801109710c96295849708d212e2063c1c7047607840ff807f018d0bf6215863285c7109c32142a583a613ea0e7c257039e07ea0a2c1450df5031e05280c6853b137c2878296850b11d431a4207885617120e2c2a50b8906c603b85c6835700bc338419180620a720c3c25f064a01920afc1fb010b107c18e407787860fec11f40398b8a071403b84630b92081c2e780450b72061c2d6815f07a610c422183290846173423985c305ca064408b80850b7e0d4c2e0838500720e4a042c11706c6131404282fc8323156c3808468830f051c0e481df04620d020afc595040e173c2e384630b92147c02282990b720f1c12682970a220f8c37085c10846173423985d9054901de1c18045040e118c0e285c90b9e16e429682850aea057c0d581b1071a13cc24b82310e0216b42e28595049a045c19c85bb0a3a16d41f5803905c61c9c0c883f9030e117403b8510807313342688509093600e21c6c0450b72118c2e4852d05ca0ce410385cf0b2a07142e2838d08aa08c438085ad022e093421485bf011e127c2e083850e3e1ab21c6c665054b10a42df42858712128434c415f808a16e423185c9040e071429682e50b9e16540af84f3039a17141e383eb081613ac27684ef0a12192c24d80390b5a08c429581e10cca156c03f82fd0b7d00e61e382e5067216542dd851d0b6a093414b83fd070e1ab422e845f0b8e170429183f907a61cfc15285bf00720a120afc497046216b412685c5078e0fac39e82a90b8e0fdc1e98431073e057c1d8435388661cfa03cc00f00f10cde1df86d6863707fc08881fa862b0bcc128841f03c5094609f814704f9093e1858309059a0a32017c02d005e07fa101c2e50672080a103c46d08ca0e0a101c11706ce0e54280845083d705f400c818080f30744372403f837a00fc0a28182808b01142cb807882d705ac28985ce82d711ac23685c280f301e421a8735008a05ac30981a9884a191a0b5c079086a163205fc4c1080d01e6022816b00f2071423685a8808b05ac03c8045035202fc0e28207040607ac39c859a83d7080c0f5859d042b109427341eb8e6a11d4218847d0b4e168435f81eb0b3d081e0b58079017e07140d480450e7218b435085830e6a10c423e86750b161afc2c481eb87d2028a05fc079017e15fc21a87350b6d02fe21a84750e6a01e40f58425017d07ae3528582817f11d419b859080f701ec05f41a9835210d403c83d9091a161c21a8735085a181a0d4c16b00f2159423f81c482d701e429e842b0a95028e1de83fb0e2101e603c816b00f2028c2aa87390c4201141ec84250a8a0d3439a86a7086214fc2a6854b07f60ef41d683e903d60aa2051c43f00f30c6c21a873500f2165c051846d074e191a051c69b0cad01e61ec831b0d4e0d4c19484350e6a1884201873908b2028c2e084b10b7e170c0d483af00f204fc0a3811709e614ac2ad41a9870a10d4380824306c6) (ReplayFast.packedGroup 6 0x1a7a0c9c66509e500e601c87050ad9055e117855a80a7078402981de80d301a41c141518036042209ac3ed044a1142098c43905de10840e58020825b06340da819a817708cc0908189041d01fe03485cc80a7171402984c080d31194015c4730055014e00f81350136076c047809f055e1504279855b0ada050409885c500e614c4029830107060dbc1b883690b02111421085cb060a0e4c21884350176171c2ca870509560542029c01f011e13cc0a081dd03b604b403984030b8a027c02985ab08461734217844901e20aec16183f480a704d403f809b055e027c2ad801f011e13cc0a0857500e60e0c2b685310b8a0fac2a0851d0b7616d42e583910b2a1c14029817302a216e42e3834d0e55014e10e84a5094e122425681ad032601a4029815687230abc2b6801f011e13cc0a081db025615d403985310b8a0fac1e4809b0a8210d423984b70b860bbc19e8307077a0a042dc803b05ca0ce412442e1867a1c8a039c5c5084601ca157c08f0b35057e25785090dfa0e9414b85e302a60a44123838102bd02ee2e184590056150408b84d706c210dc2e0830106060d8427284d70b86045c34385b901760e441c0846b056102ee2dc85c109ca0b8422c840309060da415783d907a215b42e385c50a260e942ca829101750abe157846b85220a6c2e383a50b8911862bc84750ae90ffe1a88735049d042608480de82c7058c1ff445f825604bc0fd4125824a1534015445d884e11aa229c33d09160d4c29e80bc88971b9c3934185830a082a21dc1c709a910de198865c885f11241188456878307241168665028a077a1dfc435038e14ac0d543bd85de04c42108445088e114c36480128767106c1cf80208763028404784fa8757142424483b10d690cbe173857a864719940508514804300842eb431b867a0bbc15880bb05760d6c04142f583ce077c0e5842e8217022c0854235889208d2011c02304f10b6e04c801483af0284047850a826710d40eb4029828e04ca013c029004e0ea2166c43b0abd099621b826482cf10ec0b342b7887612c2080c00702010a861e08652851710ec2b1416783a2059a13dc4130645092e014824a84a30d3c14541b1846606c210ac2390429091609182b6842f08ec24b41ed854213120aac1c702a9075e21d8638838b10f4362409782921bba046c569011a025a0d8c1d7089600420bec04701c505160a4814109f504ce09f851482530ed40f0410f8b1a15c207dc43b0db902be2448509021e07b204bc0970ad102762a18566812f027428a40738c4a172a037c3d302ca05f201fc3f308ad00ae01585ce8063125c33e831f09ce12e2017c089012e12e2016c1cd0112078a015c217038a147c01f809b062a0cbc017802b06360c242e5850100620a7c209802d0b1500fe2bf845d005f071410b802f007e17042e583510a0211c4039806f036101c617886bc807f071410b833f05b6172a018c1330cd900b602683d900e203ec071402b81360cfc177830b061200ac166803101f60df41ad80af005a104c0e481cb010a0c84122827b01660a2c0948299028a0eac01f403185de0c2c0f381e10cca125c0a38413006209e2016c251005902be00582f48057026c07180dd0056010412880af077901be1a8804d07b2029c15a828900dd0b6e03982ef08661ce4158866b02260b7415d83690107020c391413387ae120a039c53d05b501be16c806300e604cc037432f892e19f428b84f285ef16640f342f581120bdc05780df009a146a10bc5c3070607142e5856d07660bd42e0832f040e15fc04d8309042e10c4336845507a20a540f34217805e165410b85ab049a113c2e385c50c4a1aec3318512865f104420f82f50b82113c0e285cb005e16541d982070afe026c10b866d03c2078c2d58625077617141208455026a09343568575061e14341f5828109b60e820e0c385065e070217ac3b3038a172c1df85a0842f026c17a40f1842203c410b43bf88660bbc018809b093e0c2c22a81e70cca078401183bd839609e20eac39f03aa197a1d8c4e908bd043e0a986f3076103c608780f08567025c35c41d783ae03ac1de801084c7024c0e48262851f0a3c01182b2810b104c042431b86a2172a17ac1c909a10a561278023061509a61708294805f0ecc01785cb086a122c18982690d4d094602680410056026c0f1813f09f2093a016c09b01be078c1df802d027e094413c830a84d30f5c17a41b987ae06e2121c67b013209ea0dcc1b90301042e04c84fa805f172c0178461090500be2e583b30b4207141218435038e00bc353809b0d8213440f1830f0612008c179827d02560c6c0fd82690216018c07182ad009d1686103857e85eb0a640d885c1086a02d417a44df86d2137a2cec41f02fe10fa19ac0770c19042e085833504d1166e09f814709e5166609f814709c114fe30e83510c090dde1bb838c85af00ac29f424b85ae092a2c8c36906e20bfc2c38421058a0024009801104fd0c9e16e832687670ecc2e543b58112025c27d439d80320e721d9c35103890e76030804e83430ed41d9839d0341163609f814709f5162e0f18147049d161e222871c82cf003c0b34583811e02842ee456582ca07e22b1c165036d157e0b281b7030112c615284b109f51536091811d00c9151600d824e87ff0ffc1764265805e099412d433580c6)))) (q (q (ReplayFast.packedGroup 6 0x74c0e880d3016a0f4c06d8261003e05fc15f832681a707440e9841d0176048c031828b0016059409982ed01a609840f982df01b6007c16040d3826610740b282ed03a6074401180bb0246018c16683910516002c1b783d304ea065c26380d301c6007c16082b905be0bac22a40d381a60e641ac82eb0592103a05dc2cd07220a2c005816502660dbc0b4825f083a107c0e981d107a6008c05880b500ca0bb40b183f701760adc00f80e301ae190c1c584250696183a06bc34305fe103c1ac40bb816a0b341c8828b00160dbc093811f019e035c185863d065619142b385ef0c1e18741c2836305ca19ca048c2f304f9021604582da80eb01d4113815680eb15642d5405984621c3a014c5730b9a00a433c85b080af14ec33284c9029208ca02ac2150aad001e227821b044604142d980070ad5005e1fa80e2800f001c00b82bd058606c425c818d00ae04840a48593045204b41f883a6802f08a40428195012203dc00b838d089a03b40a8805500ae0b4c1094017800e016408180eb01d212e400f82d5002e06740c482cb00ea0192048c085032a001c11481010176066c07c80eb01da046c25c838d02920fcc1d38592810b0214323861b06e60dac1c6408586da0dda025c43d04be1bd40c34005800a15540428613024a173c19280910ad6086411b857d0c8a0e4c0b5804b0e6a0fb410185f2824b021430986470b9e08ec048c665092e0c7c11984b8810b109436786468063095c05a812503790016018800507f2184a002c09b062a00140a3864507260ffa002c09b03c6104c002866d0c8900160188395000a0f4432240058136078c2278315005a072c25c825100821c1c00680050c8a0f5c21c818b03b500161a58309000a038c1cb808481130224056843e810f024404384b881cf1acc333829681cb039407381b482bf10f40af435d87720a6c1ae446f81360a5407185450dd1108611c852a8767071c0998420863b0ee4177831c82630ecc098431789320c5a0dac1b5098503360da80cc804b06d40124001836a00021d7c23b075d11ae23a856688b70e142f1443981360d4400282950e0d06d60da85ff084617da20cc3ab0871020e1778082863b0a6c18e412580c604921c5c38b09010d661c5835886fb0e2c1be437987160de216cc38b05b10bae1c582ea85bb0e2c16e437b87160dea093c12708310ba6174841887330e6420c4397872e10621a5c34b08310d561aa841888ab11bc20c434388f21062103c331040d0c6623f8418840f02ac18c41b58bf611d42dd419988ea081a057c24d015d052e0e3823703c1025e0508096824308a40da8198823708a408d81210686116a03ec07d076d03561fa816101aa1a0a005c14b001511161dc829b0e49110e04d81e282fb048c0be443f838e1a0c12283f504be1bac06d436f86de0134166443986ca110a0cac1b5068606540748150886319f404d835103c2079c20f81cb00460c2a217c3c507da06bc39e44198c46108c20c43bd86760ef220cc5a30c510c6e02380e085ff115413a42c5883e104417f830104ba038c023825f04b50976208841f07ea048c12e825a84430e7c09981d10841037e06f800d0e85084e11082128297052c023825e855f09b413380b103f106ce058806483170ac423f80f108da044c18d82dd03660d6c04d82ae81e310cc19e83530a7a19aa007c00f0316001c078400380060b1206bc00301ad03de00180f68337000c0cd415180060542092c003024904b6001812c8177000c05d4131800604c2112c0030449008e00180228767000c1d940218006008218ac003062906e600181b88517000c14543f580061532166c00305990d7e001858284cf000c13341b7800606da0c3c003030d06ce00181b28243000c0904169800605a2077c00301dd0b4e00182d28687000c1af427f800609fa15fc003057d0b0600182c084fb000c13e41b5800606d215cc0030571097e001825e84b7000c12d422180060882032c00300c9067e2ce80b5033d0c7619d831c864f10f421f80b506860c9a1eec46d09e508be11385ac82c7058c1174011802208ba098c131045d052e0a5822e815f02bc11743b3876608ba07dc0fb045d01be037822e83ab075411741a1834208ba1edc591045d0f562c3822e85170a2c117416782ce08ba13dc27b045d0f4e2b2822e856f0adc11742cd859a08ba176c2ed045d0f46280822e879f10641174313862608ba03ec07d045d02e605c822e876f0edc117416982d208ba1dec693045d0a6e14d822e873f0e7c117416582ca08ba1d1c3a307b90ee621c822e875710c4117439187a608ba1b7c3d5045d0d961e8822e860f0ee4117429f87460a7a14cc3a307b500361d1829880170d941174003801a000c00584f30a5e14dc23a84230a710c16213858e858b013405a82570d06153206bc54d01ae1a0a12bc3470de103de07b80ba832f065c00e814e845708ac12b850e8337048405d818901f2066a157c2ef067e0c2213cc3ed0a49090e0a382338142079a117c6390c5e171c23a854e82a308cc05d810280e70f1c03940df809a0cfc21e80b50e861a3c12180de82970f3c13d80fa826b0d9c09a401388fa004a002c24f061600140a8401388ea152431f4011829604ac1764009858a004c004801104f209f41834225849a0eaa107c40303b70e2c24141ad8396) (q (ReplayFast.packedGroup 6 0xad416c8123071e022c0be4005800a02e403783d707b218fc2f8831908da01dc206406f8c4a001403d80b9086a0c64236806e80f7001405c84350802071c23683190c4a191c03b85f10e66184408c8634800b10d407a800508da0c64312864700ee17c41ec87330d4a02b4200406f8c8e01dc2f887330bc9001600183110722059403d8239047a09c403781eb000901ee0b28391086a000c188807b08da0efc23e81a1080207b42f2407b800610d41c8816504f607ec25b818103fe09bc12f807b00d603f2014c5f107b205b41a683530d56187c2d383190dc616b423d82270cca00a2069c53d06a503461f6864d04f1033e0048382817f01a42a04009846e14ec18c80bf0cca00240a4850305cd002633282fb03ce0bd400440bf846e14ec1bd84210db602fa004c0a10606002205fc2b9057e0de205bc24d041502d616e82bb06b6020a058c0bf054102b6056823908d2108424b84bf08ea108c28a40ad88d615a404cc4230ac1022623a8568810f0874106818501c902160cc857e80f30ce42a8406587d612a40b94049870202941e7403585e60bbc0604001806a000200bc09b0092005a02ec30d059e0a340f24047869a1062018c031084615da018c4610af500be05a833f0e8610f4177800d0e360c840bf84d5038a00c40d1811505ad0056188807702cd00462b88665092e043c1d881e68017091c126822f04e9001e1a18642800b04cc03c814e80070014008800308ea19ba001c435000e002c026800307b21cd41ab829f051d00460b68007010e00142f7804d01121d1435140058016001406f80b5087a1a0c00a868f07ea038406d834901a9001604c800508fa002c236835506a20044002853f0852185a002c00501620a8c003800b008e00bc093825d07ea033c0b0805d03720a5423684750c9e004603284290021019631b80770c610176023802f000a033c12e80ad000e05b4087858f054610b414a860e808f001415180070032011c0bc80d104be1a9c152825b082218cc12780ea805f001405882670546001c00580e300ba097c0328275005e1a040ee80b7053211b4069405d800e038c00f80050162099c05682a3001602dc02e84fb0532137202ec02f016e038c02e8095012611d4042405d800a02c4133846d000e007c05682a301a6050c09f82b900b9034e00584750206004c1d680bb80ee102202ec2eb00ba131a004c2c1057e0ae41be8008816f11f404cc007000a02b40b68087821e02ea042c1030846012e2148610805f0d0c18c848c800b1a0c1fa801501c200140768005000e1a0c1fa801501b6007c152816f0c8a187400580770c7a18cc2118526800b00541a8800506a900560038175008e097c0fc40058d060fd406d847d08da002c002860500230cd43094005886a1a3c00880050b2606640d440118016004403b84a08023001c00f84e1011210b42c2400781a603640b0815d01d2001c233846d0131001e06980d902a605740b080e900220fd402580f70016021432280b702d6165c0178087086a11f432385930ad618dc003836707d2114427f84af066e005421687350c25021606980d902ba0584074808506320d0c04cc09901ad021606980d902ba05840748085075e11d42c7842d01ad021606980d902c200441fa804b01ee002c0428643086a189403b86350be2046439a8610810b034c06c815d02c203a407c8085084a035a042c47d010a0aaa07cc0d301b2054c0b0801107ea012c07b83850016100c03b85e3071614441f18015009a069c3a0826681ef187423a8486809702d418d804a81d30fd40be81b301b90366157817b008e097c0fc80d10022096c0f1843500160714132804d0bde187432283050c8611dc1a180770c79034e0698357069e032206ac3b50d45034e00580d304be09b4023817b030605740fb8441048a035c04c84770531034e008800b09aa034c0a980d5014a02c406c8267030611042f7832904ce060c220861d052603a418b84e281d3099c0c184410c3a0a4c1dd83a881ab034c0ae801109aa035400581fd02de10d432285ef06b218740858077087e18f42c7847705c503561aa834b0686190c212860e81a70abc0fc80d902f500562f685eb0dfa17ca008c011002a05ec0c180d503ea034c07040d78216183a069c441038e02ee17e858e81331094321401584ce047400880b101b6071c00a80990d2900560e881d3038e13c421584be8023104c0088177036d0046020801108fa0a92008c0d503a607440208015002212e423682a48023074c02681d100820e6c005801109c2067c1a482a480230fec1e1823f06320a92005c1650516002c037817b0082011c152816880170a2c005804702f209ec0b4400b8516002c0b281330176018c00881c701f6022409f8147038a098406b40118176018c145800b02ca04cc06980fb038a07fc13080ad01d204f41cf801105be0b0c1f283e701ee03e408041038b12109c31a4101859a0e44171858e81f303ec09983d5058a09ac22b40f785f20882074c16501a6071407d8261026607fc05680bb0246018c16683910516002c1b7802301ae007c00e81bf01c603a416f82bd05d603b61a580c881d710a430740e98246038c16683910516002c0b2813306de0bb407482eb073103a620d82c905d20c341ac40d7858209fc16f82ec81a702ec0918061083e) (ReplayFast.packedGroup 6 0x20c2a5407380e218d424b8073097e1a2c05086088107118c1f78631026a0d9c08b82030a0e17ac26987390e6a02c430b407d80e2022a039c0710c6a1994304407188ea1712037c1cd0a6501a631e8633078e17ba02cc227092e0c8a029c05d08ad0086010802f0dd9013619d813106ba00d201cc33b00dd00d604c80b30639003623a800c8027172c1c1800d810a01a42cb85d10b7e1adc231852d00b20a8c01a800d00ee004c2e0833d017a01341d186a6806b0164151852d017e01a42cb85d10b7e00d42e08191007215b401e85950246014a01ec463038e059403e803c807300d42e08059016a171201ac3ab017e14b402c83390d6e0b942e2807300120fac2e885bf08c60bbc19e83130ada00d401d804b049200e414081c705c20f5426f40598ba216fc2dc8059008d01be1778099063a11140898071013d01662e885bf069a14b42e280bf001201a42cb86b708c60164037856d009a011424585950dc6104c041406f87d600d405140598d6e0fec2e885bf069a00242e0806f05de122c2b68091011d014e37185ab00b2072402940b5817e0ccc00485970ba216fc35b852d05ca012c1c28095007213d40e384d300a61c9c08b870081070164029404d8ba216fc35b86ab0b7201dc2e0804d01e2044c04f82bb06d2020a059c113013d02c621b839281130bec044402186ea0082056c2390041027e22c82dc803b119c00e4027804e0332009c013072502561e480b0811f0f2405c407f8866114a03dc0090215003e0e4800e80db002408240578012015a01cc0390b9500fe1b8803e80d7043c0f340638c6a18cc231834d0c620f3403185ea80c3107c08a405780c2015c2e5404389f6010c0844061876a172c072811d0e060782024c491009207c202dc42b0801015e072811a802f0d3c00b404f85e2111c1d9401f8476107403d84cf003e077a020c08f0142138201ec165026606aa01ac0fb0b9100be04f8020805715c434e84b30ae5006e236801c802f071c00b8168800711b40014005849a035a001c0050852000a005c3190b89001600184250c6a11d40158634800700740618003000a006c0178401017e10c418c823b001618d2018c5f100ee187a005c463018602fc218823b0c7e00240d7816d07d60f24005804707f6028c39e80650c3e091c21d85a68017118c06180bf086208ec31f83510be2002c01882ef017500be001842b00ad006e0018660800b000c330800300fe11d4001857307a20d440018319000a187c39c80f1009a02cc05a400380060d4433b400380d2000c18c40138b7201dc03740038a32108c001400b808e10c404d803104e6038c06e803d083e00d41ce84428007113c23181db0006007400d8353002601041b2802f0ade167c2138401086200241388273001610ba020c44f08c6076c1778345006310c4139846e8037113c23181db0c2e037c001801b00b600c200dc361015a006c1b380208037025408f873701c60c24163801b082219b4156804f00c201b4035803501fe08ac36340318082007427f85070a12134c22d81c1008e17aa001c463003a037c21180310006016e1f680090689013606982b08007000c020c4510432109c218840080070f4423180df09fe1414284849308b61cc400187390bd5000e1e8800308c60a7c02685e88063000c1b08367015a12ec0108095023e1cdc24f817d021203042908041022203fc01882d100b502b61b08367061e025401040a981d20082049c1af07da0dfa031c2e501a100762e786450c6e11d41d64019804208e42108263023e024c0548721025e03dc00e801901fa03cc08680da804300842b3401780c6005a007c2f1001d026617783bc804302640104091892a13aa045c6090c6900f61d580030012071c37f870702d209ac139845f007a03da044c4250d2d002600480890cee1982044c429084a015e14285c4804302242ad40098012039406783828013008400484650115008601080570cca03640f34057881e045418640218012008423680528043023c050800903960f72004c0210012033c0568193014203ac0f3402188ea002600480eb01da049c07286650a060cba004c009039203d40ef400985f604942d68129024e0394004809105ea199421881e700ae107c05081d7022e008425c851502aa0ca419e8367049a13f41c284e0824f049c0924129824a072c0488127841e1ada048c0e503bd003e20b80f5012e003c0484115822a07940758090824b0c642e283190a5a0d02091c039017d03660768022805b0464016403181b200c2004c009006100fe01f803080af015c0184121829600c208ec2b30061025e04b8030801f003c018411b8a7600c208cc18f090904560d6803082170f040184105828a00c2081c235006104060e1803081f7063c29840f9831a00c207bc18f0299016e0c7805a81eb08b401840ed828200c2075c149006103a611e803081cb08dc01840e18892084206fc55d0c79036611e81ba81af0a7437e40d588ea1542067c241006102e60d7871681630fac29240ad871200c203ac5ad00ea0cb2053c41d073e04a2045c0cf006101ee1cf827e80df10cc2e04065879202c2025c13b079606bc1728064800b0c4414f847d063211b4312864700ee18d4002804a80531b8c2d640058be20014188804d0aa60114014404d869a0f64053804d0512))) (q (ReplayFast.packedGroup 5 0x1962002c0830026190c1a1801d002206bc32180c9000217bc20180690036004c00583eb05ca102c27b848f00e6100400285a5038e0ebc38a86df005e0ec42a88079002a04ac01d81170c3a10f406340058036004c3218073080208ec00580010bde00742018069002204ec1f582e5035e102c27684db07420a1c14184eb0a1212d40b680c90a6a177c03e809b00320cb404385ac8003020c000800d0026000c00282a3002e008400f8318804300340238000803f006c00e800b079206bc1f583fb011e13ac27a80a30bb61cf42578381020e0e94013829100a20ac402f8546802f000400983190036004c0068001069a000c038802b008a1ce423a86ab00b2187c2a980290b4d003600584230116000600584230036004c321801102da01c40648343006600042d283af0e2a005c08c83b1003e059c0278034800300cc00d801d0026190c03880c90686002c00883c9035e14d42ef800505460fac00685ad0892072402686df0c3a15441c283310156081408b86c3006e094c12a8025049600042658206801b07a4019801b0026190c0648343002200842a8870b001900860f480330026190c038823b019200440b6809b005a0d3c36f80a70042072c021403380360074009864301920d0c00881af00160fac1fd8065011e169427580a30c3a0cec0af40218036007400583eb035e0f2412682a907ee04ec14d83b9068e0c1c0a98021094a136427581710742025401982688043122428480488023190c00980c900e208ec008400d80721872002c0830009001e1a183190c85001600980050632004c00380058036004c00e800b0d2e01c4056802f0dfe0154010800d008e01d4015815b0009008600d801300e202b434b802f0dfe0154321806b004205b430e80190aa21c2c03a408b81121982037c0d50aa5003600980ad092e0034046868b00de0782035c0ad0056125c321809d099e07340354059844e01641964087843a093405b81ef07c2021a00ec083003a18942f0408581ca01b601781e70cca01b2041c4230015020605280c5089501f62a885ef040a096200ec6910c85006e0058013003a006c10040738856002a00ec01d002501c602d800a80c30024067852907aa0c04030406381ca0042011c00900ae1542005c00b0b1211742e284750c65002e0058632800312ac247813702720204000400b8b8a0c64005856f00e218d42e2800900e602b403e8665005e07840f38075083e072c011821f081e0c2c1b0806280e701c431a84630c620024005856f035e0fbc2e281350a0a124c04985eb0c12011c1e2840707f6006a005c0710c6a1714004800b00e60864056807d0006) (q (ReplayFast.packedGroup 4 0x4c00080090a4616940118063040a003c08b805705de0ee401c85ef067200ec006849d097a133425180cb054e0a44040400d85de0ee400685ad0002002400d801308ee018c0b683df01ca008c1028225015e105420e839f06be0f6c029400d800207240ea80610019003e0078012800f001c02d400f801e002c02d85d300020212007c00f0c8600040048070801f000c00080a9001e01b4200400f83b20d12006c001019e1124081800f06be0172003c0e50012048408d83b0800b020c00380128007002c21186968003020c0028013063200740058001079206bc09d80050036004c1f5801500e2000c00682e5012a13ac27b84ef0a1212ac24d80110aa6169c01d82a7086a05c40a98159039e091c12f85ad0d5a019c073838707fa09da00ac001000a004c001800d00de00740058205009500060418013000a0c64038802b000a006c0098001001600741f580150006005c1e3801f00320c4c1c88475067a07b401e85a68033006c009800100e200140158015002e007400583eb0e62006427582ef067a10cc24a401f8026005c172800303d201fc0c8801908ea01642a9861f0b5a0e140d2840502a60fdc1db4019802e01dc018823b042e199402082f6802f17c411d82170cca090c1cd401581160012008c01308ea0012006c0050002) (ReplayFast.packedGroup 2 0x10112000c30780090d29000e001800b0002001c0094003800601c400d80130002002401180630b4a081400280830c86148c358807b0b59001600080090b4a008c00d801300c6081407280050106190c006861d0e161b0c2d68247012e11240e486d101c200fc08080ef01f20822006c01b000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296097 : (runProg 5 (evenMask 217) (s2296097,get4 s2296097 0) p2296097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h58 h60 h92 h114 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296097 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1392 u92 92),Z2856,Z4129⟩,⟨Z441,Z1712,(R u128 Z3311 128),Z441⟩,⟨Z701,Z2150,Z3874,Z701⟩,⟨(R Z1021 u92 92),Z2382,Z4021,(R Z1021 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),Z1518,(R (R u121 Z2945 121) u122 122),Z4146⟩,⟨Z486,Z1817,Z3437,Z486⟩,⟨Z798,Z2219,Z3914,Z798⟩,⟨(R u71 Z1165 71),(R Z2564 u49 49),Z4045,(R u71 Z1165 71)⟩⟩,⟨⟨Z181,Z1544,(R u128 Z3095 128),Z4164⟩,⟨Z545,(R u101 Z1899 101),Z3663,Z545⟩,⟨Z895,Z2255,(R Z3945 u32 32),Z895⟩,⟨Z1225,Z2651,(R Z4071 u32 32),Z1225⟩⟩,⟨⟨(R u71 Z320 71),Z1586,(R (R Z3236 u59 59) u64 64),(R u71 Z320 71)⟩,⟨(R Z597 u92 92),Z2011,Z3789,(R Z597 u92 92)⟩,⟨Z948,Z2329,(R Z3974 u114 114),Z948⟩,⟨(R (R Z1337 u92 92) u122 122),(R u37 Z2716 37),(R Z4098 u60 60),(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1461,(R Z2884 u64 64),(R Z4134 u114 114)⟩,⟨Z469,Z1749,Z3322,Z469⟩,⟨(R u71 Z736 71),(R Z2166 u122 122),Z3880,(R u71 Z736 71)⟩,⟨Z1051,Z2432,(R Z4028 u114 114),Z1051⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1528,(R u58 (R u57 Z2954 57) 58),(R Z4150 u60 60)⟩,⟨Z499,Z1844,Z3510,Z499⟩,⟨Z808,Z2223,Z3922,Z808⟩,⟨Z1182,(R (R Z2618 u49 49) u59 59),Z4049,Z1182⟩⟩,⟨⟨Z185,Z1564,(R u121 Z3138 121),Z185⟩,⟨Z569,(R u101 Z1933 101),Z3722,Z569⟩,⟨Z907,Z2259,Z3953,Z907⟩,⟨(R u121 Z1268 121),Z2660,(R Z4075 u32 32),(R u121 Z1268 121)⟩⟩,⟨⟨Z360,Z1603,(R u128 Z3295 128),Z360⟩,⟨Z628,Z2052,Z3823,Z628⟩,⟨Z961,Z2361,Z3978,Z961⟩,⟨Z1341,Z2764,Z4106,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1495,(R u121 Z2937 121),Z4138⟩,⟨Z477,Z1765,Z3384,Z477⟩,⟨(R u71 Z748 71),Z2170,Z3884,(R u71 Z748 71)⟩,⟨Z1098,(R Z2459 u64 64),Z4032,Z1098⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1533,(R u121 Z3027 121),(R Z4154 u114 114)⟩,⟨Z525,Z1866,Z3575,Z525⟩,⟨(R u65 Z847 65),Z2230,Z3930,(R u65 Z847 65)⟩,⟨Z1198,Z2642,Z4063,Z1198⟩⟩,⟨⟨Z261,Z1569,(R (R Z3182 u61 61) u64 64),Z261⟩,⟨Z574,(R u101 Z1938 101),Z3760,Z574⟩,⟨(R Z916 u114 114),Z2265,(R Z3957 u60 60),(R Z916 u114 114)⟩,⟨(R u121 Z1276 121),Z2681,Z4080,(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z369 71),(R u128 Z1647 128),(R u128 Z3301 128),(R u71 Z369 71)⟩,⟨(R Z647 u69 69),(R u121 Z2096 121),Z3829,(R Z647 u69 69)⟩,⟨Z993,Z2372,(R Z3996 u60 60),Z993⟩,⟨(R (R Z1367 u25 25) u59 59),Z2788,Z4112,(R (R Z1367 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1500,(R u121 Z2941 121),Z4142⟩,⟨Z481,Z1791,Z3397,Z481⟩,⟨Z776,(R Z2195 u59 59),Z3904,Z776⟩,⟨Z1123,(R u128 Z2478 128),Z4041,Z1123⟩⟩,⟨⟨Z159,Z1538,(R u121 Z3039 121),(R Z4159 u60 60)⟩,⟨Z535,(R u101 Z1890 101),Z3645,Z535⟩,⟨Z876,Z2241,Z3936,Z876⟩,⟨Z1215,Z2646,(R Z4067 u32 32),Z1215⟩⟩,⟨⟨Z293,Z1581,Z3211,Z293⟩,⟨Z581,(R u101 (R u71 Z1988 71) 101),Z3775,Z581⟩,⟨Z924,Z2270,Z3964,Z924⟩,⟨Z1288,Z2693,(R Z4092 u114 114),Z1288⟩⟩,⟨⟨(R u65 Z415 65),(R u101 (R u65 Z1692 65) 101),(R u128 Z3306 128),(R u65 Z415 65)⟩,⟨Z680,Z2112,Z3854,Z680⟩,⟨Z1012,Z2376,(R Z4014 u60 60),Z1012⟩,⟨(R Z1388 u92 92),Z2808,(R Z4121 u114 114),(R Z1388 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1397,Z2859,Z4131⟩,⟨Z451,Z1724,(R u128 Z3314 128),Z451⟩,⟨Z702,Z2156,Z3875,Z702⟩,⟨(R Z1022 u92 92),Z2385,Z4025,(R Z1022 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),Z1519,(R u58 (R u57 Z2951 57) 58),(R Z4147 u114 114)⟩,⟨Z488,Z1818,Z3439,Z488⟩,⟨Z801,Z2220,Z3916,Z801⟩,⟨(R u71 Z1172 71),Z2594,Z4046,(R u71 Z1172 71)⟩⟩,⟨⟨Z182,Z1545,(R (R Z3102 u92 92) u122 122),(R Z4165 u60 60)⟩,⟨Z546,(R u101 Z1901 101),Z3665,Z546⟩,⟨Z901,Z2256,Z3947,Z901⟩,⟨Z1227,Z2653,(R Z4072 u32 32),Z1227⟩⟩,⟨⟨(R u71 Z321 71),Z1592,(R u128 Z3246 128),(R u71 Z321 71)⟩,⟨(R Z598 u92 92),Z2025,Z3791,(R Z598 u92 92)⟩,⟨Z950,Z2342,Z3975,Z950⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z2722 u49 49) u61 61),Z4100,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1469 u25 25) u61 61),(R Z2885 u64 64),Z4135⟩,⟨Z470,Z1753,Z3328,Z470⟩,⟨(R u71 Z739 71),(R Z2167 u122 122),Z3881,(R u71 Z739 71)⟩,⟨Z1054,Z2435,Z4029,Z1054⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1529,(R u58 (R u57 Z2955 57) 58),Z4151⟩,⟨Z503,Z1853,Z3515,Z503⟩,⟨(R u65 Z840 65),Z2224,Z3924,(R u65 Z840 65)⟩,⟨Z1186,Z2630,(R Z4050 u32 32),Z1186⟩⟩,⟨⟨Z186,Z1565,(R u121 Z3149 121),Z186⟩,⟨Z571,(R u101 Z1934 101),Z3724,Z571⟩,⟨(R Z912 u114 114),Z2262,(R Z3954 u114 114),(R Z912 u114 114)⟩,⟨(R u121 Z1270 121),Z2663,(R (R Z4076 u32 32) u60 60),(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z361 71),(R u128 Z1636 128),(R u128 Z3296 128),(R u71 Z361 71)⟩,⟨Z631,Z2058,Z3826,Z631⟩,⟨Z969,Z2362,Z3979,Z969⟩,⟨Z1346,Z2766,(R Z4108 u114 114),Z1346⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1496,(R u121 Z2938 121),Z4139⟩,⟨Z478,Z1773,Z3385,Z478⟩,⟨(R u71 Z749 71),(R (R Z2191 u41 41) u59 59),Z3885,(R u71 Z749 71)⟩,⟨Z1102,(R Z2460 u64 64),Z4033,Z1102⟩⟩,⟨⟨Z141,Z1534,(R u121 Z3028 121),(R (R Z4155 u60 60) u114 114)⟩,⟨Z526,Z1868,Z3585,Z526⟩,⟨(R u65 Z851 65),Z2232,Z3932,(R u65 Z851 65)⟩,⟨Z1201,Z2643,Z4064,Z1201⟩⟩,⟨⟨Z264,Z1571,(R u128 Z3187 128),Z264⟩,⟨Z576,(R u101 Z1939 101),Z3762,Z576⟩,⟨Z917,Z2266,Z3958,Z917⟩,⟨(R u121 Z1277 121),Z2682,Z4086,(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z370 71),(R u128 Z1648 128),(R u128 Z3302 128),(R u71 Z370 71)⟩,⟨(R Z651 u69 69),(R u121 Z2100 121),Z3830,(R Z651 u69 69)⟩,⟨Z996,Z2373,Z3997,Z996⟩,⟨Z1379,Z2799,Z4113,Z1379⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1507,(R u121 Z2942 121),Z4143⟩,⟨Z482,Z1799,Z3401,Z482⟩,⟨Z787,Z2205,Z3906,Z787⟩,⟨Z1126,(R u128 Z2481 128),Z4042,Z1126⟩⟩,⟨⟨Z161,Z1539,(R u121 Z3040 121),Z4160⟩,⟨Z538,(R u101 Z1891 101),Z3651,Z538⟩,⟨Z877,Z2251,Z3938,Z877⟩,⟨Z1219,Z2647,(R Z4068 u32 32),Z1219⟩⟩,⟨⟨(R Z296 u69 69),Z1582,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z296 u69 69)⟩,⟨(R Z593 u92 92),(R u101 (R u71 Z1997 71) 101),Z3776,(R Z593 u92 92)⟩,⟨Z926,(R u101 Z2304 101),(R Z3965 u32 32),Z926⟩,⟨Z1322,(R Z2694 u114 114),Z4094,Z1322⟩⟩,⟨⟨(R u65 Z424 65),(R u101 (R u65 Z1698 65) 101),(R u128 Z3307 128),(R u65 Z424 65)⟩,⟨Z694,Z2117,Z3861,Z694⟩,⟨(R Z1017 u92 92),Z2378,Z4015,(R Z1017 u92 92)⟩,⟨(R Z1389 u92 92),Z2811,(R Z4126 u60 60),(R Z1389 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1402,(R Z2880 u64 64),Z4132⟩,⟨Z453,Z1726,Z3319,Z453⟩,⟨Z704,Z2161,Z3877,Z704⟩,⟨Z1028,Z2388,Z4026,Z1028⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1520,(R u58 (R u57 Z2952 57) 58),Z4148⟩,⟨Z493,Z1839,Z3508,Z493⟩,⟨Z802,Z2221,Z3920,Z802⟩,⟨(R u71 Z1174 71),(R (R Z2615 u49 49) u59 59),(R Z4047 u60 60),(R u71 Z1174 71)⟩⟩,⟨⟨Z183,Z1550,(R u121 Z3136 121),(R Z4166 u60 60)⟩,⟨Z547,(R u101 (R Z1904 u69 69) 101),Z3708,Z547⟩,⟨Z902,Z2257,Z3951,Z902⟩,⟨Z1232,Z2654,(R (R Z4073 u32 32) u114 114),Z1232⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1597,(R u128 Z3291 128),(R u71 (R Z333 u69 69) 71)⟩,⟨Z605,Z2028,Z3792,Z605⟩,⟨Z952,Z2344,Z3976,Z952⟩,⟨(R Z1339 u122 122),(R u101 Z2729 101),Z4102,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1470 u25 25) u61 61),(R u128 Z2894 128),Z4136⟩,⟨Z472,(R Z1761 u114 114),Z3333,Z472⟩,⟨(R u71 Z742 71),(R Z2168 u122 122),Z3882,(R u71 Z742 71)⟩,⟨Z1058,(R Z2456 u64 64),Z4030,Z1058⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1531,(R u58 (R u57 Z2956 57) 58),Z4152⟩,⟨Z522,Z1860,Z3528,Z522⟩,⟨(R u65 Z843 65),Z2227,Z3926,(R u65 Z843 65)⟩,⟨Z1194,Z2632,(R Z4059 u114 114),Z1194⟩⟩,⟨⟨Z187,Z1566,(R u121 Z3150 121),Z187⟩,⟨Z572,(R u101 Z1936 101),Z3758,Z572⟩,⟨(R Z913 u114 114),Z2263,Z3955,(R Z913 u114 114)⟩,⟨(R u121 Z1271 121),Z2666,(R Z4077 u32 32),(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z366 71),(R u128 Z1641 128),(R u128 Z3297 128),(R u71 Z366 71)⟩,⟨Z635,Z2061,Z3827,Z635⟩,⟨Z970,Z2365,(R Z3984 u32 32),Z970⟩,⟨(R (R Z1363 u25 25) u59 59),Z2768,Z4110,(R (R Z1363 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1497,(R u121 Z2939 121),Z4140⟩,⟨Z479,Z1787,Z3386,Z479⟩,⟨(R u71 Z751 71),(R (R Z2193 u41 41) u59 59),Z3896,(R u71 Z751 71)⟩,⟨Z1105,(R Z2461 u64 64),(R Z4035 u32 32),Z1105⟩⟩,⟨⟨Z155,Z1535,(R u121 Z3029 121),(R Z4156 u114 114)⟩,⟨Z529,Z1869,Z3589,Z529⟩,⟨Z864,Z2234,(R Z3933 u60 60),Z864⟩,⟨Z1210,Z2644,(R Z4065 u32 32),Z1210⟩⟩,⟨⟨Z287,Z1572,(R u128 Z3200 128),Z287⟩,⟨Z577,(R u101 Z1940 101),Z3763,Z577⟩,⟨Z919,Z2268,Z3959,Z919⟩,⟨(R u121 Z1279 121),Z2683,Z4088,(R u121 Z1279 121)⟩⟩,⟨⟨Z386,(R Z1653 u92 92),(R u128 Z3303 128),Z386⟩,⟨Z652,(R u121 Z2102 121),Z3831,Z652⟩,⟨Z999,Z2374,(R Z4002 u32 32),Z999⟩,⟨Z1381,(R Z2802 u114 114),Z4114,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1508,(R u121 Z2943 121),(R Z4144 u60 60)⟩,⟨Z483,Z1813,Z3432,Z483⟩,⟨Z790,Z2217,(R Z3909 u32 32),Z790⟩,⟨Z1128,(R u121 Z2525 121),Z4043,Z1128⟩⟩,⟨⟨Z178,Z1540,(R u121 Z3041 121),(R Z4162 u60 60)⟩,⟨Z540,(R u101 Z1892 101),Z3652,Z540⟩,⟨Z891,Z2252,Z3942,Z891⟩,⟨Z1220,Z2648,(R Z4069 u32 32),Z1220⟩⟩,⟨⟨(R Z298 u69 69),Z1584,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z298 u69 69)⟩,⟨(R Z595 u92 92),(R u101 (R u71 Z1999 71) 101),Z3784,(R Z595 u92 92)⟩,⟨Z945,(R u101 Z2307 101),Z3967,Z945⟩,⟨Z1331,(R Z2696 u114 114),Z4096,Z1331⟩⟩,⟨⟨(R u65 Z428 65),(R u101 (R u65 Z1703 65) 101),(R u128 Z3308 128),(R u65 Z428 65)⟩,⟨Z699,(R Z2139 u41 41),Z3868,Z699⟩,⟨(R Z1018 u92 92),Z2379,Z4016,(R Z1018 u92 92)⟩,⟨(R Z1390 u92 92),Z2815,(R Z4127 u60 60),(R Z1390 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1416 u32 32) u60 60),(R Z2881 u64 64),Z4133⟩,⟨Z467,Z1728,Z3321,Z467⟩,⟨(R u7 Z725 7),(R Z2164 u122 122),Z3878,(R u7 Z725 7)⟩,⟨Z1032,Z2392,Z4027,Z1032⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1527,(R u58 (R u57 Z2953 57) 58),Z4149⟩,⟨Z496,Z1843,Z3509,Z496⟩,⟨Z803,Z2222,Z3921,Z803⟩,⟨(R u71 Z1175 71),(R (R Z2616 u49 49) u59 59),Z4048,(R u71 Z1175 71)⟩⟩,⟨⟨Z184,Z1553,(R u121 Z3137 121),Z4167⟩,⟨Z568,(R u101 Z1932 101),Z3719,Z568⟩,⟨Z904,Z2258,Z3952,Z904⟩,⟨(R u121 Z1265 121),Z2659,(R Z4074 u32 32),(R u121 Z1265 121)⟩⟩,⟨⟨Z334,Z1598,(R u128 Z3294 128),Z334⟩,⟨Z609,Z2031,Z3806,Z609⟩,⟨Z958,Z2345,(R Z3977 u60 60),Z958⟩,⟨(R (R Z1340 u92 92) u122 122),(R u101 Z2740 101),Z4105,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1494,(R u121 Z2936 121),(R Z4137 u60 60)⟩,⟨Z476,(R Z1763 u114 114),Z3339,Z476⟩,⟨(R u71 Z745 71),(R Z2169 u122 122),Z3883,(R u71 Z745 71)⟩,⟨Z1076,(R Z2458 u64 64),(R Z4031 u60 60),Z1076⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1532,(R u121 Z3026 121),(R Z4153 u114 114)⟩,⟨Z523,Z1865,Z3572,Z523⟩,⟨(R u65 Z845 65),Z2228,(R Z3928 u114 114),(R u65 Z845 65)⟩,⟨Z1195,Z2641,(R Z4062 u60 60),Z1195⟩⟩,⟨⟨Z190,Z1568,Z3158,Z190⟩,⟨Z573,(R u101 Z1937 101),Z3759,Z573⟩,⟨(R Z915 u114 114),Z2264,Z3956,(R Z915 u114 114)⟩,⟨(R u121 Z1274 121),Z2680,(R Z4078 u32 32),(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z367 71),(R u128 Z1642 128),(R u128 Z3300 128),(R u71 Z367 71)⟩,⟨Z644,(R u121 Z2093 121),Z3828,Z644⟩,⟨Z992,Z2367,(R Z3993 u114 114),Z992⟩,⟨(R (R Z1364 u25 25) u59 59),Z2771,(R Z4111 u60 60),(R (R Z1364 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1498,(R u121 Z2940 121),(R Z4141 u114 114)⟩,⟨Z480,Z1788,Z3390,Z480⟩,⟨Z771,(R (R Z2194 u41 41) u59 59),Z3898,Z771⟩,⟨Z1119,Z2465,Z4037,Z1119⟩⟩,⟨⟨Z158,Z1537,(R u121 Z3038 121),(R Z4157 u114 114)⟩,⟨Z531,(R u37 (R Z1888 u5 5) 37),Z3620,Z531⟩,⟨Z865,Z2236,(R Z3934 u60 60),Z865⟩,⟨Z1213,Z2645,(R Z4066 u32 32),Z1213⟩⟩,⟨⟨Z290,Z1580,(R Z3209 u122 122),Z290⟩,⟨Z579,(R u37 (R u7 Z1971 7) 37),Z3764,Z579⟩,⟨Z922,Z2269,Z3963,Z922⟩,⟨(R u121 Z1280 121),Z2691,Z4090,(R u121 Z1280 121)⟩⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R u37 (R u1 Z1672 1) 37),(R u128 Z3305 128),(R (R Z410 u25 25) u41 41)⟩,⟨Z679,(R u121 Z2106 121),Z3832,Z679⟩,⟨Z1002,Z2375,(R Z4011 u114 114),Z1002⟩,⟨Z1384,Z2806,(R Z4120 u114 114),Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1509,(R u121 Z2944 121),Z4145⟩,⟨Z485,Z1814,Z3436,Z485⟩,⟨Z796,Z2218,(R Z3910 u32 32),Z796⟩,⟨(R u71 Z1163 71),(R u121 Z2529 121),(R Z4044 u114 114),(R u71 Z1163 71)⟩⟩,⟨⟨Z179,Z1543,(R u128 Z3084 128),Z4163⟩,⟨Z541,(R u101 Z1898 101),Z3654,Z541⟩,⟨Z892,Z2253,Z3943,Z892⟩,⟨Z1222,Z2650,(R Z4070 u32 32),Z1222⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1585,(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z596 u92 92),(R u101 (R u71 Z2000 71) 101),Z3787,(R Z596 u92 92)⟩,⟨Z947,(R u101 Z2311 101),Z3971,Z947⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z2699 u114 114),(R Z4097 u60 60),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z440,(R u101 (R u65 Z1704 65) 101),(R u128 Z3309 128),Z440⟩,⟨Z700,Z2144,Z3873,Z700⟩,⟨(R Z1020 u92 92),Z2381,(R Z4019 u32 32),(R Z1020 u92 92)⟩,⟨(R Z1391 u92 92),Z2850,Z4128,(R Z1391 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2296097 ok2296097)
