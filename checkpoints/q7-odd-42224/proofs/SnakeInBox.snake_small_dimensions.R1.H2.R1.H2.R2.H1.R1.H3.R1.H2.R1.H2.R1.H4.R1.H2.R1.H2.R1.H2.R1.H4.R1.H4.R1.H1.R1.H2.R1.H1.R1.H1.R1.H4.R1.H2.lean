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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 16912449603) (lf 29140078338083) (lf 29140078338083)) (lf 12953575613) (lf 129757943185604)) (node (node (lf 918820095555379332) (lf 3441003) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044928033423917192) (lf 1053962173398220994) (lf 68727060930605)) (node (node (lf 7822230220957885309074) (lf 13087473688) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 106114751766673) (lf 119311441748167) (lf 16712130743)) (node (node (lf 981886983952629915) (lf 109963242962996) (lf 981886983952629915) (lf 981886983952629915)) (lf 33539064504365) (lf 68725987057693) (lf 1144052859925168320))) (node (node (node (lf 10000343173) (lf 3326271) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 14362001487) (lf 99517413499013) (lf 99517413499013)) (lf 46734412128261) (lf 9076870068535266394278)) (node (node (lf 10805715085) (lf 3375485) (lf 10805715085) (lf 10805715085)) (lf 837765199746654370) (lf 909391) (lf 62129856929895)) (node (node (lf 118208171548823) (lf 102265050841116) (lf 118208171548823) (lf 118208171548823)) (lf 6863008549520194945170) (lf 53332287332377) (lf 16980598971)) (node (node (lf 6375612447) (lf 13893025846) (lf 6375612447) (lf 6375612447)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3178761))) (node (node (node (lf 1630343) (lf 3244363) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 131955623329876) (lf 127004935774371) (lf 127004935774371)) (lf 98531217821735768159698950) (lf 132506789404873)) (node (node (lf 14161207443) (lf 11275395112) (lf 14161207443) (lf 14161207443)) (lf 6936768500368374268044) (lf 8265082710607389065360) (lf 9372026984762097385646)) (node (node (lf 84628054144109948558278664) (lf 12886278184) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1396149973103861782) (lf 136903762026649) (lf 16980353213)) (node (node (lf 8191210140627843104918) (lf 126456320278586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401697964) (lf 140202699612375) (lf 3473689))) (node (node (node (lf 110512261177481) (lf 3318163) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112224777) (lf 16644882534) (lf 57727112224777) (lf 57727112224777)) (lf 128107668971721) (lf 1925227)) (node (node (lf 117108257235091) (lf 15033491552) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 117112149942421) (lf 2023651)) (node (node (lf 1269787) (lf 13087637548) (lf 1269787) (lf 1269787)) (lf 31339772715033) (lf 14832853147) (lf 17114800369)) (node (node (lf 123708011454617) (lf 16913006716) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405471) (lf 8302034753247350751392) (lf 3424553)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 13422420040) (lf 95119098552483) (lf 95119098552483)) (lf 12953559201) (lf 129757942939812)) (node (node (lf 1187975) (lf 3342703) (lf 1187975) (lf 1187975)) (lf 32438747504683) (lf 14832771277) (lf 16980484331)) (node (node (lf 30238247673875) (lf 116558433779736) (lf 30238247673875) (lf 30238247673875)) (lf 132503030800529) (lf 8191327264458147414166) (lf 16577781975)) (node (node (lf 15944730714125) (lf 117659824472116) (lf 15944730714125) (lf 15944730714125)) (lf 68723570860077) (lf 139103322218715) (lf 3252619))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 15436734566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14295834821) (lf 9076870067985174806694)) (node (node (lf 14026940553) (lf 3473789) (lf 14026940553) (lf 14026940553)) (lf 1417261) (lf 1958095) (lf 69826572574767)) (node (node (lf 118209782210711) (lf 13892812828) (lf 118209782210711) (lf 118209782210711)) (lf 103915996995733) (lf 119311441764553) (lf 16846250171)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (lf 139100906021021) (lf 1826911) (lf 3244303))) (node (node (node (lf 40134925950981) (lf 3457357) (lf 40134925950981) (lf 40134925950981)) (node (lf 100617059360931) (lf 123159664394326) (lf 100617059360931) (lf 100617059360931)) (lf 8486466157489704943750) (lf 128108608430249)) (node (node (lf 15944596496403) (lf 12214919222) (lf 15944596496403) (lf 15944596496403)) (lf 8707709976289488437388) (lf 14295916691) (lf 13577312605488510992432)) (node (node (lf 84628054252200188107194376) (lf 13892911144) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015642841255) (lf 136903761928345) (lf 210015244632158)) (node (node (lf 18143888220177) (lf 139650460008506) (lf 18143888220177) (lf 18143888220177)) (lf 34638576148527) (lf 9371954918370892693662) (lf 3277083))) (node (node (node (lf 7379454313395251101828) (lf 3473761) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347790445215167578120) (lf 138554572243056) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8560262142083443769480) (lf 16040960235)) (node (node (lf 86321931657349) (lf 2031623) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 121510330671253) (lf 2056403)) (node (node (lf 10404368998033204142098) (lf 117659287601196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1414164371881812010) (lf 14698569883) (lf 17114603713)) (node (node (lf 1335331) (lf 1695939) (lf 1335331) (lf 1335331)) (lf 140200686117047) (lf 15772475619) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 123158724870216) (lf 11611185315) (lf 11611185315)) (lf 581699) (lf 1612345848116068390)) (node (node (lf 1433735) (lf 3457393) (lf 1433735) (lf 1433735)) (lf 102816082665643) (lf 13758931085) (lf 16175177933)) (node (node (lf 47832447000599) (lf 131951596797976) (lf 47832447000599) (lf 47832447000599)) (lf 12550840499) (lf 9076798001593970114710) (lf 16712130793)) (node (node (lf 121506572230805) (lf 16644472884) (lf 121506572230805) (lf 121506572230805)) (lf 68723570810909) (lf 123709890928845) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3375433) (lf 13221798021) (lf 13221798021)) (node (lf 30239724216359) (lf 2031823) (lf 30239724216359) (lf 30239724216359)) (lf 117111747289221) (lf 57731273269289)) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59926672416781) (lf 53331750395921) (lf 110621361578709332567638062)) (node (node (lf 7896026205551422750854) (lf 131951865233436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103366241173652) (lf 136903762043081) (lf 1711436585126035516)) (node (node (lf 12819112095) (lf 139650191573046) (lf 12819112095) (lf 12819112095)) (lf 106115557073053) (lf 53332690001951) (lf 3375377))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 138552827412566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 99135754491495030974873608) (lf 16712016073)) (node (node (lf 29139004497941) (lf 1597575) (lf 29139004497941) (lf 29139004497941)) (lf 91277957943850287122169894) (lf 8043744303020015894674) (lf 13577312604388730732592)) (node (node (lf 119307817394327) (lf 131952670539816) (lf 119307817394327) (lf 119307817394327)) (lf 855784546461073558) (lf 9150593986187843141784) (lf 1720444884026638398)) (node (node (lf 106113677910173) (lf 1572943) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705567) (lf 53332690051105) (lf 3522845))) (node (node (node (lf 24740957921293) (lf 3359079) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318121824421) (lf 139654889193596) (lf 97318121824421) (lf 97318121824421)) (lf 1679555) (lf 16846282987)) (node (node (lf 117108257235077) (lf 17046683655) (lf 117108257235077) (lf 117108257235077)) (lf 62125695672361) (lf 990909030104334484) (lf 1728691)) (node (node (lf 102814874558611) (lf 16644407340) (lf 102814874558611) (lf 102814874558611)) (lf 138001528610971) (lf 53332555817045) (lf 16980517089)) (node (node (lf 12013838499) (lf 15033172035) (lf 12013838499) (lf 12013838499)) (lf 140200551866543) (lf 15638225093) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3195197) (lf 1089541) (lf 1089541)) (node (lf 11611218085) (lf 138551887888456) (lf 11611218085) (lf 11611218085)) (lf 1859779) (lf 128108608413863)) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (lf 129205167038635) (lf 8707854109071898083468) (lf 15906480301)) (node (node (lf 87421443301523) (lf 92369446043676) (lf 87421443301523) (lf 87421443301523)) (lf 12282388643) (lf 53332287348809) (lf 136905708339416)) (node (node (lf 8117414157133615939724) (lf 12886392886) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187757) (lf 121510330736797) (lf 3449251))) (node (node (node (lf 581639) (lf 3490121) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 17047347326) (lf 56628540203047) (lf 56628540203047)) (lf 1630279) (lf 16712016103)) (node (node (lf 12013707411) (lf 3506559) (lf 12013707411) (lf 12013707411)) (lf 130303739125925) (lf 62128917192721) (lf 140203773485287)) (node (node (lf 18143619768329) (lf 94569274638376) (lf 18143619768329) (lf 18143619768329)) (lf 1499191) (lf 136904298930389) (lf 139105067180253)) (node (node (lf 14966579355) (lf 13893058618) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 123710025195735) (lf 3211543))) (node (node (node (lf 92919001325701) (lf 3490135) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128487) (lf 16644833376) (lf 57727649128487) (lf 57727649128487)) (lf 119310502125765) (lf 136905372803241)) (node (node (lf 29139004465157) (lf 14227767303) (lf 29139004465157) (lf 29139004465157)) (lf 16040468655) (lf 121510599237843) (lf 16175177937)) (node (node (lf 972865490711134356) (lf 98967589650476) (lf 972865490711134356) (lf 972865490711134356)) (lf 1107989974220062870) (lf 1558297154291458074) (lf 9408965512754617893054)) (node (node (lf 106113677893777) (lf 15033958496) (lf 106113677893777) (lf 106113677893777)) (lf 11732696719070832476190) (lf 12986944728738600517664) (lf 3211559))) (node (node (node (lf 42334217805837) (lf 3506535) (lf 42334217805837) (lf 42334217805837)) (lf 128104984289447) (lf 1925327) (lf 1941613)) (node (node (lf 117110136348821) (lf 98966247473176) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783085) (lf 1540282755513507910) (lf 696373)) (node (node (lf 120407194820755) (lf 102266661453876) (lf 120407194820755) (lf 120407194820755)) (lf 9224227824150619963546) (lf 68725987057749) (lf 16712081601)) (node (node (lf 15235080355) (lf 16107044931) (lf 15235080355) (lf 15235080355)) (lf 9371810785588751483038) (lf 15906709701) (lf 3473717))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 16913031292) (lf 29140078370853) (lf 29140078370853)) (lf 12953575601) (lf 129757943185572)) (node (node (lf 918828891648401540) (lf 3211631) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915957384) (lf 7315529805) (lf 62129722466349)) (node (node (lf 7822230218758660702340) (lf 109961363914776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132504104607917) (lf 119311441748119) (lf 17114783975)) (node (node (lf 981886983952621714) (lf 12080242740) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064504349) (lf 68725718556701) (lf 3187075))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 14362992726) (lf 12148121765) (lf 12148121765)) (lf 11953868503918561476612) (lf 8781695141208057757862)) (node (node (lf 11879456909) (lf 3391869) (lf 11879456909) (lf 11879456909)) (lf 1053937981860438178) (lf 1712335) (lf 69826572574827)) (node (node (lf 118209782161559) (lf 12886179868) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 48933972287513) (lf 17114816747)) (node (node (lf 2080595991) (lf 116560447045686) (lf 2080595991) (lf 2080595991)) (lf 139100906021045) (lf 9298167940976811344028) (lf 3227913))) (node (node (node (lf 1122313) (lf 3260747) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 16644735060) (lf 100617059377319) (lf 100617059377319)) (lf 127008023060679) (lf 132506789404841)) (node (node (lf 12013756563) (lf 11543830572) (lf 12013756563) (lf 12013756563)) (lf 8707709976289488486564) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 84628054252200188107210772) (lf 13087604776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146674501730326) (lf 136904298930377) (lf 139104127525053)) (node (node (lf 1318945) (lf 131953878499386) (lf 1318945) (lf 1318945)) (lf 9298023808194401632412) (lf 122610245099679) (lf 3490073))) (node (node (node (lf 110512261243017) (lf 3375457) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728186064937) (lf 138553901154406) (lf 57728186064937) (lf 57728186064937)) (lf 8560262142083443769540) (lf 7449976939)) (node (node (lf 99516339626131) (lf 15436144742) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 121510599237829) (lf 2023635)) (node (node (lf 32437673631771) (lf 109962706092076) (lf 32437673631771) (lf 32437673631771)) (lf 31339638497305) (lf 14967070931) (lf 17114800353)) (node (node (lf 8264866511433774596240) (lf 17047224446) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117051) (lf 1892579) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 13893173320) (lf 99517145063587) (lf 99517145063587)) (lf 12953460897) (lf 1892455)) (node (node (lf 1302673) (lf 3375473) (lf 1302673) (lf 1302673)) (lf 32438613270563) (lf 15906513101) (lf 15906726061)) (node (node (lf 47830433718291) (lf 117657945423896) (lf 47830433718291) (lf 47830433718291)) (lf 8855234388183685070992) (lf 9076798002144061571222) (lf 16577781943)) (node (node (lf 51129505521685) (lf 123157382692916) (lf 51129505521685) (lf 51129505521685)) (lf 68723570860061) (lf 139103053766869) (lf 3285391))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 16107044943) (lf 1368103) (lf 1368103)) (lf 117111478853765) (lf 1908841)) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (lf 26941055131685) (lf 1712209) (lf 69826438324327)) (node (node (lf 6715326495144419672198) (lf 116558702215196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 99517816152213) (lf 136903762043093) (lf 16846119099)) (node (node (lf 86441664369572614550798358) (lf 131953610063926) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138605) (lf 53332690034775) (lf 3260687))) (node (node (node (lf 22541666230281) (lf 3178833) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875298467) (lf 126458199326806) (lf 127005875298467) (lf 127005875298467)) (lf 1646665) (lf 16712081641)) (node (node (lf 46730922074131) (lf 12483354682) (lf 46730922074131) (lf 46730922074131)) (lf 3288719399) (lf 14698602707) (lf 111225344864161882050265136)) (node (node (lf 84122774184073) (lf 116559507521576) (lf 84122774184073) (lf 84122774184073)) (lf 100617327796375) (lf 9150593986187843240136) (lf 210015244632126)) (node (node (lf 53328528777241) (lf 1572931) (lf 53328528777241) (lf 53328528777241)) (lf 34638576148511) (lf 1843297) (lf 3326235))) (node (node (node (lf 7379454317793297612932) (lf 3490145) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 89464347826474012186542088) (lf 139654083887216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8560262142083443753096) (lf 15906726115)) (node (node (lf 99516339658901) (lf 2031751) (lf 99516339658901) (lf 99516339658901)) (lf 26941189365801) (lf 990910679573217476) (lf 2056371)) (node (node (lf 87421711769747) (lf 123156845821996) (lf 87421711769747) (lf 87421711769747)) (lf 1414164371881811994) (lf 16846119067) (lf 16980582641)) (node (node (lf 1306066984232058915) (lf 14228676692) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 105015911309487) (lf 15504007331) (lf 3375405)))) (node (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 12148056227) (lf 126457259802696) (lf 12148056227) (lf 12148056227)) (lf 1614019) (lf 13208364209916567142438)) (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (lf 129204361732267) (lf 15906611405) (lf 16175177901)) (node (node (lf 47832446984211) (lf 16644243480) (lf 47832446984211) (lf 47832446984211)) (lf 12148170915) (lf 1777753) (lf 16712130777)) (node (node (lf 6936696433977169445004) (lf 138550545711156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570745373) (lf 139103322218709) (lf 3391749))) (node (node (node (lf 73735) (lf 3408201) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 16912449615) (lf 56628003282983) (lf 56628003282983)) (lf 13758931077) (lf 62129453998121)) (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (lf 59926403915789) (lf 62128917192777) (lf 132507192090855)) (node (node (lf 1253401) (lf 16644276252) (lf 1253401) (lf 1253401)) (lf 99517749035156) (lf 119311441666201) (lf 16980599021)) (node (node (lf 14966595743) (lf 12886425658) (lf 14966595743) (lf 14966595743)) (lf 139101174472877) (lf 69825498701855) (lf 3408145))) (node (node (node (lf 79790579942186610048679940) (lf 3408215) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 139652339056726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 99135754527523827993837576) (lf 16712016041)) (node (node (lf 46731190542357) (lf 13422362631) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 1744981) (lf 16175194349)) (node (node (lf 119307280507017) (lf 16644374568) (lf 119307280507017) (lf 119307280507017)) (lf 1107989974220161190) (lf 9150593986187708924056) (lf 17114816751)) (node (node (lf 106113677910169) (lf 1695936) (lf 106113677910169) (lf 106113677910169)) (lf 69823216672815) (lf 53332689952801) (lf 3440927))) (node (node (node (lf 42334217707533) (lf 3408231) (lf 42334217707533) (lf 42334217707533)) (lf 92919941079177) (lf 1794253) (lf 16040943787)) (node (node (lf 117110136316053) (lf 17046757502) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672337) (lf 990910679573102740) (lf 1126035161941164210)) (node (node (lf 120407060603027) (lf 138550008840236) (lf 120407060603027) (lf 120407060603027)) (lf 7010609527555859234970) (lf 68725987057755) (lf 16980517057)) (node (node (lf 15235063971) (lf 15033983072) (lf 15235063971) (lf 15235063971)) (lf 140200551866527) (lf 15906660549) (lf 3375413)))) (node (node (node (node (lf 2483101701) (lf 3244349) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 139651399532616) (lf 99517145063557) (lf 99517145063557)) (lf 1613893) (lf 131407143526599)) (node (node (lf 5435957257) (lf 3449251) (lf 5435957257) (lf 5435957257)) (lf 102816082649251) (lf 663631) (lf 139104127393965)) (node (node (lf 100615582834835) (lf 94568469331996) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 53332287348761) (lf 17114833147)) (node (node (lf 8117414155484147122316) (lf 13087719478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187741) (lf 139103053717661) (lf 3482023))) (node (node (node (lf 1122439) (lf 3539273) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 117661971955796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687899719) (lf 15638257865)) (node (node (lf 14161191059) (lf 3539327) (lf 14161191059) (lf 14161191059)) (lf 130304812884139) (lf 101553901283135817486237712) (lf 131407411994799)) (node (node (lf 31338296188951) (lf 98967321215016) (lf 31338296188951) (lf 31338296188951)) (lf 34638441930775) (lf 123709622493337) (lf 139105067180221)) (node (node (lf 12819095703) (lf 116560715481146) (lf 12819095703) (lf 12819095703)) (lf 139100905971869) (lf 123710025195679) (lf 3375385))) (node (node (node (lf 110512261111941) (lf 3539287) (lf 110512261111941) (lf 110512261111941)) (node (lf 57728185999399) (lf 138553498501216) (lf 57728185999399) (lf 57728185999399)) (lf 128107668906183) (lf 132506789159081)) (node (node (lf 46731190509573) (lf 14228185172) (lf 46731190509573) (lf 46731190509573)) (lf 11745452199) (lf 119311307530437) (lf 16175145169)) (node (node (lf 972861642219094152) (lf 100067101294636) (lf 972861642219094152) (lf 972861642219094152)) (lf 9076653868811560468630) (lf 14967087323) (lf 17114833145)) (node (node (lf 123708011454621) (lf 15436611686) (lf 123708011454621) (lf 123708011454621)) (lf 11732696719070564040734) (lf 12986944728738332016672) (lf 3227943))) (node (node (node (lf 95118293082253) (lf 3539303) (lf 95118293082253) (lf 95118293082253)) (lf 128104447385737) (lf 1794243) (lf 62129722712109)) (node (node (lf 117110136283269) (lf 100065759117336) (lf 117110136283269) (lf 117110136283269)) (lf 106114751783081) (lf 1540282755513507862) (lf 17114800375)) (node (node (lf 120409073901723) (lf 12886376500) (lf 120409073901723) (lf 120409073901723)) (lf 9224218816401005428890) (lf 53332555767837) (lf 16711950529)) (node (node (lf 8338730055520019054755) (lf 16107724912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9371810785588483047582) (lf 15906709669) (lf 3506485))))) (node (node (node (node (node (lf 1106053) (lf 3473719) (lf 1106053) (lf 1106053)) (node (lf 24741763391493) (lf 17046683715) (lf 24741763391493) (lf 24741763391493)) (lf 12953575585) (lf 127558517031076)) (node (node (lf 918828892453707908) (lf 3285391) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044931881915941000) (lf 100344827939109294114897932) (lf 68726792233005)) (node (node (lf 7822230220957885309060) (lf 10201194520) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751733905) (lf 119311441649815) (lf 17114783959)) (node (node (lf 1286173) (lf 13893009460) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 68725718491165) (lf 3195139))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 15033172047) (lf 11611185285) (lf 11611185285)) (lf 117111747322053) (lf 9076843046387410583718)) (node (node (lf 10805715081) (lf 3416479) (lf 10805715081) (lf 10805715081)) (lf 1053944579064430763) (lf 1695943) (lf 69826572574823)) (node (node (lf 100615985488019) (lf 13087506460) (lf 100615985488019) (lf 100615985488019)) (lf 11363464596172608667668) (lf 53332287234073) (lf 17114816731)) (node (node (lf 6375596059) (lf 117659958689846) (lf 6375596059) (lf 6375596059)) (lf 103916399599773) (lf 9298167940976811278492) (lf 3162383))) (node (node (node (lf 22541666164741) (lf 3342667) (lf 22541666164741) (lf 22541666164741)) (node (lf 127005338443943) (lf 138552693194836) (lf 127005338443943) (lf 127005338443943)) (lf 7896134315035445444742) (lf 136904835915977)) (node (node (lf 7748434236364146507923) (lf 12080021511) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488486540) (lf 14430150867) (lf 62129856946257)) (node (node (lf 84628054252196339615170568) (lf 109962437656616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11437260579666835849238) (lf 123709622395033) (lf 1139548160517701820)) (node (node (lf 53328528793629) (lf 16644522042) (lf 53328528793629) (lf 53328528793629)) (lf 9298023808193998979228) (lf 8265145767599913156766) (lf 3522841))) (node (node (node (lf 6198790635083801870468) (lf 3408225) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728185999369) (lf 139653412798566) (lf 57728185999369) (lf 57728185999369)) (lf 8560226109437932765320) (lf 7449960491)) (node (node (lf 117108525670547) (lf 16107044871) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 121510599237781) (lf 2023603)) (node (node (lf 32437539397651) (lf 13892943916) (lf 32437539397651) (lf 32437539397651)) (lf 1405154423445291048) (lf 16846151899) (lf 17114800321)) (node (node (lf 8265006124671624773784) (lf 13422362691) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115691372719) (lf 1925347) (lf 3506473)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 11342749859) (lf 116561655005256) (lf 11342749859) (lf 11342749859)) (lf 869299194305052832) (lf 1612349146718330950)) (node (node (lf 1433745) (lf 3408241) (lf 1433745) (lf 1433745)) (lf 58827831877675) (lf 14832738501) (lf 139104127639725)) (node (node (lf 30238650343447) (lf 123155503644696) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320592) (lf 9076770979996205891734) (lf 16577650871)) (node (node (lf 85837127663781805736280084) (lf 126455917625396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33538661785629) (lf 121510733455517) (lf 3293443))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (node (lf 30239321546787) (lf 16107823216) (lf 30239321546787) (lf 30239321546787)) (lf 13490495621) (lf 62129454243913)) (node (node (lf 14027071633) (lf 3539325) (lf 14027071633) (lf 14027071633)) (lf 59926672416805) (lf 53331750395977) (lf 69826438291503)) (node (node (lf 7895918115861830975622) (lf 117658213859356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103915996881045) (lf 119311441764505) (lf 9372081034554964132026)) (node (node (lf 10805829787) (lf 16644489270) (lf 10805829787) (lf 10805829787)) (lf 106115557138589) (lf 69825498701915) (lf 3293455))) (node (node (node (lf 40133852274697) (lf 3375445) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875364007) (lf 131955757547606) (lf 127005875364007) (lf 127005875364007)) (lf 99135754527527676485877828) (lf 16175145161)) (node (node (lf 29139004465171) (lf 1572871) (lf 29139004465171) (lf 29139004465171)) (lf 7449485359) (lf 14430134419) (lf 13577312605488510795824)) (node (node (lf 119307280507029) (lf 117659019165736) (lf 119307280507029) (lf 119307280507029)) (lf 105015642742935) (lf 8265118743802991411352) (lf 210015244501054)) (node (node (lf 53328528777233) (lf 1597632) (lf 53328528777233) (lf 53328528777233)) (lf 69823216705591) (lf 53332690051161) (lf 3375389))) (node (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 89464347826477860678582280) (lf 16913465468) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12175328519692063703106) (lf 16846266603)) (node (node (lf 117108525703317) (lf 16912449543) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688749) (lf 990910679573217428) (lf 1859795)) (node (node (lf 102815008792731) (lf 126455380754476) (lf 102815008792731) (lf 102815008792731)) (lf 1414163272302936090) (lf 9224371956933029675162) (lf 16980582625)) (node (node (lf 11208532131) (lf 14362001475) (lf 11208532131) (lf 11208532131)) (lf 105015911309471) (lf 15772442787) (lf 3522861)))) (node (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 131954818023496) (lf 99517413531813) (lf 99517413531813)) (lf 1630403) (lf 1612349146650951718)) (node (node (lf 1695919) (lf 3506545) (lf 1695919) (lf 1695919)) (lf 102815948431523) (lf 14832738445) (lf 16980484301)) (node (node (lf 47832447049751) (lf 138548666662936) (lf 47832447049751) (lf 47832447049751)) (lf 12148170899) (lf 53332287348821) (lf 136905775456473)) (node (node (lf 8117288054694580748428) (lf 139650057355316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11658900734476825231388) (lf 123709890928797) (lf 3416479))) (node (node (node (lf 188423) (lf 3424585) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 16913129596) (lf 56628540153895) (lf 56628540153895)) (lf 14295801989) (lf 1621357445551800392)) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (lf 90671650296583557193433100) (lf 53331750363153) (lf 140203907735783)) (node (node (lf 18143619768341) (lf 138548935098396) (lf 18143619768341) (lf 18143619768341)) (lf 846776247694688404) (lf 136903762043033) (lf 16980599005)) (node (node (lf 10671579287) (lf 13087752250) (lf 10671579287) (lf 10671579287)) (lf 139101174472861) (lf 69825364451415) (lf 3457297))) (node (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (node (lf 1384489) (lf 126458870415456) (lf 1384489) (lf 1384489)) (lf 99135754527527676485877768) (lf 15638012073)) (node (node (lf 46730922074117) (lf 13422878792) (lf 46730922074117) (lf 46730922074117)) (lf 11879702695) (lf 51132995510293) (lf 132507192107217)) (node (node (lf 720660063086346376) (lf 138549740404776) (lf 720660063086346376) (lf 720660063086346376)) (lf 1107989974220161174) (lf 1794139) (lf 17114718399)) (node (node (lf 88521223381137) (lf 14228652116) (lf 88521223381137) (lf 88521223381137)) (lf 69823216672799) (lf 53332555735073) (lf 3522847))) (node (node (node (lf 24740957888517) (lf 3424615) (lf 24740957888517) (lf 24740957888517)) (lf 128104447402149) (lf 1925325) (lf 16846250155)) (node (node (lf 99516339626117) (lf 92369177608216) (lf 99516339626117) (lf 99516339626117)) (lf 62125695639569) (lf 1761367) (lf 1024085)) (node (node (lf 120409073885339) (lf 139649520484396) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150620029098) (lf 53332555816989) (lf 16980385985)) (node (node (lf 11476983971) (lf 15435874371) (lf 11476983971) (lf 11476983971)) (lf 140200551833775) (lf 15906660517) (lf 3391797)))) (node (node (node (node (lf 4630585349) (lf 3277117) (lf 4630585349) (lf 4630585349)) (node (lf 12148088997) (lf 14227767375) (lf 12148088997) (lf 12148088997)) (lf 42336097181701) (lf 131407143297191)) (node (node (lf 82209907429036952849055752) (lf 3187075) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129205167055019) (lf 647239) (lf 9298240007368015970476)) (node (node (lf 118207768879251) (lf 98966515908636) (lf 118207768879251) (lf 118207768879251)) (lf 12550824099) (lf 48934106505241) (lf 16980599019)) (node (node (lf 8117414157133615890572) (lf 109963377180726) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472891) (lf 139103053652125) (lf 3547567))) (node (node (node (lf 1237127) (lf 3162443) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 123159530176596) (lf 96218610196643) (lf 96218610196643)) (lf 98530627489893313900199942) (lf 15638257833)) (node (node (lf 10403111059) (lf 10201653272) (lf 10403111059) (lf 10403111059)) (lf 130304812916909) (lf 132506252353737) (lf 9372026984762366017742)) (node (node (lf 31337759301641) (lf 100066832859176) (lf 31337759301641) (lf 31337759301641)) (lf 34638307581975) (lf 136903762026697) (lf 16980484317)) (node (node (lf 14966579351) (lf 117660227125306) (lf 14966579351) (lf 14966579351)) (lf 139100905906333) (lf 140202833862871) (lf 3408153))) (node (node (node (lf 92919001391241) (lf 3391835) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241161) (lf 139653010145376) (lf 57727112241161) (lf 57727112241161)) (lf 119310502125705) (lf 136904835670185)) (node (node (lf 86321931657363) (lf 14362001415) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 121510330785989) (lf 8892402629997261095088)) (node (node (lf 972865490711134344) (lf 102266124582956) (lf 972865490711134344) (lf 972865490711134344)) (lf 31339772813353) (lf 14832853203) (lf 17114833137)) (node (node (lf 106113677861009) (lf 16107700336) (lf 106113677861009) (lf 106113677861009)) (lf 106115691405495) (lf 12986944727638820388896) (lf 3375401))) (node (node (node (lf 112710479126669) (lf 3178857) (lf 112710479126669) (lf 112710479126669)) (lf 792726454291169416) (lf 1925315) (lf 68726792478765)) (node (node (lf 6641530511650192507012) (lf 102264782405656) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849705) (lf 1540279456911376406) (lf 16712130791)) (node (node (lf 120409073868947) (lf 12080144436) (lf 120409073868947) (lf 120409073868947)) (lf 9224227823600260169882) (lf 68725987057741) (lf 16175079617)) (node (node (lf 1351717) (lf 2031683) (lf 1351717) (lf 1351717)) (lf 9371806279240076607646) (lf 15637979301) (lf 3522869))))) (node (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 29140078338053) (lf 17047249022) (lf 29140078338053) (lf 29140078338053)) (lf 12953559217) (lf 129757540286628)) (node (node (lf 9961593105864873607174) (lf 3309935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1400875) (lf 14027432133) (lf 16175177963)) (node (node (lf 1237015) (lf 13892780056) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 9076798002144061571270) (lf 17114783927)) (node (node (lf 18143888236565) (lf 116560312827956) (lf 18143888236565) (lf 18143888236565)) (lf 33539064438813) (lf 123709890978005) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 15034081376) (lf 12148056197) (lf 12148056197)) (lf 13758963909) (lf 9076870068535266164902)) (node (node (lf 11879456905) (lf 3441021) (lf 11879456905) (lf 11879456905)) (lf 1053944578930204834) (lf 1827023) (lf 62129856897071)) (node (node (lf 118209782145171) (lf 109961632350236) (lf 118209782145171) (lf 118209782145171)) (lf 103915996995749) (lf 123709622509781) (lf 17114816699)) (node (node (lf 6375596055) (lf 123157516910646) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 9298167940976408625308) (lf 3211535))) (node (node (node (lf 40133852209157) (lf 3440973) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875314855) (lf 139652204838996) (lf 127005875314855) (lf 127005875314855)) (lf 8486430125394151096454) (lf 136904835915945)) (node (node (lf 1220629) (lf 12080701492) (lf 1220629) (lf 1220629)) (lf 8707709974640019669132) (lf 14698586323) (lf 13577312605488510992464)) (node (node (lf 84628054252200188107210760) (lf 11274936360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396149973036613654) (lf 136904298930329) (lf 2089087)) (node (node (lf 53328528793625) (lf 138550948364346) (lf 53328528793625) (lf 53328528793625)) (lf 1564735) (lf 9371954918371161129118) (lf 3244315))) (node (node (node (lf 7379382255801213173892) (lf 3440993) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678582308) (lf 16644964464) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8560262138234951729288) (lf 1630363545496281130)) (node (node (lf 117110136283283) (lf 16107233392) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715651750) (lf 119311307415701) (lf 2056419)) (node (node (lf 50031738724379) (lf 116559775957036) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 14967070875) (lf 17114734785)) (node (node (lf 8265006124671490523280) (lf 13423370312) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691372703) (lf 1859747) (lf 3522857)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 117661166649416) (lf 99517413499043) (lf 99517413499043)) (lf 565315) (lf 1612349146718330918)) (node (node (lf 1302663) (lf 3441009) (lf 1302663) (lf 1302663)) (lf 10994736874783114616866) (lf 15906480325) (lf 16980517101)) (node (node (lf 47830836387863) (lf 126454038577176) (lf 47830836387863) (lf 47830836387863)) (lf 12282405043) (lf 9076798002144061472918) (lf 9372063017957162926262)) (node (node (lf 85837127663781805736230924) (lf 131953475846196) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570810925) (lf 139103053766813) (lf 3326211))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 56627600613411) (lf 2031695) (lf 56627600613411) (lf 56627600613411)) (lf 14295867589) (lf 62129454243881)) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (lf 59927477755949) (lf 62128917192781) (lf 110620845065368920025317422)) (node (node (lf 7896026205551489900678) (lf 126454307012636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103366241173668) (lf 136904298930391) (lf 2072701)) (node (node (lf 10805829783) (lf 138550679928886) (lf 10805829783) (lf 10805829783)) (lf 139101174472885) (lf 69825498701911) (lf 3326223))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 40134926016521) (lf 40134926016521)) (node (lf 6715398561535624495238) (lf 16644751446) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 99135164195684672269221896) (lf 16175145129)) (node (node (lf 15944596496389) (lf 1572999) (lf 15944596496389) (lf 15944596496389)) (lf 7449468971) (lf 14698569875) (lf 13577312605488242360368)) (node (node (lf 88520954929289) (lf 123156577386536) (lf 88520954929289) (lf 88520954929289)) (lf 135802505322663) (lf 9150593986187843240088) (lf 1720444884026638398)) (node (node (lf 53328528744465) (lf 13423345736) (lf 53328528744465) (lf 53328528744465)) (lf 69823216705583) (lf 53332690051153) (lf 3391773))) (node (node (node (lf 24740152582149) (lf 3539297) (lf 24740152582149) (lf 24740152582149)) (node (lf 89464347826477860678565896) (lf 17047683198) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1695949) (lf 15906726059)) (node (node (lf 99516071190661) (lf 16912539772) (lf 99516071190661) (lf 99516071190661)) (lf 26941055115281) (lf 972894631594852500) (lf 1859763)) (node (node (lf 120407194837147) (lf 131952938975276) (lf 120407194837147) (lf 120407194837147)) (lf 1414164371814563866) (lf 1810525) (lf 16980582593)) (node (node (lf 11476967587) (lf 14362894422) (lf 11476967587) (lf 11476967587)) (lf 140200551866551) (lf 15906709731) (lf 3359023)))) (node (node (node (node (lf 873787397950718084) (lf 3178813) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552453) (lf 16644636744) (lf 95119098552453) (lf 95119098552453)) (lf 1728707) (lf 131407277777095)) (node (node (lf 927837191354318982) (lf 3539313) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204227498147) (lf 15906480269) (lf 16980484269)) (node (node (lf 84023517438318590189256710) (lf 139648178307096) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550856883) (lf 48934106603545) (lf 16712016089)) (node (node (lf 8117414157133615939732) (lf 102266795671606) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187765) (lf 139103053717709) (lf 3424517))) (node (node (node (lf 319495) (lf 3457353) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 17046683727) (lf 56628540137507) (lf 56628540137507)) (lf 7822338331541218279556) (lf 16175145191)) (node (node (lf 10403094675) (lf 3473791) (lf 10403094675) (lf 10403094675)) (lf 90673421238059478307602444) (lf 62127843385361) (lf 132507192058031)) (node (node (lf 13745439023113) (lf 139648446742556) (lf 13745439023113) (lf 13745439023113)) (lf 103366241058964) (lf 123709622493385) (lf 16980598973)) (node (node (lf 12819095707) (lf 109963645616186) (lf 12819095707) (lf 12819095707)) (lf 103915996946589) (lf 69825364418591) (lf 3490065))) (node (node (node (lf 92918464454789) (lf 3473751) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241189) (lf 131956428636256) (lf 57727112241189) (lf 57727112241189)) (lf 99135754527527676485861384) (lf 136905372803273)) (node (node (lf 46732801155093) (lf 1695879) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 12544200349672429617172) (lf 16175194289)) (node (node (lf 7969714099905612644488) (lf 139649252048936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1107986125593821334) (lf 6376087579) (lf 17114587327)) (node (node (lf 106113677893785) (lf 14362869846) (lf 106113677893785) (lf 106113677893785)) (lf 11732412989545260630046) (lf 12986944728738600517712) (lf 3391779))) (node (node (node (lf 42334217674757) (lf 3457383) (lf 42334217674757) (lf 42334217674757)) (lf 97318121824393) (lf 1794255) (lf 9224444023324234498218)) (node (node (lf 117108525670533) (lf 94568200896536) (lf 117108525670533) (lf 117108525670533)) (lf 11215841098488869093392) (lf 52232641372183) (lf 1024053)) (node (node (lf 102815008776339) (lf 100067638165556) (lf 102815008776339) (lf 102815008776339)) (lf 9224227824150620029082) (lf 53332555767885) (lf 16712081633)) (node (node (lf 12013854883) (lf 15436636262) (lf 12013854883) (lf 12013854883)) (lf 140200551833759) (lf 15235326117) (lf 3424565)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3277119) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11342749829) (lf 14228774996) (lf 11342749829) (lf 11342749829)) (lf 46734143692805) (lf 9076870068535266394310)) (node (node (lf 9731940489) (lf 3219847) (lf 9731940489) (lf 9731940489)) (lf 129205167022243) (lf 778319) (lf 1957999)) (node (node (lf 100615985504407) (lf 100066027552796) (lf 100615985504407) (lf 100615985504407)) (lf 12550824083) (lf 53332287332425) (lf 16980599003)) (node (node (lf 4228128799) (lf 12214460470) (lf 4228128799) (lf 4228128799)) (lf 103916399665325) (lf 9298167940976811344076) (lf 3383707))) (node (node (node (lf 1368199) (lf 3195211) (lf 1368199) (lf 1368199)) (node (lf 100616656707747) (lf 126458065109076) (lf 100616656707747) (lf 100616656707747)) (lf 98531217785703672605851654) (lf 136905372803303)) (node (node (lf 12013723795) (lf 10470088732) (lf 12013723795) (lf 12013723795)) (lf 130303739076749) (lf 8855446076609906966728) (lf 9372026984762365821102)) (node (node (lf 31338296188949) (lf 102265856147496) (lf 31338296188949) (lf 31338296188949)) (lf 1396149973103861798) (lf 119311307448473) (lf 16980484285)) (node (node (lf 14966841503) (lf 123157785346106) (lf 14966841503) (lf 14966841503)) (lf 7084401006900703232156) (lf 123710025162911) (lf 3424537))) (node (node (node (lf 110511187435657) (lf 3490139) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999397) (lf 131956831289446) (lf 57728185999397) (lf 57728185999397)) (lf 128106595131529) (lf 9150666052579047833768)) (node (node (lf 99516071190675) (lf 14362402902) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 121510330785941) (lf 2056439)) (node (node (lf 972865490711117960) (lf 12886310956) (lf 972865490711117960) (lf 972865490711117960)) (lf 31339772813337) (lf 16846135515) (lf 17114833089)) (node (node (lf 123705863905425) (lf 2031808) (lf 123705863905425) (lf 123705863905425)) (lf 106115691405487) (lf 15101321437) (lf 3408169))) (node (node (node (lf 112711552966797) (lf 3228009) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915957412) (lf 1925339) (lf 68727060930637)) (node (node (lf 7822122132367603810436) (lf 12886147096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751766697) (lf 12617996333166656798742) (lf 16712130775)) (node (node (lf 981871590655615122) (lf 13087703092) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 53332555702301) (lf 1144052860462170336)) (node (node (lf 24741763391523) (lf 2031811) (lf 24741763391523) (lf 24741763391523)) (lf 106115691421873) (lf 15906414757) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18943b58bdc97d7048c2864be98a921c625e7c0bd179d2f9e38d8be594de1dbc4f14be382460d525efc1cb17bd2f862918bdf80a205225eec2e30d7d2f6e31e860297b301f40cc414f829e09f25ebc6950c052f5611f835297a710bc3034843840a09ba3c5c46d0f16210a5e8c23107920cfa5e7c1b503052f3643687c2979710b43024b9f8bc618f45cf4bc9974e087c14086030c0a123c0128436978f18cc2598454978b048c1ab4bc38bc61c24221863b0c49079e37e864503cd2f0611a833e977f18f413f4bbd89c210da5ddc2350c6209aa5d5c58b17552146458885097730c5c1ee8376976f02dc5dac56102fd2c461cb8b1097671eac442881e9763194c5d7c21f05012eb621784ea9757131c2784ba98bc610a431d8604974f087c21a8604974b1acc2f4861e8b7316e426585069747047c04b4ba1898e13aa5cfc20d0c0522be45788b10fe52e7633886f297370bf404b4b998d0e2e5e2f28600907b03c427747838f0620f42364b958d4a16bc3a74b93913e1e125c8c4b90da12e3e33486bf05ca0b7c1ba41e788862d2c376862483cb079404581e68137114c04d844c97030b8c16c828287db0f341a042918522025c0b683ed06ed0a461488b80971b10a43004b8b8d4a1b1a5c4c6e70e892e1e2218510970b179c3014b83907e11b25c0c3eb06e92dfe10e833287e71c1c1aa43f187e20fcc04b4b7d879a278a5bdc29506f52de6076859b098a13b25bbc29b06e92cd61ef8b3496eb16bc3a64b37967a27623cac795166d2dce56388a096e30a0c0f6828495e715e42ee487195e621c25b7c3dd06a92db632e8b6896d7090c04b4b698e021c625b3c6f90dee29125b2c9910df2290a5b1c20d05012d860208b4c96bf178c3004b5d87722d6e107833496b3088c5abc6970c052d561078b4e8f9f22943e74b538bc618125a8c24705012d3e1dc832e964b2c942338469084e130a5a6cb470e312d2e22187090a192d2626484ee86fb1cac1be4b478dfa1bfc2244b458dc2180a5a1c6df06ed2d062148604967f08fc18c8356967b1db44f04b3b847e09f259cc017082610542334b3790ca177259ac3e1012d2cae1218b2b07ca2cce3728358966308fc18c8350965f21b445542d785ae2cb60d8809696570f941a84b2985f6090c1414b278f361fe2592c4a3094a11a23e8c79d0fa12c8e17d80969643082c1974b1f86260cba58ec3af065d2c6e26384ec8f331e644334b0b8dda179c58584ee9633110c3124b1781ce2c22571c3af0661213e571884e962b0c5406f8330962714fc070815a96230c4419749eb93d6005a587c8db143e025a586c5490a7e290a585c0e1002d2c2626480c4936b26d44658016960f087419b4b058ca6285a581c97b13261dbc4c84b018e922bfe563886295fb0c541984afb8dde181257cca8b0fb92bde2f3860495eb03cc372833095e722c44454af1879a1d323ffc7ff11621eea577c6a70d422bb6043846d0f4e227c41f4ae186a60d5c0dd812c95bf1b941994ad38dda136c3024ab38b2a13b2558c8d513ce2ac450c86f50dee285c506898115a608741118ab3128a258c57086fd15be284a570cab11432285c37a8a0d15a61bdc4c089e711aa2acc07384c915d62b8256fcad115be273a435c86d10d52b7e3bc83ad142a2b7c4934aeb8e2e17f42774ae19562286437a8a0d142e2ba4570890295bf0bc43178ade95d3150438c4ae1942e1c645708a1b1562286437b898115a6088c4b189e711aa2acc37a8a0d142e144c29c852b15a22844507837f0b5e273c3bc83ad142a249c3408ae78b02072c39885d915cb228c571c8a510c92b8650b8765139d2b66262850c95a7279c46a8ab11432285c37a8a0d0dee26045698333065e039c07c80fb06fe249c00b85e715b2180c302867909ce1c6437d86fd1436284c570879f115e2b8c3528a150ef2273a570c8a10e6216045704ae3942e1bfc50786fb14361d242d78ae1939e1dec5084ad9956228644f386f5141a1bdc4c088d5142e2b4c19980f9124e0cbc31586390ca6192c5098945142a2b644e78adf86fe1d943bd83ab143628444b186a50b021a043648add8e622b6e548888c95b30bc44e783ab12c52b5e364874915ab2b1c4454ad38dde1bc418a8313002e10d407d86050e2e13ba568c31501ce0cc2567c73f065d21d644d8874959b046c1aa48098f3a2022565c6530c052b2621a8606958f22c44574ac590ea226c45a4ac3861e0d52560c7210de52afe438860e957b178c31e8620957706d405e812a95731e7c42884fa956f1a943644ab58b5e1762559c213044e005a558caa9142d2abe2cd8744955b22d4401c89b10052aae50c8aa98ede273a553c8b5154b226c42a4aa3898e1bca550c2350c1d1ff63ce87fc953f131428347f58fea22943de4a9d81c213242764a9b81f20cd23d7c82f0f23021c3c887ae953316042ec4a9783ea094a549c64b15252a5634982230c052a4e3498602952322944514a8f899e1bca546c8b110e12a2e45887fe9513005c12880b506ad2a1e0c7818d00ea05940b18a858006021c3c2889f0f4d1e2600187878f121e1a541c8a5109d2a06001846d0f0e226442047f78f321fda53fc17506f529f63ff834094f7085419746438c86091c141447d88fa005a53cc1110a3613f253bc4af0afe177253ac5750b561762539c42909d5) (ReplayFast.packedGroup 6 0x2d0a4b0c31f1611046618f84c9023205dc0624943966a025c0b6837291c3158439588e1124b0c741bd49018de213c2470c72b08f6237c18f837a8c47188c370862691bf05f423d48db8de20c7446bc41309e123564e982990016274c14a8299002621da468c00d15110a461d28290918712945a648c1894a2d8200bc8e7002d22664708898912723bc4494891917a2242440c8eb110121fe464887e90ef233c43b486d918e21b245fc8db13d5218646f886090bf238c42f485d917e217242cc8f310b121264608848908f230c423483991aa20e2458c71f184d22960178bbc8903235c24044158082105244fc2e518a122762528b46913700fc54b4449894a1122222c4a50889111e25284469047235c4114441893a110221fc49d087d10f624e843c88831044220443f882210fa21ec411087912064688480802b0054240400b80161202009c0130901005e4fd8016913327cc00b48939406005a448c901002d22064ff801690ff266c00b4877939a005a436c97f002d21864f7801690bf27dc00b485d924a005a42cca07002d21264a18016908f258400b483993ce005a411c9e9002d11ee23d8016882b105400b4417882e005a238c471002d104e20980168833106400b478f90461e3a410c82310411f2e41187ca810f2184043400390c2000a41bc89910fd1f6e44c87da905b2264416482b913e2e0a3c2c89f0f09206644f88188f2f22743cb4825913a20aa0d5c82503551f9e41287e68fdb20943f6401f9136007a41ac89b10691ed645287b483d722940f5478d914a1e32407c8a5101d156643685588f5321b43d447ef90da21623ebc86d10711ece44987b28f5b224c3d647d5912622423e9c89310ed1ede449883685a322c416846679102199a2acc85f0ab11ed642e8558890b211c24247b390921212168c7ef05a107ae3eb81ea83571f540d547b18fa606aa04ec7b301391eb63da809c8f531edc04e47a58f620272043c7ad010d1e5e3d280868f271ea4043401f8f2e007a3c6c793003d000e3c680028f1f1e3c0014c518eaa19a436986be950f0e1c5434a8980262a22593c035164d2f260058bc885230c5c148446d894211b25fbc51f17ed2e3e2548b8e969b10545a64b0b88322c2a3dcc5170f712d8620a8b60988b0f746284c27898e309a5dec4131779079e29881e696bb0c4c5ae423b806e08ea358c4a10d6112ee24d84ba8d5f12843574423881e108a029c03300a5110601c8440887f00e421f443d807210f2561c70115852d561898b54968f10545a34437882610da034c03b00d1019601d806480cf00ec03344c189461302261c4a3098512fe25184be825b00f40964131807a04c2095c03d025504be01e812e952f0b6c54b4251807e0942127c03f049d094e01f82528b8f129c2e344d1882e134235ec4a90d791afe25486be8d8312a436045c5894e17122e4c4a70b91112620a8448888b10542224447882a111a035c03b00d52ede16f8c44832306445db4abb807a2aea63dc6a50c1d2e4e38484430c3d1ee608884fa86f30de40434117822e000c5c987b898f31b843034c7782c206623c2c785000531d602b827c98e7203c45288b2902b08d4135480d904a205216bc8b1101902ae05582d698e3179c0fd4c6f824e0d52636c29506e920fe3948374899f046426780c48f8f0a5c0fd478782d2000c3c387c688db11b4357883f113e220a000c16900020a3a5d9c70d02520d5255ec72905320dd2442c17f06ed1eae3848abc8a1f086430445098a121b8c28743d987b22ecc0434379910a1eaa1b9c3790dd60dca635c9bf139216bc4de4abf91622afa634c3c706e9319e08e850a98cb08ac13f4c63895212943134b6b86aa0d4c08f8b6a98c3090c1a94c5f8d3e1d2a62ec55d0ab6141a62dc10709f53166246848908c5315e1f383e5012d2c8e01f80410c4d0fde1828b2287eb0fd41fb809698ab048c0ae4c5380ba02c2628c31707360dda627c4b30da13136021826a9897178c30f45a78c9a18022d1c5a708e6168a5d7c05b175d312608385a90a15311e38686f2988b19cc1514c43843e180a620c061050530fe2d584f8904f22644134c3d822205123d1c8990f4530ee316843b1873113461bc4f9186b214441848558222072c27d85d90f331e6442a48a38a1a143c26585c68f2b1cc4259879511452116422846c98670c441cf833498631c6432b8780985f19e43a24c2d8dc613aa615c59b09d930a6262852909d9309e2c5856c984b12d422a4b2d86ae0d541708b2c98470d44139833298431ca45dc4c1f89de1bc419a4c1d8666306e37884ee9833219c2ee4c17875a0cda60ac5490cba018c2334b27821a042454247e3964e1f8a609c23f15c130460888340981f194c30242f986020be404b4c0d839617723dfc7bf1136219c5f8c52517e12f7e1d5832e965f14945ef47c3965e1f0a3e2c89b0f7d1e763ce87c48f4f1e9c04347f58fea0522605c54114dd3026079833094fb03e4198479f8f3e044453e479b8f361f8a603c11d0189301616982a49807091c1a94a898dd61b7c00880b515120d5c17083548fc3226c3f04c018dd62ffe10e832e97fb088c19a4bfb8922181a5fcc6370c052fde0698bde97eb0f1c1aa4bf3875e278a5f8c4b30bb92fbe0938356908321042364bed8fc6224c3e04bdd8e3a1c6c37386df0c3e)) (q (ReplayFast.packedGroup 6 0x20c4130804b039e12e409a87a5018e01b40ce426186c2328451788e913fa04dc3a688bb101230445e083ed067e31fc5278a61021a08ac0228bbd17862f1c50b41378b5a16cc57641358096073c0a440778a420d841c380d3039615ec2b88c85028632040a4407385e20d846508521145e23a44fe826115162b1c1f6833f0e9a1d2c084822d0b5a1a8c00f80c701aa04d409b819d18fe1e3c03684b9108a1eb42bb88690bb9007e1b083ed021214840378c7f040a007a037c2f10096073c25c81490f821eb4039806f1501007e1b083ed021a31fc3c88045108a12bc2bb80770842007c242426185e20d846508a2f11d227f413080c7019603540ce819700da058440d8801101e0dbc145828d0f1e1e243c6481b86c20fb463f8135026e12e43d2478d900a200c45a874d0b5a16cc4228793095e012c0e787ac84c3222c3dd82f106c232842908a2f13fa1e3410281ff0cca073c63f8b2710061ffc45a82610e9a174c368478d8fba0d8465085210f1a22ec4048c1117820cfc5278a6104562f0c50b881980a218cc137478d91161f743dd8361145e27f43a6874b0b5e1a7c3528a4f14c2178c3c6826704de1b4411680450ba619923c6c7090c5618cc30f8443142d1e2e4ef8991075e1d7c537877314ce1dd452c8361145e23a44fe89710f161d1437486df193624cc5fb8a170ae22a2c5638c1117820fb43a68a4f14c2041c2d48b868ae315ec0e58361194214843dd884d10c615c453b85d90bba200c2d688b50e961a8c2d984b915d91e2e34b89708ccb0d840a4814300962c9a04ecc9d0aae02722b8c5210b960d840e5878c8aaf1dbc059c6f913a90276059809c88d71dbc0d2c75b13c5027604e81a485eb0054009800b10d90ace00a8013001621da0d2c3610ede321c3ad876b13aa23344e589d112be277429089e305e2328417a846b18222f041f6833f13ae276c0838109045608b40f389cf00a218cc25981a509aa1e6c3ea87ad04de0acc36844d58966148443487c1116e17745f0874b0ae215dc06a86a3150111ae402880710061edc5e6886b116a13543a6874b139e16a42d7869f0d4a275c5c189db0a62110c3228c8a85eb0d8465082f113a2272c46681c7039e1e4417a8c1117820fb419f8c7f13ae2ef44ed8107027208ac10281e7139e18cc5e3826f08831f9c41d42f585e227444e5880510061f5445a874d0e9616b42d785d30d3e1a9435189d71706276c42286830da218ac31989cf0886312a04ecb03013a02ce3b7875b16f9027615483b90ede27541b0876f190e1d6c3b589cb13a214844f189dd103211042358361194227444e588cd124602cc6088bc107da0cfc4eb89db020e08ac0f389cf00a212cc0d282f50aae2f840638197033a0584036836b101e02722abc7bb0f820b5c3d6836b00da31da0d2c05106c20fb4086852118fe2ef406a8ca281671484400880710061e2c4078bcd116a1f241b5874d034a155c059444186c232844e888cd0396071c0e78379010e1e443e487e9105e00046088bc107da0cfc4eb844113b6041c08481390456079c4e78bc710620b5c563836b0e9a155c0b440019002200c40788b506d60da43a6874b0aae1994000481986c21dbc3ad89e30ed627746508c870a4227444e588cd1032206c1ca846b98fa034c60c857b157a010c022804b18fe2a2c401846b116a19143a586a513b5206e1b08ca10a4227444e588cd10362074416878b18222f041f6833f13ae11044ed8107021208ac116878903ce011406a89cf194705246498bc68f17201c401886b116a1d343a585b30b5a1a8c1bc878b097215dc2ee48198396071c0e7839510321e9a650c2310d52327e19f8aad0e9532763b788fe99372d541dc8c9906620cdc0ce86eb057e1d1264cc0f501c622025a9c41b0c72088c5a94c9786263256107832e8187065c19880c30626224a649c7b70f81324618a80e3066102ce0b480b30212050a147c4af15d9000e00187e9051d322e30f86ed0a0d135629080510c6612cc5f0845709aa177260cc76f0eb6278c643857b0a260d8463e853119152fde0e5857b0a4230645fb4c8f97822be41334c7f879a0d8463f83ec944b14c450c49f1802a004c42e478d81a605240a1804500961e342bd85dd09ae126c2078c7e8f1b27c45128c7e883f01442928bc681b7036c03a841f009208143c64c8d851a11b2645c9d70b5e2152644c01500262202643c76f0eda2762642c7bb0f7a2a2c3e7833f152e063c1168071150d320e1448a84957b1ffc55e811113ad11ae426886309ae177420d84ab08d532060258045151631fe19f8a97045a2c9a55ec3cd0ffe052408387bb15162f0419f8abd13b51ffe0a287ff07d931f6069876f0eda1dac4e789d913ba15ec0e58b2f183312cc3e28c1898a30bc43684c458da2309e3f0888e980f01443ee883104d6115422b8411093a107c593823105d609b2135c22d03fe09aa5dec49d0f5e11025c1c6fd0dfe292a5b0c6390bc62d363028603168f123c21b4b4381160c2a3d4c071096a1ea255ec22b03cd2a5e118833e951306d405e8130940f1ba42764a0385fe10324ffc295107e00524fdc31f157a004a4fbc72b0ad927ce284850b0e12111a4f7c5e50de527ae18f831d08f527a60708c0693cf05d43958c44939b124c24784f091bf1cac46f83769337015c058497f8dca) (ReplayFast.packedGroup 6 0x20d44534ce1861e1eb4198802d041e1f2266fc3cd19bb2f0466dcaad00dd0f2e1e583c90f25336649780e310bd335e2f18a949107220c3574cbb81ea038c45f4ca5821a32ea415c82b196e329457646418c82335638585eb049618825efc22317bd334e1c2897a99a30f343a54ccf838e04340a343f387d20fca666c3ad0756246a665c49b093e175a664c31510fd331e2f1863b0c0533161e6833f182208ac5e18a50998707fc3c48843808a210a0ffc1ff045a099a660c5e7083132fe2f38606997b112c21b4cbb87960d0265cca35002a002c00988928393012c0e48148996f0f541e987a6996b088c4b54035806a00cc0a34cb3875e0eec4914cb1861e0cc2657c49b09421b3a656c41708321bca3ecc7850fb11e36384863b0f1932ae34b87448343067c0d0874c9953128424f8748983316cc60c4ca7879e3296354874a97132e243034001800225541ca8952994722dc3e9860c993703d4640c221066d0e563b78940800300041ca8a6d1902322e534877913c132064d78c81191629122b8c1cb0af612cc2b84c8b9912322c178897313c20eac11187ac9917278438089150ef6296c2908c9b126a072c2bd8c8b143218cc25985dd10d21f5436786a514c618e40614c8b8e021fa452885af1916218c2ec4c9b861e0eb43d68331044e084c0718892991716bc3808851158e13ec6458107078e2b0a645c06f16ea298c0398a50991329c4642c76513c132064c98c4f8df229125ecc633189d0e56000839517b22d9263ec7d50ff131de352874898330f443a645a7884e169a5ecc9ad061e28c44898a4313be0ebc3af87750ee60cc41978a6f14b2299c0fe802d0a4230644b882f118ee1b9c36f871d0e3e1ccc03b8bd9126603fc0e5857b016a23441ab822b18fa31fc50b8051096609a42ee886b0fc931fe213863b0c0131f631586330c02109c50b4bd9861e23ac5188c9903da0d4c1ab8c57179e2f6263bc97105e20c3c19783310e8a19e463b870d0e16293c53085af15af18bc3528ad698ef00b41878c7701fe02ec2fa86f298ef084c64c4c19861e0ebc603c223065d2f760b085a90ad92ef656a86c8970f1c743448744872b0e545c1c76f13a90e5637c83948567274c15949f1801627c25a9c6fb0e0226c2425c203103120be417850c8f0710e434f861e884319ec21044bb89761e0c4254b4f8d2a1a2417ac98505e92af6187826f04da07f4115833306ae031c0838144944b08ac476c35306ae06ec44fc0b502590e563b7876b072a2772426c4fb103b21443dd44d586ae0b840f68250872b1dbc0008c9d1332321c2358b030e021484187839513b61a9440e89d70b5e1d2445c87ef09f6041c1aa835705c20944008800903da13543d6482f8252171c283481d88d61dbc4ed86a50c5e0c3c64385210e021fa44e784b3090a1eb45a783bb12be248c17881cb0af615c62b886ce890b0c3c109822710ee049c40e4395872a12123e4c0e310ed12162358c870ede275c2d7830f0e021db42f186390e3215342428b750e920f1c34f8ac306a6187c12584590c0a1804113873310ee030437944858c72178c2358c870b5e0c3c29087010ede274c45988b915061fbc27c84fb0872041c5ee861f06aa227c3a286010776106c3e48922872b121464385210e021dbc039839500a2273a242c1fd0f5a1cfc40b4395990e1dbc3808073139e12cc319830f119e274c2f18639090a1c642828501072a0d5c379883b04561cdc3f387ad04d2088c416c2f112bd20761aa835710370b8412848178bc618e430147e98ca214c438c47c981a615ec26b47c1885a18023d6c30f065d1e961118b4e8f1f187c31282e30d7d1e3622185e31786187c17186bf049e19a40f686028f170ed40ce45d18e922a9c27c4577896a12b409b4571912a21ac2ee44d586660eec07f44858c72178c3b5875b061e1c045ee86250c3e1bcc125824d0d7e133420b8669044e180a1cac4390a021134379841b026b1ccc30040c38bc61edc3ea86d10d9e19e434f86010c3e106c21c844c80e714c4322871880df1a943a5400180e6291448a8001138d00a63c9882d087d007e41a888e800329b44f086f91606007c1d6800101a624d200fca6d1606000406380d3066e24d40618029033900064f083610eca29c41e6877914d232843bd8a5b0a4228cc50088ed00020e546088bc107da0cfc5288a63020e0424115822d03ce286431984b3026a2b1c3a6874b0b5a1a8c00f806f08431a0c09b41358a420d843dd8135180d0e561788a33140223b4402880710061f545e688b5026a1d343a585af0d4a1a8c5288b83026e1a0c25786d10c5618cc5128718800327843bd8a5b0a421d9453883cd0ef229a41b08a33140223b44b9800118222f041f6833f14a2298c0838109045608b40f38a1900a22d4c31984b308ae20c441987b7158e2a0c26a874d0ba2135a000c361079a328429088071516200c5e68571116a04d43a685b30f2e021c1bc88170fd21f241ca800080e701cc04ec9b30ede2712039c09d13be01cc1e6875f14dd09860db81bf0ad901de0058c8880e7290c37c8a431226277c3ba8a590a421d7c537877314ce0d8451788e913fa26441d7878b05e201dc49980730cf219ec34187450dd21b7c1308a8b158e30445e083ed067e1d345278a61020e08ac2d48bc30aa6142a130c3610f76))) (q (q (ReplayFast.packedGroup 6 0xc1c13f4db38d6617a43104db183a2025a24ac197032612540414daf8bc62f0c67c8b929b5b00742114dab8f3a05126d4c3330042019a6d3c52b0e313696262852b09d935a637f828304fe008c6b480669b471bfc2958d770e321d9432384471b2521360e385b1109a051a6d0c1110f3a20240a3819f18212a16118822d1509367e6818146825706f409540738dfa01ca6cec1110a3a10ec6cdc4fd1b33216c4048342936b0c4c18a89b49b2f20246084d958e9a2bfc2ec4d93898a14ac37f8d2315b2355c0de84ed1b23156c2e34bbd977a1d2a6c7c0cb01aa1e1200fc6d1003e115a6c6c06f0d4a2ef264fc6250c3e08ac34f8c9e9b1722dc3e9860e9b131a945638d009b0f1bfc6b44d85958e01ba6c1c6530e3136060eb80ed02b135fe37184ee9afb1bf431c8718958b1a945624c35986a13fa6b1cd630bad16ae2d885ab15d935ee25584628b6b16d4352843b0ba135e61878cfc9aef19746bac53d0e311aa635486a315d935ce010802d050135c60128031050135be259862d171535b60e58a988c4f191c3134d6b8eaa0b941fc4d698a62349a562c06f158a184a6b3c62d087611526b2c12317d61424378875706a9358e3cc84f89ac303cc1118d289abf191437e87189abb340455384fe95ef192c57b4d5b87561eb21adc3190e16092c1ad4d598966176a6abc50d0a0e06f405a812a9aab20244374d538fde13ea451c5090a1a228c37881bf176535462248531088d353e40b895d92ba1802567c21d159e180a6a5c41b0c01352628286249a8f34fc2264d3b898a13aa698c0eb0661271e2f486f2937b162c27649b7885620f2147c4b9051d265e57f8d0092bb00c421b493f896618cc367492190e21832465c60d020b21e43f784f88203040400381048fc70ebc65847958fc6206204ecd3b0f2a26ec37a809c8f2b232c3ca80e701f626d2465c9c5132e18ac4658d31138e1bdc4bc83130c72192c32889c1088e270c4db892113921d944d94921924224fc37a89bb0dee25e435289b317be257434082f10d922b5c44585a9151a348c306843b1379265e4d9899711fa351c4dd86f50df2271c4bc8313075e084c1974d47938a1e54079876f1a8e25e24cbc9c51a92270c4cb8d31138e352c38c4d4d89f620740a14997924224fc37d87010dfa1bfc4e48997138226f41b081111a3718bc11a86a50686346c3074d4b8f2a1bd437b89bb12f2139c2f382130c0935263bc89b29a8f1bdc4e34d458bce084c5a049219242271269bc3af17fd34d61898c129243194c49041f98dc207e438c827f050214f405380669a17072c0a14921924234da4dfc6030c121b84273871892431e5410e8d0b065e0dfc69889c70dea26ec07c80f301ce03ec49088fd136a179c30186050cf2139c214871916d226dc37e86ff132e27044de81110876147427e885315221cc42c089bf0ef626ca685c7950dde02e41898d0b0c091e563ca89bb0dea271c37c89791a6a26ca6a1c0c3116d35063f788789a6b2b8c1d78315062634d419b4d3f8f6e21a269ec3af136534ee4bc86f7013b02744e34795938a1e5469bc9790dee271c698c76f136530ee108822508f91e564e288cb18761e5429c8d288f2b30ec46589bf0f2a34a61998c1d062a0c4c69447959876271428985410a7a23f44db89b3182e0cdc490837f075e0eac0e589c712ba1de42c089c30d021e52695c5e30c4930ee61d8d3698d7041c2d489f2987730ec1d689b298770dfc69d89c7044e084c4da84c90446257410e893f138a24841e1877b137e30ec2c08aeb0eca1de469589c913861cc417888ab10d634c438c86fd0dfe27046358ad69a6326fc289852b1a6130ee0e18227042626d426489c5137e072c47e854109de056420d84290bfa04744db876515d226f463586fd0ef214644e089c3096630ea69dc227042626d418a8ae3136534e637884ec9a6f0cc419b8ad103e234d611389b49a67014422b4d3198d61762697c4f10bfe1d12696c53f09dd34ae4ae89b3075e271c3408779138534a621a84129a4f197438c4cd393660e2c6698389124633844af4d25843a1812691c6ff0a562a7a5cdc2db173531b618e8c6c9a430c7c0b88376973707d4151430986122e6a68fc21506220e7c197443d887a1dec4f04b6f861e0d4a3d7c31716dd10f6645843d0c72298a21ec7af1a3e26bc52d85210c5619443298a1912aa0d8c4c989e1061e1d945ef8a7112e61a9417885708467183c306823308791ebe3d78a5a9a3f296c68f87af8c9619443298a6914322fdc4aa443d8f5e10f268fc3611a3b194c4aa44d589aa2b0a68dc7d31009346605f8130808b011406781489747315c1a98355049a2e8a68bc30f06ad3456386812315b1344e14f81fa9a230c6418d84129a1f10a43028d0d8dda13ba685c02f136934261d689209a0f1d24682cad50d8d2b6e56d86c89a071f144334d018b5e1d223c1c851158e13e43c1874899ff0d846734cfd875a0cc267dc6fd0c4a187c67cc2e3049d2c0658085d699ef088c57d8bde99eb0cc419b83150626088c11388468fd31bfc3f44cf38ef62952678c91b1922211a66cc92f01ea336243fc91f01ea21fa677c127099a2d2a676c30f066533861db8ce099d70d844cc4ce9862a0c4c4404aef8a4212e40e78af2895f1b4436484b9095e2bba673c3cd19cb2dd45568c1099c7) (ReplayFast.packedGroup 6 0x308415148bd8f9223e445e8c890dc21b8c380889d11f6379437c89090a7a378a644c7c911f235dc37c890898cb016c553c21f0509230e24584c28f930d9471383651c4a0d943e4872f117a3194361865d0b961bd4484853d1aee230c37086e31bc61e023e4ce2906cb1f243808d7706ca11ac55387651bda29c2553cdf71c9d0d9632e87c916d2150c28987011aee31943618d870e8e0d944eb8e0313aa276472a85af0e0232cc2bd81cb061217644ed880b9b12218a1b2c32304aa1f2419c8365101619745b485430a261c046bb830f18ca361c3b78c89075a0e5c2008309013a0d540838de7154e291451d8a1d11b228fc4958df90b5e1a942c083cf07a22c0425c8378954f1bd45288a630b5e1a9427d8aa70e91379e51e86f51c65322672a87c98f92379c6444e2b88d629c2707c75b13c1379e3e48de71bee37b63b28e049bcf361c29e8d770dc21b8c37d86fd13c623cc2248de29643082c10d88588f9319743e48b211332232437a89a319b314f471e4b218f921cbc6328d870cba2c8466c821d162202741e6877b1bce37b46bb4de79bce28ec6fc83ad182e0cbc1898cba9bf324ac51e81cb1c1d336639787470d8619744ea8e030dc208745a04b218dea1f22477c3131641215607a8df88f93361c72d88551aee349c6f38e3b0a8638cc3e488ef19b22782477c76f13ae16bc6f88cb312460cbc19b8c91062603d443b485590aa23bc32e8ace91df1b8c3708a4513c223bc29e889d1bc5215672d8d8710aa278466c877b14b5336652885af1c561ee45888aa5013a22d459bc3cd16e9215632e8d8709a6379c37e86e518ca396c389876f166e321c4eb832f10aa15ec6594855822216bc27d8aa5116a21546598331065e1d2410586a519b1396e4cc8e598ede26ba72bc3a10661395610e87ac9ca31c8418883a306ed37e610d8336959f1b943708ace98cb392463287790dea384c6bb821d1bf131967238e151c32392439787471ca224443c0821d18ca1bd45204c659622027432e853d1aee2da437289ab065e38342038c649ca7214462d4e519b0e390a70bce171c91393e23589e09c9b0e6c6d8840c991311ac6444e4b8e0235dc37c8e3a9c9339243bc876f14d139264ee876b13c1391e3bb877b13b9391652f877913b5390e4eb8779149939064c7877912f538fe3b2897a936326541af89b09c7b35dc46186e10dc6378e32e8429171a29cc2338463092601846f14e3b93aa1dbc5224e39879a01ba71bc8770ef2005a71ac4ed09d6039c2094b3789a61c6437f8de70f92172c3bd8b368f9338cc715876f13ae086c105876f08d6266443b85af062a1f246f889229c67321c52d4e3185ba0a8a717c9a306be261a716c03b007e0a0a3e4cde10416086c1dd87c9066138ae4d7835f043a264a714c76511fd32de65b87a70b661d32713cc9d12293896486877b11fd388e70d89109c432dc41294e1f8ede387637a89149c371de447f4e199bf627743b089e29bf71d946fd4e178dea384a70ac9d90ef2295a709c9d51c231de45204e0f947a291449585af0b023652701ce030e31383608883cd1bd2382e5568b748f870c6c3e14def9c120d7c6f749a5934a0d7c4c44e098dea261a703c6f5143d1f0e62b87c29c0b1bd45234e038a861e02700c6f513c137fe0fb831510ed37f61db83369bc337944cc47c39bc2025a0a0c58103961cc43e181409bf71de45354df98cba1dac4f086e1168237de37a89d49beb1bd451e4df38dea28ea6f8c57b10a937be37a89a29bdb1b845a04deb8ef629726f4c3cd068d379e6f3877b13aa23fc28b89d69bcf379c6f48a3d0a3628ea6f4c5210a2e29226f3c909121a14544854de592f60d7c47f4de38ef61de42614de1824a0d526efc06105093776383870d14de16bc5274ddb836a04b26ecc0ed0a7e13ca6ebc31904960d5a6e9c06902b937460ac802102b9186630c844698c725045d8c36311fd2c8e4a086d786ba2662321c3190829186e13f80a705010c2612386470e32374c184861b06a60d443778319007a189420a845d1761186e32387190c86091c172861b0c4a0104222845d0a920a041418ae10dae376a30dc2470c8e186c6ec8dd10dae0a0a321c2470c8e189c3108b23088a1bbc2a48ae08613191c12383090bc61882184c24706360d4c1ab81bb001a374c323871918c60304184864308ba34aa5cec39113c1030618d835305ca1d541ab80c11bb22e7435f4dd3848e374c5f7c31b17dd374e32387191bae091c6e9828105062e0436b82471bb21894282835706a2376e18c8317080610546b5821701160c326ecc6ef0bd20d4c3aa86be9baf091c32386270c42141437783569bab178c10f820d082a18926e9c0730c8e1c641238dd10a0a0d5c3778319179210526e8c03b048e191c63186270c4a1b9c37785eb06ae0d4c65681bb05ca015c04b49f1843a33b222ec45d088924a649489f096671bf4323871886a32ccc1a848cb887614642d788ca9b9f093c38582509b9b28c4344869500ed372e0288525029132e6390872b1971372616e82e103f52fee24b8bfa9b8f084c58f4dc5870e0daa6e1c3b7153537062ba85ad0bb136fe25985d686b30c1417d8c57012e047c1ac4dbd82362c4a6ddc1230e1a14b456c4db98aea16b42eb4ba38e162e8a6dbc15f035e056a66bc63719ad36c60ec8db09b6b)) (q (ReplayFast.packedGroup 6 0x276a4c9c76f13261dbc08286f714a103063808647048e189431186ef01822b867258ae099b3318c3b786f712a9310e2f1861f0f1e11d43348d4e978f01042224b47811a019c5944acf8dea298a4d2cc571766025a4c9c6f714c5231e30d8067050116de09982bb0b6a04fc49d85b70866261c37a8cd887d70c5c12183eb06a516de463844b0e021b0c4c48445020a263432382470c46189406086ef15c104fe2da852505761c0402883630c6625ec2db876f132604fc1788959159e231c259844b0d861d1c27a8105088a26344d285e311721e3c3eb868b1a96115a09fc36305761c042db88c70b6a18cc259852508962d1c09f8989088a04144d28d43131904fe1b182bb0e0225ec2db876f13261a044ac86790e32231c2da863300a212cc2928da7130e15e409f841b0c022f1c2f18d50827f15e4259852508ae20cc41a8a8310ce04fa5e3c8c70c1218040f982250bc610644c68e791ce12d1e1b182bb0e0225ec2db876f132616d4319805109661494368888b111e2b1c41a8bc708722694567c9891b4e38224d2c1051a02263434f8c4a90e721ac6ac45b790e616dc1b185b50a4a0aec38087171afa261446384b30896172c3a3898d088e1a9408289891146049c4d286ed0be2141c41785a90ab62c042758579130d269625989a5098a38224d2c8c70b961d1c3798507105e0c642d4855b08f62c042bc8987119310d4275487386c6231c2da844b05761c042e587470dd21c5c6be898d088e04144c485070aca20ba2dbc363160516d615d85b50b6e21cc464853d133b379c4c3493d8ca235d2464c5b50b6e19445b482ba90e70d8c0998c630e02194438c876f0a7a255437a894a8b6f25141b189808b6b04cc3e489cf13021bdc3b78a188a9b0c1402b82848867194c6d342bb826610cc15e87c90576267215ec99106be26b215dc44b086604cc6f085cb057a15343b782bb0b6a25dc46385b70dea38bc6d189a5088a1b0c46387470bc62e9c312878f0c3e08ac120847d0ce2383426486f310570c7c04e45b7826637842a6876f0576398408289a51b4e37ba2dac1331bc21dbc37b82ba8a9b10cc0998de10b96191c7308105134a15341af88c91b4638bc37a876f0575153621986471cc204144d281331bc2172c4638da31bce38ba219c43312ee0d8449d443386be0d8c49e42bd8dfa1bfc730810513490aee7318992820b18b435288ca813737844678da903f21f2404d80090436194c15d81050f020d1c19986ef0dca18145e48719004a10cc2978285088a0b54129861f0c060af4334869c868f00240108d73005e0a1430282d50bc6094a082c73f02090aee329821b066e0cbc0178afa820b086c62186090dde00bc199409b9b5207e42a6878103f2278c4f08da913ba37843e489cf0ca6087456782bb0622347c199809b01ce37da04dc9dd13c2257c3408de106220ccc4918e751332274446689cb10ee03fc2f385391b4e26fc3028d7d13ae123c20d89db0a3a1a74352862d0b6a10ec3308d130456184c439887910ea041454887d7116a16dc398809b0b0a20aa15dcde1159e27844cc88cf013a37dc29c87191a521b94073832f10ee0f0c1e68de100220c4c2f383330c0a180c07f84e70576369c6be81fb13ae276c115811100de2ab41a34acf9c7a21dc18985e70666181430180f9168d15366f08c871ce621dc6f083150f92273c6d489dd096614943b681f913c6233c329821d159e38f419783330e32248c39f80e7016a02ec40b89d50a9a111c4ed857b0a2239e635285a9160139ce477820b0e7e194c5c24e1b8bd609043104da983f21f2436186590ef21dac3bb8e1b1b5237844e789e313c227642928df71b4e275c2d78e73124603e410e8e3d06661bbc1898ba71c6d39de5b98b749ce708746b688651522160473a8e730e621bbc33c89bf066539d61bf838b065e0c4404e4da78dfe369a739c5811ada219454887310cf2180a6d4c7791b521dac4f08e698dee25ea609c011182536a673987770cb21f245b48da90a9a39a436189f101ce38da739c7010cb21b0c6d38e130ed61de47004da9861e082c11f861b1b5139c626681270a2139be25a85da9cdb00c44804e6b8f3213fa734c21b01f633b26d4cda90501399e1ab81bb06a5399601784369cc724541af89ae933b26741af89809cc326341af89a88ccf1a8414686669cbf14e44ec4e5d804a09f272dc4d10de539662598e2c9c9700f401f83569c5312cc2928e2c83f3194c3b2875b0df638a44f0821d03f12bce1c5892283f31c640fc83330dde0c5418988770dea2e9c4ea413f95e604fc26b41f99bee03ec07384e710ee07e43024e3d862a038c1994e2d839616042ee8ae50e610c3613f861b061938a63b2874712f61bdc7274e2784fe008c1414e258432257a609c31918252f5618c8bd49c07132405a84f09bd71d8c6f589e28ec71d8c6f6c76513b1362637a8a7099b3264c45ec76f12f51f2645e87c91b1237846f6835f19b238bc6fcc6f51cb13366464865d19b137b63e48d891bc219744638de719b2261a6f3c6f51605379602d842d08c936263e48d8912f61c046bb80b29bc701ec0cc4d898e021dbc6bb87c91bb61bd46c44ddb96ce261a6c4c76f1c96264a05ec0bd1bb5322671683530506018462b4c21862e0f741cd835506a6090c11f8e4d05fe0c1404b8943036a) (ReplayFast.packedGroup 6 0x1c4c27648df938a38641b286fb0dc61b9446f8975136229c42cd84ed0a820ccc4c9891693631b8432986050836180c33c86fb0dfa299437f8a5308761b8c3728333132a0e3c4c989170a8213b4559856f14ba1cc428c8ce30791264e38086fb1362264a46fc6530dc2180c37d869711be29c24e2c3650df61c0407c80ed01ca245c42c89b1041a264a478c6f714e11f3e088851b1a150f26259862d08990d9637d8e2b0df6230c64486fb06ca2fcc538436587921b9437d8b530dfe294c49b89c514ba2ed46448d4b12ea0d9419986fd14ca1b8c10e821312ae216411a87bd09de2c642148a1b087614646cd47bd8a7a150450d8c7d122d0f2637286fb16a61bfc5298937138a29745da8c891a9625d41b283330dc60f2448b854109de1f3c3de85190852286a3e7c6811c311ef637186fb16a61bfc5298937138a29745da8c891a9625d41b286e506660f2448b854109de106c37e8a65043a255c4f18429143618c470c840905e212cc0af8043003d0f261b0821d12ad0d9606380e701e6216448b81e90222146c1e4836112ae36a41b28a6b14361a0472c43c98396160451b88f1140a050c3dd87bd15161f3c0c7807113c60e5c4e48a8707920d026a5c6fb0756278a644c6fb0dca2b44197821310b12ed637d837f1a9626546448bb49a971bec1c88e2a9a2b06dc0c84c8986fe1bec372832f041e25d41c98e2a98fb08d46ce4c5b8cf21cc2610cc7d0da1304e045805d026205725dacad110b12c6637d86ff14a62d4c37181070222245c070815909de056c052842900d1271637d877b13c5264e09986530dc22e9c37d86ff14a61bf45328b531682286c6ce822b118d237e4f186fb0dca2f7c461c6f71329153e4c081051311153664888ef10aa2162222ca43098a293a1f5c3df06f607bc15142f78a26149428c851f1226293c68a8a42857705f418f8011000e11fc46f8e3106f5030621d80ad90a213f202bc6c30e8e04cc15d80c1027e254c64489df11d628c402b89c507ba0c5c056870d13262ecc5ea835306aa30841f58a61012e08ac0938881043e153422d862b142e0bdc717839d0e420ddc5da874485ef12cc3528dee815b0aec0608057138a277c09f895311d6172c3618747149e11142d78b1914c2112405688b318ed02b632a83dd02662a446098ddf041a087c44080ad1cc21b8417b8d4b0a9e230c23142f7843e08344408e610dc219541ee8b8d0cf2230c232827306a202f4701897f0ade0dfc1ce873114d902b6182806108ca02b4206839d0efd015e0608c89057604fc4a988eb13be172c361813300ae0bdc527851b088a195458c8a6108921a9463b88b90fde21ac609820d043e22046ef8c5b00c2119c232854f0956132458085db0ade072c27880e51265316e10f820d110223ac4ef8b1908921954527851b1462172c62b8e610dc2352c71e84c308ca09cc62d83509bbf10a45b24c138caa23ac09984211bbe398c6098e611101398e3708b4116c939864758a3118ae353c12187c29c7b1a54717c6f714d9377e32a842d1bca230c3044d4f975e0d4c3f8c31b1101111652788eb142e11140828a610c2b091c38585b685ef015c0608c89057604fc4a989df0b961b0c3a381330e1a264c5308d4f0d4a31dc1158243047e22dc3e982f708b6285c316860e88b71c3451888eb0caa10843e189a511021bbc5e54421860a377a17bc70d1462087c440812716ca183c30a862d0872285c29488a280af322406082bb027e254c47589df0b961b0c3a381330b5216bc6ee8a4f1326353c11f8057043e220409384cd1ce2142c223852916c9015e060813f12a60aec2e58c8913be37742d78a4f02661d1c36189931a9e090c2d48a3111d6015c4d286ef0de2347c1a5850b088e116422d860480af030409f89530576172c64489df1bba16bc52781330e8e1b0c4c98d4f047e08ac53086a50b6616a451788e913fa02641828057050a18ac32a8a170966183c5468875111622d45c586cf194e1e5c3f8842105ed37be33c8b8b157e222a02bc8eb00c2015c2238e711101353e5308367146223ac36187471a9e0c645ea820d0bce0f1c62b81fb00de0c1414388bb04fa203404f836906fe0e141c08a6d12e235c634b82c89a9f2fbc51888eb1102087c63a8c5706a204a41a980970dde353c6b84c75860a31d26b8c21f05f60f94173827d004a181c33782a70d2e1dfa6a7c21f0d821af417d866904fa00943034993946223ac12385e3132618f46a78bef0b6a18844408dd50d7e35c433486089b4703dc4404d0587ba0c5c1a9474f9a0a1d3a6aec8b50e912c6651888eb048e19244c98a4f0a362c6462b8061060a0a0a58cc70b06a20d4c08386ef0c4a188421c869f1ab9264e324870b048e110c58c8625060a0bec4c94c898182264258cc2470c92322458c4d4f97aa083430d8c56975f19545d74c898dde1b8412386491911352e32a8600972f10a432a8b9699b310d43038b890bca162c2cb800a8b6f18f4695413f86c62642060c133027e16dc0608cd89a87348c6a1855b105d350e3808da70a561314691882f09d615942f884351a222a8a060c5b70ca603046d38d070165347e378834b0a21341e3b78b66968f16a468349938dde26922dacb2904860bec5a3802304fd03062da844b05761b0c0998993178e03024c9c5b70b6a264c4eb8d13820a)))) (q (q (q (ReplayFast.packedGroup 6 0x95451684a5012a12a45c786ef06220c4c18a89b9049e208c3148a2910e2337c4b28361075624944838c4581de0cda5c7cb8f17c714045144b8f8eca28e43b78a35145a21c45ef896490e31a9431782f10d021b244388aa0970328b425284a30dfa0d9437f87130e2228a451189d30ede1dec51a8a27020a282c23184291c0d07d60fa824e8a0318e42804a2d946228b43bc89d296ef080c1924acb8e1a2f8a559c3a30661296e1118c32928703e46bc4925841e0884411450388ee11e4237837f071e0e4c4c2892919621eb46e3802d1922208a268c7010a0211dc04a8b69061e2b0c1a982510022179c0f686050de60ccc273850309a11af61ae8bc08abb03cc6944501894a12a437e8c4a861b193c10e8db485cf0d5c05a8822834b0e5c6e3416d82120d0a081c80f100101f60b6807d08ba1dbc0d2876f0e420ea4173897b061a1b0c280855d0842040a2aec721063a17b437984c5016514063b78747061a1c841d4876d063a1b0c00889d71a261084081847f0bda1bcc6bb84d08843167434a874486e304446d5430d863a1b0c37086e30e021bec22e876f061a08341b88dc90d2a1a241fd8421056511763b789d2884306fc2c789f6861b0a441d48721063a0dd40f781f505361c4418643718bce1402081c29107521c8418e801502ea0dec0fa829b020501f62f3807d13c10b9e1d088ee82070834329830c80fb28d4148855d02da298c361800f073623bc3bd876514b629c44a1892505d20b9c59a840500fa117445b87d5171612cc10686530842286203ec00900222acc1b8807d0332064c2cc848918a6040a173c39b063a003c726823d05360dd417387290d79250e51a831d0d86003c315862d143208343028421084e180c59a883f0d3924962ae831d0d86083432986050c06123c34e883f078e36322aec6790a030834565445d873628d418e800f05d211745bb8e4c88bb0f1c1f1806f14e105b6361845d0dfa17ac12086470c4a1884657831d0022157439083a911821bcc73985010eb62b845c7816c8d77369c6ba8bc68abb1b0c4f0845d8dfa17ac12086470c4a188418e87650e3239cc22e85010de61ca462289ff011a35a222ec5eb048218943108caf063a003c5e3845d1c7a2dc45c081ef060a250a0b6c5eb063a1ba43a2855d0b3a005414f89250cee1aec1ba816d07f5396e63e8a1496f7110c72d43a584960d4a163c35d13590a4614a800f05220e940048b7b058d1b5e36b897a98931c046824c458e521c9c35f4bd398921d324ffc2d90d7d0a46007800916f60e9403f829113fd0b1e10882bf058d0fc6108869917a50b9640c84b318890afe3458e7c85230a54007800916f60e9418e807f00f6005459a83f10bda249439481b705220fec6e482e5057e19da689c9d913ba273c68989e29b87083c6e14e7d8d32005273dc98f00de263273cc6f713c139d6212859909d539ce29a8549178d39c60278c249cc7065c0cd80a1010539861e6833e9cb30c4419841b38b8e022c0d9806902ad2dee1d281750e5627ac5bd4df98a7a29ca43fc1851bf2268c56880f910fe0cc41138cc89c7b090432481fb04fe188417d86730d7d38c64d7876f135938564d3877b135937e66fc89ac9c0b1bd44d7487f866e0cbc189887e9be310d44804def853e24926f2c213066933261898cc8910f073c0258146810f021c44343df8e520a761ef829d06e9249639489249bbf1a1c3014ddd8ef226b26eac72b02ea0dda41fc66f107d319e2668c669b6f15f439843f99cce0d4c0fd82dd07f1195e32b8d7493ef05d44fb4daf8dda1802686cb8d085214fc6864d5180ba05526a5c6e51a61310e37e8c42890b087424247bd809a1ef268fc00f1a3d0aee00682ba86131c2c1844caf894a12a431144af995e12ba661c3611985121638684848ae3148c2b847bd8a4a1ef22bbc49f0aed34d62908df08d531284354428f89360a3a2d5c49f0b552a1601b8a84826f127c09b47c3801a1f0a68fc0111a692f2612a8000905f1c3441747a9839a1ea24a1c39b128527fe18e89fe965b392c5964baf975e2f22671c63d1ba932ee31d8dae91b70c7c46d48d1800e234263ec36118f90aee39582ba99731b9468f4c938caa3792632c65518c9026e099809a97d71c345f54bf98bc62fe2313c6fd0c4d31fe2f18c7e8b4f1a442d349e9899a27a2644c7011bb92fbe3868bee976b1c347384b539c8e385209fc13f12a52c6607c8cba80ef28c403b411981c2046230cc03f0c311176020845c95671ca465c49b5862226d2543c0411aa12276020889c8893010422444478082111a502c1f504a115361d6854c93932a2c1a149c5816a05721b2c6fb13c61dbc53886fb06ca38123dec4b5039e115464981468e2b36dc098436586ca1bec37f8a530dfa29945a986e3086a1c5410f8227005a255c4ca84ef06ba1ef238ac365086a1bec37f8a530dfa29945a986e30dc223cc3028a1b0ca61c544ab84ef01f603c44ca891706ba31f24c9c0a500d123ce37086511681237e14c837a86cb1bec46f895711e6227437f8a530dfa29945a98365122e0d8463e87bd14361944214846308ce230e054806486cb1bec1b280ed132629c446186fb06ca03b43728331075a278a46fc6fb0dc6271446f8a1b0a7a26c621484ee91bf27141b286fb11be08744c98a710df6230a4c9c6e30b36) (ReplayFast.packedGroup 6 0x7ce390831107462acc19781f303de1bcc1ba837b099605fe0db817e990303bc6404aad9cc22ab43a64a8f863e2a3a785c64517d1395e07583111cad3c2611a8e609e0f0cd4782c213044e220277fc22106693b1e109822710bd3a162c58e849cdf3bfc76389d895670c443908e6f15652d6631d85e316b13b1e28988a3133225044ef85350a9239cc4eb89cf16c2276c11a843b0c623b1c6a0cd410c213c0e10788769e030c4439083a315660cbc1ba80df01de07bc43b4eff8a82277a764c3131d912d8637e863916c13bf61888ab29df718c450b4cf98c4a187c0f68cf89df30c445604b618bc633ec312800903da2d821fdc08b07f53bde113821310913b2e76583349deb14545214b13962603c420a4b51848e1c2c31e8ce316a13bce0318b6388521954233492591d619542338b63124930ae0768c2a9de303c44404eef820a20e231fc63f0e3127fe2f286769147277c4ff8b691146192c3c04eed9bee3922451c9df13fe35f44ff89df0e021c643b58651088e344c45189d6924f24bc4988105124d228e380812311453bae4b48963020a25ba625c58b18953ba614381fa9dcf10a432684629dcb0e8c1974ee38b5e13ea770c6f10c862faa76fc10514813b762a7898e9db7041400b4ed98416086c45f4ed781de0cca27cc85109f13b563e8886e91af105c46b4ed389a62d924ffc9e313fe27644ed89df0a6a15242a089d7139e27540828d178dea392240dc81b1a2d3b46527854114753b3e18b837506a6281616d8a049d9b1a5c65f4ecb84263b2611388769cdf037c0778cac839b07347374ec78b5e13e2014c49d0051375e3858dd693ff27fc4ef4e539ca60d52762c02300d13b0e06f80ef110127fe2a08e730a923b0a2f4c6250c4617a44ff4ec393aa1bd44f08ec18ed6310e31c8c429d7f14d44ef4e978416086c440463f8c7e1e0217ac58d0b320bd24e3c71d138d34be6978b871d2d392e2f58e4a9d7b008c01884649ad300446b44ebb81ce03ec6564eb9805e181275bc6790d2e20b43684eb58d16181a055c247015616dc32183569d67091c1a8483d886a20f2758c24706b101e63418079056d0e963f883a511013abe21a82250c0d3ab60ee81d3012d3aae348868700ed3aa62c789329d4f11142774ea5843e3a8e106888096af08645ab4ea18d321a2c03b4d2b8a5a2de20eac15902be048402e809681d318e469540dd83aa055407480dd11013a7e34b86069c97092c31243f59c960fd459a4b63847e2d8a74ec9ef1d01015602a815e80bf017c0ea815e81570164123835106ae389c6b980ab02a93a6e02c8dd102b602ac016827c9d33191c32e84469d2f1c7c7404d4f8fe231bc4404a23848e0d4c18d8bd51a9e288a6d1c0e51b45163e2c7859d00ed3a5634486069c4f1bbc12386251c4e190a749cd5709dd3a46740836f8e4627ba160c36f050e0b02747c63d0bc62e9c74786f29d0b165c7424e8f848e190c2db4e8d9d021812745c5990b1a004a73ac4c50a5239d2744c4cd0de5190e18d86429d0f149c7408d3a9d0b004c005801511313a0e00582289d0310d42178e7f890239f60098015082539363af8a6c9b6336c45374e3d8bce1bca712c42f0d321822703c0c7028937262d380769b6b16342cc80769b631d9c5334dab816a03f26b4c24b15c1352621584f28fe30c643f84cd9807a01042864c4988363122657c10704560f1c1a84c858eb63212127c1ed049d315e35a862098a71a541594c4b8b2e0aca624c56f09e52f8e37684dd0c0d2e8e33c86811c4a205a095c12b0a0d26862148daf1bf119d633a81fa852313144d04095812a0a421fbc09507ed0afe04a82be973b025466c4359812a0d623e1c0950f85269604a89a4914702544514b8f812a36c25c0c0951745002e04a800a8027025400949fb812a27ea17cc09505f1005604a801496d7025462b40ab812a02aa1fac09507e92cd604a8b6a965b02545964ab7812a2cd204bc095012d28e62f18693171928d65ce89229463248c516c3830139288e31e8a2290e721cc3fd4a298b16165c03b4a2798920272511c5e319c62ebc4634a1f8bc62e1c3c74a0b815202bc1414a038aca1bca4e9c77314d926e62028354934314a453949858e3a1c7c03b49659a920d5a4a4c77314cd24a62978718924b10b4209490794c2293c5e18a1690e310a42794823948624cc2cd8a6c8abb166c2c585971251025604a8a308a030c3c69b44a78c8e1bf4574409593a602543b78a34894b10ec1e444a383ae280a04ac09514611176296855c812b274c22e8501145a2f8c04a84a50946129c51181051416197437a8a1f0a7a10a423144a7894a129c6918e068b0b14d4281c6ff1b0514063bd8a26812b02544a444d18a7a343a254c43b09f1025604a8a3088f319fc2c2873087d70fac1bb447783ae103222eca390eca274a04ac095130a117437b8a34812b02544e9446f81e615045748d2915d60b9e10982270992105a04ac0950756208a04ac503095226843b28a390ede28d43bd8a2717020954516847708f211bc4b282f10d0202542008397075a1cb449485810e6222a43ea8a2d0a021344514862b156d025618780950f5a32c401685011b8e09441734503895226843b78a3506fe208c2818964904712a44d08cb10f5a1dbc51a892501ce381a254c3390eca28e43b78a351702)) (q (ReplayFast.packedGroup 6 0x301a758c2111d990a3e250828e87f30c641fc4a238e16288a4b2c70d12c92136087884c99430f4c6504aad879a2ab274dc0051d35353e3868d4e874b1c2c1d24e8f8e163a3a055c63d01550d1e10f83469acb1c346b24e278e163ac26b4c3191ad11a363728e2682d70c6c0b543a7874e1a325bcc5e316f100a601c8028936f14fc4db4a398c6e28e243fc3ad10fd35460ee8d5087e3179c1f84eb78e1a3ada0f9c6fd03e53a162c98e849c971c2c7254dc3875e23ba35dc89d0d75352e1898dc285b70eb46a541f585b607d2664c30f19912d5e2f18b569ae71c2c5304bc581de037c4494baf8e1a2f1255ec653043a231c6b989a1175d24a637f892893eb088461947e1926a038c4fa47c58f8a1f8455e4f2380a209b2790c02104f905ae092816b01893c7e3868bd51a9d35ce6b988c69e3b37a44bc4f1b80ba057a78cc22b04d13c5e31889529e2b084c11380169dfb3be47728efd017600b420b488588fe1ca44424e979d2e254a77bc21d1ded300e3858c0298bf2a2c5638c5f1cc12e161098b8493eb27d449a4ee586223b9276cc02b086d3b0664c89329d2b25c474a8932980f0e7c6034c318dfe14c46184eb7899a049c2854e95812a32624fac0f5112527b627e881d903a051210dc21b0416005a0f3c9ed13ca079c4fa4e6f81c603d400b4e2191de0cdc198821b042a0c544234da991fe0c8c02b8c6313ba36a44ef468d8d1a0a641614dfd8c8e091c13f4dbf8bca180a34dc69b0e8936462d6874c890f121c4f14d7b81d637f2660c6510c12180c2168cc09a8303bc689c227066d314e4778b151642311442c4c2b885230ac5d44c4d8852307c615c2e709dd2f060788b0a83e7191c2f581f29647013c54249a18dde0cca451c31501be0cca281c5e51d29121e0d98487114603cc28189df134225863728b7e914725ec73c8503890e06cc451850313ae277c2a084a70ed625845918d12937b131c4de4b798c7a1812281c487036614b428149a193422ba2493c92712592c8e2a080af80c6197460a8469084a02ba505c56f19b9121e24389d4934319643c04487890e38024b0ce991181121e24389df0a6a152473989d71d822de2243c1b313be228c3b58b3312c2275c2248d1300c6197460a8469090e02be261808d015e388450549618366140e28189de8c7f23bc58a88bf1db2311226fc28d0aed0cee4778ec3066e0cc418a8e9683e7090431241b393b239bc4ef81b30c7e06cc0f989df128239bc26f897b01e6276c4d084ef09da12344518999046a233c41e84b1085234a410989d7139e21dc2d785190c6210ec4b08ab316ea0cec6a084fe956722e43f786d692c316bc079823515660f344d98e570b4a15844b081071b3213fa559cab316e9268646786e308dd137e0d98e7889631bfc6d284ef0852111c691850d037a36420d9c1f313be39bc0d989d709be12c44bd8d7d01e62f02258c4df0366277c451899903e639bc4d083cd136612c439086fd1e2620f42f18877063e1bca258c8a3133239bc0f989df0366137c4d083cd13662c8c4eb894113b6112411a8c2b01c203c443b872f0bce12c472489db0d8618bc6898abf0852194447987dd08ce07f46264c2b9cde07cc4ef81b309be275c5e0c4ef08522de63b58d1293432c8c61589d7128226644d0876b0dfa2de406380e101e221dc7898a3116ea22ec3fe832503fa3c5a4d0c9d70e5e276c5e08e488daf146425444df83e6131c0d989df1282228c4cc8e6f0dae137c2708c5313ae1cbc4ed8449046a3924361862f157e344c4458651134235ec75b4cdd8b5e14646df46d793ae1cbc72486c30dae2f1c6988d128daf1bb421486510dae2e32629c63916be1a246294b7996461cbc4a089991c921b0c66e89db0c7234c45e384291a1a1b5e39e84f2836707cc4ef88a3133239bc26286ff0dae0f344d981b301c203c478f887683671bfc2628da509de162c2cb82b31e32131441e8429036621da36bc941114639bc0f989df1e2a1b5c4bd8b790dfe13144cc8f1b018e038407888771e4228c45e987f3064a07f410185e712be1a5c78e4f21898a3c7e2f384b09e3725044518e6f03e6277c78a86d70dfe13144cc8da509de162c2cb82b30e3a3c6c41e84290bca27bc34481b3064207c478ec8170c06276c3258cdd13b906ce08e81b318cd2f4e5458ac717a60d0278dcda50b16165c159871d0dfe131478c883d13de0c7c43b4f198bda12c231fc6fd0c7d05fe1ba817f06f53c5e5d48bc71a613c5637f84c519b203cc6d284ef0e820cdc568833100620c4c2094f138bd612c2788c651171912c618e8ac0851f0a3c357846d111212c43c84f0f95162b1c1a08c6b98d61d32780c0ef1e0507ce4ea81f31c0134c631c85e30dfa33e43c78689102d07ce4ea81f3078e228c4cc83cd13663c0466dc6f912f52e562168608957f1a9455f41f393aa07cc700451f8d861e020f9c9df0e5e27544678941114626647378d31030a02cc4bd8e490a3e16bc4eb86ff0e3207cc31589b3172a35f44ed4b958b5208d43528cdb00de37a445b81070fa6142421c86128a3f15ec45189990a3e275c6be89db0d4a2e54786c62f116e1f4c550451f8e9a22e4435851f0fd2273a28fc51f1b7d2f065ca8ab3917620245e041f383e600445594d31924602cc4bd80eb19660cdc6488ec91a61317e1158c5f0c41) (ReplayFast.packedGroup 6 0x7f40f78c63064a16e44a087f31f4624f22dccf9d077f28c44bd41ef841a3e744bd802d10ee02d407080b903de37844ef870103f20d5c4f182751b52397c5b441ef805a21dc072807d1f3a07bc10c83c483df08644ef807d1f3a00b443b80e501760efc3b589dd0e8237e4063807d06fe3e744bd81fd064a1fec4358bcd0ffa039449180e111fe02ec05a89cf08d6321c3ad8bf503de275c2dc8998859f0f3c1b482cf0e9528d63818c5694631bdc72448d58f9e275a16ec70115d101f67ce897b00fa27744ef876b1cf10ae65978922854f00b40fe80ed01ca23fc43b8819042220b2151c75b071d07be22588cf039614943e78d5913ae16a429589f280fb07bc10c807d03de1b0c7ce897b005a07f415c8923041a21dc05d80b701c202e447f89df0ca61aec46a82a3054e273c29e8b8d1bf23164337873d0d390a9e3298da713ae031c28e82a70dfa1c044ed89990136044419280c10fe50a9e3298d8309ce14e451889d885471b9c2f282a705460b741bb48d583fa031c7ce897b00fa00b40f7820d10ee02ec07088ff13be194c6d389d7017202dc15c892311aa35dc6c189cf09ce139429c89d914621b9c2fa87451cf128c637986010cf21ccc71489e091ab1b7c1b2870106f6266404d89b3064a0f343cf87f2871f1db424342b983de00b4072820d10ed01f60f78f9d12f600b415c895f07020e3c1c689b31246039443b807d13bd0ae67ce897b005a082443b80b70172039451a8a310e420dec15c87450b16165c46a41ef9f3a25ec01688cf1f3e3e847cb81ef0b36162c2cb892314620acc1c6895f1876237e05b80b911bd07be4bd8b8719561d144af82290d2a0e041c681ef03e20acc4d98a7f12453e5e7d08f9f1f3a277c3b689d908d61d6c0d988ff00ae07f40638f9d1282277c3b6897b005a0c943f987fd1f463e5c5c38cab0e8a08a434a85f503e22a8c1594f978b363e5c4914fa386ca1bf438089db1f3626627cfcf9f1f4327847ce8e689f3f1b9c38e871f1d020acc2cb86951e72180438b89de9f3b00b4073821310ed357e29e8d5e9f372a347ccc6a50c5e2a825fac51b0b5e216c4e784fb17ea16bc437851b139e35640e58923020a276c66e856f096613d45e388bb1076041c088813913323e641e3874c9f331bf47c48ac306b625044bd86330166115c20d84f101ee039443b4bf5820a276c37e85af0a36216c37884fb020e04444cc8bf511761d327cbc747090e23fc2b7886f13b2072c5f889cf0e8e1b0c3c0873d0b2e162c15986510bca2e327cac9710ede257a38ac71502b53e4e1138213082d3e464f0895f071226ca745c0f9099213c44f78e8a9f1f2ea4109822708293e360d7812c8307132426381828d6307b40f88352834f069c1a041df83be3ab424340878942021c3584daf89b636ba7c5c6ef06362e9c23d4f898c8e091c60186ef0c4936fe3458dbe9f0f14ac6c14e2185523882637c31b18dd3e1610c85029f073a0430346919d021a427c0c4930d393dfe51e852b14913df61158abc9ef703d4071885899e303d46784f79857e181a0cdc19b0142065a427c84f09ad3dde41884529eeb0134023823685c30b841284a7b861e29ea795c48100263caa7b9cea112e13dc607a82270669079e0f389fc85170a2c1b4423d847a07ea7afc7291ebd237e39488de9db3124476c495d92ba180a7b7c20706493db61878aca846f0cfc1a08239046e2c9a7b5c1ed11d92ad628d8ab49ed31c841d187449ecf039c7824f638852195410e86051a1e1b843738f629ecb2e147828b9511012b86380830f19222b827b1c5e71d7539fe29e865100c9227e46484eb084a39fa032c42908ce118c05480650046008468742e18e020c3c476809305c2227c5614f619572218a789cd27043a23ca560cf131581347e3808d1f1ea53d7e337837a905f14ac4174e6f9b8e39ba79cc6e90e3a1c7c79c47f581a21fd2560cac1063e10527aec7fd06493d6e0fe8324905f35f42238d928b73131429586ff0e420c5c56085e3088e20bc2c985b88feb1fd41924f5981f6039c4404f578d0a19f44224f558e5227ba7a9c65316d2087467684e701f6039c20c86048d231a443004d4381f6039c44c4cd98e02131466c8d42905f1c042628cd9062e111c2588ad91a4620bc05a855b0e5634ec46486f30bce104a7a7c6fd0c72178c30f8cf919f6180c3028ad3063a3d3a7a8ca111492269c63e8a549e9f19a43798e878e563a022dcc4c50b7227bc7434f4d8c5a18bc4a24f4b8dfe2b627a4c5a91a453d0e7a184ec806700e4019845498d72b1c5458c6b07d93d1e4648e349e8b176c69f84549e8713ac46480e508253d0618883a114f938861db8e209e7f0cdc19783131631377e2f28dde9de303847784bc1885219545a08bc11a1d35260788d489e7b178c31b8bf90c02392c79dc031082517c627585f10de53ce674084ea964701245914f3781e2005a02ac0f100a93cd62a3848692c325846c14f3381f2166c1dd84ed0de20cc2798c1051215224607d80e7112135ce3808d729e5f03bc11383329e5b294409189149e57002c00a8cac9e530cd4793ceb916992a5e5458a969e4b1c242f18e891e093b3654581a306812d5e15d8f048677254c489833b1321213631e8b568e17146c42640ab8e1602aa333c67b0ccd0fd638383f49ad31c2c6b44c078622))) (q (q (ReplayFast.packedGroup 6 0x29943b28a6099e733cc5304d0d947e1bd4641ca630ede2982567c77b14c1284e3bc8a6091c7238c530490f898e1384641481b861e004408d881b06a9238e4ed876f14c6238c37a8a3e91c70c3c471832f066200b45688dc710bd238e4718a550ef6276a471c8e3147e276c1d78ace91c7238c1d789da91c7298c1bf870111c6276c1d683ab125e25b4509846f121d284e3808e450d0238a449e8a1299fb03ac67e42a38ede0a8a651cb87086a2eac0054c958086115a3c5c0ed0f15134632884d0857f0afc65f4c838dda13247bc84168a3f147c0b54c6b83961fd2631c599084a37625edc5e317b52c4e031852d0e1a048c6dd8b3f1626056a5cac6551729315e266811d0a19312e2c08bf4934310d411389a10c0d271e1b5836902c6059464146bd938e1de435e48e79ba2374a35eca4111ce357c47387e91896263c4a888e714be315c35e89ab0e0224f262bca4d16a61d947058a6a989729344738c4b01e62d4c3b28a6b06fe0ebc1d68a6912622dd42c088b315221cc433c86511a19312e079833706622c5437881f1136e38da473c76f14d215046be8b53142a1d945358a5f11ce390c2d78ab316e9239e47386ff08de1bdc4c749c79c26129c72287791c8e2d4c4e385851c85271e70c84a709ea16bc5ba844911721fbc05786d7142902be253854116da02ba3a8cca30ea1235621584251cf91e065e086551de62e9c10684148903120400a800b0026104c20b84ea8caf172c3a380b30a7a273c0b588d513ae04144ed86fd178e23fc36188cf0e2e1e042f1878f0d1236bc5af89c7086a138c2738d1111b6195c4d949218d4a248436447358eda1d6c62586390ca6194462b87349897312c3ad8b691afa1db46314c4b98d61bb42f28c4b1bf131ae2148b8d16821a2403e8c4b09e51cd6631816b0d8634c439a8bc698c7273c24389e313b205ac4ed8447020a364c4eb4c5793b2278c4e7816b13b6111c0828cd913ad20be1e68c6a8e6b121c39a8339105d1cd629584c502d61b0c37f89990bc618e466c87350f021bcc32188c9086a1cf43004c318d321a2c1594b5b8406099a39ac16b0d861e0439a8f3895ef1b0c549c5cb0f0126fe61382b891ab14ac05947b1809a073c0a3476181a21f3a26ac30f09a91a1e2d8816309fe2a943d841f983f2318a173c16b13bd0ae63188f2283670c4c5ad416b9c9237dc72389dd0ec2121c47f816b057238645a98a3112f61a1c4d9865713ae06cc4df807d01ce0b9c43b41b38a5603ec0d94687873e0c4446a868701f63bfa46ac311073e3252343c39f077f2b4443b42e78bce2a4a15cce4912be0ae41df82e706fe0e4c491831114fa37da173ce4713ba1d8424388ff02d62664173809b813633ac4a0416b82d60efa1d0c3a112450b9e19c8e4713ba1d8424388ff05720efc1888b531c92192c7768f4112460b9c0d9852b0a7a1aec19989d7139e08744a08f4f18ad0b9e06382e7115a369c3ce88d487870cc403e832e8783248c1d08f711922371c43b42e781f203ec073892310ee160462d8b8485730ae41738e491dda1bdc4bd87ad1f3a32c215cc9b31c920ae43438e6885732d4c70c89dd0ec2391c3b58e490dea2754734848711fe33ac4d9865713ae26641e688cf0a56131461881b3139e3c3c06380f90f760ae2173c9dd0ed626cc70c8b531c920f041e1877711fe0b9c32b89d70dea275407c89bf8a5606ca343cb531c321ddc47f865713ae1bfc72489411f0e37da32bc99919ce33fc04d894085cf27743b583c102d7345c4ea870113ba192c38c85131c9238643b58b53061e1ddc47f88cf0cae26fc35d8da715ee273c4eb8d1f19da32c417385af1282084c113868700a221dc20d85f70de637841e1816b1c1e276c30f869f1ad634041aa88b9020e354a707c43b0c6230dc2294de18e523a1a343c213044e21dc2d7830f09e21a1c3008b5f0dce276c745843b124613e46bdc8631ad91a1e34389cd0bea0acc2af86f295ef01f407d80e709ce2bdc43b49bf84461a4c4df8cec85cf37dc67688cf05cd24a67b08ab4836725844a089290eee23fc4678d291afa084c1138877099213bc57584290e322da44e786fb1332276c25881b29ac30c54189887698af31f44ed492992c21ddc47f88cf128234a46be8213044e276c43b84c909de10a42fe89cf12522da44eb8c7d13311dde6bd87770546278459e89d50a82233c6b0895f0d02315a6bdc2a313c2121c37d8e56967b2cf424386f51c1d2cf637a8b3c8eef1ddc4ee4c5798ae228454686f51cae27541b286fb0dfa1c040798541090e276c4cc89610eee25047cc89dc98af315c37a8e5713aa1b8c079854109da15bc3984c5786fe378458a8c5713660e2c4918d7b04423c0a72bc8cf0dea11bc4ea4de192be1cbc1c98f911cae248a6d4c6fd1e15315e188839f06620cbc58a8f0097eb1a041c9873096f72c644954a7f98fa28ea425c5af09fd1fee4068809067e0da41158ee88d431a84306450f8ca6143a3fcc95f105a212a2dcc65117d10b86187870105c223b21e2c2a313c10a9e14f837483df00442f58b7a836731f44eb407d93be07bc03e8f9d005a0a9c07080ed10ee08441e2876d0eb606cc23542a78b7207bc4a0807d06fe3e744bd80c703fa23fc63183250ff61fe45e6879b14fe273c1538923165e321c7d04a7f818e01f41bf8f9d12f6) (ReplayFast.packedGroup 6 0x309621386510c012db601680fc95eb2fc469f841e938703cc45340af89a6270c2a08539015e24423a8c3cf0d5a1d4227cc04d184902be08384f9149a04444d580af1c9128c6518898e815f041c27c8a4d015e0c224e1ca41020e13e45268b330ef602bc72444f98dfe14ac6d38e9915b102be27a844909f214f40578b6d122204444d544f989ea1bdc4c784b1942a293421d84b10e0211bc488851d13ba392470c8b53128616bc27c8d7b126112c64ee89ab09a637ec5a984b1026611bc0a88af5079a0e5c4e144b19356293448886db043a2af4588822b1c1a270a14dc6ff0a56131466c84b108de355a11ec0ef162a005a0bfc31d053608f204ac011052a02540bf4e37898a1c243794e358e5e389e7248a6682a3299c35e8910800b00140a847f7800a1fda237c00508dd243e002890e83bf00140ef4e1b800a3e4a46ac00511a920be002882e9c1f001479d4781800a1e02705c0051f1537f60028f529a3f001468f4ddd800a3d8a6ecc0051e852f060028bc09ad700146b54dd1800a3d1a694c0051df930ae0028c2a998300146604c4d800a313246bc00511ad33be0028cee9a23001475641d5800a0752055c0050155342e0028eba88bb001422e43f7800a0fda1acc00506b132b60028e34934b00144d24b8f800a2e3a61dc0051a212e060028c3a96d700145c04b39800a34a259ac005195927ae00289ea85f3001417c48db800a236a209c00508251066002841888f7001423d4b25800a2ce223ec00508f9105e002841691c300144704471800a11c24f9c00513e52c3e0028b6a9617001459a4ab7800a2ada54bc0051615025e0028096938f0e1c4e349c19dc2048c6e848eb8bc618e430248cf871a2dda095c2410c4502461d489c0811f26646ee89aa811316cc0d085d8808314f4277403d8ef21c5c3c7403b8a52141a007c0d11a150036095850c800b003c006800510ee233c04788eb007a20e429e8089008200ec3bc8651164900fe3b28876807b2a5c0478005001e003401e886111d6233c44c88770eca2164082803e807b23ac020803d0a563d2a047c0890122023c587800f000a003447588771baf1dbc40dc6f511251d361cb809c807f00fc3a6460b8c16206a26ac60b09a936a66d4874c97b72f6c3a642e18c160b820f7c1ef0e99374e7c7874c946b28d43a64db99f121d326d9c60b1ea12b06560874c8f571eac3a64d939e9e1d3262fcc5f0e992e965d2874c9afb3c943a64d6b9e7a1d326b4ce1b0e99300e601874c8c2b18543a6484d909a1d32615cc2b0e9935766fe874c96f32de43a641f383e61d32493c60b124d12c630584b08bd317a43a64cfb8c163b3a5a8cb510e9933e667c874c96b32d643a64c4398861d325b0cb610e9933ce6eb874c99df389c3a64ce39ad21d32511ca230e992e8e5d1874c8d1b1a343a64cd79d661d321d2c3a50e993356747874c998f392c3a640ab81561d32253c4a70e9928163058a04943f287c3a64b3396661d324b2c9650e9928e651c874c998b182c73d45b78b6e1d3265dcce30e990c26184874c993f335c3a64a878c162a1a641cc9f0e992e4e5c9874c8f1f1e3c3a64b5f96be1d321adc35b0e9901ce039874c98ff32ec3a64c5b9b661d325fccbf90e99189e313874c98ab35f43a647838f061d32628ccfb0e992e065c0874c97db33bc3a644858c1612125e1cc7f0e992efe663874c902f205c3a646418c821d325d4ccd50e992e7e662874c8187030c3a6478d8f1a1d32468c60b11a12d2e5cf874c96772ea43a64b17977e1d32567cbc30e99226e5a5874c849b09343a64245848a1d3230ec61d0e990906120874c8497092c3a6444388861d3235bc6b70e991ae635c874c8d671acc3a645eb8bd61d32123c2470e99185e30b874c8c7318e43a647038e061d32384c7090e991bf637e874c8c7b18f43a646478c8e1d32324c6490e991916322874c8c7718ec3a6470f8c16226a128c60b04a1094e30582528c5318a43a646238c461d32310c6210e991896312874c8c3f187c3a646b58d6a1d32360c60b0d81178e2f1874c8893182c22444478c16111a31bc6370e99197e305865e81d3182c387403f91d6010401f86fd01d1233e475877b119d2a9e2d78d5c952f23ac0078005001a38da0c5c18b028d2056028881494cb088c2f28eb494c7073c2ee4a618dee264236dc91112a2293472d89aa8db31b6c36c860294bf18ac38c44b1898a12c252ac3dd062e0dd24d4c4b31b7233742d7857f0bb607340e289a89497086474f4a3f841a2cea0a8cead02a22caa509c53f1de5276e1d98caa938305d473149a98d521d224c6c53318a91d364ed8c830e9a1bdc4c6496d87360f7423b492f80b22a9a453c4c50a5a13b23fbc0c701e20c9458587f70c02229c62d47f58a4a01443fa474d8e9a276a471c315162d22263408c5090870bc442146af87a62a5a147c6af111216b42d9828f08da15f42ee81cf0f21217e0888ee28e9b29943a68a1314be217c1d5896d075e298c1d6892f072e270447189a9079a2b3c52a8e7718951d365328a4b10be0eac4b683af14c6284c52f83971382238c4d483ad125e0f346798c4b11422b1c3a685a914c21bd451f8d230fd2111a5f0cbe117da20626afc337065e1bbc7934d0d86222ffa42fcd0d1b8e2b4442f80fb1d8e0cda6a9c0fb066d34c62bd8c0c94cb)) (q (ReplayFast.packedGroup 6 0x27463b78a42928f1dbc38e871f1d02251c4cfc71f0e3a1b9c30086050d2a1a5c4c1c0151d05251e38e8a290ede1dcc32f8a431e7214fc48949058b5e31da451c72f16051dd607180f512be0edc64b88768ac7158c50145698ad215ac37944a18d4e0bb4367449f818e034c60b893087ff0c3c31e821d17fe300c12383ff04fd127610e88a28937126c50e8c230dea28ca24dca2f186e1dd4504849b06ca1bf437f8a2118be274224dc775141228bc61b8a5f14422f1c28c849b120a30e4250849d128e2d842f18a2b0c3d12765108905093e127461b8519145e32a427f8111133e2d4c68f89829873126c4828c370eea282452f8a210a3228bc329894716c218e224dcc370eea282452f8a210a3228bc5a98983093e127424d854101e62ba43158c391892358a52fc775141228bc5a98983186e297c292846f1209297e517852b098a1dd45048b53130630dc24e849b14be03cc57488a709de18ac2b7841b1a8e332a52fca2f120a297c7c3894694bf28bc29587751412014452f8775141228bc24e849b094211523baca2f16a6260c3ba89051a8703cc29e84291afe11ba3baca2f0a7a2d4c4c181331a8631543ba8d49889239fa322c6fd0c89350e3f48a2e986f30dc5174d2583c20562461c63b0a6e3a1c2148b3b1856119c231821d044e03cc4614d0f8c76178c5c6403b888600ea515c52514552e8e1c38e568d0f071434347f586c61fd201ec76500791fe61b187f8902b18c440a409188e60242348c4730d2128465d1816a8f6314fc50847618a6e397a27cc52509f10d7e1af87608f17075c3c5477f8a4a1ec23bec35f18211dd629e8f1283bf02340ef45e18a7e3522059c7730165172e2e5877e8a97172c2a545538b96154a0f1c5cb03c516962e585a48b43172c2d0459f8b96167a2a8c5cb0aa113062e584c08987172c26144bf8b9612fa0f2c5cb03c9171e2e585c68b8b172c2e245c98b9617222d1c5cb0b450a6e2f0829a8b13162414d45878b0e0a6a0f0c1e10535149e293829a8a8b151414d44bd897a0a6a2dfc5bf053516ee2dd829a8b7b16f414d45df8bbe0a6a2c8c591053516562ca829a8ee31df414d453b8a760a6a2c9c5930535151e2a3829a8ed31da414d452f8a5e0a6a29cc5390535076e0ed829a8ebb1dd414d45378a6e0a6a059c75d0ee202ca65ac68917192f0e34a8bc2946f1c2422186248943127c2508831158e1d2451b4a2b80a2127424d841f089e28ac20d86d316bd150e2a1829a99532a9445a8ca9146f32d451b477b8ef60a6a61bcc3705352d4e37b8b52996b1d944e84c5f820a1de45154c378ef627425a9cc2314651db63b68b52984728bc3b789d097831eec0074b61893e127424d80510c6230dc22a4b538ede1d6c05946578c3e1e3c3348b5e8a3f12b42be85dc816702cc28f89de890f0f3462f40b393be02cc14d848713c6195c39a4183830613c23fdc3cd0ff52a5e214853f152d2c9618783ab066127d607d89f4958b14746b34a59988639cc62a414f9a22090c0a78b2a85bb194c16e49a78e12110c6ab498b81e60cca14dc9a713160a6c52c425197de0f94128404b998609b4025879294bb19345a0420b8626082c1994a578caa2f2a51ec1dd1e350b5616a824e946b0c3c5958d511a222c3c61181548c8b191438c4a118852018c5e08a13041a087c2248b25098a038427749a78dee38ca4b5c5e70831243631b85e3146922662148d0f15a613c226ac5e30de50a6e14d890d09aa258444c8a3c92c32c54079854106620cdc37883131c1e13ba26ac4d506260a6c4868899147a03cc109833291331bd471944d58536243426a88a311323b5c372896b1c65253e62a8e7316c1135614d890d1c6608741138cb5129e22644b084d5134e284437d8365090e0e5c04e83cd16a62926317868105e23632508ce33053624344b5c46f1be91356380811b09a9258614d890d0dfa36a462a86390bc611bc7398b610c3e046c56184010eaa121a14dce33053637d2258c3611e110a6e14d852b0a7a2f1c25886fd0c72178c30f896b13b21bcc1878e8b174e25824ecc4c91c362b4a4b5c6fd0ea619c401e89d892c3178c31c86fd0a5614f45e38cf918a223ac189864b89ce0cca258c4d305363dfc29e8a11087614ac09984b1043a347c55e89a7045627646f58b53162218b404e83cd158912c6269829b1efe14f4508843b0a56253c6d9863113b20c3c4a78e330ef22f7c52b896b0d020bc43b28a571242297214dc1331bda315414d844909623c4c73f44b19bda0a6c52489d918aa284421d84b112c2194c4a78db3061e2f7c325896a92c331545b487191b661b84692894e896337b414d89d918aa10d47458bdf12d612c46a189611672253c2fe8b691b6512c66f6829b149229744ec8c55142210ec09981a5013a192c5b489a71b661de425883cd129e18b47be8ac48c972974719862b0ca6192c4a78a5705e23a3e3408920853731543f4844705353a2e189831511313a1e6e980e718553a163478bf89cfb0c3c7974e7b8a52226a719ce3314b139de61d86f29cbf3a1444f4e5d9c1e397272dc689172d395e14589c69c971d0420647818a7e1e022f5c5eb1c951f6673083ed047604243ec4e4b9ae60c643794b139626111c6dd4e4787522aba722cab706ed2d6e1788b5a9af7100c1fb8d3f823e0d4266cc11f012d) (ReplayFast.packedGroup 6 0x130219fc23506c2205457c833e9457150c2978bc6814b029404b45a78bc610a44b28b3b118628e42d38b99130528862b385c69407377c7464965898e161c539494782ca03240c6444184060d8c178844091a3034450148c1875a3242220c8190882107a413c30f1ae61bca39bc07f170e1084009471f8d22004c0b9858d1cc51c6e2148cb51756004a375c3110e420ebc7af83eb1dc9155e04f827c80771c24262803a89370ebc19b4453904e1e4a1cac43b055f1fbc27e407f8e5e0abc24d807f043a1db4581407f89360e54157855704261c7c111849b0e6607f403f871b0dd61b9c5158a2102d62cf44e786c3105a18cc47f80510a461cdc31c8c430c0210e45e3841b08a620ec3f3881904d233ac115896511811cde515849b17ce0abc2ab82130e3e28844e78b3d11fe05ac3198223105a089c43b8721013a07f437589471332234439b8330945b0d8466f4a2b80fe2e0c24d4a218ede126a38fc49b0e660abc38f871d0dce194451086010026383a2abc72f160601fc2ab849a9443126c39986e71849126e06d89de8097126c0254a1f89362e8a147c49b051d271e24d89c68977126c25d4a1d89363d5a4e8c49b150108de24d8236933f126c59148fd893632da451c49b15090f6624d83d88467126c11943cb89360f2a422c49b15d9210624d88448f23126c3c8437989360de23d3c49b0f4d1e5e24d87968f27126c420477d89361e4a332c49b0cc9157624d8b2688c323f478488fa822f39841f68b37045a045a114c007002208a20e4c615048e2fbc5e340db88c21df4451855d0c560ebc1578223042608740fe8be70e420274782895312e22c544898051133e26b41b080db102a09bc31b82f114cd036e1d78b1512260d84390809d079a1bac198849b0fca2f343ee82d70fbe148c47489fd018e3b040e480da933f126c4a98b151226014447489fd0c561b7c3758cb1016a2344760835506ae18dc1e38b0f0456299c04c82f104d21f743ef82d701b7036c5d1477d8aba18ac1d782af044608740fe8be70e420274782895312e2285c58a863b0c9a244c53382f1128e1df44d64947879a08d41b08c8e914701fc521477d91a232c22aec3af055e088c109821d0e6607f403f871f0e3a1c8436f86eb0dce1cbc30087731c1e004c58a848d084e00040e184050662031c05a83551486285c4a9897114ce244c4d682f106c22f82157c07f055e155c2ae476193a2275239dc35502360e922aec2af0646118603f8b64855f1c7c38e86eb0dce1cbc1578b031a6e277c159865317ad0abe39782af16061bac58e8721013a2f9c03f871f0e3a277c15989d5128226640b58b3d0d2a23fc40b8ceb19bd0abe45187370f5905361d787ac826b12cc3528d6f055e1b3a07ec093168501fe38f871d0dd61b9c74080fd026a181c34a873b056601fc1978b4e826b1c7438f8e810dd20534230859709e204d42ae87398426039c238455d81fa264403f89de826b11842cb8f390e2e04d2230c71d0e3e3a040a68013002a21dc3b78984826b1c7438f8e810dce04d20a6c71f0e3a1ba4016800b0b2e13c207ec0fd029a1954582414d81fa1c7438f8e810dce18043028ba70d2a1ce410680131e7220e429e8a1c81fb1c7438f8e810e361b7c37486e708c218043028ba70d2a1cec3478739041a087400984f1082a2d3c50f807d029a03f2230c71d0e3e3a0437486e70c7a193c23086070d2a1cec39c8013002a002c278814d10ee30045a780fd81fa06142ae44618c9e18f4329871d0e3e3a043738a4b043e083413a821d08c228a40a644618e3a28a40fe849b0e3a1c7c74086e909e2031c79c851317ce1c8436f86eb13fa264404e89df122622044b8855d016a0e1c1ab82bd135a0c941e687f315161df47ba8a4f18d6149a0a6c71d0e3e3a045f386e91e7213c429d852d01c23b6c430407f8aba1c7438f8e810646267c03f876f08c205322aec71d0e3e3a04373876f144228ac38e871f1d021ba42ae84f101da0c8c4a3899f00fe1dbc3b080c70e4207f404e89531226368c09f8eb11f2a0e043cac2f10f2a0c924a3c94714571dbc49949478e3a1c7c74086e90aba13c4373876f128e28866e68606928f08346d147618ede25220a6c32309a6251c3ae89530e3a1c7c74086e912261d841638a291e7213c40a68cf31de11d86390809d0e3a1c7c7408be70dd21b9c1c18a291b9a3ce427886070a5a05340638ef103fa293c6798325135a1fcc24ccac7166d11863ae89530e3a1c7c74087210dce072c50e860703fa28b43fa407f8ede1c7438f8e810dd201fc51484f080ff1b9c38e871f1d020c8c03f818508c2181c269802d0ec203f424c8133041a251c457c63b142d1d86063871d0e3e004c2cb8f39142e1b9c38e871f1d020c8c03f818508c2181c0fe84d317ce1c84374863b0caa19343b08529128e04fc04e8a67149e0e0c3528d01115e0c9224cc6e70e3a1c7c740832300fe06142308607005a134c07e8839026618ec32a894688c31c7438f8e810dd21a5439c8013002a002c79c84f1107214fc07e407f8e3e1dbc6e6876f142e1b9c38e871f1d02181c0fe86e90aba13c40638f3909a62f9c39083230c7619543268761052211844a3813f130a126404e8a671266293c352807f1a023e5445d83811eb9287638f8dcc941319e46b74a0386c60bc41018795119d))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1c53386a505fe25c434083f705d204940948a4f08920d2c11f82771102249464984ab0d9a222c5638d010a6e12221a5c1251d4a19540ef82811cce016c3708b451102181463884270cde1a7208fc1c9036e254c4ef830707ee0f9c2408991023e0d440948a4f0a66299a08fc30707ee09e42a586ef0dca1bc43f8834b1c5e112c223875f14de047c527850d0a2216fc5d385528a97299c1f38bb3149e14ce717875f14de04143ae44818392254c4ef830714ce18b41fb83e705fe25c4174830f1766293c21d853304e212040a684be8a6707241878e67150a1c1c74b8a6f029a3a3c5364481847e09c41accf5919d907264ef8953036e0d640e48a1687eb1fc4480802d1e410d66123864914460d361f38b0f07ee310216ec6f71c9907264a981b708960722139c0570eb907261238a230c7a07245878ea50c35087e5e3861483bf1bbc52b87f0836f254c00289de83632f1c31441638022024c3718dcf018a06dc1a841538d3e18820a5c16702c62112091c14b000a3afc002814b0e1a048c59f815310ee087c02c815d04e63a6c0d88243048e025c2238d6503bd09ce0918acb19ae1bc42238bea843f00146c389de82a7052c386812306361334637815300c614cc49787570a15054e002814b17de091c26684471d7e2faa0a5c00513ad037e34b8eae81570f9c69f402383c214ec0af400580460014055834d05ba2832055c7010b7100160028ea50046285c03180df1b7a2d92011c0ab00462c4c091870d165609cc59f8d1102ba055429a81528047008c1ac811b1d4a0012011c3590046046c22580050156151c3b28779043e083400b814b10c1008e157802284f71bd4528402380460fd46888b2903ba2c3c0f080050156293c13d8b0b043e1fc213dc70714de04143278a6680470d6408d8005004609ec5b48ea287eb00140af802d06b2046c1578ea287e711f423d84710b4a12021accb2b1a2209cc0ae835907e614ec002821d16c90fce1ac80051656344413981550896152c1068ef086b315041ac854684e70014139805d161e0d421acc7790eca02ac1a68a3b1dbe291a1a6c0050df208746f34349924e24da0a7c28b138d052e7778858800b00140a58243047e053c1a4875f0eca0d321a4c005029608fc121814f06921dec3ae834d97e6302a1a4c005029608fc121814f069205343b789910df2302a1a4c00506920abc5364349800a052c11f8243029e0d241a686f518150d363bc8ba31c2d0d2600286c30b960abe3808d82829f344451e8cd902b1052e6bd827d00ba2c3c1a8814b029e2c2c199870101562ebc1fa8063142e293c5378a6114da1dcc08fc75d020a299a06ec77114cd001606e8063000a35ec13e400581ba152429f8063000a08fc157811b023e22041fb8c64855f08fc0aa81539d862d9206ec0050a2602ac41c8153161e0fa4201840100ba09f4142823f069a1c5c06e8d5114de24cc7788c0b0af6152c5f98a17088e1dcc53384b30d4a0d2458088810b522ed20a9c14f01562b2c1ac822b07e6041c08f815307ee0a1438b8a170a260fdc1428717149e10ec51a82af10f128d61fb82850e2e293c21d862b0c210fce1ac823f029e2b2c41c80ab06aa0fcc3808a6f142e152c5278ef1020a28d44cdca6713221dcc71748398a8e14ec3ae84bf94da122637a8a4286b335ec1a8815304f90d260178027133612fc24584891711053e377831910720d6413e8285029e0d2c1a4840d02ba055438b89c10c0e3004605cef11485300639f8bf38dea29b24e0c02f18750d661fb81d31072047c0aa86e506b209e43778eb90dca0d6413c86ef1876181241cc6e5107209dc1ac483980b220e43bc87f09073053c18d831900b2005c41c88590eca1fc241cc31b00c60c6402c883901562fcc43089c10a6a1fc25f9c6a50c5a232c3bd87f08157091c67780ab1aba09f402c805d0fe22daa055ccef0156017413d868d16d52f9e71789909133195444c4be18992105a5ebc4c90856105a5d1c0e11e6d2e0e2f186230c3e093c5a24113822613ea4ddc9bb13a90e865c1839707412e0e68489b296c314fc5394b5381f6328a5a8c7991569295e10f8a56969f178c3014b43874634f2509c98711f224ec5098980965b03842cd81d7032e05cc39b4b2781ce03ec238485d992e2b4442e82211aa5247e4bb887f90fe247a591cd031ab12c8618a8e88963b371c6488f7b10b2089c60b4177863e39140bb8096960b18e42f18620801b1bc418a800c8a9b19545a043e18e1a2c3c63089a485fb0bf448b8b05148e2c744f1854d07c224dc1bf83ab12ea29bc1b28deb1bf635dc3408e2914352c765828a4714e2278c1d783e195a223bc5908d5310b104be0b88d2107d60dec06283e10ce62e4c0974b058dea2f94538498d93c61dec537492f931a048c0ef8b2c85fb087417e8a4701e6302c59c42fd960a3622129c21d001201644978e7d05020bf41294b0597e6314a06fc0df023628d2519ca3314812be62b988448a5f14bc2834aed8d4a2a340568d85195e184a055c0ab02362d4245fcdc7162a350445f4ad5875a35e46e38b1893770e5c4dd4375956e0dd2542c3e7024a0d4211bc099046d2a065c58ad500dd297e0b2816713a1292e1d58c81162a22fa519ca430ef22752517c53114750bae11a8051102a0ae4135820505d60bbc2ae44c1811a) (ReplayFast.packedGroup 6 0xa9a086c1c707aa04321fac3cd06d62f7457843e18b0230321acc4c9098a04c21a8c0450cc9053e26289a7137a053a1a6c42b01f613ba1a5c567037217120a7c709029d0c1e262870917a50bee262852709d906ae29b8964821b043476685b303550ba6339862885bb06e451042c18fb61df2140c5e7063a1bca13ece1b066909e603f84d484ef091c324834c829f1314294814e84eb0c6471e41e389e2328c2f98e768393166c1da878b01da11dc0518ca3010506de5eb84f2835f179c2a641ad897a14dc46184491dcd053e221889b03922a7a06fc971035a037a080cb110139037e7ca80df036e0404549814f199a246c0db8cf51b8e33c20a7c14f12b625d47ca810101be2a4c4b981e30b02072c37a8967035e25a428d81110b5e24a20d7c97101be25bc08081e30fd214ac4b18c5517e22bfc0d7423f8bc6187c3c78cf90cd2205a104c53d0c8907260de85c6829f3e544b9823f029e0dfc7ca897312e206dc187832f196229f4104891b03da0e2c513895e836f3e540e4414f92be3e544b9814f12ce09d44a181b684eb25c40a789670e02037c4b78f9512e604040f1891b0b02072c13a89630a4a12cc5f88e2910c6219c33c8ac7106a06bc184863916be24e420d86331a6506be4b8876512ea037c4b78101035e111c7a48c7684eb24f44b842438c722d7a104cad101f6211a0f1c20903c608fe37a8966842f162c5d041e391ee08240f1897112be1bdc4ac82170e2211ba10bc77b0a822ba46d386fd1afe10a40d742099f2a25ca06fc0df12e1078e07981b6839325cc0dbc6f712b106be3bc87651dd625d20d6c76512bd063628a85af0f05053e7ca86f512e504064b8877b12bd037e3bc895e80eb14ec692407180ea01c40a740a592a62b444778e971eb20cda050c3c7079a1d3420640218132254c010823f13be1404536821d06b2122204cc9df01320b744c840999322001c0598e2e80f702cc536400794de254c0db81c90202277c0108ed31486244c5338a6114da001c1d9875d00f6103404c8f1f149e041450b807f0d2e32ac5cb8a288133254c4ef875d02023b4c5218099149e028437780de8143085c1f080a1033102664a98101039204146328a16800f090c7698a6114da1b045338a6f1486244c3ae807b000e0ed45c7840c800f25c47698a43132208fc489893301a20e3400380990dda132426388811d4a373456440079266072c18b8721073a0ddc2068a5502c206b45cd8885107e001c3a28f1f0ade293c0c68ed5156902664b8899112660e3448980d100ae3b4c52186a5047e090c150807f035e026420681d10cf21cf4052862b0caa17e42f78a17088e13ac37984b30aa22d1c65c41d180fe07443a24099881202620e8c9ff1451029603f8dcd1c1602920d7c6e10e1a32245278c77020a22ec50b87fd1eb61532052c6f306aa17d40d780a50509026603f89331226015c7698a430d4a26441158e4b0e7e026431582750caa285c2928105149e1c3478f84350c0e1bbc307835510f6041c3ce800e81330264370870d171a293c0828a1681330264752831b0de60d542fb8e028133180c30486ef086a10a41aa8f1f0aa2077a010c02101322d920cdc2190aae06661d98d70813300844a989df020207240db891304ee29b404c83510332066c18d83190fe207440948e5d07ea392c2cd81e30b2507463f8831b0de20d447c6840d1c961d741da83f503be10ac2a8419b86a2041c489835307c2293c0e881af1f1a025c003819b0b6a019c13e875d035e1b7c0f183b50bf62aba0e8c70714de264420680b30eba0ed45338c890a36015c4998ab91781066e1a880b506a61b8432a8b8d0d2a1c6a0ccc913013226440cc80610caa0a0a0ccca6d142e1d740598a6703320d4c3868707149e0414537419986361fc47528c74813329b44c8875d016601ee4c883dd013a0fa45378b0f078e29b42698a6700ae074445d87fd101a02644b883b303360e0c499882303b201ec0ce81991b46058410482c083370ecc1b4836b050e05840cc893301a20c940fe8697058506661d9859b03b2378a04cc3dd013a2c3c04c83c714da134c47489fd07020dac0b082791266208c1da81d90332066c04f8a3f1b4509e61c080d11ede287a13bc02114c109c6316843b15da3dda0efc8c91b5613b20e8c3c707d201bc537402192a6087401041b58eba29b2010c9df061e254c08081b704fa06d41998359061e326401080ff016a0d44200832e836b277c0a6830f036a356c19780090022254c4ef81d108022cc20e8c70d0202254c13e827f036e04b404580670cb60d2a0dacb6f08022c7a08fc5ed0cea1bca080c9df023e285c0e481b712a60c1c17f83f705f60c141748281047e09dc1388279029a077c0da88810f86049437086e3168a153434a8dcd0d12020c0bc80c50202163c1da81d1033106d61f3845b03be01fc2168b9514ae112423286951b9a1b8437684c30b760d542c481b50ad90a064a981c9023e285c17483f707ce0bfc1828a8506a206f40da865503be01fc7528e6705021b8c5a2805b1b9a1a24440856d18e21d0c7228c0485d30fdc1f382e914de1c1c2408b6f17cd12061fb830505f60c1c138827907ce1c1c5ea87c31102016c22d842d172a1124232848b09861da2174c3f707ce0ba41a8827107ce29b40ef83550dc2153424442e994da)) (q (ReplayFast.packedGroup 6 0x38fc4ca80570d860fb41e68803116a331462a42dd8a561bfc139844b020e2b642238c54825314ac37f8e3f132a015c139844b12f604344bb83dd0f5e341418b8da718aa360c0948619140a348c16e837d0b8d043671f899504e625f44628b03063220c441d8835158e04343ce88670efe0e644c48ce51a0233741e986a30afa2be21ccce3f132a2c0c18c88310dfe14ac62a8d831f3624ea18cce3f132a09cc2928133067225f44628319083e24ec1cc8b330a56262467285af10960f541698851154a073c43188b519ba34042be85730d510e663618273089638fc4ca8edd088e0f2420d830a86331b0c139844b1c7e265421c831912760e642198edc873310e437e8b330c8e0e0426d84e709c6178c5d38de111b61bca1c0c6fd0d8638fc1b6c5e30cad0d9e3c7834f8cd2187a18cce3f132a09cc25985250d8604cc19c844b04aa0144319845708360c2c2a7830286171bfc29584c51d250c0e37e8639047d0bd61ea88a3068509ce5818273130214f470442e98396367c1f042d39cd6356215ec30301bd0a8e1cc80de850b022c0e981bd11cd09ce4bd877904e505b6352862f046a1a041788a490d920f4c1ea888b112e2a2c3f3816d009509ce4c08645131e1d944ca86a516061dec139897713020b4c27a8d01057a112445d897910120f34142893b054623e43e48c1085a726043f48988857b263c3b289950d4a1dec1398977130213d46808449117622e440487ef10d6194438c86e10dca1b8c142893b0ef61d944ca85af1606260415188f90f92146c60887b91ada0f1c4c3891d1bf22e341cd883f05e90a8e09986f514250a163528f0d1a0109ce4c0865116d107e6209860483b31dbc49a41d18766037a0dfc38901bd06762078453084505ce2938a9e82b716b43a441598a4e20ba0a7c1591326056a07ec30f0dda1b8c26284c9098e386c30186071d0210a421a847d178e197c12582e918e101b61798b9080bf08340d7402b8ec2001c06f805f00da03f44ef8a170056244c0b98913076a1d743af8a6f0b36053c527807f08522cec2108b87080601dc6d184c703e217ac4d68ce7013a05d41f5414f8b3614a473a8c29098a053c4c285eb1b45060e28d87f310a2217a0b9c3b50166299c3af8a6f0d4a285c3ae859b02e602741c0807f085210841488403149e031c6808ce7117626b43fe8b77004105ce50b83b50ebe166c3908e47085210846e682910806131c4f380e90502368a07ec761000e1dbc4e7853d0e69028e29e889e80db1d84003806d0ec2166c051405f8ec2166c003805f00da028e4ef8991076a026653e8f3f19d203e4736406d80da14f4554406d9e6622f202fc0070056017c12a8bb10ede07e202fc32300be02640ec405f86462aa43b587c90eb625444a088f504e6255a015c2a30ec203b42cd800713be285c3c58b0d18c6178402f8082800f1d84003819d0eba05cc3b783b5037e07e407687730b36075c0cb81610f1601b45968d2b0ebe037c5378a6712a6293c163820305e20414051809d070200ac45d88b7101a1fb43ea836d056e24fc14386790d3e0742051c3b50e4225b452a80a305a60c2a015c0ed03ae065c1b38b75078e11dc1d280fd0056060a0fcc323027e244a0dfc44b04aa06fc01081d98646072615e8912837f0ed42cd8d2b0f16075c0768005032e2a246a8815500b2020c24881bf09e21ba45574173876a1dbc0b98990833b166c0ce897b01f20eec232419d800e0b9c191819d11fe277c0fc89e300ae321a0cec9df0a821cd2003c007076a0eec245416f8eda25ea003c4810ede001c0b7417380fe2abc2cd8b87084203e45a984031cc63a042ff817315360c4c46b416f80fe2abc210859b1322373407c8b53098e2eac6748d2f15350246292891280cf13c41fb84f2800f1204215800700ce01fc557406788961dcc3b7875f0b361ccc0df8b871946398c2018e810bf217fc263809102e6235c0338d2b0f162f1c041808d054a1afc0b78a67013a06741158a6f149e0414311419d94de26b452785af155905be0e4831904ea0d3c63840678b36112c3b781bf1946398c5c384031d0205cc46b89bd02de0244263873301be1544033819d0106023405181d903c71c3413a41d98ebe0ff420640678b362e1c225876f037e100c74089bd0aa2328c28984c70bfe17e420d875f05ba1ccc3b981d90816019c142846103c610e453389530882244a230c6790e1a1c245338f170966254c17886d1003e222c0288a8b08c2245a0f1c1e315761442201c59b19462e1c5d584f10e6e005420b41bf8b36123c24b89cd09e61e2c1fb400789021dbc07280f7110212043af842b0b36037c003807f155e1dcc71a809d063a06fc5c38dcd0c6618b40ba8dd512a60fac2018241162d06fe2cd80b314de0274533807f08422e1c2f38e47063a12cc00a8679098e27dc6ea85a9037e0f1c3a785c90d4a38da003c0f701da031c191875f070202cc537891309aa299c03f85e709662abc33c854b12a6001c4d683cd19ca2a0452782410a65152e10182f118420c92299c7090c7a1eac243869f11161b1a26ac62b089602cc53386330c5a254c120820d118d12de01089ac89031204245c97b0eda277a240c59b01f21196232890114f9119679f807f0bfe2aba215c75d0855116e25b86d08857321c4ef43f7898a1542153c729063a) (ReplayFast.packedGroup 6 0xeb4207842311421cc42b785790132290a211cac7090e2cdc3848a4e881f24cc2f1862b152a037c36189fd0cf219f43428b8516be2d3c3c98ec100623c1441b871f197a18d20d1c3cd0b020adc50e867d0d0a1e4c23688370e9622ec45c8809101a18d43d483ed1b8a068c3c842b787120f3439888a1115a0b5c3f68071056d10361cb82bb1e0a2c4210fc9df14da1dcc536812f028a29bc4ef825d04b608d41158a670c66241c50b840d1486103c21684230b5e3bd45b283af16b20fcc674821f12260cd408887b9018e2072211ca6d08431d744ef440f846a096c0a2812f0456299c3198907081a29b44ef875d14da18ac2f186010d2e18145218ed3043f29b453789df075e0fcc78289130576087a206ca670c66285c536807f08fe178c53789df0c56134c0d584c714522d0421489db09e22d8406f802b018e244c0c18933119e06fa097c62b046a08ac206840b14ce04bc3198a6d142e3734687440b8bc63aac5c6840e825f102c0a28a6f081a096c11a822b14ce18cc4838a1714c2343c75084290bc618ac5a0872f09a6277c19c8213044e3c145f08f5919d230ac27889cd161a3e042d289130cda0eb4673812e881b290c37a89df14da25245368dcd0c5608d403f840b028a29bc4ef825b045618cc4838a1717862d941d783f31eca1d1448985a119ca339c1e38d210139102e2058a4313be1bd40da412f825e0272205c62b046a08ac12a840b14ce1034755840f96be3a0462d86b30e122f1c311440d8a6e169a205c633142e230c687840393220ff66e68e2e87ef089c67443b3948218cc50642118422037a0a2c1450eca321411a862b02d618cc4e783b30a7a37da1d9c7030e310e4600a800b002610520a2c2350c561c0c11585e30c421ae44868a6713be18cc50b814512260e441d98e4c87e70ebc1eccdc7162a3b0c1e4cf05066d0ece315872f0dea11cc2f18a43161a343c5a084c70d3a26c41088c0a872308d431587030456178c31089df121a299c3198a17028a244c3b486b90c4a095c12d8077084e2f0c53683b30792290c6878c631d0e124c499899110e216041c887f68793285c5e18bf28767285c5e18a6d1226285c37a8b0c828b277c3b4822b046a24345338633120e18ac38185e30c4a10e40a28a78837f3d9c4c84145845608d44868a670c66241c28d89df0766044450b89fd0c561c0c2f186210d3e1d1c12e825904b608b4118803710b6214c42b879d1b422a443ea8147028a221c3d383d91b1e290c3af8d0f168229b433c86f70d9a26442ea8223037e1cc21d9c22b046a24345338633120e044450b89fd0c561c0c2f186210d3e189421c825d04b2096c1168231006e1da428d879f0f76222c6678147028a221c3d38d8f1486343c33c86cd0ba613fc6cb885a874b3b0472c43998ece277a1c0c11101ae145c4f64095812a037a1abca9501bd0d4e5298acf14350a0e37f89d6817b309c49f404189ea112405e89af0ef21dec3b28e4914e204142d78a1900c624543e4811104ee146c55c8a450f7614f46bb8b6308521b8c0218e07008109de2d786a50f722a9455340638cba152460a8063084e11a426181dd1826271451e421f99ce02720c9c53d0cba3054031842508d2130c0ee8c1301c228f205ec309017a196432e8a6914321dec3b281051c5502f672480bd06121c043bd8765032502f605e8309126a001448a8701021a0c3c5b487650ef639242898a71039616bc0828a190f9235d452280d31a9a041c5ff8401158502f638080bd043e1d943bd8e4914e2041450c865d1aea2d9c72a810c843f194c1d6810d017a1c043bd87651c92064e5388105143235d462740bd89ea191c05e84070d1a300c13b821e817b091c3238701000a13d405e876515c21de42f4810d0d76313a05ec0050e02191c123868d06a623b41418357080a2c3c05e809f0325086610c80de86171a0456e8888812b088c18c816b13c21ddc47f86c315261bec04a809d061625041c0892301f238821c0cd77139e05ac1c58e290cf2360c271850e812b0c441cf8c3313ea1c9c685829511c20252185c31902d61b0c549877711fe2784111856f07020c2c2ad858d12460e2c0e583990cf238a44e7853d069a134432880e71682179c23d43998eee23fc0b588170732273c2238af51a4610ec4eb430b86320e04618881707320c2c6708ced0b4a0fc4593439989a2039c660430b93321bec3bb88ff139e111c63e89d70a560034748830a8703131c6188be286fb1ddc47f43198756325c3bd831904462b4426983371e7e0df218cc3ab192e168c4608c9b06310df607d84e507e50c66238847b0b3d0b760868990845f0f341b44129845e31ea086ce4112f61dec3618273089638fc4ca810d11f204a476e86ff0a6a360c08688f91c7e2654139844b0d8604a476e8535088e1bfc62b897b1276379c4c38d23098a36ec56c85a9050a20f44bb810718ee171c43682351176159440482811e3904a6581810d11f231542a08e08821b267408682dd12ed043609489891c7e265402b811119ce043404e42dd9c7e265409482730896153c5e3897b18aa1c5c1c081df89b61c5c37e85e3086a00f430f8c3b0ce227ba094c2730a4a04cc71f89950966112c37f852b098a0b740948979063225dc62a84470d4a348c56c85a9037a2c042e3856f0aca077c13a8dd88633))) (q (q (ReplayFast.packedGroup 6 0x83e378820f0665138626386f11a16138410782be89d7083c70743f98a720edc1fc859501f213fc37884c909e6383c19a43f98b2a03e429c84ec81bf37ac3bd89d501be0aa629c8c5481bf14e43bd837d0dd2360c4a080df0cda09c415981ab0aca157c22389cf1a4613ac4eb85f918fa2da44cc4271891e124c27540df8c5e1a941be86e70446181c78885e10836378422389cf013a2ce402880e710ee09c466f80df133109c6028862f0d4a1b9c67580df87f208ac06f89d71a4616a46c58c7681bf147413840af815e037a04cc2a901310c6618c80de8337066c06f40078552001a015c2a9005506660cc80de8beb1e9406f45f385521baa2f7c69b01bd17a642e80de8bc33abc06f45d59496037a2e9cb2501bd174664080de8b8b27d406f45bf8552260a114c2a9045116ee48780de8b6b325c06f45b3993e037a2d3cb5901bd168e51c80de8b430aa47c0450f8a1e037a2cfc8df01bd164e15487f886130c2406f41b38366037a2c7cf8501bd162653d80de8af336fc06f456d909a037a2adcc0701bd0e9e1d380de8aaf3ac406f454f9c4a037a2a5ca5b01bd14ce5fe80de89ff352c06f44fd98da037a1f5c2a907d50fc61f880de85770aa415d44e59ab6037a26dcb8101bd135667b80de89a32f7c06f44a3855220b224fc9fb01bd0be617c80de892f2d7406f42938526037a042c2a901090a6614c80de852f0a5c06f449585521a72245c68b01bd0a5614a80de877b0ef406f42ff85fe037a041c2a901050a8615482a0854b0aa415242c5858a037a240c69901bd0b0e16180de85930b2406f44778d2e037a1cfc39f01bd083e10780de8443088406f4225844a037a10ac21501bd0c0618080de876f0edc06f43ab8756037a232ca410dea29a2230c3ad1cde230478a8c1688ab1004637445387ba33ea17ac88711460bd41a24237878e08dc55b43b1843a2ce2184c5ed0f8d086e00b8a66815f0ec4251401793ba114c7088017013a28c4588839715a2086a00bce1108aa26ac0578931002e28c2057c005122210cc52687011aee285428e80af061210ec7248dfb0ef6160442581cb16a1115622a8e1888b70f2c343877c88ab38442198a4d015e0f340a886bd1c921bdc4c78455182237a43e48f7c88ab0f342198803116a29345ba877a802f0eb464888ef10aa005a229cd1714cd113604981d303a906a629684c51a762a744648412834f06a40d344418caa1ec2215c41309dd109e1cb82ef917e2c546e38423086a104a043c2f105de021a0aec15d016a057a212c6ed136e2a5a15fc2bf01bd108e0798c1d1c3613ba207c8bf162a371c07989a111ad0fee1898de48773110c3c743a190d6282a170cf6b05c10e061dc80de86a73274489434193b6037a139c2f308b5097633c86810c0e088e11180de84b7089c31d8bca847f14dc539423d96aa037a119ca6501bd08c665580de82e71c340b941af898a13245f08bc7197606ba10fc69301bd079e36f86e50dc21bf471b8a4e828b1b4416686c6825f1a945468ac70e92035631786a5096612e42d785b30465032e22a8dad089902de1d78037962a371c78a823d066d00a612d862b046a051401b86fd025e087c13983fb021a1de438c8029046202dc51783b2816f04bc10f803707f6043411a877900521bf4315871904b605141398231070218cc06380d304f608ac1a983cd01960354289877b0ede097419c82550bc62c1411f84870d3e1eec43180b7199e22ec4048341020e079c4518aef173e28621c0c0d31262127c4608f148463031c3bd823101a609ec6738371926e0eb458e427b813a0e8472c4231948e33fc04e89bb1cb100a611a80370dfa18ac10f87190a261dec3bc8273025e051412e825b045600a41d98531070228ec1b888ba805300dc10f876f028a362411a80370dfa18ac10f8719081e112c289877b025e097412d823104f604442d7870b1a9a27b40e7802884f708d401b86fd0c56087c38c840f0a621dbc13d440f806e345c3198ab0816f33443a5809d078e0e5c58881a5180e39641138415176e02dc1b943539bf618cc1a943fb84e6087c683803687031bf43158a470766178c5828a370d3e340451d4273843e08d401b814506721bf431582550ef21aec11f421f806e05ac0978235006e1bf40a2825d04b618ac115833904aa1b0c3198b05060610e44f189cf159e275c08886bb13aa0e0428b89ed04e613f406380d310b6248c3ce8809028e0fb40e189b307420c4452d8ecb1ee200440b88bb7092a0dcc04683fa825f00dc10f812f046a0514315833904aa1aec181440d922a096637b810c843f04bc01b862b046a0ce412a821f1222253c37e8be8843f087c0978235006e0514315822b04aa18cc12c877b0dfa0ce458283030d3e10347398718881b0ce418184391212240c3c681a31215096601b837d13aa095e37c810c843f04bc11a80370dfa051453589170c6616e450d412f806e1b0c097816a834716bc28a85d0825f1de401b4103879a0e241f6810306d500de31582350bc604bc239847f043e1cbc01b8a670c66285c0d182a90d3a2e3424441a38bc6277c31580df14c2088c302842d19d22f7a01bc9df006e1dc204cc39716ad00de361814514de087c097855508fe11cc11a85e313be27f412e825904ae096c3158231006e298454a80df081a02741c481a31266) (ReplayFast.packedGroup 6 0x119c054c0a90985075e0d988e513f2037c2d78519032612a20cac0f304b1064e31888cb0d561ab421d85190b5e214c42b8851154a1edc3e98863116a39c42eb8089095a21141bc87b5103e059c1eb82350c2104c60d9846104b102be02c80ed026202ba076c56f0c9603b42c081d881db03b40eb8d8102be13b458d80250dc62ba422f80690116029c04f8359032a25b45e740af815e0bf44508ac7120a077a06ace43129a315406a8c77116622dc54887d5026202bc6b7864b0852283a06acc550c5e1a9446e8131032602bc45088a9151a1f5406a86c68327160432585cf0b9a076420d8429171603b40eb8a0f111e057c41a8c94810718bc35288a111522a343ea80d50d9d01660d982fd0436016404181318d0200fc12c4083810602be398837f0dee25840864083894e06cc10d88a111522b1c3ea89051ade16142538005036611240c98a0e80b300142b785810c962a740ec80ed03ae36046d28a3d0e2a04c454480590376065405784910105192e2b7858109e6192607681d88c8b19fc6db423180fe08c230dc4290f0203842648d2c8b2b0e3401581d8835f185431e82470bc635cc66a8ba7035d12962ca81d886eb0bc43408bd886e312cc18542fd85fa26545f288f0863b1464252407985e2080c03c41db83b6076217eca6f063a245c17e8776863b26344f1837114de06cc535803f06ca1dbc5388681072638a450d86510dea35d452343018d020e4c71442fd8ef60dc4715803f05fa255c0d98a6b05e20d943408c4b11521f542dc8bd9143507660ec893282a708ac0a942a3854632fc14a831d1bc20dd418082c28c330c4c71e4423885214fc0798b49084517ee2648e1a8bdb2f8469645d5844e1ce21fcc4c51cf50d262f1807f029a32c441380bb1c3507661fc85ed069231542fb81b303b21cbc54985d503bf315431c86fd03661aec0ef83028bef06cc3b185430a7228ac6214349869217dc0d989310dee043401f868103b224641788ad70b5216bc49687e9088e1bd4691892a8bef17b449b42858a1a142426582850b8d17d644e8a870e31077e0ef836c8bdb1d9449143498ef6248a0ecc9230ef607641a485d58dea24aa1a4c9230ca61d942ea81b31b4e1aec2f4834911e635da2f4c6fd0bc6315401e834f102d175610e810d12461dbc37b89348b771a9431786c91f36222a0a4c5250f7e05222c4c9eb06ed130626086dc857f084415f450b81f61784377853289ff0c54073853289d7042c064814289c30f3404e43bf8c9618121c2c20303960e343fa4319870a0e2414bc03f021906ce361877902d503be37a895481bf086c4a840b58bda0a5c33b4095844611dc303403f807e037c05a899913aa0c3c04a8223065d02d601f80df016a268c18784d0816b1dbc06f8e050ede00fc1d585b5063203bc0d9830f0e0213942c482210dea224c05a87af13720002077c13306fa037c0d980ef1992134206fc0df06fa0efc06f803f07561dbc2da84e10baa2c5440d44e1807e387448443bf81be06cc01f80ef1212327470e42758ede0f0a06fc4e1077e037c110827509fe02541974275836600bc110800902661bbc302860708ee1bd413a40df836613841df8221005e04cc19c803f09d623ac37786e5181e181406f894b0e2e2834223800d14fd138618a84e109d700fc26889d489c30c5437a84d10bea27821fcc1d912450f0e0b5877908c90efe09981b3007e03fc1db85b51632375c3ba41b3836608f61d58cf4836700fc4ea8095036608f41108afd10ed08f601f89d5012a0cda06fc651179502561c08e00807f037c01f837f07020eac1db89e102d60df44918095047a273c714867904460ccc4d08d60847b08f437d893c812b00fc1d583c3139e14f401f83ab0786273c07d832d0702037c04a83be878700fc1d580fb01ce21dc1968329076e248c1be816b070227841bf823d0df6037c71486790bce16ec1b783f909c100fe01f823d01be1d6c04a403f807e0aa456884eb066d0aa648082a909e100fe11e803f0eca0f0a1dfc5bb14e50e7e5f88d031b9500fe07380fb047a0c4c01f423d8a160e7c1c0823d077e03ec11083368a171dbc1cfc2230a160c441cf832e8bbf072c55a8d030f9d142e26980df013a177c28583ab063213fc79f8ad112c20cdc2f486f101f622440e58dd110b2224c66485130a5616041e68d950b5e2182285c50b01bd177e06f831309fe142e57b816a89ff0eac19744e184463e0a154c1b305520cd21fcc725154506de0db84ec81bf1d8c06f42a984422f8213ac915087a1f8210ac36102221ffa107ccdf0139037e3bd80df013a0c441cf820f07862752107cc870ef6380206fc2150ef6321c4f082a913321bd4380830f0ef605ac4ea80df01ce03ec107827516690aa6643877b13c2278c10a816b06722df427f86f513aa0fe407380fb1f3a2bcc43b83130bce1fec45d806f055108563bd816b190e142c4f085df042a2b7c27045df84461dec4f1816b0a16177c4cc894119be1bf464389e109c30ccc37884e11bed142e28585df844633b2285c77b09ff026c1be44e199da14e427685df0ade1dec1fc8af309c2348c285810709fe1cc433c893d088e205a27fc77b11422a2c4f183ed133113863bd8ced13c60df44eb8999079a30444008803152222d4398806f0cf2205a107c6f109c2083c5f082210665)) (q (ReplayFast.packedGroup 6 0x343c0c186e90cda0bd4239849504460d6a17ac077139a00b439c835a83070d5c0a080990056060c53641bf884629820c1cb3b0bc6060c37984c91c3629820c1c5e314c2096c67440b983e2368c05c402b81320d5c0a084d30c5610a42f18b3b1a1e01fc65a84771b9a28a401584c717562d8437980b981720cac5b6409986ae050431581bf0131033e2c085af0a360d8408885df19ca35b406780c907aa218c4378a8b0f3a0bd204ccd0f0132230c0d584028133343c59d84291ae626b40f386e30dc2277c26982fd06b229b465a84771b9a28a40158bab16c20764063891306c233fc0c1809d119e026416e43599a1e19e459d84291ae626b40f386e30dca1cbc1ad84230446084c1b989131eb23aac1b08cff19ca13c404e83c70b420e5c41f41bf8dc20d5c4ef81410c5618bc5338b8d0d1e3aac53681bf08460d6a0dfc6e116822e3433c86e312260d644d886f7037d0d6617e81ab0a2614a452780e90b5e2984782894315a207641bf8ae686af050412a804106ae227473f4357828218ac6ba42db8b5e146c3c141df93ba18cc4e7414182820afc132825505b6077c17342db82820afc13282550c66077c4e7428389161782132ca170c66299a0a0c14106b60a0a131c127098a15a42b180c509ce3ada0a0c6c305ce1dc417e828303663bec3158141169e084c7ac8b5f086a2f846748f050bc60d5c47489fd142e1b0c173825506d202641ac809d0cfa1a141c4838f135a00a41e683b903ce16bc59b8cff155a22ec45c891304ca098c40682db03b21ea40a543b98de615a467c855f11c62f1c28284ec871f3d645f08ce91ae6209c65885690abe100447184ed1a9e046c2a8436983662d3c1098f591e0a2d7c21785e31d02102c3598369174a2f1c16a845519610b5616a84c1049d0da636f8d7303ea19da1accb5f086a2d3c1098be119d23c142f18099013a0e241b48a4f071e32b42b7855f0e62209c1ac88a0871f293c21a8ce909a6138c2a8840f118210040ec85810e6222845638b37135a35cc566436984aa1c2407c856911c614140938cf8828306cc77d85e30d860b9c17e82830c5619e410f8eab04d21b4c1c7860506d20ee41df81411c6e03e439583c5871202720a0c5e303662f1c527861f0c4635cc115814081f3131c50b87091c6e158c2af89c31226024402880f8877306cc530438f8cf217fc1bcca6106e7131c2f18227042602646748f59013a13c41c4856f0abe1cc437988271142079c1acc499135905060d98359135a0bf43b885af155a040207cc4ed13e6031c07c8107028207621b4c283086a33a4530435b8dee0b721acc9ad058e0d8416e898b12250afe12a86311e9a2852141c2831c4e18cc142caab142d0a0e36181b313a60b9a0a7c0f30a762ce208ec11d029d0a0638483b882bf10b420940558b1a0762012c02503ba2dac378883c804b03c402a815f16d6009460d42718b222eb2096c011025a0d6a134c1b30ee2277a12cca3b0222268a0a5c3691b8a0a240a54209939e08244f0425796ce0432107c4a313b908261ba89dc83af1d8c02041bb8366037a0d3c0f903b105764a980ef928205744a5876f01dd05760318ad11b8e3bdc6a9884880c725044a98063129605744a280b7034e1fa44a641a7841213d46a441a18eca0bf20aec953007e06cc06f83af12aa1a041d681d906fe1dec714815c832b131429489b0832710a40d582be80c7018c077415d91ea02de3b2804080c70ebc4a04059834e06846ac40418082134c0d982fd00b2152429a85471e6a018c05b815d14b21bd4098415d80b21dbc79a40b7816e1192031c2570081016602c8b3d008101663bd82fd0082016468b81b302ba043401f8da90b7219443f48701113a0b6c3b7806303b215ec37a86a514a226bc4aa85150b5e08d4178862f157e1f74431888b0bae1b24255867908d22d1402181fd04d1057637c804081ab01740ae8c1280b3010437a80590ede0e3c02cc9e10ef60bf40d98a6913c201042698a59088e2864099810514a21bfc2c2828512aa041c79689af00b204341ae8d1a80b308d4352862d007e0bc449f8abf1115010617e81b30266016406a8541008204341be89610ef60ebc534846f1a86315437f81319432041452840a990a22a9443188b51351010606a854100b204c43b780a9089603542a0804100b204c43bd81b305fa29a462a8105088e294437f84c51a462b6462b8beb024220f42e38565112626bc140835d041d02a606a854100b206cc098876f143210a42dc8651084a3c44371889d04e2118c23380a90ef5054611a8b5b0fba2a3455041318e6a2782076ca8906f60dcc0dd8d1881ab016471d404180b238ec02c83c50ede01644aa84a700b201042c28a5080b30bf40d980590a92150429a8547141a2904768810514b1016602c87771cd1016602c877a8107273c082828280b31cbc0d98a9300b2027437b84270219016617e80591c26236439781b315261bdc086803f0d0203544a582f118aa22fc56b83ad0106312c0ec40d5807e18fc0028b33075a268c35281d919a216045b98bf480b3016437f846f04b102be395828080b31cbc0d98a9300b203b417e813301aa02bc06f89f911ca054462a8449026207640eb84350852285428c843b0326212c0838195029d075e62a81b303ae28542dc84251e221944371827108c6) (ReplayFast.packedGroup 6 0xdf47008c87119615c44eb8cb3090a1eb2213c9cf06fa00fc0d9820f02d6266404d823505723e6c3ee43958bc618e437e81b30c4a187c62882e3077619a45c241e58a360e520c2c1850b4903fe0c280fe83b306140f24085830a0212040c185010106060c28180832f065c0ec43b7876e07621dec3bd03b103de07b81d881eb03d40ec440f8b3607621d4c3a903b10e6e1cd81d8876b0ed40ec43ad875a0762072c0e503b1038e07181d881d703ac0ec44038b3207621fec59d03b105d60ba81d882e305c40ec43ef8e8e172a1f4c74715250f963a3872c81d31d1c07443e38e8e171a1ebc7470b910f063a386c087771d1c35f42fd8eb20bf21dcc76905f90ece2e082fc87330f8c17e438f87d20bf21c6c6b505f90e263aa82fc86f70fbc17e43798ece0bf21b7c75305f90db63af82fc86d31c0c17e43678e4a0bf21acc72305f90bae38282fc859b1c9c17e404b86c2012a0a5c387029505b61b0816c82a30d740a84071870e01c2131c63105d5066e18d8262810f0b34043416385fe066a092c12502c500f6389803c805315ec014408381060d92151c21105450d261d7834880f30e3403c43578c7217a213ec6f104f9094e3278252801b1b94006434186c22052181c5211a610bd610d86da85cf1cac547409386c6024a12dc5e304b50b062f28cb4856f35cc6dc429d81f62682141c03f1d290a065f08cac83e31c740f842758bca0a0a132c3971a19097e0d98eaa84b301fc1a0424f8e1a31ba11dc03f0055005e0d980168137026c4ef41f5964e27320d8c5e3118606c20f8c68913fd07be212861a8247048c30a84f5178d07565f086f2835b23a40d988e4834b388c48941a393fa06cc4fc418f8b2e17ba0bbc0d9019a27420afcd110a5a3bc40ea41559d2e0cda014c0d30396063a004c00902aa0b740148a6704ca18bc21485e30e062cec0af84c70e4a1bcc05c8bab1c5d02e60f884d3181602e20afc15505ba00a41328a670c5e0ff46874155805200243158a6704ca18bc59d8d450bc61c0c12d8d0f1e0a088c5f08f5919d2273438d836f0929050623a8690825b0b0411d40d7835614dc21484bd0c9a3b9c5cc83910d221bb4138409f8b7a0bf2003c0d101ae001c0ec409381a2233a03dc4c70a76161c2764073852a0dea015c02b06b2277a015cec313be0eac2e88ce9066100a61cc80098056002401481b307661bd40048029155618cc7244041813e0552014c0090056290c132829d13bd0026015862b035a01045218009135a00a403980930df20b744ef89ad12260d8403d81411486244c4d681110a2e0d8412a812d03ea188c21c8d9a825b178c12d8ce906c204b20a0c5e304b633a448989ad1486050416f812d97e601fc09641418bc6096c6748913135a290c35f86710ce62fcc096c2fd075e1d747068ce518d2027203dc5e30896293c4838b9305c601ea049c0410056290c1ab804113be06b404981d9008201cc5338009135a00a40158a4313be23a44fe81ad0bc60bf41f9825b19d229b426886810b062fd417888a11516036c04e8e6104be0ada06dcb11072e2c5478240938bc6096c6748cfc80f71afc3348255049e2d3a039c04102ee277a004c1ad0082277c015862b01b6050404980731ae62d3c5af807b1c1e331c5d480090d7e11fc33881ee8127010406d862b035a00ac2f180931752220412d8b64812718ac0d685e31ae605041b380410056277c30e86690d7e0f945b78b6480130f94049808d00120bd4096414181b618ac0d6804100e6277c225802b05fa1b0c31a887d104a10fc5278a4302821a3c5f94141969e2d7c70786410ee21a7c0d140db808200ac4ef814101b612fa0a0c1ad0bc60c6c0208d7313be00ac37980bb02be01040a0415f8fc62d92039cd730bc6110c5c98cc700e622043f884cd176a1bcc2b186711b920a02039c5e31726110c216836d16be181436a8ebc808306b4315825503661bf402084430a621e341b68cc717da057a020c1ad0082150c62a404180e6275c02088ff005627540d685e305fa1bd44f0807f0eda043412d82591332026c0d2425993c21bf4671882710ee34a405d8cb107761d040f28bc8834b16bc6738d35013a26d41e04073835a010401582fd04ea1dec03981a5147624242d7851b0ede291412c8ddb007e2b540ec8c4b15ca35b212cc02b0082242451d851b05fa06cc12a89a30606096401483610872366442541a58082387c17e81ad0ef61bf402085e30c56148437c810d04b61dbc3f486f514a216bc0d289af19c6224c46081d90af6072c2ec818d831a218a0d2c5af06c2339c69a809d04f606943f04275805609d20d6c02b0c5e0b9c13a81ac86af1be416e429d8ee62fca0d6c62f14ce0b9c0bbc773028329b4015848881330a740bb407b8dde1f043f8402b85fa18ac0a0835713be0264015862f14ce06b416e807b05fa29840d6c4291732095421187731a8a244c5368f59032a112452781ad00ca2764278856f06d20dce6da81d886d3146c2d789fd0396033c6b68d95135a218c1e3830f1ca500ae0a0802b03560d5c1b48141005614dc31582551a1e0194743840286d30d5c01589df02821d740df8a6c86b73aac6874359875616d217ac64316d5060e4a181d880570d5c4ef802b14da0bf40a0818308522cec68785a30cf20de4755418386ae00ac53681411676)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc4f080011cd10046233846300c2130a000c011008e25041578047128200446c18047128200044ea87770866275c1be809b1332004459986e51bba2af44e7822b1b39011e1be803f02de27840b589cb119a011c1b286fd0e0205b44cc404786fa011c04189cf00a205ac317803f0366083c008816f0002275405681a70176266404d8235013e09b4613820881772da467685fb15d502b60238447139e05ac317803f0366083c0b789e10d020df4008800113aa0e4c7148deb12422b5c21d85a9153e275a04fc447139e00fc0d9820f02de27840b5868106fa00044ea8c7d0b76275c262809e8107000449e89d480fb147461e404798aa00460b7800113aa05ac0d985130a7a14ac2a08539139e2f1c4eb88ff008e1bf40088111133202b44a0863300a202ec16e803f0412083c44788950f8a20d4435813b083e13dc6ac4011808e00044ea80831282032c06088770022139c03e40c1808e00044ea8435018201f603e88ea819700044ea852b0a7a2f1c02386390dfa178c312861f0a72150447f89d7198e07dc0f689990136364c475860315a626cc21786690de6339c1b382b28183011c00089d50a8223fc29e89cf0a7205bc0b581b3086a23ac065822512f6082461385928023011c31c86fd00022754295853d178e178c30f862505c605bc0d980110992314418d86f30ce20eec1b38e810566090c0608480810700044ea852b0a7a2f1c02386390dfa178c312822b0c3e1a7c085816b0a72273c259816f0a8223fc04180ad0d8e266404d89c91115042e02386fd000227542a088ff0a5614f45e3853902de06cc0ef8941015a16dc4cc809b0456042c40183428217011c00089d50a5614f45e381b303be25040f989cf0bc618ac5d388770dfa16dc0b58539096605bc4f0854111fe144c43383e101ca39a44a08dff16fd03060d980c10485032e01f86fd0a5614f45e381b30c72178c4ec82430c3e030627886690b4102b60d98247056e0fa41c48626810705bc50889e0808f05ac00089d50a7214f44e784b30a8223fc29589d70a2618b421d8047015a0302023c04702d600044ea85390a7a273c259854111fe14ac4eb8513027a020c6b340c18a2600044ea853d139e14ac4eb80cb018220c2065c16b0a2600044ea85390a7a273c29589d70a8223fc21d810b0c5a13e4065410b821e071a023c4270002275429589d70a7a273c21d816b0c5a14e4259816f13c2150447f89cb119a0794087810b0272020c27c8ac5083e1df402389410f1207a46fe8e68810700044ea852b13ae14f44e7843b02d618b44188a8d01061a7c306408382d600044ea85390a7a273c259854111fe05bc4f08513106a219c1f0862d0a56275c21d8831151a1a844288c3f05ae04e4085810f084e0ce40828083139623341658845108201340e787cb10423d140b483db0b5205144d98cd306d50b2e41a886710662a442be86450bae334c2d48145859a0dec17e41398002275429589d70a7a273c21d816b0c5a14e425981390d4e20c441a8a8d111e184c16586ce827300044ea852b13ae14f44e7843b02d618b429c84b302de27842a088ff0a260c74562841f0836007409c8941028a222c44a8851151a21ac61f86a10a3e06720a2c4a105a605120f2c00113aa14ac4eb853d139e10ec0b5862d0a7212cc2a088ff0a26071c0f280ad815a20c4445831d083e12840a2841b12820b4e33c850e838f071c2d882d283cb00044ea85390a8223fc0b5853d139e18b429589d708761ef4065c1e5119a1e4441484270002275429c852b13ae05ac29e89cf020a10ec3168083096605bc4f08513139621e445588950d420c644d982cd062e0dec065867f0c8a1b1c1bf869f06ee0d2c17e40cb819616ac61a4319863219142d588450ae6358a213c00113aa14ac4eb853d139e05bc4f0854111fe266404d8c7d1b3a25041158abd1cd10e8e42881110b5e146c27d432f83960e7a0b7c16f08d600044ea816b06fa1cd403f853d0a5614e44e789d7178e041437e86390bc627643128ef9104e08ac4d98e0d133106f626283f90076269c0de832b937a0f8a0ecc50d01ff06f41f140bb8eda39e2000ccdb017600046598e00800303fc21380bb0eee134c0ec86f513c2000410e873f17b500063bb89e107461d0400040ff884e17dc62a40bb887e03fc3d6802d061e109c37e80ba81ff10fc21386fd01fe00b419580bb842621dc05d86f504f2278207fc43f084e1ddc26984370c8e23bc197842d062a0d1c07f4437887e109c2698639169e23ac247802f086e115422c8c5488ab178c31c86fd007e06cc1ca861f08d619a424a443f866e2bf47648330885b03d4071887685c332c417087ac884f3804235837d085a14840b586a5087e109c4eb85af0dea2784659857b0396265c2ec4427887e10b4213877709a61bfc2988d2712821bd44f08cb3074607643a08bc8887f1ddc21f8cb10f5a115424282e1861e1c0417044559caa10fe216816b06fa109c4cc82770fd2275a04fc365013e14ba213c4270dea393a213c37d087e026c4cc8427139e1ddc269816b0366194c10e8abd1abe08ac21684b307d232cc5a183031aaa398221fc42706fa273c291816b0366194c10e89f11caa031c21684b307d21cfc65986090af60c0c20d884e885b321c70044279282109c01f81b3041e05ac35289cf0c5a) (ReplayFast.packedGroup 6 0xe5c0318327001602342778bcf08fa17fc2fe89e9178e2e0c34f89ad01ba0284004868105e22ef2038c2dd003207a448980c901e6108c47489ad01b6285c4a9809d01960f3407c83ad0b0201c4625873114ce19e4342867d17f20a74782809f10c603fc52785190b5e2dd40e688bb101a052a07fc52d0239027e16b8ac706c901c62c0809d079a032c47488a111520b5c56387d500e208bc1b58cd1059e2bc46c88375051a05942368577013e1a1420e87b281f32c541e440c981e6178c31e8ba7043a127410581f880330064536403b86d2178c31b838d028203fc30f8e370de62f1c2648dd28033277c0fb82dd003203e41b4837914ce00ec1d58397013a0ee4178868106fe26b41b088e9001209542f184d3039616047148c4b0616285c45088ad097210a459d863b1a8a2a2c3f3832d19f231fc5e8884303fe06b421c8a4f0aba032422d403b86f2299c4d6836107720da400485e300760e4c34082f1189638a44548a170faa343c59d863b1a8a096c36483f717c21a7c37981f501fd00ee2c081cb04462cec50b839f018e00ea07cc019135a0d8400485e309a603e41bf83ab072e027408188c3142e061c2228a4f0a4e05647ac832d065203743fd8897115a22ec4448bf515e212ac2b785a908120a6a0acc8c3135a0bec2b780dd17ea05644504103935a002412a80cf149e079c0818a170c76351463f41038b02072c1e6836111d204cc2f180911b2a16b408184870c6e299c0bcc6811c51040e028858103960d843dd87cd0fba218c450810281f3006407c81790317371c7ac41799186285c02889ad06c2065c1c980dd05e2062c40c81fd066a0c44674809d086a061c0bc8c1e83171f7c3f28a91179a2fd42b7818b05f6293a0cbc3fb09fe14cc440850b1be2161c7b940f9935a0d8409985e309a6072c2c080cf149e065c0638f590632084c1898a17073e299c31b85b317f2280c30283930cf2139c07c419791d226b406781e7149e16040e583610012095409985e3032a285c028809100760e4c00f8a670c6e097c04e83cd090e36543dd87cd0fba218c45085ad020701144a3826b0a3e1cc433e89d0807704cc04883fb0bc616cc27f854b14ce220404e84b3086a0e2c12e8e2c803326b409985e3075a069c1fd815300320da41bc841714ce032c01d8a1700a20ee400fca1705e21a0400482d3012212cc0fe830b003e083c19a403b86d2069c2f18b3b04b60b2c1fb81d480330eb40a981a7135a0d8400c84a503b60bec0cb8a4f02c20444081809d062205c47834019935a054c004813309a6006434082f104ea032c04e8cff079a293c5de803b0d46285c169805109660244102830b003e15cc2be819c84eb054c17886c3034e0fec0048311066a07f478282d3099205c468781f51ebe12520a9c1a707f613fc299888104ea37c415483e88033069c1fd89ad06c2002412a81330bc6299c31b85b304be032c04e8cff149e079c01d8487142e1eec3ee886300a20244667826b003220444078803116639840a98cd080330f3453385b311d208bc1b5828d0512006440188b519a20a3c578401982c218dc4748e6107da08ac08381090816238c2aa847b00321e1a12fc6370bc605042d98311066a3c1415d840b06b601dc12f86b305a9105e18882cd066a17ec37941f78266178c16e89530c7a2e9c10e8ce916760ccc0fb88c6807700ec02a829087f30d7c1d187ba87d3015403b43db86d631cc59b4249935a02dc47d42218e1a0c3c58789a504922dba10ac22101ea0cd20dbc28101f606da051cbe10145061e1e6836100a21474088821518222004403880f179a0dac0c38146878b0eac01f85d30b6a3d6206ec77b01b907ce01f81f285fb039417e43b79a72270469d43898ee2037a1c3cc5d03b30764283437d82ea1622096ce61194e04b2153c39d1bde3454153437b96ea2bfc66e40a5875e029216fc2df07750d3e4a983ad11de0d3a1b3c75d0ef629b20f2cb9303ca28dc171c2e3077505561d6815d11de29b47608ae3062a055204dc09b14d90d961c38af1045e33442d682cf191906b652185130a363a9a04fc1ad03460274065809e869f3b0457e81548697144c2968ee3149d0cee15b8e4912910aa60d3840308620aa218cca43149e111429489a685fb03dc44042e5851629b2169c913142e0d8417242cb8dd20d9c1ac807711aa100c27842b7991629b2159c0b701050abe33388750d410a8607180f508f90a2e1b6808283bb068414540d5800a077406a428b86da29b2123c0eb1961083e20d856f120108264a98a6705ba234450b41f784823d620f9c3ab014907b6079853b06b2002c503418b822201f428e818a83d300fc11d8912837b0edc0de400b8b22002a0f2c66b0cd22e4a0efc99f04dd029e0538ec481931f9c3ce81ff198603241a841cf89ba10d40e3cc3b1d3906f6075833682f3149c527416f8ad206020b5c61f0cd200f20b4c17106ed05160b88196827b13a4732413b879a052a09cc30f188d002e2c3853b01e6002c00a8013082e10aa087c5e3104d042e04e8a4f1c1a069207fc3690dce0d9c1ac83910c3d032e1e28a6c8183004c0bc84ce817714a40de403b87f203fc01d40ad849a0a8204fc3cd05ae2b1c167822f0516334414687851105026e16e83af0675020e00089de80c3192445340478dfa18e41a782428003)) (q (ReplayFast.packedGroup 6 0x1fca045c00b015e022a056c677015a18a205ac0170bc636ec29684c51c6e20f432140af9ae601fc00b84c70b1617ac13c831b08f603c46f84099802e07bc04c4061881e018204cc0030016005c214853f0c762cec5e182c1042e16fa046c63d002e03243b9807f0bc61c2471b8043064208340464043802e03842968709008502366b4824107760b6413f404398ce113419540318bc618f45d3839d00fe005c5a587450c02162c27184131d02035418f8098802b005c2f1852d0e121314018883d015d000e00585e308ee17840018d730fe2005413c4041881e0ef4118400393be178c00584770bc2343c2b6807f002e04cc269877306da09643ae80a10ade162c04688e913fa26b45338953142e28a400482c70966010404e83cd19420dec527844503ce14b40ec8e37105e10e43f98831000607f430186070c2e106c27481f1016a114414988810086344405f815680070e0c3308325018e033406c84ef0836114402780031176306466888fd022e228c34f8785100207ac14381f0800720244068e61045e08b40014041801609642cb858b08ee01fc3ae81d106da178c2f08017054622045f080af01c2046424f801305f22adc2028299058a03b402040af802e178c296870915820762046c5e300fa0b7202bc7f10e75011e31e801703de178c30f86211ad22f1c122815e8063131c17380af107a11ea011c01703de048a00dcbf9045235aa00bc01b0002005c3b7801a802f006c01180010062005c20640318dfa18e40d985e30d761c640d083570c3e00f4046847f0cd2011c6d78031038d005e00d80010342006c00b80010dfa18e42f186bb02d61c6200bc01b0dfa18e42f188170176205c12180310c721bf401180010ef604342f180171696369c35d871900ae2f84707861f007a11fc3388e9d063e1bdc04e89af19ce294205dc6bb19f1008e37e86390366178c01140b98516002a045cdcd0115002e4fe800a802b131c5f083f1049608441848014803727f400d8d730672134c005807f06a606bc25b89df00f60d243b98a1705ba04fc53380a7000e16541018794814f1cbc23b8259036a02842b780d1065d028603f840f076a1d12045c07f035e043c26480fd1c363a1200cc31b098a022c0938bb50032031204fc43501ee019a045c47b00aa03940cd8066803727f400d407b8852343c59d8dcd098e2eac05c8278803701ec00d82e480fb11dc2f0808b0129006e00589df0eba002c4ef877314ce244c4d6809f00fe178c00d80a5075e00241b082f10142285c03e81fd07ee0b4c40c8e37185e1f941d08a4e80fb277c05280a1142e01442928361075e1dcc53380a7149e16bc673809d06220cd406381a700fa072c59140a780fe178c38484c51c6e18646748f59086a2e745d58dcc814310a4687863b1a8a37347ac8baa8037002c4ef8773122626b404f807f00f6134c2f181c905ba16540508a17000e013431e801b03fa3a9419287f30746293c0f38e37090e20aa026c2dd14ce244c03f84d312a60824004820305e2208c1da8c2f05a5006e003852513be1dcc53384b309a61654474807f0bc6095431e8b7917b62e9c20d8dcd0b16006c52783a30222339467387bb001e0f1c04e83a906f9006e26385e30e1238dc4f5809d079a121c64187f3106210e4192844f0036080402680a7045e0fd414488bb10121f62053c811101e200c4598ca50259028604f84d305ba16540e48913135a10a46878b3b017637340fe8a4f17560e8c06387f30649027e03d84770ada343c05082230392277c48981b512a6285c16e825900a2027c4a440a18bc611dc2f08d0f0ada01ec74286070116072416e89df122606d44a98a1714ce0964028809f8ade103c0e580d10291022e23b807f070213fc3a2841309d2125a03dc9fd0e5e002a038c64f043501a639886790c0d00ee1cd82ba801738bc2f1800b0366043431c86fd0047008c5b4830f13b21aec379861f011a0dba011c0010c721aec0d08357043a0e52005c9df14da002c16e8183061e13446b98023071e2dbc1aa824b00d200ec0798e7d02362cd423d847111ae06140f6403b861e00ec26881830726244c5338a170d0238a41dc4069861e00ec687825b17c2043c0fa83590929008e00582dd03060c3c01180f31cfa30245b58ced072e022c1098be1021e01c41f2818100d211f2038ce7d0ad611ec034c11b11c5008e18784d103060e4c1ff80231ae601c4489800914ce1a041788069149e338c7ac8ced03fa089c7828be1021e01ec4618a17178e014404685fd09e215bc2c3859117ea004c45686710fce3c640d8408d9ae6178c312861f049a19c41dd407b80ea38a44574069861e13446b985e3098a01a4109824b03f6047c1108b11011a0a92038c1831ae618dc48980710ee201d62f1858103960b6c4318ab480e318dc18784d11ae6178c2698445149e01a4109824b175207ec08f8b110d6e0a92034c183061e3d646588ced072e089c7828d4f024e238c1f3816e8047018c3d6806315a23bda00cc1b907c5002e536808305ba00642f184d300160da448980c906f2008c0a781ed0a76089c10982ef17c20c9c379402381e608f421180db142e254c07c800914ce032c25983ad0b020c2a005c2dd0032134c0f48913084603cc0648071029e14ec0f0807b004601d4113821305de0a0403480a717c2) (ReplayFast.packedGroup 6 0x33a47828a5d197e299c249818508fe15842af85a10de60eac1758a2d00e60272034c21d0a99016e3708b8c8093012405b80490ef600040248651036602341d687e90bea016c23281a1014621fc03489151c7609dc52840a380023954170406983420eb46e3807b0fd200fc034887f01de0004178868114920f3456b827b0b5e03d4430408d8002012408686510bea2d9c02dc651036610a429e8e7f16c6004402f805b08e611d420180a28093023404a8049011a2d942a28649094a21c2046c04917ce23a44fe809914da244c1a7887f011a02b453383b902da0002056c04904d102361a7809910fe0d8402b8771013a299c1dc8cdf000101a61d68068811738e40004049809202545f3404997e60122043c00106c208d403ac9c9114101a632a821d004a2bec5ff405981161bbc2f38215083101260248a4280ab0c441d6847f0e560232024c00108522f9c0c183ad034e31340ca8513007a13c42b7840300aa208c03b88e912260d3c4d68153149e1794330800906c208d4088804901960d0c4008805100e2a443cd87d30fde2a8442f84fb0b62021c13381fd00d1012600083ad034e00f40c183111eaa1ca419a80e91e0a0e640b4403d899209f2005c6e70dde1794795400380be0bf41b98429113213c42648ea48003002c000800b0ede002c000800b0dfa18e400185e30e3201d401e8075001618e437e80590e32144c2fb81b30006119401f8049015215ec37a89151432034c0e584b317e221944348a8309ae106c475821d02ba0bc431980c2815329145068301121101d600586390dfa1c640d085f70092178c6d487e900ea15ec37a891514a2072c0c68ab480eb002c3f48da90c721bf40d087190bee01240018a45121201d451d4049809201640548001001502a6005863916d2178c1d687ad1962371c03d8227054202a201ece730c3e00f423a866912b901260058059015a000400586fd0c72000c2f183ad1b8e357c03d821d044e0122056c00b00b20004005825b0dfa18e42f183ad1b8e1c6403d847d0153105401e407b862a038c19840598016000c12b400b801601ec02c834913bd02661d687ad1962038c782400b8016277c3ae8058812b0eb407580f8811b05d41f58b10808f2c546e38bc5008d022e18a80e30a65010e07181448063088c0de4025875a005a005c0590062016403f89ad0006290c2f189df0ee6299c03d83f3075e0094021891312a614841b082f10016285c2a984b30c6601445fb808b013a339c527870916423c1404686791b9a1b44265882f1115023603f87450c0e0ff420d813d08ae09f441788308117277c021808b1b9a05d42f9408b942e000c52189df07e6244c29083af0ee6299c7b4856f07fa022c5278cdd0f32217a045c31100fe178c3848b211afa3be413e88a50c0d002e4ef805900f600944a989ad07e6244c1b087730006290c31d800b149e16bc67f8ce51a6a02741e38e5102ea05c46e68f6480f7000c5b2406386e2299a02cc003097d015e141854a809f031c2a54049882a33e2023c337044e224a00bcbff160e371c18a83470825002e00b800a808711dc2d383af00fe1d142f18095091a04f467a4025875e18f469b8dc3160e087418a834708262de2011c0631b8e2c544248ef71889006e39584cb04c2074c09085c302f6070200bc5e30c76079200aced90591002e38485e30c76110c67c8bbe8007005c159800b084202e400580151ae601ec50b80230116000c03f80b5178e02bc6e6801b14ce12cc52785190bc6277c2d78043004a15bc0e78a2916020dec303869f078e1ac4056402591d227f4005807f002a02d45278d7300f6285c045802300062f1c0578dcd0036299c4ef80a1008e005c3a2840100ae03c40128df106aa041c1a540478a3202a2021c00b002a35cc03f80af1b9a005c18b83dd073a09e402b874509b2009200ac00b0086005421040438016005c1f989de80630db44ef40158172026450b800b05ba02cc53384b30006134c2ca89ad13fa23a403f85e313be011c6e680a10062254c004820306ba0bc400a8a4f0b5e016449f86d10d3e1a8c3418043013a0e743a2856f1452337433b886f10ca0a1c3fe87ed0fce0ad446781ff03121ed40bb40438b5e0d741e68b37155a0dec45d822d0aea02ea00ac0030016026416e80b314ce0bc41ae82030012285c4fe88e9002e14b42628015013a20bc65087dd0fd61fcc44581ff04de01e4467893f009e012406686a30276274452f8137102615d42ac40318016277c6e680a101320b740598a67142e27f447480030c7a2f6c5af8ea51d02010c3308a4f006216bc28c809d079a2cdc1bd88bb117215fc406886b039a052a023c00b01320b740598a6713be285c25989ad13fa23a4001807f0aaa162c0468a4f0b5e011c4a9800906ba0bc402c893f0da21a8c33c868301421d141ce809d166e2ab445d822d01771ff40bb88ce80b30bc41ae82030a3216bc4458897112a2a2c4288ac70fce21ac089805903be2d6a023c099178e11fc4ef800b05ba02cc05d86e50b6e0b8c02340bb8bc618f45d38099178e11fc00582dd0166000c2698595002e02ec120820d02560b7c0fd40bb949e11fc2398ef1110203041eb88b102c205f404e83cd07b50236005858b08fe277c4d68003002e14b400a8061114e023404e80c712a60f341ae88cf060e))) (q (q (ReplayFast.packedGroup 6 0x103c17e80010e1a1314223809f00ce235c2178c3b0032049c5da800b0ace0312003ca4300022f9c00382dd0012000c223899b0d863d343528a17135a254c08282c719be05445278445013a074412c852d070e28a4372829907be0f040f840098002000c03286a511d227f450b8a43135a18b408284b3001e293c2228061001202741e6808b150222ec45b86830cf620343ea813b05e61b3a004c01101c23bc47528009054e28a2004c39d0a5a01fc3a28b87001234ec182805d0bf22dc2008c001073a14b40018447114e113451e8a29070e025c37283de801f000403f8477008207440c782ff043206645ce82c301021c3c0b1400797ce000c0e4800705ba244c50b8a43135a254c0078385014e2522007ca430e5e000c02080b30099001e00081c917ce000c00382dd11d227f44898a17148626b429280d1039601943528105096618b422280110b2a003c5c586cf09421a0c33d82f3055a04dc4398324801f00044458897151a2b1c3ce860f0e960cf400740118002000c50b8105149e096417f82190ade28a45f883a70b1e218c04e84e3105d001e00081c917ce01fc3978003076a01944fe891305ba285c52189ad104618b425980410142027c2ca80070cf237345c5888b112e2a2c56387fd01160c9404e820713d605d402d40098a5a06a469d85e702fe3a0400d8096800700e43b780390eba000c01c83f300720db45b280010022299c3528009004218bc16e89fd11d2000c01c84290a7e00b400b803d149e02742d78d01117622e445b880d0fda1f5402282f100f21b24367867b0972052c1e883cf108a15d40b38558808b10a429f82171b9a10942f085570091002601c836d05ba26b45b28001000600e421484410a7e10940088953042e299c0048dcd0d4a181c0a882250422012201ec001000a01fc1ce8bb908a629546168d7f140a02ac0c840178c92103c279400380061d7401c40038072000c489836d000200f452180390ee6299c1d786a5002e14040a680991b8e089c78281cb0af601140568a4e808b00041288d4e802f000401c877314ce1a9401e8a430a4227f447489ad0096072c2bd80d3002e01544a9862f06c2017c17887bb0fba218c4458045028607fc6e08a770d92042433d89d080ab00e41d786551a6e2c1c1a38ce8802f000401c877314ce005c2ad8953145a0272025c0010ee6299c1d7872f02aa28b404e831100ae01546e68f691d520f7c1e081f1053e0a8413d403d80720ebc01e89ad03161f8a01ec00100720ebc01e81cb00d21dcc53380a505e2002439781dd13fa23a411a8a2d06c202740398a4f157e33943dd87dd07aa0f4c025851b09d501ce01c8291032a28a41538f5880d311dc03e84ff0a1625aa01ec429081e069c01e84f0800700e4001836c80cb1dcc10d400380062d9202fc0010c5e072c546812f0d5e04a42ee8d0306a1016e11b83768007000401c8011000600b453388e9149e244c16e80210b5e146c02d81cb00be2ad42ed856f025e09643f9809280bf202c000405b8002008402080a105e219e456b402d885201fc2628291032a1c34294858b0b2e0e1c00583910de6140c01686428007000400880030072016c53386a5149e244c16e89ad12a608d43178151157e01043dd835e80b700040088003085200e4148819514ce1a9402d862b1452244c16e89ad12a6140c5168151013a07442cf84da80b70a442cb858b0a520b041c8806480231dcc01c40038072396c3b9801104aa293c48982dd096e0fe400140119cb6195421482910a52162c2cb8391002100e602d877b14da01cc01c40499de217b201cc0390911005e11184e50756195400b84d48073016c1dc8001016a01a4224805b0a6e298402f80650c56035c0d58429009200e42b7859114ce1a940518681015d00e6000805b016a01a4224853714c2017c032862b085208fc6168871036e1bb4378819300ea097417886a512421b2401c84111116244c0b68a8d135a289430740b594c2017c4a940698002016c29b81ab085201242628291032a09c42b783b914c20d34073896b00d2057403a86a50c5e097405180af97ea0bc456d40a3846601da03ac0d714cd016e02d80b70002016c0248075056e24540e580a3148a15ec3f481a114a21a94056cd0115fe2ad2051c0a300b501d6000805b0ca206cc02486f7052e1fa42fa81a100ea11943528c4b11422b1c6808df28147194435d80759cfe14f42148651036600446bb8c591859016e536805b00e706fc244405b94da12240518be700e6012452780011226254c03a89ad078a0e4c187851b039600244fe88e900b60de45338c4b0d020bc445488ab0faa21ac53a8d6d0b6212ba02dc0010a36072c2c08ab50b5e218c4328d9510a22b1c54883c709f631dc398810714ce19e41aa864d00b501d600089fd019e044411a83610a36072c0048581089601d404e838b06862004402880715221f4c5e6886b0e622a8444383e114ea120c33186c5097501d6000823506c216041cb82cd07320de453380ad00ea2fd2056c4ff0b8a13f444040a397ce122402fc21d00be01a437086e70dde342c199407394da01245308073091210a42628291032a14a41a680e712d604e42af8185164e124c2ea8cbe811b156c04e40738912000453080490852131414881950a520d34073896b00d2244c4d689531eb2) (ReplayFast.packedGroup 6 0x23a40018a17026600241bc8a6709661a04625862d115222ac18587d500da004c52786f5001d004e0ae821d08ba1222006c009001a06844d6400d80120ee4004800d03b900466e3807b11261f84689400d8002004411a82550012001c001844703420de44898a170cbe299c1b08c7d149e004c521855317ee003400a82f1137e0dd200ac007075a000c11180591e51004e00080030012068450b837914ce12cc00882550cbe02444898007002a0eb400940158002000c50b8c7d149e131400482eb00a20d844fe8007088e0f84174886f020e1f9c28882630766088c2bc854f00ed004e4898003142e0144048872f000e054c0d380130196007a008c039000e0574132809d0716002400181a106f2244c5338a170dea38a4521868103e500260048011002e009400a89ae804b005c003876f07e5005600080070476009417886a5000629b450c804703ae0e5c49f809d002a222a012c133000e0c8c001815d0136075c2c2802c802f00247188011001200941b380010d4a001c00b80270ede000400383af046a1a94489804b06c22fdc521806905e226fc49f4027800218bc11a8a6d122a00fc1b0805105e202f4136402580120d9c0008009000e057400b8265013a0874008808b117622dc3e887d51ade19e40128dc31a6e126c37783150ede181c0178880804b00040088009000e057400b8d6f0cf21a9431684b30d9e08740018a6d122a347400d803f1b4e182409a82b11c7600a4012401780060a1200acac70115004619d80098002001c0048011002a005c0eb802b01b626b42708a48802f002470a80010022005431786a50012001c00b802703fa088c34082f10d92225c3f383410ef6244a013c00100220054003802703d228b404640278002001c52483cd0201005e00080070006279446980331205005600480dc802300040088009000e000c00a815d04ca1dec04e8a17135a23a44fe838b011618b445d88b3116e203454887d5045e1bd423c8a4303e61a04146827302750056004838880230024003877b069d00260008019002e18c400480110b0201041c983710032005c004808f016e095400380db013a00542448a4f000e000c26980f3088a14b422e883d01fe3c1200ac0010b5e2acc59b40118002001c004801706460eb448f803101d60cc419b8227136a0f3404a8a49036600da004c0010032005c31880110b020024259801507260c2a00ac001001200442c080170032001c01f81e9135a072c1b08a2d073e013c04e4009800200442c08017003200541c981a3011e069411a836100120d0415c8263055a021c3984009800214941b085810c621f743f28a8d158e2f34435808900122a8200ac0010022005c00c80070006111c01f8223075607a40d1808f14ce033c10f82bd149e0b0c16480150aa63b640068c790c0e14cc3768d56802b001c0f483610756088c01f800309fe142c262896b19d222043038533052a139c063809d165e20bc3dd400980021aac3568581039600d4004851f1b822112008c0010032005c318800700221a9400a837511162a34550887e802b1b0c003872f007e0fba008c001000e0eb400c80170e5e000c223808f046a00540d283611b3a009c0d9846500222932013cdc7074a00041b08235013a032c25883cd1002201419f880f0f3608bc15582b88027000400381a706c208d46ce8a4f098a01441d68311066a07f47828bbb007605c43ee87e511c62a2c5e68107028e0d140e183c7008625fc2018f550025005600383ad000600fc111805914ce054c10f82bd0029005e0008019004e00e42c0803d002e010611d8006807b00040038023093a087400180df00e2094c4b58605169a104c07983b106260efa013c001003200e42c08027007a005e5fa8681002d00f60008019004e04140038003088e00fc268823d0dca1bc401e85531aae293a01ec1f3000d009e0038039003206ec06f802702ba023c0d2800113fa23a40e580910b02001c0018447043a0994038830d0456027408583cd1b2a16a401e8de9020e14242a989d90a221b8437283be807b072c2c083cd1b2a0e4c40088071006203c43588b5045e0b3c26f83e0804f000400382230756087c15e85b509a208f416182c9062a1c3c013830d109100e60038003075a01ec6e38ef7066e069c07a82a11abe2124238847b0ca601da019c16d007e285a00cc0031561001e0038019034100b63b7801b800204c415b4019803202dc0034019800e00643bd4015802a181a00cc019000e341c08640198002000c223800700360074086876f0032001c08686f7056d008600085af10a21b5a00ec7011a4613142958da703b20e1c2b283b70be1006e0008003000e06cc223801105ea043437b876f0261006637b8130802f22a43ea8d6e80231bfc262852b070e355c2764007800e29840da400f800218b421d82af0a3212cc3eb87ef1ace0c7461f801d00a606743d087a30d060f2c007879705da0a24353823905a2222c365400f822a1a1a003c00706da2f9a003ced3000d002e000862d1066219444688b300021a940ad84b31ade00cc36784a10d0619ec179806f108a04dc0cf8d58801312d45314007948600045f380070006111c0048dbb142e293c0828948801300045f3807f000e0ce4001891305ba285c25b836304aa25240598105014e293c222820903c6)) (q (ReplayFast.packedGroup 4 0x285c18784d112260c046d8400b801602dc00780130015003e00580b70002001c004800b000a008c0018efb001a1604187872f088e0fbc3618a1711d227f41ec80db05ee100404e8f6d149e16bc21d88cb0dea00846b187510d5628cc43184ad096a03cc54c8ced038a3c14422860b023604945848555030100360048007075a091a005c001001e00340038009061e134400184470ede2aac72489151402006c352862d09661494005801d150638ec008843d0af615c4069830305e2135c434815d08361f5410e8a090c11004600383ad0021003e000800d0012000c2238017003a00640078f310349003e0078581000e002418784d10726072c0bc80151c85005e006800f0e5e001c004830f09a2000c1e186f50151003e003800903060eb46588dc70dea2dea006c0010006002419c84b71df6285c489800701320c3c268800f14da0ebc3b9800d14ce290c35282f10ae1003e00380090132244c0e58003142e16040078a4f002b2ad40108862801f1cbc1f7848900120ce425b8255000e026418784d10006003420484070802093c7828ced1eb203ec2f3822100d61b640588bfb0109003600380090f5a2b44782400980120ee400681330492002400781dc8027001c1f98a6c801f00240d08001001a001c06d809d012a1604397823b0196) (q (ReplayFast.packedGroup 2 0xd9a000c005077200143bd8001002200140038009061e134419c8003088e1dc425b8a67057e0bc4340892115ae1bd421d85a9148605cc52740058016077400581a10002001c004830f09a2003c00683930b02002c1bc8003000a008c15f80630023000c50b400f8016068400581dd0016001c00480990006) (ReplayFast.packedGroup 0 0x418001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h58 h60 h92 h114 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,Z4099,Z869,Z869⟩,(R u128 Z1636 128),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R Z295 u69 69),Z3805,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1020 u92 92),(R u101 (R Z1904 u69 69) 101),Z2768⟩,⟨⟨Z489,Z3947,Z489,Z489⟩,Z1222,Z2198,(R u121 Z3029 121)⟩,⟨⟨(R Z649 u69 69),Z4022,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1505,Z2345,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3612,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,Z4116,Z907,Z907⟩,Z1730,Z2642⟩,⟨⟨(R u71 Z362 71),Z3873,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1070 u69 69),(R u37 (R u7 Z1974 7) 37),Z2807⟩,⟨⟨Z526,Z3964,Z526,Z526⟩,Z1282,Z2236,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z714 7),Z4040,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1532,Z2377,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3665,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z4136,Z947,Z947⟩,Z1791,Z2679⟩,⟨⟨(R u65 Z428 65),Z3900,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1123,Z2059,Z2857⟩,⟨⟨Z568,(R Z3984 u32 32),Z568,Z568⟩,(R (R Z1364 u25 25) u59 59),Z2265,(R u128 Z3200 128)⟩,⟨⟨Z754,Z4060,Z754,Z754⟩,Z1548,Z2420,Z3436⟩⟩,⟨⟨⟨Z186,Z3756,Z186,Z186⟩,⟨Z986,(R Z4159 u60 60),Z986,Z986⟩,Z1861,Z2700⟩,⟨⟨Z470,Z3926,Z470,Z470⟩,(R u71 Z1172 71),Z2152,(R u121 Z2936 121)⟩,⟨⟨Z599,Z4004,Z599,Z599⟩,Z1402,(R u101 Z2311 101),(R u128 Z3295 128)⟩,⟨⟨Z803,(R Z4077 u32 32),Z803,Z803⟩,Z1582,Z2483,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z891,Z4103,Z891,Z891⟩,(R u128 Z1648 128),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u71 Z319 71),Z3825,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1025,(R u101 Z1933 101),(R u114 Z2784 114)⟩,⟨⟨Z496,Z3951,Z496,Z496⟩,Z1227,Z2218,(R u121 Z3039 121)⟩,⟨⟨Z657,Z4026,Z657,Z657⟩,Z1509,Z2358,Z3322⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z911,Z4123,Z911,Z911⟩,(R u114 Z1752 114),Z2646⟩,⟨⟨(R u71 Z367 71),Z3877,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1076,(R u101 (R u71 Z2000 71) 101),Z2815⟩,⟨⟨Z538,Z3970,Z538,Z538⟩,Z1320,Z2251,(R u121 Z3149 121)⟩,⟨⟨(R u7 Z725 7),Z4045,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1536,Z2382,Z3385⟩⟩,⟨⟨⟨Z157,Z3675,Z157,Z157⟩,⟨Z954,Z4140,Z954,Z954⟩,Z1817,Z2683⟩,⟨⟨Z441,Z3906,Z441,Z441⟩,Z1128,(R u121 Z2100 121),(R Z2881 u64 64)⟩,⟨⟨Z572,Z3989,Z572,Z572⟩,Z1378,Z2269,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z769,Z4064,Z769,Z769⟩,Z1564,Z2433,Z3446⟩⟩,⟨⟨⟨Z190,Z3761,Z190,Z190⟩,⟨Z993,Z4163,Z993,Z993⟩,Z1869,(R u101 Z2729 101)⟩,⟨⟨Z477,(R Z3933 u60 60),Z477,Z477⟩,Z1182,Z2161,(R u121 Z2940 121)⟩,⟨⟨(R Z621 u5 5),Z4009,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1469 u25 25) u61 61),(R u101 Z2320 101),(R u128 Z3300 128)⟩,⟨⟨Z811,Z4084,Z811,Z811⟩,Z1586,(R u121 Z2525 121),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z897 114),Z4107,(R u114 Z897 114),(R u114 Z897 114)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 Z328 71),Z3829,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1051,(R u101 Z1938 101),(R u114 Z2791 114)⟩,⟨⟨Z503,Z3956,Z503,Z503⟩,(R u121 Z1268 121),Z2222,(R u128 Z3083 128)⟩,⟨⟨Z685,(R Z4031 u60 60),Z685,Z685⟩,Z1519,Z2366,Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,(R Z4127 u60 60),Z922,Z922⟩,Z1756,Z2657⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,Z1092,Z2026,Z2830⟩,⟨⟨Z545,Z3976,Z545,Z545⟩,(R (R Z1337 u92 92) u122 122),Z2257,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4049,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1540,Z2389,Z3392⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,⟨Z966,Z4145,Z966,Z966⟩,Z1841,(R u114 Z2687 114)⟩,⟨⟨Z452,Z3914,Z452,Z452⟩,Z1151,Z2112,(R Z2885 u64 64)⟩,⟨⟨Z579,Z3995,Z579,Z579⟩,(R Z1388 u92 92),Z2274,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z787,(R Z4068 u32 32),Z787,Z787⟩,Z1569,Z2439,Z3458⟩⟩,⟨⟨⟨Z261,Z3784,Z261,Z261⟩,⟨Z997,Z4167,Z997,Z997⟩,(R u101 Z1890 101),(R u101 Z2740 101)⟩,⟨⟨Z481,Z3937,Z481,Z481⟩,Z1195,(R Z2168 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z631,(R Z4014 u60 60),Z631,Z631⟩,Z1489,Z2330,(R u128 Z3304 128)⟩,⟨⟨(R u65 Z845 65),Z4089,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1594,(R u114 Z2570 114),Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3599,Z35,Z35⟩,⟨(R u114 Z903 114),Z4112,(R u114 Z903 114),(R u114 Z903 114)⟩,(R u101 (R u65 Z1704 65) 101),Z2630⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,Z1058,Z1957,(R u114 Z2798 114)⟩,⟨⟨Z520,Z3960,Z520,Z520⟩,(R u121 Z1276 121),Z2228,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z702,(R Z4035 u32 32),Z702,Z702⟩,Z1528,Z2373,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3658,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z4131,Z935,Z935⟩,Z1765,(R u114 Z2675 114)⟩,⟨⟨(R u65 Z421 65),Z3885,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1109,Z2031,Z2843⟩,⟨⟨Z551,Z3980,Z551,Z551⟩,Z1341,Z2261,Z3192⟩,⟨⟨(R u71 Z746 71),Z4055,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1544,Z2409,Z3424⟩⟩,⟨⟨⟨Z181,Z3722,Z181,Z181⟩,⟨Z977,(R Z4150 u60 60),Z977,Z977⟩,Z1846,Z2691⟩,⟨⟨Z457,Z3921,Z457,Z457⟩,(R u71 Z1165 71),Z2144,(R u128 Z2899 128)⟩,⟨⟨(R Z595 u92 92),Z3999,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1392 u92 92),(R (R Z2299 u41 41) u61 61),Z3263⟩,⟨⟨Z798,(R Z4072 u32 32),Z798,Z798⟩,(R Z1577 u32 32),(R Z2458 u64 64),Z3500⟩⟩,⟨⟨⟨Z267,Z3791,Z267,Z267⟩,Z1003,(R u101 Z1896 101),Z2753⟩,⟨⟨Z485,Z3942,Z485,Z485⟩,Z1210,(R (R Z2191 u41 41) u59 59),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z638,Z4018,Z638,Z638⟩,Z1497,Z2341,(R u128 Z3308 128)⟩,⟨⟨(R u65 Z853 65),Z4095,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1603,(R u114 Z2579 114),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z4100,Z875,Z875⟩,(R u128 Z1641 128),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R Z296 u69 69),Z3820,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1021 u92 92),(R u37 Z1908 37),Z2769⟩,⟨⟨Z490,Z3948,Z490,Z490⟩,Z1223,Z2200,(R u121 Z3036 121)⟩,⟨⟨(R Z651 u69 69),Z4023,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1506,Z2348,Z3318⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u114 Z908 114),Z4117,(R u114 Z908 114),(R u114 Z908 114)⟩,(R Z1737 u50 50),Z2643⟩,⟨⟨(R u71 Z363 71),Z3874,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),Z2808⟩,⟨⟨Z529,(R Z3965 u32 32),Z529,Z529⟩,Z1288,Z2238,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z716 7),Z4041,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1533,Z2378,Z3353⟩⟩,⟨⟨⟨Z141,Z3666,Z141,Z141⟩,⟨Z948,(R Z4137 u60 60),Z948,Z948⟩,Z1799,Z2680⟩,⟨⟨(R u65 Z430 65),Z3902,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1124,Z2061,Z2859⟩,⟨⟨Z569,Z3986,Z569,Z569⟩,(R (R Z1365 u25 25) u59 59),Z2266,Z3204⟩,⟨⟨Z758,Z4061,Z758,Z758⟩,Z1550,Z2421,Z3437⟩⟩,⟨⟨⟨Z187,Z3758,Z187,Z187⟩,⟨Z988,Z4160,Z988,Z988⟩,Z1865,(R u37 Z2703 37)⟩,⟨⟨Z472,Z3930,Z472,Z472⟩,(R u71 Z1174 71),Z2154,(R u121 Z2937 121)⟩,⟨⟨Z602,Z4005,Z602,Z602⟩,Z1408,(R u101 Z2313 101),(R u128 Z3296 128)⟩,⟨⟨Z806,(R Z4078 u32 32),Z806,Z806⟩,Z1583,(R u121 (R u114 Z2516 114) 121),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z4104,Z892,Z892⟩,(R u128 Z1652 128),Z2594⟩,⟨⟨(R u71 Z320 71),Z3826,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1028,(R u101 Z1934 101),(R u114 Z2786 114)⟩,⟨⟨Z497,Z3952,Z497,Z497⟩,Z1231,Z2219,(R u121 Z3040 121)⟩,⟨⟨Z665,Z4027,Z665,Z665⟩,Z1510,Z2361,Z3324⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z4124,Z917,Z917⟩,Z1753,Z2647⟩,⟨⟨(R u71 Z368 71),Z3878,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1077,Z2011,Z2817⟩,⟨⟨Z540,Z3971,Z540,Z540⟩,Z1322,Z2252,(R u121 Z3150 121)⟩,⟨⟨Z728,Z4046,Z728,Z728⟩,Z1537,Z2383,Z3386⟩⟩,⟨⟨⟨Z158,Z3689,Z158,Z158⟩,⟨Z958,Z4142,Z958,Z958⟩,Z1818,(R u114 Z2684 114)⟩,⟨⟨Z444,Z3908,Z444,Z444⟩,(R u7 Z1135 7),(R u121 Z2102 121),Z2882⟩,⟨⟨Z574,Z3990,Z574,Z574⟩,Z1381,Z2270,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z771,(R Z4065 u32 32),Z771,Z771⟩,Z1565,Z2435,Z3449⟩⟩,⟨⟨⟨Z191,Z3762,Z191,Z191⟩,⟨Z994,Z4164,Z994,Z994⟩,Z1870,(R u101 Z2732 101)⟩,⟨⟨Z478,(R Z3934 u60 60),Z478,Z478⟩,Z1183,(R Z2164 u122 122),(R u121 Z2941 121)⟩,⟨⟨Z626,Z4010,Z626,Z626⟩,(R (R Z1470 u25 25) u61 61),(R u101 Z2322 101),(R u128 Z3301 128)⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4086,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1590,(R u121 Z2529 121),Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z899 114),Z4109,(R u114 Z899 114),(R u114 Z899 114)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z330 71),Z3830,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1053,(R u101 Z1939 101),(R u114 Z2792 114)⟩,⟨⟨Z509,(R Z3957 u60 60),Z509,Z509⟩,(R u121 Z1270 121),Z2223,(R u128 Z3084 128)⟩,⟨⟨Z699,Z4032,Z699,Z699⟩,Z1520,Z2367,Z3330⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3653,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z4128,Z924,Z924⟩,(R u114 Z1757 114),Z2666⟩,⟨⟨(R u1 Z392 1),Z3882,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1095,Z2028,Z2833⟩,⟨⟨Z546,(R Z3977 u60 60),Z546,Z546⟩,(R (R Z1338 u92 92) u122 122),Z2258,(R u128 Z3186 128)⟩,⟨⟨(R u71 Z740 71),(R Z4050 u32 32),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1541,Z2392,Z3393⟩⟩,⟨⟨⟨Z162,Z3718,Z162,Z162⟩,⟨Z969,Z4146,Z969,Z969⟩,Z1842,(R u114 Z2688 114)⟩,⟨⟨Z453,Z3915,Z453,Z453⟩,(R u71 Z1158 71),Z2117,(R u128 Z2887 128)⟩,⟨⟨Z581,(R Z3996 u60 60),Z581,Z581⟩,(R Z1389 u92 92),Z2275,(R u128 Z3239 128)⟩,⟨⟨Z790,(R Z4069 u32 32),Z790,Z790⟩,Z1571,Z2444,Z3463⟩⟩,⟨⟨⟨Z263,Z3786,Z263,Z263⟩,Z999,(R u101 Z1891 101),(R u101 Z2742 101)⟩,⟨⟨Z482,Z3938,Z482,Z482⟩,Z1198,(R Z2169 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z632,Z4015,Z632,Z632⟩,Z1494,Z2332,(R u128 Z3305 128)⟩,⟨⟨(R u65 Z847 65),Z4090,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1595,(R u114 Z2573 114),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3601,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z904,Z4113,Z904,Z904⟩,Z1712,Z2632⟩,⟨⟨(R u7 Z341 7),Z3861,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1060,(R u37 (R u7 Z1962 7) 37),Z2799⟩,⟨⟨Z522,Z3961,Z522,Z522⟩,(R u121 Z1277 121),Z2230,(R u121 Z3132 121)⟩,⟨⟨Z703,Z4037,Z703,Z703⟩,Z1529,Z2374,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3660,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,Z4132,Z940,Z940⟩,Z1773,(R u114 Z2676 114)⟩,⟨⟨(R u65 Z422 65),Z3886,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1111,Z2034,Z2845⟩,⟨⟨Z552,Z3981,Z552,Z552⟩,Z1347,Z2262,Z3193⟩,⟨⟨(R u71 Z748 71),Z4056,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1545,Z2412,Z3432⟩⟩,⟨⟨⟨Z183,Z3724,Z183,Z183⟩,⟨Z979,Z4151,Z979,Z979⟩,Z1852,Z2692⟩,⟨⟨Z458,Z3922,Z458,Z458⟩,(R u71 Z1167 71),Z2145,(R u128 Z2902 128)⟩,⟨⟨(R Z596 u92 92),Z4000,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1393,(R u101 Z2304 101),(R u128 Z3291 128)⟩,⟨⟨Z800,(R Z4074 u32 32),Z800,Z800⟩,(R Z1578 u32 32),(R Z2460 u64 64),Z3501⟩⟩,⟨⟨⟨Z287,Z3792,Z287,Z287⟩,Z1012,(R u101 Z1898 101),Z2757⟩,⟨⟨Z486,Z3943,Z486,Z486⟩,Z1213,(R (R Z2193 u41 41) u59 59),(R u121 Z3026 121)⟩,⟨⟨Z641,(R Z4019 u32 32),Z641,Z641⟩,Z1498,Z2342,(R u128 Z3309 128)⟩,⟨⟨Z859,Z4096,Z859,Z859⟩,Z1604,(R u114 Z2580 114),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z876,Z4101,Z876,Z876⟩,(R u128 Z1642 128),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R Z298 u69 69),Z3823,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1022 u92 92),Z1931,Z2773⟩,⟨⟨Z492,Z3949,Z492,Z492⟩,Z1225,Z2205,(R u121 Z3037 121)⟩,⟨⟨Z652,Z4024,Z652,Z652⟩,Z1507,Z2349,Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u114 Z909 114),Z4118,(R u114 Z909 114),(R u114 Z909 114)⟩,Z1749,Z2644⟩,⟨⟨(R u71 Z365 71),Z3875,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1073 u69 69),(R u101 (R u71 Z1997 71) 101),Z2811⟩,⟨⟨Z531,Z3967,Z531,Z531⟩,(R Z1309 u25 25),Z2241,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z720 7),Z4042,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1534,Z2379,Z3382⟩⟩,⟨⟨⟨Z155,Z3670,Z155,Z155⟩,⟨Z950,Z4138,Z950,Z950⟩,Z1813,Z2681⟩,⟨⟨Z436,Z3903,Z436,Z436⟩,Z1126,(R u121 Z2093 121),Z2862⟩,⟨⟨Z570,Z3987,Z570,Z570⟩,(R Z1366 u59 59),Z2267,(R Z3209 u122 122)⟩,⟨⟨Z762,(R Z4062 u60 60),Z762,Z762⟩,Z1552,Z2430,Z3439⟩⟩,⟨⟨⟨Z188,Z3759,Z188,Z188⟩,⟨Z990,Z4161,Z990,Z990⟩,Z1867,(R u37 Z2716 37)⟩,⟨⟨Z473,Z3931,Z473,Z473⟩,(R u71 Z1175 71),Z2156,(R u121 Z2938 121)⟩,⟨⟨Z605,Z4007,Z605,Z605⟩,(R (R Z1416 u32 32) u60 60),(R u101 Z2316 101),(R u128 Z3297 128)⟩,⟨⟨Z807,Z4079,Z807,Z807⟩,Z1584,(R u121 (R u114 Z2519 114) 121),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z894 114),Z4105,(R u114 Z894 114),(R u114 Z894 114)⟩,(R Z1653 u92 92),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z321 71),Z3827,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1032,(R u101 Z1936 101),Z2788⟩,⟨⟨Z499,Z3953,Z499,Z499⟩,Z1232,Z2220,(R u121 Z3041 121)⟩,⟨⟨Z675,Z4029,Z675,Z675⟩,Z1517,Z2362,Z3325⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z919,Z4125,Z919,Z919⟩,(R u114 Z1754 114),Z2653⟩,⟨⟨(R u71 Z369 71),Z3879,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1089,Z2022,Z2824⟩,⟨⟨Z541,Z3972,Z541,Z541⟩,Z1331,Z2253,Z3155⟩,⟨⟨(R u71 Z733 71),(R Z4047 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1538,Z2385,Z3388⟩⟩,⟨⟨⟨Z159,Z3707,Z159,Z159⟩,⟨Z961,Z4143,Z961,Z961⟩,Z1839,(R u114 Z2685 114)⟩,⟨⟨Z446,(R Z3909 u32 32),Z446,Z446⟩,(R u7 Z1139 7),(R u121 Z2106 121),(R Z2883 u64 64)⟩,⟨⟨Z576,Z3991,Z576,Z576⟩,Z1384,Z2271,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z773,(R Z4066 u32 32),Z773,Z773⟩,Z1566,Z2436,Z3451⟩⟩,⟨⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z995,(R Z4165 u60 60),Z995,Z995⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2734 101)⟩,⟨⟨Z479,Z3935,Z479,Z479⟩,Z1186,(R Z2166 u122 122),(R u121 Z2942 121)⟩,⟨⟨Z628,Z4012,Z628,Z628⟩,(R (R Z1472 u25 25) u61 61),Z2325,(R u128 Z3302 128)⟩,⟨⟨(R u65 Z840 65),Z4087,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1591,(R u121 Z2532 121),Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z901,Z4110,Z901,Z901⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 Z332 71),Z3831,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1054,(R u101 Z1940 101),(R u114 Z2796 114)⟩,⟨⟨Z512,Z3958,Z512,Z512⟩,(R u121 Z1271 121),Z2224,Z3086⟩,⟨⟨Z700,Z4033,Z700,Z700⟩,(R Z1526 u32 32),Z2368,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3654,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z4129,Z926,Z926⟩,(R u114 Z1758 114),(R (R Z2668 u50 50) u60 60)⟩,⟨⟨(R u65 Z415 65),Z3883,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1097,Z2029,Z2837⟩,⟨⟨Z547,Z3978,Z547,Z547⟩,(R Z1339 u122 122),Z2259,(R u128 Z3187 128)⟩,⟨⟨(R u71 Z742 71),Z4052,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1542,Z2394,Z3395⟩⟩,⟨⟨⟨Z178,Z3719,Z178,Z178⟩,⟨Z970,Z4148,Z970,Z970⟩,Z1843,(R u114 Z2689 114)⟩,⟨⟨Z455,Z3916,Z455,Z455⟩,(R u71 Z1161 71),Z2135,Z2888⟩,⟨⟨(R Z593 u92 92),Z3997,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1390 u92 92),Z2276,(R u128 Z3246 128)⟩,⟨⟨Z795,(R Z4070 u32 32),Z795,Z795⟩,Z1572,Z2450,Z3467⟩⟩,⟨⟨⟨Z264,Z3787,Z264,Z264⟩,Z1000,(R u101 Z1892 101),(R u101 Z2746 101)⟩,⟨⟨Z483,Z3940,Z483,Z483⟩,Z1201,Z2170,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z635,Z4016,Z635,Z635⟩,Z1495,Z2333,(R u128 Z3306 128)⟩,⟨⟨(R u65 Z849 65),Z4093,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1597,(R u114 Z2574 114),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3602,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z905 114),Z4114,(R u114 Z905 114),(R u114 Z905 114)⟩,Z1725,Z2639⟩,⟨⟨Z360,Z3866,Z360,Z360⟩,Z1064,(R u37 (R u7 Z1971 7) 37),Z2803⟩,⟨⟨Z523,Z3962,Z523,Z523⟩,(R u121 Z1279 121),Z2232,(R u121 Z3136 121)⟩,⟨⟨Z704,Z4038,Z704,Z704⟩,Z1530,Z2375,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3661,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z944,Z4133,Z944,Z944⟩,Z1787,(R u114 Z2677 114)⟩,⟨⟨(R u65 Z424 65),Z3896,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1117,Z2054,Z2853⟩,⟨⟨Z554,Z3982,Z554,Z554⟩,Z1358,Z2263,(R u128 Z3198 128)⟩,⟨⟨(R u71 Z749 71),Z4057,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1546,Z2414,Z3433⟩⟩,⟨⟨⟨Z184,Z3735,Z184,Z184⟩,⟨Z980,Z4152,Z980,Z980⟩,Z1853,Z2693⟩,⟨⟨Z467,Z3923,Z467,Z467⟩,(R u71 Z1169 71),Z2148,Z2908⟩,⟨⟨(R Z597 u92 92),Z4001,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1396,(R u101 Z2307 101),(R u128 Z3292 128)⟩,⟨⟨Z801,(R Z4075 u32 32),Z801,Z801⟩,Z1580,(R Z2461 u64 64),Z3508⟩⟩,⟨⟨⟨Z288,Z3793,Z288,Z288⟩,(R Z1017 u92 92),(R u101 Z1899 101),Z2762⟩,⟨⟨Z487,Z3944,Z487,Z487⟩,Z1215,(R (R Z2194 u41 41) u59 59),(R u121 Z3027 121)⟩,⟨⟨Z644,Z4020,Z644,Z644⟩,Z1499,Z2343,(R u128 Z3310 128)⟩,⟨⟨Z864,(R Z4097 u60 60),Z864,Z864⟩,Z1605,(R u114 Z2583 114),Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z881,Z4102,Z881,Z881⟩,(R u128 Z1647 128),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3824,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1023,(R u101 Z1932 101),(R u114 Z2780 114)⟩,⟨⟨Z493,Z3950,Z493,Z493⟩,Z1226,Z2217,(R u121 Z3038 121)⟩,⟨⟨Z653,Z4025,Z653,Z653⟩,Z1508,Z2356,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 Z910 114),Z4119,(R u114 Z910 114),(R u114 Z910 114)⟩,(R u114 Z1750 114),Z2645⟩,⟨⟨(R u71 Z366 71),Z3876,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1074 u69 69),(R u101 (R u71 Z1999 71) 101),Z2813⟩,⟨⟨Z535,Z3968,Z535,Z535⟩,Z1319,Z2250,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z723 7),Z4043,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1535,Z2381,Z3384⟩⟩,⟨⟨⟨Z156,Z3674,Z156,Z156⟩,⟨Z952,Z4139,Z952,Z952⟩,Z1814,Z2682⟩,⟨⟨Z440,Z3904,Z440,Z440⟩,Z1127,(R u121 Z2096 121),(R Z2880 u64 64)⟩,⟨⟨Z571,Z3988,Z571,Z571⟩,(R (R Z1367 u25 25) u59 59),Z2268,Z3211⟩,⟨⟨Z765,Z4063,Z765,Z765⟩,Z1553,Z2432,Z3445⟩⟩,⟨⟨⟨Z189,Z3760,Z189,Z189⟩,⟨Z992,(R Z4162 u60 60),Z992,Z992⟩,Z1868,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z476,Z3932,Z476,Z476⟩,Z1177,Z2158,(R u121 Z2939 121)⟩,⟨⟨Z609,Z4008,Z609,Z609⟩,Z1447,(R u101 Z2317 101),(R u128 Z3299 128)⟩,⟨⟨Z810,Z4080,Z810,Z810⟩,Z1585,(R u121 (R u114 Z2523 114) 121),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z4106,Z895,Z895⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 Z327 71),Z3828,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1046 u5 5),(R u101 Z1937 101),(R u114 Z2790 114)⟩,⟨⟨Z500,Z3955,Z500,Z500⟩,(R u121 Z1265 121),Z2221,Z3050⟩,⟨⟨Z678,Z4030,Z678,Z678⟩,Z1518,Z2365,Z3327⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z921,(R Z4126 u60 60),Z921,Z921⟩,(R u114 Z1755 114),Z2654⟩,⟨⟨(R u71 Z370 71),Z3880,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1091,Z2025,Z2829⟩,⟨⟨Z544,Z3975,Z544,Z544⟩,(R (R Z1336 u92 92) u122 122),Z2255,Z3158⟩,⟨⟨(R u71 Z736 71),Z4048,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1539,Z2388,Z3390⟩⟩,⟨⟨⟨Z160,Z3708,Z160,Z160⟩,⟨Z964,(R Z4144 u60 60),Z964,Z964⟩,Z1840,(R u114 Z2686 114)⟩,⟨⟨Z451,(R Z3910 u32 32),Z451,Z451⟩,(R u7 Z1145 7),(R u121 Z2109 121),(R Z2884 u64 64)⟩,⟨⟨Z577,Z3992,Z577,Z577⟩,Z1385,Z2272,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z776,(R Z4067 u32 32),Z776,Z776⟩,Z1568,Z2437,Z3452⟩⟩,⟨⟨⟨Z259,Z3764,Z259,Z259⟩,⟨Z996,(R Z4166 u60 60),Z996,Z996⟩,(R u101 Z1889 101),(R u101 Z2736 101)⟩,⟨⟨Z480,Z3936,Z480,Z480⟩,Z1194,(R Z2167 u122 122),(R u121 Z2943 121)⟩,⟨⟨Z629,Z4013,Z629,Z629⟩,(R (R Z1473 u25 25) u61 61),Z2329,(R u128 Z3303 128)⟩,⟨⟨(R u65 Z843 65),Z4088,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1592,(R u114 Z2568 114),Z3536⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3598,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,(R Z4111 u60 60),Z902,Z902⟩,(R u101 (R u65 Z1703 65) 101),Z2626⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3832,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1056,(R u101 Z1941 101),(R u114 Z2797 114)⟩,⟨⟨Z515,Z3959,Z515,Z515⟩,(R u121 Z1274 121),Z2227,(R u128 Z3095 128)⟩,⟨⟨Z701,Z4034,Z701,Z701⟩,Z1527,Z2372,Z3332⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3656,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,Z4130,Z932,Z932⟩,Z1760,(R u114 Z2674 114)⟩,⟨⟨(R u65 Z418 65),Z3884,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1102,Z2030,Z2839⟩,⟨⟨Z548,Z3979,Z548,Z548⟩,(R (R Z1340 u92 92) u122 122),Z2260,(R u128 Z3188 128)⟩,⟨⟨(R u71 Z745 71),Z4053,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1543,Z2401,Z3397⟩⟩,⟨⟨⟨Z179,Z3721,Z179,Z179⟩,⟨Z974,Z4149,Z974,Z974⟩,Z1844,Z2690⟩,⟨⟨Z456,Z3920,Z456,Z456⟩,(R u71 Z1163 71),(R Z2139 u41 41),(R u128 Z2894 128)⟩,⟨⟨Z594,Z3998,Z594,Z594⟩,(R Z1391 u92 92),(R u37 Z2291 37),(R u128 Z3247 128)⟩,⟨⟨Z796,(R Z4071 u32 32),Z796,Z796⟩,(R Z1574 u32 32),(R Z2456 u64 64),Z3479⟩⟩,⟨⟨⟨Z266,Z3789,Z266,Z266⟩,Z1002,(R u101 Z1895 101),Z2748⟩,⟨⟨Z484,Z3941,Z484,Z484⟩,(R Z1203 u32 32),Z2188,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z637,Z4017,Z637,Z637⟩,Z1496,Z2340,(R u128 Z3307 128)⟩,⟨⟨(R u65 Z851 65),Z4094,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1598,(R u114 Z2577 114),Z3566⟩⟩⟩,⟨⟨⟨⟨Z61,Z3610,Z61,Z61⟩,⟨(R u114 Z906 114),Z4115,(R u114 Z906 114),(R u114 Z906 114)⟩,Z1727,Z2641⟩,⟨⟨(R u71 Z361 71),Z3868,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1067,(R u37 (R u7 Z1973 7) 37),Z2806⟩,⟨⟨Z525,Z3963,Z525,Z525⟩,(R u121 Z1280 121),Z2234,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z713 7),Z4039,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1531,Z2376,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3663,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,Z4135,Z945,Z945⟩,Z1788,Z2678⟩,⟨⟨(R u65 Z427 65),Z3898,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1121,Z2058,Z2856⟩,⟨⟨Z558,Z3983,Z558,Z558⟩,(R (R Z1363 u25 25) u59 59),Z2264,(R u128 Z3199 128)⟩,⟨⟨(R u71 Z751 71),Z4058,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1547,Z2415,Z3434⟩⟩,⟨⟨⟨Z185,Z3739,Z185,Z185⟩,⟨Z985,Z4158,Z985,Z985⟩,Z1860,Z2698⟩,⟨⟨Z469,Z3924,Z469,Z469⟩,(R u71 Z1171 71),Z2150,(R u121 Z2935 121)⟩,⟨⟨(R Z598 u92 92),(R Z4002 u32 32),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1397,(R u101 Z2310 101),(R u128 Z3294 128)⟩,⟨⟨Z802,(R (R Z4076 u32 32) u60 60),Z802,Z802⟩,Z1581,(R u128 Z2464 128),Z3509⟩⟩,⟨⟨⟨Z293,Z3795,Z293,Z293⟩,(R Z1018 u92 92),(R u101 Z1901 101),Z2767⟩,⟨⟨Z488,(R Z3945 u32 32),Z488,Z488⟩,Z1219,(R Z2195 u59 59),(R u121 Z3028 121)⟩,⟨⟨(R Z647 u69 69),Z4021,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1500,Z2344,(R u128 Z3311 128)⟩,⟨⟨Z865,(R Z4098 u60 60),Z865,Z865⟩,Z1634,(R u114 Z2586 114),Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
