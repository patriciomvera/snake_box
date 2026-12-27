import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2479626 : Store4 := (node (node (node (node (node (lf 1204357) (lf 132503030849705) (lf 139103322218653) (lf 3187075)) (node (lf 99516339626117) (lf 35738222026805) (lf 13208400242012188368994) (lf 3424615)) (node (lf 106113677910173) (lf 1613893) (lf 139104396091627) (lf 126454038577176)) (node (lf 101716705222823) (lf 6241820755) (lf 1007699) (lf 125356540198966))) (node (node (lf 110511187370117) (lf 3691421747) (lf 140202833862871) (lf 3522861)) (node (lf 84122774184073) (lf 33538661785629) (lf 62129454243881) (lf 3252619)) (node (lf 11476967587) (lf 15436677319) (lf 9298226494919463764140) (lf 131951865233436)) (node (lf 102816082665643) (lf 122060220711062) (lf 8523800679) (lf 116561118134336))) (node (node (lf 1433745) (lf 170432221659191) (lf 123710025113761) (lf 3440955)) (node (lf 102814874558611) (lf 140200686117039) (lf 128108608659625) (lf 3408255)) (node (lf 99517145063557) (lf 1925325) (lf 1144046262788374758) (lf 139649252048936)) (node (lf 90673421238059478307602444) (lf 696345) (lf 14020088513050138345532) (lf 117661971955796))) (node (node (lf 1220629) (lf 101717107875993) (lf 59930430972003) (lf 3260747)) (node (lf 990879889489035404) (lf 1441187619047702576) (lf 130857723322538) (lf 1884262)) (node (lf 127005338427555) (lf 1712209) (lf 132507192107185) (lf 105565196386356)) (node (lf 12819226795) (lf 68725987057741) (lf 1153061708313116862) (lf 138553498501216)))) (node (node (node (lf 10000343173) (lf 132503030833321) (lf 139103053652125) (lf 3514795)) (node (lf 87421443301523) (lf 33539064504365) (lf 131407277777095) (lf 3441003)) (node (lf 123708011454623) (lf 117111747322053) (lf 139104127639725) (lf 92369446043676)) (node (lf 128104984289445) (lf 6241820693) (lf 13651140118577370775602) (lf 139650191573046))) (node (node (lf 110512261243017) (lf 33538661720085) (lf 1144037465621479582) (lf 3391797)) (node (lf 101715094446217) (lf 95507501207548606221221916) (lf 62129454227529) (lf 3449251)) (node (lf 29140078370853) (lf 128106595147973) (lf 69826572574823) (lf 98967321215016)) (node (lf 129205167038635) (lf 712789) (lf 7986667575) (lf 126456722931776))) (node (node (lf 14026940557) (lf 105015642742935) (lf 141302345474209) (lf 3350935)) (node (lf 120407194820755) (lf 140200551866551) (lf 132506789388489) (lf 1277980)) (node (lf 125905692565637) (lf 6241755205) (lf 1974385) (lf 105564659515436)) (node (lf 130304007577765) (lf 6376104027) (lf 2089087) (lf 131955623329876))) (node (node (lf 1243039678521868309) (lf 106115288604825) (lf 57731139018789) (lf 3424597)) (node (lf 14966595743) (lf 1441187618913386528) (lf 68726792478821) (lf 85772107743256)) (node (lf 1035923583082487970) (lf 123709085556881) (lf 141303419347121) (lf 123157382692916)) (node (lf 16040583343) (lf 68725718491165) (lf 141304359002305) (lf 138553766936676)))) (node (node (node (lf 13221601413) (lf 106114751733905) (lf 9298154428528259072156) (lf 3326229)) (node (lf 118208171548823) (lf 68723570860077) (lf 127558852591782) (lf 3375473)) (node (lf 106113677893777) (lf 117111478853765) (lf 139104396091565) (lf 102265050841116)) (node (lf 8560118009301034123428) (lf 121510330671253) (lf 1876181) (lf 117660227125306))) (node (node (lf 86321394720901) (lf 11363464594523139899412) (lf 53332690051105) (lf 3522869)) (node (lf 828746454143238280) (lf 69823216705591) (lf 57731139051561) (lf 3375485)) (node (lf 95119098552483) (lf 1044949476249747652) (lf 140203907735787) (lf 109962437656616)) (node (lf 1053937981860438178) (lf 712777) (lf 8389615723) (lf 116561655005256))) (node (node (lf 11879587985) (lf 101167352037526) (lf 9445746397716005126304) (lf 3473729)) (node (lf 1286173) (lf 140200551833759) (lf 1080992019110461640) (lf 1490998)) (node (lf 8412526040113757855876) (lf 15906513101) (lf 62129722695729) (lf 123156845821996)) (node (lf 8707655931444491223180) (lf 14832853147) (lf 14093884496544365527102) (lf 125358687682646))) (node (node (lf 99516339626131) (lf 94905178124558541550665770) (lf 13134568224772871192612) (lf 3318163)) (node (lf 12819095703) (lf 141300197744817) (lf 62129722662957) (lf 100065759117336)) (node (lf 162730942472228) (lf 132505178546321) (lf 8892402629997261095088) (lf 138550545711156)) (node (lf 62125695672361) (lf 139103053766869) (lf 141304224686305) (lf 139653412798566)))) (node (node (node (lf 7231862348606289805445) (lf 7084346957107568115856) (lf 1576312652513886294) (lf 3408169)) (node (lf 118209782210711) (lf 68723839311925) (lf 7047274597) (lf 3482023)) (node (lf 123705863905425) (lf 1026937276696404100) (lf 139104127393965) (lf 117658213859356)) (node (lf 8560118009301034107016) (lf 14899929286) (lf 1040503) (lf 131953878499386))) (node (node (lf 112711552966797) (lf 170428463505458) (lf 53332555735073) (lf 3473719)) (node (lf 155037179543579) (lf 140200686117051) (lf 7047028777) (lf 3473789)) (node (lf 125905692565667) (lf 1044949476249747592) (lf 140203907735727) (lf 125355600674856)) (node (lf 59926403964965) (lf 794709) (lf 2072701) (lf 126457259802696))) (node (node (lf 10134659219) (lf 101717107974313) (lf 7181475939) (lf 3227973)) (node (lf 121506572230797) (lf 9371806279240076607646) (lf 109412288176133265261609002) (lf 1736788)) (node (lf 100617059377319) (lf 15906611405) (lf 13577312604388730732592) (lf 138550008840236)) (node (lf 11879702695) (lf 68725987057755) (lf 140203773386943) (lf 139652339056726))) (node (node (lf 117108525703317) (lf 12752216234) (lf 130307497435301) (lf 3424613)) (node (lf 35736342732825) (lf 1153027620231119008) (lf 68726792429613) (lf 116558433779736)) (node (lf 1333122667527872548) (lf 1080978823225868432) (lf 1007735) (lf 109963377180726)) (node (lf 97318524526761) (lf 139103322218709) (lf 1157564759124345056) (lf 97318524526761))))) (node (node (node (node (lf 1335429) (lf 132504104607919) (lf 139103053717709) (lf 3285391)) (node (lf 117108525670533) (lf 35738222026797) (lf 13208400242012188368994) (lf 3457383)) (node (lf 123705863954589) (lf 55531042054213) (lf 132507057873069) (lf 131951596797976)) (node (lf 97318121824393) (lf 5704933397) (lf 1007667) (lf 126456051843126))) (node (node (lf 92919001391241) (lf 3959857203) (lf 123710025162911) (lf 3260721)) (node (lf 101715094462613) (lf 68723570810925) (lf 7047274569) (lf 3375481)) (node (lf 11476983971) (lf 15436792007) (lf 9298240007367613317292) (lf 138548935098396)) (node (lf 129204361732267) (lf 122060220711062) (lf 8523800663) (lf 117660629778496))) (node (node (lf 1433759) (lf 105015777091751) (lf 141302345490593) (lf 3522875)) (node (lf 120407060603027) (lf 140200686117023) (lf 132506789404873) (lf 3441023)) (node (lf 125906229469349) (lf 1925339) (lf 1144046262788374702) (lf 98967589650476)) (node (lf 97318390292621) (lf 794697) (lf 1711436585126035516) (lf 123159530176596))) (node (node (lf 29139004497941) (lf 106115288703145) (lf 57731139264549) (lf 3293515)) (node (lf 10805829787) (lf 1441187619047702560) (lf 1941613) (lf 1966192)) (node (lf 127005875298467) (lf 1513262256791060552) (lf 141303419363505) (lf 109963242962996)) (node (lf 16040452267) (lf 68725987057693) (lf 140203706269886) (lf 139653010145376)))) (node (node (node (lf 11074084997) (lf 106114751766673) (lf 9298167940976811344076) (lf 3547567)) (node (lf 100615582834835) (lf 33539064504349) (lf 131407143297191) (lf 3309933)) (node (lf 88521223381137) (lf 125907840344261) (lf 132507057823949) (lf 94568469331996)) (node (lf 128104447385737) (lf 5704818709) (lf 2072805) (lf 105565599039546))) (node (node (lf 756688309946753156) (lf 1387141674136125476) (lf 1144036915530088606) (lf 3424565)) (node (lf 6789122479188201341064) (lf 1564735) (lf 62129454227497) (lf 3473785)) (node (lf 55528357437477) (lf 114912455614601) (lf 69826438324327) (lf 100066832859176)) (node (lf 129205167055019) (lf 5839167513) (lf 974953) (lf 131954281152576))) (node (node (lf 10805715081) (lf 855785096552431766) (lf 1153045214564942032) (lf 3375425)) (node (lf 120409073868947) (lf 140200551866543) (lf 132506789388457) (lf 1376296)) (node (lf 8412526040113757855906) (lf 7315628109) (lf 62129856946281) (lf 109962706092076)) (node (lf 130303739076749) (lf 6376087579) (lf 14093884496544902529118) (lf 138552693194836))) (node (node (lf 86321931657363) (lf 833265998702641304) (lf 13134568226422340206660) (lf 3490133)) (node (lf 10671579287) (lf 106115691389105) (lf 59930565189677) (lf 92369177608216)) (node (lf 1035927981531660455) (lf 132505178579089) (lf 132507057660081) (lf 125356405981236)) (node (lf 8781505959783715651750) (lf 123709890978005) (lf 141304358904033) (lf 139653278580836)))) (node (node (node (lf 11074183301) (lf 132504104607913) (lf 9298167940976408625308) (lf 3293467)) (node (lf 118209782161559) (lf 68723570860061) (lf 130857387475110) (lf 3408241)) (node (lf 123705863938193) (lf 125907571875973) (lf 132507057627309) (lf 105563585773596)) (node (lf 8560081976655523119240) (lf 120960574849172) (lf 1876149) (lf 123157785346106))) (node (node (lf 95117487743109) (lf 1387141674136010772) (lf 6510338129) (lf 3359031)) (node (lf 828750302635278472) (lf 106115691405495) (lf 7584161865) (lf 3391869)) (node (lf 99517145063587) (lf 936859236700815496) (lf 132507192090799) (lf 116559507521576)) (node (lf 1053944579064422562) (lf 5839069209) (lf 8389615707) (lf 117661166649416))) (node (node (lf 14027071633) (lf 855785096552431766) (lf 1153045214564843680) (lf 3522881)) (node (lf 15944730714125) (lf 7084410014100092207262) (lf 1049465172316979368) (lf 1523770)) (node (lf 96218610196643) (lf 14832738501) (lf 13577312605488510992464) (lf 125355869110316)) (node (lf 1062946280693907596) (lf 14967070875) (lf 14093884494345342271550) (lf 126458199326806))) (node (node (lf 117108525670547) (lf 94905178124558541550665754) (lf 13134568226422339960868) (lf 3309923)) (node (lf 14966841503) (lf 141300197695665) (lf 68727060930637) (lf 102264782405656)) (node (lf 1333122667527872548) (lf 132506252353681) (lf 9445818464107209818288) (lf 139650057355316)) (node (lf 62126769446957) (lf 121510733455517) (lf 141304224686273) (lf 138554572243056)))) (node (node (node (lf 84122371432581) (lf 8855234388183685070992) (lf 123710025195735) (lf 3457321)) (node (lf 963857191877664914) (lf 35738221912093) (lf 57731273498697) (lf 3359091)) (node (lf 123708011454617) (lf 1026937276964839556) (lf 9298240007368016167116) (lf 123155772080156)) (node (lf 1400875) (lf 122060220711062) (lf 974951) (lf 138550948364346))) (node (node (lf 918828891648401540) (lf 1396180759832092722) (lf 123710025212113) (lf 3522871)) (node (lf 87421711769747) (lf 106115691372719) (lf 108807456308923179341512744) (lf 3539325)) (node (lf 99517413531813) (lf 1044949476249731208) (lf 140203773485287) (lf 126455112319016)) (node (lf 33538393350181) (lf 6510256153) (lf 1711436586065690716) (lf 131954818023496))) (node (node (lf 10403094675) (lf 101717107974297) (lf 7181492323) (lf 3162443)) (node (lf 720662262378037388) (lf 1581121) (lf 16040960235) (lf 1753174)) (node (lf 127005338443943) (lf 14832738445) (lf 132507192107241) (lf 139649520484396)) (node (lf 12819243183) (lf 68725718605909) (lf 140754603065566) (lf 125359358771296))) (node (node (lf 99516071190661) (lf 12752216218) (lf 1062977070777794724) (lf 3457381)) (node (lf 53330676293661) (lf 1153027620231053472) (lf 68726792233005) (lf 117657945423896)) (node (lf 97318121824421) (lf 1080987069898653840) (lf 974947) (lf 116560447045686)) (node (lf 106114751783085) (lf 123709890928797) (lf 1157564759124345024) (lf 106114751783085))))) (node (node (node (node (lf 1335443) (lf 106114751766697) (lf 121510330736797) (lf 3449251)) (node (lf 7822230218758660702340) (lf 35738222026781) (lf 1612353544764842082) (lf 3539303)) (node (lf 106113677910169) (lf 55531042086981) (lf 139104127639781) (lf 138548666662936)) (node (lf 101716168335497) (lf 51132995624981) (lf 811059) (lf 131953610063926))) (node (node (lf 110511187435657) (lf 3959873587) (lf 140202833862815) (lf 3326257)) (node (lf 88520954929289) (lf 68723570810909) (lf 7047274537) (lf 3408249)) (node (lf 93469629776035) (lf 1646665) (lf 1957999) (lf 139648446742556)) (node (lf 102815948431523) (lf 6510272597) (lf 8523800631) (lf 123158187999296))) (node (node (lf 11678236816) (lf 105015777091735) (lf 141302345474257) (lf 3277117)) (node (lf 120409073885339) (lf 105015911309487) (lf 132506789404841) (lf 3539327)) (node (lf 125905424130181) (lf 15705260236) (lf 1144046262788341934) (lf 100067101294636)) (node (lf 95119232770189) (lf 794649) (lf 16980484317) (lf 125358553464916))) (node (node (lf 46732801155093) (lf 106115288703129) (lf 59930162520101) (lf 3342667)) (node (lf 10805829783) (lf 11806208975238779502624) (lf 62129722712165) (lf 2064508)) (node (lf 127005875364007) (lf 132505178579145) (lf 132507191877809) (lf 116560312827956)) (node (lf 12819226791) (lf 68725718556749) (lf 141304359002353) (lf 126459138850916)))) (node (node (node (lf 13221568645) (lf 132504104607917) (lf 8265136760400524181660) (lf 3383707)) (node (lf 118207768879251) (lf 68723570860085) (lf 130857454854342) (lf 3211631)) (node (lf 106113677893785) (lf 112713432342661) (lf 132507057823917) (lf 98966515908636)) (node (lf 128105521160329) (lf 51132995510293) (lf 2072789) (lf 109963645616186))) (node (node (lf 900812294115631236) (lf 1387141674136125460) (lf 1843297) (lf 3473717)) (node (lf 720660063086346376) (lf 69823350956091) (lf 7047258185) (lf 3539321)) (node (lf 55528894308389) (lf 128107132035269) (lf 1648379043718709350) (lf 102265856147496)) (node (lf 129205167022243) (lf 6510272585) (lf 25233899624) (lf 138551351017536))) (node (node (lf 11879456905) (lf 104465954168998) (lf 1013431976714698912) (lf 3408193)) (node (lf 981871590655615122) (lf 140200551866527) (lf 128108474212521) (lf 1409068)) (node (lf 8412526037914533249156) (lf 14027432133) (lf 62129856946225) (lf 116559775957036)) (node (lf 792728653582860428) (lf 104576584825608357357961242) (lf 14093884496544902529086) (lf 139652204838996))) (node (node (lf 99516071190675) (lf 864792845361676440) (lf 13134568226422340206628) (lf 3359067)) (node (lf 12819095707) (lf 106115691389089) (lf 68726792478765) (lf 94568200896536)) (node (lf 1035927981531652258) (lf 132506252353737) (lf 9445818464107210014928) (lf 126455917625396)) (node (lf 1450033) (lf 139103322218715) (lf 141304358904001) (lf 131956831289446)))) (node (node (node (lf 13221666949) (lf 132503030800529) (lf 1826911) (lf 3277089)) (node (lf 100615985488019) (lf 35738221977645) (lf 1908841) (lf 3441009)) (node (lf 123708011454621) (lf 954875284611965060) (lf 139104127590605) (lf 109961632350236)) (node (lf 8560118005452542083208) (lf 1761367) (lf 1745077) (lf 125356808634426))) (node (node (lf 95118293082253) (lf 101167217803412) (lf 53332689952801) (lf 3408183)) (node (lf 828750302635262088) (lf 106115691405487) (lf 7584161833) (lf 3416479)) (node (lf 125905424130211) (lf 8560226109437932765320) (lf 140203907735783) (lf 117659019165736)) (node (lf 1417261) (lf 712729) (lf 8389615675) (lf 123158724870216))) (node (node (lf 14027202705) (lf 104465886920854) (lf 1153045214430625952) (lf 3547567)) (node (lf 51129237069845) (lf 9371810785588751483038) (lf 1925227) (lf 1572928)) (node (lf 100616656707747) (lf 15906480325) (lf 13577312605488510992432) (lf 126455380754476)) (node (lf 1062944631225090188) (lf 122060556427418) (lf 141304358887615) (lf 131955757547606))) (node (node (lf 86321931657349) (lf 105015911211163) (lf 15906709733) (lf 3375461)) (node (lf 8191210140627843104918) (lf 869299194036617376) (lf 68727060930605) (lf 105563317338136)) (node (lf 162734700568612) (lf 1080987069898653896) (lf 9445818464106941382832) (lf 102266795671606)) (node (lf 62126769446953) (lf 139103053766813) (lf 141304224555201) (lf 139654083887216)))) (node (node (node (lf 92918464454789) (lf 8855301943827497320592) (lf 140202833862875) (lf 3522857)) (node (lf 963870386419851410) (lf 68723839311917) (lf 57731273498665) (lf 3391859)) (node (lf 123708011454609) (lf 127008023060679) (lf 9298240007368016167084) (lf 125354795368476)) (node (lf 163831125213227) (lf 14899929238) (lf 974935) (lf 139650460008506))) (node (node (lf 918828892453707908) (lf 1396180759832092722) (lf 141302345490653) (lf 3359035)) (node (lf 102815008792731) (lf 106115691372703) (lf 132506789404901) (lf 3359103)) (node (lf 95119098552453) (lf 181426532859980) (lf 131407411994799) (lf 131952670539816)) (node (lf 59927477755949) (lf 696393) (lf 1711436586065690684) (lf 138551887888456))) (node (node (lf 10403111059) (lf 106115288719529) (lf 1594332549051351139) (lf 3195211)) (node (lf 990879889489084564) (lf 35738356260913) (lf 15906726059) (lf 1835104)) (node (lf 127005875314855) (lf 15906480269) (lf 141303419363565) (lf 100067638165556)) (node (lf 16040468655) (lf 68725718605853) (lf 140754603065534) (lf 126458870415456))) (node (node (lf 117108257235077) (lf 104466155389082) (lf 1892455) (lf 3539301)) (node (lf 53330676293657) (lf 9445602264933327044768) (lf 110016382146554406048989228) (lf 123155503644696)) (node (lf 92919941079177) (lf 5839167571) (lf 974899) (lf 117659958689846)) (node (lf 132503030849709) (lf 139103322218701) (lf 1157564759124213952) (lf 132503030849709))))) (node (node (node (node (lf 10872832132) (lf 97318390276241) (lf 139103053717661) (lf 3482023)) (node (lf 7822230220957683957892) (lf 68723839311931) (lf 1612353545167503463) (lf 3228009)) (node (lf 123705863954585) (lf 1459212463857270853) (lf 130307900350637) (lf 139648178307096)) (node (lf 128105521160359) (lf 6241820741) (lf 679987) (lf 138550679928886))) (node (node (lf 110512261177481) (lf 1482805) (lf 140202699612375) (lf 3375413)) (node (lf 101715631349911) (lf 68723570745373) (lf 7584161893) (lf 3424633)) (node (lf 1351717) (lf 114912455614661) (lf 69826572574827) (lf 94569274638376)) (node (lf 129204227498147) (lf 5839167561) (lf 7986798647) (lf 125357211287616))) (node (node (lf 9731940489) (lf 101717107859607) (lf 123709890896033) (lf 3326269)) (node (lf 102815008776339) (lf 105015911309471) (lf 128108608430249) (lf 1245208)) (node (lf 99517413499013) (lf 5436448837) (lf 1144045712696983726) (lf 102266124582956)) (node (lf 130303739125901) (lf 598041) (lf 140754468831452) (lf 126458065109076))) (node (node (lf 46732801187861) (lf 101716973658265) (lf 59930430971941) (lf 3244369)) (node (lf 12819112095) (lf 1441187619047604256) (lf 68727060930667) (lf 2080894)) (node (lf 819750800968704162) (lf 132506252353741) (lf 132507057856689) (lf 117659824472116)) (node (lf 16040452263) (lf 68725718556701) (lf 141304359002337) (lf 131956697071716)))) (node (node (node (lf 10000375941) (lf 132503030833297) (lf 9298167940976811344028) (lf 3227925)) (node (lf 100615985504407) (lf 33539064438813) (lf 130857454854310) (lf 3285391)) (node (lf 123705863938201) (lf 125908377215173) (lf 139104396091597) (lf 100066027552796)) (node (lf 6789194545579406164104) (lf 12544200348022960848916) (lf 2072757) (lf 116560715481146))) (node (node (lf 42334217805837) (lf 1387137825643986964) (lf 6510338141) (lf 3506485)) (node (lf 828750302635278484) (lf 69823350956087) (lf 7047258153) (lf 3219847)) (node (lf 55528894341157) (lf 114912455598217) (lf 132507192090855) (lf 105564391079976)) (node (lf 837765199746654370) (lf 794711) (lf 8523849851) (lf 139650862661696))) (node (node (lf 14026940553) (lf 104465954168982) (lf 1153045214564941984) (lf 3440961)) (node (lf 981886983952621714) (lf 140200551833775) (lf 132506789159081) (lf 1474612)) (node (lf 8412526040113556504708) (lf 14832771277) (lf 62129856913457) (lf 117659287601196)) (node (lf 1062946280693907620) (lf 14967087323) (lf 14093884496544902398014) (lf 123159664394326))) (node (node (lf 117108257235091) (lf 1531963) (lf 13134550210374361710628) (lf 3211615)) (node (lf 14966579355) (lf 141300197744825) (lf 68727060930661) (lf 98966247473176)) (node (lf 1384489) (lf 123709085524113) (lf 9445818464107210014896) (lf 131953475846196)) (node (lf 35737416605737) (lf 123709890977949) (lf 141304358772929) (lf 138553901154406)))) (node (node (node (lf 13221798021) (lf 132504104607889) (lf 69825498701911) (lf 3375401)) (node (lf 118209782145171) (lf 35738221977629) (lf 62129454243941) (lf 3457393)) (node (lf 106113677861009) (lf 1026932878649892996) (lf 130307497500845) (lf 116558702215196)) (node (lf 8560118009301034123400) (lf 122609976533143) (lf 138553767657652) (lf 126456320278586))) (node (node (lf 95118293049477) (lf 1499191) (lf 6510321745) (lf 3424567)) (node (lf 1269787) (lf 106115691405471) (lf 62129453998121) (lf 3441021)) (node (lf 99517413499043) (lf 1044945627757707400) (lf 132507192058031) (lf 123156577386536)) (node (lf 59926672416811) (lf 6510256201) (lf 8523833403) (lf 125357748158536))) (node (node (lf 7674638256168252833928) (lf 106115288719541) (lf 6913040483) (lf 3178821)) (node (lf 121506572230805) (lf 9371810785588483047582) (lf 7449976939) (lf 1638472)) (node (lf 127004935774371) (lf 13758931085) (lf 13577312605488242360368) (lf 131952938975276)) (node (lf 1062946280693858444) (lf 1810525) (lf 141304358756543) (lf 138552827412566))) (node (node (lf 99516339658901) (lf 104466155389082) (lf 15906676933) (lf 3391845)) (node (lf 1318945) (lf 1153027620231119024) (lf 68726792429645) (lf 109961363914776)) (node (lf 162734700625961) (lf 1008921229187940496) (lf 9445818463007429755056) (lf 105565330604086)) (node (lf 1369155862660481064) (lf 123709890928845) (lf 141303419248833) (lf 139654889193596)))) (node (node (node (lf 92919001325701) (lf 8855301943827497287824) (lf 123710025195679) (lf 3260715)) (node (lf 1253401) (lf 68723839311901) (lf 7584161895) (lf 3424627)) (node (lf 11208532131) (lf 14362935495) (lf 8855504637150434525356) (lf 126454307012636)) (node (lf 96218878664867) (lf 14430027926) (lf 974903) (lf 109964048269376))) (node (node (lf 1302673) (lf 170432221601842) (lf 123710025212065) (lf 3391803)) (node (lf 120407194837147) (lf 140200686117047) (lf 128108608659657) (lf 3383707)) (node (lf 125905692598437) (lf 1794253) (lf 140203773452463) (lf 138549740404776)) (node (lf 59927477723173) (lf 5704851481) (lf 1711436586065559612) (lf 139651399532616))) (node (node (lf 84672462880915) (lf 106115288719513) (lf 1876069) (lf 3244363)) (node (lf 990879889489084556) (lf 11806208975238779502624) (lf 16040943787) (lf 1867876)) (node (lf 100617059360931) (lf 8707854109071898083468) (lf 132507192107217) (lf 102266661453876)) (node (lf 11745452199) (lf 68725987057749) (lf 140754602934462) (lf 131956428636256))) (node (node (lf 117110136316053) (lf 12550750362) (lf 61029942616163) (lf 3359079)) (node (lf 1297089471455658008) (lf 1153027619828400288) (lf 132507057873125) (lf 125354526933016)) (node (lf 128104447402149) (lf 1744981) (lf 1007715) (lf 123157516910646)) (node (lf 106114751783081) (lf 123709890863261) (lf 1157563658807279808) (lf 106114751783081))))))
set_option maxRecDepth 524288 in
private def p2479626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c342b1829908aa03dc171460d8d7a1734292848e8ac71654247870d0ac6088414c819308ef049c115418182ba055c0ad848b0e1e001c03781810b1a16542ba85710e461c342f585f709c61c9438982af053211dc441894e872f14bc1cb806f091e05740ad870f030215d42f585f712a21c9438982af08ee15c42f8860d09c6140c39186b10e160a742de44778c6609020c0c2150302011408380b488870abc17043978a5e001c0ab848e814f1c6c24a871f093e1264390871d06da029c38c832307520cc41878716814f127c39084990e3a129438485ab0b221c5c1e086e9092a1c6c1b6802906760c2c19c85910b16164c23b87230e1a029c20a84210846106c1cb8725088610442d78455016602b42fb826100c21c4c3878299055e08842e7822d12e31af435f8626814f0db41ce809301221c3c11080a708a611342f585f712a20f5c392871305320abc2df8479847a210435840a78052046405384788887110c08c857712df0804022496b92b60f0c38a83b9078a0ebc38b86e90e3225ac38f849912db164438e496b892a0c74477808d12c2001c24881570e121644257871c92c30084188833692b725844ad871a92c325842d64969842e080c02249678a022596287834492c32574392859b0b3a167c38f87190e1e10844b086e912c7024c1ce4961878e1c544afc31d073125762cc85ac8cb701440ee80448c03180432d833c92b7256c1e286e892b716b42cd859d0b3e0f0c38f87190e1e1c544acc09311dd255e11182810455255622b846c92a70c8c263831e92a317c42f587230b5e1c924a7c5af0b792536111828d046221742de494b8d521ada2eac55d0baa150a2e9c0ef07a610a22e8c5d30af217424a4c0351271251e2bf8583128b11bc4a1c839045519ae29c82010ae918be086810f0f49182635486688b0318ac31786050c121adc335858092830814490493f8b4a0ac411e493d8b0616fa49dc423008924e64958045126f02f4163827a9257068449549238342248a49ac1ff05ea07940cb49338a52154a1d1c31d074524c6060805e925f069413b492d8cba0cf2495c2c504f10a0e141879a92530b2c1668044924f10842ef492584f6248e05e8044924304c40c7491f834a09fa46fc2b511bd105e20b85ce81c7038c484c27b04fe039c48441f983f2011248ec60d0d7a173a48dc401021e22d248cc2c10586011248bc197023e066248ac2b3049d244e0ac804492230a64382490f8402065a486c29505321d62485c209027e0662484c1e10089241e09a81949207167c4814905903616b2481c5ad10362392480c59b0b3a1cec18e873491ff0824288857691fb04ec104819891f70b4412748f982ba065247bc5350bb923d619b833906160dea23cc0450402065c0cc81e708f123ce33d85ad11e3181c35548ef863a0e7a476c5af09f216f2422c845090911e61b6857108f20cea475c5b50b7d16061c785810b7d23a634c86b882a7054c0c948e782aa0942472c221045d238e22b849908dd238615f85dc91bf0adc02248d982b2236246ec1db11b7039c02248d98576092a46bc1ff02b2065a46ac6070c592086410867691a707fc02248d18d6a19da467c135000d053e0cc8197023e053a466c2a7051e1e6a465c339066e0d3418d48c98a1a08341b685f70aed231e18e833890c3129c2d6883d05cd194e32988610b59231618e84909187230c10282090f55230e3a482130ead230640c864c917f01bc05848bd84ce09a43b048bb893216b245cc36d067122de24f85ac916b0db422a48b380de001a33cc6a90cf122c63d3811b0fb5187e347861e915f046c05948ad8e5e046c39b48ab84ca099c39748a9899a099c0a18194914f084c2ba45058a0a1452452c23f1147210430b48a18562173a44fc24d04a203c404d489d909e0ba244dc84d0d25222e44c86908d03222c35e463b8d521a02305c60b0c75226635f86bc912f1aa43614895855e08f2449c6a90d4d224620a85ca911f1b0c446c6a90c6d145628a834491171afc325488987fe0fbc1a24887876a1eca442c60b0c61220e35f86b091030ea43d9487f87ce16fa43ec119008921ee25287b890f3183433f848690ef169c2418585047d21d60828117008921ce094822a90e300d402b486f854621b6097822a90d7048c0b648698afe120a433c109023a0112432c4570905218e110823a90c3182c356485f825a08aa42ec82b0d6d216e111822c90b3075c0e981210365215e1f5885587ee0d12429c84f05c521462df884f8c9a213635a86b290972104351484984c60bda423c483108b19d4421c6bf0cfd210635f8632907f19fc241483d8d4e1aa4327483b88da20e631688378d3219ea41ac2210459100e305865287e30fc420183449067207c3134831807e0104169482f8d46207e306881e905b0d0c208482b8c0a18aa414c5b50b79209e2de88258b5a208e35988218d6a1a9240fc633047920761f6834490371a9440cc6b50c51205e033822c902b09d40e948138226040c0224811822a0bea407c499095e1ee40ae8730901b04cc0a08006901713140ae819690130fd42048344900f201c1d783c30f65201e3e783b10f6920161d783c50df5200e3e083af0f8520063c1849f0f091ffe3ee849f0fbd1ff63fe87e5093e1f9a3fec4a709321fb23fdc781094e1e123fcc1f305c1) (ReplayFast.packedGroup 6 0x28644cb4187847a0f040c38449149a1bd415f825d0bbe10fc21282fd149f08444694a4d84c2290408d82bf12ea0bf40ff8a4b8bbe10ec51d4a49859e0b440224a4786de114a520c3a90f4628e62108962889317bc22486f504c20ef41d4879f0f4600a4516c0930165231e0ae8994830f08f41e083d7030e28b42f78445118e1bd2516ca39047a10ec223818707820ef41d48a41145a1e8c3d9826906de246417c4a2d8876111c15183d7145a1eac3bb879f09ea0884014836f0bbe176c2e181e90d76011432a80910c6202b4030822c945b111c1348a2d148b084417f4a2d84d20d3c2238a2d06f207fc01488af148702440224a418dea1bdc51fc36f1232177a51cc187047a0f0415183d714721bd438186f109ea08842e186b30d760ea435a86550df61a943188421045a114c0338115072d28e60c3823d07ae231c08d8a39042207fc51d4a3d8a760d1251dc453084a0112463c2a30f561ddc27a859f0b861acc35a86a50b5a0ef41d48495093e1e7c3d187a90052231a514c82311d5061e11e83c10bd628a410981871473046c51bc26905fd28c60118056830f28c42f58a35030e0b0451941878bd6061c08e8452946b10841d486fa8cd70d642988344830f084c2f58a35087e0f3c21282fd008a14e43358573030e25e40f54a358bd6178429c85eb1467219c2294a31842617ac1b9836d088e28b4517c3bd0ded28b6134891905f928a611e83c10dea28a41b68a2b877a1e7a514c5eb077a0ea43cf87a3099e1084335887d08a520b61a0882c847b0ee411e4a27922e001a512c4f50dc5288e27c84f50fcd08f61e087a5047a1bf231bc4b50b5908f611e87370c6e097c3bf8a21844204a44e688f58c4e1afc319859f047d20ce02285390ade15cc264834f06ed18de11e87370c6e16e41bf840f021a23d417c46418c3205c231bc2ab05720afc3c9877f044a265c2cf8832847b23d415183d714421dfc2cf822114460aac15c87930b6a08f431b86330d521afc32086b70c4e09c42e081b91399288e13485b906fe103c08682f888270ea43e7440f88260cfc2074a2184d20afc4ba824d02b2011408282f891eb17b41eb82a30fbe13d42e186bb0caa18c435986b50d4a0dfc2dc83bd07521ed43e78a210b5a12543ff84b5094e0c7439b87db04d200a419c88f5069e08444ed841294430a8c2be859f0b3621cc437877f0fba1cdc3ed815d1325287e50c822c943b129439a4a1b84260bf250cc62b129616fa50bc3010675285635f8633047d06c626f81b0942704c40d281cc942306940924a0f81820372506c15b0a6e123a505c027032d28261248196940f1adc2dd4a058b5e173a501c0351405252649c89491407042c07046598d421962500c2ab047527fe0ae89fd8052065a4fdc6a70d521a524fcc33312a60cea4fbc5350919236612e88d893eb121442186b093e716d44f8c3e30b7d27be14c87ae8ccb199419e49ed89b615d24f5c12d13d312ac0bc49b588ae12744c289b508d9279e111828104592796110823e830b093c0c2825493c70fec1c948db84a2093c0f288da93c30af402248eb851a23aa4efc28710512776155825493b700a408680b5122e276603a89d780d6001a4eac5830b0a17044e9c67b08d927460148336939f0c7424649cd844225ea4d9c12d11c9216e146885a91ab0c0c4d9461b91aa186a4e5c5bd113615622d4c5a90479272615b8277817a09da4e3c11111bd271610581fb008923a6235867b91d219ea4e1c4ef0b7908c641c823081df03bc06749c18c9e22344c848f191e2186a303c6070c3526fe0ae824c937b228c0bb49bb812e09424dcc59f0f11197e32f833c936f11cc4dac8d10c3126ce22b846a9363024c1cf49af860612a4239499d80ba26724d6c093049d26ae155824c9353166c3f849a78126098412749a5842615da052c0a5031d268e04580068cc305541264603867a180c33049a18072075a4cfc1df024606ca4cec0eb019d1816315862d0c0a181c35b867b133717042bf846c932f0a244cb4999835207524cbc22310e5233e0a288ce90fb041c43e4995812609424c9c31d097e12424c8c5a70475263e40d822c931b13040c8498b909e0b824c4c46d130f15fc2de4985893a05ca4c1c42512d126061cb897f903608aa4bec06504650546159827a8297052c001815092f70a8c115497986b213741a2497780b60f440664975822e084413482fc92e7208c2de496d80a201124adc1490272001a1cbc95b072e1c54256871d077a164438b496b8a6a12342ed8421063d2546048839c910714d42d5c57512d20b0c21285e0872f256c4b580a6830314042b640a78e36125405381810e320c741cb872106da0cc419c85630b560d14306c52f091916ae184830b0e2e1c741e084af0dd200a4384456388360e621cbc31d092a129c25a871d0e1212440ad85910e2e0f04374802906720dbc0228423073106061d4871703021c84253896c83030ea438b80a70b5612542c8871d095e1c241d487170e360db41da86e900520cec184831106720e5c1a281810c1a1c942b1870f04c2123c0cb82510a6e085442bc08f0089183629a85eb083a176a2b1c71b076a1ba41b683a90e2e00a419c833b06220e5c42b89510e26060444182af0ac61afc30649518bee046c22a48838b5e163439145638c4e192c2c685950e46)) (q (ReplayFast.packedGroup 6 0x1aec3788655044218c41164a33854a0a3413e8a7c919317dc1b6820d099e15d44648a77027a29840c983cf03ce28ca53bc36d099e15dc1ac837f14ed2a064448a7980ce01943744a7786360cea539c83306da17dc1bf85b90eb61d142d7859904420ea41e0874f0dda272422983cf084625a45308495099e130c26485ad0e4e1d543a986a3025a115c35f89030d360e0c2c448338bee20cc53988f5107f0ea43a748338b920db42fb842d06fe16e4106883314f2167c53d83a9107e29dc539849908a610843e94a7f85720bea53ec8890e2129ee26185350ae929e62fb8a7311ea220a53ac0d1082120fe53b820d06da29d4444822114e623d42298719079e0a940338a61068a08b426185130c4e1f4c2b986bf08ae149441f4a778fa229cc47a4a758a62140c2b94a73887e047443389190a721782534c37f07520f043ea8703139223d2529ca150d4520ce106850d099215dc4648371081e1f8c48c883302020bea4b1c61b02e511fe06c827e88ef02341ce41ad827e11ea0c3c187078206b423b86d486fb173c2e6841508fe16241be89630f4511de15183d708ee294c2d785bf0d7619543188a7314d20a8c1bf85b9077a0ea437b87310f66272412f8129012608cc03080ae94d30a8c5344a7386fe16e410983bd07721bdc3da89c904d229ae2fb82fe94a711dc1de87be91a7093c126808f122511de2dc837f074211dc52943a18b3216742cf896b0e0e1f643c484c3146a0c7404988d304be26541d0802502ca24ea23bc2a307ae1a9c35686a90caa1adc318893d0b7e170c2d784f90e0e1fac26488730e8209a4014821308ee0662529c2a307ae29ac38385af0b7e1aec32a863114e629d437581290b5a08cc5298067022a1ba253ac36d0bee0f5c2d785bf0d76195431886b10d7e1af426782130aea298429283ef0b9a1ba4155806705ee097411682210de129ce53583b90df929b60ac824c94d70dfc2dc89c90b5a12541dc83a914a61f3c51a8a658fba129453282690e6d294e1d48495054617dc1b68453079e29845298129095e12941e7836d0bee0ea424a8a6114da29cc1a2852f0ada13fc53587d094e70ea41dc849507ae0ffc44880a7063a019c3ec8233143316bc50c4a6d8fa629ae211896894cb103c39b84cf0426276a530c5750aee29661ac84db0689294e1098203042e24ec39a49c9821a046c207453d8026021a0d6c18707820a8c1eb81ad0f561c0c3fa85af0b3216fc35986bb0d6a19543528631077a1eec29e87ed07720ea43ef87d5023616b4252873d04d200a405980b50126018441a88008a7b0dfc1dc83a90fbe1f542d6831d0ac616e424a88d3112200a40128411139e0d1439e853d09be265c02289c90f3106b60d68a43877a1b5a51fc0f1008906b60d68982946b0c74448840b13f30f3c1cc49a982ba264c37f498387721b724b5c599135106b61e086c7035a1b52469c31d0ac6224419c89cf068a10ec1b7853d14860e82448c353069e0cc22d5c31d091a0e84222c525112106b60c3837f0b560ea41eb82a309ea170c35986b50d4a046c35d86550c62089c3ec85990c6e1cd40148269016a02cc02c81ad010e00544fc844506de22b617c82ff01e2234a0d6c029023609a405980b500b201841ff83ef01ae01d41a2800710b61e440d6827e8b57046c1eb82a309ea170c35d86550c6216ac0148269016a018441a8269005222bc04986d08cd70af415d80448b57046c1eb82a309ea170c35d86550c6216ac335825f012602bc030885b0466093c09482b30e5916ae1eb82a309ea170c224c6b1047b1afc3198a60830f0f041eb823d085a061c2248a350b5619ac51086eb115a0ef41d487310e6a23d62f78421147e114a458c22111ea21ca335c2a30e56294c3c245ab847a28d42f78449030e0f044b5836d0cd616ac11086f10236114c210888387521df2335c36d0bde10b40948a550dd622b4264898308a615d42bb83cf0cd516ae11e8a350782061c224896b11060db415185ab0bde10b41eb82270456189c31486bf0d6a18cc30c8a59099229ac37f88b108a610841d487d094b317bc1b68a6d0aea14e452c826b0de21c044338a6505f929b61b681ed130605cc3754a6585562642441c4c3110525ae15185ab07ae29944b58a5514da1e0427c8a7193aa29be302822a94db0a8c4e683bd0f6e29ae27c860494ab04bc0948738910714d42f78a55110525ae2f784bd12d529a61de87310ef2299e110887294cb0ef419083a90f66298e210839894c3167c4f24a5f8b3e1e0a52ec3ff0689296e44487088b57125452d85ab0a6a296443dc87b0972128c39d4a598a62046c2f78a5894b712542f786eb0972129437b870106da220a52cc36d1306114c2bb83cf14af0d641a2487b90f61cc22d5c5ef0b5629561b9843b123217822d5c4950bde16aa4c1c11b0bde260c2294a358892061c11e83c10dea1cbc3bb81290b3e273431486b50d4a18dc51a87aa949b0f3c1a24a358bd60ef41d4879f0f460db421085df08a6176c0f4887c8893061c11e82a307ae28d4526872f089217ac3d58a5389ea12d42e186b30d761ad432a86a50c6216b42be88728893061c11e8a35149a1cbc15183d714a60b243c585b50891294e11e8a35149a177c2108a5187521e8a526c5ef0236097c15f82f8946b08f41e086f50bde0afc51a85de8893) (ReplayFast.packedGroup 6 0x22240d4847f03a5276e0538a2a91eb029c23c4657827a001a23cc3bd07721ed21d0c50d03590cae292856e814f061c36a83a10cae029c195847907821bb2195c3d70afa15e42cf832b0cfe0454387447987ae11e454983c10de622be1d483c10df61ba41528067151220ce2f782b9124d11e623c882f87821bc223cc22708f2081413583d7040a082c11081150e4220cc17c85ef07821c0c379863311d51c8610581fb008a237c05e827d0352222223cc11507ae089c23c826b05fe0bd42f787211066010401f82d88e430f5c46f803507821c0c38386eb0b5e222431b81a90d4e074c35484e3140d11e608a83ef07ae0dfc2dc84790e4220cc40885ef07520f0438187070df61bcc2d788eb056220ba419c2ab12320ea41e087030e0e1bec37985af11d620be35886b30d7e1ad435e86a50b9a16b42928529092a273c380472187de045423c88df14e511e61b780271465029e36685b906fe2724053832b919223d44dc40a788f2082c19589db0b720dfc1eb83a1139208140fd8721014e2a3a390c5ef1495029e11083a90e422a2c2d7867f008a1c642168423014d19fe1528067143d029e1cb80a70e321a8c04886bf073619fc543432b87ae0e842dc837f139211e4102820b03f607b4068832b105e20cc1d488af0bde29a451d83610876178453c86b50d6623ac5484a798a4a1a4c35285570c6e127c52d853b0e7522be1d4822107ae2a0431988eb0e5a1e443ce8637096a011404884230d460e6c35f831d0cfe2a0c3cb482f874211e410281fb04160cac2dc837f139229e23ffc09108460e6a195c5b906fe27241eb82ab05e20bac46f8045106603cc0788453115e0cac40b839b0b5a0ea43ff84b50e69205e110882e88f311e453e8816952723ac35986bb0d6a19543528631072e019c42d4a9191ea1e4240bc5b906fe27241d083d705ea0bec13485ef102e2a3e3c2870f0f121cac15285af0c6e2a3641185be902f0f5c110872115162a3435986bb0d6a19543528631072e0a9440b4a8d8b5e08841eb85bf054a294c1cb4a8b8e4a1d04152898f80ce263c31b47218e421fd415280670b5e287a543c31d0e3e2a0e294848694fb29f42dc837f139211e417a8269102217bc1d083d7150620ce3c2877510661caa541c26907ae08845408a830c671ac435986bf0d6a18cc35286370e5a24fc3a04a83844223ac3968a530c6d2a063cc87ff05621fd253ec47914e72224514c1a904f111e62dc837f044e0bbc23c89db8b720dfc416891911be24bc35986bb0d6a19543528631072e0a94033822d10b608843ba492f87ae23ac53e879d054a1d462d785be88f30e841d482270b720dfc17782ab07ae1d4423c877d0eea24642da88eb0f121ac435986bf0d6a1af435285cd0b5a149424a89cf100111e615583a107ae08843ff847904420aac47589190f3a16bc2dd84ef0f2a24bc396882f0c6d24be13484cd13b51ffe11083d70f3211e44754751844e16e446f82ef93920dbc0128057146600d401983cf08a60bbc45780b500b2021a32bc75114c9180630086568ea3061c36685b906fe1b544e4818707421d443ff892f040a07ec539859f145129e651a804494e716e41bf840f07ae0ee439b87df008a18dc51a86a712961e4a51ac0bd04fa06940e189d901b524be514859f125d28a61dc877e925f16e41bf86d5030e0e843a887ff139224bc17a826907ae0ee439b87df0f2620ce51486368fff1d442dc837f081e27241058025006a015c17a834f08160f441e780db01460e742094751855620cc2dc837f07ae237c48c89b90ea216b41dc8413092a28d43ff475193720aac3a848338b720dfc20789c90082082c012803500ae0d3c20583d1079e036c0358075000e20cc539859f0b3623244af878294e701841dc84130efe1cdc3ef82210c6e12d435189030d7e049c0968633039a1f6c4c8812313261f72419c2690262245c4a081cd098e21aa1d0c833074229924dcc599137129961dc83c10df91d4635186a70d7e1aa431986b711d6218c3ba43a190660e843a849e5825a1d4a1d0c83313ca009454185b906fe272404f820d05f624bc2f683a108262a0453c83b90efe1f8c158879293cb20cc4f2875187721d424f2c8330b720dfc2098a810b720dfc4e4820d081e21c4541892f013e0bec2f683a114ca0f5c35186a70d7e1aa431986b711d627943ba492f881e29cc03580d700ea24bc0034a7394d629cc1ac840a9507027c2dc837f0556246446f83a1082629e4540c4c3146929e61eb837f0b7229e4532c5ad0772299253cc6a30d4e1afc35486330d6e23ac3ba879714ef08844c844138772104a4a5c94b11d529ce2078a6b08160d6c06d89239246074a535c3d104f523262ce859f0ef921c61b8887090670f5c1bf85b90bee0db44198a73041a2324535809f13922a041d08453004a10541e78a7694d708342fb83d7044e09ac5418a6b022a2a1c53c8a8987821c1c37885af0442287a543c2a5051a0bdc46f871094d708345354a858a2615ca541c11d05fd2a06106836d0bee0f5c2dc809f13920e842298415079e28cc53bca61092a16b435186a70d7e1aa435e86b711d60bec1558a0511be1e72519c05706b600d420848c98bee08341b684cf0aee140c464802915020db42fb857709c615d41eb8a6107a20f3c229886703d2078c51985c30782))) (q (q (ReplayFast.packedGroup 6 0x2dc07682d903ca06440c78495005216b435186a70d4a1afc35486b50c7a1af435b86770452088c2da828d04e508a63ce87990f1a16bc2e6894f0a5208a43cb89af09821e52543ca87152f011407980f1016600a41bc844c950f26e40f28191092a16b435686550c62216c3694a6f81be038453780ed00b60b6406781e1067e0d0c0e6895b0a35207e110881e94df037c0e980ed03c20b6240ac2750556010401f803514060b6406f806100d602dc06783d3077220542f7844e902b1dfc3c982210b6a0a3442d82730c47189c177c6bf0c7909d615c88df137200d4501827501be01840358075102a138c53783b9150e0bbc2fb862285df00d413a8a9105de18dc2d684af152b256c3f342ef806a09d409386ad0d4a195435a86310cee0bbc11787850b0a256c25a846d0f012a46093872b0e7a240c4ad8a89894e1ce2543c1270efe1cdc481895b095e1f6a537ca13000d237602888dc9497161423649e1883a177a48ec4151239272610380449277083c0fe8044925f01ac03a8923800e21c60d28278838b21c44978923038a09e2491c92301bd24be01a8a0303a601ac03a8a4a91cb071c13c487183ae00d40eb81cf006e06840d28045000e02f4035868f8112017a346c02510e1197628b85070689188e1b984548a5b0cf4296865d0d5e1a3230ac36d0899103e44c86a285df00d4501827500c2049c472427581be09d40e641878c461a3c30a40a7830e029c36640d982020112053c0a707ae036436a892f11860bbc49785b906fe103c0fd820b13c2272449d82f3008a257c4bc49c9821201124bcc3a907821bea4afc099049d24ee2dc837f081e0bbc0fd820b125e27845358411069e0ea41e0845312761bea497c2ef03f6082c4f0882d95020112390c25f049d0d6e1ac835b03a50bbe17783d7118620b42d782ef0e4216e41bf83d714d610441ac835b03ae049c1e086e9054a019c2df885d046520b617783d7105a230e5498978905b0bbc39085b906fe103c535841106b20d6c0e981a110ce0bec2f783c10e0d1c8615982bf055616e41bf882d081e0f5c49786b10d7e1af439085af0b32173450284150cd6230c1de83a907821bdc37d87030a52257c38048c3823a17dc1b9845285df16e41bf89c904be0bbc17a4811952616b43cc84b50e591c86549879c85df089c1bf85b9081e0f5c159866b05de2a4c231462f8a7215ca21ec12703990366053862f01b22044106820503f6082c4f0872107ae10f446185ef14dd230e46188eb0d661aec35a86550d4a18c442d80650dd612d431b895d0b3a1c1c539c9270df5230e1e08702887b045412f82f9087a230c0224a0781260e6a390c8110e421b4a461c08f01ea035c0574811822a0f5c461881105ea17bc2fb825d04be281c537c8eb0d661aec35a86550d4a18c442d80650e061c1c3758a3b896a2572503ca730da5230e155811507ae230c11185b5051a23ac35886bb0d7e195431e863104e6216c05b806101b600d433548c38566230c4bcc3c10de5230e159866b06fe16e411382ef08c50df61de87ba81b3029c317888906fa28a43c585b501b2061c1eb8a070f56230c10781fd0e5e23ac02286b10d661aec35f86b50caa1af4352863110b6019437a808f12f216642d683bd07521254252879f0f4616ac3d4437d8c5e03640ed88131112029c1eb837d041e00d4103804d0f561cbc25a8a3b0f1623ac1d486bb0f461954318885b00c20f0437a8093015928ee0d482c904fe1ebc0608a8f09c613bc0ea895b0f4d0df615580a707ae292402287af058e03cc07885af0b321e2c47582230d621acc1de83a907821afc35a879f0f461bd434d86bd0d4a0e6c2d6837d1475290601480b492f31ebc2f58a6e92a7254c24740d98c5e22244bc80d90f56281c514878a940f029c1eb88eb0d661aec35a86550d4a18c442d80650dea281c52087ae940f029c2cc895d0c6e127c1d4872f0f521e8c463c261118d03664bc862f014e222428183d7140e03643c5894b929618aa537c5310bb903664448503140e1e2c146822310b608ac03281270dea075c0e7810f006a03640d184df008a023c07a843d087615ca4bcc62f014e2a243d582ab11120fbc1eb8a8709c625e428387a7094e2a3c3d782c914921e2c01a8223051a07340938a6e951f16bc4ae88230b752a2615588890a062a1e1eb8a070f16088c2da828d11d61ac435d86bf0caa18f431882710456066c09381ce8c5f029c36a862f041607ec022866b14ca2a0612f8a7d811e093a53cc163000d18be05386d508f30ee42098a6508f2024c317825f05ea02cc534c0250cd5294e09687e6949706940034a3b863a1ea251ac50d08f5029e0c380a70d99287e11089db8b3e294a419c2a5051a1c42231c3bd0f19029e23180a7106523d613582fe90670ef41e086f688c7029c231847f877a1de2231c5b906fe276c4e488f5014e0f5c2cf8221077a11fc3c685b5051a23ac54986b10d661aec1ff83ef11121afc35a86550d361a9431885ad10b608ac24a80610706049c2c484630f6e141c23d8315006e003406d899d015911fe1de83a90f6608842dc837f13920f5c23f87150cfe16bc41987be88ff11fc0fd820b143d11fe1de8889035211fc2cf8a07039a138c2818507024e1eec3db84a70b5a240c352838b14671ad433b8472943f011446f8a34940f) (ReplayFast.packedGroup 6 0x2aa629284e0954f069c36c49658af616b228ac51512ca1f9a552c8d70e852a8e2cf875c81030a1407d82e280e301c404080069543210454fc6690da12a762f486e6953707b40b94a33850228ca54cc2ad0b9d2a5e156894c8d031a041714a95857a25a2549c2ab05e92a4629485a10b952a3602d808489cb139422c846c9517155c21a85d0950f02dc20a83d494ff010c01f821e94fb222c2aa4a79918208aa537c2ff05f20af44e24a3393ce0ab451949e5825227921a6c34d068928ce46082e2885310a41cf466d8cda18b2506c457093a11b24e8c61d02ed26be2db82ad082d2666095846c885302642148398931f07940b449778fa204ac3a7494d8b6e24d220bc5a3082d24d62d085290b9924be2d3892d893a242e22b848491cb12dc0bc475792ca1d5a46bc5190a120d12469c88f0b99230e326881910e503d605b80f4917722642e648af825626d2454c1f10ab1225e075805d0139221e01a81cc90d7064c0548190906714ec270481588aa175c2264811840e07e2407c1a50262055409248058566097c17a8a7d1389200e102826905e91ed651483448f2720143e783b50df91c6e40c86348e0f1de41e386f08d7f1c1c1e387be8d7b1af444386f68d7b0ec41e386fa8d6b1ad437e83c70f691ad61e286af87861bda354c02506e2015a350c0c502a11a7e53c896a8197032c13d469d817a0b1c13e4699859209e234bc01d00ad031e0fd820b04ed022604480c700bd09de46f827700891a262e185bd07ba0fa42d8865e8d0f1c24096871c8197032c00346718a060d12324c5b51299191e32486468c4b192431246118c92184219ec6710679184e33886128d071a84343460f8d42183a32ac6af1259187632a861c8c43195431045898d521622331c6b50cc518fe35a863e8ce71a6434b466d8d321a0a1e6c6bf0799162634f85888cc71a742c444d98d12136222ec67308b90f3633683cc867b198c19e45ab897e16aa359c26111a51a9e2cd88b68d37166c45d41ad898206b233fc509133119de24c89548cd3089449f463d8996242a319c25d11ad18c601488a88c5712b44074413898a28320e2c1df10d506c6209880281af078c0d840bf81ae25da007c6d5014e02fc00781c48bab0dbc02242298a5221920e2c833077a0ee41d481c507ce2a4c461878d0f261e4411484750f3a16bc2cc80c30b7e088435987750d6a097c04986a5049e02cc4088479804619aa23ac5ef04eb108422741c5872e1c443568a930caa0e24318885a801f1b5405f800f038a0acc17d82f504ba0f0453286e90dd617dc2f782a507ce1c0c38384b50b5e166454685ac838b003c05f86d50782299437483e7115d003e36a800f04be0acc17a400f817e1b5405381c5001e16bc1de83b9075209d4387877d0ef21dfc15283e700ce030c11485bf0b0e1e1435986b70d6a1aa435286690b5a18dc1c7849510021cac1808461863a274213ac5af0442030c36441c58afa15e42cf870f01870f9c33f400f8daa02fc053837f0b72089c0e283bd07720ea400780c314fe17bc38d877f0fbe1cdc1528221131d030e3c487f504422a2a007c26905ea030c46f82b900461efc3ec80b3016a0dbc0468087001e015a0e2c1c5077a0ee43df87e3045317dc45a41c58bda29fa05fc0bf034f0f04363419b803a063a07ac06101b9030e17f82f5057217e205fc6d5014e16e405f825f05fe0bd415582bf05660aec15e866b006a280c06f806b00ea033c19f834310b2001c27185d5018617dc28d895b039a048c07a819b12d61af4396879d0f321e5c31b85af0a52067e35388970b99066e23a848e81eb008c4a040c38daa11e405fc6d5014e08a417d82f504d2260c2f785f7038a1b4413a89b9044202fc0cd82b10dcd02fe3968799096a18dc31586ad017e195430e8174817f049c09681d71342073c3ca8037017e037403580a3000e067c0d3804501ea0d1205fc0bf0186011213ac9b909c609d44dc87890f0a1cac3ba85af08c218da13ac4e30c7a18cc13a86d28c6708843ce85b5051a18cc2de463d8fea09d43cc40f5883e03d213ac2b10d79071613a81c48c5700d450181d700c2049c4814629895e12d43f340bf817e02ec1a2800712b6118e0d381ce8187068c0cf83450186001a230c28d12e50e06292848284eb24bc47280e084531b5405382ab04ea205448c89b90452260c49a8463135e088c0cdc5b50cee1af414685b50446216c31386290c561afc35a86a90c7a1a6c35286b704e609c42d688eb016e066c1c080dd039e16240358a9108c218dc54a49af84ea1b4a231c9b9055617dc45a8463044616d433b85b510b60ef4313844f123a1efa231c5f7116a118a49ac2750556138c36986bd844616d414685bd0d761954318885b0cef0a34030838901ba23ac05b86bb04e6190e32a86428453205448c89b904ea0aac13482ff07721b742fb82290cee018406e80b701da0b640f081cf024e04fc35e82230b6a0a34139862304551af63ce87990f2a13bc25385ad151e1a941c68a328cef09d440a891904d20bfc1dc86dd0bee08a42dc8a6f007226e454b826903c2073c093813f0cee088c2da885b129a189c314862b077a1afc35a86a90d361a9435b85ad11d612541c089350b1200a423087b68cef1dd43cc8795094e240a114c5b914de00e44dc82ab09c6072c543806101ba)) (q (ReplayFast.packedGroup 6 0x2c0624e84ab0fd9251e39c873d092e1cea25bc22117862642258c0c705ad12a625887290e621ce439e829909522fa441c82328963251c25884ab096e1eda258c7e709621eea4a3c9470ede0a644b18232928f2fac30c8b010ec6251c3db4beb903223445f4876b053208ca5f4c4ef08e523963d5879f0f5a1e9c39784b109de26dc47248c185c223045814be78af216f25f2c819109a24f41164be3818a247a5f0c4b50cf2224c236857b0c6d2f7e15c827897bb15d41a8856e97b719c40e94bd9906e19da5ebc0c501bd2f5628085c683570ad40d5827897a7029c3bd4bd1818a09ea5e7c1110062038251fc2ff05f2076c0268a3e941f01b40878a0e979b1fac1578780979713dc1f085c297932e84126812503c20b525e3c13716292f160988a10953712740968607106e28342718a9b0aed2f0e305867c912b169444a46718a2619c25e0c1a90a0614bc27043d5818a0f52291c269004602aa219c5a10865147628e83410a452d362628b4c928f0a644a349558942255258cc003163127ce14989f295e3167c2d64adf897e2b7a46ac22315e1118e28384628337081c0cd449b893623525c4c5ed17111d5e46b87568d3f1a7c4dc40e3807e038a5a2c4c316890226037808888c704e42314bbf81c2037401b80c1000d2ef60918168977712840fa817297730f3c215461b8c3608aa5dbc61d02e52ed60d4827e8cf719ec2e04bb390ba170a5d8c09d0165251e2778946975305745d44baf856609320cdc13d03352eb60ae8bab898e23125d4c4c109212e9e335895f00892e960ac82c504992e8e09784f117092c965b18b2497072e0c3824ba184a203c41264b9f8e0a1bbc14c86f4846313c4097823117092e7620283f306892e6e33d85c2843b06445ba821c95d313bc5748b86973304f40cc4b9782ba09425cac4f5129d026e02e809a972708443354445863a273c2228398972305140cc4b338b5e13bc5994b8f853a23b21aac35506352cc62778b31170d2e3617a81eb01b12e2e15982f697130b0429c85dc970f13bc5c2c457092e11b25c1c84d11d92e0629486b11086115c24b848281d700a40cc4027804e066204dc0eb01351ae6297849288671ae433986b11132125c29489330866172a5bfc16304a12df601680b296f702bc00480b296f3003418d4b77800200140a64b75832201340ca4b738686137c13f805d01992dc603380630df127260ed89c896df0a9414b87ac96db16bc4f84b6b9032213411585830b812da614c8b6783ea0b825b2c79d05261c920f2c1e103ca04925b1c5b109d216f25b0c26916bf08440ff866b008a094e047825296bb022c45f4b5b822e19aa593c9d311d90f761ee8b2696b304bc27c897b0b0616f257fcaff0d452d5e411894e91e323c40bc4b55927a08aa47cc26111f1298e18e8a6296a701f40034b5184c2023c0594b4f816a03940584b4d84c205740cb80b5016203944b748f782ba098412645e58bca23da5a5c57b0b0a12bc096897f0b5923fe2f888fe969308ac2c2846e968f04b423941b383ae073428181b281b3044406c4b458a5e273a5a1c52f091d2b4e25a8ad302ba1cb2569c4b3094e2b4a56fc99315be273a5a0c2bf05f20bdc590865a967f10842f585da967b166c25285ac967723c40ba4b398d4621041204b3783da065a59ac2090add13b62d884ed0b792cce24b852a966319ec4a74a7d91a211aa295c9350a5229f2221c2af0b4a16bc110829910c6110c59786350d761b1440c85bd0b7e17345028b0310e60d2c29583c906792cbe110860b0475234e2d2848d0a4a234c4314b2d80f20e4a595c89912692ca61ec8b278b6616fa592c5bf0b7a0d2c1ec865e964715fc235495589de04b44aa4b2181ca093a58fc46b0afe16ea4a3c12d08e6251c5744b1d825a05ca273c4e70b6216f258dc0090026065258cc13d006e075c0e684dd89ba06ca039c0730106001a58bc39d04a2079407982d48453125c2d08228962b051c0034b13929e0abc4294b11853a0b82587c16304a92c361a9831a90d321a449a4b0b825205e2584c07b000d0b7e15582de960f15dc2b681dd0a8d28360968a0c960b13c42aa4b038442217a4e0c3f506891c6e38d823e915f07bc457444383ea0abc4e08442916701f4459488f911e24d2580c1f511c92bfe421848495fb1dd42da878695f70a64143875e95f319cc328492392462bde060827a92df08544b748958442225257ac36d06752416482822c95e70fac20e844e95e3018c145822c95df160c2e64ad584be19ac126824f02ca215a275c4eb15a92bb612d8250950b04ac0f884f113690dae107836b1509227644e85c295d72b8427c8ae9906e1ae42de489b8b7a226c2a94ae789de04b42de8ae590ba08aa571c20d05fd2b8627c899895bf079c0b34add812e23ba56dc50b15b313fc1a24ad78a4a172a56ac45913312b4e3ca89930f192b462998572959f16d4149887e959b08340074acb800e00dc0704ac982c6123a563c287051a1d82562c2ad14091a2e15885cc8bef17dc36e44fd824e05d219ec4fd067a1a2a561c1ed0aa92b061e387b0957f0afc1274abd87ca13cc2dd4abb8b3e26e42f7877e957308fc3684ab787821b624e8c9d10d592ad615f8926956720f41704ab184ae2a5617f8a9505f1006601b8018955f164c3f44aad80720d7a555c037000d) (ReplayFast.packedGroup 6 0x4e42218b310d96165407e8bdb10e23014092812703a6138c314858d036a0344214876b086a1dcc5ef86990ec21d740fa88f115e110d615585c90b3212a42fd876117c22a3c0fa88610d2a1b0c1eb855901ee28141b08435082a11443b444a98b3216bc155826f05b62f844ae8a8f13921b0c35282a9140a173446886450792149c5f483490c0510a65f181a5039604e42218b310d9603f45ed8871180a049409381d309c618a42148abb12ba2a3c35686a507ae221446886d50566237c08880e100c2240c11787810b0a17fa214c4431662072c36581a517c604e44388c05024a049c07e8bdb03a6138c31482ab085212a434c88510f4e1e045b4883d15e1214657c86d489531fac57c87ae88532f7c15988df13721e2408887db0392240a136c819109a26cc2dd81c980c20f5c07040fd834a110c602812510e22cc40e586cb0b1a16545f1813903da031c0e488dd03b6247c07680451276015407e8629024a049c155826d01c20f5c202842910660d12214c42910a212a43b587eb16d220f44ae48518ede1fd414c85af10a20b82254c4ef151e2dac3b944298f5e1e9c3d5835f89de2a3a136c0ed024a049c002806100f202fc1368833068a0d7c180830909522392136c26d05ae17ec44f845508520c7435a40fd90e2076c0e588dd123e03b40228055127606942218c05024a072406381ed05562cc4365858d0b2a2f8c09c87e90f5a1fcc2578c070d3217ec3fb859912ba218435186ad0d56226420186731516038403c80fd08aa1f82545c3fb080a1f841a28aa91515301e2c681a510e2072c46e891f01da110c59886cb17c604e43f484af0b2a1dc460281250392049c25887871066240c1a28061080a0382602c8710556110c59881cb0d9616545f181a50272047c0b181cd03aa07b4271891f01da24ec6028c070fce1e0425a88178b3e205c5784c07895e04b40b986170c32181c42088d10d5611b42c2857b047618dc3c24c058ed61d74601c4af1803167c59ccb390b592ff622886dc93d318744f44b5785321dda0e5c1cb10e12cc60ab8bc495770a644e4497f95e208844bf49c996ae2572221c44310e1221e4088a128bff074c0e684e3024e11b2221c1cb0b1a110c4e4888717c6069409c85950bfe074c0e68bdb09c6049c250891105662f7c2fc842d07f603840308b311576300c60087870f0a1e045fe86369803240c3b5876f0ee22cf45fec821170d2cc639489030e5517fe44381a50b1a23740ed80c7123e03b4460804500aa17fc2fd83fb102927260e58a13040e076c598891e910f072c48f80ed110e272450948878b2a072c2c688c117c6069409c84a1110e049c0e681ed018e294c329c2ab17861ca439f873b0e5e0a642cd865305c12f0e15586cf025a2ff43f44a538e7a294c3b748878b2a072c2c68443123e23040768be3034a04e4155888709c6074c0f680c717861cf43f9876f0f561fb414c8ab316792f0e5f181a5039604e42ca84e303a6031c1558bc30ed61fa439c8bfd8f4e1f9414c8b3d107a2d9a5e1cbe3034a072c09c8595123e230427181d301da076c022805509420aac277873f0ee21fbc59e84570d461a9442088d114ee11bc3c383010d3215142708345080a0d7a443c58d12222714443491185562ff416484a112221ce439e873b0e562e144108af0922324445e18bf50f552f0e2508bc307ae03840308c0318021dbc481878498071db4481878298032cf435686a5080623445b48b850ed52446488873e97fb12844a3896b17f21fcc3f487ef11e62e125fcc96b17f21f9c3f68bfb8b5a208433b4bf9938e1f943b687a915f32da45f0864e938f2fe43d78bef0ee5221e250858d05662f7c46f82ff04d601e450183d712d61f6c3f987e90fde1a9c4108b848fb716b435288d1109a16ec2bf85af08da1faa221cbe3034a072c09c859511ba221c0e981cd17b6138c0938437938e03dc1558443059624a41648813021610dc39b83c50dd510de21b87df078a1c0a21bc4370fca1ea43c1859f17f510de60084a112aa2be40fa8bc3086e1f6a221c4a101ee0aac4a38bfd0886204a5fec9470942039c07b82ab17fa042c0228443858a2444601844317f21db43d4878305322c4a601c7f518061fda5fec94718022ff43fa8c038f5e1dcc5f787f098031f845ffc3c50e092ff64a384a10dc62fe43f287a912d62fee0fa886097f316bc49a852b0d8207d44688b870f4d251e39487390e7e1cf43a0873b128e1cba5fbc3fb08992fd64aa87a888871fd43b784430f552be64aa81f50fb6156457c80fc92ab1d843d38777096e2552488c7ad0fe607d44884bf38fca1db44d9878288871fb4221878497e31ce439e874116661cea09cc1390cba07525f7cb690c96193444c88d112aa1fac5f6c5af12692f0e2508bc317d62fb439f81f50fe52fb614c85c30d762214115822113aa1e025f5c76f03ea1ca25e1c91116d61dac39489b50ed92dae14c82e116d61932488c73f0fd226d43f748c1834a09e413f80ed03962f8c49d8bda882f16bc20b40fd81fa0b9a3edc7e10fb61cdc3b4877f0f4a0a6446040fd81fa0b8448886ee839706945f18039006a0d1446f892904fe03b449c82d703ca07a40e584e0910f0694098888704fe0794598c0ed00892c063b789350ed9251e14c8b308963076c25844a1928e2c043f284a10fcd)))) (q (q (q (ReplayFast.packedGroup 6 0x21c210fc16f0a9212845f7843709de1f920e4c1ed086a0aac46e8bf505322da43268819109a08ac11981c9127901461a48be3034a072c09c834510e209fc15580bd110e01440ea81d309c2049c09b81ed018e24ec0ed8525043e09b425085450d3210a42588bf488531fb43c287e708521dba258c43505322da43268651103219cc1158555044213bc3c044358ed61db427789b484db01440d2827f017a17fc258421f834a2f8c13f80bd039601440e9893b018e075409b888710e20d2409c872f0e7a10f43b4872880a3072c0d28be304fe02f4443887105560d2409c8051043e09b439c872f018e2f7c15a81cd0e821cec093843484db072c0d2826d026e073406380510da909b60e581a517c60d1413f80bd110e140c028821f0fe204e43c4826c8fe32f8c0d281cb0272128425582b50f4d1e2609381cd018e1e9c096876084db087c02884e317c621c41558349034a072c09c826d0ec21da43d489c70d322552136c21f17c6138c0e581a510e20aac1a48139018e2f7c15a82b304da237a25bc7830f1210d65c385af165619d2136c26d0ed61e043f287eb14ee16bc447426d822209b45c286e084db19d444c826d0eda2fb43b9426d8cfa221433a82430f061fc45f985af04d9090e44c884114ee2fb43c4421f80a22f8c1a2850309c6072c0d2827f017a221c43882ab02721f9c3d580c7056a0acc0e684a10fda1e14093813708ae1dbc25b846c80a32f8c1a2850309c6072c0d2827f017a221c438813905b601443f3873d043e18a41218137039a07b40b986190c0e2344355896508d9090e5f181a5039604e431482ab06921dbc21a87690b922fe210fcbe310e206940e58127039a23741a2827f017a221c16d8503043e0154092813900a2294c1a4873d01fa1f2415585b912221a640b182430fea17ec3f682350b5e166405f83b9167a1f7c351891d08a124460d281cb17c60d1413f80bd110e140c438813900a21f9c39e82ab18061e12028c1cb034a09fc05e888700a21b2a3edc6a30d3f210411c443d8e721cec21e8127026e2e1c394867d053222145748583045510f615581a5039a04940f281ed02d61a645f8443988722fbc3b58b330ee510e63f2812d0ed910de16d89c70fca2be43b640518fb60b6c5f183450a06138c0e581a504fe02f44438871069216e407e813900a2244421b88dd0879014628184a105b6138c0d2827f017a0aac2dc8137039a049410f81e500a201540b58699048617ec11a80bf03ea000c002869f0b5a1ab435584030ce60b9c2ac8455137a2a3c21c86dc937b1f341dc87e292232f0c48847db90e20aac120c7db048217fc3684903856a2cc40e581a5137a087c3b48902843f073409281d9043d26f62ff82b5008200fc4bfc2d710e1240e09b86ce848307d425589bd047309042be82388fb72f8c0d281cb02721b7a3b4c5ff056a0d245f181a5039604e43ed8903024e04b40ea87a70f02138c14c822110661da2481c1a517c6072c09c8349056a17fc3ed88c1107a240a48fc62d105620dc35b8988907b0a64314897f0f0a20f43c04903856a1b52472c0a70f411f6e59886ca8ed307340f682e10c961934420884d17ce08ea2ffcbe3034a058c092813703960d242dc80fd0272165a254c163161e028c12642b5856a0acc43842b5834a072c07e83491662031c0e68137056a0b6c2548733001e1ca2254c769095206940e58be3027203f41a480c7039a04dc5ed82b5024e074c2718bdf05b606d413780d10bfe1dac3b287730eba12ac2d287db0c6e27241ed83e50d4a0aa4468864509ca180a2ffc5ff001e1dea3b4c4a917c606940638b310396073409b8bdb0272049c3b7873d0f0a17fe3148902895306940e58be3027203f41a48b31018e073409b8bdb0ed20ad45ef82db00c2038443885ff11ca12a43e480a70edd239616d889f8e66029c39445ff85b61f14053876a89530aac0e6812703a6138c0da80d1095617fc25487728bff018407082db17a609b6255806101c20f5c0e984e30b7609b435b86350cf220542ff476997be15e42bf85af0fea1fac3a084ab0bfe2344352863688170ad407e8003000a06940e580c7039a04dc5f183490b72102c0708085100a0184598812705b604e444f876911471ccc25787c4913f227c3b4c3b9001e1da244fc76512061dea205c35b08150ad606c82b510e10eee36383bb0db1214657c8833855621c22d1c5a30ecd12c60d281cb03a62f8c1a28871106612c241ec4ef04f20aac428481786b2037a40ac5850af608ea221c843045110a64c288a314ed0d261a488c10dc50d265f181a5039604e41a4869904f20aac166888708521fa439c878111ae12d42cf8af103aa1a8c09b884110c61daa214c349034a09e449481cb059a221c155869901fa2f8c25386e511ae07540e98127026e07b446e805508521ca440b872a8853129c4f486ad15e21dec1dc877f080220521a4cbe3034a072c21486e7088612d40f68349024e23c44ae4443869204c4365434997c606940e5834903a910a60e9834991ae1b9207ec58d0dca2f8c0d281cb0272110c59886cb0b2a03f45ed8871180a049409381d309c618a4155847d08521dbc3f384350b9216bc2cc85ad0fb61a8c352889911a228142e685ff168e0f2422c83490a5910d63b7862905561fd434c88170f0910a65f181a50396) (ReplayFast.packedGroup 6 0x166c2cf80a70fee0afc46487830ef610841f5885590aa14ec2ed42758f1227a44bf85ef11c20afc1608275119123863c489e90fee25fa433c3c10f8d09d643382748fef17bc49383bf8b3a1b6a117c3c10f8101964f4878913c21fdc2f7859d0b3e29ec2cf85ef00ca10842c68927057e0b0c160877b077e219c0228a470ef101962ce85ef0af615f43e888e1025a12bc1fe858d0f820194117862d106e260423647f78b321fdc2c68a5293c3298c1e08a7891c317bc2ce859b11921f4c15f88e113c228f253cc5ef0b3e167453c8a7b8f0e2ad43eb4a798bde167c53c858d124e0afc3bd4a798b3a29fa531c5990b161fda529c3c10f99260627185c68d0f1a1c4c04a13897212bc3db49f78b3a23244fb87d49207240c2df49f78bda14d44704901863a27da3c4c78913d225fc2ce873508420e6448083c70e611e262ce859b13d225fc1e387890f521e8c531879e8f130f1c1e0859d0b3627a44bf8a5314261ec43d987b90f121eec29a8b3e8f131e242c887b6942725fc4f48a5305320f042ce859b0af215f45098421151629e42f5836d0896114c1eb80f70b7e1aec35b8403110a224c174822d03da018c53d839707f61f1a545c78914c62a263e385910fc9284e14c859d0f82284c2c887890fa1294e1e383c114a61ec42c687bc94a70f042ce859b14a629fc531858d0f8d29fe2c687c09427166c2ce8a7906da17ac2be87d31432284c3e884e3025a12bc48fc91f045529e63ea8a630fd9294e3f78a630fad28662c887c0942714d4261856c93ef130c4fb49ef86220e4a4f4c3c50db90f561ea8344938f12e425a87ba8e6f0f1439b49bd8a1e0d942b64793813e1e4a4dac309068925fe2cc86e692e715e44e14965968223824aac5790afa2b9a3f1c7e308021c924a3c301120524fe1038938922314d4247490387ae0e4a479ca5513ca1c9a460c57913e120ee41d822a91771fbc14c87a8911f2d5c3c348878ba60e72430c90d0f5a0a8c3a4485196de1c8c14c8712907b27bc3fb400d827a064c0068009072520ce0f68198902f286411547f997820d12123c31d073e091c24847f18af61fc23fac4ab08d91fc627884ab13311f7e18980068fbb130c1b683308f5715f453c82e88f1315e42be829915cd1cf618783928d3b1f2c5ce87228d330ab414082e28ca7019c4f34651852a1fe230dc2a1106917fe102800e8aa315441704545894e2bc2295c59b104d13ce27983e90b8512de27a85bc8963097c08682f4893700dc03a80e0887b0f5c3a844398246059a21bc899140910a6094823286b710042e342b585660be20bac12d02e909de22b8845093509b614c894e848712645fd424197b218b210fc5c905ad0726112893f109616b209cc9731679049624f859b11e62e8a063c221045502a65d08ba50089014604285ff034a072c02880a904f20aac16680c7024a07240d2808516620ad413c86cb0556090436a4125834a072c0288279059a031c0428b3117c604e40b58a8917c606940e58139010a2cc40288279059a031c0b582ab04821fc2054c0850ed217fc15a8b3100a22f8c0d281cb027202a407e8137039a0754092851303b229fc4bf416b8c521cf207ec76b095e1ca2054c0a90a92240c04240a9810a1da42ff82b5034a072c02886cf026e075428987850fea1eac1578c00810b06940e58051010a1a7406388330151031e49d851303a502a60e581a5010a1a74443869900a20d041a485b901fa2f8c09c84a10a8202a40638137039a07540f684e306b20d442fd824302d61f243f687f50b4216b41dc86ad0fbe100c22a80f705cd05ae0b587eb0f9a25ac43080f701c2115403b8a6482d716bc29587e50f8e25ac43083b901ee11543ee40c78b7205ac4a380c709c6074c0f6821f04871e9c3d487af16661eaa10fc6e309de087c3b5416b824e294c0e681ed04da10e43c440c7894216e45fc894681530acc054408580a20d041a480fd00062f8c0d281cb027200140b580c717be284c0e981cd06b6138c2898351024e04dc2a080a90556237c088805701c20184042802504861e1425b8780848710a425082770ed61f9c3f28221045e090c313427784ee1dbc3b687730a522e142d385af117619d213bc9b30c4e18b4420883714ee11cc3e383030f7102a60d281cb018e073409b811f00a2074c1a8835b01fa000c0028b8d03d609dc06c805701c202a4042442989421d0439c873b0e7a168422b8529108e2e120b5c05106922f8c0d281cb027205ac438842911ba10dc098888703aa02f440b443782d61b2a214c1a51426074c3978513087a1cf2136c1ed12762fc20b5c16b04da21c20b5c16b00a20d245f181a5039604e40e981cd0a26049c09b87ab107a1dba136c16b02de01445f181a5039604e40f688dd04da10a40ea84e306b2144c07087e70fda01dc52989b4885307b4155816b17c606940e58139024e04dc460842884db23740f682ab02d6014407e800317c606940e58139000a09b40ea8127026e0214214843581b602f449d426d855605bc28984a1039330043c2416b82de06940e581c9026e073409281d902d507265f181a5039604e40e483490f1205bc2a481f5094216e4329827883932f8c0d281cb02720d240e481d309c609b40fa843510a20a643c087e50442186c5dd426d90662fd20e4cbe3034a072c09c83490392)) (q (ReplayFast.packedGroup 6 0x594162825487bf0a5c11943d584b205740998bc8877f00342d18772801b00342cd86e082a322fc058807d11ce001a006c59f0da21ebc1df8093040e003206cc19b000d003600686ca80370f0c398400d87aa054400d897f01b217bc16d859f001a232437887870842046c23a80a70ef62bcc42a43d5803625fc15f800d0b3a03642f783d504be046c17c43d58bde0afc5394151803625fc06c85ef0b3e00340a888c90de2108408d83d508a6113c29d834f1039054600d80d912fe17bc2ce800d057e249c2f286fa81b303642cf86d081b3036400d897f057e17a40d8859d07be1f5c2bc81510afa006c4bf89f715ce0eb62c887d082a303642ce801b07be25fc15f85e90fae28f415282a30e321d3c086880481b30f7c00d897f0b3e167400686fb0de21bf438280d902a21bfc4aa870312021aba0a8c00d0b220eb206cc2bf05b60a3415282a30de61ba437686a102a2102c5148af712560d1405e8007127203644e2800f0fee1be22f4c0930e410f7e4bf801b0b3e0f7c2f2877f0b1a0ee43bd45e584be17a21efc00d0b1a0eb653286f88037167c3d7801b0da225fc51c83be80371ebc4bf859f0b3a15e42be87e30bca1e8c3bb87a50f4e024c257812d0d0e1eb400d822b075a20ac18086b70b7e0f5c1ef83e30f422cb4389401b8eee214400e886105921da400d46878bca1e942c683b90f4117964c185e480372bdc00d80068bcb17943f187af02de25fc2cf85790afa1f0c3e787ed0f021dec3bf8787095e04b411583ad10560c0435b88c10b7e1a5c34347ed8dba05bc2be89590fda219c34383c30afa1edc3de812d15ca2302433c0790786284c2bc857d0f6e1ef4096822b075a20ac18086b712051f3e14c82971302223c428801d10c201e41648a290d3a25223e1c5b90bca167c3e187cf107b1e243bd47c38b1a1f0a3e7c7af12b20f0c2c687b08bcb1f8c3d7859d0fa206c409684af0b3a1f3c2bc857d0bca1f5c14c822b075a20ac18086b7118216fc38c869787ae2cb22f2c12d095e23244bf859d0afa20f411583ad10560c04327868d0e3203ec34b82e303ea0aac2f287d4907b0a5c14a82810e321d3c3c88079080e25223f1c9830fc5006e49c80750036204e08580ac8fc71ebc2cf87e30b221dec3e189590fdb0f0c3d847e38b3a28623d7c00d0d8d083e10789388f5705745b047a9842e15da3cec15d16c2065a3c9c9d30b791d6e04989148e4b009405a4707898a2cd235fc2ab05c5006603a80188d1b101c596420f841e042c34646b394921aca1dbc155120d0eb62bd857d12890e961d683a5076e1eca1d6c7c1075a1ec235ac02500891a5e14b80fb0f55081e1308b968133149424589dd0ba1025e26b852c80cb21343a8400d8d6a00342cd859f0d2e17bc0328793156a1e0a032c59f00ca003434b86b50bde027c04c8421012e081a04cc09911911a5e2ce80650b32027c4dc896b0fb22eb435f409982ba0afc12e824c812f0afc2ef400d812e166c43380970b36167c3c186b512d61e4c210806507320e741908099001a17ac267836d12de112c1f58a60801b025c35a859b0b1a1fbc34b87e5001a15ec2be87ed0ffa25cc27786bb0d6e221433c822d08d60184031830113c61c7a34bc0970b36164443343d58bce176a04bc0971372027c35a859f1192081e2108399063a1c1a04bc20700ca057404b422f92f21f02103c591045e081c032815d001a0f545d6851f878e1b5a1eac59d0d6a01942bd857d0fae1f441b485350faa129c4b984ef0d761adc4428679112608b4235806100c60c044f1839686d3254c2494245878e1ef2117c5990b3a1f64032815d013e2eac35f420780ca05742c68097812e2eac04dc3c11581025e2ce822e801b003404b859b14bd025e006896b0f261ad42cd87a911760a042f387970592249a006c00d012e167c4474097801a26e435a8065013e179c2cf809b0eee108414b82950502176c38787450eea14ec200835b0a320f52006c6b500ca166404f8369107a026c00e82c900190076113801d158e0a643c5401d93c21eb2006c85110c200344c08421044e178c29d853f102600745638299001e24fc3c5401d90c221443d682810f36248c49c827b006e007410380c512ca015a006c421073205741ce8097013200342f182cf14920914409820703362fdc003804f124100361fd853f09120114409820717ee003402780070262064a1b4c6b500ca166404f82270d2e179c04d84210b1a249c2ed82c90a7614d422882cf0592179c1b48a4888a3238414b82810e210da620088130b8e162c228836900aa012428f80e101be2c645464697885a1ebc14b829505021c943f1875b0f3a2cc449c8113040e00d406f80c50182001c09e86970cfe25961b483448bd317a44b24a3d8fae0a343c849e98f960a343c749e185021e6a4c0c7a105321f2a470c78b05161c4a04dc59d01361e8a3c9c59b0b3a1f4a35ac59b0dc2167c368879300ca027c5d686b491ab2f741a2409b8b3a166c46487d302ba026a3a0c7410fce12b43dd47898b1a1e1a3a0c4b3094e1eda1f8c37f07e21a7239bc9b50661026e14087910592026c13d46258cca18940fb409b81360952032c5990f1201943a0859d0b3e1cd439582bf0e6e17bc493473780ca1cda3fbc083080a2f3a13ac8d50da501963c482db13d201944bf85ef04ea) (ReplayFast.packedGroup 6 0x2bbc11d44a9895216b200cc02100311c66334875e8d4301ac35046fd853e1bf238bc06710691bf64298750862f004418b46a1811a24c234ec29511861f8a16bc0e705ad1a360f78b108caf1a8c2e9c841157112a615787da882f0abc1568774848f04c432b41b1825e08ca01dc03b0dcd00661898149003100ee123803b04c206c400f80230b2a105c0ae8aed015211be04583d5000d105e01d81b100520c8420b41b1848e16540d8430f84c20c3c19b88cb04c211ba0d8c03b04c2091c18781b104c2024c02588e71611105e4d881b0861f01b404580b0848f1b7436a803b082e091c01d85d3064612a40d883af100e22ec3e9871900520c3c35b87d111261a6a254c2470ba60c8c01d8261075e06c440387d70ece1f4c03c8029061e16bc14c8407169e1f4425484990faa1a0627788268ba700ec1308093009626c447383210052020445f8b52848f174c12345e98982233c47c45d38076105e463843c848f162c2c68247082d12a601484cf12de2584513430f861e133419b447592de065a237c3b70fbd091e123843188ae126457f85ac882f0ee43e24407811601ac05843ad875e1f420afc5830afe20ea04cc051000d00ee36e86d50d96057c01d809904b601b403d807f048e06c404985e88133057c01d81cb080e0ee41e183af0b5a1254257841700f20e5c04c876d0ece25643b1409981f601e442886e1075a01bc03e8093073e001c1ce8415159212a404c82ab0d01105e0d8868d0f8d101e35686a508de100c426808100f201f403787230dc21c3400382990ea212a4155843108e9091e1dc87c682bf1b2c0af824703620ebc2d684af0759091e0af83c3077200ec04984070b5a091c47787b082bf057c2e9825b0096163c35188990dfa0ee42ca8417055a1e3a2e9c6a5109a1ab420186a31132057c2e9869d0e2e15f435047178ba616340d8469d8ebe26bc3b345d38d4622640af8093039615f41dc86d9073a10542e9875f158a1dc234bc3c30dad174e3568403110a1a8c44c85d30b221da434e45d38d4a21343a886e482bf057c12d804b0b2a06c20afc03b02be174c1dc83af0b5a101c25786d9075a091e24a824700951a364ac87b08ba7072c237c6a5109a11bc3e7877088df1a9442682970d19091e12385911425101e2d684af07722a220afc3af02be1b22194cb4b08dd057e36d893701261f0c2058045021602b4023888701b500ee36e86d502be020401d832900c201fc03c84070ee603ec1d7879114661d9a142c2850fd9101e0498b17049d0ca60af808106fe00ec0e585fd0096165436783290d2d057e040871700f201fc01d847d0396057c2e983af0e6a1c644118b3c82bf024c12887f7073a057c5de840690ab115c24e8ae08e331f5c5b687188e2f00ec025843c8e270ebc3e040a387721d92040c3b90db1012e04980b1015e012c46d403b8daa0ee412d803b0e26028c38b87650ebe01e42db82ad075e1c343b380810c9624741ce471780c21c5c3968733146601e407d87088e2f018459e86ad110a204a389c03b0772096c38987290eca1d7c15683af0ece024c1ce858d082a2cf43b8840f14091c4e01d83b9039617f43658329803a2cf436c871301260ca2389c6a5109a1ab420186a311321a8637e87690ea10ca659e86a5109a1ab444284030d46226435584a508fa0e7c190859110f21a743a883d70e260e4c3ca879906520c9c54d469d8f361fa434cc12d12ad1a5e1d7873483970ee4042c58d0db100ee12d86cf0d960ee423e84a5167a1ab4352861d109a00ec05180850d3211f42528b3d0d5a18740428403039610f22e9c3af1175072e2e981cb01f60b8c15581688ba70a5414b870b0e2e01f40378007073a0694203c5d304fd021603c89d9010a1a5c3a6403b8076024c21e403b967a1a94426803b080e1a6642886c90d1b2db437244758d5a100c3518899140a0b8c07d8722880f00ec2528b3d0d5a100c30e86970772101c21ec3af0db5101e23e86cd125605a415582c7073e0c8435a80ad01ee0b8c14b81cb8b1a1c5a01dcb3d077211f401d8b3d0396101c51486d90d4a21343468475087a1a8223ac0d108ea1f2a346c0d10532260423ac69d0d41101e59e86a5109a1ab420186a311320aac372829910aa1d420e5cb3d0d5a187448086cc80771ab420183af0f8606c434c880708ea1a3420380ad06220c240708025000e072c01d47c391c21f0c0b4481393ce1b4a3e1c2c7058a011435a88128d3303dc08587c30d321d3c49c8790920307bc09481708f870a543e148798a5221e2470c321136122ee3b382970e31219e38b874d00ee252242aca05086310c41714773872e103c3b947f784a2263c1274255835213820b4c16904aa048c13c408181f6020417187ed88a21d7a3f1c29503de0b820b4c25504f2077c0b447cf8b5e0a7c4f847c383de0ba23d7c06d1611105e20b83b90f810366130815d05360a143a180d90ebd1e96130815d052e0a54228870b01b309445e280d901511dfe130815d0052131c0cb81ed13560b8206cc08b01b11dce38c89af0e211da63698713855a1a642188a048dfb1f5c4d7879a8d5f183c03446a180f2252234bc1ef16151a1e14086d28bd32dfc00345e5921a1dc414e87428b471ca414c873e8afb2bec00e8770805b00fc07380ab001600b2296c52d0b9511d604589308817))) (q (q (ReplayFast.packedGroup 6 0x6448e87fb0e02098424f84a71522019c55e82e10c9a26a440c82c7058a08cc022887d024e008c55a8b74957b07b44ffc58b04c212543fe89ff0e81087613082db036a194432689a910320b1c1628233008a21f40938023043a2ad612480b29553162c3b54a9184c224741d489a9058e0b14022887d004602cc0498a538b1e1d9a380c49f094e1c020cfc01914be1b1c4ee8a53052e163c06c85ad033e1db2529c01914be1b1c4ee82610b5a1a8c35688990806221417081ed03e62a340338233045a049c2c189350d9a24ac52986e1058e05740228023031d2a362c786ce9513163c3774a5f855e297c3684a7f95ee21c424d4a5f948e0aac5294a5d84c226fc38f82291001294e4c586c68937126c0034a4780321fec4eec8330b59274e20083fd07da1ed438548018b161c723fdc4b5094e162c39c454b923a16b41d4849509661fec400877d0a961de24e0c5ad0752127c3c88ad30f2d262e4d3886987521b6a419c6ad0bf718742eacaa90d95154639a873b12b21cc22a5c02913260c7419c815b0ffe1752273c5ad033f21a435140198dca1b8c2d780190532139c0cf88330a9609b2273c3c1055e006455a86d105560a642a8826d09de26a43a883db09ce16bc55e891d085a127c2d686a311322a4432a866f08330ea420c45518d6e224c2d6849f094e26a2173c6a3108229fa09dc13b0d9900661e085af156a172416d85fb14ba2b8436382e7003209bc0cf88330b7a152e2a5855090671ac435d889908061c462e6854f05c1067e2d785ad1512067a137c2db050e15f43a3871104ce274a00cc2e7123a2b8413784a7096620cc38687430ed61d8c08780510032276454642e7853a0b9a419c2670b262772173c1f313162702137c91d15c216bc2d686a30d4a226442685cd13821494137870d0e86043c02889d914f60f5c1f783ff0b760d14271825484df16bc48e8ae10b5a1a8c44c85cd1512281420a86a5109a270449a88d10d5a100c42082670b2627742778a8f07ae09bc52988150606278c014844f14be03dc385871f05ce04ec263883284df099c2c9826f123a24845d283bd058e21f40228a4713c52a262d686ad08062a244134ae18b5e0a7c43f86b10d761adc44c8403112617341708acb8a9e16b252ecab505560ab41578ae115962972541c02914bd297648e85ad0d4a21344e08a53124216b4352884d129e13bc3518843150626a2490c2db124215f437987110e8e09644e9492182de24841308ae50e1a1d0c0878bd1101e28a44ec8a5c95cb25944aa896a92431bbc37486ed04b204ec4904a538de21d741338a5295c32ad415782ab0b5e21fc35b88930b5a2b2e24f84a713521e04563c5930eb926a61d4870104c2269c12687d382ba1f4a380c3bd0e0225e44d486f68a97192c3278899112617342a585ac8b57024c2d54ab5956a1b8a562c3a90fa92ad655a86ca955312d45544ac180a22b2a55ac1f50c6e12d44e84a5d94ba29ea16ec2ab04b6259409382dc955307d40bb4a9b87ca13dc2dd4815902a11aa546ca79000d2a2e2778b81129d28362718a0c93430ff428c85c686330c64081801712762682539c29f15f61c3421ac051021e276453d83ef07fe29cc1a28007035200dc21a8bda951315341704a7f84721b4253dc051177d29e60608a7301b929de5e8834494e70fbc1ff8768874f024c1d387d682f70e3411940bb82b205ec2ba85770a02151a013c4cf12de009c0ac8190812b025405d805e804f133c4b78027008929960148b4c94c700a445c80b101260c8a172c0f710fa0b940ad8b3694bf043c03b80b494a716bc4e0887f0e8a274c3874355864622e20a0c029099e0db445c85f115ea0c8c51e814106aa0c6c1a08b06947b133c0148195033207644b7887d012202ca51cc023016928ce0f98b04944f02cc0ac887c943321f405949f782ca0b524f8c58f131d1ebe049804b11ce1eba4f1c7b70e2a2e3c4e9874a93c30c8c3ea88b9899e22e24eec71d0ea6274e09d890693830a745ca487f853e21fa4dcc3db0b7d26be009800693571cfc4d3898f87521f5a4c1c457093a26624bfc24f01261cd44b9c661000d0026004801515e925ae4068bc70e4d25964aa823500f6093413c8123000d2556045824e92a7004418a491d8b920b6c48e49458a1a15da490c921046924fe25c81789263078c42c4927863a1df2491c7090e4e24860288070923b0f0448e46478c8e199248ec03b0d8d245632c830687eb0fd45eb490d85321b9216ec2dd02e5241e03b8234920721bc27c8bb2807700ec37349018c4e1ac441a88ef87121d42434c5291086226443448e18262055c0c9403b80761b72467c86f10ba23b201dc6d50102165401d86ce918f1a7c32548c38442030a04cc6a1013122ee4208668910f126443247c38b1e1d7234ec5af055e2cbc11082990f861ab435d86c50d3a16fc4a783c90b5a18dc2e683e509ae12bc19e484b967a212c53b47df84f21f7c13f48798b161d4a429c017000d20ee34f86b08dfb03ec1f186fc8e8f1d641438746900f16543ae442f875e1d3a01dc03b03961b4421786e48fef12bc2d6442f855e0a643e18b2f0d7610bc3a847ed8c6a218a3efc0ed01991f3e048839a8f870abc59786c514090b5e03580c115ee09fc0d481a105ae036c06e803913811dce28087568ed303045da83448477) (ReplayFast.packedGroup 6 0x2f1c3ac4653855e1bf2328c8190fd9190e1b38513155918c627c8b268c27133c47f4589899e25bc48b454b820e2d42273c07d13dd126e43e80ac88df098416382c512de21f40228023141202ca1eac0291172098447c8a3d06450d561308029134e26fc1aa43cb899200841898af4861f14441ad42d7945229da0b1c5a11515012e16d85c900961b2c10e8b4d003e11ba0a3c2db0b92012c05485930a9d02a60ae8b4d004602a2025c07700da01ec3848007098a05741ea813316ea02a2013c39707520ef403b810f015e012c045808f0e6a1ecc4068026826f16bc2cc887f0d621adc1d483bd1132224c2d684950dc204dc025873514ca1eca09bc06d00f625fc15585cd0a4a2b2400340958dca164c363830f02e21b7c2cc85c905b612bc2d686a5109a2e3c37081630d9a1b244838137028e001c49c808b012a27dc576416380ee01b403d870b000e058c09b8bc882e30c3c2cc891d07961c7403b810f046a049c24d875302e21ab42d684b907520b5a0b8c61d03de05c21e5c30f0b32247425785ad0d4a21345c783cb09ce012c2cc84af0b5a1a944268b8f09ce2474364810f046a126c41f44e780ee01b403d870b000e058c09b8a1087971d5438f890700a201dc08783ca861f16bc2cc887f0d6e0ea41de88930b5a12bc2c982d78fca1f443db809300962b745bf8b0880131b1c16b854b0d8e164c16b80b90b32247400c830f09ce11f436587af064600242c485d3894612643db45898d9616642d686a5109a0ef44f1454f8e121ce403b810f171e08d43938a7912d50c3e23e85b70b5e153c3cd400994c6133c004830e89cf139c2a5c54b0e7d139e2c984e68a9f0ea41de854f01261ebc4d68731058a0b1c35a8a188a9f1cd43d9802913c1152e3d789f089cf166443f86b70752224c2d684990e721ebc3e8449b80a20f2e53c8b1485af164c16b43838d46210c48542d78dbe166459e86a3108624b2142c95512722f1a12cc7d701261c1205cc3c1017108b612c89be843b09645cb419f8b32006205cc5990171066e35a833281eb26b412687d30e6902e62a48a5f045a02e40cd891d0a92297c00c86c908021b1c08783830b1e08740cf8221050a16dc14082d70d3e1b14313864301e90b5e2db82810e2108762a48a5f01b20e0a05cc54914be087446386c70b9224742a4801914be02e416d83cb021e100424d84a709ce0b5c43c44e78ca2117224dc549043a297c06c445d8b16163c3b543cb843a152400c819b072e1a8c420858f112a1c3210ec5c9123a152400c8a5f0172066c16d870f0de2087408784010d5a1f0c20186510e8a0b5e16b805109350e0e05c86d08337152452f819b045b192c3278841112608e410ec5ad096a02e42a4822c833702e42a48a5f0336019c14b82e116ce087436286c3110a224c41a822d8de2152c395421d852e019c05c854914be08742a785cd0b0608b41a4c5d30c4d087614b8067017225743568885106a1b420cdc0b90a92297c2a480190f86163c0cf80d98fb6257205cc54914be1b1c06c819b043a192c326864f05de226440c8893069202e414089c08173224c4e085ad0b6e088c54b89e70706129c2e785cd04e6162429383cb0172184c22e43498a9200644e083a90b1e16dc54b83bd0b9e105455a421d83362a24343821c850b129c2c58794843b152452f86c7050a006417081ed13fe152452f891d01b2066c54482e301ee00642d686a30d5a0bbc44286c908021b4c2db822301eb279c07a8272833f129c554419b8d8e0a1413080d90a92297c00c891d0336193c449839712ba043c49b8495093e129c1a48a91052a08745d28061147201120cdc91d0a92006452f86c701b20a14544865103360d2427386cd101e24ac3188401126e067a318c2db0f4a1c7a1a4c261093e129c25983490ea61d2c38587550052101c2f4419f833e01120cdc5490032036452f8a890ca22474363828504c20b8455e85ad0d46210c318865308021b3402886e102ba2524054819b13ad194e130870b14ba1c7c598892b058e01140ae819b13460942318c54914be139a2d5c4b513b90a162a48a4681b31b1c2a48a5f01b216ac142864b0c9a193c44c8819112625741d489c1093e129c25985b70b9e10543188653156b1d9c3b687631027024c1d146318f5e1b843d987d102ba18c2142c6c70b56152400c80d9050a297c17081ed13fe257435688851512019c4094a898a922a3400c45ab8a92006436380d9050a297c54482e10c96193c44c88930b5a0ea44e083bd096a127c25387350b6e1cc439d85ab0e712a262a4801903ea2a243968627103216dc44c86a515961732142c58f05092a262a481f50e5a163c3298bea8fdb16943f640bb82fe02ea187c029061d26a62778be092cb0a8c5ac426f853a09ba432c5a710c911862638460850b0b6c142481f801a207a05dc15d01750c3e2ca830e8f3b09743ce41c98b4a0722137c29f04dd1ebe12d87ae92070a8c481402d81e200b24aac25b12c9219624e88648487166c121493984b62552142c0d10509230614f88c08eb7097c3ad4523822e148a431c00d10c5200600686368e0305bc43d457d85b615f218bc357062d10e60ef8438869316e44008401069224e40cfc9d91405036600c819f0e020a5c4d48a890b1e127c06c876c935312d43fdc58f0e511c060cf849514be)) (q (ReplayFast.packedGroup 6 0xb14163804506e6008c518803500621d640a784cf10f1061e05c829908320b8417180ff83ee061c07f417b8fc6051c39184350eb1051e257829902f61d4207ac5ad092a126425784ad0752051c13080f4828f1cec3988735063a0db41078a06804f009c36740f588de03d2013c1370d8e166400c828504b6025400481470d6e224c0134147812a096c2cc801905aa051c39187ef00ee02a20a3c25b028d0b562a7873e826f1b1c2cc8071050a04dc3f485af10fe0ea435887d11132024c2e7821d882a0e7209bc2db06aa04dc00e835a826f166409b87710ebe16bc18c8ace826f166400c85c905b6096c04a8009026e1fbc39f821d045a023c20982d486ab0d5414b835b88d21b921aac59906061dc42d7887f06330ea41de86b10d6e226444985cf0b5a105424c8ab48607166400c825b012a002409b873f0fde1314237822c80e31b6415780710da105c618e88b880e30ab436986df050a0aac03886c70b1e02e4521864302e219bc2f8835506b61ba438484af06320a5418146e98be2246a18cc5990b5a1ab4352888511a20c62337c0b90dc5190e2cc80b905562a3403382970dc60db41aa835b0466206435285ad092a126425783a90e761cd4205c20f10250d6e2f888f30a2228a44d0881d0b8d0c0e4e98302863308cc1c58b4886072f542e385110eae2f4438542dd825a2d2c194846d0606138c1ad871482e31dbc38685f106b62f44287834508022f52038c2af05560a142cc82db00e20f5c36381710f8a1dec3e585af05ba1d944c085bf0d6e224c2d683190dd90b7615781710ef60ab43c787cb0f8a1b1c142807107ae0aac2cc825b0f8e16b435686a50c3a21345c7875105ba2b920b8c6c7050a01c41eb82af0b32172400c8171179a1e1c2d7840b0eba0a6423485bf0e1e1adc1d483bd07de0ffc449877d0ef20d142d68b4509321e0a205c41707ae0abc15583bd0ef2102c14e829f14d61d1438783ff0f69102e2d785990b7e203c35b8745112622542d641718b320064363828500e20f5c15682ab02e21fa43ca85af08161dac14c85bf0d6e0ea41de88930fa21edc2d689a701260db424a8739167a1f9410783a288170aac12d809500121b84116873882e30ab40b886d285af0ab4155825b012a00243f641718d8e0a1403882ab05ae05c4372859900320d541eb840b0d6e224c2d68499095e03f41d4873b0b4611a439a8b4514b50b5e363828500e20f5c15585990dda16b4352884d05ae1b94205c59900321d442f2829914e50b5e142859905561b1c37685ad0d4a213400c887d0dee096c04a829f0012051e0a386e0850b16642e482db0076247437c407180e21b7a107c09308460c7420586b50671025612d8009012901c615582db0d8e0a14038857d11f2179416b885080e30a1403886c7041e1b6218cc4a711460d543e4420f855e0aac2cc8019041e1d7420b8787101e1d14234870f05af043c53f420f8b32006416b86e5055a1b4c1558355063211a432184af0e4e083c384464388d20aac1aa85990b5a1ab4352888511a221343a886cd145205ec384810f00a22f441a280390c86038418689d682f704b40bd832888d316bc2cc887f07ce019c23443198b5e166447b80fd104a21fa16bc59900320aac37285990b5e13e420c882706aa03f2142c6c7055a21f4142829d053e19bc16b83188cdf0abc37442d7844e0ab4155825b12420b5a142c87d0b5e01c436382af055a0aac2cc866f0f1e1dec3e3882709f20a123e3c499114608b43e3466f8b5e0abc2cc80190cde105c4078745112a16b4352884d10fe20fa44ac495095e1cac133886f805223f2407c5af0b3213e44138499095e1e0c39580290752249c45c466f8556096c4078009112911a606186bb0d6e161c4428609112608cc1c784690b59106627c88ed025e1aec35b88850cf221bc1198585071611c2038c6df05b601c420c857d0bca2e7c47c866f10a1241e0708a79155523e62f281b50afa1dc414f88f688330abc36886d908321b1a194c12d065123de3a1870d0cdf043c32ac05113b229ea20cc6e50b320aac37685ad0d4a21343518899017210b42d78b630ea22a6c1ed86550cde23dc20c852c91ef166442182ab0dda242a43cc5990b5a1a944268b8f10cf0ef43de46ed893212bc25687b911ee1cc2038c2af10f221f414e829f00e21bc4374c417107e1d12038c87d053e0a7411382ad0556248403886f90633219c3c74071855a0aac2cc801900e2096c16bc009012a2b9439640718de61bb4374805105ae01c401c86430a260c64070487d855e0aac38287cb0f0e096c004809510f921e615786f70ef20ef43bd483f8e1e043c03b8a0f15811bde37b82ad055605c437c878f050b0a143a64171875205c23f6c797045a1cb20b8c2ab0d8e096c407800902e11bde157859910f21bdc3f68779107e1e1a3f6c2ab0fda203c44ac3a902e121f63f7822d0e7d05c615682ab02e221f237bc5990e0a20fc37b41718df61f5c12d817101e921f6379880f0f2121e62cc87cb0f6220fe2d784f9095a209a407c25b13591fb62cc8499001216b412d8b830d491f4e2c284708f5f135c19e47a587b61c7e1f2833c8e3b1d1402885a98ed2001a1e4c2250b51025e4a7875106960f2404b4631825e18c2388c4d708b6120237ec5930ecd020e04180e08d8b001c02887548d0f) (ReplayFast.packedGroup 6 0xdb426480ff01320ea403280310d621aec35b88990806224c2e682e10a4a07b42b8850d0e4e1d3c59e89cf0ea9019614285990d8e006404c83a9001213241b680d900ca030c04a82370fb62cf437e85930eda05ec0b48992812b00243638ac7012a1b3a0b4cadf0ffe0ce40b086b48187164c39440658b321b1c00c8099075203fc06c86cb02d2019406187510d6e224c36886db167a05064ac86e081870a1436383a902820e5c59e810f01861e443ba89590f2d019606c86cb02d20ea403286da82d3166434e4065850a16643638019013203fc00483cb09920db406c81690d4a05040324169872e061c2058adf028f01443a2414187ca0f6c2d785990172002422f86a30d4a226442685cd0f5e253a061c59907ae0e2430a89e7082a10dc3134099801203643638285055e030c0a0809900620ea40b44141855a105c16b875e818703fc2cc8019001213242d7809907ce00c406180670d761adc2c388850c120e3c0548301024e28d43664099855e0ab415580ff0d8e0a140048599003216bc06c80b908be0ea40a08099082e1e4404989590f2e2cf409c86a30d4a226442681470f4a1d4204cc2af07961b6c04c8397030e0c742b187dd12b20c2c38e40998d461a94426894f0ea20f6c1f28098830f0e5c59e86a10d89026644c82af0b5e02e436d81870e8a026438741878b32117c049833d028f135c10e85ca82831cac0a0872c81ff166400c80d90d8e0a1407f8187028e1b2a0c3c0310d76100c34686ca828f1a34325864d0c9e22644268893140a1d441cb841507ae043c30a40ff855a1b4c1d4814701fd05a635b8893158e0c0c3948767167a25643b640ff855e002456382ab0d8e03640a0809501fe1d9a0a3c2af0da20ea415580d90d8e05040948147103221344778232828f04a40f7864082831cd407fc959012605a206cc6e501b2166400c8009028e0ef40a082850b321b1c00c80d9075200240fb80ff0db6061c36741f7828e1b420c3c267028628f20a3c6c700120a14521826109960f2c014854b076e25bc00381970116289a0a0c77901fe04de2c9876281ff1a7c48040f587520ef43d940d98d8e0abc155898b0da102ee16d8593173d01c6233894e8097099c267886e80131b6436f80bb0096051c038800901ea1b1c2cc82850cde17c436587db0b5a0e5c24a8499095a0ea408784010dd21ee422784550f66106c211837306ce01140ad8b43068902ee0258071001203d405c828501760a5c14d80d90ff6163c3a183bd0ec60db430940d98b1e1dba05dc04b028e01c400480f50d8e1664142866f01fe1f6c2d68495093212b41d480d901761c5c09b836d005223fc19c8755063a1d3a06cc73b0e62036439a40ff8cde012c0a38071001203d436382850d96061c0fb86d706da133c014833901fe05043268819075205ec09780a882f71db418e876682830db42f8817a81ff17241338141118e133c1b680290be20b8417281ed01fd07de2cc84991671061e2cc84ad167105ee17082e303da03dc07fc8b507da298206cc36d0be22d1418e87ff0ac60ce41a286b50a1e14dc2b640bb8d3e189a025c14700e2002407a86c70b320a1400c80d90dca03fc2cc8019053a0a1c14c80bb093212b4025817b0e521c9c39d872d0e122f04491810f00a2296c483417b85320a740bd40bb81fe0a64143829d0b5e166400c85ad0d46226450285cd082a14940b883bd009602ec0bdc26f02f61c343a188f90eda0fbc1ff87f882f700a42678267150623f438541718b320e0c2d640bb8e4e1cc4396870906da043c22680bb14b503fe2cc80190dca166421687db0b5a0e5c24c84ad021e03fc325864d113222ec40c884d140a2e3c3a8841507ae0e2430a8835009503fe05c82e105c603fc41d88ec81b3036424c84ad02f61cfc3f787bd075200a40b887d682f720ec018416b852e1dc20a3c0090da104de2c7876281eb166425782e70b5902ee281825480971c543b1878d0e961ee4087807700a229e45e08007006e222407040318b5e21fa004c6df0d8e00242cc80b900e20a142e480310d461ab4352889908062214468866f151a02ec09b83bd00960a5407a836d0dd21c24309870a809702e40a3804b01e9051e097823300c21b2c36b82610efe298a09bc0b9052e02a41de812f00961b5a05dc5f105b604b43f180a9077a02ec07a86e908a21c2c49585111342171c1f689d3068a0b1c0d486b50fbe09fc04580bf093503d62f88715061e1d2a05dc7e3095e17c405c804b05b902a603383de80970db42f882e105c607b407b88b508a60fb420a85d10a4a1dcc2b940318b5a126425784ad0752012c2a885f1092a0984018836d00520f542a580bb08e9012e24a816b0ffa1d043ea815d1189009e267857480131b7c09b86c70b3200640388285085a009c004804b0d5a1a94201888511a2213405481870dc902a634c81470f35012e2cc85ad072e126425784ad0752154424a8261006200a41ea854b15ea101c2c4885280630984256862b132a1eca004c59900321b3c12d80950012096c02586e0804f04dc3638599003201c4142842d004e089c07a86ad0d4a100c44288d1109a05ec0c387230e7e043c13080310bca01444ec8a790152298c00387bd003e0e9c05540318e7e0b840f68031093212b43f7877f0f7900c639f8261021e089c2cc80191356))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b72087c10f0db9044e08986dc8803100436e43f987f21b722f8c5f10db9179e2f386dc8bdf17bc36e4115822a1b722fac5f50db9060629781808aaf07d42ab4689863a1242283c3c50d8d11e627784ab025a057a052c87502b2029446c436388f21c221a5c205109103ae26780ea83ab06a428381d4868f0d1c183834b06c513ce25385ad104e1a942bf88d1109a11ac2e184f30d120f9c48a480b82ae06523ffc1171471017602e80ae8ffb008c0cc47fb822e1c52291c25b0a4619ac12746318546126422b86308fe3131c3f847f996962baa3f8c0290e911fbe15184f9025e12640af47ed86a60d3c19d47e597120112120c2a309f209023f1c26913f91f8600688b68fbf0a941f385c28fbb023c28a476d8eda041608289688fb70994553408d863a02323e9c5350bb5198629784e0809f13142f982130a0214bc2b7404784d205543308b61057619ac48b8875008e013c51847c790ea02ca0a8c151064226c23dcc223051608aa3dac8df04f51db60df8b5b05ed11e623c876c8c270afc30941b1854206c20dfc25f152906ee0df81bb0aa90bc613482f104a6293a26bc529001a135c207c40f116d1ebe130876c8f5704a45db47a584c205740ca45e586c217923cec2a516d9039617c81d901ca25b23cbc6590a9604144e24793842228c23c1c005034a01443ef451d836a1472387c8df008a038c17a4429854210a20a3c775028e1c3a3bfc2a510691b8629c82c10bc1052e0a586e0832b0654370477392221b82306c60d0dc11db64df86e08eb32ea4370470191c21b8223ec47d0e0117a62f486e08eaf2dfc37047558f561b82383c7070dc1118623086e08e931e743704207840e1b82250c47d09411d1e5e086e087470e8c370474588fa2c023a1cb310dc1111622286e08d731ae4370473b91a61b82393c9cf0dc11c8e56f86e08e3f2d14370471d96861b8238acad50dc1104e20986e08e2311f443d41ad835a1b82386c98d0dc11c2e4c986e082c30584370416582ca1b820adc15b0dc1122e24586e082af055c370431d863a1b8229bc5370dc114fe29f86e08a7714ec370452f8a5e1b820aec15d0dc1122624486e0898b131437044c189821b82263c4c70dc1134e23e84d2897f12fc37044c389861b820e2c47d038905b623e816c8927124c370448f891e1b82248c4910dc1123624686e08a8311f42a045358a6a1b82191c47d0645151e23e854689a311f4268432188fa0c82384c80b0dc112f625e86e084830884436812f04811bde27f856c8ddb084c26585768c8b0bec17c820504d50aa632282a88aaf129c2ab46e984421a82362c05b01dd1a860068904884f200440d84268d3b09a42a582f90422237a15ac25f0569116e097845a8c0b13e430289d510e51a6635686a5110a234433744b78b6a12da345c029012628b446c887482ef097c17a81ed02ed19ee402892b10e919be436812f09e2292a333c3910169198e01482690331196617f82f90416237a32ac223051a08aa325c2f90c820bfa323c8df1249190e05e827a8c83085c46f461584d2152a038c00d0d4601c42d646138bda25d435944b1856612c2305c01f17210e260aa83888c1316cc1ec85ba8bcb13d445445d18b6e228225bc291096d173e01f804d17610d7e1f3835e8b7f167c413458985fe2e4c17c40ab91b221d4055458589f2209a041c037010500661e0801887bf2134468812b07bd158e468884d1335154641185c28a9f191c1544427896a00341518129084d01ce028807314f50e161c28662873f0e7c00e442789ea25ec2c18826873f195443041958052131c0ca4151805209840498150807700341cc8563084e00ea077c3d301dd0d5e008835706350236046839e8a9b0f8c23a45118a2221522a5c2ff05ee045c46f451596f62df2288c4f90cf50da6006859d0ecd052e0a5811f06d1142e5d1883908d1141646b874889f727ec2ac415f923e057c2c2879289af16dc34541e183c2138224ec2a3119d08fe305823e89370aac431447589ea0a9c2e1446f8b6213a42dd434b8cb2199a170c3710ae90ab61568287012f16bc2cc86a30d5a1a9444c8403109a28142e682e1129e153404b40718c4e1ac4038822a867b16f42df834b0e220cf2234c223025e0a24115445d894e2fa222dc4f911da1aec35b88850cf21f4c11544519746110c33a441989de106221bc00d086b129c2d64419801a129c0af8826882f12ac33c88930fe216b2205c33f06861482203c4cb12890f7e27c898887ab1e9c3a4812b0e5d0f2e38283b50fad0f261da8790876f1bd41da87a28187030c3d6874905221e2a1d3c11910ea00ea126c25704990e5e1da86da871f142c2bb41f996ea07e40c84389826a06421adc12f018d0d561e4876686330a043cc430f853e1b22181c2cb04f2078c2f142e788ba2abc3b842e5909e170a16ec22104461dd216bc5050a2a14043f342d581ce0b4a163c16b0afe115c22d85bf0e3e16f2142c50b099215b2141c6951465095639183ff0fc108b649d8572843b127442a812b041f2edc33e41f7845a1b820c3c3e509f6170a0b5c5b3137105a625786de81ff105429640d9853e05aa061c747053a0a0a04cc5a30bca132c286813f0412075c51a809586ae254a00cc01900cb162c00440198dca00645214031877a1d8a00cc5af01b2166400c8009050a) (ReplayFast.packedGroup 6 0xd8c34584cf099a005c3e083af023602941bd808f065a0d5c18d86dd067e0d4c3598451885611321bdc261008202841b1868b099e133400b8323023602940458333101a001c1b781310d6611443e640178646005c009837b0f820ebc08d8a4086f7139c17886e106660d3c1bd44518f921f143b284510e99150e1d887c086c7010419089b106c61b5a1dfc11b129217dc47b866a874b0ec43b3436387621b6a178c11b01690946045806f015508c646c87c681570984055418f814209840be80230cd6092a052c02901650286050858912a60292050c2510762063c0ac82310512022c0aa800700fa063c0ac8289046202840478045011601041288395064605541d487b1000e005419983af06dd08c6128818f02b20a2443a815504c202cc5bd802905e2001c037823085e30ec4128c251031e0564144887502aa010413082f101662d440458093008a0c8c3d9800700fa00543e0833307720dba178c2610052008c49887b284a3063c0ac828910ea055413082f101662dec0118931000e01bc12842f1831e056414481550116024c003807d04a10a2643a82610dc2215c057418f84c20bc4052818f0046096633582f484a30ef43e0423187521ec20a5c7d50fb225343c8406d851208c2020c26102ba1d54020806d031d0106020806d80461c52020c04100da2032020c715022e01043a48495040e049c3aa8363127205743f88261013e1ebc4ca825105560afc1df898d000604c40a585250a860d041d2858d016a018403c803d14620d844c585970c9209641d887bc8c9313bc2a986910d262264468884d08da26242bf85cd16c9165e3b587e90f2a1d4c5118648874b1fc42cb83a5120926360ae826104a2022c38a8117135e02d24c5c75506c61b8a4c3c3c3075e1eec34587d4820f04640838044930323cc2ed8053089e292449481e905a925fe08c836f08a525ee0ab868880cb1634032496d86da11524acc6ef051a1c124aac36d0ad9254e0ff88748deb22ac37a82630dd525262fb811b05f9241612e85f50b1224144a2c109149e0bda499c4f9126524e612e815d175d0d761b9802300ae15dc1ae803c926f0d9c18a4935854a2d52499c12f02bd19be253866e926319ac5368ba6925b13e42e1492b83b205b2493c5f715c5243e267836d06750e9e5168093074e236a2f4c15b121d148e262815d0e3901b6036808b0a45081e103808b0bd124961b38344924707bc3168607163924860898044923f0ffc1a240e784ae2ac45c580e712d124761b689150f811f4e20e87d28ffb1ff4022491b853a04ac0f783df0c3318640b945858b32161248ac1090846114a488c4cf04262982485c2911051241e227834f08a5222e499888b1299038e13182f705f2038c52749058cd604742c44179894e05e42d64901852216d42df48ff92ba05e6356861d025607c40bc441186a610420e9c93103a5146e19f83430a3523f618e89f890ef1a8c420884310ed20862cc8a048feb042408e80448af313bc4d486b70b7615e42bf843510421fd2323c41b0895103627c824283572f5420681ab0c8d23e61b6833891ef0dcc22948a5844200344528174904b20944f9434d899e0d32479c4210bbd23be4b7857488e3031c316882b106e1adc4c3847091c30a941f188168cb3196417b811d11bd234e2d7840f881e24d2467c3ed07fa0d1241fc18107da0d1237ec2990df91c2e52684528737024c385831d0736059441f47dd807e1f72463c09304be046c05980250cd626b2462c07f04ca02ba38dc221025a0a9438d822a90c316d4288416189860db438f831d10921c2c3918339061605841a286b513f2041c43048b986da1cda3ffc36d09860c7439b884908aa0ce44488b788e6f17dc08e81090ffd1bde18e839909861cda300c52f0ded0c1e3008306916f0fdc45ac3eb0689228620e8344912b006436c488980621d9243fc3a90ecd21f61b3845490f712cc398481d8bea207243cc11d0cd50c661e086ea8173006405c83190edd21be04d86c690c7026c37c470980c21a820dfc709037d218620f844c909f0dbc08e845290930c74198483f8846011435a836f06711cde1b6841b063a1c7c39b483b92d2298241cc36707ee112a41ac3731231208e18e839880a7113c029844a903b0ff42e3434d86da15da19bc339069a0cda409c4210bb5203e225845501d204743ffc04512d214dc2ba479382361152279c4ef09e5181609486048edb0b6c56645858b5e161222dc2a308b517fe16d85fe814b09a4052436384d20d8a384c25f0ed9039e0738b208dc309a43ff46dd822e1e4a2e8c5a50ba11a2e12f868a8b1309742c4428586ca0a121adc29506b509be2dc826e8bf317b437043a780820e9a1d0c4cb074110b621685f88bfb10b42fe440d885a10321bbc42d06ed0dee216837a86eb10b41ba445388a61b72226c44d0db9113e22786dc8897112c36e445588aa1b7208cc1190db9047608e86dc8207040c36e4107820e1b72084c1090db9106e20d86dc87df0fbc36e43ed87da1b721f5c3eb0db9046e08d86dc888f111c36e437386e61b72220c4410db90dbe1b786dc86db0db436e443f887e1b7221dc43b0db9108e21186dc884b109436e441f883e1b7220ec41d0db9108621086dc86cf0d9c36e43f787ee1b721ffc3ff0db90ff61fe86dc8bd717ac36e43fb87f6)) (q (ReplayFast.packedGroup 6 0x27923ecc8030d991f364e286cc8f8f2014366400f801e1b3206bc1b501ad1efe49d86cc8f43280c366467f8cfe1b323cac9410d99053e0da814e806b00d4366403380661b320d1c1a30d99071e0e386cc8387070c36641fd83fa1b320fdc1fb0d9900f60da803c835306a436645098a121b32290c1b50a4100de01b86cc834b06943664205840a1b3210cc1b50431086e0da821a835f06d40d7477390b21b320e8c1d10d9900e601c86cc8a2f145c36645198a321b320e7c1cf0d99075e0eb86cc8a07140c36645138a261b3209ec13d0d9905260a486cc84130824366420b84161b323b5cb3b12b91d561bc84528ea715442d6474f87621f522ffc5ff0d991856229844f069e0de20d0c1a10d99094e12986148c23184403441cd839a1b323a6c31d098e047c0468961000d1d2e0458735074e1cc23a4c77701161cba31cc5290d2509c6030807910a21ba20dcc4a50b3e16b411289da836f0a442da8225132218d431c863f109a181c13885c1037206dc0b9423f847e1b3a390c0b300b202d238dc11b0dff0994359c9270d99121e1b684c90aed10be252842e847f12942cf8487044208fa342c2211571121e3428486885f2194421842e8d3b0f0434e858d0f411a761e0858d0f821f34124809a8d2712942cf88770b5908ee393852504751a2e0f88b048cdb13c445446678cd60bda324c41b089d18f61b684c30e6d18ce336861286d70dac36646298bd610842f0462389861c9a141c4170505143628686cc87bf0a9c1ef46138b36221a268c36d09a117e62108980827f133409f86628baf0ff441f420d841a0bea12ac3ef04a916a61b687370b2e169e1e78452873f043c00e839f00a20fbc1ff85a88b2f0db43c945898b5e13e42e04543844223822a0c94b0ca914f62d38a14891304fc366416d922e05b2199c3530fda12241994255868a0ff412a44e786da17ac22544d1820e114a258c76b095a1d8a1d3c09304be1c8455f8a69074d10be3518af0883f29bc36643bf841a1b321d6c2cb04f1076e0ed85dc86f70db41bd438986da11cc33b830106f7130c424436380c606c21aec73513621baa196c10312410b161b68936857f1de4005873085131a944ae4259878a1bfa0c5c18b05f5094e4a9869c84a310e413c424b82b61f8a124c42111e6213c48c423d844a0ac42db8273150e1742118c59f0e3508562f983f9117225b20f5c43509de129c352882711a22c8a0c7c4550bae11320c5c5251585062603f8392830b01fc1338a4081db099c01480ec83070f04004417f91e218da0bec5f50b8d057650f8b3c82b316c42d9865e82ab08f4313415186da114a0a5c6b5145905162fb82f9028a0bda072c0e505ed051608489688157057426380aa826317dc1a641218bda17e43fa8bfc823f131c4bd40ed899a0662058c5f70fea0bf2055c25d057a19ac5278a0a811f133c04740a1841203aa04cc495094a1dcc314408f805223e2045c2610db626540ae81510102022c36d809304c226540ac815d011e236c02280a501e60c84503408f80460464059408b934e1b6a036c0190f81017e00f8b98808f002c1308495093e128c24c87bb0f3e1edc00b80470c7a1d2c02f8007028a182c2c9821512de1d8c0478295016201f400a87b100da11ec1dc87bf15b615a420f8a490bbd017e251849f0f7612643db8261092a011c31e874b00161e7c000859301161d8c14a805f0f6201b43df88fb0d6625bc058806b077217ac08c835c80bf128c24c87b70116125424f87bb008e098445f4047802e002c3cf8261003e008c003859301161d8c35987bf008e049c09f817d0e96092c14a82ab00da01bc02f80b701da0114162878d044616dc139862312ad011e011801f002e001c35987bf0b26002c3cf816f008e01b42c58098808f022c037805f030a008c130804701da244c0c8406d80321ec2023c26112de060c5d0401784c205541c48ba112dd002e00b80a10016062c02340418a861ec2005c0a1002e063c045800b000d005e0508261023e005c04989bb0156239c4d74017802e0ee408f82610242293c0cb80a10082046c0a5813500da134430983bf129217dc21583cf0cd60dcc22a406d84c2047c0908a4f0142046c05a81eb0116005c1bf814b026614f42588135026201840cb81270082133c0c485f502fe165c3b3806d0fa9062608d858882ff0ea400b414b8142098408d80b50026268c0f5411f8142056408f8155011626bc144411f82b221d413080b2822f0afc3734017802e1b6408f863310ea02841308117002602ac0478a4f032e092417a411f8142098408f8b5f122d048615e8252822f0944003401780820284130849503120d8c34584cf099a0c8c00b837b16ba0484199836104b205fc11880070142049c0208131022e0aac159814b065a0eb44c384f1085d0cb633b87eb0fce222c3ca414b8cea22641d7814a822f045c13082f484b301043458323066609845ae836f046319ac4b941eb84c208c20bfc261057e25ca090c26116ba1334267868b014205fc0c484950602214c1968309024204c4273868b008202840938259022e21d433581eb0a4a0eb42cd8457108e238a12cc261148201e401e86dd04b101b63a78791044601b2273c04104c2046c1788b510cce01e422a844d007a17bc21586dd068619ac022854103d50dee13080410142) (ReplayFast.packedGroup 6 0x162c373858d017d006637384a5096a12bc25c82db003202fc3db87e70282096437b40198dce164425284b90db200641e080bb02821ef414c8136850f1b9c25784a5097205bc3bc877d0f021c8c2c587870b221b6400c8287053a0a7c0a342b789361f62124c2a314cd07962d785991532088c44c807082cb0594247418f83421fd420540738b2a1b3a02cc5950db100762dc83c508420e6418e82490b2a1b3c3f086a5003a0f5c1fd86c910a2018c5f2401d8b2a1b3c1e2842107320c742c8859b073a092400e807300b20e4c18081eb0dbd01ce1e2824908421654367801d07320c743f086ad110a1a8c4218591093e0adc2ca86cf0b360f142c1857f0d4208ac240806100c6049c29283930d92178c1888007064e07940c7401d8b7200744288303065a01ca15bc59b03461b7a124c5ef0491068e253868081eb068c270404f81ea1b1c2c6809b009e0fb42f8836d0c8e163407a8121847e1b1a07ac5f1009e0fb4090858d0236165c230804181ea0102090c58d0241060e0c186d8847f027c1da822e809f17c44b3804f07f2171a027c04f0243162c0904215866e1b62090c1210dce02fc47986d8817f1e9c0c187c4809f02fc2f88549009e085411f8499094a1c440ed82d70e660db424389690752245439a423f8b16013c05f82b707fa0b6425784ad068a08fc39842d9892a17c42eb873906da284a15bc04f017e085445185f1056e1ce450987ff0b2e0eac3e842b7809e02fc10a88a30be212bc25687310ffe165c1d58734842b12542c581db042a284c39884ad0e71076e24c84a50e71013e4b381db009e084c05f84950be224942bb41db817e17c42a484a309320b5c273858b0f6d02fe05f81da84eb21fc36c423f8be217e20f0c3a90e6902fe31485f10a02163c2c681210b16171c29982b70852193c17d82ff03c209d426f86c7037e02fc16c80f309a20c7c195823f11061dea195c5010cc210e435c423f847e134c19544df824217c404f826b0cd60af41b988e084eb10a42f885010b8e193c17f82fb0a66162c31486c90b1e163426f86c704d619ac15983730ae6149429783c10eca1f14319827489bf14042f885c70c9e0bec0f0858b0c5204840df80bf0fca0b62214c2b70be2162c31486c90b1a163c0f68969077e137c363808508521f9443f442980ce1f8c4b184288fcb108c4a844df92d20efc0f6809f07821d945b887e3085218b4303893f0f620ed448e42b78a66163439985f1078223e436340bf8c9e0bec46f82b706e615cc2bb852f09be2dcc269827f004a02fc05645338be214042c6821309ce18bc43741e18a660782327c7f5088e2b42317c11b146d18a62f8840117a917e61b684c30301139e109834c85bf22a44a441db868a259c40e412185be139c28788a10bf2076c2f88121106a177a2fcc2df119d139e0ed85f109ce0dcc48c85df084a1f92273c1db05be17c427387f5119e1152273c2030c5d076e2f885f90b1a139c1fe836710fa076c0838aa683b714e40ed85728bf3143c273c2df0bf2228446784e68bf30b7c2f8858d0dae0ec41de88cf0bf21f021d5c3ab0d8d0b7e298858d0db20ea42f888130db5043e1b6829506fe006437385eb0e7e07bc094810f0d9202a4415864f07521f5c21084d108a614e407b82df0c51043e1b6810f11f610844c7492d8f0e1a4c39f491f87de247a12ac0d104a9127624e80a70f89249e3b88b0b0e7d23963b088e50f59169600685a50eb9248643387ca8cd3003455145bd8cd21cb21f4c6890e6904fe352884d07ba13b446884f9027e16f41f4857f060e11aa489c969129123ee2f584528fa71f4c37348658c4e21944a448f9877a1b5c1dc811b0b2e0db422983cf12221b2a479c45f0dce0dfc19bc1830da900ee01484cf0e3e0c7401d833691e3003425785ad0d5a1a94442884d12ca1b920d8c0670361173e39085ce91cf043c36440af947e02ba471c20505fd238622a8bb908a5236e1eb83e30726236603c86c888c30fb432441538626118209ac13502a5235e1fd86c8917f18f44b64115822a1b2245cc6d3025a1ee2454c2db04d222ac3944829852620a2320c5f70c82051209fc29d1259047e102813e811b047c046800685e70bcc28a407b80f6007c05a488b84120d32443c5f70b2d21de155867315860bd2438c1e9020d2196420849a8ff71fec3e34859908624bc36f4857825613e41538562871f0d9c1c7464b84421b42320c8df023a192a2a5cb2517960562082c1050c82152a424c5130689041617c81050a95211e045877c832f1c141e087ca831f0fec196818e82db05b40cb483f8d8e1b4436a86cd80161b2a1c8c391002a2c3209fc13f0d99083610686cc873f0e7c366405f80be1b32050c0a10d9908b611686cc8cb3196436641d383a61b320eac1d50d991e5e3cb86cc8f071e0c366481190221b321a5c34b0d9906b60d686cc8edb28a436647018e021b323a1c7430d9919ee33d86cc8e8f1d1c36647078eda1b32322c7070d99102e32286cc8107020c36641b5836a102a039c0730d99101e20386cc818706d406143d5836a0f520fcc1f90d990e861d086cc900b2ed4366404b80961b32123c2470d991da63b486cc80a3014436646718ce21b32401c8d70d99197632e86cc88c7118c36647f190e21b320d9c1b30d991fb64ad86cc8fd706d44bb47e3836a))) (q (q (ReplayFast.packedGroup 6 0x17cc00c802100020604306834506ca143c4de809d0b8e176429b8353066a00ac0df8167092100662eb85f30b16130c02781df02461c741a283650a1e10242ec85770b1e0efc0d580190c960a1a00cc5a5050e0a8452a822b10321a942d683af0031048e26181230916093c4de834483bf175c261848d0bae130c2f9852f068a143c44885c6830316342eb804f063a06ba010c58d0bae130c00381810e3a00841a241af87721c4a010c5d706ca130c2f9850f0b8e15b42c6804f0776008419941ab8be6013c0df85068303130c2f9818106e20d941a2852f0a02093c0d5856f03be06bc1df4181898617cc0c083450a1e0c342b6848b0661175e2eb86d68bbf084c2ed45dd877a1b622edc269021a0bfa2ecc4c51349175e1e1804e881310242e342e189860b821f4c01d0d9d006624a801907d11726193839c8b5300d406f45a7898625522cbc0df038609f22c4c3a9089e0c9c3d14547825a250c5a342c985960b240b3453f8592126a29dc8d90a73235c1c9427f834a1e0c062827e8a6b0f5c42b88d68a67030400345318a4a1202273c0c1100902d601080750169124e23884ab09260c9c18f41f9824e04bc0fc881102b61ff202bc03500ad040e03a806b000d014e227805302060112270c3ff0689044e08983ef17f9009e4b7802689bf140c11644dd8a060d12074c451093503461b6896d099e112c074805112de27b44da408781a2021a01ec0d10079033606880cc81b7036c36440df81be1b22081c1030d91044e08986c88803100436443ff87fe1b221f7c3ef0d91040608086c8806b00d43644037806e1b2203ac0750d91044608886c88217042c364410d821a1b22035c06b0d9101de03b86c8807300e43644405880a1b22204c4090d91031606286c8817b02f436440c181821b22216c5c90859134e2e485fc896b17242a3442b8b9210aa255c5db0dcd128e2ef86e68937177437344818bc21b9a212c4250dcd11e62f786e688e314ec37342cb85961b9a166c2cd0dcd0b0e16186e685830b0437342cf859e1b9a168c2d10dcd118629f86e685730ae437344518a721b9a21cc5310dcd10a629a86e68843176437342c985921b9a20ec5ed0dcd06ae0d5804e839b073422a441b876a1a721cfc39f10a1103e0048470880f17dc2d443fb8b42103a1fac4b512010fce1518604865312bc19442558dee09521f8c4af0d950e6e255866c869f12ac3454333869e0cca19bc4bf07350c3e2d785cc82630a8c499407b84ce01ea023c0470e21005e265801681db050c0764099842604c200cc09900310a6625e8600852f002423c4295898a17a2140c209080d031e00480c6849f1404330424d80f21eb20f9c3d707f60c3c2e140b98eba0dec3bb408383e62acc2a24079809e1b8a032c08b0eb20e5418f4051883a1b9a00ec3c10db2164436f801d0782021200ec01d0dc9002648680090b1a2a9a004c90d052e1b2414a8227013e020c01a810b017201441fa8065068219fc3b4858d0fda001c00480750dce093c1f94065921a027c032890d044e0a5414b86c9010602e414c824d07e201e41f9424d852e1b24486824d049f0204200424d844e0a5414b86c9121a020c05c805113b20fca05cc10b006a027c05c88090f42037c035807901de02042c580090dce179c22740838502020c36940b98a12163436c8081009e100405c85c70113179c3734083813e243414a80830eda24a40324083852e1b24486809f052a020c05e8045066e019603286e681070a5c364890d052a014404f829904f609fc484892903421b9c2c58045001202241f88083000d039612b824d01ca093a208c12f0546273442e858882e726dc0b943f3866e1e841f943f98d46075e420813d8da200343424033800e00fc4088033027a075a1f9c0451252190a1d6c1c503a10eae0f787aa86f7129c00682950d3216b219bc1a107590cb635686bb118216b20d4c1a909c10cae2f586e6803b0f0400683c5076a147c00e84ef0dc610c4196401d878a147c1da829907820cac3718419094e04bc55d86d90db60074373432b87820cac1da851f065b1b6437b86da86570034218432788421b9a181c2130bee18ba0e6c5e708a105360a681cd09ba075a16bc55f0ab60cc2070c0e10d910416132810484ab17dc3ff40dd81ba1b22128c41b08a502ce12b85f7156221e40a2409d86e21ea2012c03f06de009419c80b30e420c7404e401982d2164400c86d504a21b3c25a82550dc5096603383e7054a2f9212ac4950dce12e425284b502d2094404082d70032095416c86d684ab17dc2528495014e096431e836d0b4e17dc1b6860104aa013c208837b131d0b5e3b287b10f920db42fb860105ae1b2448f82d98bee22fa16bc04f0f9617dc1b686010c7a0a9422a804f0f9616bc1b6859907ae1d443588453113210541e785cb068a14941424287875e05ea128c59302d108ee11d86890556094200cc4af00321b7a036c2550d910066036801884b312e44e38239809e1ef20b0c3a90db101b61d485910db1006637384af094a12e416d8019050e0abc0368161017e1edc41184150472223436188210b1a1fa20b0c4b50dc61b9c00c806d0b22129425c816f0db20f0436386d707720582036c4b5095e1f543e885910db201b437e87d7026f0ee4027401980321b6a05dc3f30d91006625782db0032) (ReplayFast.packedGroup 6 0xcac1ac84e307ae013c064802b0fae0d143e8850301861e8c14e85c30d761adc20186790272009c39a83f113060d9209cc32b0086109424084d105561bec11782e301f2235a061c35900560d1428180c90fa2013c3eb81df06560f5c19a8735095e0fcc3b380b3063600f6240842512d100ae06481df06da0cac52b803d0aea00ac10b896906721094240402b83be0db4195857503da140c2ce804f09c600ac06181390fd222bc3d641398b3a138c1eb84a5043a1d4c14e87a68187077c1b6832b0aea07b428184e307ae013c24784ab0936076421282ab008a01340c08301018612bc3f487a7053a0b9434640c38a06138c02780c30fd204ac0b940c382de140c02781df06560d6427183d70ea60a8c14e80c3036e1d82015c59d0656138c1eb804f00560cc439f87390e5e0a741f887528057077c1b6832b0aea16741928359009e0c8c09c808f0056076c1bf813f11ad04e61b6832b0336009c212848111ba114a01eca570a06167402784e307ae1254128803d02720eda0cdc3b50dd504e61e585ad053a154201ec25103be130c19184cf0ace125452b85030b3a013c064836d064a0cac1ac84e3074629d41bf8139027e0dc41278357087e1094022819b0d52004401e413f8e7e1ce439782a7027e16b21b8c6df133219d442188af125e1dda09cc57f08ae1fa439c82a702710d5e167849a84a3077c2618323099e159c52b850301920cac1ac831b036a0dc4128842506ae0bea1d1c8d702c10d5e0da836d06720b04354819b06ae004401e88d6836b1fd416081b486e3126c08b88f48637077c19580b3036a0bea0efc1df09fe0d64521840883bf077c36b42518656046c12841df83be1772128c4530abe0dcc19c848083bf013c195835907d6077c3de834509b608640b341df83be284c46b8251054e0c6c1b2832103e61fac20687d086cb013c1ac852109b60cac27183d70956126c19382ab0fd61f4453885630ece193404d868d0f450c6e12881df14260f5c18d83f3076216543b1431b87621eda12bc12b081909461f5835909b9077e1f58671009e0d6429084db03be095c128832103e61e8c39a83030d790b260978a7084af077c1ca83b10d7a1e7c181873083bf013c1ac852103be1b920f9c3270731077e26d84e303e61adc44981df04a2166c2e985ac84a30cac198873504330c9c25541df89b60cac2ce83b10b5a1cc42e98330836f0db426185750936123c0ec82c90432000c02681810b2a0c6a0dac5f7087e077c3fa40c989fe295a059c5f706da050c05984c90aea25a446e83a28167050c19a809b0166076c1eb84e302860cd406486cb0b2a0aac36c804f036a1c6c1b282c1151e0f0438241b58c82026c02781b5036e0f42064c59505561b640a1833504ca0bb406482b90632095c2fb85950db20db404d804f06e20f44128898e86e317dc1b6825701360d640db85030e1506de1eb86d1036e1b4a064c2570b2a050c19a836d013617dc27183d7009e03241b88251151e0f4627187e90ce21e1c4c1869f0ce90dc6547873e84ab026c2fb84e3009e0dc4132871b020a0c0c365802d08fa233412a83eb0db22724433425586e209942fb8303005a0d64027859514e9059e1d887d6828b013c372409b8bee0d6402785950db2059c0a2856704aa0d0c53a835304ca026a12ac5950db2059c0a284bd009e0d64290871b0135059e2ca85f702860d64027836d098615d41df859304aa06d453a8166828b051413283718b2a21ba04dc09b145d05162fb814306e215d439b8969028a0e8e079845286e317dc2b5844705fd0c3613289488287136c45b86d902860c34132825705b614941b883c10dea1a4c37843718abe136c2ae855b06b21cdc385430d8286136c2928359009e0dc412d8267116a0c343d68345125a0fbc21483918306225414d850c861b136c1ac830d06e215741c881430abe136c1ac84e3009e29d41e783d10a020e8c4e48895094a22aa1c8c55f09b615741ac83908a03157c2ae8293053e1e2c13d887108a512462af84db0aba0d6427183d7053e170c35d84030e1603dc35f84a2881322d436c414386b2136c02781430b2614821c8c5370721050e0a180b30b2a1b5428683710abe136c2ae835903060e8e2288391820e1c2a1b8c4db06b20dc20a1c4db06b2050c1b8c34503cf0fac55341438a1a158426d855b0a4a0d6427183d7009e0dc40f3853708a2050c0ed8a8f1259050e0a1819086e3041c2af84db0aba0d6438543658fea1aca0a1c1430a4204ea1a9c11505fd0ce616182c100890cd6267836d0bee229a199c02914820e444874331898a12ac24d843b01e623ba186c3ef06890b5e19582878fa60d12127c32b0955077e2288480835f17dc0df402d8236051417f8203005a25a20d5c117094506061b684c30675059e06481450bee1b6408a82ff0426080c4b48979005b03cc2688077005a08d2064c0c90db1048e1d8877c819309944bc409d8396013a010c34501921a3a00cc5d700320c742c681af009d006600c833f0b1a175c2f9858b0986013c2c78491091a14dc0d58123030209a40b3800306360b5c04e85c7008a0f3c0158565004203c41dc83af07461f020c0c5d70986123429b812310ea006419f85f30b16163417f85650055048e2c683bb009d00ae1988b790671008617b82fb10ea09aa00cc5d70986)) (q (ReplayFast.packedGroup 6 0x7d437280890802171c27185090a32163c1a280510c922ff41b4836109f618da24ac32708a608641b085250aad11b60fa84af08da15ec0bf420f83ea12bc10740c38dbe096c23784af001a04b424a86e3009e0e343e583bd0f7a0db4061898e892b07d40bf446f91ce1eb404484010b8e141414bc051089d096e36f86d504b60fc448d86ca84b71b542dc86df04b61b6429d859506020ca41c686e303d60a5c2d1438d91ae239c195896d02710a5e12d86d90b2a0a5a194c36904fa19a212dc6cb11ce096c1958a4306da1154229809b084a1efc11684510d6a015c022422b895e003400485ad0d5a1a9444288d1109a08ac1198329071a24f212dc6df0daa239c371846f00ee1254093849d00ee08d412d86d0893b20cc2a2449589de07d4257857913520f5c35b869501c2277c2ac803506c211342128327008a06841d4879088df1b8c14bc6d50dbe0a5c367443f8b3a0da41938ab4855b0b9c0d082ad01c102b622780ad064e225a182c84d11a22c7c2dd846f060a16cc2da854e859b149410c42cb83d20b3402240e9859603a2170c41d05c20b8a159c25d056610fc5d287f486670ccc4434491822e097453687f4891f00bc22540d1911600a401780d1121d123612f894887570db426185a7005e203a0fec1fd0f7e0dc621284d084fb024c2e441c3801a16b41d586ac834b293c21284a28207084c262847906e102f608682f50f9a02f413e81a50386040c06d447d85fe11ae17c844785861f3221fc20504ba0bd20e3c0bd0b2d065e06e819701c104e646b88d90271037e25182fb084a1f32062c0c50b52037c46f81c704f910ae15c849a88230c740f9440987da046c32444058672128a057c11b015e0bc2076c0ed08a90f4620e8265021a0be417f82c312d10f362108bfc87971074240842512250ede5fe802f0ae50e8e1938480873b0bec220857283ef149434984288073101401c80e0815702ac0fb43918f6a02f40224371885215d41b982e281cb045c0724365883e040408887cd0ccd07ee17b82f903f61fd21acc11d14890d1e10883388663041c47b8044862f10e426f42e7859a0b9a0d0c2cb03410b9e05e827a855b00d402241a9855a1b540b481a90dbd0ab617387a7001a14bc2d68495095a12bc3cf872f0e3e1e8c1d7804f0f5a0ed415686c685cf00340b4801d001216b436384950dbe12b417383170e3a18ac3bc831b84420abc40f8070862f1c7c36d42e7801a1b7c3fb81690b5a12542978395075e0b9c15686ca85cf125418f860c855b0db4014890f0602116c28182090ae106a6352884d04da138c2978b8f03520ab436942e5823617dc22942e38672080a14ac4250f9d095603b823484a31094527424f81361472125c327094508be2468219063d087610b841d05f9080e214841d0935079e00688b910361fda0edc6870469076608b847905f9070601b807501c106860d08278836f000c58d892b0c15054e0a9808c836b092c43a419b806a00dc46f87f1000e03043da4197806e14ca0b4c1690dc904e609c853a83030d1c235417387d21b1a0b4c58d0305050634d87f7075e050439a41618a3e1b1a0a1c3c70d8d04fe25386e282730c5c07040fd8182037207cc183112a117c00482e681db026c2298573079e10ac21040c3809e1eb40cb818311ce0cac05fc32708a5026e02786e5005f00ac27183d70b5e16ec35b889312ba00bc04d86d7095a1b7a04dc35901862b62017c09b11ae00ac27183d70b5e16ec35b889312ba030c1ac802f017e12642c886de817f164427185af0b761adc449895d0d62210437b80bf01da0d143d387a30a06148c1da87770d8e104406986ce81db1bdc27183450a4603b436380d3027a1b3a076c29f01f20ed4589877c81a700a41338185052a041a05fc59102d20fc439c402f813616441b688d70056138c1eb85af0b761adc449895d092a1aec31088850d622264061859906b2013c2a485f70b2a298448880fd03da0efc10181db054a295429087f50382205c11984d508a6034c0178587082a0f34296409b8056138c1eb85af0b761adc449895d092a030c1ac804f14ea02fc16d85f7022a03b41b68a6115b2244422989691146076c21183a9014e026c3b340ed86b200ac06184e307ae16bc2dd86b71126257405f82db04aa0d1427f85030ba612c424e80a70c96148c45140bf8db20ef41d480bf0f3e0d1427f8182817f2b640c180bf068a1e8c24c871e818700ac27183d7009e0fac1f78391018617dc2b486d90f5a23940d385af0b760ef41d486b70f3e1e8c44988fd12ba126425280bf01da1cba061c3eb018604e436c40c383ce00ac1f583ef07220f3c02787cb0f5a030c08d81508273079c06183cf06da114c08d84d100860fbc1f5802b09c60f5c02785af0b760ea435b889312ba03243d188e511fa050c25280270e5d030e0f383ef07d60f3c01580c30b5e0ef41d487b3073a024c3bc88c30ec609543cf80c9853e2252061c3eb009e2482059c04f10cd00ae027832b03be00ac22880b3079e0fac1f784d1018612440cb40c3865600ac0ef80b3079e0fac027814306da030c47240b394b200ae195821903be0cac01583cf07d60fbc3e9848102c202ca061c1b508a502ce27183d7009e1f5c3e080c30f46029c05987668187013c3eb859b064608bc14f808f143a1d4a015c1df06da) (ReplayFast.packedGroup 6 0x22401786cf01e20dec371832b021e1e1c04581ef07620342087c37b0dc60cac0978131081a12b41cd40f181121b3c19486e50daa0024013806d0dbe03c4371832b041210c4087837106a2140c14340f1894e07ac0d184170602160c1eb8709072502262ca8026805f1b5401780890d9d034616a87bc811308dc36f835b0107075c313402f8dca1b5401386df01060a7c017832b0dc60224367402f805e1b3a041c0270daa01b4473808304de0da409c402f8daa009c03686df0012022437180d1005e0c9c0f9829710720c84143402f8dc6082418f802f0b3e08dc24c83888113167c25381eb082e09c44a340838b3e009c36f838d046900be3e98429098a183446a40278daa01b436f86d90782009c044804f0d8e1b8c017837b00660e54193808b0946096c15584010536020c3e1403390d21b62017c06d0db20f04363841100da009c02786e30daa1b7c36c83c10d8e00bc12d8401040200cc2a287c2806702241938219094607a4083845306c214941ca804f0dc6129c35186ab108619cc2a984e3006625fc165804501e20a54133861302f500ce04483270432128c0f4810708a6096c1fe83ed08ee013c16983790f0600ca100c4a70012019c37486d0805f1b7c36c8027009e1b8c01783a914a500be4648316804f2a9c01786d90dca01b40138327077a09f4371832b0dae0d3410084d084fb1b7c36a83bd00da009c21f8267064e11dc36b8381101a09f42cd843a887f1b3c1bd87ef077a1b8c01d86d688770f9c36f8457092e27d423a438191ce01dc52040278dca1b5403686df08220e04371832b004e290a1cdc4290dae0b561b682d487030dec36782670736239c03b8a411485009e1b68043011e009c191842886e310a42628574805f2a9c36f806d0daa1b94017839501161b641c0832b0dc613bc1b8829f07ce170c35b88930a8a1b421c0c3270db20e043718209069a290a08cc11911ed0d361b6848f06990e0636c83bd09de0c9c23b839501160dc414f83e70b861adc4498545048e1de421a86a70cd209f6133827c86e304ec3348370805f1b641e0802f06561b8c36384110dca23241c0829f07ce105a1c0c13b070100be36c83c10d8e1b6401784118752022a017c6e508220ef4017839b0dc6012c36b439b87ce0a7c4648416805f2324208829f07ce0ef420b86e30736126401788808737232420b86e304120ef41cd87530ec6138c1a64417894e13bc3a9441182760e0437184110932043c2818513050d104609d839b0d9d0b9e17381f4873723241c4c3f90b5904ee09d826704a90e064648371862e1b3a1b4c8e705ce06844088045006a0dbc518431787f210d2168c2d112bd0c161a284390ad90b56021802685a7013c044832704b6086425183fd03d20b54418875485970c9c10c82cb094509f601484c7011a0c74393819900f60a5432d40f1864e086425181e905aa0b4c07880a4846b14ec371830103d505ce4cf81d0821f10a432240f780ee22ac11a40c382de239c03b88ab148102a6208851e80db1b2c36a80a902e602a42ca86df095e1b5406180a900da0ca42d586e3009e0cac3b880d9021e1e1c13e87d703de14fc07b8923117107be195804f087211441d881070f7a22dc4b6410f8dbe013c3b884af03ee2c0c316860701ee07bc49340f78656013c10c87d707621ef41b680430609030e05485950daa02a403686df0652030c371832b0dbe12bc19485ad0d5a221418b80f70da214fc0748107087222dc087431791721b3a07bc29f095e0ca42d686ad110a2c0c36740c3895e2772054c6d907821b1c36f86d90daa01b4054808906561b8c06186e4815302a407b820e828b05143714305845a00ac33880510895083e2c786e481ef1b7c36c86d500da0a7c1f384af01861b8c521836d008600bc2cd8457167a1d4c35184e309f2210c1c0822c805f0db421484c30b4e15d4271802f03da227407b896c81870a7c1f384ef0b8617ec35d40a98dbe1b6436a806d01860224195820f0ee21fcc00680a9103618da107c08901b20cac36c820f0dc60ef41b484f281871b7c36a806d062e0c9c1b880c30ee201e412d821909460ff41f681e9068a041c238849513f61a9a061c4af064e1b64006812d077a02a43168819106e1a9431b86e3009e030c3de830509c60e221b8c3270dbe1b6414f83e7095e083c1de876306d21d4c27984e309f20c1437143698b3610fc33443178daa1b7c036831706d21b3c36c80a910321a9431b86e30752013c3eb40a9825a02a218bc6d9041e21fa182c36d00861344228822c852f10e410c42838872109421d84de8087010c1b8425b81120c9c10c844f10e2128a115c59507d101b603686d5034e1b640b9c59502e5083e096822a83eb0684022410f865611542278373084a03a402240f388a2137c424822c8167213418285c280db1b7c12d806d01661cbc39f804f0dc6163c1bd87288167096c0a280b28187013c0878866816701b405980850112100436f84af11ce1b8c0618283082e149434a8219093612ac1cd80f300a20d840e640c391ce02242008588816701b412d87ad0fe61b7c278812b041e11b2036c25b11ce01b439f80890802171c2848519052e0d12036c25b11ce030c24e86d903ea0cac059836d08aa114c0368425062d12762ca846f8b1a1dc20fac6df04b611bc25788e70dc6)))) (q (q (q (ReplayFast.packedGroup 6 0x15e013833908f200f402b835881670dcc07640ad82621bba02bc027022e0c9c4648339023a00f41618a4f05721b7c23c80b300ae1b4c2da8293034602b202bc6df004e00f405983b500ad02de01a85a90d8a038202bc263022e0c9c4648421067204741618a4f057211e43be87910ece16d414681a30dc6040c1b985750482063402b40b384d2098c08b83271192108419c811d05721bc437986ef12b216d40d186e30206090405940af85f20bdc084865a811311e4251406d88a20cd2031c28d0b6a206431f884d10b609cc2e08061016e03541eb80dc807b1b943658063007a009c23c80af035600f404f80630dbe009c057806d064e034407283b50a3e08fc3c8808910aa19f4442899700e5022623c808881cb1b7c25784f9004e11e407380e90d9e1fd415182c907ae09c2057c6df004e02bc036847901ca120407987f501de054428f40ef804e1b7c03686e281cb0c9c1cb40af88f20ce40f882c300da0c9c057896901a30ed43ea40af864e0ce408e82c300da11e4056406d825611e44d48695069e149424d84f9025626a435b890b05721b4a031c6cb007a01b4031802708f206ac0574063804e11e401e806d015e039436786df004e00f403680af01a211043fa8479022e10943e6824f064e027c09682a500c608cc31688370d7a0ed43ea84510c7a283411640d188f2014419383b50a3e08fc3ea896d03de0a0c1a240af804e11e405780d1090203cc3fa80ee81e7149422884610d261e12068c479084a01443e682fb0fea110406880f30f09034623c84250f9a0bec22084250f9a01441938479076a1f540fb839d09be2122057c0270672047416187cd08f207c419380ad876a147c3ea836d01d901b636f802708f201b408b80e50d9e200410086ad049e1874054c1ed13d501b636f84ef007a12bc01380ad00da0344057877515fa0a4c0d1852b01522322068c4ef095e11e42cf86370d4a1aac4268673105205fc24085250aaa10bc0f6846101a105fe057817e815b00f401384790dbe0ae419c80ad0eea2bf40368293034623240fdc32703e101b60368ab6815b009c19c82b90dbe13bc04f84790b3e18dc352884d015a20a40bf81f1909e147a0bfc327079102b60368aa6807b1b940fd803d004e11e436f80ad0de205fc37581f10e0604ac25784f908f20a8c53883d704e21fd4228835684e31154227836d046b0c9c35e41f188f2109c0bfc0e50ddd02b6365802703f600f436f817f015a07c411a810f0eba1e14132830d12260f2c212856505c908d6153812b095e046c27c8479021e29c41eb844f064e09c20f8c12b095e07c41ef8618815b05fc0fd8027023600f423c8235015a097c17c4235846a1b7a138c7850efa221c1d8877884df231c43f40ad815a1d720bfc03d02fe009a0fdc03d03f61b1a127c11505f508c63c28439116d080609682a5083107ee013847902fe07ec12f86d082ff045c3684053851a068a01ec6e50d961b7c029859f004e11e401e817f040208c437c81790e0607dc2408425064e25a412785950ddd093e12082e10d7908c609583e70af21c0c0fb83a312f1080636f859f004e08040bc8235046207dc1e582650d9d08d625781308403009c08d86df025611e411a86d904ca0f9c1de82fd0af21b5c371804312d105fe01e80530d8e1b7c2cf8027040205fc0bc8119046316543b74119858604620bfc4af05560ce4153812b09f211e436c83e7077a215c2bc89d50dae18d44bf899108420eac371403d8dbe014c0138231049e04542cf847905f607b40bf870303ee00f20bfc12b095e05fa127c027022a1b7c09584af09f211e405682350a760c04239867d110a092436742358dbe009c23c82350db20ef43b1826f0ede07dc021836d12d225b4127857284df04ac257857913520f5c34a85e50f2508d625784f9048208841f982a3084e07ac1eb8547070e113c22a87c900a22492118c6c70dbe009c15c8201058613e423c80ad0ebe0fd43b7811992d20462100c12b046e020c4e6405380a61b920f5c4710935014e01386df00a607ac05782010de60a4c2da86eb0b3e11e40d1870303ee0efc05987f5058212041ce80510ce102ce1df847905f60b0c0598338840311e408d826508f907ae0f586ca83df0fdc43e4119823611e41618119067107ae36f805304621b3a0d0c471068904661b98119064e03b20c4c36f0f25014e11b802700da014c23c81890fb607ea0c4c47905861f343ed835281670dcc1b584df076e01441a24053804e08dc03686df0d96045423c80b300a603be17d83bf0dc5014e08a823708f20ae4161833905821f3417f826b00a60fbc1ff86e303ee0dcc26f834480a700d407085a900d603bc02940b3895e04542cf84790c6e13bc355867301660bec0f687cd0aaa109429840b389de12bc2cf86370d4a1ab4442811508f20b6c15582b905860b043e681a1001e02cc0c483d7064e014a0d0c76513d22c0a0c4c59f0c6e1a8c420800f06aa1d7a087c4790236097c08b82f881e313e409588d10a6a11cc180818881a31fd417d40af88f20ae40d087f501bd02b603b8265015d022621483aa809b01342e7406d804e04542ca847900da09ac205844705fd01b646b8027022a11e446c81390a76115406e832f015900be12f8364804f009c2c686d5005e08ac013402f8d8e009c36a806d0dbe) (ReplayFast.packedGroup 6 0xa8407486e301e603b409840f3878610a439f87bd04260b82071c0d10dbe23c407180d10dbe0154024802701f6016c07940fb81da04c45ff40ed895a03b2071c0d10dbe038c25380f382621b92071c0490dc6009c02a83b90852080c161896905c20f0c07140ef8546177c39f40e38e621ec446c80e281db10a410182c312d20b8436b40d181a2027415086df01d21b8a075c73300161dea074c00d086a1ab4352888511a219ba068c0270b1a0eec024809d00b62a7436f800d021a034407481790b1a027405887c881d31b8c278800d086a1ab435588850ce611a439682b9031610aa071c0550092009c20e84c50852084c1b88bdd05c21b841bb40b385ee0bfc088833880ab0154283802680ab009c34b86df00aa13c407480e280ab02cc02480270dbe03ac071858f00aa1fcc27c82a707c62e6c42a4055883a041402a80ef022e03b424d40ef8f0e03bc3ba405580aa260c33a86d3044a14f2071c0e30d9503be14783e310c103ae02483d10dc502ce07186df01d6012405980ef01e61b8c20e81be81db114407640f38d9e0a8436886df1606216431340ef8092038c371841d037e1ca436f80270e5609040e5873e81db097c08b8875043a20b2059c0e30dbe02cc075c4f1024a1ca4074c12b048502ce371804901c6043420e80b3022e097c07440b38dbe02cc075872904ae1dc2075c49908ae04bc32586d104821cfc29e86170c4e19d44c28b03037a2662074c2fd150225a2071c06d0dbe03a407186e281d31b7c024802904d2002c22b8213083a133c075816d024e11442b784e30932166c422867681cb236452040e3824a1b3a068c10d04d22a7417c83470bb5015627c86e4809302cc013850700aa1b7c01380490daa03441dc805881a3020436786e5015e13e4097822101d2240a05fc0bf0f3d020e03986d8809302cc01383c50dca1b5402a80270dbe034404080e30d8e012403980af046e0394233808281cb08dc07380e480931b8c09d86cf095a12640248467015e08dc041c083018d012602480af875e022c3684049801211244ef85c307ae0ebc0248791015e1e32074c40f0602236a073c1d70d61038e04086c70786038c27b84e901ce01cc14f80fb065a100c174816f001a16b4352884d16521892073c0e306fe04ec367800d001216b435186ad0d4a2214426806990862104006854b0c1e01a40938465027a1b5c24287a480d301a411940e38d8e0dfc07380d707c60a7c071875281cf003400485ad0ea6209c35283e107b215fc2d8830714f903961f1829f0b85034636a802700aa1b7c36380d101020f0c06b83e3053e105c071c59b0b3a167c04588470e9a1de206bc13b0d9d034625384ef001a00241dc8417104e0f841f1858302b21abc350404991b20122066c91710a502fe01d87a280ab0154059c08501630dfc01e40af8852188a024c0490559015602a83c5004d015602a86ca81132364024872505cd0156372805500db165401e40558daa00f401386df06fe1b3c026c4af001a002409685ad02be1ab435284e909ee2214426885f04662ca449e866507c61842024c10b05cd01064d682d1059e052a01ec081004f0104013803d08f202bc24d403d804e11e401e8339023a010417f81170b1a012402a8027023a11e405f86c7004e0474020804c80af11e40448251049d01260fd823e808300f4013804108f209a436382db08350106013804104be00f401384790d8e163408b824b047d010601e802708f2010412580490b1e09aa024c041004e11e42518027008211e424d8051084a009c020803d009e046c02484790dbe0bec0ee821b00aa015c058806d03d6233c0e640b184f609e4066800501ad015e20081cc8093009c23c80de808300f42c68aa7007a009c23c82ed05721b7c02480570082102410c890700da0682020c027067211e402b897f008200f202bc057007901b6027806d00f22a1428588a880db1e64542872c8093009c01e847905d60bb419c82b900ae25fc020821904b6114c02485c50732074c190848b092501062c6804080af0c9c02b405b827e1b7a02bc58d006500f6372803d004e015c12e84910165015e02b803d004e11e402d86e304260344058894900d90346013803d00b61b8c02b847904d203443fa806d88a201b411a848081a309a4081847904e2026c04c80ad864207cc35e405b80ae00f401384790dbe016c05680d1128a02ce02b802708f20be2056c05b094e11e407186690166035415380e505fa046c08e80ad059604c427983b30ecd039623c81a481ab081432c40b388f2038c253826900c611e40c7827880b711e408a824f040a02cc17c405780ae009c19c811d08f223dc02d80270672045c15c803d08f21b7c371835901a3098c36986690b6a0a4c0d1405b80ae009c19c811d007a0b0c52784790dbe016c06886e306e60edc5fe811308721382068ca4f06a602ce253826300c704c4367405b80ae009c19c811d007a0b0c52782c1022e0ae423c803500b6018c1b9829717fa026c3b94063804e11e401e82b9022e0b0c19c82c100ae016c1ac82630cd2047436f86e3094e13bc21a86ab0ce6114c1b082cd0aa5016e1ac8263149e18bc08e82ab016619a401a8a4f0dbe1b8c27784350d4a213403180d10b760f5c2d480e100b6033c1a1851b0ee5018e37786f305ba018a068c5b50791)) (q (ReplayFast.packedGroup 6 0x4542638599047e02cc03e8a9280ff006c00c86df004a110c058407d842207fc1c8407b8036009400c854900b61b7c27889c88027004c2ca86cb01c6004c04082db04ca046c36b8025018600a4153872100f601f40038133101501f636f801b004a058c00c401381c6009400c854900b61b7c03f801300fa0222009c6df0032152402d802500260226098872880ff04c43b1407d80fe046c1bf8269003600942d780190a92016c36f84f1005200545208721054e01f44e180d30d6e131c33c8007029e055c0f681951396049c1b08a1708b901fe00d80250b5e1b7c00c84f1075e1b5c00a82a70a9a0f8c219808900ab1d343b3401584d201fa009c0250032152402d86df01da038c36f801909e2006c2a4805b004a16bc077811b04d21b5c0148a4101ca131c02a8015002602d419d80e906c207b415389ca80ab038c00586d7075203942638029119602340bd80550ef903be1dc80ed82621d92031c0250032152402d80630dbd038e0718595042a006a072c02500361b7c31886ce81c71b7c00c86cf06f61b5205cc01b04521b7a052c4430d45014e08d8184804b1b942c780250d9e006400d85990dbe05e40a18055077a00f407580530016163439f405380aa0ef401e878901d5009636780190036166436f817900aa009436f812f003213c441e803d086e090c356888508d2021439f89390f3500960298055003605a41e086c7004a0afc3cf402580360f043638169004a1b340d383a90e91009636f801901721cac3c380e3034e131c2fa811b04d2009445680a481c71b7c097801909e2090a02ac0190a92016c00d859900a9034e00d85af00321b7c4e186b70cf213c42948457092e060444d40b38b5e1734292872681631b7c00c8497003614a427886750d221ac45c381bb129d01fe08680e48033006437140598bee045446b896c805b17dc131821306a5006605983c10d8e038c06985f70032046c132802d14861b6403f88c5147e0bc2016c6df0162006c071801900b2034c2fb8265005a0a9c47686b11132046c2cc85af06da221c22983d7082a172c29283ab0a221b2a02cc6c70dbe02c400d80d301c6006413185f704260d4c15388ed0d6222640b78599044e0b7c155830f0a4a0cd4521805881a71b7c05880e30032006c36380d307e203b439780ef0f3e0ef436c80f1051103be00c805901c60db406980ef00360dfc0c1872f0dbe12bc058801b0b3216bc27c80e312ba2a3c35186a507ae0f9c1ed83e51132234447384eb01fe1132069c01901a6016400d837f030628aa069c01901de006c07180d3011e1b640c1831d14a103be05886df09f2126407780ed07aa090a077c6df0932115c05884f9003203bc02c86df0932006c2cc837f030609dc3cf40ef8032099c36f80b109f2038c00d838100520a9c48788ed060223a2076c01b0dbe0a742c240e3877202ce02c80188163083c00cc6cf0166006436f801b025e0a8407780e30b5e18c447680b10d761b8c44289cd01da04bc3dc83630da61bac49c86f081df006415086df025e02cc00d80e30b5e23b405886bb0dc622144e680ed035e0c0c39540ed80361b7c31881a9054223b435d8885025e116c0d8823306021b6403088b70725038e0a280b381661b3a05ec9b10ecd02ce00c80e30dbe04bc00d879d0d7622144e686b7112616642d783c301620f1436886c7075e022c024c1410e610066367801b0dbe00642d780b1009202cc36f82a3003623b435d8885025e1b1c4be845b04661b6418080610a7102ce36f82a3003623b435d8885025e116c1198301071614ec36c40b1854612bc3fc404980320f14363801b0dbe0a8c476812f0d7622144e683af0da2022c365401980921b8c01e80b10032006a058c6df095e006c2cc83830fed01b62f981be80930124371801b02d201b402786c70f5a17dc08a804f07821f2c46b896d048901b6024850680ab08dc1c4401980321b92024c6e30dbe00f4024864b0da2014c02785f70e7e03bc109826910ca21b2029c3b9010a1b92024c10d0016097c39f85f3152900f600d803982d21b5200dc06d0035009e02986d28037009c1e2803d00aa012401386df003602c436784af001a04b42d686ad0d4a2214426803907c624d201cc12d095e00342d686ad110a195405986f30072082c17340b3825a12bc00685ad0d5a221432a86a5109a234405983b909de15e422e84e50c120f841e18306816703b420e8799057202f2058c6c70d9e1b7c00d84af0092097c01fc6690711006e00d80fb0d8e00f436f80270092015436783e3054a0224371803f0d9502260068416807f00341f1841d0f2e1b4c01f8499104900fe01f8540803700f402a8049004e1b7c05880fb01661074371801b0dde1bac102803900a61bca01cc2b902020bd200dc6e30206014c086810500721cb4044801a8073043401c41058e661e3c15c87d882070434394876500731f6446c80e5067200e41ba80350db9014e2da800d00a503ee07d86c68203040408881f481f70124079c2690d9502ce07680b3040a1baa076c0b3021a11aa01ec03d0b1a1b9201fc269098a07e401f82e281d3131c33140e38dc6027437240d1898e290443a81ff0369015603686cf0dbe015401380d101c60a8407684af026203a43f9842907861ef41d784c30e4e1f5a076c0e301a2015402480270dbe) (ReplayFast.packedGroup 6 0x1cbc39582af0ca2031a01dc0150036006426980130c8a14941d780bf00961de401d877c8097166415780c712e20c3a01ac001002a006c00c84d30b32004c3658645027600d429287610eba16b415786a311320c3a01ac01900a61b64009813b09620ebc02a4015803605a43d64001800200161e280188003016400a80010d8e08dc00d85a10026014c086825f0b1e19ec036800b0b1a1d9425087c901d61e3c2db85ad07f61ab4155861d00960bd2000c6c7002a004c00c801b005e043412f800b0f8e017446c842d0b2a0efc17a82bb0cd60af401a80e101b602ec0678001000a0532031c3f90fed01660298085002a017436380130032006c017810d04be002c46c87fb0b2a10b41df82f5057619ac15e803501c2036c05d899d019e1d5c5bb81b2802b014c00c80590d961b6436380150d2d0176040801880b3014c36f84af0db21b44452807280a70ee400c404b81521b7a016c1c70f99006600c86d9003600640c186d500a6017436f802d095e006c025895d0d462264371801b00b204542cc8013077e17dc17d803d05560dcc1878a050a4a10541db405380ba1b7c01684af0036012c4ae86ad110a016408a801300a604b438386550f31014e0098059022a0174029807100361b7c01684af12ba1a8c42080630ede17dc0178a9e80e3099435986e280c71d7c37f879880bb006455386df005a12bc00d804b12ba13bc547806307ae1a8c42180b900b20454009805d0d9e01dc07080350e29017600d80190306016401686df095e012c2d7895d11261a944268a9b09de16640d18a8f07b6018c02e8aa10d450176009805d0551018e35288d1095e0e1c5a3405d8026006c36f861f0c061164293819d09b1012e3728079003601640168a3b00960f0436386a31082004c37285f5005e04f2025c059022a00b4009805300ba018c200858f0095018e3b8819b04ca01dc06d80c103b5017600d8a3b0d46210402c801300ba17d4017858f0e321d7202ec6df003628ec356861d095e1dc413284fd04a9014e00c8aa6805b014c0168059022a017436580130bfe1b3a02ec14500b2045400986df0032006c253895d0d46226402e873f0bea10040be8803018a2a9c396807d00f6174420a844e80bb017448286e480bb006c36f84a712ba1a8c4208059022a004c01685990032060c0d380710fb201ec1108a00809704543b8817d018a2a92016c01b00960164009805d0dc61c6c016831880bb083c36f84ef094e004c02c8115003600640c18a8f07ae069c455807701ee037402e896a80b3006436c81a700a6004c031871b0dc6016c02c820f00c50286292822c811301e43b8406380c61b3c36f84af003616642d686ad110a014c08d801300ce079c4d987c70da1018e02980890142046c009805b0e0e1ca403184b081430224029801b0b32004c07980590b5a1b8c35285f7109a1e5c56786d28113014c00d80190306004c36f80710112129c256805b00420274031873e8113004c029807d003601fe2cc838880fb046c005825f0e7e17d420f407182361ca43b888bd00e101ee08d872b0f0e09a4038406f840a03a202cc01b06be1b7a029c01b0097085400cc01900361b7c25785990b2a16b4356861d02ea1b3a01ec8df0419009e0a38006804308e43dd40198d960084025802700e6006400d86df094e00f4277807c807b006c00c81690b1a1eb200cc11b04d22904014872100a600542a4801300361b7c253806f0b5e00f44598019045218ec36187d905561d1201ec01b0b5e1b7c0098205054a270c3588247108608a40744027804e00f42ca807a807b008436f803d09de129c00d802700f900f601e802780b201fc2ca80270d9d01fe03980130566008436f801b0b320c5a02cc0210dbe16542378059086d012e010804b0b2a1b3c36f803d09de006c2a4874100fb2aec36a404b8042058436f85490e8202ac2ca806f09de046c009801b13920a9414987d900961d7c46f874311661b82037c06f08dd01c62fa88e280df006c4ae80598d46210437289050279009e01080270dbd012e36f801b0b32029421a40218d960514371801300361b7c10480590b3201fc050807d06da133c014890f06120c4403884310e02001c037804b001206a41a283eb08260084083821f089a10541e981e504f61b4a025c07f00fa1b8c009804b0d9d01c6014890f06220c2426780130096006c104804f0dbe1ddc3b08221073e0224038870103520bbc44c88b3000e0d141f58413004208f410f80cb0f1501f6050807f028a01f42ca801b01621b7c367831b0da102c614f80ab91ce04e2050c07f00261b8c10482610156133c01480a116ba033448740ab80fe022c046c3b10dad022636f849902e2006a03fc6c7045601f602c86d480f71b1c1f4876080b31b8c181805880c709a408d833280b31b8c2fb80130412006c0a285af0b32058402c8099066a0d34271809b0a06149420a82d9096a172c0f486c10696213436782a5129d00960f184b48033055c3ca4013803600642a486df00b623fc01285950bba004a012c013078e1b1c00983c300c60c94071802500fa0a9c03d407d823604e2031c013004a00642a4805b0dbe0ef4076401380c61654031801301c61b2c00d80190a921b7c278805b004a02042d78263034e1ec437c807f01561dec2df82a7052225743c786a31132))) (q (q (ReplayFast.packedGroup 6 0x1e1c00987cb007a2dbc14584790f3600fc230842a80ab01543684067885201dc19580fb06da01bc05282d680ab0a9406f803d82aa1c5a019c6cf00561b9436882a502de037c38b8033054a1c5c41586b707ce019c37484ed07ba11d40c383bd00aa1a0c32f403390561adc1f38067054a16043ef830109c602ba011c6cf0056035c01186e5002603a42d786d500f217dc041807700661dec39987b10202218c25c83bf00a6046c4ae85770d4622ec1b9803d0f1d020e00980e90daa16bc03c85f700fa0db4041877b014e203a041c0130b5e01e41b6807d01d20a9436a80ff0bee088446187330252205c1eb880e80f31b6412c88c30d4a1cac400878480471b9400986cf01d200ac2d780230db2230c3bb40238d9e00ac06b8085002600cc0118863060603bc37140338b5e230c23f4023840a02cc04180130ef61ec44318269006601e40cc86e302b6008c25981c90e1e1e3a042c6cf005619a404286e30026031400d86bb110a032c30d877b07520f043be80c30de1032e009806101a22dc2062c5af01620314461882e818b004c5b885af01061dec37c877f047e189c44c8444810b020c06b80e6807f1fd406640338bee014c06a80848057004c06b803301b61b3c36c80c507821b1c473803f019610a4195896d0056169a062c0ed007f042c062803e81db03b437186690d960fe431b411d82221b2c213837c8227109c37141118e66109c3e440b7822a11e405b844e821701dc07d40ed88520cac02985a6816f045423c8425016e1f3419c824e81b7004c07680330d9e036c37281078da20a8c33482210d960d2443941018ef61f2c39987b1049212e440c828881b71b4401980d70cd2036c36780df0dca088408a8707018a195c4ae409188460244179861481b7004c06d80ec81cb0fbc27040db806619a406b81010d9e039437282db00260a8c08280a7110e1b8c27a8427129e1cac1d486b10e6a210444c80db0b790416151877b0e66088421381290f92205c1eb888681cb1b3c080803301ae09ac37281a700261ccc07284270c821f22081c07d0bee221c1b68407014a1382080c0330cd2035c07086cf0dca01f407f811505b6004c08086d9001e1f343f280130db21b8c0818a3b03c1040e16e86568203045416d80df005b029c007820b11be00b207fc5f706da0efc029857681cb01f400980e50ef500ce01980f681f710a4195822e81ef004c52186d881e715f444a40f180262222077c7b10966031a019c0e10186004c01940ed8d9e03ae36a80e980122252073c5f706da026404d880e81cb004c3e5878f0df216bc15883b50f820c7439d40d184d20342024c04900ad038e21482e1042e0b8a070c013154d037e00986d880c7018c1a240db80fa08ea042c013010602cc1028269015e02140c88095068205ca06bc0130101021605880130106081413480af010a0c52069c0c513b9032e37180cb0dc9033e08d80cd88f20ae406f404d809a1b8a065c4270d95031e1518a251391031637189c710f500060db80008187054c000406580ca000205fc6ed000102ee1c78000817304d400040b582920002059c489000102c608f8000815f06b400040ab890e000200bc017000102a619b8000814b0a64000409d840e000204bc1d500010216305800081071304000407d897e000203dc73d000101e6386800080ef12f400040738cba0002002c005067901c6140800080df0a14000406d87420002034c4630001018e27f800080bb1324000405b8626000202cc5170001015e23d800080ab001425d40538a1a0002026c4cb0001012e2c5800080930c2c000403b899a000201cc7dd0f9900d63a787ba803b12dc369401b89ea0a9c4a740198b26000200ac2b900ad004e2c88000800b117c000c0050032006c2cc86df000205a41e2829f0d8e2db41e186b71126012c009808b0fee0122009c6d1003605a400086530031001602986d90daa001401a801300e6005421e8018802b006c2cc80010dbe0e544d8875b0642079c192874a802700d40028073046e027c36f800100261fec0f3883e800b1b54039801b0b321b7c031801b006a01cc0028599013a016c1c440058da2006400d85990dbe000400284990b5a1a94426879d0dc90016365801b00320ebc0008013000a1f5c1e185430dae049c037400580321d3434b40018002006c00285b90071001600280530002006400d86df002a017402a803b15760074136804d095a1b1c35b889300b101760008015000a1b7c02a803b003a1b1c034849900b901a636f801900a60074026801b0d8e00242cc85ad0d461ab43528885109a0f0c03486ca80bb1b7c00c8053003a0134004801b095a016404b82ab0f5e1b2a02cc2370032006c2cc86df015e012202ac0530105012e1d78018806b141c00c400580a61b642c686df006a126422b801b0b32001457f87f6800b1b7c01a8499003616641c480050d8e004c06b86ca806b006400080350daa005436f80530db2001402688070dbe006c2cc84af095100d601a8001000a1b1c02580150daa006c073826c8097006c00080150032166436f80530db2004c365813b0ec21d7415783af0ece1d3425885ad151e1a8c35288db1082234418088148077000436a40358002005400d85990dbe138c27786e3000a1b1c01a8389002a1b7c27786e309c6006c25684670076) (ReplayFast.packedGroup 6 0x5400d802f00d20d1200dc013001a025418a81d10682009200ac013001a038419f8343062a12d401480b88023038400680b3003e00441d68192801f003425281c2800b16d4002400b8daa000600c801b00160054087800d0036002c0008321001e07cc000804b0039008601083b103e61f5c02787d4801f003400d8015001600ac0248001001e1de4091800d00020c840f9400f8056003c0168a210d9500b601681190dc500b60068001023611e4190802d00661de43c283bf006200d41938122806b1e1422880350efa0ea43bd8231089d00d614a83308063014c240857300a210940184033801a1a4c292848100a20c9c2128073006a08b4018c37306ce011407a8344805b003c0008032801f046c23c804d04d21b8c0078a1a805711e40008763005a00c401582b904960e92018c47904d200c41ac8338806309a42a48001023611e44ba82fd149e109430a402d8eba00043b184790ede00b439481f707621d9c1938119090100b608d816f009a084c00782de802b002c00d8001015a0032007c21308f2000419c8373017e15d40ef83cc801700b4018800b00360034007859b002a234c155800d10021ab430e811b094a05dc1fc8800802b0034007816f00020c843b18015076202f2007c00d094a003c36781290ed5003e00684a50d9e1b8c006895d0d4622642d7859b077e01fc007848c805b012c372400f80a617dc15582bd0cd617341b980a08017002c000808c8017003400d86cf0016152424f80310236003c39a884709ae1a9c3c886a310820adc06387d70bea094a007c00f005a00040258013124100b6006849f09ea0a8c4e4400f8096000400989210a92004c08d800105b600b4399800f041602443e6402d801a166c3ec82ab11a5002e367801b0dc6002c018802d06061cd2019c73100260ef4399402d82361b8c2fb804f00020b6c181873f00261ccc053810708aa097c04983730a29002e3678031001a027c2cd80010642002c388835d0711002e0058013005900c60008160805b003400082690dc6013410980b300da014c0c88095075900760b387bc8037000434b4015807a0032000c04b0dca006400e801b001a004c016849f0b36035c2d686a5021e213401680d7002a000436c83e704b211d4067802a8003003406b811b002a00ec1348000805b003401680388037007406b811b002a00c4009801a800300a452080010065006e00686a70d4a213400d80b100ae1f1c36c825900a9015e00685490b5e01e401ec7290c721d72018c00d002600c401cc3230dc6035c00a888706da017444882e5079e29d2018c0d70dc6221c1b685f70061007600c801c8063245404d8030803b00740098121005b035c016401d807a00e400e8014807b003401c85af0026035c00a86e300ae0db42fb805d054e1d4435886b71132224c01e809b013202ac4b48b3d122a25e4399403d801a17dc2d0844b08aa1054084896915ae15d201cc013002a0f9c36c403192d202aa00ec01d0d9d00b623c8327109e101200ec00d054a1d4435b88930fc1005600c86e501ae038408a82db002a0074016803108f200f401c86cf084e029c2278327158900e623c888706da0174021883a806300b400a8031022600343b7863904de1b42018c2db110e0db42fb805d07de029c02c8969122a21fa016c01502de00e4018888706da17dc02e802d00b500e646c88d700f500b600a816f022a004c2fb80390eca0ad4082401d801a035c0708015094a045416d80130db21b3c0078b3d03da274200ac02d00c61b8c0328015001a1a9c352884d0039005600a86ca80cb00b40318115001a1b8c29484f5093e166c35380c711a61aac4548876805b003403186e3022a0b6c05880130e521ccc01680a70e5a02dc26b872b118e0782031c2db0026221c1b685f707de244444f405b87fe026c1f7830480b302ac05d806280af017407f404987f21a9a01cc00d0eca1e3c4cb881b167900c60888764805f02cc01d8059009100ae006875d0e5206e43af400d80960032011c0b5000d003600c802b00460384009802f0db200c404080670dc61b54033800d0072034c01c80a903c220cc400403180261b6402d8030805700bc009802b01d601063b880c90ec100ae070802f002603ac015403980ca00a404e402b80261b643b8876101ae067c079802b11ce1d1c07281c104fe001c03580fc805f0384011802f00260204087402f81c2008c009802f0d2e2484078800b002601bc08d825f00160b6c00986d90072003a017c02f00460384005801301ae02a40208057035e1b94150811107ce1d4435b889307521f54400873480af046c372801301061b62020c0a900ed00be01780e100461b3c02086e50016004c02b806f835e047202bc013010a1b62020c697005f0384011806f00fa015c0718117021a097c005804108f2076401781eb043603940c4404184be0434020843c810b04340414077802609d2037c6e501c20434011806f00ee040c06f80850226020a042c0a900160782041c2db001e082c38a407781c20ee42cc8023074e004c389406f81c2008c009876500b7016c054887e80b7004c051405788c2059202acacf0ebd00fe02d80b500ad00f602883ef089d008e025802280671c84043402b853a2252011c01901ae00ac3678023006601543c3873f007a0a84458403d80aa)) (q (ReplayFast.packedGroup 4 0x4c00186cf0016020400dc01b001f003c365401b802603a437180f701c20cac021801b12de026c055401b81c20034195836d011e112c19383228007037c37181370dc6000c00880d70016006c0118005002f005c012c0e10656014c0fe80aa800b003406b86e300460cac2cd80890e52129459e86a30d4a210c426800501be003413f853f01b2149416384828047000400980e901e6010413f401b80161b8c0018007003a03c400bc6e501c2037c0068009008e166c2d686a30d4a210c42682c70909001606f800d0b362bec3af816b00090056000801301c202d407480f30082006a008c0e1009a0824130801700be001a001c0df0dc604dc000800d01be166c00880d7002a000c01186cb094a007c3ae8787111e16b435686a5110a213412c82c7004e088c2da88eb070a216a00fc6e30656014c0fb801f06da01742b640238026008c07c80f3019209fa011c001001a1d84397815d0eed0056011801101ae1b8c00a8007003a1b2c368801f801a1b8c19580330556212c367401d80a6017401f40158002004c070801101ae005407480f30082001c00dc8e7006e070404b80e4802b004c00680df01c2000406b88e50ec2093439787770b5e06e4461878b11ce065a008c0130dc6014c02680b3041201b406b8011000e0b1403885710656) (q (ReplayFast.packedGroup 3 0x1b3c3518841011604f2000c0df000204dc37140018026002c04080090026000c005808100021b8c01280f68003000400980e101d203cc02080c109ce239c03580e501b9000e06f86e3026e002c001800f0026000c00580810dc600140748016800b1b8c001801100160014003801d01e1000e009800b0102000c004c01b0d9d000e009800d0016020400186e300520054074802506421c44010800d01be038400480610b3616b437486a10d4a088c12c8075004d005600986e3000600a400580810eba1ca400f80150046001a014c04d01c2003402980b3041221ac0e281ce801f00a400786ce8053037c20880e08007) (ReplayFast.packedGroup 1 0x32002c0008005000e16b4356861d00061752003c59b0019001624f800c8007037c1d4800d01c2000424f859b0b5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479626 : (runProg 6 (evenMask 217) (s2479626,get4 s2479626 0) p2479626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h28 h44 h58 h64 h94 h122 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s2479626 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1215,Z2371,Z3318⟩,⟨Z483,Z1501,(R Z2615 u35 35),Z3787⟩,⟨Z787,Z1712,Z2781,Z3955⟩,⟨Z1001,(R u44 Z2118 44),(R u57 Z2924 57),Z4044⟩⟩,⟨⟨Z182,(R u57 Z1239 57),Z2414,Z3534⟩,⟨Z574,Z1517,Z2654,Z3854⟩,⟨(R u65 Z843 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2804,Z3976⟩,⟨Z1051,(R (R Z2221 u108 108) u123 123),(R u57 Z3010 57),Z4070⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1366 u11 11) u19 19) u28 28),Z2470,Z3593⟩,⟨Z631,Z1588,Z2677,Z3882⟩,⟨Z904,(R u101 Z1892 101),(R Z2853 u103 103),Z3998⟩,⟨Z1102,(R u60 (R u44 Z2239 44) 60),(R Z3183 u58 58),Z4132⟩⟩,⟨⟨Z440,Z1428,Z2542,Z3666⟩,⟨(R Z704 u94 94),(R (R Z1628 u28 28) u64 64),(R (R Z2748 u113 113) u125 125),(R u3 Z3929 3)⟩,⟨Z956,Z2011,Z2889,Z4019⟩,⟨(R u71 Z1169 71),Z2343,(R Z3262 u123 123),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1221,Z2375,Z3337⟩,⟨Z520,Z1505,Z2626,Z3805⟩,⟨Z794,Z1749,Z2788,Z3960⟩,⟨Z1009,(R u44 Z2130 44),(R (R u57 Z2929 57) u58 58),Z4049⟩⟩,⟨⟨Z187,Z1305,(R Z2432 u103 103),Z3564⟩,⟨Z586,Z1521,Z2659,Z3861⟩,⟨Z875,Z1847,Z2811,Z3981⟩,⟨Z1058,(R u60 (R u44 Z2226 44) 60),(R u57 Z3015 57),Z4074⟩⟩,⟨⟨(R u71 Z364 71),Z1384,Z2477,Z3613⟩,⟨Z638,Z1592,Z2685,(R u3 Z3897 3)⟩,⟨Z909,(R u37 Z1910 37),Z2859,Z4002⟩,⟨Z1115,(R u37 Z2278 37),Z3211,Z4136⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z1437,Z2557,Z3710⟩,⟨(R u71 Z740 71),(R (R Z1632 u28 28) u64 64),Z2758,Z3939⟩,⟨(R Z966 u67 67),Z2052,Z2900,Z4027⟩,⟨(R u71 Z1175 71),Z2349,Z3294,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1225,Z2380,Z3420⟩,⟨Z526,Z1509,(R (R Z2644 u113 113) u123 123),Z3826⟩,⟨Z798,Z1753,Z2794,Z3964⟩,⟨Z1018,Z2161,(R u122 (R u121 Z2980 121) 122),Z4057⟩⟩,⟨⟨Z284,(R Z1313 u58 58),Z2439,Z3570⟩,⟨(R Z596 u108 108),Z1566,Z2663,Z3873⟩,⟨Z891,(R Z1865 u108 108),Z2834,Z3987⟩,⟨(R Z1072 u69 69),(R u60 (R u44 Z2231 44) 60),(R u57 Z3110 57),Z4105⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1391 u89 89) u123 123),Z2485,Z3617⟩,⟨Z652,Z1598,(R Z2694 u124 124),(R u3 Z3905 3)⟩,⟨Z916,(R u101 Z1934 101),Z2872,Z4010⟩,⟨Z1125,(R u101 Z2311 101),(R Z3235 u64 64),Z4141⟩⟩,⟨⟨Z472,Z1469,(R Z2566 u58 58),Z3756⟩,⟨(R u71 Z748 71),Z1641,Z2766,Z3943⟩,⟨(R (R (R Z991 u4 4) u19 19) u28 28),Z2056,Z2908,Z4032⟩,⟨Z1195,Z2361,Z3304,Z4161⟩⟩⟩,⟨⟨⟨Z87,Z1229,(R (R Z2404 u15 15) u39 39),Z3509⟩,⟨Z538,Z1513,(R u60 Z2649 60),Z3830⟩,⟨Z802,(R Z1762 u97 97),Z2799,Z3972⟩,⟨Z1022,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u60 (R u57 Z3000 57) 60),Z4061⟩⟩,⟨⟨Z293,(R (R (R Z1362 u11 11) u19 19) u28 28),Z2450,Z3577⟩,⟨(R (R (R Z621 u5 5) u9 9) u15 15),Z1583,(R u60 Z2667 60),Z3877⟩,⟨Z897,(R Z1869 u108 108),Z2841,Z3993⟩,⟨Z1083,(R u60 (R u44 Z2235 44) 60),Z3158,Z4109⟩⟩,⟨⟨(R u65 Z415 65),Z1422,(R u57 Z2493 57),Z3635⟩,⟨Z687,Z1605,Z2722,(R u3 Z3921 3)⟩,⟨Z948,(R u101 Z1939 101),(R Z2885 u64 64),Z4015⟩,⟨(R u71 Z1161 71),Z2332,Z3257,Z4146⟩⟩,⟨⟨Z479,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2586,Z3778⟩,⟨Z770,(R Z1655 u94 94),Z2771,Z3951⟩,⟨(R (R Z996 u4 4) u28 28),(R Z2060 u103 103),(R u57 Z2919 57),Z4038⟩,⟨Z1209,Z2367,(R Z3311 u124 124),Z1209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1217,Z2372,Z3324⟩,⟨Z484,Z1502,(R Z2616 u19 19),Z3789⟩,⟨Z788,Z1726,Z2783,Z3956⟩,⟨Z1002,(R u44 Z2121 44),(R u57 Z2925 57),Z4045⟩⟩,⟨⟨Z184,(R u57 Z1242 57),Z2415,Z3548⟩,⟨Z575,Z1518,(R u60 Z2655 60),Z3858⟩,⟨(R u65 Z849 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2805,Z3978⟩,⟨Z1053,(R (R Z2222 u105 105) u123 123),(R u57 Z3011 57),Z4071⟩⟩,⟨⟨(R u71 Z330 71),Z1372,Z2471,Z3596⟩,⟨Z632,Z1589,Z2679,Z3883⟩,⟨Z905,(R u101 Z1901 101),(R Z2856 u103 103),Z3999⟩,⟨Z1105,(R u60 (R u44 Z2240 44) 60),(R (R Z3184 u58 58) u64 64),Z4133⟩⟩,⟨⟨Z452,Z1431,Z2545,Z3668⟩,⟨(R u71 Z733 71),(R (R Z1629 u28 28) u64 64),Z2753,(R u3 Z3931 3)⟩,⟨Z958,(R (R Z2033 u8 8) u39 39),Z2894,Z4022⟩,⟨(R u71 Z1171 71),Z2345,(R (R Z3263 u123 123) u125 125),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1222,Z2376,Z3339⟩,⟨Z522,Z1506,Z2639,Z3816⟩,⟨Z795,Z1750,Z2791,Z3961⟩,⟨Z1012,(R u44 Z2132 44),(R u122 (R u121 Z2977 121) 122),Z4050⟩⟩,⟨⟨(R Z188 u67 67),(R (R Z1310 u28 28) u58 58),(R Z2434 u103 103),Z3566⟩,⟨Z593,Z1553,Z2660,Z3862⟩,⟨Z877,Z1851,Z2817,Z3982⟩,⟨Z1064,(R u44 Z2227 44),(R u60 (R u44 Z3060 44) 60),Z4075⟩⟩,⟨⟨(R u71 Z365 71),(R Z1388 u89 89),(R Z2482 u108 108),Z3614⟩,⟨Z644,Z1594,Z2686,(R u3 Z3899 3)⟩,⟨Z912,(R u37 Z1913 37),Z2860,Z4005⟩,⟨Z1121,(R u37 Z2291 37),(R Z3232 u64 64),Z4138⟩⟩,⟨⟨Z467,(R Z1444 u124 124),(R Z2562 u58 58),Z3713⟩,⟨(R u71 Z742 71),Z1637,Z2760,Z3940⟩,⟨(R Z968 u67 67),Z2053,Z2901,Z4028⟩,⟨Z1177,Z2356,Z3298,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1226,Z2381,Z3447⟩,⟨Z529,Z1510,(R (R Z2646 u113 113) u123 123),Z3827⟩,⟨Z799,Z1754,Z2795,Z3965⟩,⟨Z1019,(R (R Z2165 u105 105) u108 108),(R u122 (R u121 Z2981 121) 122),Z4058⟩⟩,⟨⟨Z285,(R (R Z1314 u28 28) u58 58),(R u44 Z2440 44),Z3572⟩,⟨(R Z597 u108 108),Z1580,(R u60 Z2664 60),Z3874⟩,⟨Z892,(R Z1866 u108 108),Z2836,Z3990⟩,⟨(R Z1075 u69 69),(R u44 Z2232 44),(R u57 Z3111 57),Z4106⟩⟩,⟨⟨(R u71 Z369 71),(R Z1392 u123 123),(R Z2486 u108 108),Z3619⟩,⟨Z657,Z1600,(R Z2697 u124 124),(R u3 Z3907 3)⟩,⟨Z944,(R u101 Z1936 101),(R Z2880 u64 64),Z4011⟩,⟨(R Z1126 u94 94),(R u101 Z2317 101),(R Z3236 u64 64),Z4142⟩⟩,⟨⟨Z473,Z1470,(R Z2567 u58 58),Z3773⟩,⟨(R u71 Z751 71),Z1650,Z2767,Z3944⟩,⟨(R (R Z992 u19 19) u28 28),Z2057,Z2909,Z4033⟩,⟨Z1197,Z2362,Z3305,Z4163⟩⟩⟩,⟨⟨⟨Z178,Z1231,Z2409,Z3512⟩,⟨(R Z541 u67 67),Z1514,Z2650,Z3833⟩,⟨Z803,(R Z1763 u97 97),Z2800,Z3973⟩,⟨Z1023,(R (R Z2218 u105 105) u108 108),(R u60 (R u57 Z3001 57) 60),Z4063⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1363 u19 19) u28 28),Z2463,Z3579⟩,⟨Z626,Z1584,Z2670,Z3879⟩,⟨Z901,(R Z1870 u108 108),Z2843,Z3994⟩,⟨Z1087,(R u44 Z2236 44),(R (R Z3179 u58 58) u64 64),Z4110⟩⟩,⟨⟨(R u65 Z418 65),Z1423,(R u57 Z2499 57),Z3661⟩,⟨(R Z699 u94 94),Z1606,(R u101 Z2729 101),(R u3 Z3923 3)⟩,⟨Z950,(R u101 Z1940 101),Z2886,Z4016⟩,⟨(R u71 Z1163 71),Z2335,(R (R Z3258 u123 123) u125 125),Z4147⟩⟩,⟨⟨Z480,(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2590 u113 113),Z3780⟩,⟨Z774,(R Z1656 u94 94),Z2773,Z3952⟩,⟨Z997,(R Z2061 u103 103),(R u57 Z2920 57),Z4041⟩,⟨Z1210,Z2368,(R Z3312 u124 124),Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1219,Z2373,Z3333⟩,⟨Z490,Z1503,(R (R Z2618 u19 19) u35 35),Z3792⟩,⟨Z790,Z1729,Z2784,Z3958⟩,⟨Z1004,Z2124,(R u57 Z2927 57),Z4046⟩⟩,⟨⟨Z185,(R u57 Z1248 57),Z2418,Z3551⟩,⟨Z577,Z1519,(R u60 Z2656 60),Z3859⟩,⟨(R (R Z859 u89 89) u113 113),Z1818,Z2806,Z3979⟩,⟨Z1054,(R u44 Z2224 44),(R u57 Z3012 57),Z4072⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1373,Z2475,Z3602⟩,⟨Z635,Z1590,Z2680,Z3886⟩,⟨Z906,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2857 u103 103),Z4000⟩,⟨Z1108,(R u60 (R u44 Z2242 44) 60),(R u122 Z3201 122),Z4134⟩⟩,⟨⟨Z456,Z1432,Z2548,Z3670⟩,⟨(R u71 Z736 71),(R Z1630 u64 64),Z2754,(R u3 Z3935 3)⟩,⟨Z961,Z2049,Z2895,Z4025⟩,⟨(R u71 Z1172 71),Z2346,Z3292,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1223,Z2377,Z3341⟩,⟨Z523,Z1507,(R (R Z2641 u113 113) u123 123),Z3820⟩,⟨Z796,Z1751,Z2792,Z3962⟩,⟨Z1016,Z2135,(R u122 (R u121 Z2978 121) 122),Z4053⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z1311 u28 28) u58 58),Z2435,Z3568⟩,⟨(R Z594 u108 108),Z1557,(R u60 Z2661 60),Z3864⟩,⟨Z879,Z1856,(R (R Z2829 u23 23) u39 39),Z3983⟩,⟨Z1067,(R u44 Z2228 44),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4077⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1389 u89 89) u123 123),(R Z2483 u108 108),Z3615⟩,⟨(R Z647 u69 69),Z1595,Z2689,(R u3 Z3901 3)⟩,⟨Z914,(R u101 Z1932 101),Z2863,Z4008⟩,⟨(R Z1123 u94 94),Z2299,(R Z3233 u64 64),Z4139⟩⟩,⟨⟨Z469,(R Z1446 u124 124),(R Z2563 u58 58),Z3733⟩,⟨(R u71 Z745 71),Z1638,Z2762,Z3941⟩,⟨(R Z969 u67 67),Z2054,Z2906,Z4029⟩,⟨Z1182,Z2358,Z3299,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1227,Z2382,Z3472⟩,⟨Z531,Z1511,Z2647,Z3828⟩,⟨Z800,(R Z1760 u97 97),Z2796,Z3968⟩,⟨Z1020,Z2170,(R u122 (R u121 Z2982 121) 122),Z4059⟩⟩,⟨⟨Z287,(R (R Z1335 u89 89) u94 94),Z2444,Z3574⟩,⟨(R Z598 u108 108),Z1581,(R u60 Z2665 60),Z3875⟩,⟨Z894,Z1867,Z2837,Z3991⟩,⟨Z1076,(R u60 (R u44 Z2233 44) 60),(R u57 Z3112 57),Z4107⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1393 u89 89) u123 123),(R Z2487 u108 108),Z3620⟩,⟨Z659,Z1603,Z2700,(R u3 Z3909 3)⟩,⟨Z945,(R u101 Z1937 101),(R Z2881 u64 64),Z4012⟩,⟨(R Z1127 u94 94),(R (R Z2325 u105 105) u125 125),Z3246,Z4143⟩⟩,⟨⟨Z477,Z1487,(R u122 Z2578 122),Z3775⟩,⟨Z754,(R Z1653 u94 94),Z2768,Z3945⟩,⟨(R (R (R Z994 u4 4) u19 19) u28 28),(R Z2058 u103 103),Z2910,Z4034⟩,⟨Z1200,Z2365,Z3306,Z4164⟩⟩⟩,⟨⟨⟨Z179,Z1232,Z2411,Z3515⟩,⟨(R Z545 u67 67),Z1515,Z2651,Z3835⟩,⟨Z804,Z1799,Z2801,Z3974⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z2219 u105 105) u108 108) u123 123),(R u60 (R u57 Z3002 57) 60),Z4064⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1364 u11 11) u28 28),Z2464,Z3589⟩,⟨Z628,Z1585,Z2674,Z3880⟩,⟨Z902,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2845,Z3995⟩,⟨Z1091,(R u60 (R u44 Z2237 44) 60),(R (R Z3180 u58 58) u64 64),Z4112⟩⟩,⟨⟨(R u65 Z424 65),Z1425,(R (R Z2511 u17 17) u33 33),Z3663⟩,⟨(R Z701 u94 94),Z1608,(R u101 Z2736 101),(R u3 Z3925 3)⟩,⟨Z952,(R u101 Z1941 101),Z2887,Z4017⟩,⟨(R u71 Z1165 71),Z2339,(R (R Z3259 u123 123) u125 125),Z4148⟩⟩,⟨⟨Z481,(R (R Z1497 u94 94) u125 125),Z2594,Z3783⟩,⟨Z777,Z1657,Z2776,Z3953⟩,⟨Z999,(R u57 Z2067 57),(R u57 Z2922 57),Z4042⟩,⟨Z1212,Z2369,(R Z3313 u124 124),Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1220,Z2374,Z3335⟩,⟨Z491,Z1504,(R (R Z2619 u19 19) u35 35),Z3795⟩,⟨Z791,(R (R Z1734 u2 2) u33 33),Z2786,Z3959⟩,⟨Z1005,(R u44 Z2128 44),(R u57 Z2928 57),Z4048⟩⟩,⟨⟨Z186,Z1288,Z2420,Z3563⟩,⟨Z578,Z1520,(R u60 Z2658 60),Z3860⟩,⟨Z864,Z1845,Z2808,Z3980⟩,⟨Z1056,(R u44 Z2225 44),(R u57 Z3014 57),Z4073⟩⟩,⟨⟨(R u71 Z361 71),Z1375,Z2476,Z3604⟩,⟨Z637,Z1591,Z2683,(R u3 Z3895 3)⟩,⟨Z907,(R u37 Z1906 37),(R Z2858 u103 103),Z4001⟩,⟨Z1112,(R u60 (R u44 Z2243 44) 60),(R (R Z3208 u94 94) u125 125),Z4135⟩⟩,⟨⟨Z459,Z1434,Z2554,Z3691⟩,⟨(R u71 Z739 71),(R (R Z1631 u28 28) u64 64),Z2755,(R u3 Z3937 3)⟩,⟨(R Z964 u67 67),Z2051,Z2898,Z4026⟩,⟨(R u71 Z1174 71),Z2348,Z3293,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1224,Z2378,Z3415⟩,⟨Z525,Z1508,(R (R Z2642 u113 113) u123 123),Z3823⟩,⟨Z797,Z1752,Z2793,Z3963⟩,⟨Z1017,(R Z2142 u58 58),(R u122 (R u121 Z2979 121) 122),Z4056⟩⟩,⟨⟨Z267,(R (R Z1312 u28 28) u58 58),(R u44 Z2436 44),Z3569⟩,⟨(R Z595 u108 108),Z1560,(R u60 Z2662 60),Z3868⟩,⟨Z882,Z1857,Z2833,Z3984⟩,⟨(R Z1070 u69 69),(R u60 (R u44 Z2229 44) 60),(R u57 Z3106 57),Z4078⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1390 u89 89) u123 123),(R Z2484 u108 108),Z3616⟩,⟨(R Z651 u69 69),Z1597,Z2692,(R u3 Z3903 3)⟩,⟨Z915,(R u101 Z1933 101),Z2866,Z4009⟩,⟨(R Z1124 u94 94),(R u101 Z2304 101),(R Z3234 u64 64),Z4140⟩⟩,⟨⟨Z470,Z1447,(R Z2565 u58 58),Z3752⟩,⟨(R u71 Z746 71),Z1639,Z2764,Z3942⟩,⟨Z970,Z2055,Z2907,Z4030⟩,⟨Z1193,Z2359,Z3300,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1228,Z2388,Z3508⟩,⟨Z535,Z1512,Z2648,Z3829⟩,⟨Z801,(R Z1761 u97 97),Z2798,Z3971⟩,⟨Z1021,Z2214,(R (R u122 Z2998 122) u124 124),Z4060⟩⟩,⟨⟨Z290,Z1341,(R u44 Z2446 44),Z3575⟩,⟨Z599,Z1582,Z2666,Z3876⟩,⟨Z895,(R Z1868 u108 108),Z2839,Z3992⟩,⟨Z1080,(R u44 Z2234 44),(R u57 Z3118 57),Z4108⟩⟩,⟨⟨Z386,Z1421,(R u57 Z2490 57),Z3632⟩,⟨Z685,Z1604,(R u37 Z2703 37),(R u3 Z3915 3)⟩,⟨Z947,(R u101 Z1938 101),(R Z2884 u64 64),Z4013⟩,⟨(R Z1128 u94 94),Z2329,Z3247,Z4145⟩⟩,⟨⟨Z478,(R (R Z1494 u89 89) u94 94),(R u122 Z2584 122),Z3776⟩,⟨Z758,(R Z1654 u94 94),Z2770,Z3948⟩,⟨(R (R (R Z995 u4 4) u19 19) u28 28),(R Z2059 u103 103),Z2911,Z4035⟩,⟨(R (R Z1205 u8 8) u23 23),Z2366,Z3310,Z4167⟩⟩⟩,⟨⟨⟨Z181,Z1233,Z2412,Z3522⟩,⟨Z546,Z1516,(R u60 Z2652 60),Z3837⟩,⟨(R u65 Z840 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2802,Z3975⟩,⟨Z1050,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u60 (R u57 Z3003 57) 60),Z4067⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1365 u11 11) u19 19) u28 28),Z2465,Z3591⟩,⟨Z629,Z1586,Z2676,Z3881⟩,⟨Z903,(R u101 Z1891 101),Z2850,Z3997⟩,⟨Z1094,(R u44 Z2238 44),(R (R Z3181 u58 58) u64 64),Z4113⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1426,Z2541,Z3665⟩,⟨(R Z702 u94 94),(R Z1627 u28 28),(R u101 Z2742 101),(R u3 Z3927 3)⟩,⟨Z954,Z1957,Z2888,Z4018⟩,⟨(R u71 Z1167 71),Z2341,(R (R Z3260 u123 123) u125 125),Z4149⟩⟩,⟨⟨Z482,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2595,Z3784⟩,⟨(R (R Z780 u8 8) u15 15),(R Z1658 u94 94),Z2780,Z3954⟩,⟨Z1000,Z2117,(R u57 Z2923 57),Z4043⟩,⟨Z1213,Z2370,(R Z3316 u124 124),Z1213⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479626 ok2479626)
