import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (lf 155653) (lf 24741763391523) (lf 125908377215173) (lf 3326211)) (node (lf 1140957193) (lf 792726454291169416) (lf 120960776315028) (lf 3522869)) (node (lf 30238650343447) (lf 132504104607917) (lf 53332689952801) (lf 3211631)) (node (lf 6375596059) (lf 106115557138605) (lf 1941677) (lf 105565330604086))) (node (node (lf 11074084997) (lf 125905692565667) (lf 5436416009) (lf 3260687)) (node (lf 7674638256168252833928) (lf 90673421238059478307651620) (lf 999917878962077846) (lf 3522881)) (node (lf 819742003801809042) (lf 417811) (lf 13060772241828668530722) (lf 3359103)) (node (lf 35736342749213) (lf 35738356211759) (lf 7583965233) (lf 1638472))) (node (node (lf 9740205152083120300036) (lf 8412526040113757855876) (lf 1941725) (lf 3195163)) (node (lf 29139004497941) (lf 11879702695) (lf 6376104027) (lf 3391829)) (node (lf 720660063086346376) (lf 30239992635415) (lf 130857387475110) (lf 1245208)) (node (lf 123705863954589) (lf 105565935485086) (lf 974951) (lf 123705863954589))) (node (node (lf 95118293082253) (lf 127005875314855) (lf 132506252353681) (lf 3326247)) (node (lf 86321931657349) (lf 62126769446957) (lf 14832803997) (lf 3342687)) (node (lf 85835946946058649289785356) (lf 4093992987) (lf 7449960547) (lf 100067101294636)) (node (lf 8265006124671624773784) (lf 141300197728433) (lf 210014103650366) (lf 8265006124671624773784)))) (node (node (node (lf 1204357) (lf 29140078370853) (lf 15369543813) (lf 3424517)) (node (lf 5435957257) (lf 1400875) (lf 52232641470487) (lf 3506487)) (node (lf 47832447049751) (lf 132504104607889) (lf 1585320401323032608) (lf 3342703)) (node (lf 10805829783) (lf 12953559213) (lf 7584210991) (lf 126456051843126))) (node (node (lf 13221666949) (lf 125905692598437) (lf 936859236700815496) (lf 3490065)) (node (lf 5570224147) (lf 130304812916909) (lf 119311441764505) (lf 3227975)) (node (lf 10330320810210796666888) (lf 1387141674136125460) (lf 15839568068) (lf 3473791)) (node (lf 18143888220177) (lf 4362592287) (lf 1153054011731837104) (lf 1736788))) (node (node (lf 110512261111941) (lf 56628540153895) (lf 1712209) (lf 3375389)) (node (lf 46732801155093) (lf 16040452267) (lf 1810525) (lf 3359063)) (node (lf 972865490711134344) (lf 11437260579116744491030) (lf 7584145509) (lf 126454307012636)) (node (lf 88521223381137) (lf 35738356162593) (lf 7986798647) (lf 88521223381137))) (node (node (lf 10537246853) (lf 1035923583082487970) (lf 6107619411) (lf 3309867)) (node (lf 117108257235077) (lf 62126769446929) (lf 53332690034775) (lf 3490145)) (node (lf 88521223348365) (lf 1414164371210584090) (lf 1941613) (lf 123156845821996)) (node (lf 1335331) (lf 1153027620231151776) (lf 17248821441) (lf 1335331)))) (node (node (node (lf 1089541) (lf 29140078338053) (lf 179227241021511) (lf 3514795)) (node (lf 9731940489) (lf 7181017131) (lf 12618104422856248573974) (lf 3440955)) (node (lf 100615582834835) (lf 8855301943827363070096) (lf 9445746397716005191888) (lf 3391859)) (node (lf 12819095707) (lf 12685058205) (lf 13503521126143666995246) (lf 123158187999296))) (node (node (lf 22541129293829) (lf 99517413499013) (lf 876635) (lf 3277079)) (node (lf 84672462880915) (lf 8707709974640019669132) (lf 123709622493385) (lf 3244363)) (node (lf 1261025489527668744) (lf 103915996881045) (lf 129757741613220) (lf 92369177608216)) (node (lf 53328528777233) (lf 516143) (lf 1153054011597390000) (lf 126459138850916))) (node (node (lf 110512261243017) (lf 10846928735012546469922) (lf 1513271052884049936) (lf 3490077)) (node (lf 46732801122309) (lf 8781505959783715651750) (lf 53332555767837) (lf 3539287)) (node (lf 1946378259) (lf 11437512784544503480342) (lf 7584145449) (lf 105564391079976)) (node (lf 123705863938193) (lf 11806208975238779502624) (lf 1941693) (lf 123705863938193))) (node (node (lf 385041) (lf 22542605918217) (lf 51132995624981) (lf 3522861)) (node (lf 117110136348821) (lf 132503030849709) (lf 6376087639) (lf 3228003)) (node (lf 8117414157133615939724) (lf 4362575901) (lf 16175177957) (lf 100067638165556)) (node (lf 2886000675) (lf 55531042054213) (lf 3195139) (lf 2886000675)))) (node (node (node (lf 4630585349) (lf 95119098552483) (lf 15436792007) (lf 3326217)) (node (lf 14026940553) (lf 11678343330) (lf 122060287959238) (lf 3408193)) (node (lf 118209782161559) (lf 3557187603) (lf 9445746396616225063072) (lf 3449251)) (node (lf 14966841503) (lf 4362592311) (lf 1974385) (lf 116561655005256))) (node (node (lf 40134925950981) (lf 6641602578041397330052) (lf 1941713) (lf 3408153)) (node (lf 46730922074131) (lf 7449485359) (lf 1008925627905638600) (lf 3211601)) (node (lf 119307817394327) (lf 12148048020) (lf 108203214782563297027211302) (lf 109961363914776)) (node (lf 53330676293657) (lf 106115691372719) (lf 811091) (lf 1884262))) (node (node (lf 1155085) (lf 100616656707747) (lf 15101206673) (lf 3211559)) (node (lf 117108257235091) (lf 35737416622121) (lf 15101305045) (lf 3211615)) (node (lf 10604470418) (lf 12752183462) (lf 6778593321) (lf 123156577386536)) (node (lf 123708011454617) (lf 106115691421857) (lf 7449862207) (lf 123708011454617))) (node (node (lf 1433745) (lf 97318121824421) (lf 12544200348022960848916) (lf 3391797)) (node (lf 7822230220957683957892) (lf 106114751766697) (lf 15034212510) (lf 3457383)) (node (lf 2214846487) (lf 35738221977645) (lf 16175177901) (lf 123157382692916)) (node (lf 11208532131) (lf 1459221259681832964) (lf 3260675) (lf 11208532131))))) (node (node (node (node (lf 286725) (lf 29139809902627) (lf 117111478853765) (lf 3350935)) (node (lf 5435957261) (lf 92919873962120) (lf 118761551593620) (lf 3359031)) (node (lf 47830836387863) (lf 106114751733905) (lf 1585320401457348688) (lf 3260783)) (node (lf 4228112407) (lf 106115557138589) (lf 1957999) (lf 109963377180726))) (node (node (lf 10000375941) (lf 125906229436579) (lf 110514274869385) (lf 3293455)) (node (lf 1204243) (lf 90673421184014633310388236) (lf 122060220711062) (lf 3547567)) (node (lf 963857191877664914) (lf 1482805) (lf 1876069) (lf 3383707)) (node (lf 35736342749209) (lf 35738356211743) (lf 13577312605488510795824) (lf 125358553464916))) (node (node (lf 92918464454789) (lf 1368103) (lf 1810573) (lf 3244315)) (node (lf 46731190542357) (lf 12819243183) (lf 6241869851) (lf 3424597)) (node (lf 7969714099905612644488) (lf 34638307581975) (lf 15503769766) (lf 92369446043676)) (node (lf 106113677910169) (lf 105015575691422) (lf 974935) (lf 106113677910169))) (node (node (lf 10537279629) (lf 127005875298467) (lf 5839167571) (lf 3424553)) (node (lf 99516339658901) (lf 62125695672337) (lf 14832803997) (lf 3375457)) (node (lf 85837127537679366701088780) (lf 4228210715) (lf 7449960491) (lf 105564659515436)) (node (lf 8265006124671624773776) (lf 141300197630113) (lf 1720439936224313406) (lf 8265006124671624773776)))) (node (node (node (lf 1335429) (lf 24741763391493) (lf 125908377182341) (lf 3449251)) (node (lf 3288604689) (lf 3154485291) (lf 12618104422856248672326) (lf 3522871)) (node (lf 10256632915856673923090) (lf 7084346957107568115856) (lf 141302345441489) (lf 3457393)) (node (lf 12819112095) (lf 12953559197) (lf 7449960551) (lf 1490998))) (node (node (lf 13221798021) (lf 99517145063557) (lf 972888033719779464) (lf 3277077)) (node (lf 10134659219) (lf 6936768500368374268044) (lf 123709622509769) (lf 3293511)) (node (lf 1261025489527685140) (lf 1387137825643986964) (lf 15839568036) (lf 3506559)) (node (lf 35736342732825) (lf 4228309039) (lf 1085498367919390896) (lf 1753174))) (node (node (lf 92919001391241) (lf 30239724199971) (lf 62128917192777) (lf 3391773)) (node (lf 29139004465157) (lf 12819226791) (lf 53332555817045) (lf 3408215)) (node (lf 972865490711117960) (lf 11437512784544503578662) (lf 6913040457) (lf 1277980)) (node (lf 106113677893785) (lf 11806208975238779502624) (lf 7986667575) (lf 106113677893785))) (node (node (lf 11611119757) (lf 1035927981531652258) (lf 5839151123) (lf 3391789)) (node (lf 117110136316053) (lf 91882494582086001678942224) (lf 6510338139) (lf 3514795)) (node (lf 103914654638229) (lf 1548349) (lf 59930565189677) (lf 125355869110316)) (node (lf 2617548835) (lf 1153027620231053472) (lf 141303419248833) (lf 2617548835)))) (node (node (node (lf 872488965) (lf 55528894341157) (lf 127008023060679) (lf 3547567)) (node (lf 10805715085) (lf 7181000739) (lf 122610110881991) (lf 3522875)) (node (lf 118207768879251) (lf 3691421747) (lf 9445746397716005191840) (lf 3424627)) (node (lf 14966579355) (lf 12684992669) (lf 132507192058031) (lf 125357211287616))) (node (node (lf 40133315338245) (lf 125906229502117) (lf 22146793562) (lf 3293463)) (node (lf 1220629) (lf 8707709976289488437388) (lf 123709622493337) (lf 3260747)) (node (lf 84122774184073) (lf 103366241058964) (lf 1892455) (lf 94568200896536)) (node (lf 53330676293661) (lf 516127) (lf 974947) (lf 131956697071716))) (node (node (lf 756688309946753156) (lf 10847144907794660253730) (lf 15101206729) (lf 3522845)) (node (lf 83417800140907063963435012) (lf 1450033) (lf 1567305453124927572) (lf 3359067)) (node (lf 6107144219) (lf 93696104730988573316399126) (lf 6912811049) (lf 109962437656616)) (node (lf 123708011454621) (lf 1441187619047604256) (lf 1810621) (lf 123708011454621))) (node (node (lf 385055) (lf 2751782949) (lf 1531274456545771588) (lf 3178801)) (node (lf 117110136283269) (lf 106114751783081) (lf 6376054815) (lf 3391845)) (node (lf 8117414155484147122316) (lf 4094074925) (lf 132507057823917) (lf 105565196386356)) (node (lf 6644097059) (lf 46734143692805) (lf 3219847) (lf 6644097059)))) (node (node (node (lf 78582687194285503361908741) (lf 99517145063587) (lf 1646665) (lf 3162383)) (node (lf 11879587985) (lf 1417261) (lf 999917878962077846) (lf 3440961)) (node (lf 100615985488019) (lf 450611) (lf 6913040483) (lf 3187075)) (node (lf 8191210140627843104918) (lf 4362592303) (lf 7584211025) (lf 125357748158536))) (node (node (lf 22541666230281) (lf 8412526040113757855906) (lf 1810629) (lf 3424537)) (node (lf 29139004465171) (lf 7449468971) (lf 1008925627905638552) (lf 3342673)) (node (lf 119307280507017) (lf 103366241058964) (lf 131407143297191) (lf 116558433779736)) (node (lf 53330676293649) (lf 106115691372703) (lf 811059) (lf 1966192))) (node (node (lf 24740152582149) (lf 127004935774371) (lf 16174948497) (lf 3227943)) (node (lf 99516339626131) (lf 62126769446959) (lf 1843421) (lf 3277151)) (node (lf 1286173) (lf 12752183446) (lf 7583899689) (lf 125355600674856)) (node (lf 123708011454609) (lf 141300197744829) (lf 210014640652382) (lf 123708011454609))) (node (node (lf 1433759) (lf 92919941079177) (lf 1531274456545656852) (lf 3424565)) (node (lf 1237015) (lf 97318390276241) (lf 14967029918) (lf 3391851)) (node (lf 4228128799) (lf 35738221977629) (lf 1941733) (lf 125356405981236)) (node (lf 11476967587) (lf 14295834821) (lf 3285391) (lf 11476967587))))) (node (node (node (node (lf 286739) (lf 29140078338083) (lf 125907571875973) (lf 3391749)) (node (lf 2214731785) (lf 96768366002312) (lf 120960574849172) (lf 3408183)) (node (lf 47832447000599) (lf 132504104607913) (lf 1585320401457348640) (lf 3285391)) (node (lf 6375596055) (lf 12953559221) (lf 7584211051) (lf 117659958689846))) (node (node (lf 11074117765) (lf 99517413531813) (lf 119310502109321) (lf 3326223)) (node (lf 1812111379) (lf 90673421238059478307602444) (lf 123709622509781) (lf 3178821)) (node (lf 963870386419851410) (lf 11363464594523139899412) (lf 6778806341) (lf 3408255)) (node (lf 53328528793625) (lf 4362592311) (lf 141303419117745) (lf 126458065109076))) (node (node (lf 92919001325701) (lf 30239321546787) (lf 1941645) (lf 3277083)) (node (lf 29138736029701) (lf 16040468655) (lf 6376087579) (lf 3490133)) (node (lf 972865490711134356) (lf 65425170161703) (lf 130857387475110) (lf 94568469331996)) (node (lf 123705863954585) (lf 1581121) (lf 974903) (lf 123705863954585))) (node (node (lf 11611021453) (lf 127005875364007) (lf 6107603027) (lf 3195179)) (node (lf 117108525703317) (lf 35737416572945) (lf 1810589) (lf 3408225)) (node (lf 85837127663781805736280084) (lf 1414164371881738282) (lf 7181459499) (lf 109962706092076)) (node (lf 8265006124671624741008) (lf 869299194305052832) (lf 17248952545) (lf 8265006124671624741008)))) (node (node (node (lf 1335443) (lf 29139809902597) (lf 1630279) (lf 3457285)) (node (lf 5436219409) (lf 3020251171) (lf 12618104422856248672278) (lf 3359035)) (node (lf 10256777031044749778962) (lf 8855301943827497320616) (lf 123709622460577) (lf 3482023)) (node (lf 14966595743) (lf 103915996946589) (lf 7449960495) (lf 109964048269376))) (node (node (lf 1122313) (lf 125906229469349) (lf 972891882211819656) (lf 3211543)) (node (lf 10403094675) (lf 8707655931444491223180) (lf 123709622509721) (lf 3162443)) (node (lf 1261021641035644936) (lf 11363464594523139899412) (lf 15369535652) (lf 3539327)) (node (lf 53328528777241) (lf 4228309023) (lf 9445818464107209818288) (lf 125359358771296))) (node (node (lf 110511187435657) (lf 56628540137507) (lf 53331750363153) (lf 3440925)) (node (lf 46731190509573) (lf 16040452263) (lf 53332555816989) (lf 3424599)) (node (lf 1269787) (lf 11437512784544503578646) (lf 6913040425) (lf 94569274638376)) (node (lf 123705863938201) (lf 1441187619047702576) (lf 2105581) (lf 123705863938201))) (node (node (lf 774704907479523460) (lf 1384489) (lf 12470404365078758055954) (lf 3440941)) (node (lf 99516339626117) (lf 97318524526761) (lf 6510338135) (lf 3539297)) (node (lf 6936696433977169445004) (lf 4362575925) (lf 62129722662957) (lf 131952938975276)) (node (lf 2885984291) (lf 1153027620096835744) (lf 141303352131776) (lf 2885984291)))) (node (node (node (lf 1409359877) (lf 55528357404677) (lf 14362935495) (lf 3383707)) (node (lf 10805715081) (lf 10994736874783114616866) (lf 119311441649815) (lf 3350935)) (node (lf 100615985504407) (lf 434227) (lf 9445746397716005126304) (lf 3539315)) (node (lf 12819095703) (lf 864795044384964764) (lf 16108085422) (lf 131954281152576))) (node (node (lf 22541666164741) (lf 125905692565637) (lf 1712325) (lf 3326231)) (node (lf 15944596496403) (lf 3288719403) (lf 119311307448473) (lf 3342667)) (node (lf 119307280507029) (lf 12617949348) (lf 6913024039) (lf 98966247473176)) (node (lf 35736342700049) (lf 4228309039) (lf 974931) (lf 1867876))) (node (node (lf 900803498022609028) (lf 10847144912193109418018) (lf 16174948553) (lf 3178785)) (node (lf 86321931657363) (lf 35737416622125) (lf 1567305453124927516) (lf 3178845)) (node (lf 10404368998033204142098) (lf 105015642742935) (lf 7584129097) (lf 116559507521576)) (node (lf 106113677861009) (lf 1441187618913386528) (lf 140753327849660) (lf 106113677861009))) (node (node (lf 148437157003280) (lf 26940786647049) (lf 1531274456545771540) (lf 3309873)) (node (lf 6641530511650192507012) (lf 132503030849705) (lf 12913153249393756520478) (lf 3424613)) (node (lf 8117414157133615890572) (lf 4094074909) (lf 1974509) (lf 109963242962996)) (node (lf 6644129827) (lf 55530236715013) (lf 3227907) (lf 6644129827)))) (node (node (node (lf 9463472261) (lf 125905424130211) (lf 5436416069) (lf 3211535)) (node (lf 14027071633) (lf 33538393350181) (lf 122060287959190) (lf 3473729)) (node (lf 118209782145171) (lf 3691405331) (lf 7181475939) (lf 3219847)) (node (lf 1318945) (lf 4362592287) (lf 7584210993) (lf 126457259802696))) (node (node (lf 40133852274697) (lf 8412490009117514285188) (lf 1941701) (lf 3490073)) (node (lf 46732801122323) (lf 4228243495) (lf 977398781112287384) (lf 3227987)) (node (lf 88520954912905) (lf 103366241058964) (lf 15973802182) (lf 125354526933016)) (node (lf 87046200935750735069642768) (lf 105565935550638) (lf 679987) (lf 87046200935750735069642768))) (node (node (lf 24740957921293) (lf 100617059377319) (lf 132506252353737) (lf 3260711)) (node (lf 117108525670547) (lf 35737416605737) (lf 15101304989) (lf 3293535)) (node (lf 51129505521691) (lf 12282282134) (lf 7449976939) (lf 1376296)) (node (lf 7084274890716363292816) (lf 141300197744817) (lf 210014640652350) (lf 7084274890716363292816))) (node (node (lf 11678236816) (lf 792726454291169416) (lf 120960776315076) (lf 3473717)) (node (lf 30238247673875) (lf 132503030833321) (lf 1843297) (lf 3441003)) (node (lf 6375612447) (lf 35738221912093) (lf 15906676909) (lf 131953475846196)) (node (lf 93469629776035) (lf 15369576645) (lf 3293443) (lf 93469629776035))))) (node (node (node (node (lf 141839281831940) (lf 55528894275619) (lf 15369674949) (lf 3416479)) (node (lf 3288473609) (lf 96768365985928) (lf 1761367) (lf 3424567)) (node (lf 47832446984211) (lf 132503030800529) (lf 1585320401457250336) (lf 3309935)) (node (lf 10805829787) (lf 106115557073053) (lf 7584211047) (lf 125356540198966))) (node (node (lf 11074183301) (lf 95119098552453) (lf 972891882211819716) (lf 3457297)) (node (lf 1812127763) (lf 97318390243469) (lf 119311441764553) (lf 3211591)) (node (lf 1253401) (lf 1387141674136125476) (lf 13134568224772871192612) (lf 3441023)) (node (lf 53330676293663) (lf 4362592303) (lf 1153054011731837136) (lf 131955623329876))) (node (node (lf 110511187370117) (lf 30239724216359) (lf 1062970472298741900) (lf 3326235)) (node (lf 46730922074117) (lf 12819226795) (lf 12765570287955625000986) (lf 3539285)) (node (lf 972861642219094152) (lf 65424633159703) (lf 130857387475110) (lf 105563585773596)) (node (lf 123708011454623) (lf 35738356260897) (lf 7986798679) (lf 123708011454623))) (node (node (lf 95118293049477) (lf 819750800968704162) (lf 5704933395) (lf 3244331)) (node (lf 99516071190661) (lf 62126769446953) (lf 1826911) (lf 3440993)) (node (lf 85837127663781805736230924) (lf 1414164371881738266) (lf 13355938164705535475754) (lf 116559775957036)) (node (lf 8265006124671490523280) (lf 1153027620231151792) (lf 17248952513) (lf 8265006124671490523280)))) (node (node (node (lf 10872832132) (lf 55528894308389) (lf 56630687899719) (lf 3482023)) (node (lf 82209907429036952849055752) (lf 58826892337187) (lf 12618104419007622332438) (lf 3391803)) (node (lf 10256777044239291965458) (lf 8855301943827497320592) (lf 141302345375905) (lf 3359091)) (node (lf 10671579287) (lf 12685058221) (lf 7449927727) (lf 116561118134336))) (node (node (lf 13745036271621) (lf 125905424130181) (lf 972891882211803272) (lf 3227927)) (node (lf 10403111059) (lf 8707709976289488486540) (lf 119311441666201) (lf 3195211)) (node (lf 1261025489527685128) (lf 1387141674136010772) (lf 129757741613220) (lf 85772107743256)) (node (lf 35736342732817) (lf 516151) (lf 1153054011731607728) (lf 1835104))) (node (node (lf 110512261177481) (lf 56628540203047) (lf 62128917192721) (lf 3473693)) (node (lf 46732801187861) (lf 16040583343) (lf 51133398294557) (lf 3490135)) (node (lf 2080612379) (lf 11437512780695877238806) (lf 7584145481) (lf 98967321215016)) (node (lf 106113677893777) (lf 1441187619047702560) (lf 2105533) (lf 106113677893777))) (node (node (lf 253969) (lf 26940786663461) (lf 1744981) (lf 3457325)) (node (lf 117108525670533) (lf 106114751783085) (lf 6510338079) (lf 3195235)) (node (lf 8117414157133615939732) (lf 4362575917) (lf 1639371844329750628) (lf 1409068)) (node (lf 6644080675) (lf 1613893) (lf 3187075) (lf 6644080675)))) (node (node (node (lf 2483101701) (lf 55528894275589) (lf 15436677319) (lf 3178761)) (node (lf 11879456905) (lf 96218878664867) (lf 122609976533143) (lf 3375425)) (node (lf 118208171548823) (lf 3557187619) (lf 9445746397715736690848) (lf 3252619)) (node (lf 14966579351) (lf 1564735) (lf 16040902830) (lf 1572928))) (node (node (lf 40133852209157) (lf 125906229436549) (lf 1810641) (lf 3375385)) (node (lf 29138736029715) (lf 3288719399) (lf 123709622395033) (lf 3178833)) (node (lf 88520954929289) (lf 12617949332) (lf 61029808136231) (lf 105563317338136)) (node (lf 53328528744465) (lf 4228309023) (lf 974899) (lf 131956831289446))) (node (node (lf 900812294115631236) (lf 96218610196643) (lf 16175079633) (lf 3391779)) (node (lf 99516071190675) (lf 62125695688749) (lf 15101305045) (lf 3277149)) (node (lf 87421711769747) (lf 104465886920854) (lf 7584129065) (lf 117659019165736)) (node (lf 123705863905425) (lf 106115691421873) (lf 7986733119) (lf 123705863905425))) (node (node (lf 1302673) (lf 10920688686960707141640) (lf 1531270608053633044) (lf 3375413)) (node (lf 7822122132367603810436) (lf 132504104607919) (lf 123710025162911) (lf 3457381)) (node (lf 2214846491) (lf 4094009373) (lf 16175177901) (lf 116560312827956)) (node (lf 87650737709102135901454371) (lf 55531042021381) (lf 3252619) (lf 87650737709102135901454371)))) (node (node (node (lf 10000343173) (lf 99517413499043) (lf 44535120437257) (lf 3244303)) (node (lf 14027202705) (lf 90671650296583557193433100) (lf 118761685827734) (lf 3506497)) (node (lf 118209782210711) (lf 417827) (lf 6778806307) (lf 3416479)) (node (lf 18144022470681) (lf 532543) (lf 62129856716849) (lf 131954818023496))) (node (node (lf 40134926082057) (lf 8412526040113556504708) (lf 1613965) (lf 3522841)) (node (lf 15944596496389) (lf 7449468967) (lf 1008925627771322520) (lf 3375445)) (node (lf 119307280490633) (lf 1499191) (lf 15973802150) (lf 131951596797976)) (node (lf 88521357631641) (lf 105565935550622) (lf 1666396739890462770) (lf 88521357631641))) (node (node (lf 24740957888517) (lf 127005338443943) (lf 132505178546321) (lf 3309863)) (node (lf 117110136283283) (lf 35737416605713) (lf 1810645) (lf 3318163)) (node (lf 51129237069845) (lf 104465886920854) (lf 7315742763) (lf 98967589650476)) (node (lf 8264866511433774596240) (lf 106115557105825) (lf 210014640521278) (lf 8264866511433774596240))) (node (node (lf 1187857) (lf 96768366002340) (lf 990910679573102740) (lf 3506485)) (node (lf 47830433718291) (lf 106114751766673) (lf 53332690051105) (lf 3178861)) (node (lf 2080595991) (lf 33538661785629) (lf 15906676909) (lf 1474612)) (node (lf 1351717) (lf 13490495621) (lf 3318163) (lf 1351717))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x134e305864d02cd0d8619e806f00e200bc018825106820d0c04380850066005c00a801309a61fb439e87530e9a1d6c398877d0eaa12d4200832b0cf6182c326836102ce132423e477d8ea20cac33d860b0c9a1df426484d10eb215f41c485e90ba91df61b081668e7b005400b8085010e01bc038802f006209441a1834109a61fb419e8243005a1df4399873d106e1cda3bec015002e0214043806f00e200bc018825106860d0426987ed067a090c07d8033005a00443be876a8fdb0dec3f68325109f19cc34c476b907e0a0c3b58229043a21243b34847896a211a3b5c76b0f460864424c4b5001e211e06c8146908b1004296477d89a60cf40378071005e00c412883410686090c04380850066005c00a802d065619e433f86070c221a6436287ed0efa20fe3c6879b0eca20de17c822904f91fb61bd83ca8efb03ec03f8015003200b43be87c30f8b08a43b1828505e601f40e18149096e1da623d84d10ed11f0e3c987a789a211ea3bec02d05051dee38e86648dff15f429544d3867a00c401984d30ea61d343ad874f046615f41fe852e89a70cf4121802d09a51b561c783348b4b1fb432544d389a60a0a29ac2fd0ef9134e269877b04521d7a269c839044a1daa19ec37706790f8e3bf88410f510cf607d824300de01c4017803104a20d0c1a08001109e0434243829b068e056c0438085006601fc00b8015002600b40088003067a0f141e586970d321854303870f0c9619ac33c8167054a0c9426484c30ad2157c41b84330be61ab432c85ef04a61b5437f853307c6146c28784d309fa1d043d0864f0a6a193c0a481e300f60a14141830f028e1ce41ca84190baa1694216473984361f0a287c4630b7d0f8e29985690536143c1f187390e761cf43988735080208b429843e38536056c1f1456f88ba10b21f1c569099215bc269859909fa1e8432783e30a6b1d5441f874e8a1f15a426483c5090e056c268856f0b321d043ae82830a6a143c32ec4b70f5d14d63ba822d0f35143e14282830292051c187807b03c614d441c8395083210b428785d48a6b1dec244c21b0f890cf60378071005e00c412883410002213c08683470112021c042803300fe005c00a8013005a000c19e83250cba19dc33c867b0d5a1abc30a86070c1617bc2f9870f0dca193433686d50dfe19640b382a504a6054c2af85350a3616fc23184890a0e134a29ac24301f614d43a0856909920a6c0ad856f0b32134c27e875d0f420f8e327828502920f8c187807b03c50f8e1f183df0ba91de622e85188c9f12d43d4453588c614d219ec0fb048601bc038802f00620004427810d090e053404380850066005c00a8019002600b4001864f098620dc2f9865904a614cc3bc833d0a92214c42387a70ea61e343cc879f060a03ac13e80b10f950cf641d833d0eea1dec3bb8419080212d42154779806201c400180fb048601bc017825106820004427810d005a004c00c8015002e00cc04280870c9e130c41b85f30cb2094c1a384d108c61de428d85bf0e1e185435f847690870a94293866d0f5b1c6437a477990761eb43ba877310a21de23d6c7ad0ea61e343cd8385045a0cd23d6c793107219be3ac88490cdd1e4e3d687930cdf12dc0a4464f82ce1934327860b0c1e1b0c33782a51096210c2b68853108e1e9c3a9878d10aa1e623d3c8410eaa1e3c42287a6908715a441d833d0eea1dec3bb84010a510cf642187530f1a1e643cd838501d608b419e47938f2607643d64855870a205a429c7370e62211439f4851896e07640a4484f8c5a17cc426c153106d212e231847890931d440ec8758908f1dcc3a7877d108b0c14142484390821e8c41c8754908303ac25a81468a6b14d42df483f81d6051a41ec4af0f5520ee39e87310e6a20e61168282906f1abc14884328cbb0dfc192867b0c1619343368167054a130c2af843284a3000c000810b04a218c4382865c9027204c1e6483590120f42419c8190dc520c61d785de905f0d3409586830e4618da416c0750866187438e86ae82470d641ae8195024520ae26c84808fd30e943f483cc90531a7c374c6eb0dd1209e38f86e490271774404c8090e411a8635088130bbd20961c283369047136425984808d17184c345482186f6207e0d983ce903b15f4114852a903713440d9850490331c8c3904817866a0cdc06f87ca902b139c2ed48138c261cb2408c7270d0f1c64343480f84c2150a406c7270d9b1c64366480b83720f4a404c7230d2d1a063098680900f04b4402c6790e3e18e2401c7ef0cfd200606c848083af075c03e47ff8e1e16fa3fec1ff0a55185e03a80410c361c6c30b462580ea180c31247fb84120c9a3fcc213064d1fde1f784768feb15cc119852a8fe7083c19347f183720f3a3f7c6110d8907ee15982af03f60a623f6c71f0d311fae23085148fd30d2c3f3c6970fcb1c8c34147e3801e09a4055835c8fc30024006823c8fbf1c6434d47dd82ce059402f8151029e1f6e00380750be21c7430e45f7800e17d62fb85f48fb31c3437b47d786260ca23eac6130d411f4e38f86c08fa302cc19d47cf800e10cc2fa87170d611f36305867a8ce71c7c33c41d18c361c6c33941c183a2070403e47cb843608ac00747c984c20a123e3c335066e1f1611587c381ae003a3e0c40108f91efe3b787bb06de0e643dec2e10799) (ReplayFast.packedGroup 6 0x9463d0874b0f2e1dfc0e581490c9e094436286110cfe0c54195476d84ba01f20dfc033037e1e8239ec80308ed06fe0178741000203ec016873d037d1dae3a5876981ca1d3627184808e7b12d40a3873981ca1d2a0dfc00101f6021c042807f002e005400c802d002206fa36ac4b7039a0522360c8030659181e1b6830e837f1ea430381be8cf30874141460784a21dfc36086070d320db41ea41bf828e05243a5877f01aa06fc007807d04ae1dbc1bc830e8c970e3c10f833a800300c4000875c8c67087c36a460f8e3e192a2f9c84f065d16961c7850f8aee1752000c02f00021d02269c2fd0a1d07762888519031a0772001c26105050006001800106f6021c0428017002a0c3e197830f0cf112262d283d487c7104c24f430f8c0e1a641ea4251854620f2000c0fb011202140198015003200b4008800104a21dd4154c2250da909463bf83e3044a0a0c14382fd0f76094415484b7107a183c3d742a98f6a051c06b800f04b618ca128c335055214aa000c0330f4203ec0a680010e9a1dfa000c011005a004c00c801500fe00cc04280fb029a000c12883c5010e00bc037801700020a0c160830f09121dbc3bf83e306fa0ce406b800f04b6054c3dc851b108615ac21986af0be618b4086848708c610641a084b709a512263da82ed8ae214aa128c285050e07e412887750e7a003a128c287050a07e43b7884906fa0bb439c823f091212dc41e87af08c6134412884768ecf1b0c38c864c89130a1c24481468e730a1c116877e85db193c3bb8739028d000e017874100061e5a12bc21905da095c13e40038066000c3d0476384b209f23afc31306551d6e2a4879e8def0c4c1a54003805a000c0428017002a006400980110dee03ec17c8287043211e439fc8490f5111e642887af06ea11e237bc02d00060be437b82868ca70974329473b85861cde0c5807c8cf709641ae465387720d5a305c2f304ba0a1223cc4d102ce1934305867b0d860cb42de847884a31b1c0b386130ca5000e01982510f1a1d9400187750e6b0e14399425184a21dba336c2f300f90d8e1b5873284a303ec044808500fe005400c802d002209443bf80038006021c017806f002e0054009800106fe0cbc33b867b0c2a182c341866d053e21342f9862d021604342e58362847f0a1c14281f9047d1cce3e385ff84360cd2128c14d0bfe1ccc128436386360d8c1a547338e9a1cca269c4770f5e1b0c26884d28e670a0c143833901ae003c12d8797060a1eec319c5490f7117fe116852b107208b414382c10ae20c3c29ac38506690946420879304a21e8a001c00306790d1e2ff8632868310b421a842a8547118c23b425189a214d43d34003800601bc038802f006209441a083430486053407d8087010a01fc00b80150032004c016801105460d1c00a8017010a021c0378071005e00c4128834306821fb4121802d05061dbc37bc2250efd0d1e008802d0026006400a801700fe00bc0188085010e03ec0a6824300de01c412883430682000c15183470e661df439b450f8aee16c21a3c02d0026006400a801700fe00bc0198031010a03ec0a6824300de01c41288011010e0d0c1a0800305460d1c287832b0cf619fc30586110c9a1b1437b878d0efa1d92387c4130a851bde1918283050a1bdc3b1821905da003c03e870f108e1e3a387c70f096e11ec26887908e1f05240e2879109a20dd40b346f785f20bcc3b4807d0ece070c25a81488a1f00b40098019002a005c03f802f006600c404280fb029a090c037807104a2004404383430682000c1518347065619fc30886c5107e0044016807f006603ec3b580150032143c3e146f58c5a1bce38e86408a1f1f141414347906e1ccc39b850f0e690a8e1a382a306fa0f2c14f86990cd71c7c335434786fe0c9414f86f30cf50a8e1a387370e6a20ec14182850f960c1439f82a30e76037c05842a38ada0a8c336860b0dea1b0c29385b908ed0d1e3bf8283050a086c3cb82f3068e003a379c7190cd9183e268884b0a6b14241b0c8270d810d1e06b807d03860502001c003067b00c43ae400380e200c419e806f005e09441a083430486021c0428017002a00b40018733068e1cdc3f68735044a0a0a1a3c02f0e66090c016877c800701c4018833d06c201bc017825106820d0c12180fb010e02140198017002a00b4008834700061fb429a860f0eea1e6407582250671183e3ad82828a6b14d43b2400380e200c43bd82430066005c00a8019005a004400186f3065619f430786f70a4e157c14a86650be619641298549050a1c3c17c82fd0f291c3e3b183050ed91bce38785350de60be413e875b844a086442487768de71dcc420878e8a6b1d7c4208766868f01c4018833d06c21dec037802f04a20d04121814d01f6005c00a8019005a000c1a3832b106e1bcc293855f052a19942f9865904a60a0c2a482850eb6089429a46f380de01c4017803104a20d0c04380850de6181c34c885386e20f2a387c78d0eea1d94287c2f9044a09f21a3c07100621dec037802f04a20d041a380170032000c00086770cfa1854307870f0dee149c2af82950cca17cc316850f02191dee001851b0a3a094c14a877b0cb11da6237852302b61d8c141823f001a03e40a081d90ed120de3ad8283044a1dcc3bec2f905091d6e3af82830e9b1f2c39ec0d70161)) (q (ReplayFast.packedGroup 6 0xc642fb46eb8a3e190a36fc31306991a562e588a88c031a5430046618d2a1982323c6950c8d18d634a86348c331a5430c40758dbe01d2003c6df000d1b7636f86dc8d571b7c35545f98e0a17e2369c7050e05148638b852088db1c5c236465b8e2e196a317c7170c5d1aa638b86a88c3f1c7430f46a38e3a1cba2f8c71d0be1183638d860c8ce31a8c33846298e3218a200dc7190035189e38f86268c471c7c31141f78e3e07da2fec71f0bf91a3e38f868e8c371bac30d46cf8dd61b3a047c70d011d181638686048d7b1c3438546578e1a1be2263c723098d16fe38a85be8c531c4c2df46278e2216fa2b3c6fd0acd188e37d85668a431bc4290461f8dde1482263c6d3098d11b635e846c83ef195c0fb408f8c4e023a30dc629011d01d631180748c1b186c03a46098c3e01d200dc60900351816306801a8bfb181400d40078bfa001a2fcc5f9000d180630080068fbb0ddc3ee474f8b8a1d3a0c9c4d70325180e25a860280230c6c00848ab882614f2454c463020a12323ffc6310c43188403a41e1821a001c0f0862c8be317c40034043808609f239dc68f0e3e1c92349c6a30d251a36391868c8e03026c39d46af82e202b40ba4665823a0d6a321c7230ffd17d628c8515095a13ea1dfc0bd0fb50ef60aa80070bea190a03dc3bf00f60ef2219c4330b221abc38e87008c83139c24c40058e3a19043328155000a0a52453c11f06b521be43783288883110422182ae886f10dc22085ac914b13cc278882c8cab195403a48a38166050a450c5830a8d195630d871b0ca9128620984a08c431c14310489f86261d4a44ec41309310bc62d5853f05e2099a44dc1190939226623184748edb0d6c1ac81150ed9225e21d8437084d22561dd83b900f919b6181866c912704640a440a180960282446c88d0a4d22462da8474911f118c247488d87de10ba445c0fb09ce1272444c22f0a5513a6183804f050911a623484e90915221e03081c902e92216028828491070ca440184748d6b1ad42194881825e1df41ea487f82622014194487d862a0db4194487b86260d3a43cc4a709011cde1ae835b05961cda43bc25d06b121d6373850890e70e6418d83cb0fce0bfa438c10101fa1f6a437c5bd08e921b627384a28247096409142ff820a172c1a642ef85fe0bbc03e41d183a201d231fc1ad0a1118ee38c863a8c27184c31f461d8c3a01d2341c8050261185634186150d2e0f3a435c4350b6121a61c880f1066d064e28c843508f905660c9815890cf1a6c3438752905f06ac061882e8f2709843c9486584c20d62431c28d0f9d1f8e00680ab0fc60d74165835a90c310e421b85d48cc71c64331485f84660cea42ec0c31081216e225850890b30dc442c46b18d6210ca42cc1ab079d215e08c849e90ab13fc0954851837204aa3cac0af0f29212e067884a909b0fc4151484b89a221261f8847a90870e5c1ac4841835a20e241fc4d1107714a41f7847a907300fc0984837839605d2413c11906b5204e08e835c8fdb032423b47e984c21d523efc3fd0a511f1e03181708f8b0c142d84137826e09f23e1c3ff0046111a3d3c25906b11e8e203852e8d670dbc1e645fb886617ec359479f81f60f8a3ccc06b05651e560c781588c7b1bac31e479386ba0d6407d839702560f2c3bec7df0c751d9e1b983150ff51d6611787578a5610f429641d7838a075a3aac11906b91d4e2e4824906951d462db88128e9f0c4c1bc87e88d9310ec0df424181920cba11dc7230d91002e11d800b04811d0e0ea830307d51cfe0c68731813601f2390c11500f91b561d283cc8d87087429546ad8e421c8c33b42f585ea01f2337c413101d181e07484828c07011c201842a85ef0c2417b807c8bdf17bc3568432867b04641f141e7862a0db419341e18e3a17c20dfc5750ba9058e0f0807703cd05860c984f8810f118c24640318b6e177a017c77f041e1ed200ac7190d85004e17c8602802317141d7834c800300c40088161005e1cc43628161006200bc008873100661d4c00080fb010a005400c8013005a1d0c04383c50cde21040b140878026005401880850002004404381be82c7058c3aa41bf8ea21d0c1b8833c82c30044018874f005e1cc40198753000203ec0448087010a005c00a8019002600b40b087430daa1d643038751039606fc0a48755095e1d5c27682a306c2141a39ac2cb0509004601780110e811cbe35784328ca303c43a646118c2219420b1c7a709a2058a362c0e30c9b0e4419b4603843209f2244c69708f31854346836686c718d421986030d69058e3b3816282c30c541ba816084a313b42ef40118002021c0428015002600443bd82510e6a1e5a128c74b06c60cf2008c02d0032005400b80330022056c23c80fb04a111e60438085002e0054303877e864b185439085de802300cc3d080fb010a00cc03f8017002a0064009802d0022122412880fb0efe0c9423784b502921e5c362873e864b03ec3d484790f2d05860b083250f9a1932244c74b0002021c042801500260cf41bd877e867b12240b041bf896a03940a14001867a00bc3be81bf00021e3c397479181b60cda3c7c391066e1e3619a80db0f951df600081bf0e961dee1c887328eeb114c28c46c5838601f41798772837f000407d8033005e005c00a8019005a06fc3624773850a07e414346c58e82) (ReplayFast.packedGroup 6 0x196047806507661eec185877f062a1d043d480c9097a0b4c0df836b065219cc34c87950f2e0e7c16e88590ede0e4c3a5479581920c541b583290f760e2c3a587950f5e1f1c3da8571116d12f61d987bb06161dfc18a87410f5203240df836b065219cc34c84bd0f2e0e7c1e644bd8e821ea4064831506d60ca43dd838b0e961e543d787c70f6a15c422b87df0a2a146425e84f705ee16c23e3c67f0fde19dc40c86810f760c5406485590f42117428a851909ce12ac3d584630b8611d42df85df0bb6133c28d851d076210ca3cac38b0e9603241b583290cfe1ba43f7863d0f2a1b4c42e871f035a134427684ef08ce04ac46485088f2b03241b5838b06521d2c33f81ad11450ece2ad87a10aae1ed42bd87de86171d043d4877f019222fc3dd85e70bca1e5c45987ae847b1194265847482cb0ecc2ef40658e821ea403281650f7606fc1b58385071e0e443cb876f0e960b740d580c307aa1a5c34c869b10321f4c31d88390f4217441cf84550fbe1ed42a685a70b621ee42c18593061617842ee84e70b6a1fac38f87ae82cb1d043d48165070a0e442e887970e960e7c0d580c310b21a6c31d88390f421f7c463416580ca17542bd88c680cb1e2c0b28797070a179c19b83350f76009c03285cd0f2a03dc006823d0ab614a41fe87a08f2b03b40fc835906ba22543ca87c680cb0e1419b8335004e18cc00780ab0b9a1f8c1ae835b04ca0f7444a806503f505963c587410f5222fc3dd85e50f5e0e7c448876f117a1a5c34c869b0d3e2064307863b0dd222a40b2874b0722173446587b5119a2314468c54d0f71231613188c5119f15643d048cd81da0cec0ba80250479232e2958529044610fc076817482cb0dbc0dc80c309a2217442886d302ca14240a781511193114408786350d7522460dc857711221d2c1b880c309a2216434c869f0c1e1f4c374816708f6142402c83ef0892111a45fc8bf118f155c3da48c58a7e150c2c184130bba230e2e187aa918300b409848bf8ab61e842e687de917b0e7c38e48bb909e0c9a45cc39f10b10bbe1f683e907760bba24ac49506b922c643e839f116122de22b85b0916b19fc3f787ec91670e7c43e836d037222c642783ce823f047c24f48af874e0ea430448ad8186134442e86390fa62122454c39f04a1228e26886e90a09215611d86368ecf0d6c1ae82cb03f209a208fc11f09f2126238fc0c309a211d238cc4130e1e14f416685948e1b132c35a46a9873e1a761e688090b0d0efe0dd8203041a0efa128c5c304a1161e2e085870bb9082e30486a9082103f608284630cee19fc11d863d0fde1a5442a8474811f023c1d787970e1a1d043d485c504161eec287876f037e0e143bf87670cee19fc3f2868d103218f42ef80fd0bb9143e1c4850e841717143a087a906361c643b7869d0efe03241b987670de219dc08287e510321eac3a985dd0f72160c105469d8e821a743d785c506360e142ea84390a2a146427387130bbe12ac39387ab0d0e0bfa38cc3890e351c363a087970bd21ebc2f3869d0f751b6e27584ef10591b4e01d81b702611a7618d85c50d3a1cb434582ff0ea60d2c3d587b904861c3c389469d8b8a177c2ee84ed0b06161c3d587b90417156c29e84130f4103f62e286f7048e004408080fd06361d4c17f837306ca0d9c14885910da6131436d864509ea05540d6820a8b67119c23a449b898a05521ccc5c5048e16241a581f790221772047c7a90e820e6404780c906da21f4339869910b21c741e683cf0e961dbc17381b907261eec3d785770bca1752047c39906361d043d4877f0e321dbc1b7871d0d2e1a6c3f288190c760bfc3a987ab0f72023c2d9874b0356030c0fb812b082603ec386849a811f0e6438e869710321a343f2869d0722023a38cc77f11221c7c38c48918c660e3c3fdc33701db03b406d800e8ecb1a6433987fa8e8b0324194472f8bba0da415d856300ea1c1e38385908e4703ec008471f871e08c419a46fd800e19a414a408f87320dbc37e831b0ea60bfc2e280110bba177c07e8101011d1b6634b8819091317742c1853e811f056c16e836f09120d940a684c5052205c40aa80590c8a1bcc36986210db2164401d81b5011e113c27a448985ba0dbc24483cc8e3b0b74359471b8b021752388c3af0b8a0c6c008871106951c6638d87a90e821d2c3bf831b0732030c0d5838f0c66216400786970d361a7c3f2863b0dd20cdc17f8753107202ac3d587b90f4212ac20987af0946134438c471b8f521d043a5877f06360e6406181ab071e18cc42c800f0d2e1a6c3f2863b066e0bfc3a9883901561eac2fec7b907c61e82105c0c3026204ac01a803b0e221c0a01cc0cd00be0fcc01c820b0bf91c4612387108e33139c28247138ab61e821d5c3ab0df916ce38582dd0e960e6406181ab0b660f3443986970d321a6c3d587d30c7612ac098812b0f5e1c4c26888908e2f13141de471585161f6a389c03b006a0c6c3f2868d06961bf4388c24510e11c3627385c50bbd1c2e1b8836f0e891c1614683648b67030c0d581f787320f3c34b86990d361f94346863b025604c401a803f00761d9437e831b10e20914100828d069616cc0fb461b80ba113430d47038b8a0d2a37ec31b05160d920c7c18f015e049237dc0fb11451be617c83e48de30c4c36f83290ddf19cc3424317862e))) (q (q (ReplayFast.packedGroup 6 0x1ba434d87f10752175c457860d0a0e18bc35b8451107200fc05b88ea939f0e7c4e749d187e21fb24e7c36d079d273600c86169397033c43e47bd86f21ef21e4c1a70791231622788c4923f041448f49c9881e122a4e3c1cb07c9032e065832e938b067430d49c383721f1a4b2c38507d91ec6276896485670de43a887650799092612483488047008c159431786360c5a381c313074a1c0a09fc13f003e014a3cdc79b0f61060e0c1812a9383213c3eb435181c60cca1a4c3510b6e0d224dfc26306b12016402812a937b1f9440c890d1117222c2ef47a381921d022bfc2210afe1e8a4ddc31305fd26e61e6884f0fe50c5e1d787028197032c18b49b7900a0cba4dac0c908e926ce05c85b293630b3c2d64479829a11e24d7c577056526b63108631021d26ae0ca835903fa0b1c1e04655841a080c2fb41bd8caa06f2486c5c51219251e26880cf08c6220a188c04b02810c361868079062123562e188d48dd70e343754439845e10e23ccc37b128d186e13680648af306c430d42fb8af21e62021c2fb008526062e289808a1f179c287439b879a0f541cd89a9837618224d3c4b7085d26961c289189347039c1158338923b041448e46158c2a1bda4c6c77d02551e6e2a7879a8a631a6c1e94439880a263421c8530933f15f4159422784c219bc4cf40ef81de003a021c227008526864c8827f0432003a4cfc60b0b2a14fa4cdc19909f1182e305825d05e6266c010827e933b10542a1499b80f2015430548a7912a229c03e428392ea01541414999871613942ea4123801a048a0c8c1910781265e08e84a2889b11340dd8508932b113428343f587ea1f3a0cac35d032a0d624c9c1990945165e2cb85ae932309fc0108284931f089c143498d80921014214498b8b0625ca4c4c06102e1261e130858f8a7e0d641ae819512850e9e2e083a70b1e1772492c1b309a224924c2c3af04a12356454831b0fd5234e2e288d511a61872492c9250a09260e268894a8237225408d807c93030c6c1d783528237046c1ad404f809e0a1a1e4c1bb07920d940f682b50fb525fe1c2839f0f2d25f607284b508fd00de0628037026125ee252882a92f3098c1ae4977828a007c0a4497584fe025c1414495892a150a4b9c2610a7d25c6117821d001d25be1308495101d25b60608328927324e42814545882615124b5c37706cd1de6258877892a325441a74969899a13ac282496782220d724b2c44b0a0523c628e88f092c70c0c179889500fa0d7e08a835e908f04444234961823212a424f495f822a05224aec14b0312051a4adc261050a052c0a3818905e9256602882868177081c10b83170be202ec194479985fa1e624abc22d05d925561898326900f041418980c9100e1d124a9c8090fe1091e12382450fb52546138812c929f0fcc23b494d8b7a123a4a5c5df106614124a4c0fb093914f609680b9018e17c2137c3130faa1a04345826f079907de2e285430a7a090c2c181f70ded240e40c890284df0d2c1378326928f03040d586838d060cba4a2c5890b0a20b24a1c2cf0781249649286e4928312741ae82cb03320f0249fc44b0a0d048624f8499032e02ac090459f8b3e177249ec6870e4e09421b0c3610a0924ee130835c824b052c055812492730d8423949378b12178249ac463091524ce1d382db07a524c626f84808c0f100c303492f889e20b2496c5b90a4d24ae2d885a7058a165a494c0c11081246e48d8696924f103424842cd8a8607e416640fd8626032407e87448fe70c4c3f949258fa611d2491c0d10fb5248626886cb88c611d424587d30d95247e06486f090ab190c33b448d891a2154095491d835a04aa48dc81904a124662b886c90a511f9e3f383d287470e8c48bc1a7079d245622a84469227085c19548ff85fe23fc34a490f8b8a033c48742f5860e0bd2488c0370fb5243e1bd83a50de1243618983a50699242e2da871e885f117421744d789ae115c28c40bf806a02fc0984909912a0d641ad82650e41241e08180ff0fb524162de848a9207170c27685da859b150c29e82cd04cd191e1b380a70abf0d941b3855f02aa191c35a4901818606ac41c48ff8d9e1a2247ec11d07c5036e1c680db0675047e209811e91f70ebc47cc31b04a2204417f48f786360ebc3a988110b0d22c60a988b091e7160c2d341858166217a0bcc179030a14121cec39d11e60f3a47ac31f0a3e189a190c32108ce189a479c17706cd0eb618d8101075923c6358851f0bed23be0a6816e91db098c29f48eb821e04ba474c3af0bb9239e2c685dc91cb16142ee48e382fe0d9a470c58704a5023e1f6808f07d10eb61d6834c91bf02e43e748dd873e0b9c1b683cc91b715d43ef41a9807606a409848d988ba145246bc3150e8923561db83b50c39234e27785de919b00ec0da8130919708cc464c57d0a5d23160d88508903f0dc440f46eb843e1e62352c1ff0675180615c85dc8bdf132c28243f98d6a17bc30086a5063e1bac1fc48bf8bf61b5c26a44c78be21962260c46502a6133c26084c6916f0b641cd83cc898311942608474916b032443e48b188ca132c27584c682cb06140b248a389de0592448c3b10b121772032c0650eb91fae31487268fc7177412188a08f8f03243cac36d116112f62b8852887670e7c2c3430b87e222d419642ef87120bba047c3bb05ed) (ReplayFast.packedGroup 6 0x225404c875d0096258a04bc0b3019e05043a5809713b9026600587410b861eac10782990b8a1e2c04c84af0e25026608c835b02920eec44a809701320fb424e85d30bea13e214cc29912df17043dc496384c2258c14248b3937e003a14cc20f0bd2002c3a085c30f5622cc25787a1041e0c8c14c896e92ef13e4251496f841e179c3ac87ba881324ec3ae42af801625bc3a042998b8a1e2c2e187ab023225bc1dc83dd07b617341ae85290a56098c1308409087e08e414c82ae92df17143c585c3104e1eaa459c20f00161d042e2878b0b861eac08c835b077613e424e48a183aa070c03e47e989ca1d2a1d0c3a105b60f323c4c1c90f0f05043c2c0e101aa003a3a3c2f50f911cfe13185428cf3096433c41e380f2078a380c04d00f9083e10786c98b8a1e2a337c5c10b8a1e222d5c5570f0d0c2e2e285c30f09083e005820f0e8217042e187b90fd21eaa155c04512ee051c380802704f9083e3cb875d0556002c3a085c30f5612b408c85c10f72083c33787b4841f002c3a085c30f5612b410787bb0bca15c426d84570b62146428885a7058a1cfa107c00b0e82170c3d584ad0b6e0db418587a9041e08243b788dd0d3219cc19480b3019e1d2c0e684dd07260cf60358174841f16dc1078326861713642eb42ab8f5e170c3cb875d00161d0418585c30f2e1d7400587410bda0aac41e87a1067a15ce2ac87b4867b170c3d585c10f7215c425e833d0a56150c0158263001e03bc4cd89968557002c3a085c30f5604642e087b90eba127c19e82ab0f690cf6005874106da170c3d581190b821ee42db8571097a14ac0ff83270f9a0d6c1ae869b072e14ec1e682d3086a16aa185c33d06da15cc3da830b00161d042e187ab023217043dc866f87c6233a332c1b30f2915ce2db8571097a14ac36481ff064e1f3434d82830e9606cc4e7433d867a1d72201c243081a228219ec7bb0b86002c3a0833d107a1c4a19ec7bb0b861eac2e087b900161d0419e8712861720f446742ab8f560cf44674283872622f43b740ef8cca003a06ec0dd01dd09561b683750e8d08d61b482890555089e0b781730312024c0f2416b8cbe095208fc40308fd03d62ba84550b4d002e2e2878b0b821ee4005875d04c2170c3d581270b6a16dc07a80c9023e19bc3d08813046a1ed44e886c70d0205ac3cb85e9044e0cb41098572844f0dac1b984f70edd05ae2da80f500161d742e087b90b861eac2e2878b0cde1e840938261102608d43da89d10d8e1a0445a411f81ea03242e2878b0b821ee4005875d04c2170c3d581270b6a16dc3d78813023e1eec4598797060a19bc4d0827f0f4208d43b781ff0f6a0dcc185411f8b861eac2e2878b0b821ee4005875d024e166408f82270f2d047e3d789c301eb17143c585c10f72002c3ae82610b861eac09383230f5203d425284d908fa204c0b585e9130d03d62e085c50b861e2c3dc800b0eba1eac4b787af0b861eac2e2878b0b821ee4005875d04c21ea41418813023e106c093832311661e5c4ed87bb0bce0c143e4899100aa24c404a80f513bb0e2c1f649db8b861eac3d4828311661e5c005875d0b8a1e2c2e087b9024e166411347598aaa1ed23a6c47d00521202141c0b301821d343a5423592e21d64141409f8132027c142400b846a1ed42e1800b0b8a17042ac811f8f561e84253811f13b313644e9c3fb08f9210625387c0846b170c3d5800b08de17142e085b7046a136447587af01820dd4194867f0c7a21043d084a7023d08d62e187ab00160b1c3dd82350f5e22ee25285d7880e11f2163c407097908d627e85c1001611bc2e185c50ab6274a005c00b0b8617042da85b70f2e1ee43d587a901920b1c3d782350ede0824195867f0fde1c7c4da87ed0e9613241f7838b0bae1ed42ab87bb0bce06fa2ebc4bd0f760f562ad87190f4108d619183d500161e5c3d482c70f5e03242e2878b0b861eac09385b50b6e0cac33f87ef0e3e26d43f6874b09920fbc28787bb0aae1ed42be852f046a0884007861b023a073c39b42c780161e5c2f482c70ae715cc3b742c7819216dc104832b00161e5c2f485c50f16170c3d585c10f7216d433f87ef058e1ed42eb855b0fda1eec3bac3ef0979175e3da87ab0f721e844ea84ab04c623f4007857b080a14a2163c26d024e15643d082c713ad15ce1c484f789b61c6a1eac1ff0dfe00ba163c4130956117445d842d07fe10ec3ba809500a5083e3e6869b11b905ae4bd8029087a064c07a816b0ba9002e1ea820f078a09b42e185c50b82049c19187af0f721eac3c585730bae1ea44bd847d00160474409849d06b6099427b83c0801700a400780f504c60d640ca83c113560b1c161843d080e10fc0058393055d175e2b9836d0b6a16dc3a2867f0fde175c1f787ec8baf16dc3a287cd0d36170c3d585c10f72083c3d785d70f6a15643d084131176275e2ab87ba9177117421345d7897a23743dd45738b861eac10787af07aa049c2db84a509561ea43d080c9007e0db44e2887e87ab136c10787ae823f1ee43d5878b023e1e82107c9c307aa082410781ff0f521ed42b988450e2515ce3b787bb0f6a15cc29543d58372175c1b685b711760f524eac7b90f561c3c3d049d38f721eac3c587a90f42129c08f48eb8f5222be271874a8baf0b9417382d90372170c2e285b706da0c9c33f87cd0c7a)) (q (ReplayFast.packedGroup 6 0x4644a0835a861f1ca405987a9061e1eac27688a90e5a1cac34086e910361d2c071887d0efd0c3e39487a90eba14cc0348119093e105c18789dd0d8a0d741ad81f9026a0524211852d074f15343da430f873e1d74059877f06da21f432383150bea1e5418786770e5a069c0dd80e101aa1a342ee83a700ea003c1b2858b0cd207a414a472980d21ca43ae877f0d8a025419b874b0f5606cc41a472980d21d743d483a90f56025608c8147028a025439b4483873e1ea4240881f0d2e206445484830f5512063d488eb0901120e08c849f082e1274241842309f206340a1464786da0c543ea86810d26191c1e743bf8efe0ea61b688a90e5a1f5434089cf116e0ea41df81e68bdf13ac2f746f586f6033c26883cf10de1a6232bc6290d2114e642789ce894723bc3ae449190de1b92234c0cf1241078e1ad81358316078c1e040998f361eca034c7af0f2e026409a89e1013204d403484690c9e20f4276848b8d8a1d2c4d4881a88d31ee420b87a108d21eac25c84ed081e03ac19b8339044a1f2c3b780b1029a1b143a5897f04a21cb439586930d9e24144b544698cf627740b089de83df105c25140998f2e02643bf87a909521eac03487b90c9e1e84207833f024e07bc134c74b06f606cc276840f073e22a418a894b0e5a1cac39484cd0faa1a4c36786e90cae0f441b38491091626540a780a70b72042c31686310d4618842c582b70a7107be276833f024e056c1cf88a9062a0db4396872b0d261b3c1b3849108d2029c0bf81550dea042a04cc1ef013203ec41e81c989da248c0434099826a07bc028846f107a13b404c874b06ba072412c878683df11bc034813504d212e408c841706b60e5c3a5886d03dd260e2ee83a70b161b6a3eec1b3129509a623784b9023209a406a876781c20d7412c800e84d311bc25c841702320d6c1ae81c905960504025899300f904d63cb87af026a1d720f7c1b3130504d60f781350d8a09a43d4874b01d606cc41a833684d31eac25487a8826b07bc03486c50e9606cc268813509da118c41a83370166249209ac6c50e9606cc3dc87ab107a04d408c87a106ba0d6c1658397078209a44f481e90c6602cc3b782dd07a21a5c34c869f1032183c37483a7089a1f7209ac36b066e0cd409a876683df1e5c0f787ae90ab21540f341ef8efe07bc3ae496f89da118c207896e83df07bc187874b03661ea425487ab13e722a440489ce90df19cc3e9886e83df0db44f981ef0f560e7c18a88a90e5a1f5434989cf06ce06740a6864f02b612e4475828301ca05ba0f7c9f306da27d441e839f062a07ba4fac46f097127ce03484af13e31e842a987b8878f0f1c28249ef862a0db44e788b7073a06f41cf808b079927b61bc82dd079927ae167853e93d3008419c49e789a2033c44c4843903209844218250932b06c44ca49e5834206bc30446ab8d56197a48bc4cb0d450ea61d48916926b13b449a40cb81960c9a323c1e710fa0f341068646877f0efc43e49e387920f323aac1a70a0901a6034875504c20d744f0c111026a277e3e583388eab1ebc3cb87550e9606cc4ef883d0c9e13b426889a90a09277e03487af0f2e1d543a581b30eba277c3d484a901d60cdc3d5883586d625fc1c7876f05ba20d445449df88de12e408c805786ba0d6c132826313ba0ce41e0802180ee062c0a0802100ad277606b89db81ce003a429c7af09a21e5c0d987bb05ce216c37687d510a51d56362806980d21e5c3aa84a9096a26fe20a880e93531b8c40c88a8933715543dd475584c21d543d487af0f56118c27682610a8610344b7c48b12471b3439388a891df2374427c84f03cd07be454872d0faa1a0434989cf079a21f40f380bd01a20f220e4c139039101a603487af0f2e1d743d581ef11c61eac454872d0faa0a0a0f7c7af00d21eac3cb81ef11c71d2c332c39f0b6f207c40488a881331dfc3d48463013107be0f781350b6d07be3bf87970f5e01a43d581ef09c60c541b6839f11521cb43ea8693139e0d9c0ce88ee83df1dfc3cb875d0f5e01a43d587a908c60c541b688a90e5a1c943ea86810d26189c45b89cf10fa0c9c1ce81ef037602f44914069823212a43bf87af0f2e1d743d4887500d202cc2db86650e9516de06a80e10b6d21d618783930ede17d610485f48c8f02f41e445f583ce213c45e40698efe1e5c3ae87af023201a405180b1029a0c541b6839f06ce1a44346868f0f9a1a5c3928327116e0f3c4518655135101a63ae811900d216de4bc800e80d31dfc3cb87af09521ea4034830f8e9606cc067879480d31dfc034876f0232019c2db40698f2e1ebc25487a906f20b74104830f0232139403481c902e90c3e3a581b3019e0c3a0e4c1c90e6d16de2728175110e1cda177c67303cd058608e80b102c2265a157c8e30c8d0a6600a844910e901362ff8337009a0cd2107c021005610a204cc0cf1249018e0318174812f09841ab400b801625ba026c027001d002e14c800b0e82083c2da85b70b8a170c3c587ab023217d417780990ede1ed41b98213009a12a425787a90f420fc41578895012e1cf4196404d841e002c3a085c50f16170c3d581190bea0d6c0a4889500960134467875c8beb075422dc89506b50266107800b0e8217143c5829908b602643dd445b8ae2242422d8309861216c204cc20f00161d042e2878b055e) (q (ReplayFast.packedGroup 6 0xc3c583a5084606cc1bd8615079e1a64339827312a9108e01c80990ed510863a5836d03660f3c4de8696883b24f436f42378fca08ec40c8236880725142ee43bf88c6119c08642f1817a16ca124c36d074a0c4c17888dd11de0e642c28697040608343f2868d00220d9c1b280a70df908de37b893508061782110c467110500e63cb80390eb9034e04680750b3e19d4175403981a60aac3d4803909da088201cc0390f6a034c04c82ab0f561ea41d282370d2e1a7c374881b09ce15343dc83bf119d08de1d2881e844313441d287dc8073034c15583a50f52207c34f86e9007213b440d403981a6026415583a50f5213440d98237103e1a643e9812700721dbc1c7823310be02cc110847a80731a7c37487a9103613bc27381b309a214244b487ab0d36198c34c8697074a0b741be82490f720efc3d08853089a00e2124c6970fca0e943a98249063a1d44086858b06c508de3d4877f06f6033c4e083ce84430fbc46440d38e961d743d4823704420aac3d583a501c610743da8323024e15342ac80d2883b0e441d282510e5a1f5419d82330ede0b740af83cc846f08dc3ae440583760b7c1e942378556088404c84050f6a08dc273841d0ab222743d0441d91a21ed211bc7b5074a15343dc85590f4208dc3cf8010880b0e941c880e301321014273885f0ede1c7434b87e512920042202c3a50722101211bc6870e4e177a111c223046e003a202c0e310be1dbc350871c877f20643f28413094203ec14942218eba08843d483bf0f5508863ae82ab04421ea43bf87b5005e0d242a687b908260c4c1d2836d03ce14e44778423137219dc0d381bb0e5a0b643f2868d0c421cbc14985df0c8a029c24d4349919e1ed2187c4130f3e0a4e3f1834884430e94001877f0442091c14942218f520e9411089f084df0224284424788261c6416682ec81331ebc3cb8003013212a4137874b0f161eac1d285b681331ebc3cb875d04de0aac1d287a90e9613440d980990f5613b44a5409984de1d2c3d4830f05560e9425787a110a612bc3d081b30f5213441d2881f0d321a6c34f86630dd2206c284844d09de00e43b7838f080a02642b940398fa61e843d484d105ba00e42b987a10f5215c420e84210a5611cc0ff8467048e09da202c63313b90c3e15583a50f521dfc3a581b30de90aae001878a84df1ebc3cb82ab10d21d7400182ab09521e2c3d5877f074a0944137872c860f101c24242ab85561eba137c36d04dd0aae3ae8003060e1e041d782aa860f0e7c155c6c50f2e0aac3d483bf10790aae3d4830704431dfc00182ab0f4215cc3c5831305e21dbc2be84e50c8e1c6c39685ed0bba12f42958583086a0882178c3790eca27b2110c22105e10c1e00189f1083602743c5877f0f7224f444f42ab90ea1dfa149c7b9113e1f9434386970e4e177c4e781bb1305034e18d846309da22a446a872d0e4a1cac28e87d30d9e24d4208868b01a6245c35340d388c6034c1fb847281a70d2c1a68245020e17c42fc86a70c56104406986ca84d3090c2a0415f86de1dba04ec83d0f41026642f876e812f084c197409584422322034c0eb1261000e18780030096025c034809501ae044404e4095861e000c04b8045001e19ec09989de8007025c187806902be026404a87cb0005026607583391346086c0074095813201a4187809702be025420c834081cf15243dd40958232025433d89da81331ebc034830f082e215c04b815f0392039c04c87ab09da09a43d2879d0f6e118c1f8844b12721344362874884d31d6c2a787ba81cf08b419c80e7001e095612c89aa8393057c09a87cb050d057e06b8111028d04d617a8307022a1cdc4af409d8e6e051204bc7af0f2e04d4034830f013a025c3bf874b04aa06cc3d5826110861a5c1ac826106ba04541cb83d105a61f2402589eb00f904d6034830f013a025c130835d0f5603ec0e487690f51025e13081191026025c33d82ab001d02763bf809d04d204d43dc87ab0e960dec0d984ed0a360e7c18a88a912961cb4392872b099a1f5434086930c4e1ba41e8836706ca11ac283814f02be0ad4046882d065a187414982170be1078e074800e826b0c3c134811900d204d402881e3029109a6187813500a2027403487870e521da43bf87b90f561ea428d8463062a1fac454413580d20cfc093841710ae1dfc33482690f550276187806908721d9c09a84190f6a014433c842d0856101400781110292027439b413580d2014408c8149026a209a3b3c069082e215c3d5877f067e049c134c7b904d21e8221cc30f00d219a421c87b48e5304643b38094887301443c38679001e1ca420c84388f0f044406a81468e531e1404a466980d2105c42b87690f721eac3d0896f0f5114b60f386770f9a1a3434d89ee89170c5442a43a9879e1a5c34c88190ce600c4193430f8f5e1e5c18780690f721d741d484810f56122c075852c891712043d584ed09161ea2240c119012a25e44ee43a980d21dfc1d484810e9606cc1cf89cf0d2e206445485df0f56139c44d448188de01a40ad80e50901120e1bc82090be627b21d4c7a90eba1dfc034839f0752191c3d5872d0232120a2fac5830bc1120e24e84e7073e177a211c39f0c8d0c3e3d7879700d20c3c1cf848301ca1d2c21185b70f5514b619b86c5106a06cc3a5448380d214cc23784828847) (ReplayFast.packedGroup 6 0x5403986ed01071f543f8822502bd01ce0dc85990bde0ae428480730d321a6c335863b044a1dbc0dc83c7011202340418131018e02e41b785dd054a0a7c2ae8862844b089417d407383721fc41b782b904da01ca00ac3510736061c00a86ed0dca1f543e987f1083a057a00ac35103720e6c136815b030e17bc15c83a30d2e1a6434d868d0fa610743b7836f12ae1ed44d983f108e600542de855e883b207411287b50fa221221d1c1b90fe20dbc1d1439b87361d721d1c2b900e50e6e1a8839b0d2e1a6c40c863b0cc60e8c3d088db0f6a0f24172803b04ee153412184890f710f263d085df06c713b43d585dd1306160c1b143c788a21ae435b86a311ce18321d1c1b90072106c01f84bf025e03ec2ef84e709da12743d5439b86a206e40c383d305a60b743b785770dd61fea1b1c8ab0f71079640c898b0bb9061e178877e804b0094107817302ea117c0c381e486a300e43a04325928a176a020c47b0a1204c4044841f08a2010430c86ba85e30a043cb42ab8bba0aac2ef4035806a04c2177c4670c850556232846702a90bae45a839f0f9a1a6c3de41d183a20baa155c4ef12890a0601c87410f5e270c3d4422186320882139c4eb078e177a11bc73b06c908161bd83cd079e0e8404580bb834202ea0f5c21904b60a02069c4b50c0d032e1b683b30d521cb417482db0faa1a0434983cf06520e74065403980721eba065c0cf037900e63cb80cb0072034c034418d831a13e2069c039000612a43c587ab03d606cc069837103d71d2c01c80cb01ca1932065c0cb0efd034e1d2891b079d032e06582ab074a00e421183a50ed21082065c039055612a43d580cb074a10aa065c2ab074a00e423784a90f56107408383130e9623ac072830701a61ed205dc61d0c1202ec06541a7828e03ec4c040158f5a0054496847282871d2c3bf822506a1034e45482ef0e5a085c3ea86810d26069a01cc7a900721e5a037c1eb04a500e6155806f074a00e4093873306d60e441c7874b0ede0c6c2db881f0d2e1f943468819116200444b58365114605441488363021901be037877e80e7034c2ee406f85560e940398039062601bc3d584ed08c61074083810901f608143b7881d0f6a05e411b86770d2e1afc371814309960bc20a1c47508e6141405983f1033a1e840288142846f13b415583a5064908161d2820480df0aac1d2831300e600e4093839b0ede20743da806f099609cc33b8697046e21f423880bd05e323c432b81a682f303441fb873d046d01be3da8487074a0c4c125806f0cee1a5c35f86e305e20ae40bc86850d1e069a0bcc90d02f21c0a15cc4ef0ea9069e1b689cf13c6079a069c3d30a120ae4069406f86261ed41258487074a1f94486870300de1bb437286810fa60bc40bc84ef034e252a0bcc127021a18b42f881eb03cd01be3f28703121a206418987b50496049c0bc806e849703441fb8237100611ea0bcc31306da0882037c17901f6121c037824b049a11342fe439b890e0e941bc83a30f6a084c4aa86770cfe1f343f288190fde1a6c48683cf073611ac17843a386f209cc2bd86770a5607fc4aa439b879a0e8c16f82d50ffe0432110c0bd0441092e037810d04961ffa0ddc1bb07a60234284423781a2244a039c7a90f2e01cc01c82370efe0e3c399433793ba0cda15bc85b10520f4211bc2ab074a01cc01c8237097220f43b7877f09da1dec3a5849b1052206a11bc2ab074a01cc01c8127095e1dbc3d0877f0ef61d2c0d984d109361a5c34c869f0fca20643e986e91036216c22684ef0f76255c3da83f108e616f41a5834d077e18c431082bf0bb901ce3d482370f2d01be2fc85f10c620434039806f11a508de11b82ab062600e41d282b7097220f4231841d020e042440e87b506da235445482ef0a3e1cb410b85f70faa1a4c1cd83c9139d0bbe0f386ad11510ade15582370072049c24384af056e07fc37f87b5040e085c17784a10e061a143f2836d0ce61a5c3eb83a3017a0782250c7a10f6a0e94136812706da12843eb86770cfe1f3440c87ef0d36212423583ce89430e9418980bd000e17e432f8631021a01cc27783a3034e094c4a5869b0a3611c431442ef8f6a085c10383a50dbe1f9434386970e4e0db437883a3079a0f3c05e81bb0bee180430442b7895e121c15583a5046e00e440e84a1056e0bbc38142b78f421ed41f8812706da255433f87cd0fde1a6c1d183cd079e0adc0dd84cc89430e9436f82ef85de1a1211bc7a9055600e43b78797074a128425c883d083a04240838205846e0de433b86970fae25541e680d1040a0b7c16a87da846f13b41d287e50476206411b8703126a178429b87b8894312bc3d0848706f20e9409384a10f6a084c1f889550cee19fc3e687e50fde1a6c486870307460f3416f82b7099b1884318810d077e02f423b44a1890e0de41d2826d024e12843dd87bd05c21a5c34c874f0fca2064339890d0fae255406880bd040a001c2fc865f0c62043403988e08943121c1bc83a5024e15c429586c31112003c0ff80a312aa19dc3e687e50d36243438183a3079a043416f82b70ffd126e0d9837d079d11ae27f85de807300e43d744398fca206444586de807300e43cb442b92362082139c3a5137902664978432807300e404c827300d21dfa211c36d0f56094439687d5079e06cc3b542738eba))))) (q (q (q (ReplayFast.packedGroup 6 0x17742c185df09ce03ec121826d0b320a6c2ad830d13aa0b440eb819b00fa01fc45240d183420b6c1bd80cf009e0e7c3c58313121e1f5c4f286770d0218bc32d87e5077e1c0c40c858704a607cc2df40bd8eba1d04399877e809f0e7c3a0804f02861a5c34c868d103219cc0c3808986da02f418a887d03ce177c1b2836701a207b404441878e961b143bf414382860db41cf8143009e016c27e83cd05d20b6c0c0c203079d050e3a08143030e1dfa0a1c181009e1d041cf83cd05c2050a0bec17d0bbd050e0a1876e840706f40be83150bbe079639d839c830f0dac36281870e150606027874100b613f41cf875d0e961b143bf836d11ba14b418a86970d32080c106868d103219cc1b385df017a02260c08716809f1d0402780890d2e1a6440c86730766089c4e5877e81130dc41cf83cd05c2013c02d84fd0ede0aa43bf8315019e022419487b903ca19da027c39f0eba0dc417383cd0d3219cc4e58371073e013c3a0805b078a1dfc010821b118d05f61e783cd011605f205dc37b01750e660058468871b179c4d242938b8a0a4a1b1c00b08710126130804886a3002c2454337876a0e6214fc4b7053d0ace16e82b28663002c37842758bca09d2038c39300e10c862e189348633172c48f40c78b8e031a188c1d506210bee00586f685cb1dbc0c8877e817b02f418c832885b306ac061812a859706d417483d282871d2c0a1877e80cf05d4033800e85430a841d942c98356030c05742938fca206414942c38d5a235a00cc1a300310ae6189874481771f5434083cd079e0ba416d80ba855724043be88b885432044008417d82fa06f2065c36503e2094a044c315073e032a027c2e70d3900a60148261011100a62f2845d0eba00a419c80890093097413c85968053179413a839108de049c198804f00520a8407b402980520122150c0770bca02ac1ad87370332174c46c404988ba012404084290956106200fc35906ba065405587cb009a0e441e080f70586007c13e404f85ea013c12e827e809f0bd4027807c81df1e9c077429f895a26fa14ec26106ba06540998746828f12dc028856f028e046420c4135826a08fa13ac4db037d09ce028845d0bca269c21e892a84df045c0a442318096052a115c7b90a96153c3da87bb0bca15c422b892a844f1ee4130835906ba0654088853f059e01f43e5897484371ee43d0821b044a0ce413289670445087e118821f001d089625b81d7028a052c08a8700804300841e289870f71008620d83c503761ee410d8339044604441ae802106b5086e06b89dd0446098c4d541bb8ae61d72010c02104ca0f020d7c37d035e06ea0fdc5e50393136c28841bb85be0f420c8c38f030f18cc19b41698f421eec25b80510391050e1c6814282c7154c3ae40c788c62722044c4e906b2065417a807d059e16ba041c7cb0eb9020600f8029085d016e00a87ae803306d430e4015878a11bc178877f073e061c04080190d4a005200cc1870112016c00c875d0f1a1d2a02dc05b030d00660c3839f003202061c783910ede020c3a54019878a11bc00a839f030e00e40dc81ff067602cc04080190992186c0b18169018e1a5c34d88190c7620e41e440c783fe1fc440582d3053a0b9c3b789af0f75006604081b9018e010400c81310fe2202c31b86390c760a7417388190fa61b9c139847b0a120f1c3b787bb07e21fd43da4187878a0d420afc0ed0e95031e04082750032202a00ac3c508de005201ac0c70069047608e849c817313d436e865e816311042218437059207ea057c98d07a5005600a87ae80b71344061839f0372016c42c4015830e00540448350811b0ce4115821b0f9603bc08e881301620b2c0c8408987221d2c1c7876f12fe020e26880c30372126c02dc05b00331a7c37481b900820062040c1b90da60b9431d853080b71a6c34f863b0dd209bc09840198a1217bc34b86990d3620643e9863b00310106277894a803304c400c847a802b0e7c00a4019883e0aac1e34015802a1d2c2688351018606e400c87bb00821cb4392872b0faa184c3e986e907a624cc098847b057206ec42d82e71399010600c87bb002a1d2c2688351018606e4020869b0d3e18ec37481310bde0ae428485dd01122512020c8b90e95006600a874b09a20d4406181b90b32016c39687250e561f5430987d30dd20f4c098847b057214240dd8019083e114402086b705b2183202dc599002a1d2c2688351018606e404086990d361a7c3e9863b0dd211ec09885ef05721424044805a810300543a588b906a1016e20f83c6802b0d4400a85ed0f7601c402d876e80e71e44026875c80b70b840dc83d30d2e1a6434d869f103219ac31d86e90bde01cc26485d50ad20aac1b7805a80e706e434f86e90bde1a5c40c82b90a12113c201407189ca1c6a00ac39b06a2061c112876f002a1cb43ea8082802b061c1cd8015044a1dbc4ab87b509960d440dc859902b600e403987a10bbe09442ee84ef011a1a5c34c869b0d1a19ac31d83c900e20b7c1b7805b0aba1c3435884330c6a146c190855f06360c7c08785f7018e214202dc2a50542016c0408291051a237c098408d880a0d8a039c76f0372106c25f85df04a2139c3d5849d00e61a6c041c36f0fe101ce07d84c90c7604ac0598227015e013200ac3510736061c00a80830e5900561a8839b030e) (ReplayFast.packedGroup 6 0x19dc40c823b0d1a008429184fd067e01a42dd808100ae1eac1b38365098615940fa86b10bf618bc29086d7018e103c26a84f3111e054408540818f5216e433f87ef0eea11ca034c39f00061dfc3a0800b078a00e43d480050f76079c33b8819004202243d58057895a04642f28571093a139c2f1845711e500863d480050f76000c3bf800b078a1d0401c80210f72179402b80030efe002c1e2874100721ea400287bb0bca01a43ae87b50102084c3b780cd88ae134a040c74100061dfc00583c500721ea400287bb004201a43ae80810f160e943dc81e70cee1f9417d8243019a14fc22b804e81131ea42318088819b000c3bf800b0f521d041e28039000a1eec01080690eba02043c583a503ce19dc3f282fb04861ee405cc4ad1339022600183510efd02063dc829d053e09844ad835d008a046408884150e7e003a034c0210f721ea400287bb00061dfc00583c50e8200e42f285730f42015e25b845d009e15d42d3404f8bca164c0eb84db0a3100863da87a9000a1eec001877f00160f143a080390a66146c01085e500d21e2c1b68057009e014422e842f09a60fbc3b7821312aa19f43ec85270ad224aa034c7a9000a1eec001877f00160f143a080390bca1ed4010853300d2013c028845d028e134c0408134809f1d0429980030efe002c1e2804f007101a63a0853300061dfc02bc00b078a00e425b804f84561e82010c54d0eb9006e1c7821f0675000e191801b078a000c3a087a90f1603ac2e2802080070c8c00d83c50e821ea403484a90966230c0014021904600e200dc3c5004217042e2877f0e82230c3dc878b02321204257893b00ad000618d8365051a0a2c34b869b0fca004406586590cbe17c403a80cd00be08541fb8001003500863bf839f00421e2c027805b000a1eec13a831b071e1dbc1c8874b06d613f404480b90d2e06bc1e783cd03420b5431280750dc21c2432f80d10e5a1a2c34980ca81a317742ef85910862158c2b084f506ca118c32b40b986361f943468819062e0d942ee82bf0ac6032c2c886610e11022618d8005117a1a5c346881907560d941b385dd0ac6054c219404f80b600143dd8275071e1dbc3a08533009e1d744ab82730f6a019e2a587a0809f0c6c43388bc80431d043bf839f00420b943dc8741000a016c027822b02d1013e3a080050f76016c3ae871d0d2e20642ef84e702c61e8422e84b703f5008602d83c50a6600843d0858f04c609944ee8224800b019c005839f009e22d43e3836d05d60c5433b81ab03461a3440c836506ce22442ee85df098a00642c2800480cf019c3bf407382fe029c4d6406780ce01cc0688533015e121c044878b0b8a016c27e83a5009e019c18d885906e21a5c3f2868d10320eb41b388910bbe054c05c80ca81a3019c06880738e960e4403940d181121ee43c583a5009e0ecc4048858815f02243c585c5074a013c033875d0b321eac08280af0a660c6c00888ff0d121f9434384f30d9e1a5c393888f05961efc448881d0eb2082a057c0890f16013c3d5810505421ee2044c0670eba1e3c044874a803f007c046408b8b0e1ee2044c04f00ce1d741cf82a90ede0b840d580c306fa0f4c34b88190b0e1e4c3dc406780ce09b4044805b0b8a19bc185855b0f06091c2d5408980ce1b24033804f05ce049c237878b074a15443dc80890f56022c3a584dd0c3606741e986970fca206418b85dd048602ba045c5510f720e9402782e703560f4c34b869b0fca206431d89010f4212ac187408980ce1e2c1d2804f05ce049c237810505921d2c26e861b002206743f340678b32019c2e088c307aa1ee2033c39f00b6013c173812708de019c044808b0e96137430d819d03820f4c132869710321774057c5830a8a1c4a045c39f00ce022402d804f10b20aac34b87a11032104c25586410bbd022602d804f05ce049c23787ab01121d2c26e861b033a07041e982650db1022602782e70356216406180af0d2e1a6c08188190c76177c2ee81a909e22512033c39f00b6013c173812708de1ee41d986a90e5a0dc43ea874b07a613744e2404f809e002c3bf804f0b8a1e2c3a0804f0b86170400588c30f7212040c382e5104e12b441e837105c20e5c3d787a109a206cc15b404f873e0344033804f0d2e1a6434688190ce61d043a5875d0ef602243bf404f80ce0344027805b09fa0e7c03dc74b00f6036c3c580bd06da273c1e683a10116060206dc36b07260f341e7876105d20b6c18d81bd03ca05f203dc2e10d65019e10183c5009e01ec068839f00b61d043a5831b039a137410686970fca1a3440c83170bba090c2c1819b0722038c0ba816f029a0d9c1b4836f05121dbc443864b00ce036c0ab82a705a201f2106c5990f7e0a0c46e877f01c60cf2101c04f0f15019e3c2806683e70c6c00888910196059432f834706ce029c08641438fca1a3440c89e50cb60ecc065c31b01960c5a068c04f073e1e2c18d83710286034434b87e50d1a206418b836506ce22441d985dd03e2158c0a982530d461962068c14306e2013c3c58599073e1efc1e683cf01a21dfc1c780bc8287013c3c5839f06e20b9c1e68697103217740cd831b0d1a0d9c0a683650ac60a243f28011062e0cdc2a88741078a01ec02d85570285066e124877e82871ed40a1876f071e08cc2be852f087e0ac20a1c6971032)) (q (ReplayFast.packedGroup 6 0xdb404487af004209d43dd8005000e1ea4040876f09b21d2c2be84f7080e175c035850b088d02261cf8088804300543bf88c30f561e8400180210ede0e4c3a58081818206ac18a836d073e010c42c86970d361a3440c863b06ca177401b813102560aec0f6803d120d00860248081000e0b1c3dd4007800e00543bf836d073e10543d587a100061ef417086a90d2e1ee4010880f0f15020600a877f0092000c3d587a9000a118c45a80c90f7619fc25e87ef0fed001e00a877f062a0db41cf84150f561e84001875d007e22f416e820909060acc34b869b016e03142c187e50d1a198c04082ff06ca09dc003828b02c605aa00ac04911861eac04587af002a19943d480af8e9623ac07883068117022c13a87bb015e1ea43d088170ab61d7205cc8170eb9022e00183910e9606ac1b5839f009210543d587a1079e1a5c40c80b90eba00844ab878b0f76203c04540b9873e000c0d583cf0d3618ec02487a1007e240409887a90166136418340498f56000c024877f01721ebc0dc89f281731ed43d080b904ea266a05cc0030f6a01243bf839f00d202e43dd85e5019a1e843d587b50efe0c5420a876f0426079c33b87e505fe1e2c2a580a4819702e418a836d073e000c3d0807b0e960e4c3b782130a72079c0d181b50cee1a3440c83650bba0a4414580750a961c1a05cc39f000601ec3a583930ede084c42787bc809301a43d588c300921ebc00a87a9102e0e4447140a5901e1ee2024c0690f42000c3d58127078a0e7c05c84d9018e179413a85a506d60e443b7874b035601243c5831b020a21cc17f82d505be1a1c34486910c7a0d941b3812f02560a340a780a5122101262f280cb067215d422b804906b2065417a89b10781032e07980df0246003a063c7bb01771d643d040b9873e1ed43d080030f561ea400287bb04ea0e443a580c3109a1b1c3ea8858812b15643ae408992a622a201cc0c10d0500862e280390042103c3dc4081840209dc13489f080f706ac0608794807304143f2823b0071015e0608330808706ac06085f3079d00e64a682fe804304141494003878a000c3bf8741001600e4010807b00861eec04084b31056013c2f284d903fe1dfc3da802f04261d743b7847d05fa064c02b829703ad015e21f843d0559013e06c81e2808701ec0ff874100061dfc00583c500720084259804309b2200405c800f009e1d7402888450f6a084c071876f0f160db402b87b903d6095c16981d70daa1a5c34c87e50ce6004437d87d680af000c3bf87410042010c03d800b078a00e425984d901722004007804f0eba07fc42287b501c61e2c1d2836d09fa0ecc354872d05d20b6c3ea80bb0301013e3bf802f0412100404a876e8087010c063875d103a000c010877f00860db4063875d0e82002c1e280390966136402780570f160e7c0f4859900f61dbc3df821105c21a5c35487e50d1a20640f9801111220222063c7410042000c3bf800b078a00e4259804309b2013c0f4836d00f608243b4874b073e0c5446e86970d1a20641b28367112217742b1829502a21954333405780f607fc1e28254809f013c400800e808701ec0ff874100061dfc00583c50072008425987b5005e084c10b82070eba1dbc26c88010ed21d2c1bd839f00861e2c05d872d0766224402b87e50d1a00440f980898196041c26340578cee1a5c102404380ae10542a487b904c20d7408a80c7008a010c13e807d058a14fa03dc08900061dfc068878b06260e943a0802100160f1401c84d90966200403d87bb10560db413a80e501d225542e8800f0cee11f41ca82190d1a10fc17e836505120ab203dc0030efe022413680d10f160e9400583c50e8200e427e836d03ce14e433b87cd10321a6c448814300f503463a0802100061dfc00583c50072136425988010112034405c8051001e036c07587bb01c619e43da40eb85ea1dca071c74100a20084001877f00160f1401c84d90966200405c80db0a921ee44b989431165036e0e2895e81a302243a0802100061dfc00583c500721364259880100ae1054068836d009e203c00787b904b2087417681fd0f760a241cf8315046e0eca068c08900421d0400183c501b603443dd40db8efe002c01c84d909662004415827501ca03a4007839504b208644d540d181121ed43a0802100061dfc00583c5007212cc02b841509b220042a487b904c20d7408a874d018f22cc1e082cf0a8d02261cf80030efe0224010800b078a1d0401c84d90966031c3dd845d0bca0db43bc8511033a139c1d440c78006128c3bf40b981d2047a040c4d9096620040278081001d02263a0802100061dfc00583c500721364259880100d2013c007875d11de1eec040c82b04ea03942bf8394809f102c027406983761e8202bc961023224ec20b404f81d211fa015c52b0a521cfc015800e80431ea400287bb004215c43fe80210f5200143dd80030efe002c1e28741007217942b881e70cee206402784b708ba16c42d382c50b06075c40a8516809f00843d480050f76000c3bf800b078a1d0401c85e50ae2015c17684570b62169c49582790172013a02bc0030efe1d0400583c500721ea400287bb03ce19dc3f280210bca15c43ae839f00ae1e2c44f87b90a56115c2d382cd009e12b420a4057873e1e84001877f0e82002c1e280390f5200143dd836d03ce) (q (ReplayFast.packedGroup 6 0x1a52002c211065d000e1a5834d049e09344384001802a0014000840100361dbc465877f06da000c00c87af011200843d5401b8002001400a801b0043137c420401b80421dfc1bc80030002001400a80190f5e02243d5401989b212c43e04015800a11bc00083c500321d2c475801500361dbc03885ed0b9a0fec0358914803700543d7800303721ed400d802180321d2c00a87af000a0004001836f01121eac253865080371dfc1098538803300543d780050002006426f89d28033001400084a70cca1eaa00ac0050002001e25889d8800b00043d480050f76236c3d480050f76000400180070f160e942e2805b0bca117400a874b09ba00643bf803106da0c644aa87ab0f9a12ac34d801a80330e4413a40158f16000c0d580050f7600042e2805b08ba17941d2827506d60c6c00a80230aea00a41e58697103223cc2f14015895620bc08287aa800f1ea400287bb0002000c1e28015073e00643bf800b05020db42f2845d006209043e6869b000e1d2c26e801b8a32067401283ca800f000c3d480190efe002c1e28281000a1eec1b680010bca117401882410f9a1a6c33e87d9073e00543da81ab0796006c3d580070f7200843cc40258aea00a2010c51b005a00a42b4888c803300543d480050f7600040018127078a00643a5839104ea016c2e088c30f7223f4209873f09ca03b40104019802a1ea400080030356030c00c87af00b613442da8025053211d200cc00300021ea400287bb002a0e7c22e80250bca056c3da8127078a00643d5800709b6179428c81dd00f2026c2cb402388ba1794011402985a616c2012c5c11186001c3dc402389ce072200dc4630006090433f87ef0fda0fdc4da863d05b2133c07f88f106a1006600287bb00021174001827506d60e3c1c8876f0e960064014875c8033000c06181ab08c6000420d82dd07961a5c34c869b0fa623d431d847709820b64466803501fe241c1fc88f1051615ac2c68622802b1ea400287bb0002000c09383c500320dac1b6877f073e09d402d84bb0b6a17043dc84130e7e0054012874a802b0dac13a87af03720df438f80150ede1b1c27385770faa265c1e9800f0036087c169802280331ea400287bb0002000c1e280190efe002c14085e508ba0e7c018804304821d2c33b87cd09ba206434d83cf0bbe067427388d880631dfc3da802f04261d74269876e80331ed43d480050f7600040018127078a0e7c00c874b072209d402d84bb0b821ee4209873f004b1394076816100430cec012800e8033000400181ab01860f3c34b86990d361f4c31d8131025600643d7890b00b5006607d87d31032030c20d84ab0f56230c2ee846311320a8c07f84cf07ee0fe447a858d0b16241c3dc803b081100560618924800f104c47e873f084e0ffc007400180061e84000877f00160e7c1b68315000e1ebc0dc87f10d2e1a6434d868d103219cc31d836706ca17742ef80370032158c27587cf03da079a003c021002a001c4bd80b309b2129423e80010efe0c541b6839f000610fc03d83290f2a1d2c33b819d08f205c2010c01500021dfc00583c50f520bc400282750f75005600180010efe002c3d083c506d60e7c18a80150f5e06e43f886970d361a3440c863b06ce0d9445185dd0bbe00dc2b182bb09d60064010876f0dfa0e4c0f680430e95008614d828d072a056c1de4019816e029c0954015800e005426c84a50bae00043bf800b01961ed200ac36b000600043bf800b0f420f143d482f1000a03243dd8015073e0c5445a86770cfe1f3434687ef0d360d9c1b280190ede0e4c3a581ab029e21fc1e5803d056a074200cc4fd0efe1ea406487a105360a441ca815b00421ed425e83ef00321fb2010c0c907e2274400cc47b08ca22fa00ac0010efe000c3d480c90f420dac005803f0ab20e7c18a88b510fe19dc0d581a30d1a1d2c1b2836707261dbc148828b051a00642a986f30c3e055432140018062008440b80310002001c0018127078a1ea400a805a8063008400087af000606e400384870f421d740248069073e01cc42c83710d3600c431d876f030a20e2039c46f015d012600080070f42000c09387a9097e001402d87bb0b8a1e2c04a87b50ae212f4295843b044604740c680648043000c3d080010f5e06e40038487078a0dac4bf838f07221dbc3a5804909361a5c34d87e5103218ec018875d00421e2c2e283170022177c2ee824301f6139c2c1853f03dd00c624d86970d1a2064018869b0c761f9434f81b9007e0b7441c80bf0af2220405a871100e500c60a784ef006225aa039c9ad021e0a2c3168365063e17c2024c3910e96000400387a10006049c1e287a900b60054155875c8043023405980f301be04ac00780fb0cf50006003800104ea1eec00287a909b212942eb800104ea031a00fc31f0e0900562e085c50f721e2c130801e8003001c000801500020e443a587a10006001415587bb12ae1d7200ac7a909b222ea000c3910e960e3c3b7897f06d6001c0018127078a1ed442c86971032000426c84a508fa10d421e80150f76179426b81dd0a22026c27385f50b5900562aa87a08003000c42c869b0c761a643e9869710321a343da81ab000e121c3d087a907e2030c15582d9026211dc01e85bd0b6a119c1b283670a960594000828b00e5001e3d080030f56230c02480150efe) (ReplayFast.packedGroup 6 0x2843dd85490f6a08b4114821d0efe1dbc3c4831506e61d2c19686770cfe1a343f7894f03b1028644a83030ca622840c180fd022a0282095c6531142012c0a0841b039a19ec027404b807609ec025889506ad0456221808080eb014432e8148807701d4095803b022a22541eb819e822b0d6c098825d00ea0452098c075025600ec098866d07ae0d7a08ac11506aa1d0c03e412b82c604da03ac07502560974450813b0286052209dc075025609740d18115026604ea0d1c8a102ca1c840a2412b825609f40a1c04b028504ee336828680eb01d418183dd0ed901d609d807507ca22540cfc04b050d04ee1f0819f02760a1a0cfc3db06b5067602787a8812b165404a413184fa04dc0258130833702dc066419382e606340da4081831202040dd4085810a185a0b1c2f31141026e1218343124e026a0a5c051096a052a097c305025e060c1f3412f830604ba0a7c00b10f504e6438853d0c3904d644a8877114d03f60c180fc81af035c0888162825f22540d9803a823705440a987ce82270f9c1f481af0cd903fe0cb81b881fb064c0cf813080ef063403b40d9831a068405a8077112e06d203bc183036606bc0ee4063834a20b2018c09104f90036000879701fe0032015c7a30f5100360f4877f0af61f7c00681df005603f409a875703fe1ea43d0831500c600c43a5837509a20cb433f87ef1075018e05980c9019e1d043a580d903961394031402b83d21dfc2bd87df001a03f409a875703fe0c540ef87a90f161e84015874b006326640e881e680570ebc1ba8139019e13444a386770cfe0cc411087e50d1a18f43f7831706ce24a423d8245029e0fcc0f0400d826a07a42bd875703fe0dac1c583890f521dbc3bf874b062a033c19686770cfa1a34006878b075e1f7c1b387a102a2046a006c13503d21dfc18a875703fe0dac1c5874b0f52033c196867f0fde18f41c480fd04da00342e985cf0af603fc3ef87a100ee1d042ad883910ba1eec0ce8189005606ec01881b480ef033c06c81d5107e01dc0cd81bb036a068c27d40ff81fa15ec3ef80fe820f0eec08340fd81fa1d72006c009001a08e207ec1e901fa0e241c585cf06d604d42bd875703fe08bc10e800f0146044c3ef87a90ede1dfc3a587bb0f420c54067832d0cee19f4346811b075e1e2c2a7810c82370d9c1b2801f029e054c1458291105a1f3c02e83f30065044e2bd8305025d043605280ad1026105207ec75d03d21dfc005875704521dbc1b98315026a1ea4117821d001e028c2bd81df03fe14a421f843b07fa10d42ea81d10f76044c3c583af01fa1d0408d832d0cee20644c2810c823702cc06781e4821b0ebc3f2868d10320d9c1b288a303a6075c2c384c50522160c04a86b5048618d4086835281fb1dfc3d481270e8a03f40e4867706c61eaa089c7a102261d0430581e302361d2c0e786ae83bf05ec0ef41e98eae08b42bd8529071a0ff43d0875d03cf156c3dd41e5906e1d2a0f1c0cf08961344248806e8227044c0a14135880e15ec294408f826a023a0efc1870ba9077603e82f7015e16ba0edc65d035606d20ecc3770091000e2e4800282ab12bc0aa411383aa044a0ebc5c511d1074e2e2883083a3179c0b441cd89fa12e20e4c4fd097d071e27e84ba838b13f40ef41c189fa13e20dec5170f5d06ee28a87ae8373144c3d741b58a321eba0d9c1db0f5d06be0e387ae835707643d741a9894a1eba0d1c4ad0f5d068625587ae833f14343d7419b88b21eba0c9c4610f5d063622e87ae8313115c3d7418789b61eba0c2c4530f5d060e2f587ae830312cc3d7417f8bca1eba0bec1d30f5d05ee2f487ae82e712c43d74007800e1eba0b5c305110905a60008796826f228412e81370ca5048605a812082cb075411841638622116a0b0c0ad09d2056644a80ec826b04d40e182f682af0fec2424155816a016a0a3c4a70195012600f8048828722543b64139862a0dd41934135811e0f9c1dc88a081d303a4076804b112904c644a83ea825f21ac25e409786fe025a096c0fb019504ae1ee835f0cd9048e08a838b0cda271a08fc375065904761f482c103121cc2089c3030141043e160826680930ddc024410b816e026a083c857023212b44bb41038a66165a015c02b0f7104060f587b881ff14cc4f840f3859a1ee2076c8650f7103ae39f87b881d3258c3dc40e592761ee2071c4950f71037e2a287b881b707dc3dc40d992121ee2068c8ed0f71033638787b881970f8c3dc40c584be1ee205fc53b0f7102de12d87b8816b104c3dc40af8b261ee2056c2610f71029e299826a813715043dc40958a7e1ee2049c5430f7102362998416811710443558252811302b40ac4081833213ea039c051023201cc32988a080f708743b14075914204e43294073895e224a038c101033e04aa019c0330c0901be268863e80770fb41f483bb0cd900e60d68038803713841fd897c802f0414064831300161afc36387e504761a0430989bb069e223c195812d0256006c15e8951002e021430b8075081e197c01d406980160c54321405b8226127a02bc4df037d01261b38365029e054438a4043820a015a01fc24305f500ee138806e806b030448e403189261052014c3b106ca0aec2ee4025900a1f5a011c173012605ba010c52707ee0ef200dc17b0305006606482b9020a201200ac6770476)))) (q (q (ReplayFast.packedGroup 6 0xffc2d38429041e1f142d880af005a011c04180cd04ce14d4002874101021dfc01781ad06fe1a0a02fc5e700ad00ce44a805e8037025c00d80318bce1dfc1c280568037003404b85990f6a1e841a4875d0036137c01883af060a0c5402a821302460dac00580770bce15d43e285a9086a160c24280b3065a19dc33e868d103202544b58023003e178c148828b02a2054c08d86db07ea00ca0a4c31306e60cb205ec77f070a02f20a1c12907d9025e04b85e70f520e1400680770aea218409d87a10f6a1f143ae8143115a1d020a1c3850646049c1a480bc812f1e843bf87a9001a1ed405680770bce15d409d884b0d8e1a0404b413b82461fa42ea41378246175204dc819001613b404d85830bb5026e11d87e5020a13b447c809b029d04d60ad81c481ef056c07b40f982b603e2036c15b00d904c60b6874a825f05c43a5412b82de1d2a070c0e10e9504a60e5874a82470e2c3a5411f87061d2a06ac0d50e9501ae035874a823b10ec2ea402386ee008a04dc345013500f6268811c804b009401e887e80bf017c1ac411d818606b40b34119890e106c028809d12b219b40e1826e822b05d43a5408d86e6023206cc0770f7502ae22f8308811b1fcc37783168103030c060877680ff0a3414887ce80ef05a40bf857500ee0c140c485b080ef15d40bf875d011a00343da85590f42063403f807701b216c43d487ab05ee061c0ef80ab037602041b583850e82139c0cb877f002a0d6c3c5408d8a9a0232083c36b0716041c3eb4111801617143b840f181e21d2a086c5b90a4a11da04bc0cf012d0326064874a800f0de400340d380a2034c06e400786fe001c3a54089811206ea083c0c10e95040e0be874a820300040568796802b005415c405f80be0d6a050c0a1050902b6056876e808b01143b740fd82021dba077c29b0fc103b60c8876e81d30aa43b740e58df21dba071c50f0edd004e009876e81bb0a6c11f40d785f21dba036c29b00d901ae035876e81a316043b740cb84321dba064c3870edd03161c0876e814f134427680a68163055405a819b0c06003a056c5810712179c18080b10a1d02ae0c681da815320342f14035806a03044db40a786c2279a052c31506ea251a00bc0c909da118c2e188f9020a1a5400b83b7091a1b3411e81b70e4e0c92050c773014d025618d83af06c9020e180876e80ab0e243b7401b80aa1e2a003c7a901421e5c3d0801b012a001c025800d0f6a1d041c5800700621eec3d588fb0f16155c0414095871600c404a401b8f52028400d87a081431ea4050838b0f2d0286046855500621eea04fc0050f15000e30b83b500050246062888480ff179c26f8077032501ee0bd85d4807b00f44384061863a0bba02fc11d07cd012e25380b5019612640cb81c0809302a4082846c8047017c02e831b009100163ae808301420014011800d04ba1ed40e8854b0f421154081403183a2015a011c095010500163ae80a102d2012c04180a5000a1ea41ac88950e820e5c01180e70f6a00c403d876e806308a4018806080f71eec3bf83730586161a030c389133d008e0118894800b02943ae81690142020c025874106b22254002802383a213a43d0854b0f6a15c404f85b0800b1dfc18a8895072e11bc3dd80ab0e5a1a0434980050ede0e2403d83750e9623ac0e7806102ea008c06e814d043208d203dc31506ce0534011896d0e95008e1c484e3039e2622002c315112a01fc1cb846f06e615241b387b5029a00143a588eb0716073c0b88023012201ec06e400586e60c54060800503b102ae1cb8586814b1d740b480a5045a1ed4041835906ba152c07787a0814b14d40b440a182d21d740418305012b1eec2a4808d801a1ed2041c1690eba01540ac80ad00f2166404a40558eba02b43dd805505fa00043cb8161021a268202ac75d0f7602b402a80e5032a0bd413f8083015620940b440558ede1d743dd80ad00961dfc005808d00021e5c0b08305050a09fc4c880ed062a01541cb807f014a0dcc0ff88130142003c06880e30b06035c19680b31261035e33b868d10320d942f1828b05221b6a052c415014902860d480ad060a060c0978813132203b41ec800f06ba04d4075809f092e06f2046c77f00161eec0568741005600043cb8161060a0a1413f899101da0dcc18a835d005a07fc02a839701f60cb403f86770cfe1a3440c863d06ce0d94094817705160a4431287090b221772039c9e7019e1b02025c75d007605a2022c045131d00ee039803b014225c43da80e900961e8404680fd0f090236074803b014225c43da804b0f42014406b808d01df22541aa84e901cd0236039804b0f42014409180d680e709b401d80a101061dfc4b887b501d2146c02587a100e61eac0ff874b01de1ea423180cf011a01a433b40ef807602844b887b500961e84074846f01de067407ec1f902d6039a077c04b0f4212d40d1816507721db206bc65311420502050c04b0f4201cc3d58051007607fc06b884702221dfc3d48653114201d40a080b301aa1d2c4f386c70d02023618a811e809700ec074841b011a028408c8653009622840a08027020e03ba050c03b01d2028408889710a961ed2050c6531142012c0a4803b0ca6228409580a106ae09e40bd83ea81431eac09581810f52118c01d86531142012c0a080b303fe03a41cb889500fe) (ReplayFast.packedGroup 6 0x1eec04f800b0e821ea400b87ab016a0ebc06d400f8f6a003c0734015812e1dfa007c0030201002e005800f083600043cb8009018d004e05b8012801f1ed42a5800b8eba1e8400180ed0efe1ea400c80010f2e035c00a800b024e01440228885005e03f4016809f04861eac007831300aa13b41f28397003603ec084814101aa029c4f3839903621afc1058819126d006e49e8352803300043cb8003004200563dd875d0f42001404180550bce0024028808907cd001e12888330f61000e00380bb0005004647d801a800f001c3da85570005001e00087970022001c1c280b8800f0044002809f0eba001c000879700061ed43bf837f002a05ec26f83af0a9200640608043066200743d5401982e61d040d580b100ea03fc02d4015800e1dfc1bf87b50426027c00a8019006a006e02587aa80331d7404f877f000e0dfc00a83130f6a084c23780010f2e1d0405880910f5602cc196867710322612008c09f0b8a00143ae8007083600043cb87b50f52004419183850e6602f4061801902f6044c1cb831b06ee005400d87ab08c6041400f86bf11320a8c26783f7009a028c4788657004d007e2e287e50d1a08ec4c08095003e123c145808a80370e1400d40218a921ed200cc09f0b8a000c26881ad002a0ebc1bb8041129613ac00c86490dc600f44628023128a1a3c39281d6803317140d684d1075e252c275804106ee1a3440c802303ae2244472803d0132183c372806e802b1ed42a4800280231ea404f800700061ed43bf821306fe0c4c067832d0cee1f942a480150eba001c1bf809f083600640088740803300043cb81ab0e4601d200ac75d00061ed43bf800706fe027c18982130f52152403987ab005600ba008c0150f5606840968010802b0c4c3da8463002a0c64403801902f213cc1da80848037068405a8121019a0ccc13d8340800f00043cb80070206048c0bd8053030a1114036400780021e5c00d80210f6a1dfc00d846f000623ac00385570efe11bc000879700061ed404f8005062600c409385490ff219dc04d87ab014a21e2018c75d0e8204a4046401b8f6a000c00087970036155c08f875d0bfe057c412401b803600ae3da80030a92155c093877f0426106c2b687a90056027c04780170cee19fc33e87cd0f561f9440c863d0fde1ba43ec86bd016a043429383ef07ee00c401c803b0b46112428080468063002c018803f0b36176a01fc23d0b46141c2c48585036e018a01dc5830bb200fc06f403989de0b5c171859d0db602041478566806316742ed401b80061ed400d85570eb9006e00187b50a9200bc3a087b500061524136877f0426002c00087970ada00ec09480510f52027c3d58123062613b4018801b00160cb4059814101f6063c043812b02621b4411d84c900b219c437185030b420a92018c4ed00021e5c094867704760c84043840d01f6240c0a08583021601f2017c0b50e82121c41e80510681000e00180d8804f0ddc03f80948007000c3dd402181e22092001c02100021e5c0018323070a00c42f38027007209b4017403980021e5c1c285e7004e1d74002830512ca0f9c0c583c300f204d2013c7e9037d00863dd812700021e5c00183230f6a015c05e40038f6a00043cb87bb001215343bf80010f2e000c02f83150f6a1eec004851b0f5200841bf809f075e009c3a080c1020e0cc433b868d00d202541b3829102a60124358402780021e5c3dd875d060a1ed400480d300cd000e00087970f7600241d387b50f7601dc3bf802100021e5c004854b0f421344067837f04261d7404f8313029201cc33b867f0f561f9431e8611004e1d04038803d049600e402e8002804f0c1404e805102d6046406e8243004e069a02fc7bb00be1ea2010c0010f2e00843da87bb00af153400440218efe027c00087970f761d7418287b5042601dc2f381230012050c02b851b0e821ea4015808f0cee19fc33e87ef0fb208f434687e50efe0c4c3da82130016006c1d7801106ce0abc030801f075a0082052c7a90f56129c09040a18196013a04bc0e90eb9024e254893081230144327814b12ba19b4016408f8efe027c015875e811b1ce40a540898e6a0282040c617027101f607080d5001d01b60c38115011204ba035c0c501710196076874080b7014432e812500e901060d2804080a7061c09b4033915e01ac08a402d8122228200ec0fb028d006e1b9877e8013179c00d80f50036115400485d10bce006c0048055024600cc05587c5010216c41ef80af00fa0e1403b808d005a0074036891500a610b4257806480a71094029805b022e03e40a2401d87fe111c00e8428811b02d4016408182ae0fec22387c300d9011e46084288067174c004402f866a2094077802701ed00b63d487ab014a1dfa004c01b0bce00cc0168009005e11542ba80f5015617543e280af087610a4029808f04ce024a017c01b0bce11542ba80ab005e169a019c01b0bce246422a8575015a02ac08e87c50b4e00bc07584270852024c079813f04860cec3da875d0f1602343bf402f8b06017c00d85e700ee103405a8032805b017c00d85e700ee003c016802f08aa15d405585a70b06024c206803380661ea43d5878b0b8613b419083af015100be22a80770bce15d41ff87c50b62169c08780bf011e071c213402d8036179c48c805f00ee02d422a85750276)) (q (ReplayFast.packedGroup 3 0x1f5c3d586770cfe012c3f2868d103218f43d083170052025401b81f1004900460b48001000601ac062878b002223dc02f401180061e2c0328015002223ec3d54011802a05a400180c50002017c008806a801706640e0400982d21ed4004800b0aae0012004c00b118e0022008c04b0e25002e00180c90002017a004c0170012002c00a87b50a9215543d080110f15002e00a800300161eec26f80e2802f1d040048003019204a439c803280131ea4000c01508de002c3da80010f2e153400489d6802b061c000879700060154068807a801f035c4ac400b80021e5c3da800f00121eec2aa8003002a1e8400087970012) (q (ReplayFast.packedGroup 2 0x402f88c700221dfc00483af06ea0c4c0b48001002a000c3ae805500be005c3a0800b0f5613b44c2872d0e561a4c3748367001e1e84003815d127d003e0b4800100060244050800e8017000c0b48055002a12a4049804f002604f409980e50016127200bc01500221dfc088800906ea0c4c0d680c111f6) (ReplayFast.packedGroup 1 0x3400181690002015402f8007118e0012003c0010f5205a4003800300aa0004010805e800f1e2c001816900aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h52 h58 h60 h64 h92 h124 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u29 := (R (R (R Z4062 u60 60) u93 93) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z865,Z1752,Z3327⟩,⟨(R u7 Z335 7),(R Z1019 u116 116),(R (R Z2166 u105 105) u122 122),Z3570⟩,⟨Z499,Z1223,Z2444,Z3820⟩,⟨(R u7 Z720 7),Z1537,(R u126 (R u102 Z2799 102) 126),Z4035⟩⟩,⟨⟨(R u65 Z64 65),Z897,(R u52 Z1837 52),Z3386⟩,⟨Z386,Z1098,(R Z2221 u123 123),Z3619⟩,⟨(R Z540 u67 67),(R u57 (R u29 Z1254 29) 57),(R Z2511 u33 33),Z3880⟩,⟨Z761,Z1558,(R u52 Z2878 52),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R Z164 u3 3),Z916,(R u102 (R u101 Z1939 101) 102),Z3443⟩,⟨Z452,(R u71 Z1161 71),(R u37 Z2278 37),Z3708⟩,⟨(R Z593 u92 92),Z1355,(R (R Z2643 u113 113) u116 116),(R (R Z3957 u60 60) u124 124)⟩,⟨Z788,(R (R Z1603 u93 93) u127 127),(R u63 (R u57 Z3010 57) 63),Z788⟩⟩,⟨⟨Z287,Z952,Z2057,Z3506⟩,⟨Z477,Z1197,(R u102 Z2373 102),Z3757⟩,⟨Z673,(R u29 Z1455 29),(R u37 Z2712 37),Z4000⟩,⟨Z807,Z1647,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z807⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z875,(R u102 Z1757 102),Z3332⟩,⟨(R u7 Z341 7),Z1023,Z2183,Z3578⟩,⟨Z512,Z1228,(R (R Z2461 u44 44) u64 64),Z3825⟩,⟨(R u71 Z736 71),(R u126 Z1541 126),(R u63 Z2815 63),Z4045⟩⟩,⟨⟨(R u65 Z70 65),Z903,(R Z1867 u116 116),Z3397⟩,⟨(R u1 Z402 1),Z1117,Z2253,Z3645⟩,⟨(R Z568 u44 44),(R (R Z1311 u28 28) u58 58),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3884⟩,⟨Z769,(R u63 Z1563 63),(R Z2907 u116 116),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨Z183,Z926,Z2011,Z3451⟩,⟨Z456,(R u71 Z1171 71),Z2329,Z3716⟩,⟨(R Z597 u92 92),(R Z1362 u28 28),(R u52 Z2648 52),Z3975⟩,⟨Z795,Z1614,(R u57 Z3014 57),Z795⟩⟩,⟨⟨(R u102 Z291 102),(R Z966 u67 67),(R u57 Z2076 57),Z3524⟩,⟨Z481,Z1202,Z2383,Z3762⟩,⟨Z689,(R (R u29 Z1473 29) u61 61),Z2753,Z4010⟩,⟨Z811,(R Z1655 u92 92),(R u126 Z3306 126),Z811⟩⟩⟩,⟨⟨⟨Z35,Z881,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3337⟩,⟨(R u71 Z361 71),(R u29 Z1032 29),(R Z2195 u44 44),Z3593⟩,⟨Z522,Z1234,Z2482,Z3835⟩,⟨(R u71 Z745 71),(R u126 Z1545 126),(R Z2829 u39 39),Z4072⟩⟩,⟨⟨Z153,Z907,(R u37 Z1885 37),Z3427⟩,⟨(R (R Z436 u89 89) u105 105),Z1127,Z2260,Z3665⟩,⟨(R (R Z572 u28 28) u44 44),Z1331,(R (R Z2593 u116 116) u122 122),Z3940⟩,⟨Z773,(R u63 (R u29 Z1568 29) 63),(R Z2911 u116 116),Z4153⟩⟩,⟨⟨Z187,(R Z938 u3 3),(R (R Z2034 u38 38) u39 39),Z3456⟩,⟨Z460,Z1177,Z2342,Z3724⟩,⟨(R u29 Z605 29),(R Z1366 u28 28),(R u52 Z2654 52),Z3984⟩,⟨Z799,(R Z1630 u64 64),(R u126 (R u125 Z3193 125) 126),Z799⟩⟩,⟨⟨(R u7 Z305 7),Z973,Z2124,Z3534⟩,⟨Z485,Z1212,(R u63 Z2394 63),Z3769⟩,⟨Z702,(R u29 Z1503 29),(R u126 Z2790 126),Z4017⟩,⟨(R u1 Z823 1),Z1726,Z3319,(R u1 Z823 1)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z891,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3359⟩,⟨(R u71 Z367 71),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2217 u105 105) u123 123),Z3615⟩,⟨Z529,(R u57 Z1245 57),Z2487,Z3861⟩,⟨(R u71 Z751 71),(R u29 Z1554 29),Z2859,Z4105⟩⟩,⟨⟨Z157,Z911,(R u102 (R u101 Z1934 101) 102),Z3433⟩,⟨Z444,(R u7 Z1139 7),(R Z2270 u124 124),Z3690⟩,⟨Z579,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2620,Z3948⟩,⟨Z777,Z1584,(R u57 Z2926 57),(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨Z247,Z945,(R u102 Z2052 102),Z3500⟩,⟨Z470,Z1187,(R u126 Z2367 126),Z3752⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u52 Z2663 52),Z3992⟩,⟨Z803,Z1635,(R u63 Z3231 63),Z803⟩⟩,⟨⟨(R u71 Z321 71),Z997,(R Z2142 u58 58),Z3564⟩,⟨Z491,Z1219,(R (R (R Z2432 u103 103) u109 109) u127 127),Z3789⟩,⟨(R u7 Z710 7),Z1511,(R u102 Z2795 102),Z4027⟩,⟨(R u65 Z840 65),(R (R Z1735 u33 33) u38 38),Z3323,(R u65 Z840 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z866,Z1753,Z3328⟩,⟨(R u7 Z338 7),(R (R Z1020 u92 92) u116 116),(R (R Z2167 u105 105) u122 122),Z3572⟩,⟨Z500,Z1225,(R (R Z2456 u44 44) u64 64),Z3822⟩,⟨(R u7 Z722 7),Z1538,Z2806,Z4038⟩⟩,⟨⟨(R u65 Z66 65),Z899,Z1848,Z3388⟩,⟨Z387,Z1099,(R (R Z2222 u105 105) u123 123),Z3620⟩,⟨(R Z541 u67 67),Z1288,Z2541,Z3881⟩,⟨Z764,Z1559,(R Z2883 u64 64),Z4134⟩⟩,⟨⟨Z179,Z917,(R u102 (R u101 Z1940 101) 102),Z3445⟩,⟨Z453,(R u71 Z1163 71),(R u37 Z2285 37),Z3710⟩,⟨Z594,Z1358,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3960⟩,⟨Z790,(R (R Z1605 u93 93) u127 127),(R u63 (R u57 Z3011 57) 63),Z790⟩⟩,⟨⟨(R u102 Z288 102),Z958,(R u57 Z2067 57),Z3510⟩,⟨Z478,Z1198,(R u126 Z2374 126),Z3758⟩,⟨Z674,(R u29 Z1461 29),(R u37 Z2716 37),Z4002⟩,⟨Z808,Z1652,(R u63 (R Z3237 u61 61) 63),Z808⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z876,Z1758,Z3333⟩,⟨(R u7 Z342 7),(R u29 Z1025 29),(R Z2191 u44 44),Z3579⟩,⟨(R Z514 u3 3),Z1229,Z2478,Z3829⟩,⟨(R u71 Z739 71),(R u126 Z1542 126),(R u63 Z2817 63),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z71 65),Z904,(R Z1868 u116 116),Z3417⟩,⟨(R u65 Z415 65),Z1123,Z2254,Z3649⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1312 u28 28) u58 58),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3885⟩,⟨Z770,(R u29 Z1564 29),(R Z2908 u116 116),(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨Z184,Z928,Z2028,Z3452⟩,⟨Z457,(R u71 Z1172 71),Z2330,Z3718⟩,⟨(R Z598 u92 92),(R Z1363 u28 28),(R u52 Z2650 52),(R (R Z3977 u60 60) u124 124)⟩,⟨Z796,(R Z1627 u28 28),(R u57 Z3015 57),Z796⟩⟩,⟨⟨(R u102 Z293 102),(R Z969 u67 67),(R u57 Z2080 57),Z3528⟩,⟨Z482,Z1205,(R u63 Z2385 63),Z3763⟩,⟨Z690,Z1500,Z2760,Z4011⟩,⟨(R u1 Z814 1),(R Z1657 u92 92),Z3310,(R u1 Z814 1)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z882,Z1799,Z3339⟩,⟨(R u71 Z362 71),(R u29 Z1041 29),Z2201,Z3596⟩,⟨Z523,(R u57 Z1239 57),Z2484,Z3837⟩,⟨(R u71 Z746 71),(R u126 Z1546 126),Z2839,Z4073⟩⟩,⟨⟨Z154,Z908,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3428⟩,⟨Z440,Z1128,Z2262,Z3666⟩,⟨Z574,(R (R Z1335 u89 89) u92 92),Z2594,Z3941⟩,⟨Z774,(R u63 (R u29 Z1569 29) 63),(R u57 Z2920 57),Z4154⟩⟩,⟨⟨(R Z188 u67 67),(R Z940 u3 3),(R u102 Z2048 102),Z3458⟩,⟨Z461,Z1182,(R (R Z2350 u38 38) u62 62),Z3733⟩,⟨(R u29 Z609 29),Z1367,(R u52 Z2657 52),Z3987⟩,⟨Z800,(R (R Z1631 u28 28) u64 64),(R u126 (R u125 Z3194 125) 126),Z800⟩⟩,⟨⟨(R u7 Z314 7),(R u52 Z974 52),(R (R Z2138 u44 44) u58 58),Z3545⟩,⟨Z486,Z1213,(R u63 Z2401 63),Z3776⟩,⟨Z703,(R u29 Z1505 29),Z2792,Z4019⟩,⟨(R u1 Z827 1),Z1727,Z3320,(R u1 Z827 1)⟩⟩⟩,⟨⟨⟨Z61,Z892,Z1818,Z3382⟩,⟨(R u71 Z368 71),Z1076,(R Z2218 u105 105),Z3616⟩,⟨Z531,(R u57 (R u29 Z1248 29) 57),(R u57 Z2490 57),Z3866⟩,⟨Z754,(R u29 Z1555 29),(R u52 Z2865 52),Z4108⟩⟩,⟨⟨Z158,Z912,(R u102 (R u101 Z1936 101) 102),Z3434⟩,⟨Z446,(R u7 Z1145 7),(R Z2272 u124 124),Z3696⟩,⟨Z581,(R (R Z1339 u89 89) u122 122),Z2639,Z3951⟩,⟨Z778,Z1585,(R u57 Z2927 57),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨Z259,Z947,(R u102 Z2053 102),Z3501⟩,⟨Z472,Z1191,(R u126 (R u102 Z2369 102) 126),Z3754⟩,⟨Z652,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u52 Z2666 52),Z3993⟩,⟨Z804,Z1636,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z804⟩⟩,⟨⟨(R u71 Z330 71),Z999,(R (R Z2143 u44 44) u58 58),Z3566⟩,⟨Z493,Z1220,(R (R (R Z2434 u103 103) u109 109) u127 127),Z3803⟩,⟨(R u7 Z713 7),Z1512,(R u126 (R u102 Z2796 102) 126),Z4028⟩,⟨(R u65 Z843 65),(R u102 Z1749 102),Z3324,(R u65 Z843 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z869,Z1754,Z3330⟩,⟨(R u7 Z339 7),(R (R Z1021 u92 92) u116 116),(R (R Z2168 u105 105) u122 122),Z3574⟩,⟨Z503,Z1226,(R (R Z2458 u44 44) u64 64),Z3823⟩,⟨(R u7 Z723 7),(R u126 Z1539 126),(R u63 Z2808 63),Z4042⟩⟩,⟨⟨(R u65 Z67 65),Z901,Z1859,Z3390⟩,⟨(R u1 Z392 1),Z1102,Z2250,Z3632⟩,⟨(R Z545 u67 67),(R Z1309 u28 28),(R u52 Z2544 52),Z3882⟩,⟨Z765,(R u63 Z1560 63),Z2905,Z4135⟩⟩,⟨⟨Z181,Z919,(R u102 (R u101 Z1941 101) 102),Z3446⟩,⟨Z454,(R u71 Z1165 71),(R u37 Z2291 37),Z3713⟩,⟨(R Z595 u92 92),Z1359,(R (R Z2645 u116 116) u123 123),Z3961⟩,⟨Z791,Z1606,(R u63 (R u57 Z3012 57) 63),Z791⟩⟩,⟨⟨(R u102 Z289 102),Z961,(R u57 Z2070 57),Z3519⟩,⟨Z479,Z1199,(R u126 (R u102 Z2375 102) 126),Z3759⟩,⟨Z675,(R (R u29 Z1469 29) u61 61),(R u37 Z2719 37),Z4005⟩,⟨Z809,(R Z1653 u92 92),(R u126 Z3304 126),Z809⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z878,Z1765,Z3334⟩,⟨(R u7 Z344 7),(R u29 Z1028 29),(R Z2193 u44 44),Z3589⟩,⟨(R Z515 u3 3),Z1230,Z2479,Z3830⟩,⟨(R u71 Z740 71),Z1543,(R u63 Z2821 63),Z4067⟩⟩,⟨⟨Z141,Z905,(R Z1869 u116 116),Z3424⟩,⟨(R u65 Z418 65),Z1125,Z2256,Z3661⟩,⟨(R (R Z570 u28 28) u44 44),(R Z1313 u58 58),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3886⟩,⟨Z771,(R u29 Z1565 29),Z2909,Z4147⟩⟩,⟨⟨Z185,Z932,Z2029,Z3454⟩,⟨Z458,(R u71 Z1174 71),Z2333,Z3719⟩,⟨Z599,(R Z1364 u28 28),(R u52 Z2651 52),Z3980⟩,⟨Z797,(R (R Z1628 u28 28) u64 64),(R u126 (R u125 Z3186 125) 126),Z797⟩⟩,⟨⟨(R Z294 u69 69),Z970,(R Z2086 u33 33),Z3530⟩,⟨Z483,Z1209,(R u63 Z2388 63),Z3764⟩,⟨Z699,(R u29 Z1501 29),Z2766,Z4013⟩,⟨(R u1 Z817 1),(R Z1658 u92 92),(R (R Z3315 u124 124) u127 127),(R u1 Z817 1)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z883,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3341⟩,⟨(R u71 Z365 71),(R Z1046 u5 5),Z2205,Z3613⟩,⟨Z525,(R u57 (R u29 Z1242 29) 57),Z2485,Z3841⟩,⟨(R u71 Z748 71),(R Z1547 u93 93),(R (R (R Z2856 u103 103) u117 117) u127 127),Z4075⟩⟩,⟨⟨Z155,Z909,(R u102 (R u101 Z1932 101) 102),Z3430⟩,⟨Z441,(R u7 Z1132 7),Z2264,Z3670⟩,⟨Z576,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u52 Z2598 52),Z3942⟩,⟨Z775,(R u63 Z1571 63),(R u57 Z2921 57),(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨(R Z189 u67 67),(R Z943 u3 3),(R u102 Z2049 102),Z3469⟩,⟨Z467,Z1184,(R (R Z2353 u38 38) u62 62),Z3742⟩,⟨(R Z621 u5 5),Z1384,(R u52 Z2659 52),Z3990⟩,⟨Z801,(R (R Z1632 u28 28) u64 64),(R u126 (R Z3210 u122 122) 126),Z801⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z982,(R (R Z2140 u44 44) u58 58),Z3550⟩,⟨Z487,Z1215,(R Z2404 u39 39),Z3778⟩,⟨Z704,(R u29 Z1506 29),(R u126 (R u102 Z2793 102) 126),Z4022⟩,⟨(R u1 Z830 1),Z1728,Z3321,(R u1 Z830 1)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z894,(R u52 Z1830 52),Z3384⟩,⟨(R u71 Z369 71),Z1087,(R (R Z2219 u105 105) u123 123),Z3617⟩,⟨Z535,(R u57 Z1251 57),(R u57 Z2493 57),Z3868⟩,⟨Z758,(R u29 Z1556 29),(R u52 Z2866 52),Z4109⟩⟩,⟨⟨Z159,Z913,(R u102 (R u101 Z1937 101) 102),Z3437⟩,⟨Z450,(R u7 Z1146 7),(R Z2273 u124 124),Z3701⟩,⟨Z583,(R (R Z1340 u92 92) u122 122),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3954⟩,⟨Z780,(R (R Z1601 u93 93) u127 127),(R u57 Z2928 57),Z780⟩⟩,⟨⟨Z261,Z948,Z2054,Z3503⟩,⟨Z473,Z1193,(R u126 Z2371 126),Z3755⟩,⟨Z656,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u37 Z2703 37),(R (R Z3996 u60 60) u124 124)⟩,⟨Z805,Z1641,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z805⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1017 u92 92),(R (R Z2164 u105 105) u122 122),Z3568⟩,⟨Z496,Z1221,Z2435,Z3805⟩,⟨(R u7 Z714 7),Z1514,(R u126 Z2797 126),Z4030⟩,⟨(R (R Z859 u89 89) u113 113),(R u102 Z1750 102),Z3325,(R (R Z859 u89 89) u113 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z873,(R u102 Z1755 102),Z3331⟩,⟨(R u7 Z340 7),(R (R Z1022 u92 92) u116 116),Z2170,Z3575⟩,⟨Z509,Z1227,(R (R Z2460 u44 44) u64 64),Z3824⟩,⟨(R u71 Z733 71),Z1540,(R u63 Z2811 63),Z4044⟩⟩,⟨⟨(R u65 Z69 65),Z902,(R Z1865 u116 116),Z3395⟩,⟨(R u1 Z398 1),Z1114,Z2251,Z3644⟩,⟨Z546,(R (R Z1310 u28 28) u58 58),(R Z2566 u58 58),Z3883⟩,⟨Z768,(R u63 Z1562 63),(R Z2906 u116 116),Z4136⟩⟩,⟨⟨Z182,Z922,(R u102 Z1957 102),Z3449⟩,⟨Z455,(R u71 Z1169 71),(R Z2299 u61 61),Z3715⟩,⟨(R Z596 u92 92),Z1361,(R (R Z2646 u113 113) u123 123),Z3965⟩,⟨Z794,Z1609,(R u57 Z3013 57),Z794⟩⟩,⟨⟨Z290,(R Z964 u67 67),(R u57 Z2074 57),Z3521⟩,⟨Z480,Z1200,Z2382,Z3760⟩,⟨Z678,(R (R u29 Z1470 29) u61 61),(R Z2722 u61 61),Z4008⟩,⟨Z810,(R Z1654 u92 92),(R u126 Z3305 126),Z810⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z879,Z1773,Z3335⟩,⟨Z360,Z1030,(R Z2194 u44 44),Z3591⟩,⟨(R Z519 u3 3),Z1232,Z2481,Z3833⟩,⟨(R u71 Z742 71),(R u126 Z1544 126),(R u63 Z2824 63),Z4070⟩⟩,⟨⟨Z152,Z906,(R Z1870 u116 116),Z3425⟩,⟨(R u65 Z424 65),Z1126,Z2258,Z3663⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1314 u28 28) u58 58),(R (R Z2592 u113 113) u122 122),Z3939⟩,⟨Z772,(R u63 (R u29 Z1566 29) 63),(R Z2910 u116 116),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨Z186,Z935,Z2031,Z3455⟩,⟨Z459,(R u71 Z1175 71),Z2336,Z3722⟩,⟨(R u29 Z602 29),(R Z1365 u28 28),(R u52 Z2653 52),Z3981⟩,⟨Z798,(R (R Z1629 u28 28) u64 64),(R u126 (R u125 Z3188 125) 126),Z798⟩⟩,⟨⟨(R u7 Z304 7),Z971,Z2117,Z3531⟩,⟨Z484,Z1210,(R u63 Z2392 63),Z3767⟩,⟨Z701,(R u29 Z1502 29),(R (R Z2774 u38 38) u62 62),(R (R Z4014 u60 60) u124 124)⟩,⟨(R u1 Z821 1),Z1712,Z3318,(R u1 Z821 1)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z884,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3351⟩,⟨(R u71 Z366 71),Z1050,Z2214,Z3614⟩,⟨Z526,(R u57 Z1244 57),Z2486,Z3854⟩,⟨(R u71 Z749 71),Z1553,(R (R (R Z2858 u103 103) u117 117) u127 127),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z156,Z910,(R u102 (R u101 Z1933 101) 102),Z3432⟩,⟨Z443,(R u7 Z1135 7),Z2267,Z3689⟩,⟨Z577,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2613,Z3945⟩,⟨Z776,(R u63 Z1572 63),(R u57 Z2922 57),Z4158⟩⟩,⟨⟨(R Z190 u67 67),Z944,(R u102 Z2051 102),Z3479⟩,⟨Z469,Z1186,(R u102 Z2366 102),Z3746⟩,⟨Z626,(R (R Z1388 u89 89) u92 92),(R u52 Z2660 52),Z3991⟩,⟨Z802,Z1634,(R u63 Z3230 63),Z802⟩⟩,⟨⟨(R u71 Z320 71),(R Z991 u28 28),(R (R Z2141 u44 44) u58 58),Z3563⟩,⟨Z488,Z1217,Z2415,Z3780⟩,⟨(R u7 Z707 7),(R u29 Z1508 29),(R u126 Z2794 126),Z4025⟩,⟨Z833,Z1732,Z3322,Z833⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z895,Z1831,Z3385⟩,⟨(R u71 Z370 71),Z1097,(R (R Z2220 u105 105) u123 123),Z3618⟩,⟨Z538,(R u57 (R u29 Z1253 29) 57),(R u57 Z2497 57),Z3875⟩,⟨Z759,(R u63 (R u29 Z1557 29) 63),Z2869,Z4110⟩⟩,⟨⟨Z161,Z915,(R u102 (R u101 Z1938 101) 102),Z3439⟩,⟨Z451,(R u7 Z1148 7),(R Z2275 u124 124),Z3707⟩,⟨Z587,Z1341,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3956⟩,⟨Z785,(R (R Z1602 u93 93) u127 127),(R (R (R u57 Z2929 57) u58 58) u61 61),Z785⟩⟩,⟨⟨Z264,Z950,Z2056,Z3505⟩,⟨Z476,Z1196,(R u126 (R u102 Z2372 102) 126),Z3756⟩,⟨Z659,(R (R Z1392 u92 92) u123 123),(R u37 Z2710 37),Z3999⟩,⟨Z806,Z1646,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z806⟩⟩,⟨⟨Z334,(R (R Z1018 u92 92) u116 116),(R Z2165 u105 105),Z3569⟩,⟨Z497,Z1222,Z2439,Z3810⟩,⟨(R u7 Z716 7),Z1517,(R u102 Z2798 102),(R (R Z4031 u60 60) u124 124)⟩,⟨Z864,(R u102 Z1751 102),Z3326,Z864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
