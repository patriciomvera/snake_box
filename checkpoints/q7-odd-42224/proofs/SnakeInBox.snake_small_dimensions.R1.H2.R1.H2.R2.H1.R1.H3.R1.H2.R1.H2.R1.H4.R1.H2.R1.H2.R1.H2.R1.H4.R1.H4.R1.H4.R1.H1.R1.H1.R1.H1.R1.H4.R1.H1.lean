import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2483662 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 105015642841239) (lf 123709622395033) (lf 2056403)) (node (node (lf 1253401) (lf 138553766936676) (lf 1253401) (lf 1253401)) (lf 106115557073053) (lf 53332690018385) (lf 9445872513900345131196)) (node (lf 106113677910169) (lf 954875284611965060) (lf 9076870068535266394278) (lf 3408201)) (node (lf 163834346438699) (lf 14698586323) (lf 9298240007368015970476) (lf 3408255))) (node (node (node (lf 110511187435657) (lf 138550679928886) (lf 110511187435657) (lf 110511187435657)) (lf 532533) (lf 9224371956933029675162) (lf 974935)) (node (lf 120407194837147) (lf 106115691405487) (lf 141302345441489) (lf 140204310257855)) (node (lf 11208532131) (lf 128107668906183) (lf 132506789404901) (lf 3424599)) (node (lf 59927477755949) (lf 121510599237829) (lf 140203773485231) (lf 1884262))) (node (node (node (lf 11678236816) (lf 125357211287616) (lf 11678236816) (lf 11678236816)) (lf 35738222026805) (lf 139103322218709) (lf 860249)) (node (lf 85837127663781805736280084) (lf 9371810785588751483038) (lf 15504007331) (lf 141304224555201)) (node (lf 12148121765) (lf 15705260236) (lf 16040943843) (lf 3359079)) (node (lf 16040452263) (lf 9076798002144061571222) (lf 141303419363561) (lf 131951596797976))) (node (node (node (lf 46732801187861) (lf 126458065109076) (lf 46732801187861) (lf 46732801187861)) (lf 68723570810925) (lf 69825498701915) (lf 2072701)) (node (lf 10805829783) (lf 140750441922720) (lf 9003074085041039229124) (lf 3391797)) (node (lf 100617059360931) (lf 114912724066449) (lf 132507057873069) (lf 3408249)) (node (lf 12550824083) (lf 53332287332377) (lf 1007699) (lf 98967589650476)))) (node (node (node (node (lf 9463472261) (lf 131953475846196) (lf 9463472261) (lf 9463472261)) (lf 135802505322647) (lf 1008925627905540248) (lf 1728691)) (node (node (lf 119307817394327) (lf 139653412798566) (lf 119307817394327) (lf 119307817394327)) (lf 139100905971885) (lf 123710025212121) (lf 9445872510601273245884)) (node (lf 106113677893785) (lf 14362935495) (lf 9076870067985174806694) (lf 3195211)) (node (lf 129204227498147) (lf 14698569875) (lf 69826572574827) (lf 1245208))) (node (node (node (lf 86321394720901) (lf 116560715481146) (lf 86321394720901) (lf 86321394720901)) (lf 94905178124558541550665770) (lf 53332555767885) (lf 8523800631)) (node (lf 102815008776339) (lf 106115691372703) (lf 8302034753247350751392) (lf 9445881521099733975230)) (node (lf 11476983971) (lf 119310502109321) (lf 16175145191) (lf 3375457)) (node (lf 103915460010125) (lf 1098997070630109380) (lf 1144046262788374702) (lf 85772107743256))) (node (node (node (lf 10805715081) (lf 139650862661696) (lf 10805715081) (lf 10805715081)) (lf 33539064504365) (lf 139103322218653) (lf 8389615675)) (node (lf 121506572230797) (lf 35738356260897) (lf 57731139264581) (lf 1157564758318907584)) (node (lf 15369412773) (lf 15906513101) (lf 9224444023324234498218) (lf 3211631)) (node (lf 1466419) (lf 1777753) (lf 141303419314385) (lf 98966515908636))) (node (node (node (lf 118207768879251) (lf 123159664394326) (lf 118207768879251) (lf 118207768879251)) (lf 106115557187757) (lf 140202833862875) (lf 14020088513050138345532)) (node (lf 12819095707) (lf 55531042054213) (lf 9003074083391570215076) (lf 3522869)) (node (lf 11208532105) (lf 132506252353737) (lf 139104396091621) (lf 3506553)) (node (lf 33538661720085) (lf 53332287234073) (lf 679987) (lf 109962706092076)))) (node (node (node (node (lf 13221601413) (lf 105565330604086) (lf 13221601413) (lf 13221601413)) (lf 1107989974220161174) (lf 14832853203) (lf 16980549813)) (node (lf 118757994471574) (lf 9298023808194401632412) (lf 123710025179297) (lf 14093884496544902529086)) (node (lf 123708011454621) (lf 12101532535098593321028) (lf 57731273498697) (lf 3375445)) (node (lf 129205167055019) (lf 48933972254741) (lf 132507192090855) (lf 1490998))) (node (node (node (lf 112711552868493) (lf 126456320278586) (lf 112711552868493) (lf 112711552868493)) (lf 105015911211163) (lf 68725718556701) (lf 17114783959)) (node (lf 981871590655615122) (lf 105015911309487) (lf 9445746396616225063072) (lf 141304359002353)) (node (lf 8338730055520019054755) (lf 8560226109437932765320) (lf 15638241481) (lf 3514795)) (node (lf 1062952877763674276) (lf 12618104422856315822162) (lf 62129856913489) (lf 102264782405656))) (node (node (node (lf 10403111059) (lf 125357748158536) (lf 10403111059) (lf 10403111059)) (lf 68723570860061) (lf 139103053652125) (lf 16980599019)) (node (lf 121508719730829) (lf 11806208975238779502624) (lf 13134550210374361710628) (lf 3449251)) (node (lf 125906229436549) (lf 15906611405) (lf 68727060930661) (lf 3457393)) (node (lf 12282405043) (lf 48934106603545) (lf 1153054011731837136) (lf 109961632350236))) (node (node (node (lf 100615985488019) (lf 138552827412566) (lf 100615985488019) (lf 100615985488019)) (lf 103916399665309) (lf 140202833862815) (lf 141304224719085)) (node (lf 14966841503) (lf 125907840344261) (lf 13208400242012188368994) (lf 3359035)) (node (lf 11141415048) (lf 1080987069898653896) (lf 139104396091565) (lf 3391869)) (node (lf 1098981675319574692) (lf 119311441764553) (lf 2007267) (lf 126455380754476)))) (node (node (node (node (lf 10268778629) (lf 123157516910646) (lf 10268778629) (lf 10268778629)) (lf 450613) (lf 16846151899) (lf 1135041811574325428)) (node (lf 1269787) (lf 69823350956091) (lf 123709890961569) (lf 141304358887615)) (node (lf 123708011454609) (lf 114912455614661) (lf 7584161893) (lf 3490133)) (node (lf 1053944578930204834) (lf 12544200348022960848916) (lf 132507192058031) (lf 1736788))) (node (node (node (lf 918828892453707908) (lf 109964048269376) (lf 918828892453707908) (lf 918828892453707908)) (lf 9224227824150619963546) (lf 139103053766869) (lf 16577650871)) (node (lf 18143888236565) (lf 140200551866527) (lf 15504023779) (lf 141304358904001)) (node (lf 12148056227) (lf 181426532859980) (lf 16040960235) (lf 3424613)) (node (lf 11745452199) (lf 122610110881943) (lf 13577312604388730732592) (lf 117657945423896))) (node (node (node (lf 945853788618670227) (lf 139651399532616) (lf 945853788618670227) (lf 945853788618670227)) (lf 35738221912093) (lf 9298167940976811278492) (lf 17114816731)) (node (lf 8117414157133615939724) (lf 106115624304800) (lf 130307497681093) (lf 3326229)) (node (lf 15503515811) (lf 62128917192777) (lf 68726792429613) (lf 3424627)) (node (lf 12550856883) (lf 5973401673) (lf 974947) (lf 126454307012636))) (node (node (node (lf 819742003801809042) (lf 131956428636256) (lf 819742003801809042) (lf 819742003801809042)) (lf 139100906021021) (lf 1008928926708973726) (lf 139104664527037)) (node (lf 53330676293661) (lf 125907571875973) (lf 131407143526567) (lf 3522881)) (node (lf 15570616456) (lf 1728595) (lf 130307497500845) (lf 3506557)) (node (lf 134153036538020) (lf 119311441666201) (lf 2023651) (lf 100067638165556))))) (node (node (node (node (node (lf 1335429) (lf 117659824472116) (lf 1335429) (lf 1335429)) (lf 100617327796375) (lf 1008925627905638600) (lf 2056371)) (node (node (lf 2214797333) (lf 139653278580836) (lf 2214797333) (lf 2214797333)) (lf 139101174472877) (lf 12986944728738600517712) (lf 9445872513900345000124)) (node (lf 123705863954585) (lf 1026932878649892996) (lf 8781695141208057757862) (lf 3457353)) (node (lf 96218878664867) (lf 14295916691) (lf 9298226494919463764140) (lf 3441023))) (node (node (node (lf 13490069641) (lf 139650191573046) (lf 13490069641) (lf 13490069641)) (lf 434201) (lf 1810525) (lf 974903)) (node (lf 102814874558611) (lf 106115691405471) (lf 123709622460577) (lf 140203773386943)) (node (lf 11476967587) (lf 119311039013061) (lf 128108608659657) (lf 3490135)) (node (lf 59927477723173) (lf 9003002018649834406084) (lf 140203773452463) (lf 1966192))) (node (node (node (lf 9731940489) (lf 126456722931776) (lf 9731940489) (lf 9731940489)) (lf 35738222026797) (lf 123709890928797) (lf 206716105719896)) (node (lf 85837127663781805736230924) (lf 9371806279240076607646) (lf 15772442787) (lf 141303419248833)) (node (lf 11611185285) (lf 5436448837) (lf 16846282987) (lf 3408231)) (node (lf 16040583343) (lf 9076770979996205891734) (lf 141303419347177) (lf 138548666662936))) (node (node (node (lf 1243039680132481045) (lf 131955623329876) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 68723570810909) (lf 69825498701911) (lf 1711436586065690716)) (node (lf 12819112095) (lf 140750441906336) (lf 9003074085041039229092) (lf 3424565)) (node (lf 127005875298467) (lf 132506252353741) (lf 139104127639781) (lf 3424633)) (node (lf 1482805) (lf 5973385289) (lf 1007667) (lf 100067101294636)))) (node (node (node (node (lf 11074084997) (lf 138550545711156) (lf 11074084997) (lf 11074084997)) (lf 135801968320663) (lf 1008925627771322520) (lf 9224480056518695862450)) (node (node (lf 119307280507017) (lf 138554572243056) (lf 119307280507017) (lf 119307280507017)) (lf 139100905971869) (lf 123710025212113) (lf 2089087)) (node (lf 123705863938201) (lf 15436677319) (lf 1908841) (lf 3342667)) (node (lf 129205167038635) (lf 981902380739747986) (lf 69826572574823) (lf 1277980))) (node (node (node (lf 95117487743109) (lf 117660227125306) (lf 95117487743109) (lf 95117487743109)) (lf 94905178124558541550665754) (lf 68725987057749) (lf 7986798679)) (node (lf 120407194820755) (lf 140200686117047) (lf 9445746397716005191840) (lf 9445881521099197104318)) (node (lf 12013854883) (lf 128107668971721) (lf 15638257865) (lf 3408225)) (node (lf 130304812884133) (lf 1098999269653364932) (lf 1144045712696983726) (lf 94568200896536))) (node (node (node (lf 14026940553) (lf 116561655005256) (lf 14026940553) (lf 14026940553)) (lf 33539064504349) (lf 139103053717709) (lf 8523833451)) (node (lf 121508719730843) (lf 4362592305) (lf 57731139018789) (lf 1157563658807279808)) (node (lf 15369281669) (lf 14832738501) (lf 1941613) (lf 3375473)) (node (lf 3691421747) (lf 53332287348821) (lf 9445818464107210014928) (lf 100066027552796))) (node (node (node (lf 100615985504407) (lf 125358687682646) (lf 100615985504407) (lf 100615985504407)) (lf 106115557187741) (lf 123710025195679) (lf 1711436585126035516)) (node (lf 14966579355) (lf 55531042086981) (lf 9003074085041038983332) (lf 3359031)) (node (lf 15637733541) (lf 123709085524113) (lf 132507057823949) (lf 3539321)) (node (lf 11363464594523139899412) (lf 6510288921) (lf 13651140118577370775602) (lf 116559775957036)))) (node (node (node (node (lf 13221798021) (lf 109963377180726) (lf 13221798021) (lf 13221798021)) (lf 1107986125593821334) (lf 16846135515) (lf 16443547861)) (node (lf 118757524684936) (lf 9298010295745849426076) (lf 123710025113761) (lf 14093884496544902398014)) (node (lf 106113677861009) (lf 1477237858288345156) (lf 7584161895) (lf 3391829)) (node (lf 837765199746654370) (lf 12544200349672429731908) (lf 140203907735787) (lf 1523770))) (node (node (node (lf 95118293049477) (lf 131953878499386) (lf 95118293049477) (lf 95118293049477)) (lf 7010609527555859234970) (lf 123709890978005) (lf 17114783927)) (node (lf 981886983952629915) (lf 105015911309471) (lf 1859683) (lf 141304359002337)) (node (lf 1351717) (lf 8560262138234951729288) (lf 16175145161) (lf 3195235)) (node (lf 1062944631225090188) (lf 12618104422856315822162) (lf 13577312605488510992464) (lf 105563317338136))) (node (node (node (lf 12013723795) (lf 126457259802696) (lf 12013723795) (lf 12013723795)) (lf 35738221977645) (lf 9298167940976811344076) (lf 16980599003)) (node (lf 846764701413228684) (lf 106115691421857) (lf 13134568224772871192612) (lf 3514795)) (node (lf 8412526040113556504708) (lf 14832738445) (lf 62129722662957) (lf 3482023)) (node (lf 12550840499) (lf 53332287348809) (lf 1153054011731804368) (lf 116558702215196))) (node (node (node (lf 118208171532435) (lf 139652339056726) (lf 118208171532435) (lf 118208171532435)) (lf 139100906021045) (lf 140202699612375) (lf 141304224653533)) (node (lf 8191210140627843104918) (lf 112713432342661) (lf 1612353544764842082) (lf 3522875)) (node (lf 15570616484) (lf 1008921229187940496) (lf 132507057627309) (lf 3416479)) (node (lf 134153036538034) (lf 119311441764505) (lf 2007251) (lf 131952938975276)))) (node (node (node (node (lf 110511187370117) (lf 125356540198966) (lf 110511187370117) (lf 110511187370117)) (lf 532535) (lf 14967070875) (lf 2023543)) (node (lf 50031738724379) (lf 69823350956087) (lf 141302345474257) (lf 140204578824383)) (node (lf 7084274890716363292816) (lf 119310502125765) (lf 62129454227529) (lf 3539285)) (node (lf 1053944579064422562) (lf 12544200349672429617172) (lf 140203907735727) (lf 1753174))) (node (node (node (lf 1302673) (lf 116561118134336) (lf 1302673) (lf 1302673)) (lf 9224218816401005428890) (lf 121510733455517) (lf 1144050110474928310)) (node (lf 51129237069845) (lf 140200551833775) (lf 15772459235) (lf 141304358772929)) (node (lf 15369281699) (lf 1794253) (lf 15906726115) (lf 3457381)) (node (lf 12819226795) (lf 122609976533143) (lf 132507192107241) (lf 123155503644696))) (node (node (node (lf 29139004497941) (lf 117661971955796) (lf 29139004497941) (lf 29139004497941)) (lf 68723839311917) (lf 9298154428528259072156) (lf 17114816699)) (node (lf 990895282651873420) (lf 140750441922748) (lf 134706081112293) (lf 3490073)) (node (lf 12282355879) (lf 1513262256791060552) (lf 59930162339885) (lf 3506547)) (node (lf 12282388643) (lf 5973401625) (lf 974931) (lf 131951865233436))) (node (node (node (lf 963857191877664914) (lf 139653010145376) (lf 963857191877664914) (lf 963857191877664914)) (lf 106115557138605) (lf 1144037465621479582) (lf 139104664395965)) (node (lf 88521357631641) (lf 125908377247941) (lf 127008828350631) (lf 3547567)) (node (lf 15570600072) (lf 5839167571) (lf 139104127393965) (lf 3539325)) (node (lf 1499191) (lf 123709622493385) (lf 2023635) (lf 102266661453876))))) (node (node (node (node (node (lf 1335443) (lf 125356405981236) (lf 1335443) (lf 1335443)) (lf 105015642742935) (lf 1008925627905638552) (lf 1859795)) (node (node (lf 1261056276323049492) (lf 131956831289446) (lf 1261056276323049492) (lf 1261056276323049492)) (lf 139101174472861) (lf 12986944728738600517664) (lf 9445872513899808129212)) (node (lf 123708011454623) (lf 1026937276964839556) (lf 9076843046387410583718) (lf 3490121)) (node (lf 102816082665643) (lf 14698602707) (lf 9298240007367613317292) (lf 3506559))) (node (node (node (lf 13490135177) (lf 105565599039546) (lf 13490135177) (lf 13490135177)) (lf 532505) (lf 53332555817045) (lf 8523800679)) (node (lf 120407060603027) (lf 140200686117051) (lf 141302345375905) (lf 9445881521099734106334)) (node (lf 12013838499) (lf 128107132035269) (lf 15638257893) (lf 3211615)) (node (lf 59926403915789) (lf 990910679573217476) (lf 1144046262788374758) (lf 2064508))) (node (node (node (lf 10805715085) (lf 131954281152576) (lf 10805715085) (lf 10805715085)) (lf 35738222026781) (lf 139103322218701) (lf 2056315)) (node (lf 103914654638235) (lf 1581121) (lf 1053968771944571042) (lf 1157564759124345056)) (node (lf 15369347237) (lf 14027432133) (lf 16040943787) (lf 3424615)) (node (lf 1071961176664260774) (lf 9076798002144061472918) (lf 132507057856721) (lf 139648178307096))) (node (node (node (lf 87421443301523) (lf 138552693194836) (lf 87421443301523) (lf 87421443301523)) (lf 68723570745373) (lf 1576312652513886294) (lf 1711436586065690684)) (node (lf 14966595743) (lf 1613893) (lf 8707908163813707907236) (lf 3473717)) (node (lf 127005875364007) (lf 123709085556881) (lf 130307900350637) (lf 3449251)) (node (lf 3557187605) (lf 5973385241) (lf 811091) (lf 102266124582956)))) (node (node (node (node (lf 13221568645) (lf 139650057355316) (lf 13221568645) (lf 13221568645)) (lf 855784546461073558) (lf 6376104027) (lf 16980549861)) (node (node (lf 87971199107208) (lf 139654083887216) (lf 87971199107208) (lf 87971199107208)) (lf 139100905906333) (lf 141302345490653) (lf 69826438225983)) (node (lf 106113677893777) (lf 15436792007) (lf 62129454243941) (lf 3178833)) (node (lf 102816082649251) (lf 1744981) (lf 69826438324327) (lf 1409068))) (node (node (node (lf 95118293082253) (lf 123157785346106) (lf 95118293082253) (lf 95118293082253)) (lf 105016045559979) (lf 53332555767837) (lf 7986798647)) (node (lf 120409073868947) (lf 140200686117039) (lf 9445746397716005126304) (lf 9445881518900173848766)) (node (lf 15235080355) (lf 8560262142083443769540) (lf 132506789388489) (lf 3440993)) (node (lf 130304812884109) (lf 1098999269854716100) (lf 1974385) (lf 98966247473176))) (node (node (node (lf 14027071633) (lf 117661166649416) (lf 14027071633) (lf 14027071633)) (lf 68723570860085) (lf 121510330736797) (lf 8523833403)) (node (lf 121506840682637) (lf 4362575921) (lf 13134568226422340206660) (lf 3187075)) (node (lf 99517413499013) (lf 15906480325) (lf 68727060930667) (lf 3408241)) (node (lf 3959857203) (lf 48934106603593) (lf 1153054011731837160) (lf 102265050841116))) (node (node (node (lf 118208171548823) (lf 126458199326806) (lf 118208171548823) (lf 118208171548823)) (lf 139101174472891) (lf 140202833862871) (lf 141304224768189)) (node (lf 12819095703) (lf 1459212463857270853) (lf 1892455) (lf 3424567)) (node (lf 15637733513) (lf 132505178546321) (lf 132507057823917) (lf 3219847)) (node (lf 134702859460773) (lf 5973286937) (lf 2023669) (lf 117659287601196)))) (node (node (node (node (lf 84122371432581) (lf 116560447045686) (lf 84122371432581) (lf 84122371432581)) (lf 1107989974220062870) (lf 14832853147) (lf 16443547829)) (node (lf 972865490711134344) (lf 9298023808193998979228) (lf 123709890961617) (lf 14093884496544365527102)) (node (lf 123705863905425) (lf 1477237858288402505) (lf 62129454243913) (lf 3424597)) (node (lf 1053937981860438178) (lf 12544200349672429731860) (lf 132507192090799) (lf 1572928))) (node (node (node (lf 918820095555379332) (lf 138550948364346) (lf 918820095555379332) (lf 918820095555379332)) (lf 9224227824150620029098) (lf 139103322218715) (lf 16577781975)) (node (lf 981886983952621714) (lf 140200551866551) (lf 6913040483) (lf 141304359002305)) (node (lf 55528894341157) (lf 8560262142083443769480) (lf 1080992019110461640) (lf 3375461)) (node (lf 1062952877763674252) (lf 1540295949653041234) (lf 13577312605488510992432) (lf 109961363914776))) (node (node (node (lf 14161207443) (lf 131954818023496) (lf 14161207443) (lf 14161207443)) (lf 35738221977629) (lf 8265136760400524181660) (lf 16980598971)) (node (lf 990879889489084556) (lf 141300197744829) (lf 13134568226422339960868) (lf 3547567)) (node (lf 11745419427) (lf 15906480269) (lf 68727060930637) (lf 3506545)) (node (lf 12148170915) (lf 6510288983) (lf 1153054011597586640) (lf 117658213859356))) (node (node (node (lf 118209782145171) (lf 125359358771296) (lf 118209782145171) (lf 118209782145171)) (lf 103916399599773) (lf 122610245099679) (lf 141304224653501)) (node (lf 1318945) (lf 125908377215173) (lf 1612353545167503463) (lf 3350935)) (node (lf 127554490237064) (lf 1080978823225868432) (lf 139104127590605) (lf 3441021)) (node (lf 134152566751396) (lf 123709622509769) (lf 2007219) (lf 138550008840236)))) (node (node (node (node (lf 13490004101) (lf 126456051843126) (lf 13490004101) (lf 13490004101)) (lf 450585) (lf 14698569883) (lf 1040503)) (node (lf 87421711769747) (lf 69823216705591) (lf 123709890896033) (lf 140204578693311)) (node (lf 8264866511433774596240) (lf 119311039013063) (lf 7047258185) (lf 3359063)) (node (lf 1417261) (lf 121510599237843) (lf 140203773485287) (lf 1835104))) (node (node (node (lf 1433745) (lf 117660629778496) (lf 1433745) (lf 1433745)) (lf 9224227823600260169882) (lf 139103053766813) (lf 974953)) (node (lf 33537319477269) (lf 140200551833759) (lf 15369789603) (lf 141304224686305)) (node (lf 99517413499043) (lf 1925325) (lf 16846266603) (lf 3506533)) (node (lf 16040452267) (lf 9076798002144061571270) (lf 141303419363565) (lf 125354526933016))) (node (node (node (lf 46731190542357) (lf 123159530176596) (lf 46731190542357) (lf 46731190542357)) (lf 68723839311901) (lf 9298167940976408625308) (lf 16846250171)) (node (lf 990895282853224588) (lf 1153027620231151776) (lf 134705812644037) (lf 3522845)) (node (lf 15503581351) (lf 1513271052884082760) (lf 132507057873125) (lf 3252619)) (node (lf 12282388627) (lf 53332287332425) (lf 974899) (lf 138548935098396))) (node (node (node (lf 963870386419859607) (lf 126459138850916) (lf 963870386419859607) (lf 963870386419859607)) (lf 106115557138589) (lf 1144036915530088606) (lf 139104127525053)) (node (lf 106113677910173) (lf 125907840311429) (lf 131407143297191) (lf 3227973)) (node (lf 1400875) (lf 6107603027) (lf 9298240007368016167084) (lf 3359103)) (node (lf 1396180759832092722) (lf 123709622493337) (lf 2023603) (lf 105565196386356))))) (node (node (node (node (node (lf 10872832132) (lf 126455917625396) (lf 10872832132) (lf 10872832132)) (lf 135802505322663) (lf 977398781112287384) (lf 1859763)) (node (node (lf 88520954929289) (lf 138553901154406) (lf 88520954929289) (lf 88520954929289)) (lf 103915996946589) (lf 12986944727638820388896) (lf 9335178535360133824700)) (node (lf 88521223381137) (lf 127008023060679) (lf 9076870068535266164902) (lf 3162443)) (node (lf 102815948431523) (lf 14430134419) (lf 1957999) (lf 3539327))) (node (node (node (lf 900803498022609028) (lf 109963645616186) (lf 900803498022609028) (lf 900803498022609028)) (lf 1531963) (lf 68725718605909) (lf 8523800663)) (node (lf 120409073885339) (lf 106115691372719) (lf 9445746397716005191888) (lf 9445881521099734106302)) (node (lf 15235063971) (lf 114912455598217) (lf 132506789404873) (lf 3342687)) (node (lf 130303739125901) (lf 1098999269854716114) (lf 1080995317913796782) (lf 2080894))) (node (node (node (lf 14026940557) (lf 138551351017536) (lf 14026940557) (lf 14026940557)) (lf 68723839311931) (lf 123709890863261) (lf 8523849851)) (node (lf 121506840682651) (lf 4362592317) (lf 1876069) (lf 1157564759124345024)) (node (lf 12148056197) (lf 14832771277) (lf 15772442795) (lf 3506535)) (node (lf 62126769446957) (lf 9076798001593970114710) (lf 141303419347153) (lf 94568469331996))) (node (node (node (lf 100615582834835) (lf 139652204838996) (lf 100615582834835) (lf 100615582834835)) (lf 106115557187765) (lf 123710025195735) (lf 1711436586065559612)) (node (lf 10671579287) (lf 55530505183301) (lf 9003056068993060733092) (lf 3506485)) (node (lf 1035927981531652258) (lf 132505178579089) (lf 139104127639725) (lf 3473785)) (node (lf 3557072917) (lf 6510288969) (lf 811059) (lf 105564659515436)))) (node (node (node (node (lf 11074117765) (lf 102266795671606) (lf 11074117765) (lf 11074117765)) (lf 1107989974220161190) (lf 14967087323) (lf 16980549845)) (node (node (lf 972865490711134344) (lf 139654889193596) (lf 972865490711134344) (lf 972865490711134344)) (lf 7084401006900703232156) (lf 123710025212065) (lf 14093884496544902529118)) (node (lf 123705863938193) (lf 1646665) (lf 7047274597) (lf 3244369)) (node (lf 129204361715875) (lf 46734814781461) (lf 1648379043718709350) (lf 1474612))) (node (node (node (lf 112710479126669) (lf 125356808634426) (lf 112710479126669) (lf 112710479126669)) (lf 105016045559963) (lf 68725987057693) (lf 17114783975)) (node (lf 837756402579759250) (lf 140200686117023) (lf 9445746397715736690848) (lf 9408965512754617893054)) (node (lf 15235113123) (lf 7969930299079227113608) (lf 16175145189) (lf 3490145)) (node (lf 846771849111306380) (lf 1761367) (lf 62129856946257) (lf 100065759117336))) (node (node (node (lf 936836693155217544) (lf 123158724870216) (lf 936836693155217544) (lf 936836693155217544)) (lf 68723570860077) (lf 139103053717661) (lf 17114833147)) (node (lf 121508719763613) (lf 4362575905) (lf 13134568226422340206628) (lf 3416479)) (node (lf 125906229502117) (lf 13758931085) (lf 59930565189677) (lf 3441009)) (node (lf 3959873587) (lf 5973401685) (lf 1085498367919587536) (lf 105563585773596))) (node (node (node (lf 118209782161559) (lf 131955757547606) (lf 118209782161559) (lf 118209782161559)) (lf 103916399665325) (lf 123710025162911) (lf 139105067180221)) (node (lf 14966579351) (lf 117111747322053) (lf 13208400242012188368994) (lf 3506487)) (node (lf 15637717129) (lf 132506252353681) (lf 139104396091597) (lf 3375485)) (node (lf 103366241173668) (lf 123709622509781) (lf 2056437) (lf 125355869110316)))) (node (node (node (node (lf 9731907717) (lf 117659958689846) (lf 9731907717) (lf 9731907717)) (lf 9076653868811560468630) (lf 14967070931) (lf 16443416757)) (node (lf 118757994471560) (lf 1564735) (lf 141302345474265) (lf 14093884494345342271550)) (node (lf 123708011454617) (lf 12101532535098593321028) (lf 7047274569) (lf 3473749)) (node (lf 1053944579064430763) (lf 12544182333624451366932) (lf 140203907735783) (lf 1638472))) (node (node (node (lf 918828891648401540) (lf 139650460008506) (lf 918828891648401540) (lf 918828891648401540)) (lf 9224227824150620029082) (lf 123709890977949) (lf 16577781943)) (node (lf 1286173) (lf 140200551866543) (lf 1594332549051351139) (lf 141304358904033)) (node (lf 11611185315) (lf 8560262142083443753096) (lf 7449960491) (lf 3391845)) (node (lf 1062952877763625100) (lf 1540295950055702615) (lf 13577312605488510795824) (lf 116558433779736))) (node (node (node (lf 12013756563) (lf 138551887888456) (lf 12013756563) (lf 12013756563)) (lf 68723839311925) (lf 9298167940976811344028) (lf 17114816747)) (node (lf 990895282853224602) (lf 141300197744801) (lf 130307766132963) (lf 3383707)) (node (lf 12282290339) (lf 1712209) (lf 68727060930605) (lf 3359091)) (node (lf 12148170899) (lf 53332287348761) (lf 1007735) (lf 125354795368476))) (node (node (node (lf 118209782210711) (lf 126458870415456) (lf 118209782210711) (lf 118209782210711)) (lf 139100906021037) (lf 140202699579551) (lf 141304224522429)) (node (lf 53328528777241) (lf 117111478853765) (lf 131407277777063) (lf 3506497)) (node (lf 127554490237064) (lf 1080987069898653840) (lf 139104127590573) (lf 3473789)) (node (lf 1098981675319574692) (lf 123709622509721) (lf 2056439) (lf 139649520484396)))) (node (node (node (node (lf 10268844169) (lf 131953610063926) (lf 10268844169) (lf 10268844169)) (lf 4362510361) (lf 16846119067) (lf 974951)) (node (lf 102815008792731) (lf 106115691405495) (lf 141302345474209) (lf 140204310388927)) (node (lf 8265006124671624773776) (lf 114912455614601) (lf 7584161865) (lf 3408215)) (node (lf 33538393350181) (lf 119311307530437) (lf 131407411994799) (lf 1867876))) (node (node (node (lf 1433759) (lf 123158187999296) (lf 1433759) (lf 1433759)) (lf 1548349) (lf 123709890928845) (lf 974937)) (node (lf 51131384602653) (lf 7084410014100092207262) (lf 15772475619) (lf 141304224686273)) (node (lf 125906229436579) (lf 1925339) (lf 15906726059) (lf 3539301)) (node (lf 12819226791) (lf 8191327264458147414166) (lf 132507192107217) (lf 126454038577176))) (node (node (node (lf 46732801155093) (lf 125358553464916) (lf 46732801155093) (lf 46732801155093)) (lf 33538661785629) (lf 1826911) (lf 16846119099)) (node (lf 10805829787) (lf 1153027620231151776) (lf 130307497435301) (lf 3326251)) (node (lf 15503646887) (lf 132505178579145) (lf 139104396091627) (lf 3375481)) (node (lf 12550824099) (lf 6510288981) (lf 1007715) (lf 139648446742556))) (node (node (node (lf 963870386419851410) (lf 131956697071716) (lf 963870386419851410) (lf 963870386419851410)) (lf 139101174472885) (lf 1843297) (lf 9445872513900345131228)) (node (lf 123705863954589) (lf 125908377182341) (lf 9076870068535266394310) (lf 3375433)) (node (lf 58827831877675) (lf 14430150867) (lf 8855504637150434525356) (lf 3383707)) (node (lf 105015642841255) (lf 119311307448473) (lf 2056419) (lf 109963242962996))))))
set_option maxRecDepth 524288 in
private def p2483662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e4094819a9523039c05a4a8f85f2139a546ca5d02962a2e0bb84e309ce0d340068300951301d4543c173150b052c4c348f5820623d2541c06f01212a061ac831494ff01bc1094a7d897218d418385230a09279e324829d0c52279c33241f98a4a05ca0f7c1ef0bea07e239bc7370ee229ee26785df0cc929e651a8681069627c2532c43914c929de3bf871c94eb076414f823694e70d44538c53f068129be08982e094db099c0e981f094d714642a8864314d322dc3324a67829605da530c60114c129961c083aa94c709fc3414a61874619443298a5f85f60d0252ec61302960bfc2734a5b80da0f0252cc0f10081295e306864f097216742b185010d4e1524271815902ba0a940a2819294ab157c2e54a538b2212fc27f4a5188ce293e1c283bc949b01ac020490192021bc2525c55d149312ec2704a4782be1412522c01b05ee0cca521c8c71485023e008808f07760cba521c2ef074529062af87078ade0d02366c6cd0e0e0ce251fc06f060e0f0a51ec58b08c61a5251dc4b5099d28e6186852b061128de323866491bb073412681eb11ba199251ac6850d06157c2b789ee946703ac20d847a94630dec1d9469781f6010234ac6970bae1a52517c64d045128b62ee85e30d2528ae2fa85ef005a2872514c59b0ba5289e084810b107d28960e0817894471dd4344c7650e291a1634285ef0d112886033800702ae27ea50fc477008128765078041013e0acc11b4a0f830a283a4fec18513f9286e08886c305c1286616c8a17837e05e250ac58b0b65284e31c821094230c1c1e34a0f856208d2506c2b30081282e1218834941305240fa4a078c660842502c50b0c85280e40782490fc5280615b82b9008127fe48281ea922f076c48b49fd813e01024fdc13702e127e6227860f06fe0e9a4d8c1d9013e0acc4d8499b8542266a4fbc4630d25274e07189d293eb0ad410849f382b60ac410649f18ca227be329834093db183c4f5c44f050a1a0a4f4c25304821f924f3c69313cb24bc3b749e3855a0abc02049e1821202524efc179024205ea4eec15b0081276e12b87c293b3094c12b87f493af1004085809493ab07840ef800693a706ec02049d1827605da4e7c13d03ed27362bb84e2939715a427149c9869a0d2c33f49c782be05da4e2c611051207c24e1c64f0cfd2706199833505e20dda367c6cf137f1d8432149bd8cb608f24ddc3070c6a0f0a4dcc6470ab219924dbc157000d26d646984f29367192433349b1842226be2fb8236935b1d4c3bb49ab828205ea4d4c2e301c60b6a4d3c61305ea139a4d2c15703b6084a4d1c15702e1268625a850f09a1267e15586330d4d267637284d08da71c6432186d30ed1266e151804093331cec3a98716932f056c4c6c98d054e26562fe82149327055c0ed820c93231cc43bc498f81c601024c6c2a704191b760ad81788dab1b5436e498b916a1cda3a6c74d13131dcc39b49878276001a4c2c17b02f204840a94983827207c24c0c1d503e125fe1c083a692fb0cd4199834506091b46368872c92f71a043448651118d25e630989778c0a0ea24bac3cf06f60e5a4b9c56d06d21b0c2ea49718c620f024b7c3070a0925b621683df073525ae308827f03e524fe49f871292d305040b849678c1a15dc3404965918a1d824b1c369066925863ff814910a1257e1c1805892bb1d9439c495b8802045c04a495990a214bc42a495787fe024a4aac6110c2e21924a9c531029205da4a8c5631219253e4978728929b03ac058494b8bfa07ca4a4c29d0d251c263b68708928f083c10980ed00f50e7e302839f09cd251622786828def1bdc397c7310e5d250e24289418ee224fe3b9872a927b0dfc1e1493b91ae1d3249cc92f0e9524de0eb81f28e8b1d943a2493580ce0842499c7d1126310b407c8484925f1dfc3be492d8eca1e0a495c7650ec524a625c85250a01249e468875e924b0bfc491c1d712430754003491f81ce014403c46d788c61b5c38e83b2923b118c242491b88be1a3a48cc125122f07740034915889e1a1a376c7650dd9244e1d989118f06243e3b28720921b15d41a0490b814608ea484c447086e0d02483c3db1099241636a86e892070dfc1de49018efe1dba47fc8db0dcd23f61c183a691ef139c47b84e291f710c433348f9826605ea47bc34d060123d608a804091e70aac45e48f18eae17aa477c75f11db1b5c3a084f48203040417048eb8202044c02048e9885e1212473c01f0f692396094816691c7041408c804091c312d427848bd855e010400f88bc91bf0b941cb48dd8dc61dd246dc6d30e3123660db81b50246066a46bc7730ee1233e0a488ce91ab13c4469c73511a31dfc3a046eb8efe1baa467c52f02f6012c2ea48cd8dae1d0427848cb80de2132372c6e511931d4c39d46f98daa1be2463c43908960d02462c7730e25230e01d803d057d230613f8680917f0cfc22d48bd82f205ec09081668dc71b4437148bb8c92199245cc36f0ba522de3b888b58ee61d82459c7610dc31dcc370423184ea08c40da48b18cae19641a048af8a1e057c42948ad827222ae0a38006915314a4453c15f02f1229621e84510681228e1ea83eb0f71228642d83d510b9227e40e889d8a26207a44dc8770a2621e244cc2f50745225e44a887d0a2621fa44ac5190a1e2212449c81b0a32207a448c139000d) (ReplayFast.packedGroup 6 0x264428585130a3e210c41c80250432229c408499187be2c3c3218219107a186c2ed861f102201bc1c9884305ca12e4292815f09c217d410940158cc20e340ce8b3708460e441ef822304c200543e085570cd61dc43ba87730eca1d8438a873903ce08643d782ab0c662d043de89910a161494321861f0f7d2d0628c8b25899e1764321499187be11741c982e509d604ec0a5800712320844107807502be1ee43df8513161d11762ed837b0c861ee4289851f0f7e2c943da41e78eea1d9438a83df026604d439b87bd0a1613ac17281e6802b19841c6819d166e108c1c883df08ae042400a813308ba26441558633168213ac1a58453067e19642078b450d5d079e0f3839a968b2c9c2d381c102e52d0e0ec826b046d2d06130850b0e6e26cc3358557106609ac16c499187be09844c8850b0e6e19ac2ab87a29323117409984eb05ca0f7c130821903ce207c1cd85570e331c644c8866a967f1d8c3b087650ee61dd438986670bc20e4a275c4eb0be2139222ec13502660f7c1308b310cd61cdc22e821911251cde3ba87650e2a1dc43b987610c86079c2ed839488bb21fc28588970a3e057c428802502ed0056211839107be09841c680150e6e0aac3198b310cd61dbc3b8877f0ee61c743b0845d0a1618f444b82150a32147c4288b3d82be2c2210ac15f042a01bc59dc86f16730dec1da4b318ab2155c43f445d8e6e18cc2118261161e190c2eb85d90c3e199c3ba87650e72117239bc42304c2086440f88931036155c33587370eea1dcc3b287610e722cc200ac219002a1e42598cb390c5e13b458786430bb22cc259cc89f103a137630f8642802b0e44330838d08ae04240ce8b37055618cc26e80150be2181c25e8211041e01bc0338007167213ac0b68109012e14c42014b39801a2d0226ec4dd13830844107806702422cb226ec14b122d0056211826107be0864330838d033a2cdc00a833b067a0d2c27484e50bea17b42f78b3d09ba0aac108806f00d611e226ec50b16750056211826107be0864330838d08ae04240ce8b3708a60cfc32c840f167a0054271850b16760aac31986af167213742d381c1122e13de006817089bb148c27b8301042a00340378b3e802b0b941c685f50bda13744e082ab0422083c357806f00ce01ac0e080410b4e058c003801516830be459fc403012d270640f85570cd61dc43ba87730eca1d8438a83930bb60dec32188170a3e227c5978813004a0fe418389c0967b13a427285f50bda142c59c8b3b903e155c292866b103a1dc430f86ce96730aac10786af038213dc2d34b3786a2160419f845288bb0aac33084570212117459b806f10de21b42ab8b27099e21aa59bc997011a2cd600f804088bb0aac084806b08b92cc633084570212207c40e88170aae133c40d852509722cbc5988041055e01b422ec45d01960b62599c3590b712cc60ae85a30a012cbe00f808d02f6277c0348b2d8296001a1c8c223107e0e443dd4b2b8082166c2e685d10a5a0d1c1b944778a5a13821c8c39115c6086440c445d81e602440468477004a100a22bc45d0676115a571c2ab14de2b8c0ad810100812b8e319820f042a180c037806b0d52103c23c439188461ae410c8819055618cc1c886210c3e21a443b806f02be08521c8c26110f2155c33587750eca1ce43bd86fb0dd21dc43b98761165621d409a85190c861354571839103d52cae593889b0c860f241f183cf109e21a40128b2980de024a593c52502be12e410782150a0a245c037830914cf00745334b2582be29f2591c6390c152c862a28194963f00b458f8007002e050c02781af06ca062c1a04b1f826e061c0d74b1d830e04c258dc5ed0be205742cc85009633008c0bc4b17857a0aec0208107003e02341028178962b073412681ea9627088c0bd80250f65291e2f685f1148d2c463238692961f1884321475d805a1d72515c5ef0bea2874515875d820e037237ec75d0df92c3610c88109617188428c8642961300940bc4b078ec61d943a747218c5e165c27f46d18da21c82582c0d701a610441a9845296070f0c1e2838508f52c06444862d10452bfe27988d10edd23fe47f8394806b0d4c01a4afd8c922bee217866695df2bbc1e0470b8e160ce257cc1d304de07da57bc5fb07452bd622783a695e70dfc1f883a695e310e42104aef8c1208424c7c213042206fc4c74aed841a08440b485ed03e92bae56e8a230ccd26ce12689b295d3185c0fa860907510eb613e81ee874b0e942f983ac95cf17dc1074ae5804a042404b4ae38bc6179c3348ae18e76133a56fc02506652b76215839495b70c1c52884ff097e0d0256cc5e107292aee30a8aba95af0ba45574ad58cd22b4e511839495a325742664acf82ae251a566c73b099926b607b84868e7726b439d4acb84f607c236dc9910db52b262a88664958f0d142ea46e58dca07aa562c0f108f92b0e32787a6958303ac05a46f98df20b4255fc15f041d2af6321898b14752aee0a481f095730d3c2744ab78a42138a55ac359090d2ace03a82129563188c4114aaf896a1332556c2e90a361352548c05115212aae0308aa9885a2a9e1ee82e907352a9630f8888954717fc2f7853109c52a860378210953f14942714a9d852e0b6254dc08702e12a6629985d4952f019c0034a4393e2194430085ef14852a560ab820e9527)) (q (ReplayFast.packedGroup 6 0x22a4436850f10d62a5e0a5800714fb019c04649e188021b0c1b484af081e227e2e985d506a214e41a045b1879e190c0128661071a1b5c2d8808c8daf042408b84568b63108c1c686610b62115c20080968b63142c1e7837b0432277c0bd85b11152208c57286470802199c40c86d70edd16c61e7837b043216c432386670ede226e3bf871d076916c6411888900ce143c003814b1105079e00a822304c2108c1c6866103ce21143e0888d0c8e1874333876f0ee21dfc3b9871d0efa1d8410a885511362cec0128219103e0fe42d8806f13c2115a44dc3df079e21e443785b18432207c037802512b5085630e83e30c86086428585170a3a207c442887f0c6e057c10a84b91135079e00a822304c2108c2ab866b0ee21dcc3b081e70b622a94528889f0c852946289851f10a516c62d8889f87c61e5a2d8c5b104c2155c33587750eca1c543b887730ec22944321850b113d294630d85db0c3a188c1ca88490f8a21cc411806100de1f7c084808d0032057c502c9170425227e13085570cd61dc43b987610ede1dfc3be86430432146428f885110b21ed4409884d0972191c31c815f164e226e280887b852e161c34845b184c2155c33587710ee61d841d78621079e190c58582190a16147c42888130972057c31b83090a09079e21182610aae19ac3ba87650e2a1dc43b987610e561dbc3bf877d002a088c0ce838d0cc2294422b8b371136079c310837b079e190c1c98b0b0432142c172887b0b62208c59e87c48b63191c231868f0b62120a43dc7bb144e21d440c80250972139454b808c83cf108c111801514a219841c684571136079c1ef87bb10d214ac44f41e78846088c00a8a510cc20e3422b889b04c2155c33587710ee61d840f387bb10f621a444f861d1409079e21182230cc20e340ce8a51166e005422b889b03ce0094295889f114e2c9244fc3f90c6a0c1c5a984530e73104420783bc83cf09842ab866b0ee21dcc3b082190eea1d9439c87b903ce1ebc5a0815f14fa1ef244dc2610aae19ac3b887730ec2226c552879d07be190c44f85130f7d227e13085570cd61dc43b98761113e190c084851310852a9630e8aa4913f09842ab866b0ee21dcc3b086430432144c44f886d169f01bc1fc80250129226e13085570cd61dc43b987610ede1dfc38e862106f60f3c321889b0a26222456dc463076529461118789169e1e522a0c3f50c6a14ac1838a5116a62b6c1a085410a0a057c3ab4b5386960d1c1964aef8c3a2bbc3df8635060e26ec1e2860508be1a3c2c3852b09fd2bbe30e858b0d1e1a4422f829704321ebc31c8aee9237161c48d4b4f822e2cae2008991804a025a1ccc52b060e0ccc1de82e506f20e6231ec2a9054e010216ec40f0681005600a822304c2067433081e30c7a18cc59589910f660aac5a786a90c06196c458820f088e056c14988e305b92d3e24782e09323264408b82ab05c12d1e31986ab0d52180c2a1820f02be169a4c8c6331322188430f883d10860fdc236806f02be0f04304821293232d1c0ce842313222d4c2478115169d2d4e5a68633012e12542448b4f0d5a0d4c45886a90d4a164c1a084370072003c5a8c08d040a05c25a7c63316961aac354859b0c0601040358210969b18cc00f8019122e2d2c108820f00ce26da5a5c2bb057a01024c8c8450aae19ac3b887730ec2190c28585130a3e26425a4c36b095d2d1e31983c907c60f3c41c883d004a11b4037809507820454304898e9657108c35b86bb092e127c3d988450aae19ac3b887730ec222f4595864307c60f3c41c883d168b0094597c06f01292cae319850b0a32144c42088430972057c59386990a0122f63108a83107918f600a863d0d762c3231ec015044618f43ab88bd16192c9610c8816917b125424e88bd162f007c04b4b1393c61aa231ec2230eae00540ce863d16192b8e1bd89c18c860ed445fca770ebd18f633081e3022e0b8417182a50526034431e86ad803e013a355c6ad0bee1aaa45ec49d0c7b278c17044c9867a22fa1c8c5ed0d490056111826108460e34330845707220054264863d0f662c3429783df0c6622f43b18b3f0eca0b943ba89b30cd620942a581d9056a27042754a978276052c54b48bd8c6614bc58b88bc91bb277c00348bd964e210c30f86430a2e20e40128b1313be052c0038919126918f6330838d08ae18f446e87218d720b8c06886b90a5e0b8415782ab055a010445e8b2f003e12e43908097009e0c7418448dd8d720b84155875784321eba31ec6b908ae043407e804116560ab42cd856b08a622c420786aa89930054211839107be19841c6845704462c9435c84c904321ebc15582e1019e0b6a264c6b9084619841c6845704c2042426487630eca1dd44d9866b0ab220bc15282e0899319841c6845702121ae421184c915c6086440d44c987be098409a85590cd608643b787750efe1d943ab87150e7218f43218b4511ba1794264839291bb23742694b458d720b8415282ab101d23760e6864911ba0e3c2f5463d8bb218f42674b2584c21ecc42081350ab219ac10c87710eea20443b987650ec21ce4592850b0a1e14744c8c843167a20e200ac661071a0e441ef822304c206742118b37002a1ecc42285570cd61dc43ba87730eca1d8439c8991108204d45a0499184c2155c33587750eca1c543b887730ec2) (ReplayFast.packedGroup 6 0x2cf6131824d0f991c86058823684730dbc59e423196b208c411c8423071a198458686d70432204c1f18b69101e073412689b30ee21dec3ba87730df61d943b086e90e2a2db43e5806103d60e6c099873709960b94285851f0e42206a5b6c81307c62db414082e296db1aec3618ab1103e2dae28f864296d319841c686d704d20b64171899b092e2c5a064c9090316197406481b4871f0e3c1c940c984ea0322118c231002a1e32063c10d018d08c6330838d08ae1e54140823904622ac45ac86d705c60b6435c89e3005a1ab41a383708e4313ac2b6881e84631e5411c8b650cc20e3422b84230432088c5ac88130dae08c4407824d13661dc43b987610c86147c28e881f10361c8448c882284630a0416c82e3054a266c362802d0d5a171c11880d28e4f1bd43934b678286001a5b2c3e307be213a5b0c635125108e63ca823916b219841c684010dae26421e2c8b70ccd0efe1df85fb07892d0621189b3168220dc13189fd8c8e199a4b9c4010dae008404b423996b200543c687950cc20e3436b8015047225cc22b828105b125ce4b98661071a115c1408661071a1b5c4f186c505c525ce330838d08ae0a0436b8021005a013c1a38453082a034a11cc97316b1031e22b828113fa031c07e8041030a08ce11c860304652ac630e8ab094330f7c1f287ba92e700941c68973143127f622b8b6113fa0d442294b6387be0f3c43449fd88ae2d84229835301a627f40da4b61882a2d7c069803313a92d7e2098415046d2d3e3108623102d20b6416883708c620aa50cc6610dae115c299817b13be2d7c50c82d9169e050c003808d01da0144020802d01a52d7e1408b4e92e725cc5a74b5d8ae617424b9c973004a2d6610c82230f5d25ce361853312e62d645adc14302f52d661b485330baa0d441c68b5907ea0c1419885d3061a13f40bc4b59860a0cda5a7c2190fc52d0648487cc88b702dc22d4b3d8b2615842e849e1891e046447189e30b361aaa2d8c0650121032601980c913aa08ea1c7c5e5071e1342272c069078107fe01686ac83cf051425c84e4802b005411181e70f2a07fc4f085b0960b0dec1ca4a97801a139a4f0c261033a0e3433081e312320f8c1ef87b5109e1b5c36182e305c2278450dc2191025246621186470cce1dc43b987610ede1dfc38e861d071a1984321821912321ed440986d7140a007c00c863d122e0b8454486c30c72213c572884c940b142c0bc89df02f622bc54b88509233108c32386670eea1d9438a81e50c3a1dc43b987610c86142c10c877b0df61ba43b7877f0e3a0e3433085170a3a24643d7881b103a1b5c502817913be05ec0ae8133029607ac0038061012e02343e5806500d20104201836f0d8610dc44f4a058972108c32386670ef61bec374876f0efe1df41c68019140a17b431a8b050612205c09981690a0607ac2c380610d1e1a443e58463052e286c40c4a058032007c25c8661071a1b5c21186470cce1dec37d86e90ede1dfc3be8a0502d205740ac8041000e019458285f5169e17cc59e8b40969f0d2c1a884e496830d04180855d09c92cf620a8058960b138c27383510601281600c801f097205cc2828501026604ec18485870b3207ac00380690d1e1a44020806108be0a5c58287ca923328143df87bd0c6e057c45484b902e61414005891902760c245598006940b0e3433086d7167a28120f2c5e903ca0e5259ec01f00322cf431b863d122e2a2259ec019003e0e3436b89170c7a0b8454486c30c7221dc572886c940b22a44ef817b152e21f22d8c1ff04c21f1442c821910460f8c330838d0dae108c5028b3d1152222428b86430ec61d843b287730eea1c4c33389b30bc220dc1ca829f00c216c416c4b3d940a198436b8423003e006448b863d05c20b643618457151209ac31b8837111226cc28b86cf8d9e1dc2544c211041e01ac4ee4a058c361884552887302be22a403780191409278608b829f054e0aa4149804101a20dbc35645b184d61f7a0ffc661071a27842d881fe93c3187431086230f8a21cc41186d7169d16c613084230cc21d8c3b287750cce19ac32385590f8a220c36b852d004a277c0bd814b000e086453e882283ff09840ce85b10f8a07fc1b486c30846191c333876f0efe1df433081e30a66174c44f8587086e104c20a8691052e0b8416d88e3052606f4512823d003a27520ffc42304c216c43e286470cce1dc43b9872b0ede1dfc3be871d071a198422b87bb07be086432187af0a1627845ab87bf0a1e2a243de84050c722cf45a081fe967b03f403b82a9160b0b6406580f283ff115c020810d1632008c1b68b3d02ae07fc0bd804f040a052c06880c9000e2c1402c4b579152057c31b8023003a245c5aac63d041d2a2628587bb07be1f141c684ed0a1e1ef454487b915cb0dec56d4a8988ae18e45728a89021a03f40208b41854e2cec36e4ae58c720d1c1b6845308220f041de8077063e1b740204a898c72115c572845308220f0403b8b3d040a2a2259ec2d901a22cec36e804f00812cee011801d0082245c59bc15b041d2b9619e834b06a20cdc27585cf003a05a42d58917054e083a4f0c42308be103c347848308a6161c1ab83510b9d16c61308661071a1b5c2d88b370c860f24572853313c12b965728456966f086433086d70a16278422b802513be05ec57283f9102e))) (q (q (ReplayFast.packedGroup 6 0x4cc1ca837b0a1623e40b9801f0032056c31e804110d6245c2a049098a2e209a3b9c5d70bb6031a3b1c7130c862b7c3b189b30ef61dd437d87650dd21c545a688f88ec7142c4198b4d0a3205ec0a2882e8e271d8c3b087650ee61dd4389877195b2199a39bcb3d106e26cc3b8877b0eea1dcc37d87650ec21ba438a8b15072a0e6c09987370996176c172850b110623e427580250ada242256fc21916b2203c4d987710ef61dd43b986fb0eca1d843748715162a0e541cd81330e6e132c2ed82e50a16206c47c84eb004a15b4409851f103d29ce00c891694730aac35d82e08733007c31e42a38e4a1e5400a826904320b6414b829f05420a8c1528b590f960104558882304c610c4030801f0c8e199c3b787710ef61dd43bf87730df61d943be87610dd21c54588845f11f20f241f183df10260e6440c48f98c86079428588f903d5289e31a830709fd28861838ade8ebb161c35747258f2a0054140875d16b21c9416c48cb8c66196c35747258502232c31e47098bf217b4274433986721c243924a0d87ca1e22502c01702e11d763ca801505020b644f0875d0c79278610c8790925b1d8c496869093af161c278497388be1aba4adc2e90ece232426a46f38df61bca478c77f0de122d63b888b516dd238e03a8210919700b406e48bd8a2e190a45cc77f11e115e632e82348acb15e42b2834087330dac2544033925e1d7a00ac01500661e32118c0fd008100ce118803307321e5236bc3cf07ca1ee22a0c63900ee0842264c6030d5106d61a8835303690e6636b83990cc20e342648457084622e434588cb167a2d04111876f0ee21dec3ba87a90f621dfc3b986fb0eca01840e687410efa1d84374871503d604cc2a082e1020a238c0ad817102e6142c39b83e3079e1ed43dc863916751506111861d0c8e0e64330838d08ae108c36184970f8222f41f183cf0c821ed43dc8aef0c7201dc59d854102f61efc298858b09e212d43de48cb8dae0e64330838d08ae09a446548b98dae0e64330838d08ae22e45b886bb0c660b842478919968e1aa40ad8603041d232e16c849f05b522e636b83990cc20e3422b86c305c227845b84399853e0aac14b8661071a132422b842316821dbc3b887750efe1dcc3b2877d0ec21c545b886470c3a1a44588858708be18f445c88bd07920f8c1e783e50f6a1ee43d487c1004618e4030858b07321efa45ec61d0c86088c3d487c100c214641ca845d0f7922e608c86c306de22e4257850b0792190a36bc661071a132422b84230dae22f416c82e104d21aec24d849716821dc43b987610ede1dfc3be871d05c21b0c35d82d904d208fc465891907c60f3c4c88a831099246630e86430a162464012895b066e05ec0098a20923318743218647042a29ac28f8a51164e214210ac21510a9232e4c88908917b18f414f8b3d055619841c686d70992115c211801f12e622f45a0876f0ee21dfc3b9871d0efa1d8448486470c3a246432183c907c60f3c46580949233281428f821492170f8c5b549098ef61bec374888d106e1f7c42c81cd00c20f8c28f873703d522f600f82a705561b0c1b788a905c61ab42d581ad0ba103262cd85d0818f2b4c33340338462031c064803283ff01bc1df40c98502044416c82810222108c14b822305c6126c0ff81cd0c9209344d9876f0efe1bc411580990192034a0ffc29f0f6207fc31e40c9805a18f2019c231018e088c3d9810b117a032448480330b8e209421189b30ee21dcc3b0864316da2cac41c48bd8c4222f41fb883c81930f8c1e78839107a009403789d68067042c4848423052e0324422803304ea0344412864913661dbc3bf877d121621245a58b4d0d5a125404b490b8c3a1a442c3858b108618dc0af84bf0a12140451c80cb87ee2a0a019c2970216242421b84470846032c41281cd0c9209344d9876f0efe1bc4114817d006621243198b4b116200b435681b50936122c29c86a4806703244228423086e2424065882513661dbc3bf877d049a192414b810b0c3a00cc34885650a7214ec2c58841108629ac31b815f0a120f2454180cd94721402065c10b03b219740c58a0d12162c7a064c2971212108c2b080cd1092191c30e8033047e09d406880cb0cce20943b781cd0efe1bc43be82290d2205f42c381b3026e050c48c40338c8e242421180c9104a073412689b30ede1dfc378877d045608a4348809902fa161c0da81b1006604dc48cc917000e019c02c86050c0215222e3c1d904ea19740c58234847322dc33140cd8d6e08e45a540c7818e16b43ca82810cc208c451385c705b20b6c066810d01fa1b14020863302b6083c3018917028606dc0d78a73037a103c35740c78f2a0a041188a270cc20e3411180c70502108c2e382d905b61b5c08680fd0f621f04020824d13661ae40ad877116e21dcc30e89190ec22d5c29986430f7e05cc28781450f79171e330838d0446031c14082ab054e18f4086802d05c61b142e3804f16ea1ec43e2824d004624625bac63d021a1ab22e3c3470b8e114c19f88d8818f0a0414f80c705b1289e1e483df16c628645b2806f144e0b6404a80210c792dce1a383510ba12dc611187c496df187c2898642941b09d40ec8a0c96db145c28e884310822c9e31b8b26941b28742fb8a89056228325b4c56d09d508c600a82310f1904ae096812b0c15) (ReplayFast.packedGroup 6 0x24bc56f4c13897212f40b34c118b1620ca607c5fb0751303614b80f505b1302e077807e97bb117c5ee4c098bbe1332264c0e101ca1322603c3a5074e0bdc602c383000d2bae1bd842b15d5250e4a1866698070034009817691d303dc4744c018a2a0c52368c6d107610856286862504292ffe2ec85df047308e43214bfd829a001a5fdc2e509991326264821097db2c841db46ef897a139c271857506011bb637786ed0e461e0c5f64b03877e0f0c581860901e215024e2c1411389244e107829712261a525f5cbeb09c124fe49f839297f30dfc1d14bf78bca13ba5fac4bf0c152fce1d4800d01252fc621c83a697df0bdc1d444d38bca134a5f6c3b30bc227da5f5c01306012fa62a985b492f7194c21c86828d9b25ec2af856f118e1b325f3c4ef0e8b1d1c3a287230f060ec42f08bb897cb0434171471f918a1c7a5f1c55f06812f862668bdf93320e4a2dcc42d06b20f7407c85b894f315a43408a790bfe1382590c7230e8d16e62438b210b712f764eb86a4924b07d44928ae897b723442794bd9897214125ebc609074d2f561a082ff0c7d2f4e0a481ee939714bc4e54bd187fe0ea25e7c80f0c9220825e6c23d046a09ac05847318e621dd25e5c257048e1fea569c05d08622b4c5d14bc783722f1a5e4c1e1014608da5e3c12903292f160a08af897870da419b405380a601fa0b2c63d041e08440b28a4c978307441094bbf8c7a0b825aec36716b92ef630b8af892ef184c17a84e70be225da380c27d0f990c5e2668701062d2eee2d086a6927728dc49d85b49773189c231868e976f199449d85b2975301742188ba917452ed613d82e2976713342f2839297631f2414087e0975f01d41c389ba87a30f445824adb86f6189c56d4bad8712075c3054bab8be613825d4c7750d120e6a5d3c7750d120e4a5d2c5870d1d2e8e324825111f52e862f284f2973f164c32b86a4973b149c5cdc6370982058c2804acb8c2a053c5654b9980ee01025cbc247049a1ff25cac29d0d211b0e361879c97271f6c14387f297230fb442545898b121a42503c2ab140d2e3e13e827b0f8d298e3088a62942318d45084b8d8a5a0c025c5c61511012e2622f8692970f18342b4867e970b0d042b78844970720242b48804970318845184b7f85161e2a5beca3b0fc12dee31187f896f31ad43d34b7783a207ca232c6b30d6221e205fc0bf07291036206846496eb2db442486b110892db635a86bf11192dae40686b50ff92da62bb860d0d0d10361be840d07292d960a681ee96c70a643494b5785322c625a6c4bd000d2d1639484849687162c312868e884b0df4212839488ef0bc423b4b4185e2148c2704b3d8132117c2104939927216d24f7c6510ac61a1a386c28b0d051b364f7868286bb0d74366870c8e0326243804b3b8c9a0a644fb4b278a72169a590c72f0ea92c7e1f0805d085a0e5202ac0550c152c6e32689f69633193456f4b1583a207c2587c28501b92bc6489868e95df0b9418849f78c4e27da56fc6250b161a42532c4b509e5295e07480f1084129461418a458ae21a12486c6510ca6243251dc57b0ace0d0251cc5531559273e0ea89ce94570c1c27f8605077928764978690941f071c2dc49f38c5e167427f49bd81ce014403f49b38bde18041d3418783b2061c09b8157026217e4109820f00d60ac402089af803e05c24a9c29f04d20b62483c81307da1eba47cc8f9120e1ed247cc3d907da1ee2479c3eb07ce1ed2472c3bf078218d418548cb83b20ad44de48af80420db402748998c2622623b1c0a70cbe1d8a450c351069a0eaa3dfc65f0ea608da3bfc017009d1db62fe89ae8ecb184c274475b83c20e0c03280a900b11d662f786010751141e2fa86090755140e28185f90a0d1d4e05680068e6f0ab4479400987f20022399c5250f7d09d613a877e8deb194c39b469983861a6236cc6f50db112de3b684b68e631d9439947238e621c8a382c7310e091d463a987508e071d4c38145eb8eb617aa399c7590bd512de39984b68d331a6429c85bd0b51023e13a8a2a8013002404747bf8c5e295a3bfc1d914391df61ea8b0e8ec70a7c5a147418a662c620f3c52503cd1cde1c08af08e4f0ffc52247258a1e28ea38ec1d9141d1c560ec89f28df700944a946f18a3a22ba374c52916351b7e15a88ca8c7f183c53245378c2e24da22ec1b911c90a8e5b188a083cb06f459040cb8f2a067439282a3167a088c0f283c907c60f7c1e7863f0c82032c5ac87a914321b5c3d887b50862018451c8639039a19244d98b710ede1dec3bf86fb0de21d043be86e9162a04cc29b829705c21b0c3e08aef00ee2cec0bd85310a561ef410a87be81970f8c1e4845d079e0f8c1e486df1322032c42646df87922d8c5a28b648a6f1924114822b16221a4429b809b0303060423287270dbd132e15586b905c1117610c8991102508562c588e083cb088c59e878b0862018456f87130ee6190c28581e50f6226cc3bd87750df61d943748715162a0e541cd813309960b943de845d16d21f020f2cb3d0ee62b7c0f282ab05c21ae43b141e5967a1c4c3b986430a162b7c39b86470cce1dbc3bd87750efe1bec3b2871d0efa1ba438a81e5073607ac1728133163e2da40f281eb0266190c28588f902e600940af8a5104292c7e3ba87650e2a0e6c321877b0df61ba40f281eb0996)) (q (ReplayFast.packedGroup 6 0x348632389f69a3f03a40204d1d90122b7c4034d1b8aa2135268cc68106a21a0a68bc5d70cc9345606b80db008a00da689c1d303e522fe1d888bf0c8534463018c809a1f174c1a485cc9a1b22dc4dc4d0b8a1e190a684c42b07be08e2683c55d0b261742682c42b0735340e2af86849a0324ac3214cff8ab20ba46584cfd832208ca5c6c4e909c60d2c5c64cfb8aba138a67cc015102915e629f857899e3043401480dc985b1a04616843d17c513961c384e497fb32cc107813103760b0209ec13d17f92c760ef84c1026e2c72188c70506212eae3028baa99c7007c046474587961d12240c62509011bbe30686ee947f18e451f44c98c6613222c2c42b0c8e199c63d876e8afb15f419e8584923718d448d49138c4e244a641c63319052b6e1e58ada999718ac6784c7b879631ea613c62b19c52bae30b83a6928309744a04a8d87962baa377c0030ddd2496309892494cf299c5464a3f87f228fa57ec25115f91cce1278c2689930af4264465f8d6a1cca056c65f015929263098a48996f17f46654ad78a222b5a64dc5311935324e2988c9298d718a46354c818d723202651c63319452ade25c8ab6939718344e54b4189722d0223bc56b08ed2e061e78b80956718e45594c338c7232da5d8c56918652e3e5c78bb093df18344f74a518d7e29424f9c4bf13e533de2fb85f90376070c2a44cf588022f0a679c40f08f933c61e6889b86f612d428882e909a2226c39a4cef8bda17e447b48ff80c210b447f81ea99db051c0fa4ceb987201fa674c2f507510e8e5fd83a299cf2144578886a990f0d141ba4bcd896a144426740e7847a039c5e647bf854208ec0918194815b02b40f0800500020cfc3df8c870475339628a8ce394ee23445fb83b499c317e42f684e299bf088c3c74cdd82be18dc5ec45778aee06da66dc2e9072d336614f81d9041d335e0a18a04992f18e462f496f8c6e25ba190c3c706420f024b7c15f0a56325c4b74a678a62299a64bc6070bf2057c2958c9699ab235c3314cd385aa19fa668c53109c1292617a853114912f9616d8be50c7931e63218c790ebd2f662928bd8999f158c3404ccd852e2c6a46fc4b30bca237c2734ccb8c12080c1e34cc98dba056c664800b02e51d362a98cc10e9a2852664c03d004e1b72663c63d0a820102158c1d902b60ac41074cc5850a11443424cc38c120ef2660c1350aa631f200bc01702f532fe111821d0ff12bc628a858b15e132f602e8aa89977279458c4cb9898205642804c7198e21e02567c005159d32de1c38075078d32d62888a649967084c076820e8bd70ed439185ea994b1c8c39e46e58aa604d43728c7c87d30fa41ac8ca4996319a43ba868912ba2eca657c7d505021fb2656c383115a18240fa4941885e03e44a04c018e0a3002655c3a9074e0b9421184cd19531cec3354ca787520e9c1a58302994b03dc2178941890e25043354ca382b60aec1074ca18c56177c2f084f316420ed264fc173001605e2567c1db159d2a560ed8a94993b18141d54ba197420ed2041c3d70105326e00e82f906611b8e0af8212818f1b8c0634c998aae28da62fc05118bd325e1078c9582f2008c31e4c8983b20a7c107815b1911246e1838a2712360ef22dbc54b0b6d324e00e85af829605ea241c3cb0856118c32387750e5a1e0c33184830b5e2ee2041c627010531de29b88ac930707544c1408388c6020a56ec29d16351c7e13881f28e33017421887190729020e1bd8c7701061c7c56e4c9184b626e263bc3d70856121463b8728991f0d341824c8d907a071c3f64c8b84fa2dda644c26b04620b62371c5e90dc51d1631387448dc71b8c0f5471f8e3e28c2643c1bb0329321614f82da99070aac10782e102b608c2640c2ad0b361a9a63fc55118fb12d428684ce98f7189c63cc46318ef29dc5184c7580e2001a36dc1dd0c7a1b6a632c28703dd1b6e6328040810b1b6c0424c738a7216aa638c8d7137131be2c5876f18db2344633474588c6162c3a28c6698d7073c14e81fc98d308fc51b4c67896a14342784c6580e20842631c02502f53186011817a98bf039c03d4c5d8a020c842844c5b87fe0e925f9cbf3000d12063bb87510ede24bc286858b142a12043474c5983b6058c1094c57831a04c262ac9e51621287632386250b1628dc49d876f05962872629c00d06091b8e37386e311b61dd43b84c5188620f42627c06100b61eda626c647189710bc4a14be78c8e2bea559c1dd15652656441885910ce2aac406493f927e120a106c99504192bc631383d308c62f9c2ef85e515e1312635f85d28e1b18443864ab986aa2ae24c0c615027e260256ccad90cc5311e35c8c22988b18041d54c4380ce255a49ec06f0c720fcc49e4c41822618f2570cae1137130ee3178c3a82cb18dc0b24bdb97b61d7a61fc98b099d30f62a987e49877168c15686a69873025c0708092986f00640034971842618244b84c35804a0cd2619c521186125d61748974986312e4617c60d09c130b6228856f0d0d08c608682309857164425f85008d9b183c3664c298bc20eca613c23f04c22f4c3fd4a798c1a29e2612c10905c5308e15582da981330243324c218ebe234453b8ba10761307e3f28559105d307653b83b6983711b41de83bf0c020e1c03c80ed0d513066349894f090924e649c8690982f2b7c2c58938982b) (ReplayFast.packedGroup 6 0x57c31b83c900de0fcc1fc8ab3042628cc41d8839000e299c00c8d991082142c2948643108a05c43b081330286262451c87e697b320e4184851d17b22102691c83d107e0f2441c84030a3e349c3218cf1908e348c3af4c598f3a057c31b83c904422034678880308c63164678815f08060094295817899e3057c31b83c900de0fcc1fc821310021ffc5338d99100a142c29482e90c8620243b48359062131661ff87ff06122f64402851d0c861d7c614ca77125e30a461b4c3b94ee2e0261bc46302be18dc4fb868f052e161c107860701992fd661b808c97e71d7c53b8be396721e6a5e5c7d516761f32518c34b14612c764388b3b1069293e3f68b3b0fc928fe3af892f167528ce31b8c5893d327a43fd82430fc10e3e1748989118a0e3c55342579796095c4054a31976215a41808013156d287e4e381f50a56185c20149f38c222be24cfc46316362444518497188c62cec3c0878511ae1c8c51888650fd6324442f48ff82be18dc29485050c0e084c04588a8903302243ddc107131d1d8e1c3807500b228cc619473f8c2e07d40a38ca68e7b057c0e884c102722ff22e3c65117e909d60058013066102e602b8d331019015e02b861f0f41015e2e380571aea186c0af8d8308da36ec03783f712e1015e31180570f21028e051805880af02e402b8d750446175c30d815f0ec60aac106820f00de364c4b786070c061eec3e187bd0f6a2fcc4cf82750f8215441ac8bb70b0e36d22eec8a9108902ee11182210f6502e602b8d750c42088c2eb861b0f7221c40af80b9055633646dc8a95041e363c033806b1b52181c3018a67000e044c502865f019a3604435800f0a16161c2a886ad06ae2eda05cc621044220f202bc623147e186c6ba8b4f04461ebc4f988131032293c40f83590a3e0f9c32786610bb2175c2ee822110221ad461d88eb143e0a5c15289e3101e007c171823f05060a143f187cb00ae206c2a98135099e1cd439f873d11e22414397822b03d602ec05c848680af188c11187af0c3635d45a789f310260f9c2ed85dd0a4a015c0bd8815026623fa50fca6f143e1aa2527c5970a521ac46878daf17c617324f9c3f9060e00942958a2113e60cd41a2834108e6293a51fcd750c9e36ec3b186b5055630ec47582e08ec736ec6ba85d90c36360c037876302be2acc10986070bea18240ed8a3f14ce2c745f98221107620fc003883910820f7c00c82e9169622a466b88450fce0d642a9831697e7142c6b88d86963b01bc1f98bf294cf17d4303815f14ce245a3b1cdbb1b0601bc6dc45c78c461e4213ac2ab058a08fc126826304c21ec43d487ab0cb61d8c58e85c717921c741a0800704ea08c40658cf10f6d36f61418966914b08fc30689670d021a0c2b187e3114a097c3e54db78c2636da6ddc2230f1136e60af820c9b6f0bfc1d44db58a120eec3574bc98cb62f226d9c3a91b6300346534daf8cb211cc3524dad81e20afa4e6c60d028a27324fcc3f313f136ae17884e680db024404b806d166910ee21d8a5e9b53057c6d080410c0e369e2d180cc9b4b113c1d24da380822d2c2a04da196962a224e8c15713a1367e6cf83cb07ba21326cfc85b07a6212a6cdc0211b35367601080409b37041c04b4b018bb60ba41ee8392903b2c043128629103936660af865f0425299e2928a669b2f00640494d95974e27f24edc9db0f65222644486250c4e21b26c9c15f15662a1a5c8c3e5172136361f68796819b0334284425783c636345cb8257104936366c688469b17362c6c8c25504821f32611c6b51845363e438824d1055363612088349b17209412587ce97cb0a145f24d898c3e18844364d7f8462037232fc15f193e245a02bc37f0a4a12e43098a5d1b12208435a864f13d6197c6bf860b068211cc37a89d500ad36260af82ab122e083a02bc6a901d2015a18dc3a706360eaa6c3cd8710fe147442a4d878a3e1464428463f8c7e25426c2c3870c1533c62268cf09b0718843cd405780ae02ba6c0c621169e21bc4cfc6b90b2e267a6bfc613089615d44e14d7d8c7e0d024f5c6b513d535ee1b6889e93eb07644fa4d7985ee0e925c2c8450abe2e126bbc2ef068135d630e87a6928b2b0c4a24889911218ac4394d7380ae10826b8c5970a0135be3168d6e9837206440e8c1b1adf18ac40b4afb8bae2bea6b3c37f1acd27664ec884704c21f9a5afcb5f06812a1e2928a869adb23242664d6b809605e220cc4190c1535a616b82109acf0fc444c4d6585f2001a6b1c2f5074935860ec82128ddb118c3764d5f8516354a550c63903b22a826aec14703dd356e2a885191a1135661f989249277071c2ab893a9aaf155c3324d558c2e07da3dfc7bf046d325e1078c97041902fe08482d8817b02f405f4d538c222dda6a8c5e11685353e1bc83b29a9b0ba42a883931447288c33142cf859e0b1c60c4d4b8292272a6a4c61703e5351e0e881f49a8b18e45504af984e607ca0a7c615029e2be26a1c14103dd35061f989029917185c6454c0d88c627dc6068484983718c460d4d3f896a26d456b4d3d8a5e05240b94d3b8c22260a673c87d19ce21d269cccb30562010269bc015107534d610c881e9a67189c4014d3191a20852697c65d0cb616a2256c4ad0f3934b6405821910412c760ac8b1c9a57262c4d04d2993161c92693c6551a4b183c4a24d23925e)))) (q (q (q (ReplayFast.packedGroup 6 0x30a6110880497db0f2c49843d3996a0f4c5f64c198b1631b2608c7d90fb62bc43e84bcb86da0cd25d0caf110b52c0e0378b02971307444b0417d82fa04c25b1c26f0fe92c7605b887104ba2c724b8c63900de2c0c4b0809312e20c2a5abcd270c852cee17a852d06592c764388a4f97ce1f52504c61104e607c24b8c01b122d258631c806f01260244024898e929f183c227828d13661a1a499c6550c1e182a487c61319d120b61ab84868f0b12d428784f28ec7183427346d98d9e199a031c0630f4d1b4e4688ba0848b223466087f68483091412087c88d2b339c43f446180321a5c0a1815b02e10b9e3268690840f190c3af88d11969018e3ce86d31b8207440318843040e01bc033808b107a118c6c182cf1075081e03186d310863704230883d0db20ffc41d837b004a118c1e4808d01ea081c6c087ce840f009404683c9020e0b9c07d89dd040e0a5c34a46d983a20f2441c84030a2e185c32181f50ebe05244688cb510811186369884303a20f2431c83f307f2084441d830b10720a5c3b185170f9e190c216875f0ec224bc4628b8907260ba4395884080c73704369806300de019c0e883c908c20ffc34987bb08c61b6445687d303ea07bc07c8955047e313236cc46303a22e0453b890f0e521d7c3c189310c861f645e5850f0db22be43c247bb90da216c45687d503ea07bc21686110c2a08fc438886b0c8e199c38fc50f0d9d1a4e0e88d5f0a9e1a4c45681f503de1854138828712e220a2349c463170229dc487875f0f06190c59d86d9110e20d42878b8b0e3d153e43688ad03ea07bc30a8271050e21ac5278d0a88c3074420182cf8c2e3162047c72f0ed1018e6e086d307921a4c03183ff004a0b3c430886d08c6023c321850b08c220c41038b3b129e1f62230c86105ce2be43ec8d93110d0b3e01283ff0da61a4c18681d107920b3c231885b0a9e20b414c8c11040e1f5407c842d08c20a64326875f0ed224bc3978b570d22121c437858706ae05ec2e78331028e0524647454f87fe216c01281d107920b9c3ea842d15f221c4323825d0cce1dd449584618c86143c395886a859f00941ff81d10792023c321850b0a1e153c1038461059e074430889330f76282442f47bb8f76253e4a78930926718440e88a090fad1eee59d8a09105d1186230882b16c61ca2103c1d1020e023407d87bb13ba081c0bc454f83a20f24173854f15f20b3e16788650fa6191c61442cf8f0a191c21582cf0b091e16440872b82921c2e30a81f48db32c4416385848a9f216c3ea846110d610b439589ab0292185446b87ed03e2096413989fd10e1023e1e4875f0ed224bc397808f0a9e11845e58b3b126220a22a7cd5f020e023458e80fb16220a5c4ee408f8ed21cbc3b088d707920b9c2308af90a9e21943e9808f17cd153e3b4872f0ebe24bc4988d330fb9118642d89310fa90b9e0e8871f011a17b43dd40639b821a4c0e881e30da60f240408403071a185c0f981f5047e04cc09c8141028e05243c28933183225842308463109a1fb4003886b0faa0e0c4af80f90132190c3b587610daa26244d08bcd05ca0b9c2a783ab0e16108c36c80630181306643687f110fa190c3af8761125e235c59d8c91106209cc44349618da637040f186930806185c0e881f502921e141e48643079237043498dae926707446af871f149e190a3c2c78510a6147443e47858a2e143c4b0469383a21b4c31c83f307f2084418587630d26117c1e38c330be63162349c2970f320f2434987d901f210b460c86470c9a221c57c88308d270f2434987850f061cbc49586430a2e24ca349c6930c9a370c57c87929b872c443d2476383a21d8a6c1c83d07920e345c0840314ee1d7c321850b0a1e360c4204c219842190a6e0cdb50f291a5e00c81070d2e0232691c5171a46190a6dfc517059136d6110878e9b5f1d7c53b83b70f35041e00f8107011936a6110880096c724bc5b14d9384ba16126c7c6430a16143c11088051b07274464980069b0310b436884849823142c321875f125e14cc34a8463105a2d5c43749dd93ba083234ac50b0a66190c3af892f0d261a543268c1097130de42f08b89078d35d611087fe9ae308843e44b638c9a2d8a40cc2210ff51d8e0378639042620643b1815717e902f605e848497bf12d41748bdf09a10b266808782811f074411f8d49047e1d7c4978b3b0ed21cbc231886510520b2412e825b08461f4c3f5808f16ed2be630881d115f134ce2c2842b05932c4416484849a4f30ec3af4d23983a1d7a678c2211005287e12a87c68da718dc369815f1782019c456863702be2f04045806f03a2287a62cc8ad03e930de3238463185303e412e8c4a960b08fc0f74a4f8ebe1d8449788d7163a293c648886b14672cec41747238f0a1c8c1db46d38c6e0f240af8c590ffa212441f8a330f9e1b4c41e8aa70e221d7c3218bd907fe20ec572c42d00c22c12553c83d08c630a2369c15f0c6e0f2403783f307f2084c41d883914ce10b40308841154e14743694a3398b220fc424815f0c6e0f24519883d19e220943268c370f0a1e0c391892b0c862f641ff8ae5107533c662c883f109228cc41e846302be18dc1e481d91ac2083c033808b052e22a4364884519e20ffc295883b02e62e045428a7710821d7c5854cf1907a20fc1e48bd91a46190c13c8cf09467) (ReplayFast.packedGroup 6 0xa6451682070e2a0a5c4568067041a05a40ad8cc28e2b1ec40f087c2840f09bc14c871503de0a5c0e88299145a081c6a88834840f07441398aa110e20f3c0fa85ed0c2a08441078bc31102057c2008c79110e081c42b44f5879a2ce459084f48e2b1ec450487c284df0a6c3c88789052e09bc63688ad03de09be3c4826f058e0a6414b8a2d058a30b46568637029204cc38a8271105e20c4665c9b90ab21cec39247158cc206741488139028e001c033820d0e2a05a4661c8f5011932b60e88211041e019c09088aa985b0a5c0e8878904de0a645168c2d03ea17b430a8211041e2f0c417815f080231e42ac88311a7e209a616c29703a21e241378a2d04e230b40fa85ed0c2a08441078bc30fae057c2008c790ab21f6469f87d0985b0a5c0e887890c8e0b1c51684310cce1dbc53b81f50bda08440378c2d17c531e6285808b02f530b61e48bc39512007c08a809696c70dec1e78394957f2a5400347e38c6e2afa3a2c557143909be14c829704de1d143f18c79112a20d414487e4912b09cc5b147e385361f1e39e81e110411d1614d87af0f5630843e1426f85360a646168cad0e8a1cf413787e28e8b0a643c981d10c8e0b1c14b8a2d04de09c43e384310cce1dd4344892b15421fb41bd83cf0726190c172850b198607d4456814900ce1fbc3a28db9112a10040128bc29987142c17281d10bda18541078a890fde1d140af801f19ea2252656c7b104de1eaa616c29b052e30b463c8d430fc531e60f788ad18db074403389370bda0842616cd430f55304611287c29413074c5044bf180220c02516c68b058a3042488c91114592dce1c3807507812366112878889a7134c33141b5836a0d4c5b981bd11b111462288bf0984307444e24c11844a018c3c44bf18aea1a1a427c65504f2213a518cb8714622ec20c5c567031606c250cc3eb14321eda5f6c60703e92f664c1897c8bd712d42f54b8983ae07d25abc60f07022fc2581c617141f08fc5074aa78c2e32b2522c617141f07bc29b8983115527ce16783830e7d274660887d48e7f07d40a4873e933f207c40b8af11025134e3ba895d0d12134c1c9497d926e001a4b8c553127124fe28d855306b2283a031c0630f29244e28788e08def260c49b8d5d000d018e10d806285a3071c55a86f705a1221645681ee90f318440f94877870e01a4049802511c921d634a81ee90d3118c1ea848490c3004c003485d8fea091c3f248538872297a17cc2f909d513c62c584f0851b0a34522484f985a1a0a199c97d00260cca421c5fd1985018e0318790907f004418141e183a627ca051c1e101451eee38b85df1ad91d163f782e90fd11cf614d8299101d1c0e1748d2a8da30ba44d040a3870e028a34acca700260ea2349c13716cd17766658882811f2ce443940638f4e018c6e0808f054707443498c4d059d023e047883f1b82018c41d83df054618dc5c4815f154e20f43af846306f6190c4898bd91082009458585dc8547023c41f883b07be018c42182a3004a20e41858c21107a18e458142a39b8207440318c4d054617b462c42a380c637040478843107e20ec1ef8971061a20f42318d2310721a5467388530e8a2112047cdc103a2018c0478019003e1a4c151863702be2f0469c80670e7a001a349c0250032185c0fa81390292301465342a3811e007c6e081d100c60a8c2f685fb0d26019c02c809103e6037c062811e8d2717b42a743d3827207d2151c08f003e37040e880630546019c4c780908547018c047802506162c0c6e083d30d2621dc42e884f10ea0a8c28782e90c860c4c38187668d27009400f80190f76118c6cf869310c2348c42546939b3e074454482970d26001c0ab8d39133e20c2349c37b08c6367c3688d2317da1a4c3e847bb804a367c0e886930f750f4e00c81d1029218541e981f0811f37040e88063189a0b3c047815f189a120e4568170811f018c6e08c4d03a2023c2f68ced000e22b44d1408f811e018c6e08971061a339c34a848310ea21e443b85130b160a8c3218c6d0ebd120e1868c4d0f36118c1ea886913a221844428483161521a6231885310d2218c5b78c190ebd21a6231889716ad214e43f88970b162dbc3af84f191a224bc27885df16851a56673853312fa051c0bd408f80c6370434a808e89071da4495872f09062fb469946958bda31342a7c1d118b1023e18580631606023c43b885d109e21a4151851715c5023e031830b160637046cf808f163a1a542a7846318f22184429888506f60ba41ac893f085a10ac699c7d91abe221a63ccc2110961d1442a454f90da143c25a854e963b074439543d3800e055c54a84bd17fa08b4098408f989a023c456817a811f367c285808f10da31e4430408f8a5e142c6cf8d33096a153c2318b1d07a61f44425808f17d92c766cf8c4d0d25153e6cf81d110b6213417486430ec2262446b84d10266153c3ea8b1d1aa318440fa454f83a2357c626854e9a67367c4358c2110a10ece6a883b298770f545728c3b0e212bd63078af4950b1214047c08f0c85271e2928a85138d244e0af863714ce24a42c389129a4f0094685c2f50a620cca4e8c87d0a620ccc4e88d649843145c6104bcb8a662f2a674c4b50a1e0f7c493c4f3124e190a610c4631841339e012853113a20cd419982f9000e245c0338095009a263a626c0670125)) (q (ReplayFast.packedGroup 6 0x2a522a2c545178d33962b486809417008c027465d82aa04c211dc65d0475217642e825b14152fc61a78bf097d72fac271428d851a1e32671c3cf07c62132637c2f118dd32b62998cac998714741ec8642996b02a43cc4807900e0c1c4014cb38a66174a656c025135532660e88d44923b0f5c48e49338c7224ca648c60515d532363238ac8847714fc11d4c79878e247c2104c6f8ad613aa636c04301a9319609a8ae098b30e0c6534c5783a609c46a44ae18ab22b82626c4bb19f530b641f8303069a06ca60dc53112ed306629989de982f20fc06a4c15804a00646534bfd8c2e113c14583a70c1207ca436c62510d92fa628b850f10a12f7e5328880910b1d7c4688a648dc721c403787c28a8f18dc371412f8a8e04bc26240a380ea028a054c61d015121e643c81d711092f2e2a585530d0e2f0e306861110092e4e0f087f8912b149444a4a7f82be18dc2ff860314fe03321c7c3dd071d2dce2888bde84af096c12b49f38c2e27ca516c3d914592d2631b8d98945718dc5154a218c562882572c3cb15c92cae3198da0943314ac50c49718c9e25c2590c34706921a122f5c62b0bd52bee0ed8bfc8e7f185c39f481d9836207257cc60f074d095e12e825689e3189427843b78c560eda516c62b1b7d28ae2928d989443144469f4a1d8c5633923a6c50d0e9928661fc8a208e77077439d418b84ee062a137c62b04dd27d61ff8bee93d7008c5e549cd8c5632d21cfc613073d271612e8afa928b183c4a249718c1e27aa4b1c11319c524ee31c8b72927311fc50c48fb8c6627d247ac27f1a7523be13d8d42907f0d3c41f489589722732228c60d08a112960a0878c84af0b1412382570f9a129442e48878c7229fa43ec53b098921b62a88c6f146d20c638283129033096c49d40a9844a02a23f8c9c906091f662e985d50abe16aa3e3c5330e56056c0b9473b80e2027402c472b8a66318402046f982ae05ca363c635145502a6054868d84361e421d8c21b10250b3610d88168597086c41042c1838e2fa2054c0a91b690a666cb891681531e240548a2d0d160e3416281d105320b2c1d887a10c6e057c10782131966019c2db80cd0b0e070c47a82c10082007c45489c70b5234bc19f838b08fa182c30886c70d1a215c428884d10aa361c3238551079e24e41668a6a8d1b10045a444d18df21daa165c1d10e560c3c0e88a2d0d160e3416283b106120b2c3d0863702be083c1098cb300ce16dc06685050b0e070c285852905820b1c2d48d2f0ebe1d8419f892f13120e2c348860b0bbe1844440888b05d2134426681330aa622540f742cb861e28b41d8830903a2191c165863702be084c03385b7019a14142c3850b0d2200cc16345b78be23162165c64707c621f443682e90a3a0dec16382cb0ec21f6446b8c91094a1fc2165c431174e0b2a14cc1d10f1202a414c85b70e561a3238acadf00662dba346ca2d09da07441d8830d0e2a193439d861119da206420080250d1a225c3e38af910552066308882704e62f6239dc4ed07620c34440887110ae143c1e78401004a190c346875f1832222a38ac4ed03a228b4162830d0e7627143cb8401004a1a3444b87150f8f0f3c3a2cbf30c851c56276886b0e2a1fb42c58c8d12e11cee276830d110221c442b850f079e100401286430d1a1d7c60a888a8b6f1e245168517058e0f8c3af8a7717c60ec60e883f712c10a660e8878901520a641d8872b0c8e13b40e88a2d0b6e0b2c3a28401004a31343e3873b0d191f1e43f88ad19222e4c0f7474590a21f4464884a50fd116de27681d10ede1dd4497892b1622117c2db86430a16143c44b885106d2100401283350e77258418645b783a20f241e785b7004a258438ac30d10de1a3629989628b6f0c2c0ff884c876313b4187830b0f1202a45168517058e0f8c3af8a77125e2c4422f8be307ee07fa14cc64703a22b7c3c088d705960ec414c872b0b6d0a662868551053116de3eb87ef094b050463243b184b63262165c25d11f50b1e1f186428533191c50e82cd182d09be1bd83cd0761081e09981ee81530a6c10381870152081c13782210532206414b81d915420b1c1078637061a083403385f70bda33c41658a2d100e202c1e782950ffe10040128d8f012e1d7c3b0876714ee26243a88b810d1a1c54099873b06ae129424e83690cfe16dc404473b866a0cbc29882e51342201238ac02502e113d63218c270ebd0b1e14b829910322a846788a2d02be056c1638221100e1ffc1e78294858f23d459542959a46145c34688ef0c8502a6103829b0152061e11087f88153198414c820710320b1c14b8a2d071a0b1438a81d9154202a409984f5041e08342fb863700ce0c343a28007030e04ec091873b046a100401282950216025a3a2c1330016050c0a5873b08020ccc28585330e891cee11088070fc21ffc40289b90ab21cec5e644f58152081c38a829910320a5c5508cf1145a057c0ad816911ea13d2054c2070e2a0a6440c8297154233c451687c702ae057c0ad88f50152001c00c84f5812e0f24200822109e91f1e40c81d9041e08342fc806700d605c400c801f000e315c02047458442201c3f08745101113d640387ff1a46145c34684f4815307640338211011a17ec00f805901520102390cbc7067e19743904715840e09be11087ac840f0a6c13787c704de) (ReplayFast.packedGroup 6 0x1732713c0791c4b03b407082de846f266c11b4e238c9a1c52620c2e318820b6a667c26d1bd90e661cc87e2994b0aac68845b58c1a333a0d1c1a3033e16d246fc06b0419179e2f38761118a1dac48281eb0266237a5cdc15f1b7121ee12581ea82c7058c5cd887b041d1b4e3158b39194a2b5a32eca770da5077e0ef818d0cb915f60ce857c9c3305642814df787e20ef26e8c2731ba130c6299836d186137862c58a1c9b4f09fc171451b8b360ab435543dd8856146c174855107ba17842f28de089db13b470c4c7389da31ca39bc4ed0e6d04be276812e8f43369c3d0412182421e8254fca9f0f4136e66fb87a08fc71f8c3d04b2789da2c9a190c4ed0641259e4b387a096c32d843d04a5394a61e823ecc4ed0fb11b1e36387a0997332e43d04a7f94fe1e8243ec4ed10f9151e2a387a099bb33743d04895912a1e82518ca310f41274627689d091ff23fc3d049c7938e1e822e3c5c70f4136262768d88925324a43d04a6794ce1e8240ec4ed1039197e32f87a0954b13b4552488989da22226a6cdb90f41286650c87a096932d243d048a7914e1e82515ca2b0f41033606687a0950f2a1c3d0496f92de1e82508ca110f4134762768d1c9237246c3d04c5d98ba1e82513ca270f4130ae61587a0956f2adc3d04bb197621e820b2c1650f412ebe5d787a096832d043d04b9d973a1e825cdcb9b0f411ba637487a083cf079c3d04a47948e1e820fcc1f90f4126ee4dd87a082bb05743d044fd89fa1e820acc1590f41058e0b187a0860f0c1c3d045998b321e822d1c5a30f4116762ce87a08b2316443d0459f8b3e1e82260c4c10f41057e0af87a08c5f18bc3d046358c6a1e82294c5290f41149629287a08a5714ac3d046378c6e1e82291c5230f41149e29387a088bb13b422e45a789da169a0b3c4ed02cd142628487a08a07140c3d045018a021e82282c5050f4113fe27f87a08b4b13b42d2489789da225a2cbc5970f4113ee27d87a089f313e43d044c589da131225fc4bf0f4112e625c87a0861b13b418645ab89da16aa29ac4ed0a690c2e276830a915322a43d045218a421e8231dc4ed0c750f7617483dd085635343ddc7bb0725388645c875e918318444604e1f8aba172a213c52f0ba90df6213837c9c3b142c1728303099a14ac25a87a09c3719244164e19838616aa597c02500de2cbc4cb88ea8e3b0a0c32a89530e3a23aa1d0c3a1012d08d614f81d90469385e084802515b30fe404b41e980ae190c3b088d713122314215855115b2133c0f4866a95b310ac2a88ad8934704ec4d1408991d602244cb4d2787fe349a5b4c28316d12cbe1fc8b2e9c03077c14f8e0114e9385637581fc984b0a146124c7386da00f429985d318e62a62709c1a9001e054a688c6b9099618cc53788eb1a222caa642c26d190916be00c85ae9abf055c6af4e1186fe0fcc1d349158c1e24526abc6b1138528a60eb895e929319344a4482d849e355a39bc7370d72040453782e1008203d44168a2892eb25d451c413d8a6e04f40f74e0f83a62aea706c42d13592476344891c9c1710c45b14e09914222c2703c99711d60232604c25b0ab23022702c697000d380e03381dd020e2caa480c22b12021992700c157192d2f564f78bd49bff190c188c3110ed137f62b682929bf7075409c8d549bf322dc335444d889a0bbc62d44cf97fe133a6fbc0250a5605da54fc4b9153d2ca601283f316510be629882f89583106c560401180220d3c1824df580ae073432688b89be7052c00b47e38a52197c3f14df1870e01a41e14def885e1c3a49ac2ab1269252e2f6894a9bdb0b8c16d81131335377e08982e298e331c46904bcd994e0ea40008dde91a727344698bcc971b000c09f8b8c9837075c39f4af78bda2bda5ddc6571775261e60d853114ba261a6f5c0570c42200a090c121019937a6261853f0261379e5ab83408767189c53b892f07652e563268b949bcb1a9c0ddc1bb0a91378e21886630ef2017446d839a94f314b453c491d8e5a24724cec99d03d509c613887ce9bc32b343314ddf801a33aa6eec37f19551c3e2ab82650cd51bf637e870e8ee3231446b87709bb70db42e94a618c1a0f241f18a610f6d327647180068ecb32743b24dd98a32346a6ebc22d0376064a6eaccc11a621cd24a2cb751289374e19d833f0afd374632a86829b9f333441e4dcd86760cfc2c1499980ca02324bac99912e9372e21786d89b93000403f89629a5707446954b158c2e31dc58a4a7b8ab229ea675cceb0125369e0ae8da69b8f041c020485d90ba211c3f3824f1049371632188b7183d370e0e88cec983f199c3358649183d36fe070807a9b5f1cec0034da1934220ba6ccc6590841364e0a4852f02f50f161e28b6e9b1f0454475806289e7188428b84f29b0707441074d81844a211c02e83ad0fb935b62b585d4832b0654465443b875210ec1d348e383ba238a6b2c16b1565357e09d81729787156409a8bcc943f30843f2425384a6287c3f0425384b2094c3e44b8b97862e2c4054c5180ba314254cc36d1531354661980ae86430f1c190830a9a7704d455641cb839607344074d3981c60afa618c023066127262b5852d0b95259e4e4857518610e56144896686fb0df41ca4d3383a234be3f187a09a5701d4509494d8836253232dc65b0f4d33ee138878a99eb185447b4ce78c66))) (q (q (ReplayFast.packedGroup 6 0x1ed45a3ce411575036e1428cc501b603745488d68957717dc3018e3295471f2c03088149193239c20f8ac3119202a46d448c98bfe272c20f8ac30c3a194c32886550c8a17dc3068341107621142ba84e91546138c54f82fd1072142c46483e3058e1c543af82971bc22a5464e883c94cb200449ac2191029239e301860d03e9232641d8839104a211440888ab87c61dc614e87148e8b02a43ca441f8ca2231c20f4737852e1c5220fc6510ca6297c300860d0755106611187b4882f105c20c441d883a107c305471398c2239c0bd43ad8e6e0eb2264c2510db10eb61d684c90e250eb63c882ab09920eb239bc2ab0f210eb61d68791075e0f7c30f81d11576225c3a244c9875a0dec21583df047e09ec13e82670e6e1dc45b783c50ec2192426487e48ee3187c40f87db106607443198d8302ae2b4c32487c10db22cac49a850b0a1e3a0a39bc26704fa09ec11f83ad06f60ebc1ef86b90e6e0b846c980f500921dc40e88633140e328c68886db1b7d1dc6133823f0cc22f3c3b8473788560f7c30f8c1f1b8a1dd43bc850b0a1e1a2439787d7163e1cdc3de47719a7a1854215894308be0d0c28d81668e271ae416d44c991ae26242158def0aae386c335823f03de2f4c0998147027231fc00387d7179220ba1d6c79101872c7406141a587be10ac38986428187030c45586331b06055c30f83df034a1ad4321875f0ec2234426483ad14ca21fa1d6c42b11ae26241d6886b0aa231fc38bc66b0da304cc58243ad8856235c0e883df1a8a34ac36887bd000e051c1d68b050ee10eb602e83ad0fad1b4621588ad0aa22c1433544c99156187c5ef41a583a2328c1ef8e67168e0b8416d8c8308be03d411f827f04ce37143ee842d1509030e45581d11946281c30f86b9188e132c7338c83047e09fc13380f5099201040248d931b4634ac6e286e3115a22043fa87dd1b021cac2168857197a1c6c38b86d51192030c56b81a50da137161ef842b1b89368e1ef87d510e210c46e248ab83a2328c28585170a26143c455884d10d621bc0a486b90996132439548ab8c66360c0ab81d11946368c6958e8309960124455817a9d0721fc6f980069d030dac08c84ae9cff0c1c1fa832c9cfb0da41964e7b82922e2273cc117012139de1b789e29bef0c1c6fb4e75895601342534e73888a1a1257cc441094e16fc57c85fb0d4939c61b485d49cdf11b43524a43948637c622086829a4701042cc85d298cb100408b84b0852b189414a49018c4a348a40ec6491201032e16280ca8ddb0984632462d8c5a2072313c6270dd92c3e0848b0e9a77154c69d4d8f8a662c226bcc3f91be12e563148b94929318a44a449c986be272212bc66104ad290e1fd8a428a371ae428d479d807a363a362c3ff1af1018e35f806288ff11fc362440388fe100a205c47f0815101623f8404823b11fc08e411f88fe047a22cc47f08b1115623f845488a711fc229440988fe1022364c47f0d911b2e23f86ca86e711fc1b9437788fe0dda1b8c47f06e111ee23f847a88f311fc23c445788fe115a257c4af0f3912a6254879c895712ac3ce44a7894e1e72258c4b10f39045608a879c823304643ce40ff81fe1e72081c1030f390416082879c88cf119c3ce4437886e1e7221ac4350f39127e24f879c886710cc3ce449989321e7208bc1170f391246248879c87df0fbc3ce43f787ee1e721fac3f50f391006200879c8937126c3ce449d893a1e7224ac4950f39128e251879c86cb0d943ce436f86de1e72249c4930f391286250879c86d70dac3ce436986d21e72247c48f0f39122e245879c88df11bc3ce447188e21e72235c46b0f3911a6234879c88db11b43ce448d891a1e721b1c3630f3910fe21f879c888f111c3ce4445888a1e7235bc6b70f39110e221879c8217042c3ce410f821e1e72224c4490f391226244879c892f125c3ce43fd87fa1e72220c4410f391af635e879c8d671acc3ce46bb8d761e72088c1110f391b06360879c87f70fec3ce4a558b222952031c6b10d7a018a6f6c26d0d7e37b2736c635060e1412031c05700c602ea735c3eb0f1139a61348dec92f30bd41ff8978981f17b46074a9b91d6056c54d899687330e644544e6784f60b6a58ac27b162939960e081669cc714cc6314e61952606ca37ec63719b10f4e09c815906b714a40b9434383aa0f4a176c34305da1bf41ad45d78bae177c61fcc3f0c8520b6324882d116e242a72fc531151d39760898b169cb70b6c08989e29cb3099c6f64e5787e627ca48dc52b12351c86390823495db07444cb896311d618f4576808c9cab098428784b518c934362958025114d32866868cc28a2b14546504e5382be1d0431e87e29ca304241704c8186960d1c19b4977990201021cfc61305ea25dc1cf83aa9c9f12e43054e4d849a22ea511c43114463142725c43119fd37c61838df0956f15a455b4e498b2e1a92268c1c709a2190a723c5290a0526ee1f889ba8343068426a4e458ca212fc2c885489c870594720c1130d5938fe43084f69c7b14a435f8e3b8abe38e62c885cc9c6f0b6433b82e09c6b18242fd839d1c62025c00f8e338c7a2a22718c5fb0c1223ac08982a71511261e1ff89869c5f2a54153863d13be23ac021804b0d5938b647580949c57130431b81db0c152ca6594830b127938a613c891488cb16b423285970a52) (ReplayFast.packedGroup 6 0x86c64e8537047e07d40a481410de61ecc3de87ab04fe31c43e146f383ae07d40a081490a6e08fc1c1862304360f54345878110821f9c638884704e6209432681cf15ba1e1c3c186f3125608ac3218cc30132142c68e88388f03075c0fa81490a6e08fc1c186230432118c1ea868b13fe099c13f8781110220d432681cf15ba1e1c3c186f3125608ac3218cc30132142c42b8d1d80b200941ff80651ce11e0611f8b110f02235c5f38a37171e15643eb4c9d800a20ec68e86f7193a387c3f5823f18e2217a750c6230436118c1ea87231a432b746908e9d03c2209474fc8ad11793a7642388ad14da20d274dc6bf19793a66361811705c13a5e3608d659aca0b6a749ce931d2b1b0c16d4e938d863592748c3e70c853a3e17282e910ce0ff422183a49b0b1b0c2e646fd82be1bf25b0c525023228740828369008216640ae850316c20c22023c1d71b09010e023804306613a3649b8b65139e001a745c537000d1b2603186c89d130f9c28e86d89d0f13f42e74e719c9239c205fc29f14ea02fc64b4e858a62269a741c61700022bac1d583fb06052cde31c863d166e331a251c6c3094539fe2ac866a9cfb09fc522489f86d2227a73dc149189939ce3618bb48e2f14cc1b48336899f1c5c2674e71812e1e740204e4982ba05e2615c52902be30aa5d9c8c513122eca721c1d503e938ce0338aec8e77019c083873b0081387e30a8e7a873701841cd4dff8c1e110433f4c278b16309a4e3ca2b00ce271a5cfc5331cf91c365cf87b68b97043c02044e1887a1c321a2c4e1068a172a542c517150901c61548071041937de0ac80069b6311a44cf4da3820a11bc2574d838a66227a473c8e70681360612788ba9aff12ac1a384ae950b117c23683e701f22a126b4c4450cfd359e1ec84631201359631e8d3582320b8a695c14106b7057c1ad4d2388da0ef24e9c1b7036201144e94d1d84f62d944be4d11843a1eda672c3f5094d3346082811900813316019868e872b2b0c1ca4cbd80be2e1a64ec86512aa2a2e13f86f68df712e40a486150a4a1bec5454c838c42330a623c36906692fde30a8bf6985f0dbc2574bf784fe017c67244a386de128c5df4bdf8a6639c25e4c63108da1aa25d0c26905c60b6c08c899a872f18dc1cb4b9f87b6216a5a3c435088a0d02563c43506812ae630b8695012e36c45744ab1883611ea530c3690a4e0fd41838a1d1cfe12c419a8b5318a528763618119020a348a44cc3810866226250dc2f51ace292c3364a038c9220da4ffc27d126d272e2c88e1e933f18bc724490d88be232631a837f1bed22f613f81ee8acf2d6401283ff083d06260c4856703610e461c886808c37186c5588b4f08da1adc5cf466d887e17a62198340883f384447e8cea85fb11a41a040db84320c84408405f80be1e5456180db083e08840a480a910010bc61b184b080bf23244f8805f121a17fc30682fd05e2334217ec66d0bd20bf43c745e9921a17fc2978ac7185d0bf6142823f01b604cc20f8ac30caa0bf450d85e90e6f147c3d145e98396187449a82c704321dac55189fe85fb2b0c30e80db029604ec0038285047e04cc20f865505fa215443188330fb60f8c0e6806103d61b843b088bd064333740af8ab306110bf656182850c9e194c32886550c8a17dc300860305fa0a5c31e82a9054e02cc2d48321072f057c49443218e2a0f2402c8e5d00ea23e217ec61d1a5e238c10885130b16019c47c864304461d7c3da8a1d0f71017e46480db029604ec003890d11ce107c56185ff00be200417e8c2f069e0d14111821917be1eda17ec5250a6214bc0b58a651096218c5598ba080bf24344738ac30c3a036c0a586550c8a17dc30183df00be1fec190850b0a4a14c4297864305fa1d7a190c90d11ce2b0c30e85ff185e0b941a582f10d0a1ffc35f88090a3e0d646ff405f921a239c1ef8ac30c3a180c2ff805f0446190c10c850b185e0d3c1a582f1068a1a145e480630a3e145c3e08e43103d017e48688e707be2b0c06d814b0276001c20f86450bee180430185ff0ebe24bc1cb805f00c20c84617834f06960bc41a289cb168e33246bf87a886431494298852f157234d45a1821908be267c3d7806906410e5e3b088c5121a239c1ef80db1586195432285f70c0617fc3068a030bd207340e5839705ca1384292852f02d620cc39b820e9407036c099876b120a08643b088c5121a239c1ef814b0276001c0a28ac30caa19142fb86030bfe07ac1118a0314c2018c55c8c2f069e0d145a387ab04921ec255cc52502d6084c1078067052e1c543e04a6181b6052c09d8007121a17fc30686851642108c1a5835316c613845a38d650f71239e3608e729193052406dc8e701b61e3a17ec92f0ffe202468e8297053a1fe454a82111bc2001c03a880281b7194c32883411192107c32986550bee180c2ff860d0aea2ae427483450696088c17e89cb168e313c06d87a8939708645ac8b0f15450bf65fb88c90c1a17fc55c857509d20d141a5822304320bc45e48a6105fa2b0c32285f70c062d1c4e58a9f0f822dbc38a875f052e378454a82110f72307e03a800697ef232430685ff157215d427483450696088c10c82f117922984271850b05ca107c561861d102a272c54f881f16de162c3af876111a223145fb839694c3107c1f18a6117bf2d1c40a4bc99026)) (q (ReplayFast.packedGroup 6 0x2bb404689630032001c01a8e370d7e0eac44b82e50c861d7c3b488d10e0a0c4c42a8851042a216201ac0410eb61cec149803507560c0c616833d033500d639d8041015600d419e8e6087330b5410182110bf617b44c98997052a351405c867507163a642e1840302f6006400f804111420c0c1d5800701571cec02c80ab08b10a5616a820301720a540b98d5f02f616bc0ad801f011601045448aed0bf633bc6708675000e36bc1c5875b1bf90a5616a8089052a08340b6808c852b0e64297820305aa351404483c90172019c035808b02e2268c0ad820b0742212c431840310b61aec28a829510cd0e861fe861309ae0e8427484db1c6e17fc25d847f0b4e1aba26dc40f08f1135e3b28006876b187c371885709e617941da43998a5e142c10182d51a8a08fc05c861f0792152c33a84db09ae0e2c035808b02e2056c1058643164e1d8446b839907fa11fc2a186011c11150e30586af070211e21ccc8651096218c42d85150cc90e2e6a283c9140e11fc1fe886710ca212c431885b0c8e0a5614a8714840729cc0b88a9b040602321b2c88b111e215c6f08870840308043eb42e79d32100429a421384921b92100cb2f08022b944354121984e1d7a05cc15f017205c400c801f122e059205cc0b9003e05bc32f8164817302e471988ac81731e84089803b007a229c28589c702660e640af8637040234bc4438213052e0aac03382e7026e130409085870b520cfc29c854308fa0d941c58d230172229c28589c707321bf43f282e3047e348449686cf166124b6367892d191a280c564492d925a223a3f2c39908fe19ee1fe8096871734bc31b860f0b8e38d4669868686cb1bf4686838b1c56186433d83651a4119ee6cf87e50cf63a5a1b2c0b906ca24b442c88670fee190c4c58a38925b190c3af892f0d22175c3268c3c8fcb0f246cf86c109550d9642f8883105e2144163864d12590b9e0af8201110e34bc15580b90c6e084c03382970f42044c01e88a70a16271c09983990dfa34344308007001e050c3bf809706ae0f241b285870b520cf419f837115220ff424a80d50f46190c3af8767125e1d442d987e511060b9c41747e5817225d42a986910c9a1f924bac7df101a216443988670fee1fbe030897486cb044c04b83c9138e0e640af86371a1a29fc06684b30be212fc1b2857f06e20ff425084950cfe02e4453850b138e1bf468680811a42265442f8881105e214441687ee932b26542a88c3e932b223c3718865101620d4585864d06f6073471043658c0a17c41a383650756100a100c7a102260804037808c84031e840898995040202324cac1dd03b621843d08113138e0e646868a6f05b2384c35680970942100c1b883470a0d1e86453850b138e0e6437e86371a1a059431e86070bea18240e881dd03b63534430806b00de01043d08aab132a348416c823f017221840998d230c861d844c488d7012e001c0a18d2708fe0a4c1fe8b311a761fa44138e1b10ad34ee69d8e8f1a36223a598c805110220bc3f78b311c9934ee646880b0fea34ec4324d278d8238dc28384029a470f2404b4d2187321e8a4cac06f114e142c4e38d0d022e04244ca4aab9a9a01bc453850b138e34341708e51022e265604483a91b3e02e4321875f0ec229dc4628aab132a1f7a555c79915b6200c3ea884d155621aa68ec17115362efe00f8bbe9457361c28b839799ba271c1cb8a2b14ce34bc184801f03862e6264ec3ef06fe18c4691439f8a620e7a3b2c61302960bfc3b24c7b822a040c0204a018c620fdc5e486a51cea28042554c71833a0a3a62bc60f1be130762f68bf78d4a1aa4500cb4b1402070c69c4b83898205647364b4584c21e3a56ec47d09592b161fd8369096127de19d8363158a12b247ec3fd088223f24c8c40113211c46294815d02e51c0610c80bc8537353c18d40bd817a1e3a0a0c7b70f62315c3d440bd87aa1c040a080bd17062b7205ec42f08c60dec2c28c7b0e221ca405e41418e0227dc0a0829d05360a5c23183d5108e20d41338add085a2e0416c8a7701ea2d125c1c141053a1e4c11f870113ee050414d846307aa188c133884717ce30743b74add948a1e62380c78b0e02050414e829b04e20a5c16c8109141308743c4470182820a6c3ca42718e02099c13847018e0220924fbc141053a0a6c3c089f710f1244635f82da9213052c72f47ab8972138a1d9c46307aa2dbc1d9875e8e471eb448887fc83fb1afc5fb414183fa0ebc0a0830d043a086410d83d50c461c8c323864d1212190c3af892f14121eac4054a098c9a191c4aa8d21193a14dc4fb8627108d27de139827f1049242628b850f15ba2e2c2878909112e210444087bd1bda20ba484c1491212282453688469213142c4848b830f611c8e23183d50c461c8c4fb4b83804a05240bd4add90021eb43ff8d2710091eae0a0821d0432086c1ea87ad0ffa1eac3af892f15ba28f43fd89119bda20223d5c62303f6190c5b7850b0a2e143c4048b830ffe1e0e6c786bf0b9a00944ef8e648c4f191c32688351d3a099c49b4141828207f623183d50c462e04313891103f905060a087830c2e1e623c1c141043a086410d846307aa188c40087ad0ffa183c309880b100a2c443c1892b19862c2c3ff88090dd21e1e47586f2828305043c0c2190f1d1bce01283ff012d050675081d7043a) (q (ReplayFast.packedGroup 6 0xcfc32c85a70d5e2b0426d80d4816b02d422980d489430b84014847f0942001c265c00f0efd0dc674c8c3108050d1e15587a6862b22343ef88370b922dba0efc7d50fbe16143ee4113885a031c43880e788c630ea063c647018d0046008879913be1b744758029026602e4594843b01ce218408981470296003c0a18e07099601ac02081790efe0814105835714de0b6411f81df194a0dc419d833d068e11e42d386af0bde31120efc1df109a200c439886b0fda145c25a8ae10e9a21c435f886e83bf077c3ff87e910a2216472a850f02410b2615488de822710ec00340e781722ca4186843b0e4e2372008c0b900520c5459785330a620c342a1801107fe310c073832f0226397416445c991660eb21dac88310d621fc41783d51c450e6e30f8735131224bc3b083b501550b2631e8377000e0d1c57b8a94822702e4597830d07fe0cbc621811706d618f4170849b15ee2afa073cc430a6214cc014816b0a160b9443089170246132c07382ab19cd039e6218b2f0172187c01481330de6044c4758abb0c7a265c0e285870b4a0cfc073839b110621ac417864d07aa0b245dc439b8c3e12d446a89a08427073410943258ed61d8448289891342368440283ad0fad004605c8029062a2cbc29985310a8605ac42d886310be172408b836508020e6c0358917064a00441828e4106760d2c595847d095117260148133017213c43af8761125e26243928c7f0aa621943f5871d026e0a0c41480071846019c4338ccd04190e6e05c8029062a2cbc29985310a860c3408b83650802019c19788ad000e0dac092813716560e6c4334543861a051c009814309ae216c431885f10021fac66089890ec213c428ac117132113c61ea8b0a89af0ffc36284cb1cba0cbc1a383768737218c42f88011baa1faa18ac02901721e5c18a84d70736052c00785351c0e3294037886710b6359c08b8e99012e18f425186ac873700a4456880102d602e40038125026e04ec44387eb10be14d442d8ca510ce359c72a81171d321b0c432863d17ca0dbc1cd8e4089af019c1d0431588760c5426b84f1000d13ce31982ab194a24641708479022d13c605c8029027614d465287a689af02e4185893d0f2e1e6c2658d6701710c5605c830b127a1e5c0148147029614d465284cb062a200c6b3880c862b02e418583e70052052c29a8ca50b5a050c009893d02d6135c43988830fee13c462083151c6202241698695181e17d410744f18c3e2db4661888f0ec226245e14315817200a4007850b0c3e0b8431e877f06ae0c5432e86fe89af02e4185893d1ace1e6a265c1170cf510ee0338e06876b0f5432143b3932e38b21d6c1cd10f50e864cb88eb011a0a560148169003e18f4106402995360a54014808c873700e41ccc35313ed0e2e404852f100900a654d8029177d0d960128401012900ce321803316350a561b2815b00520a521b2c0291a390a56035820514de010201ac46309e100a601480350407056c0c141df87b2145c30f82948337009400f8b371099060e4758e5d149a024201ac029040602e40408173110e2a6c0b8850b004a006400f8b2b0c7a2a24444820d05b217e42f685fb00ce01ac0fa8041033619841b28035109a200c00381df026220ac0c1818f0fda0a4c72a886b0a5e10ec437882d10b500d605c8203110e05cc2858171004a006400f8b2b0c7a2a242fc820d00ce2a6c16c85ed03ea01ac02080810052066c1b286610bf6222401a80070ffe077c09888270306063c14987e91caa21444ac843b1c36212c3ba83cf1a0100d63238661047e02e41ec8d670c861b64361875f084600d46f083a710c50d96444887310b20f6414ac6430cba1d7a0cdc8890a160b140cd887310b2223c1ec86c116ea190c1ac8c010ed1066e2f681f50bf60b64444850b02421b8c4268803050a1afc3608e370cea274429a83e71d220e9c384876110b60b94462842d0735048609088570d7e1b041d98854824322241ec80c30c86359c3af86c306c9030e6b386c0815721bc4398b19105500a6014808905b218f400f8b50805721bc0558872805302e430f80890792080c0fd823f05aa3514015802507fe1004631832b1cc614c40b8850b02ae023c5958a070c661ad435680670c861d8446b802903360484061886f10d621c40f48802805300a400341218c3e190c3b088d7118a1d7c4688a7703362e04090845f075a07d4440888b0bde1d74633419b90c6217c3e988650aa210bc335412182421f743e487db03d21f5a090c42d15ca2024402880b0aa219aa047c61f058a11fc13f82850c861d7c3b088c5011e2dac439886715ca1f7a047c8d1011e21bc055c21510d5023e23184f110c61f6c57288088057080c16a8d4501720f24015838d08061aec74c86c1006a215442c884d0a2604845b740359a8a08fc05c861f14560b1c3af876114ee0d9446b808f146e27f4218803510de155c657403594ee02e430f8b388057080c16a8d45047e02e430f80890792020414a803500ce01ac045817102f6056c0ab850b05ce14d402084cb0d7e172435680070c8600a4015875f0ec229dc46888d7076a02ac0cd885110b226e43f4419b939a359c44140ab949e21ca01ac29504060b546a280b9073200d42018e990d820e2a01ac3fd05aa083410182110bf617b45038993132e02e430f80890792) (ReplayFast.packedGroup 6 0x2d63cd806f0c722694003879b00de044c34b80b482271e6c09283f30242041c15d8cb50f4d02d63cd812507e61e6408381271ae21e6c03781070146049405487df11f61f341fc87d10246074405a81130a8e1f5c3ee861f0856192474441278f3604941fc81270f2d05de0e88546824f048c216810704421e6c054806f0c72049c1e3812103062034351817702be14243038886830707442a387a702ef187c54241278f3604941f986090be60e1c31c806f134a001c676888702b61a5c0af837907f20f2409181070c3e1e5c01486430ec21da4462872f024e03e46b84127844220043e4842d156a0e4c1748805071616ba092c79b12c21e6c0378298824704843cd863900de0fdc0918917110e056c0af8095131e01041b280f1061607fa04ac01f022a0252091c79b07ee01bc6cb41218f3618e40378d450c1204841fb83c1012211bc08a89dc82431e6c0378d4d165232640838121096a187c2878bdb0c860f7c6d4412182461e5c1f3812082471e6c6a285f50c0e32640838917121230a2090c1070f3601bc6a6861f19322ca4106815b1a8a18e447189a50f2e0c2c0148e91196e1da422f872f1b5238144988d70820f00443ca40b992c20fdc03783870e76016461980e908362ac447d80b28147004411f810701721bdc30888471a8607bc3f3885d115a099405187ce8173041c31c806f00221ff402b80b9104a2a8447d82b10566010400f81228173041c31c806f134a004411382491b1602e43f34107847e18e403789a5020e089c12382430242090405c89e8824321e46a187f4820f08fc0378121020e07446a48cb50f4e23ec50f82571069041e31c806f134a041c3fd89e91b2202e605c8461000d041e31c806f11f635840af8b29020e095465a880c820f18e40378aa105660ac4020801f11f6041c02b81238f3a0232083c1070f91048611f863900de067412d812113d2094c15889b11b8d048603781d11a9221e45098cb5106a0ad444741138c2233b207ac6171a8d039e04b8b3502ae076c158818d0bf217b42fd81310276305205cc1dd110e0e1c0ad873a816b18546e140ab8c2e370a047c157027205da021c01916b500a628585170a1e21446af80290b5e001a014c5170a1e214400888391c3e35d2008c0b900520044012804302762fa4044c0b90022009414a806f0052021c00f863d05c20b6411f8043024a04dc09d816905920104651816f1c5e17ec04585ed0d2a022409181c50b0e187c099808f033621ac38182c6811f187c1e784f48113187c425885b10be219c3f5851719420482021c02900220a54033800b000d0046008806f1c0d004605a80890766019c0148b2d0112025c08480b50022023c1ef83b300ce010c0bc850b0172187c014813301ce363c6528007028e050c055880310e61f5443587ed109a018412f811305d23a446f6832481cf022472e8abb012e042407a818300520ecc03380b510c2004404783df01720c3402182c902f2142c30f8535065e0d5c1bb833b067a001c058814301ce13cc35a86430ed21cbc243842d08561f72073c2a707be187c2d28643038a1da40cc872f03b208dc243823f04da10b40ef40b5811e022405c830d008605e4008838d0052000c0918125027602d429981831cba0a9c65181c50b4a0cf41828377065d02d6014813b024602240218179017214d405a85c1012e23ac16b81c4816b010c0bc8029027602e429a8ca50272004404783df0112142c30f8133188208fc04b81090156200c43987d510d62134030811305d23a446428324815702ac6b385dc81571ffc42c80e70fa1023e0448117012d0226044843b011d02260448043059205e4008838d005202e40018125026e04ec09c81270156363c652840305ce128c1d086c31d2618f410486ad073200e461280d10c3212b420b847c815700a409c813b026e02241e4804302f2142c00880b90c3e04cc29a8401016a0a5c155829f076a0e6c321875f125e02ac0ca8b1b147a20ca0cac245101902d630f8a9505c20b64319823f08fe190c13682850ebe1d8453b898911ae065405a8adb0406203205ac80310561f5443587ed00c2084a047c0890792010c0bc850b00220e3405c861f005204cc04780070296050c05a863d05ce0b8416c8403047e14cc321875f0ec229dc462898911ae065410282850406080456d8cc10fd908160f1861f08fe18cc66c8dc5166233043fa42038d6a09b414287df00c20c520cac7f310de21fc53d8adb16da222a05ac14b09960cac201836f0a69023e00383c90086004405c861f005204cc0a3814b0286200c40287e111361ffc0bc8533011e2022021c011071a00a409980b902b6055c703806700d601bc102886100820c3410183c906e2010c00381470296050c40488050fc2023e5b785531a51010e014815b11d6381c10282e1017201bc186806b0082055c0338861041600441c683710086023c35d86c10941023e1c6802902ae21840ad804101720c341b883c911d60b6417080b5000e052c44b808e816b078c014815b11d60b8416c815701721ad405a8479016206545b38292832b254c46585450dbd02d619f8659000e169c3578143129a0654149404380220e340148e0700de08140ab806710c2056c035804101720c341b888eb05b20b84105816b19120a1425086bb08060cc40218361016a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195453a8c9702b6321405f8e01198e18e42a088e305b202c439080450ea610740a18671036d0bbe0ec893911460dfc499429b984200440cdcb711019062e5b4814503360d4c0ec829f03162d7a147c80b0e461fea145c9cd07b21474418874684f327c46ff425387de240a0a0c4b50a3a187c1f3892681ff05043d640a581fe172a031c78d00c61e6405282851072094c142828b0ffa02ec085899084a7094c142860f089e0a3c33f827910820bd431f4279850a183c227828b0ffa2bcc41e83d504a60a3c33f805704f22c2c32180bb0432211428780251152204213cc54b050a0a2c3fe860f089e1d844c480bb18b60ffc172897f05662e12129c28505161ff43648b0d050a0a2c3fe844f01760ffc36289171b362caa052c063014a1e5a0efc2190f6a04960088812814b1e640ef80a513e23492052c799014a0e6c1fd8bfd0ffa088c3d9810b0de502963ca80a503be1e64227878d0d7e094c13c828f122a15fc3d1844f051e245429f85390a76152c35f897105de18241bc85fb024a08d43c841258c1e113c5798deb12e20bec0928883103620bc435864d07aa118c192875f14ee24bc14d8b4302be1422192c3d504462dbc3de83ff1b360592092c60f089e2bcc28c83250c860f241ea88a3024a205a192c44f0ec226241598cc105ca0e943c8815f18b90bee6f58b6b100a200c28c83d508c622fa177c28f0c1e2bcc1d583a705ca0bdc1e48791046a245c3058637112e2dbc3b082ef13122abc40242ef8ebe1d8449789890566220c417886b0b1619345dc42b38a321282147c60f0c0219443298d77075509e617a84d8848b04ec1224253814a1e0211dc2230f79084e10e87ac814b1e64307844f06e21e6430780a503be27c442089150a96084c5bb88108427183c2278af3107a0f5438089450a322c2c3b08dfb08c2262417282f709aa001c09981d71aa9077e3cc879505de1134307844f03be31144f641df889e084c0ef81208427141c6a441df8c1e113c622891506aa077c16b80dc83bf0eac0ef80dc82432d643c7406380c61e6205fc0bf053e0b62073c6510b69022610c880080c7018c14282b30112015c4b8860f089e0c3c07383e716b22f9435f82230f821f141ac851f0c861da4090870506fe2bbc1d54121861e10243dc8d67074e057c31b832b0706251a073c2850c1e113c4fc8b0f0212004406b89bd12c6023400c8037069e10ec1d586011229022614282b312e2183c22784f306e220344048cdf0a3e1eb404489f901b71fe405e880280c7183c03187fd05161bda031c60f089e1e3402b806301b602ec4fc8da5107a0eac1e483790a3e270206dc78d05ca039c05d860f061e27e447e883d04320c9406d881115e2380c42440e78f1a084c00380bb061e27e4184883d05ca078c3c6828f0432204448b832500be0bec25e813b19ba048408583fd04a6039c6f382791c52027c11d412182762bc4090884884a70ff41298af50bf62bea192c9f9107a015c420845113121d84661428f82ae2c32109c2e505fe2104228873511a213dc05d89f9107a27340af8b0c80c7183c227830f108a018c192828f1082086405d8135102227e40378309042613d447f8d671092355c2a588d289ef000c71f44f58c1e2d5c4d98b850cfd084e307844f0426042c1fe88fd1582305c6d244518a3a154c25040a580be245422789ef08a22f5426c8d1514be137c05289211aa90dc61b8846089e7183c22786bf146913a60ae817089b3113c4f78d7c8877183c227834d06aa22841d28b0f0875128609a84d488c30eac2838383115a3552159c6c10566180432886530682113c342860f114110ee1bf84088737183c1cd44178c2222f40f981d71159100e0ae8b08876b0fd42368bc91d02278a115c1cf053a19341158b3d12910ece21789ac87431ce4579439b8d82290a1ccc61717dd03ae20d80eb08f10e3e1bf83ef074d0e2e1fd889884170094105437786560b3a1b8c6171bf607bc4ff886086c312e427384e90a421602197c91f11c90cae2fa8bd6864b018c65e43158a3a3a441c7876085cf175c535424384fe354a118c05f048502fe11a81d9046206e405f42d582be14ac64a42c98d862f7a159c6c118ad0a6610a8d2e852b1ae428d8cd109590a3e031884e84af23840af425587de2fe2129c60f11fa0ff422086b318ae0a3c57a821302161824560809718da2caa124c3830c2e153a096c1d10c2e18cc30584410d6637fc096887d09b20eaa096c1d1000a04b44a342478a562e0a122c4bd1d09090e3068e4e848303c426d422787fa39e2109c10b07fa110c255420d8d7e1f62105c53102f5080e35d8202840b1b0c101ccd105c1080631e82d518e507fe1b68a0a83bf18242fd838306fe36fc108419b850615da0ccc49709320b820c6cc970ed9060e65d8e1a81c308341708dbf02320384000800502a605c43e38026824f0b8416d81110525021607b808517cd048e00984f6817314cc05c4121935e2caa089c115162d02e60128401188d02d661880130e55028e210834080df1e6c0378639020e04941fc83f3016a0c2c0af8bc1196a0884406879b00de18e409283f9016a0c2c0af8bc1134a2acc0038b490a52028c0838121052e048c1e483f3044220243ff880116960aec66b86970f921f8407c842d05a102d605a879b02420774559815b0171) (ReplayFast.packedGroup 6 0x96c73f47c187fe0a8a18ccc9d07de0c6418547bf894a03d23d4c6b31bfd1e861bf89ba8f3b04cc68d478d9312081c5564787848e35e4003476d8032025a3b2c61d0c8e161c2cc8691052e08123aec6111ba11d6e36184a08ea7070c63d474d896212b423384068e8f16640ae89288e770d8c6b647278a5e3324102472387f60da4309852d05ea2cec1c5872314960d04186856b16811c8e3098a1a8e4334d44cd471f84ca0f5a38ec1bf05c1130e26183408dff01bc40b43cd8c9e0eec6ff4313844a1ed2134c51105d212d41e682690dfe0c4a204c40902f102d601d8a99186202d464747198f12041e08387908e1314bc62647038c1a15d422289c28dfb143c28c86df0f4519d648e83d08b97204411287ae829b19d40fb814d180911462288840831306243c640b181621e320dac5cb0f1906760da878c828b05143c6404380861e32061c19d01851b960ce8dd280c706740314127833a049a1b0c19d06c103860ce80e08dc72e843c6413d827a1e3236fcd2b0f191b264e9878c8d6b2d943c646af962a1e3234bce670f19079e0f3878c8d2706746e6467b833a217233ac9cf0f1919c6656878c8cbf22543c6465d833a276232ac8ef0f19053e0a7878c8acb15943c6464b99ae1e32320c19d0f7d02b60ce80ac8c572ed43c645dd978a1e322dbcacb0f19169e5de878c8b0729443c641e5833a07922c0c9fb0f1915ce4d5878c8ae325a43c64567833a2612016c02d0f19069e0d3878c8073067401c4561833a16020d6c1ad0f19135e0ce8582806f067401b4193833a064a0cbc19d032d06ce0d9878c806300c43c64153833a054a0dbc1b70f190a460ce82908527067414944cf8ac21e32261c5730f190eee2b8878c835706ac3c6427784ee1e3209bc1370f1905360a6878c835306a43c6428185021e32143c2870f1909ee13d878c85ef262426742d78c6239ba141c3e30a3a0ba459f82c684970dd42574215954e2ae2101c3f7095506c60e185a6835f0aac6518202831f181c2db40cb81961e320c5c1d303e9062602f8dbc82ab130c0aa818f026106160c2878c828706bc3c6403587aa0f9c1ef82191cd601bc40b8815102600d4097c3070c6a14ac1238d790e4e001a01ac3c907be0f9c1ea8e6b0432088431f806f1026009440a881706fe00d409789f50d8a0bdc6db85ed0bde183c21180970126206c41088eb03121e340a181711cc607040df881f09ae21b41dd86af1045062609a855919521c92097c3c907be0f9c1ea8e6b0432088431f806f102e20544098e170f96009401a8641025e01a40038c1913be207c298881b0312208c31881b1198225743ba8def1042183c35a818b0ace231c04b88eb05a62eea0d8c63f00de204c01288150f1a27ec0aa87868313204c00389df0a62206c60c881f102e0f24125878d0d2627ec22e886d042a20843a1860f050606244c481af0362231c1aa854b1c3a2fe2125c58b00ae33044768734825f009404940b183b6055c59b802313f500d61ea83eb07ce0f7c1e485dd0f12088410c863f0162092c0838035025e2082058c219044218fc11f806f102e2054410812f1026203c3e5802504be1e34734860f012e107c5ab809318720b5c47588c700d202c467e45dd844208641ea83e704c61774315863f80de2042315c2210432041c01a88171c2e204a2eec263049a198410c83eb13b6228c3d787b10f5218e464444d98c3a162c28984d88b13192c2c445cb84f63a322e4c8470c9e2e146ff45c1822e15ee739878c872b12ec35e8ac30b2615243068395171a375c355848b1a0d0bce17987f08a6f14dc74f41b58af60a0c35f81b514a10a26144878c805709b401545b58a3228e44c582c68b4b119c255457f86d6101a1dec2d5077915de2338385127610842558105015d15b636b87b68a9f0da42938a1c8403080416a45458a5e2faa2a1c615029236aa1a2c56b068915065ae878c8a47149c513415182a2148c54745358d7a2e1a28dc3c911f20c344518b9e8a130d642a889408a0f15b43c644f7964a200a27ac8d10c3e244a279c46d140113666628642828b14c40a28c6289830fdc08b837f157112f65d8860d197a214c17744a186d231921ebc64701ee118c1eb8c4a83371aec32c84690335114611287bc889f1304003444d844a1ee221dc1450f1910362e98d0f06e635ac01e804b0813277c0b343cb84ca1c621deca671a5d0e6e30e871f13710e4e28f837d160e2cca1bec51f1d210dc61b486b7094d0d3e402851d0ffd0ce61be833908190c960e7829d145d0c66307844117f218c423686b312060c6425343218c720ef217dc4cd05da16ca177c05f14610a6e190815f150d09be215866284d318ac53b88d117ba09ba11acb4b0d5106e6134878c83373a04589419587960e4a0c5ce5b05c504be40a8063129e2d5c51d40c383ca064c0dc8500817f0a0c3c64035844608643d480110f9500ae74b8c2300220764642829f0dfa19540f0823514ea02fc64b802b03162f1c19e833f0ac627bc25d845505f629240cd879701861e6a015c0110caa321411a8c230dfa2a940f086bf1d2e04bc44b82ef0c861d7c3b088d113120bec015829b032a00d43e08223101106560ca88828537321435f80110caa308c37e8aa5112e3a5c11a812f05de190c3af88d105f600ac14d80350f450bee008829f03b2)) (q (ReplayFast.packedGroup 6 0x61c35e8009086a194c308867f0a9632f419d83811d0609e41fd897e84f309e4112884084f308940408611107a20e410e881103a20a344698278851b04cc6a3427982be18dc4a341878c22002421a878901920e041fe83a6818b056409840638d1a0312004c6bd1482002413c836300c604b629485d480130024064411b9972386431a830880c7002435e812d06822d1c2b781870f32183c6ff8601074e0ff43c4811b051a0894031411b8d7a0024052812d06822d1c2b781870f32183c6ff8601071e0d8c2e885ab007a00fc3078009014a1af41d383fd02362b720c3c009014a1faa096c6bd0abe0cf413c80c9814a20ba036cc7b07ee01b2044ccb510810026064855f0ca200243c482230d7a23043c74009819238f408b80c9030e0a5405f826d0abe19443e8833d0d7a02241fb812d06d2368c25785d10b2a01044578009007104b63c5855f0ca223045418799051e1fe455181cb10260f8c2af8651118204b43fc428f8abe19444608780811303240088081052a02fc13681870f16157c32887d10d7a230404487f9102a205c03081cb17be0f3c096c12d0bca206a044c0a50f4e157c32887d10d7a230416286610b5a022410c828f10062f7c32681cf079e0dec09685eb1009022635e855f0ca223043e8808885af0fdc2f985ed08de296a14ac6bd0abe19444608e97024208be08b82e2830f1af422482851a0504b62af833d097618342a2411584fe1e3a064ca41019209fc47340c98f1e0d0452083630d7a02942ea85d10a5213b41118e990f1102960c380c90ade0bf417880a50d7a0a5473b812c8193061c1178187168e1af405280c9022a0a5423880410ba21a8c5374115814a193c3d486bd05ae032466882f105920452178c187168d0b5e0c3822f968e02941b789e30c9e1af46ab812d0bda11c44bb4115852a12c42368406814b1af40528115045e11141b182f1019231ec134c789046b08943ca422f830e0d0408a80a50c9e1af42348435095639d460e8d56822b15bc05281870c9e1af41178235068211a421a8b570f2e129c2558e75022a1e6211ac187046908be2b780a5030e08bc11ac2fd168e0dc2117c56f030e0bf405281870c9e1af457c8b910f121e5c1ec83e3168e13cc42d411586ae08bc5fb40a5830e02942348707014a12246ab8611022a1e2411280bb0ff9045623280a50912355c308846d022a33c441e41158d7a193c05284891aae2e1c3308115108208845c541158d7a193c3d48799014a10042448d570c2204546ba8838822b17b413440a58792061c32786bd014a0d5c1b1836f06d2125408a885307fa1e5c0968799045e1a942df859b1aae01042f980e9014508be35e864f170e267c2f689c30a961e7c25a851105d20c5a096c64f0d521aac2f685bf138504563198234818b087440840a58d7a061c16b864f014a1af435486ab018a166c63d88d8818b166c31986bd030e2d1c40884ad18f62822052c64f0d7a267c0c386610b5a031401e8319168e12b408a80a5062620ec1e685c9045e04b2189c78906260ad42e54313871a1e2432786bd133e0c4c0c38b47007616b446182230ffa18444e18b8507220fd41c2830b1aa236621c8c03d061a02d42034319818a1af40c382250f12045416bcb47095908be62b822f0de904b632788c30f32315c18c8381025a31c2062c1870c9e1af416b879918ae11043d483fd095a15bc071811b018a1bd41a042d7830e2d1c32786bd133e1e54112878908021e5c1e48b87095a2fdc34f85d105ae152c369879e8627061c32786bd0a6a1c0c56341878c9e1af42c9855f10a21a942f689c3030e12543cd422d862620e20c3c5930d7a214435581870faa278a0c3c6bd0abe164c32788510d4a1aac1c885f90a9208b467b86330f5234e425783690f321e5c42a8811030e164c32786bd10a21a9431982d70abe17b44e18391133e1ea4345839510360ba4145485584361e52428c55f0b261af442885d090a71e242e5c21d0b952146238855f0c9e1af4245836f1aae01042f885ed1bc91e6e35e855f0ba11136226883c85af193c35e82d70f35213e1e484a89093025c04683b91815002e2fa860700162a5a41bc7fd1a6e211a314c0570c521fe2419c21904422042280c5990a0120c602b8b7a8a0317f4303815d0a521402417c7e90f4d203640681871021203610d880c90472044406c2190ff91fde40880a910291fd617281331bb11fce17285590a1e2aba367ce1b0a3e1b3a3f8c37f07e2243a179c32d066a0bcc629403387aa00ca373cdb10f4d179612f81350bc600440f586e711b60e3426381e30bca143c3f884a114c2108c5b184f68fe32b944b682e504321b8650c88168bcb07ac370876100ae190a2f1c25f026a004410c88130a3a17942f181cb1c9637b441045e585d207ac4ce86e70bca236c66d47ed87c61e5c1ef8117079212841b484af081e360a3f5c7450f4d1fa665a87948fcf30c4020410b82161e2a3f2c0bf05c51f862588cf3095d0a06140878a8b4b10d42d247df8c260bd44c3838317a105d60e081748f0f18d43c347dd91d6025a221c4430f151f6e63d80970122007c52647d982221e2a3ebc25111751f5608c8c2e8fa714cc6ed431185ca0c423e8c6c11bfd1c8636187211d291f3e28e8e908f9b187c2ac850f0d9e36023e5cd0f09ad1f261ff8ae88f8b) (ReplayFast.packedGroup 6 0x110c1d3447b88860e92077c7a1119203bc5ab847a8d7703bc23d419586f6065200dc01b012d1ae61b5804e83070a740c141b18d4a06c435446b785fa0d02238c471008113c6215851909e20bdc3b04447888e0d02087c10f086e12b2345c4cf0ba10a462cd86a6816f02dc148411d816e047208fc0b7023d115605b845488b302dc22c4293816e0a4a22bc0b708ad00e605b8038816702dc05940af816e02ba069c0d30f15036606c878a81ab03543c540d781ae1e2a143c2870f15043e087878a889311243c54447888e1e2a21bc4370f1503ee07d878a81fb03f43c5402d805a1e2a068c0d10f15033e067878a821b04343c5410982121e2a135c26b0f150a16142878a84fb09f43c5402f805e1e2a053c0a70f150286050878a813f027c3c5409d813a1e2a23fc68b08fd0b0e34582c28c771a2c31d447b8d1611ea2d5c68b0b5516a634585a888fb1a2c23e46a58d4a1e9a354c6a90f4d1a9e35387a68d571aac3d3447188e21e9a359c6bb0f4d16762ce87a68b4316843d342b7856e1e9a15cc2b90f4d0abe15787a6855b0ab43d342bb85761e9a15ec2bd0f4d11ce23987a68b47168c3d342a5854a1e9a350c6a10f4d1a7634e87a68b37166c3d345938b261e9a2cbc5970f4d1a7e34f87a68d471a8c3d3469b8d361e9a15ac2b50f4d1ac635c87a68d5f1ac43d3462f8c5e1e9a32cc6590f4d195e32b87a68c6318c43d346338c661e9a17bc8d705ed058e0ed81628ca30f644804627858a189a327c2651c95063e31a818e8bcb004439340338c4200ca2f1c621194107a61ef81e8855700446e441b58c2e06d2100c2ab04010ace2a982b28b9714bc2d7438387063a0a2e4c6470d211696306896687c30f8470645958706306a177c60d05dd160e02f88a4897736d425d4143894a050a0cec33d0339054625c815084170524105457784ce0b6a2b8c5211395157e2978e7a8a9314a4724443d886a10f22a3c52d18dd15161338e0e8a87185c70845358c1e23f2288c637185513ee31a8d7889e709ec35a44ed8c1a2ada270c55f1c890be60a582f8899318e447140bd902220ec11f84c9017a08743d944c98f16132414340bd8c3a191c0f1843113fa0a0c3ba883912ba009405e883d07f213841ef8d5b1b962114285850f1c9218d46bc88ad18721caa270c4e1108a21b42958a190f0e300c0ae806c89c30fe401280b90ce21c5c3f98306817b009430e8647017a0dec1e784011b2a29ac17287171089132611f827113721dbc3758c6a898b14c42a144bb8ffa086431f44a384921cfa250c8211036205c407881307b21f3202ac07f00a60152237c5ed0bfa07d2236c9790fbd11a62c389730f4d0f0623487a680ef18e403b846f0781087e040821f0f1111ae35987a688cb2bac60d8433113d10f6360865314c510763db82231001063e6bc818f0a45106e2948042882f1adc3d343cd8e6219921dac46d0f4d0e56361822e87230e641c7c343000d0dc63018ae6810b0f9402e8084828709ec0a1414d8c2e0e9c195814c81bb03743c5436385b60cbe2cc81bf0a050c661b685d4862f0ff449243138ff21c0440342fd887a1e2a178c2670e410a3e13f8416851b15c4549814284f3192421884c8824b0864092420d88ce0cbc21041af84c61e3a070c1e3035e03843d34203902e204c003837f073106be0cd85130c3e322c3c5858b0c8e1abc2ab82650cca23b43b7419b843a1e42070c78f07ca0fac1e487990c2e06bc3188c9d061603840cd86571aee095421f88b0835f0f6c1f5821d102e07440d740e18d760ed2052cc11108d00ae40a881718a21eba004c46704050016004828d041a0a3c0158407000a029435e803b06de04643f04009851e1e2400486530d7a10d40028a6301c218f465f41118b321732070c02b051e002432986bd086a00145318583197a044466880e1051e1e2400486530d7a10d40028a63197d044635e82e1000900ae14787890012194c35e8435000a298c65f8005005609e40028009086a194c08886bd094615da13cc2fd000a1af41068009086a0a3c1c2865308ce1084088878914c614a41858cbf05e209e217ec0050d7a08340048435051a0a3c3a68cd10ca61e245318cc9197d083600484350d7a0da4106846719c9083614787890012194c35e8435000a298c65f8369051e002432986bd086a00145318583197a02942998e931ca6080410680e182b6038202dc05d00b62002088c005050a044417e428f800a045c147828505f90a3e3c5828f07920a340048435000a160c35e8cbd05e20c4c10c80110396206c14a88148627002421a80050ca61af4531878e85fb001435e82e285e300141368720852b01842f2428f8d7a001408b82e3000a09b435e8009086a32f400285830ca6298c146811709421694255846b09620dbc20d828f00820c2405287a71d320a9c0e181bf052a20143cc87fb10061fe432683cf06f6073c2f58e46852b1e2c10c881510362a8c3f685e2851f0a1406b428d80120a341fe8b56851b002432986bd086a0014531821799be1e22002c0051b81061e110879481930f6c40b40058d7a002421a8cbd0ca60cfc30884e11ba2061c0648467070a108403181d10c72107413c800501be01dc07485a5042e0fd418584fa800b07443088dd1015e001403a84c50a8d09e631c83c7186601dc05740c98192))) (q (q (ReplayFast.packedGroup 6 0x187c39a898914ee1d8407984170c661a9422f83b50dae0edc226411182d6174a079c0a90c86021e1f287b280530d44002801101e6021c04a8029094a04e40a381490d26001c22d806702160242043c0f300220a8c6e0402981e6021c0088351084600143cc809500521b7c5cd8511072e135a014c06f0c420ebc008854b000a0c3405c80290f2e059415d87da81e7021c0378621075e00441a8854b084600141e48489092e0ff42008799012a0c241bd88ff00521e5c079811102cb02a416388470ec2191c66a41118c660aec15e8041003e05ec2dd810381be1a92079c799026612940a48b7309ae022429e8539011718cc352408780de0ebc008800501e61f8c18680b90f2e040c0438499092a125c1fe8095022201044ee815b00ce022c241411180de00443cc87e30a96007c6c98a7d022205ec2dd86ab14420222088c4cb112102566da8836810f1f6c3f1806f075e0c3405c879707b200a4310808708662b8c3cc408782b6040c1a88087012a16f40884095895e16fc088408782b603cc04a8351010e05e42dd811194e20712081c0f300de0ebc246840f091211f4319811300822a242cd86030d4d025604a89dc81e700fc081806b132604440b280f309121f6a0b2c09d17e90446035810306a200140b2848907fa04440794165807e1f6a096c61d0c8e1b62094c2f7137d044620a845a820318f4153836f0b56174a077c633068e1aa2069cd3d09ae1952007c1ef01a6003c01b40e3843a1ed206fc6590cae0d0205ac0b50d7e01cc2cb862f15861a9c15782ad0082160435280df081e11cc34183090be214a427f40df8d7e01cc2cb862f15861a9c15782ad0082037c71e834081bf15bc1b385d0816b14a4039862f0d7e2b0c2cb86a705a609fc05f82af055a01042c08277068e1a942e9804b0ace0004424812080e71afc0ce8527016a01cc52085cc8187030c2704073816a067429386bf00e616042e980410a4e0574281831f0a9101ce03980ed01bd01ce01d80b500e609fc0ce85270d7e038c30285fb09fe037c169863d0ba60c74072ccbf01221e22071c65301c6295c06fc07304fe067435f8e530202048205ac0e30d7e02d42df8599033a0db4020835f0b220d04329867f0be6295c07280e30b32067405a836d00820d7c2c883410ca616fc35f867f0be6295c21080df05c1039607282e0816b02d403981110cf215bc071819d0a4e04a407783ff186903be0ce8005025a0fc4077412d833a394c039827f16b2036c00241298b220d041c0831a816b01cc13f819d1ca602d427e8d8f024102d60ce811100e619bc2b785990b22038c74d827f017e149c00286bf0c1e02d40948c63004a09d42b34129868201042028635070a11d42828c7882231afc09640e380e6067429386bf0cfa04440718073017e09b4094819309c2231a094c19d01c610e42258527068216442708b9d0252140c3c8819d00e609fc00282190625038e3cc8005033a01cc11f826d050a09fc07184ed02662ec417285270d7e19f418c8165025a0bbc2e68323064e1eb42cc87dc82cb0184111896d0e3624140f583ad0392072c0b287b081c71e64039879f050a02fc13680e30f26073414a40e3833a038c002852700e60a1431a830705e60fe413f82ef0f590bce39c8b5308a90bbe039827f033a394c65f4295800a0f7c35f8223052a1e22071c07304fe06740718e5309ed038e00283d500e609fc0ce8285017e09b43808e530d7e205440d880f0ff2073414a8b5880e701cc0ce86bf05c60b6c071852705de174c18f854906090bbe2cc84fd0e820102039c4bd0ca60bbc0ce86bf14f2149c00280730bda18d41b1830505e6101447582e2860b0db429041698432200a039c19d0a4e01cc2f884ff0b3205a447586bf05c505a60ce852700e617c427f85990a021afc182816913521caa182c2ef033a149c35f8a7900e617c427f83050b7e0cc4647801302f50c160ce852700e6140417784bd0be617c427f81590b3217d435f8a79000a1a1420a840f060a01641e38007080a0074199817a8c1f0cb462983348a0b2e64508407380e61afc177819d14f2057428280b50081141635f850512210c1605a8e25008101ce25e86bf0ca61a0c20784110d020cec177819d14f2149c00285030b3216fc1798e531b1e10145088e27000201cc18287e68a4326a4020450581c60b8a280c5f10bda141225ec19d0a4e1afc25e835f1c760d0225ec5270d7e29541a0856f02590eee3d086bb11910bbe35f86cc8477183c4bd419d8d7e0674366823b022909de25e85690a4238e211dc2190446077e1628718833b1afc177879703be06742a583bb0f32001402b86bf04ee0a1411d851d0f9e04d44ad423b848608ea13bc05700c21c0a0cec0050f2e06740ef80570d7e0bbc13b85010f321c0e17e822304321ef4008881a8a031afc13b8061189e0c56008893485fb2aa44b287ce83bf077c3c74277850a0bf4342424382120b8a0efc6bf04fe090c0f08da712d60b6c28080e30585067671e819d0682184435f827f1a32180c4b5419d8f1e067411181de833b1e3c3cc86bf05de1e7c1a086bf0ade0c540ce8277164204b218ac0050d7e15bc3818057026a0c52381c423085a0a1434245818a4e376a160c5190581087e10f878e82af055c01285808deb0fe4186402d805a0362369c3fd0d7b) (ReplayFast.packedGroup 6 0x102072c297022e12bc089845f01e20104156862504ea34b2007c0290aba022c267833f00ca0d44002800f0d860e5474c81170ba60dbc24a8089012203b402082ad037e05cc099823f17d234b40ce879e811309f410a845a801f00a42ae808b00ca152c2118005101a003c20b8497093e18945f4809701ca02f2007c0290aba133c406835100f2022c181853d067e019400280710ba6122c1b784950112001c2ca88770122116c4de800f19f61e5410d84a0817b1e6465a8165107102260ea813915d207d40f785ed0d4a32d404480bd108d046e6da8b0c811714cc03f88530116264203fc53306d21b0c2e94079823614cc08d85c30002157419f806500520d442a58005061601e4429801902a6062c24483f7012a1aac04680ed00fd062e3b6885282a7214c00c8001091e042c24c845b19d60ebc42182cf097501e6032830b0236170c28580010a7a0cfc01483510a96108c0028153020a123c3ec8499022e01e422d83bf0c5a048430b814703ea17f435288f90315054e01482e305c207240f2801902a603b404641e5800600a40b3855d067e0d442a58423000a048413e814708b605c45028617154e01046d982af079218940c541c98aba0cfc01483510a96108c002803f055a06fc3128153024209f40a3845b02e2185c5538db30792062e0f5816b8f86087441041538002006404b808d07ee01fa08dc00300ca00a408d86c30ba6327c24e871d02cd046e014811b092a125c2e9411b80c61e243b6808b893e01c624e85d280cb00a429480710d86125c24f80630f1226440318789162e0192038c08b099e0cfc038852900520d4400280a5093a0dbc24a83690236019417182e102d6001c0c5812102a61c442d88040831709f42ca845a82d7327c0ae804101da0244090827d028e116c0bd80e58c2e2a9c6d940658236018c3c480650eda001a032c09100ca01a4020830902ba140a052c5290ba5025603187890c3a108c1e4809507fa10040448cb5108e20e428e8128812b04841fe809481170d4403b8071000a0d4426b85290052022c0b9815d014a1b0c3718cd1040a174c161857b092a03b407240f3843233e2052c0870cda022465a8847017a07ba045c02906a200140d584a502420e54043c5e9012901c62948351000a141c2ae8071029237043618b6105c60b842e9836f13360a4c21b834080e30d44294855d0a0e00140bd817302b201c436180870c2a184c04a408786c20034003834108662e2404a40718a5205cc0ac815d02f612e400285d300e2122c24e836f092a0da4170804101da03a404384ff0bfa17b41b0800d11ee257c003408786820c2420888e480ef105c06f86e7068101c61a08005086610dc04a86150dee062c05b402980e20d6c0e48005005205ac052807106a2152c211861f010e141c2ae8341082610542088433086e1e6404a81d10c2a07c405b80f30116191c65a87b307ca288c11c883d0a2e20e43e383f500ed03ce2ae85070a5e357c0b981e502b608f42d582b4810f187c0e48005005205ac052807106a2152c21184510a1e03cc1a0841308661e6404385870b7616f40b9815b04ae16ac3a1863313121aa456b82bd0f8e08b2043c799011608e465a808681e712d4287861f000a029405d854b0a7a14e429d82390f1e074404586470cc61dd44ae892b099a03cc17287990a36185c1248b228117105c0454239847207ac045423983d6105a104c5d302f60dbc01341c986a21234207848b068214e42e9800506a200a40b5840f0682133c28880a50a1614cc0e48d8d0f11072630f840f08be152c21181c9076a07ae32382388393187c1a883410a96108c0c9823f04b619ec41c883d03b215e432882b4832737e4321416b80e200a41a88423000a1b0c749823f02d6064c14b863d05520a7c169820106de07ac1ad830b0412117c207848908fa18e413b81c900ea0e1c1e142778c3a36343e1827598aa27f2104ce93005201c40c982d30c7a0dbc36184af0792001414f81eb040205ac11f835108460c2c0e48c33080e10cc221834101ea0a4c26741c9936e07220f5c351002e1dfc29780d1035a0a4c34980f508b5072e28b812c839328140b9850b0a5e04b43e180070446076c405862b1bd2135a0c9c6c30fc60664170820502320414247815b131a1f1c0b8830b004e000403d8843166d05ae361819280e305ac361807103270d1c1708111840a123c2cd86aa80e305ac74981ab06a2001403884d70292137c08883bd0535044629786c3000a04040cc82e10bca049c08c849d065a076459b830c80e305ac74981ab047e04cc0148351000a0cfc2ae85110326088c038879908b60f9413e879f0736202a038c005005204cc0b58e93047e06ac2ae85110326088c29d85390a7a0cfc361854b084604444fe877512ba1c9440280ab05e2074430b8249027201c40034111871a05ac36180051016255417881d1049222b4038c60b00e2171424a846480e3110c36181110ba601c429980b30d2a0164104819883271f0c66587bc82d704cc0148351000a05ac21984430682157428884cf03262364423884104ca332a0cec4b515c1064e31984170052157429e8539099e1a9c35282bb057a122c2478489076a01046598acf0996054c0e884a282d704cc01483510a9600143cc8095094a052426b84510a2214f429c850f0e4a)) (q (ReplayFast.packedGroup 6 0xc8e5ef8796863f14642a88192863b1e945a7831904ba10c41418db505961e8c18dc6710f2d0b2e28c82cb05990c666da8313894a0a1e14381ee857309941f283cb0862176c0c9422d8c6608b2125c1350fdd0256002846b158618c41da83f7057202543548445038634e4461824a860b146416542d1804a14ac0bd42bf8862099432785e105a103b631883b5012a1aa40e18d39057e03b41b2422d82b608b2181ca9303650bce31086230c7d0bbe582828285db042c4c842dd8bb237745a742cb88620b2a168c55905d21eec67f42cb879e18842a88128856b1a2c15a42bb84a2209215cc46b15860ed404a84ab0ea61aa215bc7611312235c60442b58a820d02154c2b900810a4632d82b705210a7e35885270b02343c0c5413980220a7c0dc82d902723342107c16f00f70d1c35980110c660414668815b132e083c1b881dd01de0ed403d42a7801e129a14ac6b30fb20d1c17042738a52069e359827280a3014456084a88187110c1fe80c281b314ec29c8a26805b029c01680d91336069c1194009886a045c00440f381e612c2145c6b104fa090a13bc6a3095909d6256800f0ba103ae32d86ab0d4e18c4075423785aa34ca04fc237013e0102139c5970ba6343c1b7818a8493043402042398dca1152116c2bb041d08560a381ef0eda033c1954213897602ea104c113068e0dbc3fc84b107fa084a0f8cd85072a152c63441e58d66045c0e4c01f02260b820c5c62f0226037c0c541ad801e15f20d0c3b50d51067e2cb86a6833312e431787ab0ac2167432b818d89fe0254184418b8b2e1ac4353416f868e05b635982e082cb100c475413983b2056c0c682b081bb185c68940c381ba11ea019c0331b69019e17684cc806732d416286170f4a086c1128a450f1209cc5bf8aa700ce0ffc37980250f8227d41d3809318721cf44078923088219dc33e82cf023e01a454c8817112600ca033ccb5148a2dfc1448273047e08943c4821b02da108c220844b087203e41a0806713e60a8c30385fd03aa0ec439e881b07ce0b440a0881f0a52030a033ccb5148a2dfc139816d088203e421182250f120f241f98165015603d4037813908c6001c24280670e5205dc4978797028228ca0b6ccb5044a1e2455386170a860eac1d382e507fa059405580f500de04e4003806702ee1e5c1458a2d1465059610d83b1101e205c40d8a3f190505560cf81a08003185c1e480011159054e28c87a2829b185c2218af2827f0a1c221814c81bb20fc06e413182721be2088cc1107fe0b1415180e48003000462c40f3801e12bc2e8840f08fa1a8a069c0250de6152463d40d1852600e44cd836f1c81021e66882ad010d02f61f18798812b0ed431886a481130ed43188252810f1b0c08840798c921e4a038c0050f4901965c883e30f6900a608b83fd1571006630a8007027e390a007c00f0b7600141a8853900ca02f40b981c1005216f42df801909ae01c44298c7b1cc619b4072854b084607bc036823f050e2d3c22d840f095e0f2404a859717d2064a00cc17b02e6001430a801910a619b4668808b08b6103c2578c1309ce003430a84e7065233d200cc61502f6398c5c48019062e0222038ccd10af5019600785390b76161c0148351084600140908087072a3a6411f829700ca165c3148d2d0b9227944fe4065838616ac204801f0225003e1a88005001e01c4043807f005201c4090800506a2003c0438395047e3a641628065084634b43368341086e01e44fe88b701e6187c3ff87990a2e0b1a03cc395000a0a94089829306de06b47204071801e01941a8800500f202f403886c3082e398c0684071800a0d4400780bd00f2398c03885c109ae14bc18b85af1c3e0222038c079000a0d4400780bd1cc6019403880d105ba1aaa068c54b084618943368799015220e428b816481132d3467a4071811201e40028351001e02f403885d302e60dbc24a81bf008203b404840bd8292135c2524089801e01941a8854b0846001428585330a5e135c252861f0cda02f41a0840f011101c603c800f00ca0d442a58423000a123c085811700e2142c299852f09ae129430f866d017a116c044c41308de1a9203cc00f00ca00a41a8800510a61b0c03c8cd1093a174c29780d309ae06fc34b407980fe1b0c00282e10af6135c29781491a7a08240df800302cd003e032802906a2001419f853d099e14ec03c800f0242214c361808b0072116c30b8089093212540cc83ef073a174c1a1800703ae07d4305816f0c76013c089408b8fb209f417140898052003c42986c30242022c03c853f0a76133c1a884430b2a00e400381d50272082409881550b8a05b41028cd1009e2964257400f8aba0d4403c802901160c0c19f8065000a003c28585c30b8a0344044810b0932067422d408986a20cfc2ae802901160194007850b0b86171406880890a7a152c00281530316122404a894b0d49062e04b816f03dd054e1a8833f0aba00a40458065001e142c2e185c501a2022403c8303000a062c257861b02a6067630b8aa70d2a2ba20a9c23f0a96108c3cc80bd076a338c0a9418b847e142c2a5842307920fdc6b78153832603961658846811300141ca811704fa02241fe845a81a300a41a8854b0846001440683951d32045c11f80e507920ff41fb845b1ade0344356811303d634b2089c2af055a) (q (ReplayFast.packedGroup 6 0x86c6da831b0f7e1eba07ac01d0f4636d407a831b0f7e214a07acdb51606086c1f387890c2e1774252828701ea07d45e789231b96187c20d401d8f461e646da84a502060c6c42987b50c6607443e38533057a04c40bd8211003a31d2081c4a508560bbc58086890eea271418940f38cd632c43ba85df15a103363ca80030f3e1e2428c85510442086c3c784a5062610bc12e866b0eea24ac3be806f0dfe03343cc861707e62e240fa82dd03aa0df410140cd84361464217855104ba19ac3ba892b0efa1bfc03783df07ba25045b783b106ae0c1c012852b07f20cd2059c3df08560bcc28c85510c8607a43b082f70ff902be6d686a4812b165c03d82410d49021e68c868104721a0a03dc62f033d000e04a800300f209fc04380af00f632fa057c095000605bc043807904fe32fa043c003000a2b0c04a86b30f12045c04383fd0fa21104258834913222c5c1ba4087812a1e24359811705c202543cf8003010e045403c4087855a1acc3c4807904fe0a1408b87e5000a1e8c0368117002226440b48219102a092c40940798d6634d408986b305b5015635982de8063054c3cf400380061e92017c6310341000e04a820f00060254359879f005e1e8c13981a70062081474c82e10b36013c3ec80870d560ed4248849311f2015409380af043a204c15f87990c2e0e9c2fd8078815f1e7c3dc87af0f621ed40e78649057e17ac3cc837915d501e630086a680ab1acc2e886ab07820b2a018c6b30aee3a64090402f80060254359879f005e01540188265015e045c668812700f21aac2c385a30b4202cc31886a90c8a2b2427a876e816703341e480b2819b1f343c940b384ca1b5c059866d0f3101e6668811704ca0ed42478491169e02cc03c8a6a81672d3c2a885190dae1e6430b80cd096a03843d787b1039e19246c083cd0eea0de44ae83a2815f000c0b6809480631a5c01840558d6615dc018c2e1022e0482017c6b30fb20b82001c79f012a1acc1528113023200bc08780310ab2099400187a304e6069c1b782750c3e12d4256858708461e4c3248669119a1dba001c10f006209943cf8559005e02540898119055a0abc1a382a50d661464001810307920fdc1fa83ef0f320ae415f87b480071e7c69a82930232000c4de80b3015e0cec20a8383095612b44b1857e8063043c01780950226046415782ad068e0a94359805504e60dbc13a84af095a1a6c34f8593001e0b242bd866d00620fdc09040319a6a03cc08c801f06461ab430c803103520d040b884110256059a02ac02f012a044c08c8347054a1acc3cf87a30a3215440cd8d35047e09ec08183ef00aa1e3a081c6311cea35fc257842306ae19ac3bb87510b66161c081419b8f4604643cf8d35047e09ec104410f805e02540898119055a0d1c15286b303361e8c1b78275095a043c2c9844683370c64045806d024100be04a811302320abc1568347054a1e7c35983b507821a8c01780b3056a000c3d1836f0ba201f4064c19b0f1101f635682ab06aa00e2001cd35052608fc5a7800300fa29ac10e80c880fb08745e740038ab22d3c08c83050f320c8c03e87b114520ccc456830f07f60dac01180030e250cce47c86cf0f690c8e08c8332860b14645a7830508621ee413c8128856b025408986b31a6a08fc1da8119068e0a943cf827b04120ad43d1420986461e3a079c1190412101c1b780f286670ff458b4323969e1e4c3248a6b16b209e61e48b1684132d3c6c3805510061fec3ff879907b209e202ac0cb0f3100be04a86b3068e022c65f809502261acc69a82af01161a7435186a1076a04641a382a506321e8c1b7807f0ba203cc007802f07fa1d5c104402f8502186420386ad005e135c4b1853b00a90c6669a828101162d3c08c812113222c5c1fe83190ff61ffc4168798863308645ac8125102a20b440741698f7205a437f40cd8c5e32442d1815d01990b7e3ec826b05bd013e2cd807e800712c402781710a5610fc0b380030071069e285850f034d0b2e34584c2856b0dbc1e086a305690a9e31786570b3a1a9a117c27b0d6608ba076c3c1068102563ca809501da236411084410a6a0ff41bb878e81db1e5411280ec835b185c35e40ed8f121e546da809507fa185c5538c15074e025c3368c7b093e123c32b85a10d561a940df8cf7129605c40d681aa812b1e5411282a7158611ac3c4822101da0ebc037809481db0a9c00287a30f3e1e543cc82250f12086c19186fe812b086c5c980ed01290a2614486b517b10a9e3ca88d906321e643d282cb07ee0ed43ca879f056e0ccc3d18417054e1e5a199c79f0f2a0adc1658db50c620fdc1da84e50f2e0bb445682d10c3e0cca15bc25b0ab2147417482b70bb22b3468b433388621e7c25a850d15fe1c3a165c7a50f2a1e7c165806f0c420adc0c3878f03a208b463d832b93221e5a165c2cb0f46105c1958b4f0f2e0ade28e82e9056e0b1a165cb4f04421e3c165810b13221e5c41685b50436203c0998cfb03dd0cae1b480b919660c342cb40a58b2e0292193cba70cd10c66134879f0f2a0c641d7831d80de1a32153c369054e2f7a18cc799044a0c7420b87a30f120c640378323879e18845f98b0a86331e945a7831904ba10c418f83cf05990c7611287890f320c743d2806f079e188418c825d08620a0c18f87a30646152c0c986fd1b69) (ReplayFast.packedGroup 6 0x35243cc4167803a025400887910c4609f40f7810901ca1ac40188141000622b449b895505b20f7c14b82a50c8620d43af81cf1c29050604a828f003904a6084801110620504094864282830f7c1f388010de61ffa09ac0fd049104a63b088d71c361fec152826b05b102563c780951b7502be10c8718814b004440a406f800218bc00e80030d6214a42cb80a51a1e0a7c2e682e106e6037c34982af12c6397435283b908f1000630f879f0a1e04a4000800300de1e94735805280df000c3cf801d000201bc09480af0f46154c3d2879f0a1e000c3d1801d0c3e04ac1f5888516dd04ae13e801f148a1eda00fc42b003d02be35880e50c3e143c09583eb015d04c64eb840c82571ac4072861f0a1e12d43e1855904ca10bc57f866a81cb09f416d80e505c504a600e828f00dd049e1f5892681cb0434089406f842e000630f879f0a1e049c00e80e500de0c2c001812b0f46154c00083e706fa04c43af8761026623444c48ad7139a02cc0298865025221c2059c27d03dd0006001812b0f461e7c2a9801d0022187c287812701ca01bc1858857000202cc029884b0792185c55381290b2a30546754001803a000c3cf827d03de04cc09883df0002212a095c01d0c3e1e7c287812701ca01bc001828b0f2e0f9c0574129800618c41f985431a8211cc0ce834b08b1049e072801d04fe2de4043c08705b504462ac813081cb1e3c04ac01d011f08641628106810f377c089406f8f3e12d400e8003011e02543d185530a1a187c037808701660394099811116de014c3b0886513122fec3e441118f3e000c00e808f012a1e8c037808701ca04cc1e481110c2e2a9c5c483908223000c3cf801d011e02543d1806f010e02cc3cc40e58166154c0128c7d026225741e483d50eea37bc4aa886510e2255c5538069072102ce30f850d07be02be02987a4810f00740018b791586184413f88f51aba3a2c043406f8f3e000c04a806f0f4502563cf801d004a004425a86b10a66398c20481330b3617342a5850f0c3e26d4392408f804a0044084807b0f46154c037827d03de025c09983c9026101be037878e80f71ac429980cf05c101be2a98135006a04c2029c55904ca10bc0c9401f87be04a200ec79501660074001879f1b6a014c00f82250f12071c28c855304b203e4047821b00de204c1f3893f0b721d3c3aa879912561cbc1be8ab5154e2d3c21183f30a1225541d3406f80de074469783d50c420a5c268401f8f46236402980030f3e36d400e801f011e0254095807a812b07444548d2f045a0af459a407b8f3e000c00e80b304b236d4029801f00f61e6430b8aa70762039428e83e7085e2ffc0c98cab07e62d3a03dc79f000600740598db500a6007c1ef83b101ca147415f401f95861abc04785290b2e01ec0f080a51a1e0dcc00f88a91185023e0a0879680a708943c480950b5a36d4059801d00061e7c01280530d9602bc317852b011e1e6430b87c107fe04bc61c841f190233ac26d84590cb22eb40bc84f90d49023e057852b004a0e340b381270c0617bc32d80e519da02dc047897c815f14642a98259096a02bc3cc861707fe04440a9caa71955014e0128db5012a02cc00e80030f3e2b0c30881530c5e14ac0b387990f820ffc4ab812f154e2d5c61c841f1902014c2e3834082cf18bc28c855304b203e421683df0436059c2ec85db0c422f84172806f0dc1059e28c84d10c860a5c3b487670e5e1d4424284690581054e30880250f3e154c05787990f820ffc4ab8aa70732248c16781f500d204cc16683d5026102be30f84b50a320f7c5ed8b6e812b23643cf8003003a02cc6da80950f46047c3cc80af025715643d2411f804a14cc30b86f30f820ffc61c841f1902047c22c8179007a0db44f5869308123a1a057c0250f4614cc07c842d025622a434640958f46236435786110a66009404a87990de60ffc5538b57074e30e46bd811e812b1abc3088ac3015e152c33f81530c5e165c0c7809482a70f7c25a850f0c3e249a057c3df015d04ae1ef850f0c3e190c3b0876917661cbc172848706ae03ea057c0250d5e2b0c29981791cc604cc098862f0b2e057c095807b0a9202ba098c50f0c3e2af2095c65b0b2e01ec2a487d3055103ee19b86f50661033e50b840881671e540598db50c222dfc37b40b38f2a23643d2879f0006007405987a30f2a36d409887990c2e2a9c06788550f3e000c00e80b30f461e546da81310f322a9c30b825b0ab21e5c07d851d07ce050437f83090c5e14a42cb862109fe04ac0998bec82630f7c15b842b0f8a1dbc3ba8a77125604c428784dc82630f7c2cb8797004a063c4548b4f17c504ae32185d714d102ce0598268822b015c08a40b3800600743cf8553016608840e3878f02562a9c30b821b0262033e37983ff13ea0e9c49180cf1a9104c655380fb0dfe18841c9879682571e94093c79907be08843c785190aa6096c15b842b09e2086c09480f300de205c30f811985ca286440940b38f3e211c17980b30f3204543fe8617154e1bdc11f82710c9229ac1e483a7182a033c04b41158a32154c32e8135006a0b9a087c6f307fe033c1d340fb8c2e0fcc72b8215194d00763ca801d020636d2050c0fb0142035a081c611051103d61758bb2803b1e54112801d0f49033625285a6803b1e54001879f019a1e8c00e80f50a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x2763cf80710ab2016400082ed08020094132871713720b94566407180e21e8a03ec0590d860014000836900fe0b2400783fb0d2614e456284a71aee041412a847c80eb0bc436183690a9e01fc1648e5305c2003c2cc84ad01e20b0a039caa7182901c603880598f46050c03a805900e601f43cf826500022f9c3bc872f085e18743238e89013a0fac38f821d00a60e6c47483d308be02d407a884d10261bc40558ab3000d03d672988c9102d02d64258e531029027603e82c50f3e09940008be70eea2574217861d0c8e3a242ac809d016a035c380871881af2a9c30b800101ae1ed40cd884c81af185c0bc87b907e218d41dd8307074102d63cf826500022f9c3b788d10c3a1e1204ec0010f3e1edc42580a50a66318c38081330e4a05e203ec799012a01f43c440958f3e09940008be70ef21cbc217861d0c8e3a2411283eb0e3e20e41cd88e9121a20f203ec42f00021874132879f0c8e3a24330811f1072291405b81d31cae27cc42683c9186d01ce0008073010e049c0a04073828601644aa800100ea1e640438e7d0f8601cc008882102ce2a9c380819b10e101ce00087c300222084553870110e2150c1f983a9182a0d2c049845900d2103c45682cf1cc60c2c421405980ea000402c807304ca0212039c79f00ea000430e805900ba0bf40d4821d00fa01cc42b8e53104101f602c80010f3e01d410e807d01ee10b402e86750c3a0bf404081a907be0e340a1850f0c861d7c3b0876911a2231407a872f163e10941f0848506f2117c04a881308160c2c190884c812b0d5c0008533012a20840e8809d166e21c204ec0010f3e1d041ae858d04ad025635f8c490baa0b6c29c81c30b5501f63cf80750002187402c805d05fa06a40a1827f10ae03dc216805d0cea09fc4388533043a20840e88b370402318426488ac80b31e243cf8075012a09940008be70ede24bc375861d07be014c285839b0b0a10b43238e890352050c05a80010c8e357402c878700fa1bfa02cc3d31aba213400381d7126e0e1c03486e912c60164475804101d20b6203ec1ef1aba00040128165013a1e1c45682d913320a5c4cd869106da161c03e85ce816b00043cf83df00ea09941cd8585085a18743238e890352004405a881702de204a05ac14300ea10b4000861d04ca1e7c3238e890b0a0f7c1cd81a904ce2f9c3b786eb0f2e027608c83f918d620aa04ac1a90f4a025405a408d84fe1e9203ac08d07d6050c03a827d0f3e068410381110a5209f40f788ad03ae07cc10e879102ee394c0d38a46811b050c03a808d034209f40f78c7704fa07bc09980010f3e1edc45681090dee004405281d705b217cc380885b00d2258c048805913360f2404e81110dd20b0a03ac08d0342050c3cc8a4501ae0004323861d0f3e08fc4dc876f125e14a40878789044a214c13886370156058c0bb8d33000e01d46e7410f800218743cf823f13721dd449587cf0f2e2a9c30b810e81af291404fc79f0a1e12d430b80010ab208fc1cd83c902a5023600081a10c8e1e7c2ac861d02863424137850b0a1e14743b7892f035209f4046821d01061e4431b81631aba394c0bb8c1f1099023600083df0f3e06842ac86470856050c30e8d090a1e1474137876f035209f41c6892f03de04cc26982e50ef21cbc3308c0d013e394c0468790813f09f46ae83d30f6a21340038109126e01a41c381d7033e0b62046c27d03de000445681d703e617c42f786e9011a1ee418385231862161c04f8b950f6102360008109004a13ec16c8999011a010416189bd03fe02b406b835308a506a63a28000834f01d418441a18002021c0d08140824f1e7c28780010c3a12d409341a18f3e143c000861d096a049c3c48143010e1e9413e86bf0485067e02c89630dd2347a0a1c78f044608640a141698c861e7c2878e53069d051e3e585cc80271e1c1688013143103d6214855b01e9050e0ef8dc0828301cc3d2412b8c3a0dec1638df50ebd02563cf80010c3a33a2043c00100661e5202bc6310cb211cc354401d8d62021a000c001012a195400e404980ae00d418f4045894a09ec34b82e3054a044c36480450092050c29f828c81e70d1c54a406f89e625f2025c40f0361011e1408242803f1adc34140039a121e62000c79f0282011c3d18553006204ac00e8001012a05a4001806f0f4a09946f787750ef224ac397801f009601343d783e910250136311821d06fa1ed2025c77d00961ebc40b881507d62434474404b8a561df4311821d1a22014c3dc83c911920c1c1bf847315d62d4c22c401f8572007c31187ae808f025400e80010c5e1ac41e985970a520a7c2e68d0f0ba6135c0c580df009a012c52984bf05c605ec184814703da011c003406f82560074000809502d21e7c0a0800300de1e8c01885530f4a09942178def0eea24ac3be80f302f2063c30b8aa703362d3c1be884c83370fcc34a8c15012e13a4475418f902a212c3118e9082f3059c42d816f87f20466012852b02ca025a079c3df07ba007c079862302322d3a0b3c52b02ca1bca037c01d00021ac42cb85291a1e174c0c5804d00dd04ae00e8001012a05a43cf81410006039435887a30062154c0b387910c461e9410e812a81bb1e6406e879282d30d1c69941678f3e007404a80e50d621e8c2a9803104fa000c0088d5d0f22188c0b3801f1246) (ReplayFast.packedGroup 6 0xc60148003000202ac32380590b5a00c430e879f0aa600d4367864314d61d8411f878d01b900d605e800280530004055864700b218743cf803500060fb43c4800307ce0f24014830f00c602ac02c85ad00a2099400183e700c6045c00883d9079200a402c85ad015619842be80010c8e00c43cf8ac90eea257402980d90b0e1e043fc88170dda0acc25982e500da0e943ac82d9037619b2029c063002202543cf80010156191c02c8ac90eea25742d68003061e00a41e483e700a20f6433082930f021fe440b82b305ca397403683a51336027c3364051822e110c23d80c31cba089c41f8c8704d6014406a40298006018c00080ab0c8e016430e879f005200d65a28a6a80530fb41f18801062a1eda001c0350006185c00080ab0c8e187402c879f005201265078a6a8053012401a800301560f2403382650792018c0148035000601240298617000202ac32380590b5a00c430e879f0aa62b243b7892f011636341ed821d046e205c1bf891b096632aa045c0290f11019e55381ac80a70e340f180ab00b2019c05a8265049e038407f4049806a018c0018001015601642d680310c3a1e7c024808b00a609f4522408b871a0fac1ea80d6800700d401480630006212c3db8049046e01c610e88148093000402c879f015634c40454003800201642d6879f0aa600c405580030f2e02ac024823f04ca1f640388237019101c600080ab0c8e0164045892f153a2b7a024c0010156191c30e879f00b2283453540358052018c02480b7006a034c03840b788321ffa038c0ab07f62d1400080ab0c8e01643cf8ac902421dbc3ba878f05aa23444ae8299056617d430482e5075100d60558b45000202ac32380590c3a1e7c53580350f1d01260148063000202ac323861d00b21e7c0388a6b009201944254071968a02aa024c0010156191c02c861d0f3e29ac090878f1caa088c4b7856c8053018c02480b70c2e02ac02c85ad00621e7c2a98aa700e200a4008879f00b2154c2d68031000202ac30b8aa700e2204c1c680810cc211fc72c88270e02060c06b407187fe059c03884b504ca32aa06cc79f000202ac323805915921dbc497861d153a172205bc063000201642d6879f0aa600c40558003016d02563cf8001015621b402c40038c8e1874001404980c60364024809481b304943ff40498a2a0004055864700b216b4018861d0f3e01240298a6b00e209843ff4049800202ac323879f00b2154c1ea879700e209946f7842f090201240978802812b018c3cf80590aa6000430e85ad006202ac3238095016f045c19540959a120c544004063800202ac32380590b5a00c430e879f0aa6018c06c80950f120fb411286cf03d6190c535882508461d8411f826113121ff430b81d308c207dc172879c812b0364187809501561984078861707fa2a9c4f986950da6074c05b81ee81e302ac000879f0f1e09842f1821280c7025400080ab0c8e01642d680310c3a1e7c2a98dc101e21e2406c861701ea0894031883903d629ac1fd8423047e260c6034063879236341ed883d06fe091c1cc8007175e018a07ac38d015601642d680310002162c03380b5103209946c683db029a20f2078cdc1012a0004055864700b21e7c06c838d0c2e0ff455380730546025c36983a918f609941728ac900ce1dd40ae895d1bb204cc6dc83b1107103663f4800081a702ac000879f1caa1e3a04ac0010156191c33080590b5a00c430e879f0aa6342408a878f0f32185c06980d90f120f9c1c987cf044a025436781eb14d61d84138842313121184172815481b302ac3cf80590cc204543c78553000218742d680310c8e34243cc861701a61e2411283eb107207ac5358423047e2bcc5bb883d0e022042069c0ab0f3e016433081150f1e154c000861d0b5a00c43238d090f32185c37b879f00b2154c05580010c3a16b401886471a121e6433081150f1e2a9c30b823f021e2b246e580b70eea0f240e9895d07521fd40fa40b984fe14dc40a40ab8f4a02ac3088a8b010d02d6000861d0f3e01642d680310c861d9c3a887611312154c2c584b505f502ae3c0878f000200cc0838dba813f05740c8859f0389019e000864700b21e7c564877512ba154c2c584b50a1a019c5db409d8c8e2c44348845f0b0e1b1a045c79f00b21434000858b0aa61cd43a5876f18fe068c51b407d944e036473681c10b5101c608486f280b31e8c3cf80710ab2198402c8001013a027c361807d0c3a36340458265146e0e6c3b78775125e24ac321821d0a16147440987650a22051a03ec09f028602ac3cc861700f902ae3cf80710002022c132809f013a01640a183e5073601d2045c059013e050c361808a813f08d404ec7890f3e01c4000809d00b2050c361808b04ca26e43b7892f0c3a045c74c82970b92161c03f80ab013e1e62055c0010c3a1e7c038826508620a0c3cb409f8c2e0ff40398096813b1e24038866100b2050c04e809f0f32185c1fe89f3154e29140e980b70da5027e03880010c3a1e7c2ac8143071a32d441c851d05d20b1c3b0898911ae13543688a36813b027400080710c8e1e7c2ac805905da034c20080b9004a09943cc8cb5060e1c5c218883d05ca0f3c1bd8326813b1e7c28784b500e2156402c8143013a02ac3cc861707fa027c553887481571e7c28780010c3a0e3465a8d3f1071)) (q (ReplayFast.packedGroup 6 0x5dc0ef809d02de05ac06b854b12720b9407a827d002e20544108bcf1bc61eba00bc177013605a404e80d701ea09f411f816f069a0b9403189390f4a10bc02c8b3f039207540eb800702a2005c026818b0f45007e5bc805f012a0a1468c805f012a0a14073801e8207155c0c940a98c5e168c0b84033821e06e40f380630f320f7c30e816902ee040c04e816f02761fdc3d18701015220f403e88390a3e00cc1be41e79b8206e6087828f014d043e03187e9014e043c0dbc17702d7018c0acc181030a05640bd8006821f05bc2a5806300b205ac0bb809b02d2027406b82e500c624e4323826f0eea1a2468280f504fa01743c4406f813608fc132810f00dd05be04d809d02dd04360318798805b018c0bb81c5037200b40b98bf1067a0c0a07ec063038a06dc0dc40a793c21e3a016c14500c605dc0dc817b060100a6053802d021a03f44cd802880fb05a4295807c836f2fc40db406380c607da0b8c15d02e1018e03181d303cd018e3c4822300c506265bc8188815702ac3d141f793c2018a000cb4d000107ce67a8000803300640004199833200020f7c547000107b618b800083d31c8c000400b801600020f3c3970001078e213800083c31c2400041df8a8a00020edc7470001074e2368000839b1cec00041c98e1600020e3c7f10001071621d800083870ef40004145828a00020ddc65f000106260c480008373079c00041b5898a00020d9c5b7000106c614d800082a3054400041ad848a00020d5c20b000106a6118800081cf039c000405f80be00020d3c3450001068e0fe80008343172c000419f871600020cece850001066e2b880008323157c0004187873e00020c2ce1f0001060637d800082fb2424000417b8b5e00020bcc5e7000105de292800082e324a4000416f953e00020b4c4b90001059e2d2800082cb358c000416383f200020afcd5f0001055e17c800082ab2c7400041538aca00020a7cd93000105366f98000829727240004149919e00020a3cbeb000105066858000827f23dc000413b8ec6000209cc583000104de0a78000825f34f400041279ab20002091ca490001047e6778000822b2eac0004111934e0002087c9810001042e64d8000820f324c00041039a96000207fc733000103e6377800081eb2f4c00040f188ee0002070c9510001000e00184b681bb157400040d98ac6000206bc4e70001034e09d8000819b052c00040c98a5a0002061c56b000102fe2ba8000817b137c00040bb85fe000205bc4e3000102d62758000815f141c00040ab8a5e000204fc569000102760a480008137185400040958c1a0002045c2f50001021e298800080e3184c0004067800209f45e940638f1e000425c86130a4a297470f838e80ab0004292843b039205ea028c55704ca28da020c7fb006b0a9402a403386b20c42001c4c70003010401a8001000600cc112825d01f210bc3c48be70ef21cbc028831c80b301c43db4003800608840204051806a21a4000404180821e52001c04100060c4c04340418006014411182c500061954057878e806b00d4020879880a70dd425640418082019c02987d900b2014c3ec80030502019c03180111aca1e2436082231015018e0458d2c80a700d43cc804100c6014a039c64715be14ac04e405380e610c40008053008218743cf8035000602543d186c302421b8c6b28793047e2e8c1418775125602dc04d83e5044605a204dc6c31aca1eb406582c9020a06ac3e3409588620004323861d0f3e14642a8866303d604843b780650dae34c44b74073800601040298789044632fc40580bf1d2d014e02980678082018e001865480a7010408b805300b31e3c00180ca80a70254020c0010fd200d602c800300021e7c01a83fb00a6009428a80410c8e019c039806315921dbc04384a50de631ec69884e8810f36d43fe4073800603343c740678a2a061a020c0010a2a000c0198041108e110429a86c5000e055c419405380a609a2031c063027e2e5c3fd406384ba0aea01ac0590b5a000c3cf806707fa361c01a80870aa2370430b813d033a01cc553823f012e329c6558c7b024612d40ae40358002019c00883fd006a18a4031811700b2000c3cf80950c8e154404f87f90ffe02ac3fd87d704a20a740e7876f14d6279c40e88f1125e0f6404d83250b120602055c00303720b6472e899a813f023c03340958006045c04580111a59022e36087e480cf23640338795000636ec0da880b017e1b04220823b16fa1a12033c0670f2a000c0da40678002187402c879f0aa2191c00181210f1e02ec11181390f6209340e68e4d14d61dbc1e488f911e20dfc698815f1566019c2fa81db000e048c1d4406782be2acc0018001166e34bc3258297000e113c517813702f9018e0018281012901663d1800300b2019c04580630ce236d400186711045018e045806707fa000c3d180631b6a185c252819d00e62a9c1d3883f0ae605c400781b308ba14a204ac10b0185022e00187bf00b23702033c05910a61e2400180630f7e087a031c79500b31e8c029801113c2000c2e0878e80a736ec00181b50f1d014632a878e80931b6c0034041908e040c3fe403198c22cda014c041030a08ca001c029000202ac32380590c3a1e7c0188617009200a4018806300060c3c1e483e707da1e2401ac617002227cc26086091799) (ReplayFast.packedGroup 6 0x77c04e8087001a10bc04d80150f6e1ee43d88ba30eea1a240fa81950c0e0b9406b4015801a004c0ef81550035004e04e809b17da0052002c7a5000600342178009061a228c009841d080a048401487ad0f72098c6278585000a2a3431980f30a2619243d187b113d60ac408380488053000c21780f70446016c40183d10cea0dec34488c515a61cb43b087fb11d22dbc32d845f0f461ac407740138006003421780091b12228c090801304ca00ac3d187890006004c132830d0446200c1eb80288057000c289810280530d1c31981ad01161ac4618810705c2001c08e803f0db5002600487a480330744043809d00610026004809d0136041c5c480188037000c49c809d010e115c04d842f01ee016410e805d101e2f3c5d1825117522b4c3bd800512860b941bc86d5113a117c06b80c1032207bc2ff80990145005604e819c8013071c090800d085e021c20e8939002a313c0af8107000e07742648b37068e31840998008802b000c30f80870f5a017400a8265034a144c404802b01a6033400384c9010a0d1a00ac087038a02c40838c61000e077459b400d80ce1e9400d800d00221e4420087d9002a079404b40158006051400a87a3030600a410c87fa8053000c3ec826b010e009407e8408802b1d6c1b486c3086e360a006c0670f4a006c162878f024200a4130800d002a000c30f87d9052a191c01087a30a26155c2c58bb7146e0d5c3b78775125e24ac347864308be213a006c2230f6e110c006402d819200b2010c003010e0b2436180dd02020b8200dc0670066006c01087a50022000c21583df0c3e00dc3d185130aae064c0f58261025100de0848037047e000c012807b0b0a010410c8ad90dfd010656c8802806f042401b4021828a00ca00dc109007607ec052807101160ffc5e88c0f0036024404b8609180a01ac0108d9d02c22d5201dc1d314c900de00180c9006b009406782d88067019c10b402b820e057c00381dd18c21f1c59b803f10061b6c0418632805304841408087038a05cc630815b0c7a04d416c40178bfe17bc0784013835a021c0e2810702e60444630800702b617e436d400d835a022c038818707560334602400984c6031a002c3df0ee60692001c00302aa00140d88002800b37040e18003802e000c004800d000a017c04a8169037605bc05f80d9005218bc23580a90026065c0158033000e05441a0843507821aa44618d3900a500ce02f8095175a0382015c09d02d20754062401380261d72014c0030012018c00b87e9001b1b0413f843d0052039c1a04009901a005c0018009001900a602f8095017e35a2006c00d031211ac317805f012a018c0b481770152059c668802b022600cc014814701b20d0421a83c1029a001c1c48d73035100ce0be803900461ae2015c46b0c5e017c35482a701d9002603180090fd100a606980f88013005c001800d0d82018c418800500be02540b481770f46059c0908117199e26440a380d90f0220543fc813910260d04407806107c6147c163800902f204ac40b4013886a0382006c6c100be025422482850d05000e001806302ee056400b8003001a214c0b7809b02ee05a404e80d7069a004c3598045033231840198560801b1e94001816f0a96187400b80630c8e00a465a8037102a204421881df01ea0034331880f047e09ec3d18775105a1a24409807d006a0204015403780c605dc10e81590f1100d604d809d02d205dc06b82e502de018c0a8807d006a06040c28df6806b1ee436b837b1b29003604d809d02d205dc06b806300ea07cc006814e8053000c04e816902ee005c031806710a60bb40bd81f28027165c294841700520da40a5819b00ed000e01a878f00061e940318831002e048408d8219022e1acc139881500aa1e8c03084310e1e1dd4344892b1c16242c40b8013102500d63d280630f1e32d4586878f0006098c0bb8063002e00d40908219022e049440a83e30862032c09687370d8607341ca8e9902f6034201ac6470f1e000c1318063002e00d43d18121043205140098401102a155c40b803708620dec1e78ad4806f018c08c8c4e806b005c3618bdf001e1d6c090403382260a9a016c6c306d202bc2ea400380062032014c0290bde05a42cb8417034e037a014c62f02d2165c20b818c8007005c001803300c620c4359803504e61e8c090804700521e9449a8797105a1e4a014c8011016010441687fe8007018c3f48033002e00a409080031a5a00b40318037014e1e8a01bc2c5021a005401687d902ee1b0c17081cd02f601b4184832f058600ec074803701a900b63ec817700c605a401681c50502011c16c86990086058c09f811f02ba13fc16182d70611000e3ec81771062018c0b488010ff2202c3ff87fb0c8e028407f882d0f461b0c17081cd02f60c04036830910060cbc1bd82c300061dbc6c089fd03e2152c2118591028e04541a085ef14ad000e14e81cf11e224bc45c8229172a05fc2c780030e9101b631a81db00d902863ec8b8f005a071416c815302c606fc1618437014100a600b803300c609ac0148121072a1e8c3c780a70f4903f615082d8814f20c432382610aae19943ba892b126a242c3cb402984d600a407e4033901a005c09087d9132100a60a9826b086e00a200bc033002e06dc42940339b82005e053828f014e026c019806302d2))) (q (q (ReplayFast.packedGroup 5 0x1c405d81e1004e05d42d540118f1e023c10b400d9b1a01943db40098bee0832002c7970003000428a800c800300240068011001a004c00180050002005400f8b79010e333c3c7803b07be01845b782190ed6203c48283ad0266318a00bc003067e012a000c003002e051400a858b0a26187c0028095010e00ec1ef8b6f0ebe1d9c468892f0ea2000412f806102f213ba000c003004a021c2c58513000a017c04a80db0ff20fe45ca87fb04da333c00c8c810ce611540ab833f082a02b44ea80010c8202da00cc003000a09b4012808700be02543438bcb142a0d5c63180bd01f5005e0018109000a0a140438034802b1e8c00180c9000a027c3c1401383a6003610b8009851e00163d28009000a1452004c0090026006400180050d661e6400a800d0ec22dbc1e486d7076a3a040898057005e17fc32b81b506810036006843111ae1c3c32a401580061e8c00a830d000a0b2400780168033004c00480030c8e0014006801b0f460084218801d0caa09941e286d703be00643d881830f5d007600184310a26191c31283e509b22dbc0f587610a9a1554462801c8043000c02c81d10366006402880211169008e09b87b0803b01741f28c510671006e002800301360644097807f038216aa009c0050026083c0904017800a0da401686b3001a013c164810b19a2030c01c84ad03fe11c200ac0050d660fd41da8e810226015c01786570682005c3d140138006005400986470012003400e801b00431b5c386401d801a06bc001800d000a00243238013002a007431289fd0ede1e3c4978223043201cc5a187af052e117c31c893b152a041c003401d80060f241fa801b96de0f143b08263118a1eb44018c51100100560098647000a003400a87a3005a0da4064826513fa1dbc497801b001e0b2200dc0030d861894253845f174a174a00ac0050f46032400a83290242008436e8cd0802b000c00283f5061a003401681211d260084618807f05260b4c0828cd113ba06f40e081d918be0dc411e40138012003421887988013004c00181c7061a001400a8009000a10fc35983fb033e022c0438141065a008c24581130d560d0429c8122802b000c00281e90f46071c186800d0c8e0024211878f04c6199c3b7892f15be0a5c1fd808b010e0cb424e849b05c100261fd8164800b1e9400281ab000a004400281d30f22000c0068005028a09940128087085e00246c4801b0f320f7c01587a31b1e1ac400a801d08ba033c20485fd0bee0a4c51280eb0479006e10c80da8013002400240158006004400e86b105260a442044009804a021c1fc817b13be001c0348092800b1e9400280090026) (ReplayFast.packedGroup 4 0xa3c00180110136000442b8627115620d2012c011051e000c00881df0136000442b8627106a0f9c3b8401f80022824483801380060044002882104fe000440980090a26189405c81df058e203c3b4864d0e0a1c5454082970d820b6a006c0110002077c41340098f46001400881a30f49001600180110012001404e81ed03be001c00d86250002003432a8813101e20b4052400d800600440ef80070c4a000400e805103061dd441388291256242a004c003001218940088001001a241c40981df101e1b3c32a400d800600440ef801303060032009c0030022077c323800104f6003414e801e801b08743d84009800600143d186c30036191c31280110002002448388130a2e02740ef80ab0c86203c3b0825111ae19945d1854b102a05242e680130169002600187a30036007413280210a2e009400180050d86004404d80010616027405581e1039a08743d8834100520f2447c800d08ce0e14129866d001100a60018625025a190c21184310ebe1edc478892f070208ac30181c8804b077c00840218002038a00fc715027a0032003c011030a02743d181a1000e07540e44005803610bc00283e7003a09940e58002803b1954008401b80ce004200cc11702d90056001830b11f20224006400f8d66044c1b781e30ba6003c13b40138006)) (q (ReplayFast.packedGroup 3 0x208402f8b7904fe068c53180e71a320d0400b85fd12d500263c880050012000c30f80110002002c359801516de1d8446b800f00261b3c02240138022026c10e87b1013a29b2007c011001a386c022400b800223cc02680210ec21da41ac88d70e5e002c57e801a8017004400d83b31bde008a004c0050f460024008809b00020274055814f001e081401e8027001607d2007c01305a6003a009c0f50021002600187a30c3e0004479801d0042145c748875f11a2000c00286b10c3e004400081df01ca02ac07f81310bbe372a002c01f001200140088001004a204c410801307c602e2012c01103be027401281ed0f32) (q (ReplayFast.packedGroup 2 0x2740f68799016601e408b823f045e001c30f80190862044c13c802a8003004404e8001117a1e92000c0030012001c008809d0166077c30f842f00020f9c00e80ff005500060018009000e004404e80b30a26187c000806f001a192457e8dcb0eea0f541ef892b109a049c0c74009800a004404d80091412) (ReplayFast.packedGroup 1 0x28605543468795002205540008003000a004404680788007000c00280110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483662 : (runProg 6 (evenMask 217) (s2483662,get4 s2483662 0) p2483662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  intro h3 h28 h58 h64 h74 h84 h88 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have good : Claims4 f s2483662 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4025,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1379,Z2267,(R u121 Z2940 121)⟩,⟨⟨Z546,Z4156,Z546,Z546⟩,Z1540,Z2440,Z3206⟩,⟨Z790,(R Z1760 u97 97),Z2642,Z3653⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),(R u121 Z2096 121),Z2803,Z3882⟩⟩,⟨⟨⟨Z185,Z4048,Z185,Z185⟩,(R u60 (R u28 Z1407 28) 60),Z2325,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z629,Z1581,Z2478,Z3256⟩,⟨(R u65 Z840 65),Z1852,Z2674,Z3719⟩,⟨Z1091,Z2154,Z2847,(R u3 Z3929 3)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4073,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1501,Z2367,(R u60 (R u28 Z3072 28) 60)⟩,⟨Z675,Z1603,(R u121 Z2529 121),Z3306⟩,⟨(R u84 Z901 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2738 101),Z3784⟩,⟨(R u71 Z1174 71),Z2219,Z2890,Z3956⟩⟩,⟨⟨⟨Z459,Z4135,Z459,Z459⟩,Z1518,Z2385,Z3158⟩,⟨(R u71 Z736 71),(R (R Z1657 u88 88) u92 92),Z2588,Z3564⟩,⟨Z954,Z2050,Z2783,Z3859⟩,⟨(R u121 Z1280 121),Z2236,(R u57 Z2924 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4030,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1386,(R Z2274 u124 124),(R u121 Z2944 121)⟩,⟨⟨Z579,Z4161,Z579,Z579⟩,Z1544,Z2462,Z3210⟩,⟨Z796,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2646,Z3663⟩,⟨Z1056,(R u121 Z2109 121),Z2808,(R u3 Z3895 3)⟩⟩,⟨⟨⟨Z284,Z4056,Z284,Z284⟩,Z1469,Z2340,(R u57 Z3012 57)⟩,⟨Z637,Z1585,Z2483,Z3260⟩,⟨(R u65 Z849 65),Z1859,(R u84 Z2680 84),Z3758⟩,⟨Z1119,(R Z2167 u74 74),(R Z2856 u103 103),Z3939⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4078,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1505,Z2371,(R u57 Z3112 57)⟩,⟨Z687,Z1609,Z2544,(R Z3315 u124 124)⟩,⟨(R u84 Z905 84),(R u101 Z1934 101),Z2748,Z3820⟩,⟨Z1235,Z2223,Z2902,Z3962⟩⟩,⟨⟨⟨Z523,Z4140,Z523,Z523⟩,Z1528,Z2411,(R Z3183 u58 58)⟩,⟨(R u71 Z745 71),Z1726,Z2592,Z3570⟩,⟨(R u84 Z999 84),Z2054,Z2790,Z3863⟩,⟨Z1305,Z2241,(R u57 Z2928 57),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4035,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1390 u92 92),(R u101 Z2307 101),(R u121 Z2979 121)⟩,⟨(R (R Z595 u74 74) u92 92),Z1550,Z2468,(R Z3233 u64 64)⟩,⟨Z800,(R Z1839 u35 35),Z2650,Z3707⟩,⟨Z1064,Z2132,Z2833,(R u3 Z3905 3)⟩⟩,⟨⟨⟨Z289,Z4060,Z289,Z289⟩,Z1487,Z2348,(R u121 Z3037 121)⟩,⟨(R Z647 u69 69),Z1590,Z2487,Z3292⟩,⟨Z859,Z1867,(R u84 Z2689 84),Z3763⟩,⟨(R Z1124 u88 88),(R Z2191 u35 35),Z2865,Z3944⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4108,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1510,Z2375,(R u121 Z3136 121)⟩,⟨Z698,(R Z1630 u64 64),(R Z2565 u58 58),Z3333⟩,⟨Z910,(R u101 Z1939 101),Z2764,Z3829⟩,⟨(R u121 Z1265 121),Z2227,(R Z2909 u88 88),Z3968⟩⟩,⟨⟨⟨Z531,Z4145,Z531,Z531⟩,Z1532,Z2418,Z3195⟩,⟨(R u71 Z751 71),Z1750,(R Z2616 u19 19),Z3589⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R Z2058 u103 103),Z2794,Z3874⟩,⟨(R Z1336 u92 92),Z2251,(R u121 Z2932 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u84 Z181 84),Z4043,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u60 (R u28 Z1398 28) 60),(R u101 Z2316 101),(R Z2998 u124 124)⟩,⟨Z599,Z1557,Z2474,Z3246⟩,⟨Z804,Z1845,(R u60 Z2658 60),Z3713⟩,⟨(R Z1074 u69 69),(R Z2142 u58 58),Z2839,(R u3 Z3921 3)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4067,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1497,Z2361,(R u121 Z3041 121)⟩,⟨Z653,Z1595,(R u121 Z2516 121),Z3299⟩,⟨(R u84 Z892 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2729 101),Z3778⟩,⟨(R u71 Z1167 71),Z2203,(R Z2885 u64 64),Z3952⟩⟩,⟨⟨⟨(R Z436 u74 74),Z4113,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1514,Z2379,(R u121 Z3143 121)⟩,⟨Z702,(R (R Z1653 u88 88) u92 92),Z2573,Z3420⟩,⟨(R u84 Z947 84),Z2028,Z2771,Z3837⟩,⟨(R u121 Z1274 121),(R u60 Z2231 60),(R u57 Z2920 57),Z3975⟩⟩,⟨⟨⟨(R Z540 u67 67),Z4149,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1536,(R Z2430 u103 103),Z3202⟩,⟨Z774,Z1754,Z2633,Z3619⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z2064,Z2798,Z3878⟩,⟨(R (R Z1340 u74 74) u92 92),Z2258,(R u121 Z2936 121),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1381,(R Z2270 u124 124),(R u121 Z2941 121)⟩,⟨⟨(R u28 Z558 28),Z4157,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1541,(R Z2456 u64 64),Z3207⟩,⟨Z791,(R Z1761 u97 97),Z2643,Z3656⟩,⟨Z1050,(R u121 Z2100 121),Z2804,Z3883⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4049,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u60 (R u28 Z1410 28) 60),Z2329,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z631,Z1582,Z2479,Z3257⟩,⟨(R u65 Z843 65),Z1855,Z2676,Z3722⟩,⟨Z1094,Z2164,Z2850,(R u3 Z3931 3)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4074,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1502,Z2368,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨Z678,Z1605,(R u121 Z2532 121),Z3310⟩,⟨(R u84 Z902 84),(R u37 Z1906 37),(R u101 Z2740 101),Z3786⟩,⟨(R u71 Z1175 71),Z2220,Z2896,Z3958⟩⟩,⟨⟨⟨(R (R Z464 u2 2) u9 9),Z4136,(R (R Z464 u2 2) u9 9),(R (R Z464 u2 2) u9 9)⟩,Z1519,Z2388,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u71 Z739 71),(R (R Z1658 u88 88) u92 92),Z2589,Z3566⟩,⟨Z958,Z2051,Z2784,Z3860⟩,⟨Z1288,(R u60 Z2237 60),(R u57 Z2925 57),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1387,(R Z2275 u124 124),(R u121 Z2945 121)⟩,⟨⟨Z581,Z4163,Z581,Z581⟩,Z1545,Z2463,Z3211⟩,⟨Z797,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2647,Z3670⟩,⟨Z1058,(R Z2112 u97 97),Z2811,(R u3 Z3897 3)⟩⟩,⟨⟨⟨Z285,Z4057,Z285,Z285⟩,Z1470,Z2341,(R u57 Z3013 57)⟩,⟨Z638,Z1586,Z2484,Z3261⟩,⟨(R u65 Z851 65),Z1861,(R u84 Z2683 84),Z3759⟩,⟨Z1120,(R Z2168 u74 74),(R Z2858 u103 103),Z3941⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4105,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1506,Z2372,(R u57 Z3116 57)⟩,⟨Z688,(R u28 Z1611 28),Z2557,(R Z3316 u124 124)⟩,⟨(R u84 Z906 84),(R u101 Z1936 101),Z2753,Z3826⟩,⟨(R u57 Z1239 57),Z2224,Z2906,Z3963⟩⟩,⟨⟨⟨Z525,Z4141,Z525,Z525⟩,Z1529,Z2412,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u71 Z746 71),Z1729,Z2593,Z3572⟩,⟨(R u84 Z1000 84),Z2055,Z2791,Z3864⟩,⟨(R Z1313 u58 58),(R u60 Z2242 60),(R (R u57 Z2929 57) u58 58),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4038,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1391 u92 92),(R u101 Z2310 101),(R u121 Z2980 121)⟩,⟨(R (R Z596 u74 74) u92 92),Z1551,Z2470,(R Z3234 u64 64)⟩,⟨Z801,(R (R Z1842 u4 4) u35 35),(R u60 Z2652 60),Z3708⟩,⟨(R Z1070 u69 69),(R Z2138 u58 58),Z2834,(R u3 Z3907 3)⟩⟩,⟨⟨⟨Z290,Z4061,Z290,Z290⟩,Z1494,Z2356,(R u121 Z3038 121)⟩,⟨(R Z649 u69 69),Z1591,Z2488,Z3293⟩,⟨Z864,Z1868,(R u84 Z2692 84),Z3767⟩,⟨(R Z1125 u88 88),(R Z2193 u11 11),(R Z2880 u64 64),Z3945⟩⟩,⟨⟨⟨(R u65 Z427 65),Z4109,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1511,Z2376,(R u121 Z3137 121)⟩,⟨(R Z699 u74 74),Z1635,(R Z2566 u58 58),Z3337⟩,⟨Z915,(R u101 Z1940 101),Z2766,Z3830⟩,⟨(R u121 Z1268 121),Z2228,(R Z2910 u88 88),Z3971⟩⟩,⟨⟨⟨Z532,Z4146,Z532,Z532⟩,Z1533,Z2420,Z3198⟩,⟨Z754,Z1751,(R (R Z2618 u19 19) u35 35),Z3596⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),(R Z2059 u103 103),Z2795,Z3875⟩,⟨(R (R Z1337 u74 74) u92 92),Z2253,(R u121 Z2933 121),Z4013⟩⟩⟩,⟨⟨⟨⟨Z182,Z4044,Z182,Z182⟩,(R u60 (R u28 Z1401 28) 60),(R u101 Z2317 101),Z2999⟩,⟨Z609,Z1560,Z2475,Z3252⟩,⟨Z805,Z1846,Z2659,Z3715⟩,⟨(R Z1075 u69 69),(R Z2143 u58 58),Z2841,(R u3 Z3923 3)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4070,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1498,Z2362,(R Z3050 u124 124)⟩,⟨Z659,Z1597,(R u121 Z2519 121),Z3300⟩,⟨(R u84 Z894 84),(R u101 Z1891 101),(R u101 Z2732 101),Z3780⟩,⟨(R u71 Z1169 71),Z2214,Z2886,Z3953⟩⟩,⟨⟨⟨Z452,Z4132,Z452,Z452⟩,Z1515,Z2380,(R u121 Z3144 121)⟩,⟨(R Z703 u74 74),(R (R Z1654 u88 88) u92 92),Z2578,Z3437⟩,⟨(R u84 Z948 84),(R (R Z2033 u8 8) u39 39),Z2772,Z3840⟩,⟨(R u121 Z1276 121),(R u60 Z2233 60),(R u57 Z2921 57),Z3976⟩⟩,⟨⟨⟨(R Z541 u67 67),Z4152,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1537,(R Z2432 u103 103),Z3203⟩,⟨Z785,Z1755,Z2636,Z3620⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),(R u57 Z2067 57),Z2799,Z3879⟩,⟨Z1341,Z2260,(R u121 Z2937 121),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1384,(R Z2272 u124 124),(R u121 Z2942 121)⟩,⟨⟨(R (R Z568 u4 4) u11 11),Z4158,(R (R Z568 u4 4) u11 11),(R (R Z568 u4 4) u11 11)⟩,Z1542,(R Z2458 u64 64),Z3208⟩,⟨Z794,(R Z1763 u97 97),Z2644,Z3658⟩,⟨Z1051,(R u121 Z2102 121),Z2805,Z3885⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4050,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u60 (R u28 Z1413 28) 60),Z2330,(R u57 Z3010 57)⟩,⟨Z632,Z1583,Z2481,Z3258⟩,⟨(R u65 Z845 65),Z1856,(R u84 Z2677 84),Z3752⟩,⟨Z1095,(R Z2165 u74 74),(R Z2853 u103 103),(R u3 Z3935 3)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4075,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1503,Z2369,Z3105⟩,⟨Z681,Z1606,(R Z2537 u97 97),(R Z3311 u124 124)⟩,⟨(R u84 Z903 84),(R u101 Z1932 101),(R u101 Z2742 101),Z3787⟩,⟨(R Z1177 u88 88),Z2221,Z2897,Z3959⟩⟩,⟨⟨⟨Z520,Z4138,Z520,Z520⟩,Z1520,(R (R Z2404 u15 15) u39 39),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u71 Z740 71),Z1712,Z2590,Z3568⟩,⟨Z961,Z2052,Z2786,Z3861⟩,⟨(R u28 Z1291 28),(R u60 Z2239 60),(R u57 Z2926 57),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4033,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1388 u92 92),(R u37 Z2278 37),(R u121 Z2977 121)⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4164,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,Z1546,Z2464,Z3231⟩,⟨Z798,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2648,Z3689⟩,⟨Z1060,Z2117,Z2817,(R u3 Z3901 3)⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,Z1475,Z2342,(R u57 Z3014 57)⟩,⟨Z644,Z1588,Z2485,Z3262⟩,⟨(R u65 Z853 65),Z1865,Z2685,Z3760⟩,⟨Z1122,(R Z2169 u74 74),Z2859,Z3942⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4106,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1507,Z2373,(R u57 Z3118 57)⟩,⟨Z693,(R u28 Z1617 28),(R Z2562 u58 58),Z3318⟩,⟨Z907,(R u101 Z1937 101),Z2755,Z3827⟩,⟨(R u57 Z1242 57),Z2225,(R Z2907 u88 88),Z3964⟩⟩,⟨⟨⟨Z526,Z4142,Z526,Z526⟩,Z1530,Z2414,Z3188⟩,⟨(R u71 Z748 71),(R (R Z1734 u2 2) u33 33),Z2594,Z3575⟩,⟨(R u84 Z1006 84),Z2056,Z2792,Z3868⟩,⟨Z1332,(R u60 Z2243 60),(R u121 Z2930 121),Z4009⟩⟩⟩,⟨⟨⟨⟨Z178,Z4041,Z178,Z178⟩,(R Z1392 u92 92),(R u101 Z2311 101),(R u121 Z2981 121)⟩,⟨(R Z597 u92 92),Z1552,Z2472,(R Z3235 u64 64)⟩,⟨Z802,(R (R Z1843 u4 4) u35 35),Z2653,Z3710⟩,⟨(R Z1072 u69 69),(R Z2140 u58 58),Z2836,(R u3 Z3909 3)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4063,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1495,Z2358,(R u121 Z3039 121)⟩,⟨(R Z651 u69 69),Z1592,(R u57 Z2490 57),Z3294⟩,⟨Z882,Z1869,(R Z2694 u124 124),Z3775⟩,⟨(R Z1126 u88 88),(R (R Z2194 u11 11) u35 35),(R Z2881 u64 64),Z3948⟩⟩,⟨⟨⟨(R u65 Z428 65),Z4110,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1512,Z2377,(R u121 Z3138 121)⟩,⟨(R Z700 u74 74),Z1636,(R Z2567 u58 58),Z3339⟩,⟨(R u84 Z944 84),(R u101 Z1941 101),Z2767,Z3831⟩,⟨(R u121 Z1270 121),(R u60 Z2229 60),(R Z2911 u88 88),Z3972⟩⟩,⟨⟨⟨Z535,Z4147,Z535,Z535⟩,Z1534,Z2421,Z3199⟩,⟨Z758,Z1752,(R (R Z2619 u19 19) u35 35),Z3613⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z2060 u103 103),Z2796,Z3876⟩,⟨(R (R Z1338 u74 74) u92 92),Z2254,(R u121 Z2934 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u84 Z183 84),Z4045,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u60 (R u28 Z1404 28) 60),(R u101 Z2320 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z626,Z1566,Z2476,Z3253⟩,⟨Z806,Z1849,(R u60 Z2661 60),Z3716⟩,⟨Z1076,Z2144,Z2843,(R u3 Z3925 3)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4071,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1499,Z2365,(R u60 (R u28 Z3061 28) 60)⟩,⟨Z664,Z1598,(R u121 Z2523 121),Z3304⟩,⟨Z895,(R u101 Z1892 101),(R u101 Z2734 101),Z3782⟩,⟨(R u71 Z1171 71),Z2217,Z2887,Z3954⟩⟩,⟨⟨⟨Z453,Z4133,Z453,Z453⟩,Z1516,Z2381,(R u121 Z3149 121)⟩,⟨(R Z704 u74 74),(R Z1655 u92 92),Z2581,Z3458⟩,⟨(R u84 Z950 84),(R (R Z2034 u8 8) u39 39),Z2780,Z3854⟩,⟨(R u121 Z1277 121),Z2234,(R u57 Z2922 57),Z3978⟩⟩,⟨⟨⟨(R Z544 u67 67),Z4153,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1538,(R Z2434 u103 103),Z3204⟩,⟨Z787,Z1757,Z2639,Z3635⟩,⟨Z1023,(R u57 Z2070 57),Z2801,Z3880⟩,⟨(R (R Z1367 u11 11) u19 19),Z2262,(R u121 Z2938 121),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4029,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1385,(R Z2273 u124 124),(R u121 Z2943 121)⟩,⟨⟨Z577,Z4160,Z577,Z577⟩,Z1543,(R Z2461 u64 64),Z3209⟩,⟨Z795,Z1799,Z2645,Z3661⟩,⟨Z1054,(R u121 Z2106 121),Z2806,Z3886⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4053,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1447,Z2335,(R u57 Z3011 57)⟩,⟨Z635,Z1584,Z2482,Z3259⟩,⟨(R u65 Z847 65),Z1857,Z2679,Z3757⟩,⟨Z1112,(R Z2166 u74 74),(R Z2855 u103 103),(R u3 Z3937 3)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4077,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1504,Z2370,(R u57 Z3106 57)⟩,⟨Z682,(R u28 Z1607 28),Z2541,(R Z3312 u124 124)⟩,⟨(R u84 Z904 84),(R u101 Z1933 101),(R u101 Z2745 101),Z3791⟩,⟨Z1197,Z2222,Z2899,Z3961⟩⟩,⟨⟨⟨Z522,Z4139,Z522,Z522⟩,Z1527,Z2409,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u71 Z742 71),Z1724,Z2591,Z3569⟩,⟨(R Z969 u67 67),Z2053,Z2788,Z3862⟩,⟨(R u28 Z1302 28),(R u60 Z2240 60),(R u57 Z2927 57),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4034,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1389 u92 92),(R u101 Z2304 101),(R u121 Z2978 121)⟩,⟨⟨(R Z594 u74 74),Z4167,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1547,Z2465,(R Z3232 u64 64)⟩,⟨Z799,Z1818,(R u60 Z2649 60),Z3691⟩,⟨Z1062,Z2126,(R (R Z2829 u23 23) u39 39),(R u3 Z3903 3)⟩⟩,⟨⟨⟨Z288,Z4059,Z288,Z288⟩,Z1476,Z2345,(R u121 Z3036 121)⟩,⟨(R Z646 u69 69),Z1589,Z2486,Z3263⟩,⟨(R u65 Z856 65),Z1866,(R u84 Z2686 84),Z3762⟩,⟨(R Z1123 u88 88),Z2170,Z2862,Z3943⟩⟩,⟨⟨⟨(R Z386 u88 88),Z4107,(R Z386 u88 88),(R Z386 u88 88)⟩,Z1509,Z2374,(R u121 Z3132 121)⟩,⟨Z694,(R u28 Z1618 28),(R Z2563 u58 58),Z3331⟩,⟨Z908,(R u101 Z1938 101),Z2760,Z3828⟩,⟨(R u57 Z1248 57),(R u60 Z2226 60),(R Z2908 u88 88),Z3965⟩⟩,⟨⟨⟨Z529,Z4143,Z529,Z529⟩,Z1531,Z2415,Z3193⟩,⟨(R u71 Z749 71),Z1749,(R Z2615 u35 35),Z3578⟩,⟨(R u84 Z1012 84),Z2057,Z2793,Z3873⟩,⟨(R (R Z1335 u74 74) u92 92),Z2250,(R u121 Z2931 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u84 Z179 84),Z4042,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1393,(R u101 Z2313 101),(R u121 Z2982 121)⟩,⟨(R (R Z598 u74 74) u92 92),Z1553,Z2473,(R Z3236 u64 64)⟩,⟨Z803,(R Z1844 u4 4),(R u60 Z2655 60),Z3712⟩,⟨(R Z1073 u69 69),(R Z2141 u58 58),Z2837,(R u3 Z3915 3)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4064,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1496,Z2359,(R u121 Z3040 121)⟩,⟨Z652,Z1594,(R (R Z2511 u17 17) u33 33),Z3298⟩,⟨(R u84 Z891 84),Z1870,(R u37 Z2716 37),Z3776⟩,⟨(R Z1128 u88 88),(R (R Z2195 u11 11) u35 35),(R Z2883 u64 64),Z3951⟩⟩,⟨⟨⟨(R u65 Z430 65),Z4112,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1513,Z2378,(R u121 Z3142 121)⟩,⟨(R Z701 u74 74),Z1642,Z2568,Z3341⟩,⟨(R u84 Z945 84),Z2011,Z2768,Z3833⟩,⟨(R u121 Z1271 121),Z2230,(R u57 Z2919 57),Z3974⟩⟩,⟨⟨⟨Z538,Z4148,Z538,Z538⟩,Z1535,Z2427,Z3200⟩,⟨Z771,Z1753,Z2627,Z3618⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z2061 u103 103),Z2797,Z3877⟩,⟨(R Z1339 u74 74),Z2256,(R u121 Z2935 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u84 Z184 84),Z4046,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u28 Z1406 28),(R u101 Z2322 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z628,Z1580,Z2477,Z3255⟩,⟨Z808,Z1851,(R u60 Z2664 60),Z3718⟩,⟨Z1087,Z2145,Z2845,(R u3 Z3927 3)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4072,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1500,Z2366,(R u60 (R u28 Z3062 28) 60)⟩,⟨Z668,Z1600,(R u121 Z2525 121),Z3305⟩,⟨Z899,(R u101 Z1901 101),(R u101 Z2736 101),Z3783⟩,⟨(R u71 Z1172 71),Z2218,Z2888,Z3955⟩⟩,⟨⟨⟨Z456,Z4134,Z456,Z456⟩,Z1517,Z2382,(R u121 Z3150 121)⟩,⟨(R u71 Z733 71),(R Z1656 u88 88),Z2586,Z3525⟩,⟨(R u84 Z952 84),Z2049,Z2781,Z3858⟩,⟨(R u121 Z1279 121),(R u60 Z2235 60),(R u57 Z2923 57),Z3979⟩⟩,⟨⟨⟨(R Z545 u67 67),Z4154,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1539,Z2435,Z3205⟩,⟨Z788,Z1758,Z2641,Z3652⟩,⟨Z1032,(R u121 Z2093 121),Z2802,Z3881⟩,⟨Z1378,Z2264,(R u121 Z2939 121),Z4022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483662 ok2483662)
