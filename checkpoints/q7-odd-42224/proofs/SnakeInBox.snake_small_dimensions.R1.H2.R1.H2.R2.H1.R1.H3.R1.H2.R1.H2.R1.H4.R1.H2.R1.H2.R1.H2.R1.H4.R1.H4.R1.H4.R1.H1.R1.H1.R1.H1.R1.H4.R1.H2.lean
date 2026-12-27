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
private def s2483662 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 100067101294636) (lf 1204357) (lf 1204357)) (lf 1098981675319574692) (lf 119311307448473) (lf 2023651)) (node (node (lf 954862087519273106) (lf 131955623329876) (lf 954862087519273106) (lf 954862087519273106)) (lf 139100906021045) (lf 1008928926708973726) (lf 141304224719037)) (node (lf 12819095703) (lf 125908377215173) (lf 135805726941383) (lf 3506487)) (node (lf 15637733541) (lf 1008921229187940496) (lf 139104396091597) (lf 3473785))) (node (node (node (lf 13490004101) (lf 117659824472116) (lf 13490004101) (lf 13490004101)) (lf 532535) (lf 16846119067) (lf 1135041811574325428)) (node (node (lf 963870386419851410) (lf 139653278580836) (lf 963870386419851410) (lf 963870386419851410)) (lf 9298010295745849426076) (lf 123709890961569) (lf 14093884496544902529086)) (node (lf 123705863938193) (lf 1477237858288402505) (lf 62129454227529) (lf 3244363)) (node (lf 129204361715875) (lf 1531272257522516036) (lf 140203907735787) (lf 3506559))) (node (node (node (lf 1433745) (lf 139650191573046) (lf 1433745) (lf 1433745)) (lf 9224227824150620029082) (lf 123709890977949) (lf 16577650871)) (node (lf 120409073885339) (lf 140200551866551) (lf 15772459235) (lf 141304359002353)) (node (lf 8338730055520019054755) (lf 8560262142083443769480) (lf 16040960235) (lf 3342687)) (node (lf 846771849111306380) (lf 9076798002144061571222) (lf 13577312605488510992432) (lf 2064508))) (node (node (node (lf 14295441555) (lf 126456722931776) (lf 14295441555) (lf 14295441555)) (lf 35738221977629) (lf 9298167940976811278492) (lf 16980599003)) (node (lf 12684894365) (lf 106115691421857) (lf 130307497435301) (lf 3449251)) (node (lf 99517413499013) (lf 15906611405) (lf 62129722662957) (lf 3506535)) (node (lf 3959873587) (lf 53332287332377) (lf 974947) (lf 139648178307096)))) (node (node (node (node (lf 1122437) (lf 116559775957036) (lf 1122437) (lf 1122437)) (lf 100617327796375) (lf 977398781112287384) (lf 2056403)) (node (node (lf 87421443301523) (lf 125358687682646) (lf 87421443301523) (lf 87421443301523)) (lf 106115557138605) (lf 53332690018385) (lf 139104664527037)) (node (lf 1318945) (lf 125907840311429) (lf 8781695141208057757862) (lf 3277117)) (node (lf 15570616484) (lf 5839167571) (lf 139104127590573) (lf 3375485))) (node (node (node (lf 13490135177) (lf 138550545711156) (lf 13490135177) (lf 13490135177)) (lf 434201) (lf 68725987057755) (lf 974935)) (node (node (lf 10268893321) (lf 138554572243056) (lf 10268893321) (lf 10268893321)) (lf 69823216705591) (lf 123709622460577) (lf 141304358887615)) (node (lf 123708011454617) (lf 114912455614601) (lf 128108608659657) (lf 3375445)) (node (lf 1053944579064430763) (lf 14832836821) (lf 140203907735727) (lf 1409068))) (node (node (node (lf 10805715081) (lf 117660227125306) (lf 10805715081) (lf 10805715081)) (lf 1548349) (lf 139103322218709) (lf 206716105719896)) (node (lf 981886983952621714) (lf 140200551833759) (lf 15772442787) (lf 141304358904001)) (node (lf 11611185315) (lf 1925325) (lf 16040943843) (lf 3490145)) (node (lf 1062952877763625100) (lf 1777753) (lf 132507192107217) (lf 98966247473176))) (node (node (node (lf 10537345157) (lf 116561655005256) (lf 10537345157) (lf 10537345157)) (lf 68723839311901) (lf 69825498701911) (lf 17114816699)) (node (lf 12684861581) (lf 140750441922748) (lf 8707908163813707907236) (lf 3383707)) (node (lf 8412526040113556504708) (lf 62128917192777) (lf 68726792429645) (lf 3441009)) (node (lf 12148170899) (lf 6510288969) (lf 1007699) (lf 102265050841116)))) (node (node (node (node (lf 11074117765) (lf 131952938975276) (lf 11074117765) (lf 11074117765)) (lf 135801968320663) (lf 14967087323) (lf 1728691)) (node (node (lf 118208171548823) (lf 139652339056726) (lf 118208171548823) (lf 118208171548823)) (lf 139101174472877) (lf 123710025212121) (lf 9445872513900345131196)) (node (lf 123705863954589) (lf 1026937276964839556) (lf 1908841) (lf 3547567)) (node (lf 15570600072) (lf 14295916691) (lf 9298240007368015970476) (lf 3473789))) (node (node (node (lf 95118293082253) (lf 109963377180726) (lf 95118293082253) (lf 95118293082253)) (lf 94905178124558541550665770) (lf 68725987057749) (lf 8523800631)) (node (lf 119307280507017) (lf 140200686117051) (lf 9445746397716005126304) (lf 140204310388927)) (node (lf 11208532131) (lf 128107132035269) (lf 15638257865) (lf 3490133)) (node (lf 33538393350181) (lf 1761367) (lf 140203773452463) (lf 1572928))) (node (node (node (lf 1237139) (lf 131953878499386) (lf 1237139) (lf 1237139)) (lf 68723839311931) (lf 139103322218653) (lf 8389615707)) (node (lf 10478164998020239958042) (lf 9371806279240076607646) (lf 13134568226422340206660) (lf 141304224555201)) (node (lf 125905692565667) (lf 6241787981) (lf 16846250155) (lf 3424613)) (node (lf 12819226791) (lf 48934106603545) (lf 141303419314385) (lf 109961363914776))) (node (node (node (lf 14295441541) (lf 126457259802696) (lf 14295441541) (lf 14295441541)) (lf 68723570745373) (lf 140202833862875) (lf 1711436586065690716)) (node (lf 8117414157133615939724) (lf 140750441906336) (lf 1892455) (lf 3326251)) (node (lf 12282355879) (lf 132506252353741) (lf 139104396091627) (lf 3359091)) (node (lf 12550824099) (lf 123709622509781) (lf 679987) (lf 117658213859356)))) (node (node (node (node (lf 13221798021) (lf 102266661453876) (lf 13221798021) (lf 13221798021)) (lf 1107986125593821334) (lf 14967070931) (lf 16980549813)) (node (node (lf 118209782145171) (lf 139653010145376) (lf 118209782145171) (lf 118209782145171)) (lf 139100905971869) (lf 123710025179297) (lf 9445872510601273245884)) (node (lf 88521223381137) (lf 15436792007) (lf 7584161895) (lf 3457353)) (node (lf 102816082665643) (lf 981902380739747986) (lf 69826572574827) (lf 3383707))) (node (node (node (lf 918820095555379332) (lf 125356540198966) (lf 918820095555379332) (lf 918820095555379332)) (lf 105016045559963) (lf 68725718556749) (lf 17114783959)) (node (lf 1269787) (lf 140200686117039) (lf 6913040483) (lf 9445881521099733975230)) (node (lf 11476983971) (lf 8560262142083443769540) (lf 16175145161) (lf 3424599)) (node (lf 103915460010125) (lf 1540295950055702615) (lf 1144046262788341934) (lf 1835104))) (node (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (lf 33539064438813) (lf 139103053652125) (lf 8255266875)) (node (lf 12684861595) (lf 4362592305) (lf 130307766132963) (lf 1157564758318907584)) (node (lf 15369347237) (lf 15906513101) (lf 68727060930667) (lf 3359079)) (node (lf 62126769446957) (lf 5973401673) (lf 1153054011731837136) (lf 125354526933016))) (node (node (node (lf 14295670941) (lf 117661971955796) (lf 14295670941) (lf 14295670941)) (lf 106115557187741) (lf 140202833862815) (lf 1711436585126035516)) (node (lf 14966595743) (lf 1459212463857270853) (lf 1612353545167503463) (lf 3473717)) (node (lf 127005875298467) (lf 123709085524113) (lf 139104127639725) (lf 3375481)) (node (lf 4094074917) (lf 123709622509721) (lf 2007267) (lf 131951865233436))))) (node (node (node (node (node (lf 1335429) (lf 102266124582956) (lf 1335429) (lf 1335429)) (lf 1499191) (lf 123709622395033) (lf 2023635)) (node (node (lf 954862087250788484) (lf 138552693194836) (lf 954862087250788484) (lf 954862087250788484)) (lf 103916399599773) (lf 1144037465621479582) (lf 141304224653533)) (node (lf 14966579351) (lf 117111478853765) (lf 131407143297191) (lf 3227961)) (node (lf 15637733513) (lf 1080978823225868432) (lf 139104396091565) (lf 3506553))) (node (node (node (lf 10268844169) (lf 125356405981236) (lf 10268844169) (lf 10268844169)) (lf 450585) (lf 9224371956933029675162) (lf 2023543)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 1564735) (lf 141302345474257) (lf 14093884496544902398014)) (node (lf 123708011454621) (lf 12101532535098593321028) (lf 7047258185) (lf 3260747)) (node (lf 129205167055019) (lf 1531274456545771588) (lf 132507192090799) (lf 3539327))) (node (node (node (lf 1433759) (lf 105565599039546) (lf 1433759) (lf 1433759)) (lf 9224227824150619963546) (lf 139103053766869) (lf 974953)) (node (lf 120409073868947) (lf 140200551866543) (lf 15369789603) (lf 141304359002337)) (node (lf 1351717) (lf 8560262142083443753096) (lf 15906726115) (lf 3375457)) (node (lf 1062952877763674276) (lf 9076770979996205891734) (lf 13577312604388730732592) (lf 2080894))) (node (node (node (lf 12147990675) (lf 131954281152576) (lf 12147990675) (lf 12147990675)) (lf 68723839311925) (lf 9298154428528259072156) (lf 16980598971)) (node (lf 14832378013) (lf 141300197744829) (lf 134705543946405) (lf 3482023)) (node (lf 125906229502117) (lf 14832738445) (lf 68727060930637) (lf 3441003)) (node (lf 12282405043) (lf 5973385289) (lf 974931) (lf 94568469331996)))) (node (node (node (node (lf 11074084997) (lf 117659287601196) (lf 11074084997) (lf 11074084997)) (lf 105015642742935) (lf 1008925627771322520) (lf 2056371)) (node (node (lf 100615582834835) (lf 126458199326806) (lf 100615582834835) (lf 100615582834835)) (lf 106115557138589) (lf 12986944728738600517712) (lf 139104664395965)) (node (lf 53328528777241) (lf 125908377182341) (lf 9076843046387410583718) (lf 3350935)) (node (lf 127554490237064) (lf 6107603027) (lf 139104127393965) (lf 3391869))) (node (node (node (lf 900803498022609028) (lf 139650057355316) (lf 900803498022609028) (lf 900803498022609028)) (lf 532505) (lf 68725718605909) (lf 974903)) (node (node (lf 14563877015) (lf 139654083887216) (lf 14563877015) (lf 14563877015)) (lf 106115691405495) (lf 9445746397716005191888) (lf 141304358756543)) (node (lf 123708011454609) (lf 128107668906183) (lf 15638257893) (lf 3391829)) (node (lf 1053944578930204834) (lf 14564368581) (lf 140203773485287) (lf 1474612))) (node (node (node (lf 14026940553) (lf 123157785346106) (lf 14026940553) (lf 14026940553)) (lf 35738222026805) (lf 123709890928797) (lf 2056315)) (node (lf 1286173) (lf 7084410014100092207262) (lf 1053968771944571042) (lf 141304358772929)) (node (lf 12148056227) (lf 1925339) (lf 16846282987) (lf 3514795)) (node (lf 11745452199) (lf 53332287348821) (lf 141303419347177) (lf 100065759117336))) (node (node (node (lf 12147990681) (lf 117661166649416) (lf 12147990681) (lf 12147990681)) (lf 33538661785629) (lf 1576312652513886294) (lf 16846250171)) (node (lf 14832345229) (lf 1153027620231151776) (lf 9003056068993060733092) (lf 3490073)) (node (lf 11745419427) (lf 1513262256791060552) (lf 68726792429613) (lf 3457393)) (node (lf 12550856883) (lf 53332287234073) (lf 1007667) (lf 105563585773596)))) (node (node (node (node (lf 13221601413) (lf 138550008840236) (lf 13221601413) (lf 13221601413)) (lf 855784546461073558) (lf 14832853203) (lf 9224480056518695862450)) (node (node (lf 118209782161559) (lf 125359358771296) (lf 118209782161559) (lf 118209782161559)) (lf 139101174472861) (lf 123710025212113) (lf 9445872513900345000124)) (node (lf 106113677910169) (lf 127008023060679) (lf 62129454243941) (lf 3227973)) (node (lf 1400875) (lf 14698602707) (lf 9298226494919463764140) (lf 3506557))) (node (node (node (lf 112711552868493) (lf 116560447045686) (lf 112711552868493) (lf 112711552868493)) (lf 94905178124558541550665754) (lf 53332555767837) (lf 7986798679)) (node (lf 10805780617) (lf 106115691372719) (lf 9445746397715736690848) (lf 140203773386943)) (node (lf 11476967587) (lf 114912455598217) (lf 132506789388489) (lf 3539285)) (node (lf 59927477755949) (lf 12618104422856315822162) (lf 1144046262788374758) (lf 1638472))) (node (node (node (lf 1269907) (lf 138550948364346) (lf 1269907) (lf 1269907)) (lf 33539064504365) (lf 139103053717709) (lf 8389615675)) (node (lf 10478164998020239958028) (lf 1581121) (lf 13134568226422340206628) (lf 141303419248833)) (node (lf 125906229436579) (lf 6241755205) (lf 9224444023324234498218) (lf 3457381)) (node (lf 16040452263) (lf 53332287348809) (lf 9445818464107210014928) (lf 116558433779736))) (node (node (node (lf 14295670937) (lf 131954818023496) (lf 14295670937) (lf 14295670937)) (lf 95507501207548606221221916) (lf 123710025195679) (lf 1711436586065690684)) (node (lf 10805829787) (lf 1613893) (lf 13208400242012188368994) (lf 3375413)) (node (lf 15503581351) (lf 123709085556881) (lf 132507057873069) (lf 3424627)) (node (lf 12550824083) (lf 119311441764553) (lf 13651140118577370775602) (lf 123155772080156)))) (node (node (node (node (lf 9731907717) (lf 105565196386356) (lf 9731907717) (lf 9731907717)) (lf 1107989974220062870) (lf 16846151899) (lf 16443547861)) (node (node (lf 118209782210711) (lf 126459138850916) (lf 118209782210711) (lf 118209782210711)) (lf 139100905906333) (lf 123710025113761) (lf 2089087)) (node (lf 106113677893785) (lf 1646665) (lf 62129454243913) (lf 3490121)) (node (lf 102815948431523) (lf 1744981) (lf 69826572574823) (lf 3408255))) (node (node (node (lf 918828891648401540) (lf 126456051843126) (lf 918828891648401540) (lf 918828891648401540)) (lf 105015911211163) (lf 68725718556701) (lf 17114783927)) (node (lf 50031738724379) (lf 140200686117023) (lf 7181475939) (lf 9445881521099197104318)) (node (lf 12013854883) (lf 7969930299079227113608) (lf 1080992019110461640) (lf 3490135)) (node (lf 130304812884133) (lf 122609976533143) (lf 1144045712696983726) (lf 1867876))) (node (node (node (lf 12013756563) (lf 117660629778496) (lf 12013756563) (lf 12013756563)) (lf 68723570860077) (lf 9298167940976811344076) (lf 8255135803)) (node (lf 14832345243) (lf 4362575921) (lf 128108474425541) (lf 3187075)) (node (lf 12148056197) (lf 14832738501) (lf 62129722712109) (lf 3408231)) (node (lf 1466419) (lf 5973401625) (lf 1153054011731804368) (lf 126454038577176))) (node (node (node (lf 14295670917) (lf 123159530176596) (lf 14295670917) (lf 14295670917)) (lf 139101174472891) (lf 140202699612375) (lf 141304224768189)) (node (lf 10671579287) (lf 117111747322053) (lf 131407277777063) (lf 3506485)) (node (lf 127005875364007) (lf 132505178546321) (lf 139104396091621) (lf 3408249)) (node (lf 1387141674136125476) (lf 119311441666201) (lf 2007251) (lf 138548935098396))))) (node (node (node (node (node (lf 1335443) (lf 105564659515436) (lf 1335443) (lf 1335443)) (lf 1396180759832092722) (lf 1008925627905638600) (lf 2023603)) (node (node (lf 954862087519223940) (lf 139652204838996) (lf 954862087519223940) (lf 954862087519223940)) (lf 139100906021037) (lf 1144036915530088606) (lf 141304224653501)) (node (lf 14966841503) (lf 125907571875973) (lf 9076870068535266394310) (lf 3359035)) (node (lf 15637717129) (lf 1080987069898653840) (lf 132507057627309) (lf 3539321))) (node (node (node (lf 110511187435657) (lf 126455917625396) (lf 110511187435657) (lf 110511187435657)) (lf 4362510361) (lf 1810525) (lf 1040503)) (node (node (lf 153937533730841) (lf 138553901154406) (lf 153937533730841) (lf 153937533730841)) (lf 69823350956091) (lf 123709890896033) (lf 14093884496544365527102)) (node (lf 106113677861009) (lf 114912455614661) (lf 7584161865) (lf 3178833)) (node (lf 837765199746654370) (lf 1531274456747122756) (lf 140203907735783) (lf 1245208))) (node (node (node (lf 11678236816) (lf 109963645616186) (lf 11678236816) (lf 11678236816)) (lf 9224218816401005428890) (lf 139103053766813) (lf 974937)) (node (lf 837756402579759250) (lf 140200551866527) (lf 15772475619) (lf 141304359002305)) (node (lf 55528894341157) (lf 181426532859980) (lf 16846266603) (lf 3408225)) (node (lf 1062944631225090188) (lf 9076798002144061472918) (lf 132507192107241) (lf 85772107743256))) (node (node (node (lf 14295474323) (lf 138551351017536) (lf 14295474323) (lf 14295474323)) (lf 35738221912093) (lf 9298167940976408625308) (lf 17114816747)) (node (lf 121506840682637) (lf 141300197744801) (lf 9003074085041039229124) (lf 3514795)) (node (lf 125905692565637) (lf 15906480269) (lf 68727060930605) (lf 3375473)) (node (lf 12550840499) (lf 48933972287513) (lf 974899) (lf 98966515908636)))) (node (node (node (node (lf 13221568645) (lf 125355869110316) (lf 13221568645) (lf 13221568645)) (lf 135802505322663) (lf 6376104027) (lf 1859795)) (node (node (lf 118207768879251) (lf 131955757547606) (lf 118207768879251) (lf 118207768879251)) (lf 139101174472885) (lf 12986944728738600517664) (lf 139104127525053)) (node (lf 53330676293661) (lf 954875284611965060) (lf 9076870068535266164902) (lf 3506497)) (node (lf 127554490237064) (lf 14430150867) (lf 9298240007368016167116) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 102266795671606) (lf 86321394720901) (lf 86321394720901)) (lf 1405158271735988248) (lf 51133398294557) (lf 8523800679)) (node (node (lf 88520954929289) (lf 139654889193596) (lf 88520954929289) (lf 88520954929289)) (lf 106115691405487) (lf 8302034753247350751392) (lf 140204578824383)) (node (lf 7084274890716363292816) (lf 119310502125705) (lf 132506789404873) (lf 3424597)) (node (lf 1053944579064422562) (lf 14832804037) (lf 131407411994799) (lf 1490998))) (node (node (node (lf 14027071633) (lf 125356808634426) (lf 14027071633) (lf 14027071633)) (lf 35738222026797) (lf 139103322218701) (lf 8523849851)) (node (lf 51129505521691) (lf 9371810785588751483038) (lf 1876069) (lf 141304224686305)) (node (lf 15369281699) (lf 15705260236) (lf 16040943787) (lf 3375461)) (node (lf 12819226795) (lf 48934106603593) (lf 132507057856721) (lf 102264782405656))) (node (node (node (lf 14295474329) (lf 123158724870216) (lf 14295474329) (lf 14295474329)) (lf 68723570810925) (lf 1576329145255452762) (lf 16846119099)) (node (lf 14832607389) (lf 1153027620231151776) (lf 9003074083391570215076) (lf 3522845)) (node (lf 12282290339) (lf 1513271052884082760) (lf 59930162339885) (lf 3482023)) (node (lf 12282388643) (lf 6510288921) (lf 811091) (lf 109961632350236)))) (node (node (node (node (lf 1351813) (lf 139649520484396) (lf 1351813) (lf 1351813)) (lf 1107989974220161190) (lf 16846135515) (lf 16980549861)) (node (node (lf 100615985488019) (lf 126458870415456) (lf 100615985488019) (lf 100615985488019)) (lf 103915996946589) (lf 141302345490653) (lf 9445872513899808129212)) (node (lf 123705863954585) (lf 14362935495) (lf 7047274597) (lf 3375433)) (node (lf 58827831877675) (lf 14430134419) (lf 1957999) (lf 3539325))) (node (node (node (lf 95118293049477) (lf 117659958689846) (lf 95118293049477) (lf 95118293049477)) (lf 94905178124558541550600218) (lf 68725987057741) (lf 7986798647)) (node (lf 14563877001) (lf 106115691372703) (lf 9445746396616225063072) (lf 9445881521099734106334)) (node (lf 12013838499) (lf 119310502109321) (lf 16175145189) (lf 3359063)) (node (lf 59927477723173) (lf 12618104422856315822162) (lf 1080995317913796782) (lf 1736788))) (node (node (node (lf 1466515) (lf 139650460008506) (lf 1466515) (lf 1466515)) (lf 33539064504349) (lf 121510330736797) (lf 8523833451)) (node (lf 88521223397517) (lf 4362592317) (lf 13134550210374361710628) (lf 1157564759124345056)) (node (lf 12148121765) (lf 14027432133) (lf 1941613) (lf 3506533)) (node (lf 16040583343) (lf 6510288983) (lf 1153054011731837160) (lf 117657945423896))) (node (node (node (lf 12147990661) (lf 138551887888456) (lf 12147990661) (lf 12147990661)) (lf 106115557187765) (lf 140202833862871) (lf 1711436586065559612)) (node (lf 10805829783) (lf 55531042054213) (lf 13208400242012188368994) (lf 3391797)) (node (lf 15503646887) (lf 132505178579089) (lf 139104127639781) (lf 3506547)) (node (lf 6863008549520194945170) (lf 119311441764505) (lf 2023669) (lf 125354795368476)))) (node (node (node (node (lf 10268778629) (lf 109963242962996) (lf 10268778629) (lf 10268778629)) (lf 9076653868811560468630) (lf 14967070875) (lf 16443547829)) (node (node (lf 819742003801809042) (lf 131956697071716) (lf 819742003801809042) (lf 819742003801809042)) (lf 7084401006900703232156) (lf 123709890961617) (lf 69826438225983)) (node (lf 123705863938201) (lf 12101532535098593321028) (lf 7047274569) (lf 3162443)) (node (lf 129204227498147) (lf 12544200349672429731908) (lf 69826438324327) (lf 3441023))) (node (node (node (lf 918828892453707908) (lf 131953610063926) (lf 918828892453707908) (lf 918828892453707908)) (lf 7010609527555859234970) (lf 123709890978005) (lf 16577781975)) (node (lf 102815008792731) (lf 105015911309487) (lf 7181492323) (lf 9445881518900173848766)) (node (lf 15235080355) (lf 8560226109437932765320) (lf 7449960491) (lf 3359067)) (node (lf 130303739076749) (lf 9076798002144061571270) (lf 1974385) (lf 1884262))) (node (node (node (lf 10537345171) (lf 123158187999296) (lf 10537345171) (lf 10537345171)) (lf 68723570860061) (lf 8265136760400524181660) (lf 17114833147)) (node (lf 121506572230797) (lf 4362575905) (lf 125909316706469) (lf 3285391)) (node (lf 15369412773) (lf 15906480325) (lf 68726792478821) (lf 3424615)) (node (lf 3691421747) (lf 53332287332425) (lf 1153054011597586640) (lf 131951596797976))) (node (node (node (lf 810733705035399300) (lf 125358553464916) (lf 810733705035399300) (lf 810733705035399300)) (lf 103916399665325) (lf 122610245099679) (lf 139105067180221)) (node (lf 12819095707) (lf 125907840344261) (lf 131407143526599) (lf 3522869)) (node (lf 1035927981531652258) (lf 132506252353681) (lf 132507057823949) (lf 3424633)) (node (lf 12685058213) (lf 123709622493385) (lf 2007219) (lf 139648446742556))))) (node (node (node (node (node (lf 10872832132) (lf 109962706092076) (lf 10872832132) (lf 10872832132)) (lf 105015642841255) (lf 1008925627905638552) (lf 2056419)) (node (node (lf 954862087519273092) (lf 123159664394326) (lf 954862087519273092) (lf 954862087519273092)) (lf 139100906021021) (lf 1843297) (lf 141304224522429)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 9076870068535266394278) (lf 3244349)) (node (lf 11141415048) (lf 1728595) (lf 139104127590605) (lf 3219847))) (node (node (node (lf 13490069641) (lf 131953475846196) (lf 13490069641) (lf 13490069641)) (lf 532533) (lf 53332555817045) (lf 974951)) (node (node (lf 10805780631) (lf 139653412798566) (lf 10805780631) (lf 10805780631)) (lf 69823350956087) (lf 141302345474209) (lf 14093884494345342271550)) (node (lf 123705863905425) (lf 119311039013063) (lf 132506789404901) (lf 3244369)) (node (lf 1053937981860438178) (lf 14832804051) (lf 132507192058031) (lf 1277980))) (node (node (node (lf 10805715085) (lf 116560715481146) (lf 10805715085) (lf 10805715085)) (lf 9224227823600260169882) (lf 123709890928845) (lf 860249)) (node (lf 981871590655615122) (lf 140200551833775) (lf 15504007331) (lf 141304358904033)) (node (lf 160532187676709) (lf 1794253) (lf 15906726059) (lf 3440993)) (node (lf 1062952877763674252) (lf 9076798001593970114710) (lf 141303419363565) (lf 94568200896536))) (node (node (node (lf 14295670931) (lf 139650862661696) (lf 14295670931) (lf 14295670931)) (lf 68723839311917) (lf 1826911) (lf 17114816731)) (node (lf 121508719763613) (lf 106115624304800) (lf 9003074085041039229092) (lf 3547567)) (node (lf 125906229436549) (lf 1712209) (lf 62129722466349) (lf 3408241)) (node (lf 12148170915) (lf 5973385241) (lf 1007715) (lf 100066027552796)))) (node (node (node (node (lf 1155205) (lf 126455380754476) (lf 1155205) (lf 1155205)) (lf 135802505322647) (lf 104576584825608357357961242) (lf 1859763)) (node (node (lf 100615985504407) (lf 138552827412566) (lf 100615985504407) (lf 100615985504407)) (lf 106115557073053) (lf 12986944727638820388896) (lf 9445872513900345131228)) (node (lf 106113677910173) (lf 1026932878649892996) (lf 9076870067985174806694) (lf 3522881)) (node (lf 15570616456) (lf 14698586323) (lf 8855504637150434525356) (lf 3441021))) (node (node (node (lf 95117487743109) (lf 105565330604086) (lf 95117487743109) (lf 95117487743109)) (lf 1531963) (lf 53332555767885) (lf 8523800663)) (node (lf 119307817394327) (lf 106115691405471) (lf 9445746397716005191840) (lf 140204578693311)) (node (lf 8264866511433774596240) (lf 119311039013061) (lf 16175145191) (lf 3473749)) (node (lf 1417261) (lf 9003002018649834406084) (lf 140203773485231) (lf 1523770))) (node (node (node (lf 936836693155217544) (lf 126456320278586) (lf 936836693155217544) (lf 936836693155217544)) (lf 35738222026781) (lf 123709890863261) (lf 8389615723)) (node (lf 51131384602653) (lf 9371810785588483047582) (lf 57731139018789) (lf 141304224686273)) (node (lf 99517413499043) (lf 5436448837) (lf 15772442795) (lf 3391845)) (node (lf 16040452267) (lf 5973401685) (lf 141303419347153) (lf 105563317338136))) (node (node (node (lf 12147957893) (lf 125357748158536) (lf 12147957893) (lf 12147957893)) (lf 68723570810909) (lf 123710025195735) (lf 2072701)) (node (lf 121508719730829) (lf 140750441922720) (lf 9003074085041038983332) (lf 3227941)) (node (lf 15503515811) (lf 132505178579145) (lf 132507057873125) (lf 3506545)) (node (lf 12282388627) (lf 5973286937) (lf 811059) (lf 116558702215196)))) (node (node (node (node (lf 1613957) (lf 100067638165556) (lf 1613957) (lf 1613957)) (lf 1107989974220161174) (lf 14832853147) (lf 16980549845)) (node (node (lf 118208171532435) (lf 131956428636256) (lf 118208171532435) (lf 118208171532435)) (lf 139100905971885) (lf 123710025212065) (lf 9335178535360133824700)) (node (lf 123708011454623) (lf 15436677319) (lf 57731273498697) (lf 3408201)) (node (lf 163834346438699) (lf 14698569875) (lf 62129856929895) (lf 3359103))) (node (node (node (lf 112711552966797) (lf 123157516910646) (lf 112711552966797) (lf 112711552966797)) (lf 105016045559979) (lf 68725987057693) (lf 17114783975)) (node (lf 972865490711134344) (lf 140200686117047) (lf 1859683) (lf 9445881521099734106302)) (node (lf 15235063971) (lf 128107668971721) (lf 15638241481) (lf 3408215)) (node (lf 59926403915789) (lf 1540295949653041234) (lf 1144046262788374702) (lf 1753174))) (node (node (node (lf 1728659) (lf 109964048269376) (lf 1728659) (lf 1728659)) (lf 68723570860085) (lf 139103053717661) (lf 8523833403)) (node (lf 103914654638235) (lf 35738356260897) (lf 13134568226422339960868) (lf 1157564759124345024)) (node (lf 11611185285) (lf 14832771277) (lf 62129722712165) (lf 3539301)) (node (lf 1071961176664260774) (lf 53332287348761) (lf 1085498367919587536) (lf 123155503644696))) (node (node (node (lf 14295474309) (lf 139651399532616) (lf 14295474309) (lf 14295474309)) (lf 106115557187757) (lf 123710025162911) (lf 14020088513050138345532)) (node (lf 12819112095) (lf 55531042086981) (lf 1612353544764842082) (lf 3424565)) (node (lf 100617059360931) (lf 132506252353737) (lf 130307900350637) (lf 3252619)) (node (lf 1482805) (lf 123709622509769) (lf 2056437) (lf 126454307012636)))) (node (node (node (node (lf 110511187370117) (lf 116560312827956) (lf 110511187370117) (lf 110511187370117)) (lf 450613) (lf 14698569883) (lf 16443416757)) (node (node (lf 963857191877664914) (lf 138553766936676) (lf 963857191877664914) (lf 963857191877664914)) (lf 9298023808194401632412) (lf 141302345474265) (lf 14093884496544902529118)) (node (lf 106113677893777) (lf 1477237858288345156) (lf 7584161893) (lf 3195211)) (node (lf 129205167038635) (lf 1531274456747122770) (lf 132507192090855) (lf 3473791))) (node (node (node (lf 1302673) (lf 138550679928886) (lf 1302673) (lf 1302673)) (lf 9224227824150620029098) (lf 139103322218715) (lf 16577781943)) (node (lf 102814874558611) (lf 105015911309471) (lf 15504023779) (lf 9408965512754617893054)) (node (lf 15235113123) (lf 8560262138234951729288) (lf 109412288176133265261609002) (lf 3211615)) (node (lf 130304812884109) (lf 8191327264458147414166) (lf 13577312605488510992464) (lf 1966192))) (node (node (node (lf 12147957907) (lf 125357211287616) (lf 12147957907) (lf 12147957907)) (lf 35738221977645) (lf 9298167940976811344028) (lf 16980599019)) (node (lf 121508719730843) (lf 11806208975238779502624) (lf 130307766132901) (lf 3416479)) (node (lf 15369281669) (lf 13758931085) (lf 68727060930661) (lf 3457383)) (node (lf 3959857203) (lf 6510288981) (lf 1007735) (lf 138548666662936))) (node (node (node (lf 954848893111255172) (lf 126458065109076) (lf 954848893111255172) (lf 954848893111255172)) (lf 103916399665309) (lf 140202699579551) (lf 141304224719085)) (node (lf 14966579355) (lf 112713432342661) (lf 127008828350631) (lf 3424567)) (node (lf 11208532105) (lf 1080987069898653896) (lf 132507057823917) (lf 3449251)) (node (lf 134702859460773) (lf 123709622493337) (lf 2056439) (lf 98967589650476))))))
set_option maxRecDepth 524288 in
private def p2483662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5b410a46dd868a1b7439146f7839604e40d646e3860a13aa370c6f70df21b84371878f0ea619dc2f384d294ab12fc2958a549523299c0af8a8f831a139c275835d001a0c32546c09915170624544c15f1331244e08a8912950f024c10c80b7150b0024509432186d20c82541c09304312a0625f863d062614a428549f98ca60aa431889f90ce529fe26985e70ce5290e521869106b6280a53ec7990e6929ee0f582ab048129e61b08a778a8e0d3253ac053082e031a539c12505dd29c613a81e5040129be28f855f0c922354339416582be06320a8c16502a2001a535c60914d50c1e18383ae94db0a343494a6b875e197c3308a69860e0d32533c61b02be0c2c2754a6581220f02531c1050089298630a865d097e16ac2ba85070d6e154c273816f02e60ac40ac81a494bf15c42e94a5d8b3e13142824a5b88de29661c983bc94af023c022491f923e1c1252ac14d09cd294e2b783038982139200fc01f06060cfa528c8e505f60eba527c5710e3b16041a646db8db61c741a24a4d81260c4c1e14a4b8b3611a43524a498972134a523c3190a620c52522c64d0ce523fe0ef825703f623fc3394a438d2a1a4c2b8858114011a9e1c483b48d4b1a9c2ef86a49483195c1184a3f8bca17ac35146e588621b9251ec11b023a217251dc1d3031d1b9637281fb0bd617c433a83a314731e3c4e1c77f0e591b9637b86fb0dc21b943c787311385258e14886998d8a258a34ac6950bee1a6251bc08b000e28d60b68a10946717ac33a447f88fe0112518c477008902f65118045017a0afc1204a238332288a517c1d1031d28b62cd85be9457181c34b4a298c82085a4afc6c512bd289e18983c6944b130c273471f8e3e0d12511c2bd047d288615f8044943f09344294a1d8c76085a50dc5110c91286641682531001285e16182c50089285649181fa942707b44984a118292061a507c19b04892836060834c93570ab44d54a0b88d21a8a4efc0f713bd036611f80d9048d28261608216940f05c415e8212940b018c4654a038cbe2806330834c93ff185c4fec45705261a4a4fdc377080612d24fcc6a313ef25243c449f585720aec02249f3823602da4f8c18f026206424f7c2ab042d27b60b6821893d705c402249e984c61f7a4f3c19b0385279612f82631025278e201811d016d27860f981f1000d277e0e6804493bb05340c649db8b12139a4ecc57b09cd275e1ae835b0d1d27560ba818c93a7186414b820093a3197434746df8dbe273e3bd8648939b0c4c31e83c2939719342b58672939305b400349c791ea13da4e2c6530ce9270e1d185e90ce9258e32e8962938317fc12049bf8eda1e424dec155032126ee17880f705d126e630d830109d526de0b681ed043126d60b68186936712e428a84d493630adc31d86b6935f23a426a49ad8e621924372878293570abc02249a98ea61db439749a782e226764ce82b3134b181410d49a382da07b410949a18e961e4a4cfc0f70089267615982128ddb05c40c746e78dce1bb23a7c8d30e9d266e3c6874e9333053400349978322063c0988168932b052c100499383ce08024c8c341067e0d5418849638c2e258a4c7c6910d32197c472498d898625e24c5c3cf07120e824c4c57f06ee1b4c2ee49878c720f024c2c3130a15260e21983df074925664ac872a930305540c3497f8c2a1624348497d91c61dea4bdc377068125e6030800692ef1dfc3a84975880604a405b497390de14d443949718c32187c441496f8a6e05740c6496d8aea24aa4b5c9490e8525a615486a292cf1e1c38f4965842a0864080809e92c71a44349857911c9258622b869292bf1974348470d8e1a1d263a5874892bb12344adc78b12b31e343a24957871a0f0a4aac8f90ecd254e4a4876492a3019c003475d8efe1d724a7c08b042d25363f6894b8866043424649498f321e5a4a3c77f0f3925163bf877c928712fc2958506928323cc3bc493f83d2079c003493d81f6016404e493b88d2123249cc15302ce001a49bc067126b01ec0034933826a24c60f78006925f115c34b46ff8efe1bfa496c3b50e731e743bf87389257161c1a64929817e0912493c44f08820d32492c3db10d5248e37386fc92430e341de491f8f321e2248ec8fd0df5246e00b800692331874039806f00be001c261891589d624542734917887619d248ac35d0619244e09380448ee31dc42f946e98ef213e6374875909f1044e08982ee9223044c0928044921f10dc246490d80461f42485c13902f924262f384f4920f045c0958044920b12e427a490385e60e82480c57f02c6139a47fc8db0f1d23f6372873091f707240e38133035923e63c6878a91e3057447848f789ea23d63a688f38f321d62478c5350322012c2ee48ef8ef223b6374875909e923ae049886a91d31be4473c76d0ea51c3e373870e91cb110c229834c91c71e3439548e1807e010416548df851a1a4246ec34b08c5236e37086f691b3194c33948d786fa176a46ac78b11a71e343bd48d18ef61bd63c686f4919f1994333834c919b14540ba88709197052c464c15b000d231e29788c582ea063a461c05f000d23062228459069922fe1ea83ed0fa922f643c83d510f522ee41d88b98a3220f245bc8950a32225a45ac301075d22ce459889b0a322272459c51f0a2a228a458c8390a3e20f2457c14b000d) (q (ReplayFast.packedGroup 6 0x1ae246ec2291662039c0d788dd16212cce1c48649076e29f43bc48dd8cde07dc46e4b2f91aa2bba46ec12905de0bc415882a101de237435ec023009d1aee35e85ff0d75253e25288dd93ea0bba27dc34911b911962fa86b481cf08a41368425073619bc22f846509f6039c59787cf162214d41ef863b129e1df4458877f05e61e3c5778679108615540f582c1166613ba4a7c63b0a6a253c16382c9008a01a402e8023162f27c4003494f9652218431386490a3a215c0148b1713e2057c0038933129d2cbe337839b08be2cbc59fc6c901da0bc2598c21f0f952cbe364845f023e043c0228b31057216a42be845b119e104435d40e789f6109423283df0cde0e6c22f8229167e1b24597821f0f960adc17780e705d12cbe337839b08be046c3648b45165e087c41c4b45828a15ac10f8b410d920bbc15882b710592d0632988fe967f09b43e7885f028a15ac33c821f0f161e3c417878d0efe1dec3a88b410a2214542918b3d90c22cf442b44fb8cde0e6c23283df045209b40d78425166a13ec3e788630aca19e43c5878f0f1a1dfc3bd8751167e217c0a28b42967f09b42b286790f1e1dfc396878b0f1a1dec59f85110a32149443088570052087c462882e967f0f7c5898649043e216c31185e30c4e20bc049839d10c20bcc25f852b02ea13942fe821889f719bc1cd81af166a109423283df045209b427d87dd0aca19e43c5878f0f1a1dfc3bd872d0ea2268410f87cb056e18ec5a187d9167e144429586490c4e1f6a5a1c51f1683134c2f08648967f0f7c593839d05e613bc0a6815f000e24cc10b8215013205d43ea87db0a322c4a593c5e3071219243ea85190a4a1f6c59387d093431e3c3bf872d07be050c0a286e50fb21444277864385e60e9227dc66f073606bc59a842508ca0f7c22f811b09f6050c32189a1056e18ec59f84ef06b6116c1a5866708221afc59485b503a6062259fc26d0a221b9457786790aca214413c82e693430f7c13689a10a221b9433c85650f7d2686321814309de0bcc1ef826d043e20f41d285650e631cc44d0867891631df43bd877f0f1a1e3c39586750bd20e72277c4ef0bf213a2321c14502860f7c1368ae30cf21b94321821f11611b963c7877f0e5a1e2c3c6877b0c921b862f1839e8c87227428888b30a4a05d44378029031913ee212846507be09b427d86e1056e18ec57186790f121e2c3cc878d0e6a1dec37285110c8622cc10d851f0a4a21bc59ec1751611086e0ba821b01262cee4468b3987120eda571c56b0aca2272372c42504da19242f285df0cea28543ca46e1884a09b410f883d116220e42b286e115c513ee10f87ad08ca19bc1cd845f056e18ec37284fb0c1e130c10b808b166f01a400346e58dca2cce10b8215011604c459946e582be284a27dc42504da0f7c10f866f073606bc59a86e5068e0d241ad84ed09d217f42fa85f709f62cdc15b82170126023c2404b378a222cda372c42504da0f7c10f866f073606bc59a845b0696199c20884fb05e61b9227dc4ed09d217f42fa851109f62cde41e85650a5619e441d878b0c4e1b7a27dc2b7042a1afc0e984fb0b692cd61b085910696116a599c15f000d1196114885d08ca1f5a598c0450b5217542ec853306ae0e02596c53309c911965968b2f043e20da22fc465068e117a597c2b714e62cbc0b8811300892cbe31d82150436182c049808f0d7210442404b2d884a1b2410f8837056e18ec59686290c4e221c44a809302ea086a596c26d112e159433c87950e221bf43c5878d0ef62cb444981450a3e2b8e57181fa965b2ca445b864907c60f3c43688870a6e00a4049821714262cae00a8190965314ac0ba84bf042a086c2858a1301260c540b2c02102c92c9e0ba8a80964b12fc26085ba964719043094b218a9a069a1b9c031163e001c00d8157009e07041b9819f06992c7e0a4819b03812c760cd81409637009c0c74b1983be095c0fd4b178452064401487ce962b19343514b138c521922389c7770e252c4610f882e961f18a4586c51f0c912c2e05b80a180a20282584c029031d1da63be877f0ed12c1e19d8a4706852c162ff85f50b021a3a581c3c3078a0e4c2414b0180920024059802a95ff13dc4798788923b24741cf4afd8ca62bee21b867495eb2bd41e04af98c060eba57bc44308452bd63088216933f086410b81d1133d0cb61e0832d078d2bce56e8a390ce92bc63358a7a95df095c4e24aed8a6a2282575c5ff04292ba601489f115cf01a4572c05d000d2b8e2f585ef0cee2b863a984d295bf00a419f4add88620e7a56dc31314b61414262834c95b317a41cf4ad78c3a2ada555c2f515552b5633b8ad394720e7a568c97709a12b3e0b68964959b1d4c26849bf8216123a3a9c9bf0ea52b2e14482008dd726843754ac98abe19ca563c3550bb923a647481fa958b04142424ac38cba1f0a560c0ff01912afe38782de957b05d410a4abb8c921d3c5244ab992fa0e7a55bc15d04012ad61af84ec9567149c2734ab186d2123a557c09904312ab631588408e431c841a24aab89721342554c09307852a9e17a852109ad2a962198aa0954713542f683a095430f7417a83a4953f189c4534a9d8c0e17dc29b84e69537024c10b4a998a56139a54bc2a305cd2a560568186952714e42ee4a518116001a391ca030cbe18242fb8a508df3) (ReplayFast.packedGroup 6 0x1924395c77d0ef61dfc3c6878f0e562b6e56c86749467268433789f3084a008c00e8a130d520bbc17386d308be28c413c863f10aa229c577851d0dbf1b7c3c54a31842e085404789ea9343188c3148a5b112205d44638093003a2b6a06fc12905560acc15a82a1008a03bc1be86bc812319bc1cd80911466037a048c6230c4a18a43158a5b0fc22244420852d13e60fec4d083130126024454383c5004a05ec5184a3384da10943be87850efe1c443c786fd146619d433c864d0ad61f84450853300522ba60c88a8d828607ea06fc26d035e2ba43f080df06ee1b4c212864d0cea1e243cc87970cde07dc29c85db166a16542208415082e1a8415182ef05d2241c15081cf1476091c01089e081bf10941368ae90fc2193433a878b0f1a1d143c487990f2e1cd41cd866f08be1f5c1ef821f0c921f2c2888b3b16ba1f6c54684070c82037c5ac8b5e81bf043c04d82b505ce037c0834b5f88be011408f802706f603ac0274b5d918e05d431f80270042284c3548214951b14443eb83df0fc20e6c27885150fb22a343ea8b3d87122372546c45f0c822cf4546811f021e01145acc2b316a61bb259ec64106ae0dec22d841307820ef404d83290dda0112546c64108be2cf422d84130782026c5ac820b15192d6617380ef16a61bb4027804496a7009c010804514262d0e0b88214967b0d241ad8361068613bc2eb802102fe16ec50982b304292cee212846708221a7c245845b0b2a0d9c1b085d695d319bc1cd89f315d214e459d4ae988be14e45744b3b88061b4c1bb84b308222cd62ed85dd06c215041a649f3823604a422f494f802a021245bc7990e6a0eda2d6c0e7045209b4212839b0cde16b443187dd1156193431286750f121e2c3cc878d0e6a1e5c3bd821b10e6253c59d8029043e20f41fd88b7012627cc22f494f87be0f3c44b888d116f087c41e86e1812600a44ba421b8c4a0f8c324821f0a221474291883d1146227431f8175043612fc45b45ad81ce08a413684250aca19e43c5878d0ef616b43708a5b153e253c3244a9f8a32149443846e18dc2253e1f187b2913318f44a746e1913209b42b286790f1e1dfc396878b0f1a1dec37086490a222a7a56dca1304312a7e13685650cf21e2c3c6877b0f121e643cb8649043e147c292886f10ee1f44418886b097e19343208175165222de28382a30b2a1a8244cc26d0aca19e43c5878d0ef60ec431483cf0c922c3c10f85110a4a21bc41884bf02ea18fc18a850a8b5b109413685650cf21e3c3bf872d0b5a1d461c483cf073d16b6212822901ce16b4337839b08be22dc3a883df0fae221c29889a08ea3109411480e70b5a19bc1cd845f116e09b42b286790f161e343bd87510fae226444389a10c4a286a3a8c425045219bc1cd81af0b5a2cd4073845f116e1d440148531134223145a349a187f618f41898af508b622ee209841107791d4613685650cf21e2c3c6877b043e1e3c3bf87510faa26843e58b4302ea2a043ec48b784da159433c878b0f1a1dec45b8a5b0f720f7c32488bb0a321f6a45dc26d0aca19e43c5878d0ef622ec324811b0a32218252dc625153d22ee13685650cf21e2c3c6877b0c92087c28c88bb1116024c1fd8029016d22de13685650cf21e2c3c6877b0f121e6439a862907120f3c32488b70a32229c46ec469076916b611487a511ba1ec2048c4030c7a0c4c52d8af506822b6c1a6849306f216b404883c48a930fdc31e85310626296c57a8adb069a1524285817516612bd61ad835706712bc63128af10fb618f418989cd078a1834233869f0b2a14c42824af18c4a166c34f86a108ce0a8c10f87cb0c822bd246ec42504da159433c87890f321cd41cd88dd15e218a41c483cf076d2bc6212826d0aca19e409484030f2a1c4437e81af0cde07dc01480b700a22bc40428017160e128c1bc82f1054226ac1774af18052100c09480b700a2113c22080ed01b601a41a68007043e20d40b68af110922c640a18145031a14dc44448dd843e00a44ba80930f590e8e2988313067e0ef4179838707451aa615a82b300890bae208834c81cf039c114826d035e19bc0fb88dd0c761aa459e87cf056e2d4c35c860b0cd2233c10a844f02e20a8448382ea96a7125c1774b3d967a04a415b82ee969f18ec35d86b90c16152c10a81750b692cf631d8b3d0c52189c42d886107f211d404981750782184410c4b3d969e06bc2128b3d16a6125c0938b5896a72d5c31d842516a612742488b590d7a0d8c46786b50b420d342208b5b801e00f25acc63b16aa1aec35c85a90c160114047821696af18ec011801d14262d5410b8215011627225aac2c7059201125a9c63b016e024c047885b07120e7c39487990e6a0ed423384b306fa0dc402288cf058e1ae259ec8630aca19e43c5878d0ef6192428885190a4a2cf25a8c37909652d3e31d83c907c60f3c42b885b005211d404980b70782049c308899e8d5318ec21286c70d96127c25387cf10c6159433c878b0f1a1dec5a486a90c920f8c1e7885710b62d360148b4b812602da354c63b0a22147c28c885f10c212fc0ba8b290d52141a5a4c6290c4e216c430894f82ea2a1a46ec0e711ba1b2c58848dd81ce08a446e8b31162206bc33781f7129d2c2e01f802316152d1e10f8834929f12944a78a7305e20ac407682a0812302440224b4593ea))) (q (q (ReplayFast.packedGroup 6 0x4762d485d881bf2b4c33a40dd8ef6286a044c0350112037c06e40e381260efa06fc28f02460b9c1478123084a0a8c11482f10946037c0ef865304ae2bbc3c487990e0a08c40c980e30ca6071c0e08555028623fa06fc2ab0f9a037c35440e380621aa206ec089124e00d421282290f9e0474071845b1086194c12b83730a9a03744318b2f0389037607680dc8a9b188c3148b4907f2216a1b9c3e3079e215c42d80290126278a0e2cb7914de2dda06ec0350112249c11487cf01c6116c4218653089e109457787890f161e643c687970ef60374433863b0d8e071206ec9270ae60474312857706e616542a685a30d3e071c233803101ba011404781068aef144429c864907c6215a1b9c5d50946175a071c0ed054604744938441089e10941b9884303be194c12b8aef0f121e6438282310326038c433863b16aa233c01886bd038e128c24985410d69038e0718863084a1104493837310862bbc3c487990f2e095c32982a3023a189451e86a10aee15042a1859b10be2184537863f02ea143c1e48a871253291c2834373823a07ac335819f144224a41b940e38546249c2b980e310ce03b451ec64d084a2cfc42181df04ae2bbc3c487990e0a08c40c980eb038d116e0f582830cd6067c11f41c5919e168435b40e591aa19c2071c6c7038a2d52044c0890b7a1ec4147866f006a28f422d82e705d2039408f810f0daa011431d8171042a182c50981570392070453c81cf08221afa044c7b1051e00d451e866f073608a4071828f084a116c17382e913e6047c08787cd0fba011412b8aef0d9205c43c58b7b0f1a1894044877b16ba14e432487db031214540ac87d888b719bc1cd822901c60a3c15b82b30d52047c01882f10daa116c0278b7f0f9a1f8412b802701112dfe354811f0d79116e1ab85cf08b60d2c47d40e3851e0aac07182e6947b0f241ef888715d226240498a3d05ce02dc01286a896fb0d5c1b085d896f708a43f04b798c4e14643244a21850607ac5104b7790c2217c594c63f1651288605e85ff14620af45104b758afe13ba01ac091006a1ea24d0c66b0a82151c4d086b6827704f409d861295cb09bc12b87e89343181411f4741818e09020e2c37d134100d65af8741038a1094588821f10620f8c01a882d03be095c57787950f1e1c443bf86fd0e5a07ec1d281430dca133c17985110a4a2b9441c4b6d8a4a192201ac66f073627cc0fb8277006a0b9c17889ab0946127c01186bd016e00bc5b6403584ee249c0cf866b006a0b9c17889ab09461af259fc927033e19ac0e38035850600d23a0c74101221ea23a0c66f0736117c3d8828f038a1d045568b5f13e60bc417386c913ea00c435e835706fd2b96277857f10791d063d881c5131219bc1cd845f084a087c1148b5f106227cc3a0882d04ae2bbc3c5878d0ef61924292883d167e02244204741851e0b9c17882b113561b5401880230d7a2c7c2e88ae503211c2e385874096d7055c003498987c60f7c43642438c7a250a0e2c0910f622dac5af87a90cde0e6c12189f303ee00a44ba8051131213ec042800302ae003c0c881870a6e14c40be81cb038a0d842c6498980520a3c075806905ce001c4c481d114212dce46a8674877f0efc30183c4951b10945778a8d10aa09bc5b8c64d0ce92dbe4f98379004a013c018802f12ea2db6028808496d72d7c04887a90f6219bc1cd89f30122090c5b5845f051e0b9a5b5cb6b0cde0e6c22f828f0cde0e6c4f989f50daa0bc25b5c66f0736117c1478041004a00c402e8069000e26260a489f114220704298890a848726245af423d8486182c11e4aad8c4a2ab2574c3df07ce1f5a4c4c02907362624574488787be0f3c4434b69882a105c1204b678c5218ac41a4b6590962154234884895d319bc22f8539032227c45748ae582ae2b924c4c98915d12d8e2c285d8931326240148b5f843e08a43e549898da614e44c48b5f16c3055c0c84b5f86ee14e42ee836107362d7c1fb8311067a176c18c8503031d2d7e188834295d3087c4004a8d924e1fa2231c0cb08c526862d085730bb116b624b812b120e27d42d486ba806b00d406e89e10489039e04683c081bf00c435e409181ce08a42d687b10122037c4d04a3387120e7a06fc26d035e0e6c33781f701120f8c1ef87d110da27cc36982f105de037c499c21f10610226212864d0cea1e3c3bf872d0f2a1c4437e878b0f1a1dec3c487990e6a18941cd866f0c92087c5ac80890fa220c44f984e9004600743548a1305de28c4369864110da2cf443544e98a222ba2044c4250c9a19d43c7877f0e5a2d64312878b0f1a1dec3248511043e1e5438886fd0f121e6439a851d0a4624cc3e5883910762ba425f84250c9a19d43ca87110dfa0e6c00e80890bea2a345af4089803a008c25f839b084a193433a87950e221bf4519817f02e605bc022800701122d941868b6309d22d842aa883507122b525b2c35b06c213a25b1c34d061a15bc2744b61872a104405a83c096bf139c2758361061928ce5468188926728cc3ed87d90c7e05d446384bf0312142c0058933029a0c545578006946719bc5198ae896b317c41cf4a3380460074519863f0d52284c5184a33803a008c1cd89f314261aa41778a310da6190444a8b3d11152686048826d0fc221dc10f884107c60e6c21289a11466231c453851d1677) (ReplayFast.packedGroup 6 0x1c2e295870a817b0a0c05e46f18cc21bc2381c7770e051bbe3bb86ee8e3f1e1c38f47118efe1c4239ac74b0e751c6e3a5871a8e5b1db43b5472b8eda1d7a38cc76d0e31103e3cc840e8be71dd42f947118ee617ca29fc7630a7d103e39e840e8e1718dc53040bd83d602f2382c3d516251bf629c8b1a8de30e3c57b401f8802007a372c51514911b860f58a228c8b07ac5034549805225ba29ec5231199133e30e8900878b072c4854231910e22f210dc1cf1641024606d8a7481071ec40d7803501061524572822904360f241f183df079e1914323809116be1f1457484fb0f9a1f4421d89f30c82077c3298aef16f61e243ca87990e221c143ac87970dfa2c640a1823105460bbc36987dd15e2026c5a981910a6e14c43ec83730fb502463238645079e0f7c1f183c915ca07dc04884cf08760f3c1f183c9073614f44f986e10c9a19d43c487990f2e0f1437880290dc91bc64fd886a8dcb02dc0288093011e02144358015002e061c583817106f201121e2c2a3162a119c25683c506f21aa2370c891169a21da29ec3c9110e2d344c442318ca608c41198b150d4214f405d8197832e11ac38586f089d30adc36482ee899f1fb43f986e10fe1024610f839b03ee1f9c4168831106e20d421d8aef005202444b3878912ea20f44208799011a1d640428015032214dc298883910760dce2cd8904843708a457287a708762884395878b0c92144410d87cd15de1e543c787110efe1bf43968b19073e0e940a184cf05e61f645938b750fb9086e572878b1442086c15b82ef0d921b9210dcae50e561e2c324851114420dcc32686750f121e543c787990e221dfc39a87970dfa1cb45ac83a503f60bcc0a18a3716ea2d640fd81430c9214442748189005205d454f821a946f1e3c3bf872d074a19243ca87110dfa2d640fd84cf02860e7c1c4851109d20624011801d02e21aa402288891426129a3c6c51d10891e2e2ef85e301bd1b96395864914421b9457787950f1e1c443bf86fd0e5a2d5c27446e58a2221445ab851f03220564426437395ca2154577878b0f2a1e3c3c687110efe1dec37e872d16320e7c1d281430dca133c2f182f30a22228427484ef005215fc1b94a21843e2d7c4168aef0f161e543c7878d0e221dfc3bd86fd0e5a2c641cf83a502861b9426785e305e6144441c84e909de00a42bf88310a4a20f250dc01d142527ee1fc8641012602dc542821693e70adc36582ee93c7008c35449678d9611d4257454981061ec401a8277043e0b9c15182ab055a0abc1588b5f0fce0114556884104de10ec011864d0cea1e243c587950f1e1e643c687110efe1e5c3bd86fd0e5a2c5423384e907920f8c1ef88310a9220da274c64916b213a20d6c63d062614120a8c31315bd024636989fa81071ec401a839b03ee0a3c0a88b5f05ce024414782b3056a1aa401880f100a6020c0648003002a0d2c0d649278c0217d42764345868a259c39f477187ce1e920d6c1ad0381173e00d818681230a3c04889aa82a31ec401a828f05ce0bc43378771128e1aa415982b5006203c402e806901920d1c1a588fb000e173c369858d02a2070409c89268b9f00c415b866f0daa173c35e4947843e1eb23b8c28f05ce1dc44d5477d8efa251c350492780462842483c59509e923fe23386be89af0bd43c088e709ad23ae3cc870491a71e2c4698b7891af130c0a048998132085a048c031012203c400a80bf01051dc60188b1f15cd16b628e86488aef1e643b8454d8cd608fa2a4c379095908ee4a4877881230a0c078823b038100d604880350f51071635e836316b502260878044806b00d404481c50f6113ee1e783e70fa9129e320809b042d0e8e1b08363038d07160e283a30cde0e6c27d845f084a153434d84a715ca2a3411487890f161e543c787cd0f321e34388877f03be1d643cb877b0dfa1cb40fd81430a920bbc08b890702e2061c0c485110dca0f8c1e787d10faa19045a945498452189432683a30cde0e6c22f84250da6127c3ee857707c60f3c32387d10faa2bc4320809b16a615240c887db0a6e166c27a84b90fb1129e0e283a30cde0e6c22f8277094d15360e283a30cde0e6c22f854d16f61b2c31d82ef092e2d3c35c81710c160852253c2e7094e0ba22a6c1c5074619bc1cd845f0da60bbc2d68b7a87470aac15b82a30cde0e6c27d845f084a2a343c4878b0f1e1e643c6877f0f2e1dec3968b7b0c9a18943508b150b2a119c354854d0aee0f241f183cf07ce1f443ea87dd004e19042cd83a30fb515de312864904521f7428f839f164e1f622a6c12b0da60df446b84b30a220f2432441c58cde0e6c27d845f084a27cc0e282e705de09dc36584a3093e1254546878b0f1a1dec3c487990f2e1cd417786d30d960b9c12481f7073615342bb83e3079e0f1401489750126022c583801701090f1643586411132024c18b83c48aef189432485110aee00a44ba83430322006451b45778c4a1924326821b14de149454f8b2910dd086e10d88728a9b0dcc0148975012628dc00b8b06838b1aa41558ae5056e19bc1cd89f309f6117c21281f700462dbc0e28a8d0f161e543c687110ef61bf41b986250a9a077c274864907920f8c1e788eb016d1536428884508b70f8c5b64373915621dc1f185250dc9071601182b3056e1b4c1be88c705e21af42dd81bf0bb1)) (q (ReplayFast.packedGroup 6 0x902353c3890d4e2b72620c267139530fe1ae8310987b216c0ec880a987721840ec880e91b709e404482e68e6f17c439b40878c5e021a39bc8db03f51a9e39b86a6987307340d34b1992462c6261bc2ab05d130d615c85a90d6d30ce2af8c318972144c269498f931e1232613c62f08d229f43534095812a001a375c1ef0d52309c02240a58dd60292617c5410b7530b62cd8789185723cc614408788d2166c0438c298972144c27a4c27812a085a612c0290321308e0138190984303ec04f44898f221cb43c489490a26166c51684890d3d307e0f681790431255600480b68fb727dc58a42d98c9a18b42cd8a4512aa1e2416c87da983b003418848db8df6236c47e878f15b5306e21d83d0983307b40034aaf886e25724e0c64d15f526960f78aae8427269410947618c5e0f4c23487610bce17b44e04c178d9e176a392c6190e49143631e85310626143260ac85504ba1ff2609c1cd03a2050255ac3651569264e30e815313252b6656c86709823193c2ae8672981f0e842f684d0981b024c32083f512ad2b8657089ca980f18dc603417b8c7e05ea5d2cba50ef1302e3a784d2981315844014c078b620ae435b4c0580e2001a601c08f016d261e10c8611130d3006014834097ff149c5fe498b85ea262a5fec4bf17f718542724089823e02225fcc59f098a141a36dc6170db50ed62f483b496bb09b45ae861d10312d76124826d04e220643f4815d16b9290e30a8a4297ef046c1784bf5856e0ba25edcbdb0ce52fce3bc8bf191e629f45b783b297df0d9c2ed4a05940a2d725f6c8030ad6213239fc041005511b639f846c97d729f41dc4be98d4625ac2464a4994921a825f3c9750b3629225f2c94912e92f8e53e8b3897c312fc261817c97bf166c4284bdd8e561cba5d3c467174d2f6e2f384d095e70e242188af297b319344aec95d0ce92f5e004801503192f561b4851b14592f4e0328077000d243e085890e931f263c3a24bd181262aa41df86110d56085a1b9c5130c5a0dca072c0e50c912f3e17984d0979b0a244f9476f8ede0ee25e0c4c309d6139c2c3830c82070f0c1de810300a20272484c35b06211c0648489748dff1c0437f87350f3a2f025e5c06f000d2c0e1df83c31606184408284a6979305544e9492d842a0a8c49686a4977f2efc272495992b20e725e3c38d075d2f162f684f2978713143094bc1876a17a44c44bbf80320c325dec5610b812eee33084430d25263e471839e8db7263c2b8858111ca1b6a3b0c4f3010f1d843ae87350f3a0ecc2f48b8a8103020400080869773047c1784bb787120e7c1d9873791c61cda5dac57106992ece26889a907392ec607c8484975f01c44bc4bad92da13b22e1c43306d20f7408685c297570a3456b4ba992922622521c57b0d22290c30384e48edf1cd43b045c3891e1dbc2e14ba7920e1ad25d2c8f309ed2e8e25f850a9743110c1a649d98a6a27625cfc82d0ca620fa5cec247047e09e406347118e221e3a5cdc26304a220625ccc43b15a62dd25cbc1cb172d02fe0f980bf04812e5e09c81a6972b05540f2827d040127be0f589ee97270ebc52bc017061d05ee3548215042e05ec52b4b9183c608625c7c6a905dd2d8e1ba8b62971b0a2c3f4471789a21c5c1914955948a25542e04b8b8c5e11a434f4b898ce625542df4b8188762e045ba4b8785120bc25c2c4d10bda0e72267c4c3099d273604c839513990f461e88a3291bb0e2431788dc97070e5c0f4861297031e3c4e183a496ff1e3c4e1839c96ef165434f4b758ca6097448b4b6f8bda13da5b6c52d0c7e131c0bc850696bb08040f481e715ed2b2e30e816315952d6e04d804496b3094412b881a96af0aa435046d38da61ee25a9c7b90da61efa5a7c38b07392d361f788688b3316643504a1d856e2872536c61914d9289e31e8a269693130c2764b3f8a660c32597c61d113d2cb623386a2965318542bd868e964f0d342c088629643209c2bd8822963718a43534b13917a1ffa583c62b102d2bde03a800695e31b143e1442d8d861b0444b435186a20d3c1d24353873e0d4c1d040cf819e0e7a207c38b017610b4206840e88d710342354aef854625d256fc6c50d9e22aa556c5890c2a1a5a206c38b081a0e7a515ca2b09d92a9e15286a295470a944fd4a9f85220bc2546c4c3000d2a1e3a1848c950b119c2abc59b0c5a1a7a25dc5570976134a213c38b084e0e7a53cc2fd165929d617e852909c9298605c8467084529264a985c09403197c2ba86968e4b0a6434946db94021a4a1b6c36d0db61c9238bc99b0e2d291e32b82a5131128f62a085b4946f085410c810100a2027a3b7c7490edd288e028800694430f84505c433073d281e32b898893f7195c4ba49f383c608024e0c92d0d3d26263178a0a92eb18b42cd86a092df12e427b496785ea2a8a492c0fd020a108a485c2911203160c34a48cd8cbe198449548bd8b1622d62bc834c910f1584553483b83ce053c10047f38626141430683bc8fb7252435047998c6e16ac2824797855609dc1734787833615341a6477f90620fbc3e547778eee24943e8477787b20fbc3ea477587da0fa43e84773877e0f0431e8316804b00941bd804e8edb186c45a476b8cda1cf412047638036013a3afc60513811d6630d84ec8e9707c412245098a121804286473d8186001a39dc5730699) (ReplayFast.packedGroup 6 0x1e9268ac17504250eee28783bb0d7d02fe33480be93df024c4f74d138cce11ec35a4d11820a0b2a4edc61502b2276a687c2fd09d5343614286908d5f182c30482170d5e0f02685c1751a12011430785b1125134265aa8a3093bb05b44ee4d079a0e0f2c1ee886a9a0f21e41e988689a0b178c17a83dd0739340e0ba8ce70431059629581649a03007400a818699ff2dfc5b849e993d21f3a453c8a70c5a18bc4454cf982ea26945454b4d87ce2d325acc3ef0f6524a6494850e84c707dc67c8b5904c6210a67cccf910c933d667a8cfd84c2092c3f44bf58d8a2fd267dc88f04ae212267cc24b10a533de42c8263110533d642182550fd52ee61498bb899e7189c314888a99cf05d4385cbd71425016e1c6852b097e186c5338cf3107e1b1432e89fd0e16339c309834d08f61bc44f0805a99e705d415b8a130429016e35c80fd00b533c6678889d0a4621ca678c5250a3e21ba22ac38d07e61152677c3950c2533b631487b699d709543fd405b80b60312674c62916ce22344d8c6c90b4a26c2673c61b08a6161c4e849fd8d8a27f2504c1eb14113396028807c82f305e44b24b2790c615c45934ce385f60d32670c6250f85337e43d84510fdd229e45386331121337602d84228a0f169428346358c6a18cc41a45518aa2050257dc5df15f5334e1c68cd293cb2794432826d10092da65b4834c951714ac5454cdb802e0eba52bc3af13ae295a66cc8e709a1335e025818e99ab106c3094cd387e61db2668c0170675333e1828006999b005c5094ccb83d60862664c1e317551bfe23486fe953719040f58a9a998f157c28f8ca48483159433941a7834e0902627c215189e084a662c11b05cd28e617a855f073a0b7651c867085ab0b7416a8be89987022c10c4cc18c822a6a65fc4b9138e2aaa65ec641124132ee29a815d031132e630c8994963f17cc15e8044806f0a0c01b8b1e996f00d442c4cb58c5e20823c3c8f306e512c633586690b6d030625887b8817b20a410f883e806f000c0608283006e02f43c34b1d82de2c72659c74f0dc932c633189618c2e25823a5c949059f19344c440bd8336000c060828303e200dc018834d1356285c264874b0cd603f405e82cf182607540de8552995f209c4ba882488ab0bec22a83ae995b1a441b08692941f177c339466d842e17f430581e30d1e20a2060c283018219b44f08a0e847b0ab411e4cab8c1630d2654c5db06b21752653c8d51395329621883df01c9328e2b785a10bb132862918c0f85ea0f8c6074c9f88620e9264ec5710d29326e4a2864883470ab40d1823e993315ac17a8c5e95b3238c47c8ad8967f13b4273835b167d1d2e335874a992f15bc2734c95806a20ca2a6c5470a99039e1ca80e681bf10ec1c483cd01bd323e2f98215028207341664b1d83e2131c0a48b1c863b1c6c18e473b8b0a1cea043c3cb010d12263168488952318545484a4d8c822932613c4310c9a19d432d8788925b18bc49648dd8796237232dc3cb184d103e32d840e978318cc647495b84d2256a579c3cb15e52a460018bc08f0f07c43c3416582ca2a42526c3fb14992bf612e8afc96bb096c5ae4a2b8c2a28aa385c6c50e15030e33680c28607186c1814c758c0a31d2555c5171555314629b8c50989714dc6254c358d9230d262ac63b18a92aa63208aa8956712fc55949d98c2a276253ac4bf14e929e62be8a7896370f3c58d49a58c822692631c64118c52ffe2bd8bfe94031854500490b8d9e242a3ccc4c50f31324e2ff8601039a07542a94c39833208fa5eec411090922de25c8389079a0bd427b8bdd074113561c484b90a2e0bd426a88b70e992f3e2fa860112292476219891d03f503662ff860501b12e762bc86908ed72f3c1d741f38972145c26940fb848e03ec5ce41a7855a091409981a68187030c0f9800500020d2c3b58c390489324628d8c8f94fa23cc5e283b6991b08a43d54c8b82ea18fc5d145898b120722644c2f50741321e15581eb042932160ab85ce989f190402c49858c7e2612195c3c706560f024c2c1750a62313c4c241658a6e0592627c60f0c0205d42988c4e990723e43384c8185c61a3a63fc53709c90c0e1808537060531f603b806513312ee61748bb90d512e8e2958ba298f715d43484c798546281a63bc4251541240e25b85ed120613aa63ac61104120f1a639c6ed02e231cc005818898e7010401586ec98e31aa42538044857b07ac0b882bd042931be30883bc986305142b08c3098db0a44174401b80360642635c2290446205a3b0c51b0b361d82634c0090321319e4fb89fa98cb131c0b78506959f00145674c63872a02641e34c618a2e25ba2f9c2190202085229fc3b70e6a17ca0cac597032a14fa3aac7350ea9315e2b0814511d230c21f5c3eb06d2315a62fc6770f1e270c4bb8b8498bb09b40a281fa98b71fc4147880a92b710dc086895a98b31d4c33c491b923613aa62bc10b086e256e247895b0cf131560b882c704292b3e0f68ace8df307b437c4c5380a2085a5b7cb6f076d1a9e1eb86a698a30084182833c984305d410c47378e6e037a02cc0591841313e10a8c4d831e009c35448db83d60aac10a817111b5312e0108c4982be06424c7c10d0866263a353c62f0d4d311e03388ca932b079c4ca46a788d21a9a622c2a9140d1cc621d8731073d310e33181e50502)))) (q (q (q (ReplayFast.packedGroup 6 0x21840f183c90c820fd41fd821710b20c5c42b82a300d614743f5864908661de43bd894911c632c41cf42d581560b52321c5150dbd175e3a4878285af119c5ec42d599f20a1c1e486a3129a100416a887f111611a416b884f00d6291c4b587f685af21fc0358c410fee338445242d58052100414386a306320f2416a846910f20b5c5b282a50d4a01ac3f8810d0866175c3248515135a22222ebc2a50cae1de43c189490e922a8c350848f111a16541b381910bae0cf40ad815d187d0b5e200887900520f2403587f1021a10cc620888f0c9a09a433a878f0f26270c4a287490c92123c28883670c860cf216ac02908020f2416b86490a22145416a806b0e8a00a45538959135a21f24acc95912d725ac4a54aa780521fd44d6c9dd0e6925661c4898f12b11d1659e8849154e1d0a16ac1e3079201ac3a28c4105aa220c3f7864d13590b561c48bc30c9a10c416a8c269787263c3fd474590f21fc459e888908661d144de815d0c3a23e4405820104ca0a045b8888e85af0f243bc878312921d2416b806b167a2564523894b108d0b5e3c187490ef623e41e4806b167a310416b88830fde2f0c4e042d78f061d243bc894912960b5c3fd4c418c320a045f4c9950e692cf643c894b0fe1253667c86a3101f01cc20247a19116203c44d86490ef21dec4a488f9148e3104427828111491a8e0f182870c820fd41fd89b7042e0c5c03586a308ce318c5e546a385461ed41e486a30fee04342198be90c9a195c4528b3d109d1a8e1e486a30f421e743a489450c9214744a646a38d46195c67d8b3d0f5d33ee58a87c097e72fcc3244cf999da1ec252cc51d14b21922676c2270f551916322801d0046011415f89a3000d33a6113881e954f25245534ce184d2309a5efc6490a2a208a352c5110c921de44a485390d4a11a45b28aa3111927ae4f582128d4b144429c86490ef2252435186a50cae2f7a65ac4330f4d32c61c385e9165a0f1a64dc2271039306611387e4817f01740348c190c8202fa553c657154d307e1138818819f033c2464c0799361e725e1c073110609a403587ee967b18640f18281040202ac5c881310e690b5e613843105ad2a863318d0c85af2c5416b848c94b32fac3bc4a33844e20824f6c2610fc50a1e143863f02ea02ac5c849ad821a09a4557473580be2f2a36cc7a10e6a0ee2143c63f079205d452c886710ba0a1c3f586d910b60ed439487790c922e8c20088590e9710cc51943b590b611a41da46d982ea18fc1e4809307ea0fec10c885910ae0594219885f1542148c4d6428794b2217443381750c7e0f24603885b050e210c32b89ed0f421e7439a89450c922e8c2008b3d10b10a1e52c885d10ce301c42d846902ea18fc1e481eb1996085404580b10546231c36c8863050e1004298885903122c6c5448a7d10be1de4587428790b621741e48ba317861924143874a980f05d431f83c901260fd41fd89a5043223a442c8857000e059400e8d0310be1444297864910c6061c3bd814302ae266c44388049747215c18a85231746217a5e1c85b10ba0f2442b84050a4a32c4324874b90ca1d2c3bc4a5994b21ee25dac74915612e6e3bc864894b305d431f83c9044e20ac5cd882108d229645cd8175080a00a4298818e973705d431f83c901260fd41fd8219103e20740b28d031046144429782f50c92209c3c1836906392966200881d062a2e8c41185230c921de41daca7d12920ed44f64a4d94fa2c6a4f6c46902ea18fc4c4869f0546165410a860f125126c63bc8a7d130f2ce43db49598fe2291c3f4480186b6200248ec483078d23a631f8c1e906f238c55042639736098c414480197fe15ec186801915651f5e2348389184e1fec43a889f021a10cc17a89590919037e32680de8c4705d40f184c70296323a283c65f1785002e0058019067905e6002817888ff016c65a882a80b7016c31387bc877701840388a13017f27b4003405b9a36016c670862302ea33b423a8d1701260fe44c3405b8c561eb423f805b19c208a42ef862302ea293415b8213042a024c67c89850c1e182c3eb87df0fb21f4428389b1017e1f742af8369171216541dd4799918e218a2f2c229044e1f3a23fc05b19c218a411485df0c461f54447817508fe0adc6438d150df2085467d808b011e342c307860b02ca001c09285cf19ce24a46748889002214442ca855f0d7a0d9c5c4447f8c52089c42d405b8c5634743118ce116ce08a43e58799106220dc52c883d0a4a197433785e10bca089c41786c5180e244423f89f500460bc41248291052620043f3805b107215840a288e909a5016e31582290f96188c6708b670f3220c41f485e30bca14ac02d81911066050c48e447f94e611fc35c4a598b4a14bc3608ca91a262ed42ea479987f60c4c014853102a21e641a08355069a11ec52c4d1d99c2197468b8a4d0d8a0adc603891105dd293668b8ce10bc2188c67680931a3a05d44d282190c1e18440f68a4d02ca3014283822710b22174003885710be0f7c00e82f516aa231c6428863100a0da42b087168a0f14442838cf082cb17f4307817502ca284a68ecd1719da024c68a4d1b8c561eb205fc2b705a6092412b826f04da1f343e287c70cd22c7405f86e1000e022404180770fa53466148897e9183092430a897f0d221a4c2ba8801118209ac3f34d178452) (ReplayFast.packedGroup 6 0x22c43689290a16165428886a104761ba2436c4c717950cfe32683e31136222c17a83891a1610ec5bf891685b31e9406c8893073613c416c8a4710da1e6c0ae806f0632017c4bd8871067e211432b8972867f100c0148537067d25ce4358973079e24e24bdc875000e05b42a4493992ea08ec5bc4871901e017c49c486d912613c43cd831910da195c55c806f10e2100c014897b11662af4620884890e31864422828110e12ae6278879b0632227c44788750a2a0f3c20180290c9225ec3bc8ab9115121b627881e311260b4c18c8af717921ecc201802912f622cc4368abd879e26c4324486d89e2222455e880b0b3630f44364af789e20c6444f888f10ea14541e78403005219244bd877917ca22a2523c7a50a3a1ba41f1877914fa261c3cdc641012626dc39a42d98f4a036416c879b148e0574037805f12e600a429b8bc292e713344b98918948f19342788893148e245c58f84030052017c5b28af712f52d9603587f8963f01ac3f64a4789e21e243c78949128a2c542338a470c92144428a88b310de0ddc20180290682017c57bcaf70631291e1e483cf148e00a402f8abd15ef19045ec4abd863222344bdc53912f5291e18b80e310d51e6e278831b062e1e9406c88930a3a1ba41f1877914fa252458a8467130e0fe407142d98c9a25d43cd879d11f2251448b82d9148e01bc035805f0a32001c374816d0a921fb216cc5130abe0b62523c06b0fe9245e13489168dd30f8c32442d98c9a0b6416d8be687670e241e683b2854b005400340d9854e291c5748a47157a0a9460f82a303d61ba410a821301160e6c05480d9030d1ba615182a5183e2a6c519889302da05d40b883190dd2089c57b48b78a2e22da57bc825103a0f3c34e46e99226100c0148c03016e0114028837919a2001a34eca590a3a1a74374864895d3089c40b40d9802a0214003813301b11d065cb834b0cd61d0255ec2270f91291e15387ad0f4a017c4658a468ea7272c2b587530dc9291e3d282a300de017c003816d134602a40c34a3f8df2001a512c63f1579281602f88ca93cf054c51249b5932a263e57b87fa931b08ac3ef480f83ca203a4b5c8e30749224e34d82d31125058e13e816304011ce639c8a3e925b0e5404c83c091f708ac3d243a387460d8c5be81cf11f523a60f18bc8912708ac44948978c32225614c8a049127021c3d248018e260be23cfcb2910022ffa395c72b0f3d067e2bc819f038521fe1f68ae90fa521ee038898c8e03166c47989490e0121c64ca88c28a7f12e429f486d8ac22922043c0870f61218628a8904810f0884043470d83b22ac438682de90bb0804425c06f127d191611f864504891f5e00c80068f43204c12888028f33110c534476f860a13ba38cc59b1a350a6e14d89008c8b03f4063414f829e279a311c60518dd021e04387ac87a71cbc2f38cd8876b0bd44d9423182922daa06ecb391121021e3e18cf900e608c442e8cf910b20f7c043863f11d205d41da885b0ef211a41c48649125a2e8c42f8029161e1e62043c23110ba21641ef80dd10c2021c0148857062e2d9442d8641148d021e118885d19f2017c043864100de216c003816d02960634288896a810f037467c805f0462218442e885907be2f6418c885b08d2296442b8d13167a34740438862846333e40f189b5003a008c03982310c7e05d45c88b1f0116188c0034231936a33e4436805f0c8217d4014801d04621c6467d8d0703c6323c1e9887f000e21c44ca852304921e840358bc90fad08c632085f50c0200a400e815d179e34340c1806b0152084c151876f112a225c322823116f2212c3bc894913f51dbe683887b08d21dbc43f87f70712263a43dcd07111621e4435888d0fe22de40868433176a1e0a436ccf900be347c4da4719912a21ec43688930462145417a8649063e1c643c04cfb99f6226a68fc01d000e02a44db49dd9196061a4daccf900be01bc00388cb13690cfe02f833f13ba264268ec89d1166166c5bc87791a3723cc4a484f50bce155a689cb3d0a7226440ad819097b3024c4db8bca8edf2d9443985190edd0f4e28a83d28edf11a443486490ef21e0c3a4876f00d62f62686c15d0a6a01bc48a4be397c61de2685c06b0fed323e44585151a1530ae0b686f90986323c11b814087a711a403583d30fda21a4615876e9a17341c43c886b0c921dec471806b154a1fc267dcd0711122d944374ce187be1ed2526c3d50e9629343944ccf891a30ae2eb864893ab14ac54489d4925b05d431f8165128616544964bf380522fc61808537067d2f663f6851d17e127764ee8cce96cb14745b24bc393ba001a553c539154d2dbe25c851507be250627b89410c912d962348bf2967b00a429b89dd06820cfc18280071426022c05b804d133d2c0e11388228edf0f2c4a5448b8866122a1e9cc6107a61dba55cc59b18552a9e1bd83408e571cac1b94aa38ec221e2523c093160523a604988e90e6926b60c9814092d70f5403580730fd621642198389157219224acc3010a660ce24a6c9c10fe1203e30c828104011d1633186170c251a9625c851509ed1a8e36f867481bb03743e142d591e62dba143c8ab18622052125c24f04961f9206ec7b901560b5467c83c9050e216c4078401005221641c4805f00d601bc3f58007086605b40a5839f031a238c06e4287850e)) (q (ReplayFast.packedGroup 6 0xf4c1ce45778aee1de246fc61911bd34ce2b785d29a6314d42ee438b88560e2a697c51105e60c3c268853109721ef2696c653048134ae0ea85ba9a532e5c62747978052024c5a589a712211b8614886630f2e1b844884d27855607ac11f4b9d85222e72655c431138902be48880af134d2fce2008bf2955b0a4455640bf812602fa5a5c3fb169507c60f882ab1a3629ea5fbc29317ed30be1bd80410a72176c6178a9298931b24274863b14e624446558a82986f09ec61b4b2584f20aac66249ed803a31224c5c16d13d925a6367857b0a6a175430a808b134e244427482ef0b762c943548349152601845df40d5811208f40cc80d5038d24be30b892e8ca31b044e844298ca210a433842af8cae25a2120c25b048109164c588868123079440782af012209140d34d2580ce187c41d89349a47079456b4d21886626fa49dc9c31275347e21d875097b7099c2b58bda9a3b2b3c49b491f8466247c3394d1b82da313a18ec649063a1e0a689c8d50cf13436014853103192a6625f8a988777190404983ba8edf14dc3b74ac1883a2b02009c01306be0c42685c05b03be195c2bb401b82be006a512c52f19ce2892684c395011a0f0a5a8c4370c9d2cfe17882e9024a26aa47ac12505e107ce13e88f503e52be60018153167d299e2fa8af893332d4429b8a67133133ae6848ae519d53426414825d0fc904c6098892896af13242a381409487195c5ab41cd8d6e07342a949af8a66290a49dc74712751fae4d781fa84ff09fc3f54727959a19c2327c56504e219e22aec64f0aba19c2389c7130e4d2b6e47188f915b5340e1bd85da987317dc2fe82ad187129ae30a83c907c629ac3e942838cf210d4390423d850602240cc823c99f722640034cd9846e07340d24cd198621e1c3a64cb9868e0d2c2c74cb18cc61a4a4d4c3470696164a4c5c9a91315325e21b86a2983f078c60f4c478c3e311c4f948058ad629fa3d0c7a110ca201412d884297db192446a86750cf2194c5f64c9181ea027a647c9b3109931be333842289bb13743094c6982ba14d40c84b7396e62de2630c1271222021a621c6290a3a13da586c3e716192cbe2be85dc913307bc44c4aa1830226924f6c14d0311200e47488028fc723a43f1425f84be27b43ff425f84ca097c3f2484f95422cbc414458b900e162c4274a9386f62a4a620cc63018907760ee81df105930f607b82ca9877009c19e4c2d8afa14cc2e94bfd83c6055410049d793ae161c5fe497f852e25fa1c5c38b073d30ae0f18c21944a1ef260fc099145119a633487c297cf187448a4be58c761be250fc57b0d2119ae013804e848b19ac12247a18f42099c50f4bbf977e139a14dc29b0f512df617e8b7c978714e45e14bd98a460f643244bd1819a1ed2464c61900be265403587e91192203a412c825062620825a7c42b169d2f2e29c85da978700a44de4bbd83c6330249dc3d712751d163208744976b18342638b6a848b151c1224901852e24025d1c3c7127a108a5bec57d09dd2b860a28ae096d7336c4a84ae18ad62b825b2c4c1192d2d4629b887b13712c7e29c89f095f705dc10948718c5a21c257bc77911e625ba55fc88f01261f7a2a7c63f184104fe2a7813f09952af61408ab983ca310c30c8201132a005455bc053000d033631280cc954f15542b086971543185430c88229493310440b48a58a5622924fec14d1491279e31f8d028e9718fc4fe455b8c66279a0cac55b03290f2e1e5874a950718ec68441798c7e05e20a8c53102a1058e0f2816293df19044f7492d8cba24b252bc35706b21a5229fc6330a7d29260f68c2a948f178c6584a098c2e295a131c26904c51c6631687188e0318b438043b98c660ee24fec52b1a05279e28b8cbe8cb318cc64841958cb206524edc15f18d1263e3208bd082f307b40bc46af8c761aba0a8c3fb02a122de31988b6850b1b2417841638c3a058a0cfc285033d0ece31983b292f7009c553427d8c6631820a7c27d029d25ce1348afa925b185c4fe49178c8224b243fc48710fd244e30e89e691df18ec50448b5851a32e2452c4bf13b5228e0aa87a891372ce4410426385a60944131806b0fd115a621c85690ce1224e3208a829117160c55048718abe30b4522484f916a201a3fbc7fb00c6263a066c22b01991fce4eb83108f37176c2ee85710b751c3e29c86d702e2062236bc539184601122f9c16d031112c631e87f2819b033419fc2210f590b7e110883085b7088441a42d9844220fa166c93916f208d62f388ee832707645de40cd819a33b206ccd01142503363d280d911261a6c1cd82d303c60b64066879b0f7a18fc0ba8215043217cc045886d125216540ea8913059a011401188c713aa16dc258834b0732121430986190dae064c43a886f10d621cc678864d0abe0f3c52482db14dd064e2018b5081bf2afc3c240cd83c61a6c1cd82d306360f8c19f861d0f36057455b806f062a0924035805f1916222c3fb80070712037c0b68c2b098605044528bcf1a1a064c5e488710a22228c42786e91876195c3bc87850ef623ac38788e3046a0b7c066839e867f0c6c0f1869b07360b4c3cd8315067e1ef431f8175042a08642f9808b10da24a428581d50a2214bc16686e90b6e12c43bd834b11c60e643098619113e262c447433f86361e6c18a81e30c9a0cfc31f81750432) (ReplayFast.packedGroup 6 0x198453486070eb231f203ec0cb00f91d6632f866114d2181c30a8759125613b23acc15f029a06040ae89790bfe182c3ac80070f92014410c8c6a8eb308a432f866114d2181c466875902be05340c08b49019617fc30581f712f201f4028821f04321f2a5d6c2a312712d2630a865f0cc229a43038bad1406161c5a48759002a001c03082290f8931f64b68bfa975b185432f866114d2181c63e8bac884308a43e844198832335220fc41f0842184a267c535099d2436611890d0321361e12e86a296770f7c2188b3a97db0f7c2188bec9b0b0de409584b29b07052c0b686f90d52009c0c34d8186260fdc19c4d7f86ee0ce26bec41108320eba6bdc371088e12aa6bcc37d13e934ae1898d2a9aef12bc02684aa9aeb113434a4d73889212ac1bb857b0b92282430186b49ab30ddc2ee4ceb88ea1ad266fc4490d25318602285a70bb530b6201812909691a76316869c94b318b452c491f8ca6247a570c2d301051bfe1368ae08c5f18bc37f4c118a722c225a7c3fb1ab1290e3188a42855f18c41574b3f86de30b2131c66f04c51c8e1fe87228e4f1b243934a95808231823dcc22f19d51b562248cde810f1b3c0434487890e1b52202c4870809102e243840a880f121c203412f890e04ba230c48708c11176243845c8703121c1c04385890e0e121bfc48706fd120e24384828903121c240445f890e117a259c4b30f7112b625687b8895f12bc3dc44ab89561ee225ac4b50f71049e09387b8825704ac3dc411182221ee208ac1150f71045e08b87b888df11bc3dc444188821ee221fc43f0f7110f621e87b8894312843dc412982521ee224cc4990f710fc61f887b887f30fe43dc43f787ee1ee2201c4030f71128e25187b8894b12943dc449d893a1ee2254c4a90f710df61be87b88937126c3dc437986f21ee21bbc3770f71125e24b87b88927124c3dc447788ee1ee223cc4790f7111ce23987b888e311c43dc447588ea1ee224ac4950f710dc61b887b8888f111c3dc444f889e1ee2226c44d0f711b1e36387b88897112c3dc412182421ee2228c4510f71124624887b8893f127c3dc43ff87fe1ee2224c4490f711b3636687b88d871b0c3dc46cb8d961ee2091c1230f711b4636887b887fb0ff43dc4a5f8b3e297a043c6c10d9a021a4f1c27b0d9e2cfa390c63d0626142a141cc110505021e02d80870bc91c0e1f687a4850b1b241424569922205c454a89a68abb278c463422d8c921dec47c88e30c9a10ec17a85690aba1a8c5a7872104de1c0c1164d7185120ba2623c289188d040e31e8313020535be0e9817c9adb14e46124cc383de330a389c63f190d0dae0a5816f069f14bc0c442f9869e0be4389836a9ad7177c2f38c0b98161922686c16f1a190906329824111aa116a6b4c5370dc50a1614282e9024a27d23a0c7411a4d359e136851509722b826b2c53100522312653cca717b1358e0ba86fd0d5228926b0c35b06ae0d0a61acc350089357e25f86129abb095c46c42dd88760b7460d4d5b887632626acc3131a112ace2bd8ab29aaf169435a40df83b2037c3244d558a5e14226a9c65f098a167c2a94d5182f6353e09286bc973730bc5cd4d4d8a5e1b3c6a5c5711a93167c2ea4d47804602da6a2c6a91461350e48880b69693161c0a68b48885b131c31f81ed0c250bb62de842d0b4a14bc2ea409d813a040407a82ec9a83195c49c4d3f84f62cfa4f1c9e31449312615b8c4898f7185463d4d3d836a06c42e04d3b811e084a481c5ef0ef6238c3c2892303f6050c4814d3982ea34323aac25503f519163198b390eaa2aaa16aca7d05a900de002819b006e191269bc38d0c7a184a69ac16f0a1134ae1f983bc95530a04658491d8c822aa404983f9123930ee29c837b187530be2cd865894730a3417847278b520ae435d45218862148417a855f147217a42f6872689e313c4695496989e230ba3dec4f112d104fe278813e826304c43de4a9995321ef2686cd0d0f79289651287bc947b13c451e49d793ae1ef2121c2430f792ed65da87bc94bb29743de479b89e21e6a258c4b10f79319663287bc90db21b43de454f8a9e1ef2645cc8b0f79229645287bc8f3f1e7c3de49d593aa1ef2283c5070f7905e60bc87bc99e713c4679494392861ef20b2c1650f79339e67387bc94b713c452d48a789e2229a68acd150f7905460a887bc93cf279c3de48c5918a1ef23a5c74b0f7924a649487bc95172a2c3de4985930a1ef2513ca270f7932be2788cae963b2c743de450d8a1a1ef20d6c1ad0f792fe65fc87bc95672acc3de4bff97fe1ef20bdc17b0f7927364e687bc94eb29d43de4b6d96da1ef252aca550f792a0654087bc82e705cc3de45038a061ef20b7c16f0f790c4e18987bc8b4f169c3de45b18b621ef22d5c5ab0f79167e2cf87bc89fb13f43de44c7898e1ef20bac1750f7918de31b87bc8c7b18f43de452f8a5e1ef2295c52b0f7914c629887bc8c7f18fc3de45298a521ef2296c52d0f790f1627883c48b6b13c42da417d89e205f2287c50f0f79142628487bc8a17142c3de45058a0a1ef22d9c4f10b6522ce27888b28b4b16943de45018a021ef22dcc4f10b7113fe27f87bc899713c426544c5898a1ef225fc4bf0f790c6627883188b7713c42dd453b89e214ea18bc4f1062d231e46387bc8a4f149c3de4a3985ea0f742188a3907a7))) (q (q (ReplayFast.packedGroup 6 0x1f7c02f8dbe8e73232444b87c48c5f2ea4102c46907aa18ac58d862f0e7208125d4cdc11752187c3da4ba99b82088c10f84690c56207c3e486170c3620a44118b150f3a25145ec881d00c22ea26e0cdc11b8b087c3d54ba987aa14c40148071000e05bc2638a11031a30444cc87ff0286209c4118b0f0ac2147c3bc8d6b175137066e082231b87019c02f87d29b8318ac110822308d20f5436c82ce98ff27043f742cf988a0b3c6df8dc10fa631fc42c4dc180e601ec00388b50f9d36fe43288cb14e2214a6dec6cf19a936ee2bd86969b731b4c09482ee9b6f1b446c0cd8105d136ce6d98db58da60ba26d9c6d31b0136c61f486488e2705d438942438a5604ac50a811706ee01142d381730a12090c18a4cef83d233ba6d7c05f00de20ec0034dad87d2148c3514dab805221da662c2ab14f633146274da98a6e26e25a1c6410d522d0c63844a98da612a26d3ca5b0a3a325a6d2c28d1b41368e0ae8b649b43187c03389951269367e3698b869b3b14e41bb834296972d2c0498a95133d366e0b9818e8cdb18643364bf98a5e05d45fc4b8591c6266c5c24d998c2e11243474bc18b362f024eac74b011627526bfc5391afd2a8e55187d28e4b048402245d3888a1c92272c9930e690d5627283550ba5333e28e8cce965b193432486a3192e1de4212837d12922cb40604d9782de001a6cac4710f8d364e08b847709652cd629c8b3494d729ac1a6425b84b623626c8c4af06ae12ca667c46708ea0fa40868cce9b1f190421f8411072622ec1e3809308153636226868e9b170f642348a5892a728b44a989fa9b1307f40c84d818d5235d609582f082ab05541a7c175069d356623a83bc9aaf07240e1804713bd16361a3834b0b19354611187d29a8b2c041784d3387ee12aa695c1170256011267dc23b0d3d25fe561897e99ab0bf45944c7f910625c4547c28d17d1152625f815d0c3a14ac2a48a8e98c30ddc1a04a1f8c3a287a5e2c37d0965287e14682fd143d12a61be84a9171d2eb629c8d58958f18e423a86b8956b09dc17882e9025626aa3d1c63f0f452a8e1ed8878954310fc226834c944710fc1a64a1986ee14b41fb8313142a360425a834115ea307250ac6d30256045c63049d9871e10f43b649338602334c529867a919b167c69947c78c6e355a3acc4670af318f41c68d2a833b06742bc81c288cb1194348467b888e16b621e834c861311c41a642fd85fa0c243d8435f808216ec2ec430995860c243ac822702ba033440f431d86e212d217eca2314060c7446686070c2a0d7c17e8c7e86bf19ec2d6835f0f5516b646686070a6a2b1c5fd435f84920c240a187591586198c1af89330b5a196629287be8b5b07743128b490dd228543c2435f95861894184815f029a001c12481430eb2198c1af8873110221441f181df03f61bd43bd85ad0be3322c0ba89a506290d7e56186250492233418481430eb2197432f86630c9617fc305860706be17c40ef8847108a0f8c29286e90ef6238c11483a1156a0bcc5fd435f86be0a8c15985b70cb21e8e0ba89428cb325d450a87a286bf18946108899042e14642cd808b0eee192411487790fa219643ea431d94460c240af814d000e233453587591586181c18e881f0f8e2fec1af83550452087c6a287d28f8f14ac29b8535030231f44348881134a2a8a18ec8cd14d62b0c312830902be198c32585ff0c160f7c3e38819063a144429585370a6a19244ec8778863b23345358ac30c4a181c5fd82f306b60bf434a881d0d9e209c292836906391f1e4668a6b07be2b0c312860b0c0e1f1c1148649043e14445fd835f06b60bf41aa869519f6021c292851d0fba354441e47c78ef6238c4668a6b07be0c2456186630c9617fc30586070c2a1f1c2f881df03ba0e8417984e50a5614d40c08851175a08523e3c30902861e14491821f0ef6238c4668a6b07be057c0a6800702b22b0c331864b0bfe182c30381fb045228645508087156a2fec1af835519aa1f1c12987cc956b14ac0c08219042a022c15189390fb92a86184815f029a001c46686070c2a1a5452b842506b60d8c3a884e519aa2a843ea4a6b8da235d2511c15d061119b614689f2861319b418487aa93b3252440e8827195e0a8c15488170df2085c617800701322082184c6610cbe0d345e28a230c2a181c55a858709da0d541ad8229043e0bf467d8a6b06122b0c32585ff0c1633544ec8a990fba2de449c8779054630bc37c82170faa02640034bc5944618543038ab50b0e13b41aa835b0452087c17e8cfb14d6139c28882f30eb22b0c312883313b22a6441e8b790b361de43bd88f311c62f141d04a6b8eb20f8c5358d4599aa20ca67dc8310fa233566a78a9d8bfe182c6a24a238cda1d645618a23019a33a2511c60713b21d6456186250cc2197c331864b0bfe18541a6885910c6161c2768a9d09ce2a6418488570a22288c1f186e912721de41518c2f0df233ec42d4c7d903e2d2610f88329447216442b884310c620bc4fec3e3055224e2336c6150c0e280c2c384ed002e1d6432e85ff0c160804146866d10b208ac11087d31066017c4fe80068cdb182c30a8201051a19ec3038a030b0e13b400b835b05fa07dc56186630c9617fc33780cd10ae210c4ec8a9907c6218c49c82a3055220bc37c8a230cd929a606687b0925732343e447598cbe) (ReplayFast.packedGroup 6 0x189c05783c905a6028c1738c25030e0a8c15b82ab0a2214dc0b684870c921de43bd88f31292238c055818501ba292c50380cb0f1906164428ae704f902ae4468185112100b609883c904120b8c660802d0802100c6128d6d0a6e144410c80ab143910b6440887d0fde220c2af84370cf108663138487052619243bc877b11c60864448888504fb0f2c3fe421991e60374446818586e6222206ec4690e3222041e587f8805b08241718cc102620f24016839b080a1b2c6dc86d1005e21cc43b886b0a3206145bc402f9982092409886270f461ba43bc877b14fa122c47c80dd148a2dc421d802f111a159462d402f94fa04c43138b38805b08241718cc1049204c431380af0792028c21682190116023c0588187032205c40b685110aba14ec02284e90d9e174435e80070c9200b401787790ef629f447988f9076e1afc13e886f10ee272c403427d84fa362c45046bf929a224210cc20905c6330409886bf080a36e436882188d7f0b8c4d18bae8d3b21cc437837310ed10b621680b5032110b610482e3198204c429a842d0156085c10c89270da20eac202454b882212021dbc627157e21d462185ed076d10b629a820905c604c434280ab043333041e48a1d090e0ffc442888310d2220443c864d0d3a24e2104c1310c1e17f4302860b03de07ac0f68a1b030e06442b481710412081c28882ef05ce02dc12483c9199a086429b853509da155451e8685085a1d3c31386490ef623e43398653180a211a216c6850aaa0f24124842d07f21b2c45386490ef21dec47c848b148a134c57387fc8917122c45444d388762b6a245c8ad10ea30bc447442d8d0a0f2412484870d7e119c313864916761e0c454887515ce1d241b4848b0ff50866098855d0262078c0f581ed0492134c52d83c90a22076c32487790f0a1dec479892311c6086459d842d0a721b3c44f887515ce2a943fd442d849204c429d848705220a4c216854b104e0dcc411454b826207ec1cc8373028a20421ccc3990fe908660f1813103d607b412484d314b60f2428886490ef623e40f781db0a961d3c14886cf0a7610b42008881103e086443e474f980a220a2aecdb9080614ea2a5cae7000e01c463f888489a70f2428881310d921b2c362853b0f2e100467986490ef6238c47c847f108e2b9c3f78afd110511fe59d8ae7111e0f2c3fd442d915620ac42a88a1102a0e9e1298c5687331e5c20183cb11110866098859b18521d6c4cd8c310f5106165e08778826305d40988187003a008c509817a826304c4011818519ce05ea098ca051ad2049401f8041118a14444ea81430aba1c4c0ba863f1aca028c6ac8c211126086415182b7011611fc6b780030292131c09885950b6e0d241a585410a9612141cc83a7085a01b401e86bd06ce322c28384d3157e0f6443a44d38abe16fc3b287671292266c47c84d314fe179c3508c148a0f208c44f884d101a2b8c5a0442d88fe231428889d50aba1c4c6458649085a1dec47c8cde885b192460487851056215458c88ac874f308431f86170a0e0e9c640869687331c4c6b28399085a18843be874f19151df66838dbf0d1636da3a7c47f0efa302443b8885102a19243a78886981319243bc89490d4235ac32b8c089b7f0f2468386d1095d1df643e88a1109a21bc37486570ef935be0ba8d590c7e0864605c08b054915de2bb855f181515de4568abf110620a44298b0f0cae0e240ef85769ad305ec6acc1ef03da0a9266fc823113e21344068ae31ab9322e2ae87be988b061c2b48b8f80462e3a3d1ccf10a3a1d2e64589d50f461d2c0b28c21062a008c0ea8b5a97e70fa41ea88730f2e22325f5c3f1071a18e46ac4bd9824e04540224b8d86322752590c43b0ff1285e31c83f9158e1ad46bb8a17095d0a760d7829c9637185c66f4ac58bea2ae635a86b9142f2d5450b81d518792a1e1bc84b4943f131c0b78720941709b43d54743890a030239cc3fd0e530ddc25a46d5868e0dc456280c0854f198c36a86170d250a0629a87f884ff087c067c0cf0f5508163e980790f89033e1ea827f040a033c5058738819f10dc2348389184e196c3948743019d081613f8281040a0aa415382a308d20f54432885304ea1ce42198b1b05ce29f40848a869417081415487af049209fc1408205054e11a41ea862b04ea21944e08beb0f111ce66d087b484ff1e9c39c820505520a9c13f82a305ce046c4b8c2230f491ce610282a70f6109fe39c827504fd1ce65c688428c5f003c07842818446081415482a7054618ac10f89710e5237141408739157218ba39cc28107aa0e2439c49898d9e0ba239cca0b0e7125c623483d517d5203e0af8d688fd312fc273478d8f9a210c42887e90d9e2fda36cc7c917b2206a317c819108e01cc3e642cf8d9e287a102c205076218bc18c8223043e08841ea862b0db2193432b878d0c921de44a482cf164220a2167c64d12e2370c167428185020a34421478d8a3a14545f9884f0a2a1e34459885f113e1f644f1884c8f1b05743c6880f14e221923c6c5110f1a31143e646d988d20f5431586d913113116014815d03212fce40f87c9103a2fcc4114b218c5e088c10f822107aa1f2440d8b210ef225246228a4b10322f664f18826964318ac101864916f2144428e8515104e2c8440e8ba998221b3c2ea802913e235ba44bc64d0cae)) (q (ReplayFast.packedGroup 6 0x22146c58d67025236e436988830d522ee41be84db1a9d13a609881ef011626944d38213143a21e448882a3055622141ec80b7108e362c32b820b1272220226cc06109b213a40038131005a053429d8c490f8513a626c8131062e30343d987b700c213a41ff806d09ea001a2b4c1291b721b4c5e286a889eb04a401681310292053429d8db90da61aa41be81c5838a12d2274cd8b0261136600a802c88ff0f5432443b7934e350a108c1df0ea9082e354802d134e244400a8db30da612a435e81b901d2136a104c02d02fe008c3548212805b13a41058569076e02dc1e482090262189c108847f005a1e5c6608873054608ee28c82cc805b0844098862709d208ec2b4820b076e02dc1e4802d111a146426c447f842204c431384e90476082c2b483b7016e0f24016851d08fe223426cc2cd05460bba23fc131042213a42b4820b076e02dc1e484d902da08241dd864107f2330415187b515ce0c6c18b851d0c4e1ba416687790ef611fc3fc421184221f0a274c2110f8604c4108802d0ad213640b6820b076e02dc6b682ef0322144429a8a5b062e083415183c909d22ebc140840510d2192457387790ef611fc3f644e982620844016856905e213640b6820b076e02dc11d82ef0d5206442888a5b05460f2412483f909522b9c35e87f1001e134c596803d0522223a140ca5b062e0f245d78405050221f43748ae70ef21dec3fa847f9292238c219842d948e0e7a140c6490ef21dec4a488e3148e32243da423b8ad2082c1db8211026208ec1bf8191085a11fc1408877115622dc576428189ea10b42b4820b04760dfc274828110e513a627a847f076e00b42b482f10262084410580b7079208ec1bf82ef0322144435482a30c660ec412484a90d7a003c27484d3116e00f43f68291165a21d2274c3b7032214d427a84e90fe913d626c816d15cd0a0623f8131076e22dc216819109ea0a043fa44f5826211fc45b842d0f7e13a61db802d0ad20bc40988211041602dc1e4823b05de064428886a9054618cc1d88249095214d459686bd113e003c54f84db807a134e1b186d4896f209c29a882288ff0edc2b4820b016e08ec1ff87b4885b15a410583b7005a04c410880b707920bbc0c88511054618cc3e182cd8b360b3211ac2350c910ede2b4802d171d0dfe0148403016d08ee098820b005a15a4108837f076e00a405b83c905de18cc15186a9055625a461188ab10a21444324823b140d0ede1d8820b0ad20edc21686a90046101405b442d8ad200b4177420b89b205c4016820a876f13640b68bae8417023c1058a7300890dfe108802d026231140b683d5175e08b628c86330c921de43bd88e3030a08662348718842300b41048a83056e29ca016c131041200b426c817112220dfc18c816d045a084410c889086ff024c6a38b42843304c431386c9143a0adc36586c5131e223404582e7111e14640038249167601c443c4211845a04c4313802d09b205c4488816d04120dfc1db808b041602a4173819104921444108800710ee01c436586c510d22cec43a4211805a13640b88209122208b41bf83b70152023c0c8851104160b9c12480450422022c09883b10632189c0b68b3d1ada086436586c507aa2ebc324877b11f2238c003806908fe10b210cc3b10632001c0388017110a0cec1e7821906f10ede50e8dab016d0dfe09882d587b2147431382d4845b04c4313822d076e02a40c8851106fe13641db808b02da001c038802d09b205c41db80a9011e0644288891104160b9c0228211011604c411683b106321a6c0b684b710d2001c59e8d6d002e0cec1bc83d5043112de31383cf05a90ede116869b0262189c01684d902e224440b68209016e2554014802303061aa451883b7000e018402e8869179e1fb41e7886f0a2a19243bc877b11e6238c34e83cb1b710ede26c8171122200b405b80230d520b9c014822d0d3604c4313816d041214741ec80dd1b1619243698779005e30bc5d78880845b1a6c116802d09b205c4488816d041204c41db80b71806022c049820b0422011418c886b000e0b9c612897b167a01c400b851110f20cec1bc83df04310ede0148023168621aa116c69b0262189c01684d902e224440b6820905a6028c101831b0a3a0edc05b89550046060c3548b431462001c57386010bea01843f8891510f222241f186e90ef208b4479888f0d9e02aa1dbc1310a3a0c6c31384d902e224440b680a30116023c049820b015201140038ae705ce06440388017001e1fc412488790ec60f8c37485d10ef21dec29d888d14fa23cc269859b076e13d43408685096e13b226cc18700461aa4054821286ff0f6416ac64905aa1de206ecd8b0da100b605783c90262189c01680dd07f21b2c369840307fe1b4417382a30d520aac0118187032205b428886490ef21dec4a4848b11c609f4573828510d222046178884850b347c3fe87010ff109f6446889113f6212206ec27d0262037418b802d015e082417386a9056a0adc0118487030e06440b6820d0a760bf430a8285000e015c30984d909b628ac03084051b1e2472142c017001e1d8c1bf835906ae28aa13ec0dd005a04c4057820905ce0a1436786a9056a008c0c3819102da083429a85d10d7a003c4bc88c3062e1014310800700ae318c48e834b0996106206ecd6d08021e5c014802d0262) (ReplayFast.packedGroup 6 0xf24057820d03de022c66189a70426287430085f50bfe017415182ab026e16e40c284030a76056426f81a50aa6082c32487790ef6252424588e3050a09f2105c6d106ad061609b802f015e0834045821305560a8c02e81ef143a017c1e4818f0a22004c1cd81310c4e192435f87790ef62524471827d1496061209bc0af041a07bc0458a1d005e084c009839b1822101410540af815e00bc07d818f00260e6c0168131000604d40a4814d029604dc1438c11189210142ae84a904161b4c6d986a9041e1af4269803d17ee03bc31080c108321212143c02d029605340a480af079200bc0c78511002604c431381430a76100c11682a3056e0aac26d83850c921de44a4827d0502281c525885085030a1c415422d8c4e1be417782e70c760924243864904f61de43bd8a7d133623e414085d111ba0b34415420d815e0f24017818f0a22004c1cd81310c4e00b40a1820d000e057c0ab822d0d52157417782e7080a092429c86490ef21dec53e88e3133623e4140833105260b341cc88dd1862202a198c1f70c4e121c31d8c8717da337c6188812859b1b1413d829308fd0a06408888d113a201446e8adf115108b60af8083066e10141be853a841b001c1e4802f002604c4313802d0286056c0af81571042208c3ff84d5103a063c29c882716f21584659418193361b92017c02d005e05b4605408380221d8a017c171122205b4009802d016e0054017818105e208b457382ab05460f24098825901061b3c1ad408382620f24151802d0556096411d814301060834454423b8c4e08ea106cae50c9a0bec49c8b20810700b41e482a3056e0aac12c820d02860cc40418ae508620bea041c02d010605640a1813110261fec429826b042210cc19d86f30df61e5c4a488fd062e10b212cc2b70f85020e0fb8171122200b40b6814302620b4c0b4808305021b3c12c847e8503189c26c42598262189c36786d111660b3435f422d805a00540b68ae7045a230c15582b705460f2409886271056206441186570a2a24e432488270ef60cc436788f90f7232ac414422d82da2b9c15582b705460f24016813102ba056441588190fca1ffc32b82591272209c19886cf045a20a44108da70f2e20720c0c02f041a0aac15b82b50d520a8c0b88911016e0f24016801502da004c1cd813104920b8c0fe81811056001c573881900ae1f9432b8939104e0cc44b48317080a2074631891d0a3a369c20d841105022ca4414435795421a3a0c0c02f05c60aac0b88911016e0f240b680130262189c016814306ae2b9c0c08159153e136644f87fb10a6145434e4181805a07f4009839b02da05c448880b7005e2b9c4a782ab056e0a8c1e48015030204c40a1899705421ef41ad847f91561ff442a868716f10d6e313835b047621421adc65712721efa1abc02d03fa0aac0b8891102da19bc5708ae7054100be1ab8a1d005d0d5e016801502da24c2017c02d02e2244417381fd04920bbc05b83c902da004c0988cc106b60d5c410822d06fe36e4368802f103908b6415839b184e08b441486cf104d0d6e660817112220b9c12482ef02da0e6c098835b15ce1fc423f822d0d9e1fe223fc7f10ffa309c3fd435b805a05c448882ef05ce00540b6837f1b721b44017800700ba1fb21abc2170c023304016817112220b9c0fe824905de02dc1e480150302004c0a1813106ae0dfc6dc86d1005e21d443b843b05f50d5e124814308660cec243829104f61a144cb8bfb05e60e9439988e312461dec1088b7910a10cee0a186cf0f8610cc17d888f08d2293217dc64d0e6d004e00982fb0f690cc61fc820a85f727c4016801512f103ee15a8d3a802704c4016851109b21e5c29c853706320054009840100c203ec19d836706620bec1ab800700da01cc0168143026205241ad82a305560e1423f84db0d7e158434088148d7f04c4313802d02862fcc41388510ff21a76324868791a20842340c6270ac2166c40583d51811136e4508889113a21341ea8d4088ff1b94450889d12a621321c2c6270e9a266c4a4877b08fe09f21adc12514e60b9c37c84870d0e299a1abc6a9070a001c1ab8a670df10cc609887970632100419d806102520de435482ef0946299c51f42fb856e18ec51f40fb80c2100429b85390f2e00b40c0851105e61f5c509833105f604cc0a4835b01f60adc5f240fb80c21e5c0988627005a050c26d812512222a7435489a703ae16542d9834b01f61a044508889109a195c1ea8c0717151a0631384b911ee26ca26dc0730f2e04c4313802d028601b401e8d4f0d520bbc173848704f6136c3248bf307aa1746410888909eb202c42483a783be0e9a26dc7850ef6248c4cd89b3191e208c10887f486b704c40948c03075a01b425a84ad007a1b2c2428d4f06961aa402285b303ad004e01684d90f2e14e429b8015030221e4440887d09ea04a41bf840309b6023c509833100260c446a7834706b62a0c24284ac89eb00b40a1813109d21de43bd894913361b9461985611106202437081490522211c0038bf50116221463c821289b704c401684d90f2e14e429b8015063204a41bf840301160cec465800706f204d40a48a8309b62212274c3d5161d136e440887d103e334440444d9805a06043d984d909d2005401688cb103e06040988007026a05240a68893101221f429d88791892))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9c25b805b125a1ea403683e916be2ee436782290fba1f8429286490ef21e1413089491246190446d87cd04a6077c32b8bd302da1be40fd82a3028605140c489750a561f62130c7d504c22f4a25bc079191a01b43e440cf902e033c410448b8c2e120444a881a890301b42f242a781961b440918385054e197c330834d08ae1a5452b83650182019456080f088ff31dc34a446d8c0e13143488cad0b1d10d60b98b08855f0fdc23a8ac71b0a27d2119c1e10552195c1198a61055d10b630c828d10b910a621b89be81ff107407f84808507157c25c86790852134421a88010505106e29c85d488330ff44ec425180520942206c6d10d29101625f84eb09da149c2c843f5927a1dca1ddc5231b6220dc3bd43b79ad629ba142c2fd05090e7e0f789f30bea314a0e5cd2703d602240e58cc4873b05d42988c4c87331b4c5d643858da22c6a1adc37318410d5e30b86c504f632b21a9c6c90e4e34ac060433b920a05d219bc3f1178d0cc61c68603059b01cc68e42bf83c6187c31d8613126e078c002813d12c90a962988a1e850f130c6d442858c2a357a13ec1050a95098e2218661071e2822130c3b10ec205e212fc6cf0f35094629b8190849b1b2c126424f8da6093669582ee84971aa4171896884770dec335422d85221622107c49f09420bba106ccdb19c9081e627875e838b319c69640f584260bbc648812b01ea00040028169030e1c3c015418d85de0ba409182a0830b13242a88612814b042c05289c0823314e408c4137824e008c02781c501d612d2098c353081a1c7c23641198052100c63040d99876006436b40bf88460d32059c7b70126190407d80b307f60fd406c831702ea2e445e8822710561edc049864101660fec06c831702ea2e444db89a5000e279c29780bf01f60614151820907920fd41138827103a207c5aa8c8500d21f943ff810d08661c3206cc1190f6e017c02e80b307ea03ec11387b501b21f9208cc7b7012619044db800700d21edc05983f50f6a03ec06c806f183103663db80b307f603643d940e383c6153a06cc209086603ec11387b7019a024c32080d9078e061408c882b0d66038c0ba850f0c1e224a08cc1e30a9e1f0c071c627199d03663db80b307ea18441ca8641012626dc003806f112601a40ba838707f60f2410480fb0c4e1ecc01686490ef61e0c471874901b2043460c40d9844e207c3f2843315620e7417a8823096e27b2059c7b70c82024c4db80e30166342400340b381c61edc06c889302ea0eec10686410126267c02681190166061410480fb136e0c5c003839500be039c31381371696144435786ab0d6604c42ed88b281c71edc06c889302ea0eec10680b3041203ec03780150322144410380e3062e312c313818d0ef223cc27b84b91605081e10687b701b202cc00a81910a2201bc449817507761904049899f0232082407d813788ce189c0c687830f6a1d241ef813681b3061410380d8841b06143db8093016e255401480231426224c0b88175041a0112104c1850f6e190404983f90412284c449817102ea082c4cf804506fe0836082831701c5082e0118127016d08263db83f9030a190404989551a02049c103899e830b1edc3208093198218440c283f914260f044aa8477024e27aa0c2c7b7012634541dd8bbd01f6061425c86270a2a2e940c6c64907be33a20c2c18d0f660fa40c2418d8f6e33042fe860f177a03ec509880f1605061607d87b7012634543138bbd0776084c6608641113226dc3d98317005a36c463a878308ce1d246748b37026f252c60c41318a6e06441a184e309b903ee00987b0817f190404989b70e6a02fc12486410126004c40d805b01f6210c0f58a9b11de0af466582bf0546219c0ba80450776008c54a8859169602dc18b885707920fe401686e904761de43bd88631292238c5238c8915ba0e7c42f8865084a185417e8dba81f7190404989b7002608bc5738cf4817f190404989b7017e093c128824d01f62b9c12540fb8fee01ac3f140bf812603ec05f807317a21f0c477880304c6214a05fc641012626dc05f881915ce33f205fc09311de0eec05f826117a220aa05fc093077623bc05f87ef019a1ff207dc2490c82024c4db81af04ca099c07d8ae704bd03ee04981e300e623245148bd110a60b0445640af82da052c0c6402f803a2d82016c5110a3a1454437898b005a27b4003402d8a3a004c42b805f1935004e00980a90411004e016802f0026024c32089a5136e0a92009c02d015e0edc04582a5005e063c09b8539005a052c0a68149002603ec1ef80af076e022c288839b0262189c0a180a7129e08b459282a3056e0e1426d86e50502192434087790cb6223209bc02d029a004c07d83df005e063c28881310c4e050c32487790ef629f4471899b167222244b3886a81f702bc01780fb031e00b40988129026e05340c2853b189215a46dc86d3090a1044354837d09690616017802d015e0edc0458013073604dc0a5894f164a05340a4818f028604c429c820b0da20614283882109ea2232105c12905de0bc435480ed150d061600983cf071200bc0c78539005a0edc045839b0296253c592814d0292144409886270286028c36886cb0c92141c3bc877b0972266c1408577104e342c4284137805a02bc00a8a51076d02be017818f0a22004c0988627005a) (ReplayFast.packedGroup 6 0x1ea2331cbc90f51191e5c387a88b672e543d4459395961ea22c8c90b0f51086e0d7821a8b1f274c3d4458594221ea22c1c9bd0f5115ce4c087a8899306bc4cb403180621ea201ec1af00790d5e0d78590837f06fc3d441bd837a1ea2150c1af0b250a7e0d7858e807706bc01d41a5835e06920d4c1af0351071e0e387a8806700cc3d44169835e05a20e1c1c30f5107260e487a8852b06bc14f4291835e0a82147c5730f510a262c287a88507160c3d441bb83761ea20abc1570f5105260a487a882c305843d441b983721ea212ac28f0f51093614a87a883f30a243d441c18ef6238c64f41a38c7233aa0d0c3e30a460bd445886e8833f0e0c259414f829e1ea20cec3f9095d066e0ea85b483330adc62a824c82d72b843d4413585fa3462099c4c902d606840a040dd83321ea205bc1c10f5102361ea83e907be087c38180b3106a20cc418808d003f0c4c31e8531054a2d3c00f8006811b0f7c1ea8703043e02cc419807100b60f241ef83e907aa1c0c10f82270e3202cc41a8833106201b43f3802901ba191c05b808d000e2c7c4f8883d0a6e20e40998841026a0514618875712ee248c3c78b51107e0d5c108882c826b1c640598831005227c429b8839163e20f441987a900da1f9c4b1883f086e157c62c84b915fe0a0a099c831000e27c429b8839163e20f441a83c902661ea41188a11078a21c41b9883f0eb6185c148819d133607040e188e506ca15546978bc68267166c02d8c3109f21d3205bc02900da02dc03087e71222001c0b58b1f13e228440c3883d0a6e1ea409a8133107230c41d38977105a1e3c1568b5103ae20fc1ab866304f6068c2d9418183da05b45a18027142103761ea83ed07d20f7c38087a5044e087c38c818104aa03ec0cf80dc8303087c113871903f209240598835106620fc0cf8831105a1f9c4f1807104d620f43d486991082056441c80610462001c0cd82a503860dcc2aa81810eb51c06113821f07aa19bc12b826f0e021c343898719816620ba389c06d01b91c3613782570cde087c1f689e9117e1f2c3e687c50c82236a380c3d507be211c67b887f10f227bc41946558c4a166c28c85888b3319542cc46f390ca19745938d988dc71ea430c828d1b5d1b8602880b68db304a436acd9f0f511b1626086cd158616842a9861512fe2be466c86bb0926328a17fc2ff0fe50a5e14b87a8815709ec05546bf8d520ba2357c72b13f51aae23784ae82cb0e740b2469d88de0e4c48b8423095e045c062468786ee14b450a424b84960e72342c535177d1a0630e815d1a1d0d562be83548cff2d8c3d4466b8a5a06b2294c61f1a6d059e0b385290dc5196e1fe876c8c871b34594463392021ea2308c3c90eee0c6445f8d7e8aff15fc3d4435784f6185c4af86630c2e0ac4362835713422e8465845f1968e20822e8c8f30c4e218226ec37709b916e623a8a168b1333ec32441598a6e05646124577882212ca2b4cbff0c2a33543cc83628acf0ddc61643d78c9a042c23483d7155d072e365866708e2072a2aec22b0fb1131e26380068aa308ac3ea450f90d210c443a450d82b21ea21c0c5db19520e0466b80410096141e4f8817c89ef09c439844bd8aca17020cac4bd032908d6313823482cb059461044f58c4a190c4e544e38a4a36c226fc3770d8e12aa26ecbd90965136e411852310390e2e1c5834508d513660f082a914810c9630b8449178e18e423a86c312420c9425543bd8c820ef2253c4d105f216fa1b1c2fd0f3d0a062f88175151509de3198a7d11e62e9c1d9422d96aa1ae210cc2770f5107c613b8c38839736145a2419f80da20ca09fc2910f510376114821f0f8a004c3f340c797ea1f0a055cdb717ea004c0f58c3705561c4c3318abd1a4e29ec0e58c4f0156067c5cb8349069615d450084c108ba031c181822d0f6603743db40ab80260aac3318c371a4e2fd43898a5b157a1b3c6db813f1166136432487790ef623cc4cd80c7015607c414082190fba08a44134281850222820f8cc370d9e004c3318bf50e26296c4598db71a4e04fc26c86490ef223cc06380ab06c608643df40c780260aac0f5866314f6313c0b88c37039607c46388641094e226417380c70e82011c39e841f02ae19fc0e444d983d621fc45f838d0e890d8e4748013045b2dec415419f955a0564116836303d60aac0cf8b6889ab20a436c881889a7280c6cc448187e224820d9caf70c9106c60d981b10dc9115e25c85230c4e0fa44a042e5840a1f22129c1110e4902263da808905260a64172408984a602243d94455843e1f440bbc013106102263da808902ee280c4b042e58902206a0bbc7b102ee02243da82e508aa1eb450187a90d9e1efc032807700da24bc2c785410a8e001c693892b03da08a43ec87cd02da0e9c286863f146d11565e98287829a0a1a172c1771b8906ae11487d882f3088c3e4417780f21ed2044c7b50f6201b430b845500f202244ff8177096d022603c834909a612dc367892d068e115c0bb892f06ca022417282b501e2019406441778c1617fc51b816d17a502261a48bd303da06ac0bc85b30112346c0784089811205dc0eb41ab835206ac1738afb000a3242269c66300f212dc53d8d2703d60aac69444b796be1eaa245c5670b7d094e12987b48397072c15582e6854f197c63d4261843e207a129c48b0526)) (q (ReplayFast.packedGroup 6 0x35c32e87fd0d9a09dc08e8d2b053a0e640d1429d839a2a8213bc1cd046f2a8406b837d13ea19743668651045a17d423c8c3483470d4c25a84750811035e36680d7034608dc2268371063a04745ec82538f4a08e611587b0846f07341a681a301ae19743668471087e12bc6bb8ac50ca1068e2c0857b01ae073432e86cd046e08e41a68471087e098c3d984ab095e35dc0d187b48473073411c42378b02035c0e6823704730c2455084de846f16040e6830901ae073432e86cd1ae62d343d287b307b20f8c55085b910f1068e1b382371571035e0e680d708e21c7406b84910ca218640d187a50456179440d41a385da035c24886510c3211d40d18a3310b5068e366865d01ae12443288b290cde068c42f8227109d068e366865d0ffa1ed406b84030922194430c81a31936215a0d1c5f504ed035e1e481cd0cba1b3406b836706e20df41bb849d0346218c1ff87b3045a1ed411b86b50b9216a432880450bf603f405f42378d9a197459487c70bea27442aa87bb0972145c17a8716845b197435c86bb0bea17244e841a38c7608b2093c223105d035e36681cd053a197406b86cd0d721aec09385a917b223ea093c5a90c761b340e68aa1105e03045ec897081af197436687c7039a19bc2de80d700820afc55080c1024e094c11b8859079a1bcc11c81a2846f1e9411b82c10f3108de1cd87a50cba1b343e38237039a2a8401f85bd11c208a440d861913a22c9c19283f707260c5c6208c6e864b010418c80d908110afe06b86cd039a08ac3d28127053b2a840604239963608e437841a38cba23843da8b1b064a0e3c15f829c81af073432e86cd03461ed458d84490ffa0ffc060858101ee04b406b86f10699068e0e68aa10cba1b343e387b104561e9420187b307922ca40608ab90d6217640d185550c8a1eea11bc1cd0cba1b3432187a91445073632e86cd0b4215c40e686b50bea274411b849d0f6d0c7e18f8856846f168436681cd0d7608dc40589f4846f1b342b885a10cba073435a86bb08ca18042a98237192618ec3fe8c3d09660ddc3da87b310ce20bc57485a10cba1b340e686b50c76068c2b885f513a211943e387fd0d361b14437c8b71071219e11087b0839b15c42d086cd039a1762431c7a50f33088c3cc41cd88f215c432e86cd09260df432880450bf217d40e647b78d9a15c42ec45518aa2216a0d1c65d0d9a068c3db44ad879212b2430c81b196e2192318c05b0c62205a42ec05b160d215642487c28fd71fac574882e8fd7088410f881a8ea301e43d346df9a5a149436f42ff86720d0417f8c1c8df701ac55287a68bdb01ac65a8750899b36543e143cb84d605142f5801303f61bec47e839b099a07dc2f685150796159c50c84250ea217c21e5c3cb13060bcc10f86f582a220d22f6c1fb0dea1dec02d86488bd709ac0a28013043e20c429185ed0bd607746ad89e3107d17b617a81fb0fd61bec2f688fd191121461f187b307be04a41e4856706ee12cc2088b34909b29a43e1484997a21ec2420cc3b00891d8643a8761111d20f609f82f0907712d45ee84b280db01b43d3425584aa1e9a355c43f0d5520de03089988317074c0c547f98c7a1fe2415c9110dc1112e22587a6841308241d8840300522e3459e481582461e9a3b6c6190c671db431948138aca09c41f5481184ba2712406c25d11b1202e0958bc4901314e468148078da236623f1c6d30fc636d2402c5231b61200e313856b0a2a1b7c12d480199520a821c2c28d07090c965f583f1064a0c5a3ffc55503850c8e1b483e906451ff63618d988ff7147c4cd88e3181d1fe61528b4f000d1fde312864d0b2a169c35082a3049d1fd630c8aa88fe71b4c2b3428983aa2f6211ec26f0f4d03561368257049205ac08d80d50f9a0a3c1448a0d0479035608d80d50f9918ce14182970c321a4432f86610c660e8c1a647f1896a030423784088fdf01ec3f6c0670eaa001a3f3c371165d1f9629a8c73049d0ebe1fe83770c3614cc180895908320ebc529834d063215f453a43af8c3624ca187c30f075d0eae1d584ea861f336c187834706e235ec5d884b48fc735d44d547e184e20f5a3eec1d105dd1f5e144834c8e2b02cc41a43cd8cba0a0c6cc431f84561f4213bc51705ea12e41e682770e2a0c7a287c8750a1e10dc03c87ec8a0f141c0c740d9807e2a4c61d80d9187d1f163d287bd81f61eb23dcc53516c90eb61d6801712111ea630a8587089a27423d1c5150a3e05543df47a189d613b4288855519491e7e0f1893f00de1f2a3cdc93b07a11e66417822b0f9515762ae885e8e8b197c3a240578c1a015c48d479786ba0d841d74135826a1ea20c0c1810f5105660ac87a8805f00bc3d441af835e32e2044c1af011106360d7818c88db06bc2364137835e04da202c1af080903d60d780f487470e8c3d4478d956a1ea23becd250f511db644587a882ab05543d447679aae1ea2267c4cf0f5100de01b87a88ebf311c3d447579ae21ea23aac83b0f511d3e58e87a8812306bc0484745973a1ea206ac0d50f5107c60f887a88e8306bc4d4473d946a1ea211ec23d0f511cee0d787a08e6f2ff43d4473197861ea2395c8a50f51058e0b187a8846308c43d4472791d21ea2392c1af13c91c7e39d87a88e2722f43d4470d990a1ea20d3c1af034d030e0d780c28e032f343d4469998da) (ReplayFast.packedGroup 6 0xf861f08d2089bf189458643638c2a0d8a26ac2fd11810dc66768370816f228c05b40578bf6015a0b3c4bf02cd134e29a898a84a30574128427584ea0ba2265c5271199130e29a8da2895314bc6cd44778bf22ed223ac61f16d511ce0098c72861310fc18444718a662df2232c2751a45111631f8bf8883f18f45a7441d8c2a2aca1fac5711aa50f360af876e878f190444c43c18a6e1a021b8c81b043e1c621afc0050f7d0d4e43d8836864b165447f87c2863b11c43e1409b8c82026c23b83c0844b028c11287a4861f1b0c3e143098da2198453640d38216034a183c7d30452207a176cb4f10da19aa15fc6c70f850abe3888672853711d43e142998da608da13bc60b15d502961f380a4816f07e405b40378bee00dc2c6814e84c70ba42d381d10a1108f61bd85dc81ab028c06a823c82a7130c0a989b884c3205c13f8824843b187427582f3193d083622287a683e709d43f1416182c20a34004800f039715cc37b80b6833b194c21d8d8682ef087c0bb419988de0fd4211412d8c36111c18340d784de1eaa03cc1f700f2035c3e1407981ea146431380790f4e166c326875f0aca09c433984f90f1103d611187ac81af1eac1f383ed07921ed430f80f50c722fac18b80d7039619946718337088e233a07ac3db07da088c41a81e30331035e36582ae81572634432403b906620d460d87ca804b11bc0ce4005804a07cc10e803b0156102400280d70d9a00fc1be812b1075009601d87a5004a1984366843f000a29b407a86a918d5048e2d385d481eb02ac01d80250cc21b3421f800514da164466a81231a5603d401d87a5004a1984366843f000a29b463541238d9a0bbc00240ab80761e9401286610d9a10fc0028a6d18d60014055812d000a009421f866102461b34254869c825b098400286cd043a009421f803b07261984237842302461e94536852f062e31ac106812c84c30014366821d004a10fc0f9803b0fe234ac33087a514da31cc635425f9046303c40e421d804a10fc3668377043a11bc699421d80761e9401286610d9a10fc0028a6d18d60ddc01d80250cc21b3421f800514da164466a80d70a7236cc6b1824b04be03d60b880f4824700141498123043900ee002812900760a4c10e403b8f4e00ec1e481f3004a10fc00285910d9a33541068261043e004c0ee8839079620ca130c025087e001433086cd14da1eaa10ec0050d9a0bc2106c00504f61f8a01dc6cd000a04a4178800504f61b34012843f19aa00142c8866114da07cc09485670d5612bc2398347096a0df420e803b008a0c5406b87c31b720acc0ea81d1041a208c3da88191042205c32b83cf0712078429f8d54841b1e9c10f8833107221442f5403b852603c4317803a83e700143668025087e33540f9856707fe098a0f9c0250cc21b3421f800514da047664687a4800b001467c40fd844e1ec2062c3db106900163668025087e3354330834b0c32174c554820d023a11bc1c984230112078c320841f025a0014079809b01fa1aac10e83f7062e13fa002c1e30c322aa406280050132132c2a7412d8c820f1c631809b0189047608e820d01461b34012843f0cc21864349868f0aaa174c554863319aa019c0f983770e720ff4255847303fa04b402086d683e707cc115885e83e708ac051885b10ae088c41781e304c207cc116426183c60d2c0a1807b000e2b3c0b686010282061c39f81a8845b05d431f8964841b1e94039811c839b08a440d412782de0502044c33f024d00963668a4f004a134c1b8808901c314bc2ee4025804a0472053cc651a6a18f418a408981121b3401280d70f8633542248848811302242b886cd004a0732044c089004a1b341a68581023a1c8c6cc408981ae00943668317045a0d345508581160a1a5413b87b50c2e36643048261014e0c3c1ff87a501c20a6c115808881c31b3418b802501ae08b41a68aa1160a160434a82770f6a185c6cc860904c2029c1b885d90b76010402182be814f0fc44ab831d01c2029c1064261804a035c116834d0b021b3413b87b51b3218241b88aa10d2a0a642ec85bb0082010c15f807307e2098215fc617004a035c366830f07fe04b43a14277804a035c426426186e2160406b8aa10d9a0c7425580f906be04b2116c6cd0ae207361a484d3023b035c42a409397a2217a012c11d0ae2197c01287a504521b3446f87aa804b04746a68129023a08b413b813f04f615c432f880706921b3413083f901260ddc6c985d90b460114012800f0079024e3d385710cbe237c18b80930f6a0afc40b81dd10620f8c2b8865f11be073440b42bf8ae2197c46f8dc4812719040498d0912aa0212130c11d0026028c13b813f04f608b43d385710cbe201c36688df04c2205c419883503ba2eb41e781cd839a0f2c41c426181ae1f0c2b8865f100e1b3446f82d30cde16f4130821f09aa20845d6865703c20f3c1c481cd0a7e208a130c6cd0ae2197c46f880704c10a761fc85fb0bea11dc53242778d9a15c432f88df1b6e12dc11bc12905e108b63668451052632720e6c5710692130430a868483470a343d5411d949e04741468a6a823b1eac1a68a4f06e21b3406b85dd0bb214bc27882291b721e9206bc1cd023a1604184829d01ae1b341a98d79045904760e68237039a2a8436680d7023a068c1a98479008a17643598a728347))) (q (q (ReplayFast.packedGroup 6 0xca425440558102040402a4081807e002c07b8dbd01020a3409f80910a5a1b3c04e860d0c06141402a82e10d52176c1938329099231ac4aa87a4813b198407b892500ab020414680910d9e358c08984b6801703dc367800b0b92169c048837b008a0dbc2cf834d0cc21a3c2fd892500aa03dc2d3809100160dec022836f0b3e0d3433085c90d9e1a3c2fd8925084603cc177405581f20bba005c00b01020384344867d0b020a34149827b012214b402a809d0802300204ec0911ac602741f98102813b02446b18081051a2d7c067800480ab358c2cf834d0a02140c27e838f1822184c02a807d000607d2005c081051a02446b1800b0a06304425b400b81220384040867d0b02169c2cf80f71b7a0a3409f852d000a1b3c18880d9013a3094014800b099102761a68045080e18f41c9847d013a2e8a070c6cf01c103de04080910a5a1b3c346812301ee020409f827b027206941fa88e48273024407b844308a614b41a6859f07ea2db409c85090f5a0244040828d000a087c13040f78f6a00140488081049209ec149828d01ee10740a18bff05e60c1429686cf0d1a08f4345817b01c2083452a85d5065e0ccc3e480070b4e20aa0bdc22913061ccc49181fb0422076c0ee817b0f9903de3da80810f760a4c09f827b01ee1ebc0ef817e81ef024407b80050a5a0204149863d0626098c1fd828d041a1f22131c8bb15ea1172106c081051a02446b18c6a82ff00141ef86cf04520f2c3d240f781020a3404880f71ac617c207bc00507aa02041468091052604fc13d827f1ac61b3c4198839105a205c0ef83cb16bd020604080910d9e0bc417480f70a5a08342ed8329095205fa106c5a70a061bf402240818a4e198426b80910d9e26bc2968005010217d431e826302fe0bfc203891105e105fe1bd8616812f087c4104081812214b404b85f90a0a169c04089110d9e0bc2040c0910a5a025c2fc85050b4e142c367808102fe26ec36b408189ae024429686cf135e025c2fc85050102172419e8c3f00320642040c09709ae149c30c86cf01020832188c339183a0d0204ecb5b144d025e04b86cf09ae02444d78173013a0364022409d8d9e15a44c440978a4e1b3c33086930822104c348834709ae02444d7852d000a14242d385c905fe358c6088407144e027400080970622210230bc9bb008915a607b82f08a1717e42fa850a8a4f024429686cf0a4e0dbc6a5834c8a4f14b43678a5f069a160407044d78d9e1b6a1b1c6171775024636780910db60d8c0d144558ad215ec2938d4886c7087c11481ab85a61f12048c6cf06c61ecc04884550aaa0a0c3da800500b61b3c35982930356148c402814509ad06ae22c81aa8d67016c3594455800a1ecc22a809100b61b3c1b1820d0f6a1ace3588229043e1f64009883887bb004c5a44091800a1ecc36787b507ba11541b186250122136c41186490d621dec10688e31336155465040918d9e1154330828d0eda29b404888de8d632a944be88048d571db43d5420d8526083434a409194720ba458080f70122231c25482d088b3046c17844559a9a11541a686cf06c61ac430c86cf051a32b4305858108b200143da86ab0c4a080400a83bb0d5a00543d2807f0446014407188388d631864367828d195a182c2c084590402005435687a500fe088c02880e310611ab602f88b5000d11563d586ad04521152356c7ab0f6a1b3c1b187bb069a001436785810d56016c1dd44598526116434a46ab884a10cc14986948d3b14b468141938a3e064a112c2250f5502a6054873c839b0a5c0e640f187f60c6203bc03101e101960328077000d040e1c681028d370de4027468580ea018c00341c5855207120cdc6650336197a340c20d069919ae23c804489d310c42748ad90ef504462578d7702220112227c44f0699048609084410181199e14785d8852b16a432e40cb81960a52097c0cb025d1176065845c88c3032c230429181960a4203fc0cb00fd0216065808488bf032c22f403d819600f201cc0cb00710206065808081e303c43d3424d849a1e9a088c1110f4d048609087a688a311443d3444f889e1e9a220c4410f4d043e08787a6806300c43d340ef81de1e9a075c0eb0f4d036e06d87a680d301a43d3407780ee1e9a03ac0750f4d03a607487a681db03b43d3411f823e1e9a08dc11b0f4d09e613c87a685270a4c3d3428b85161e9a02ec05d0f4d019603287a680c7018c3d3406b80d61e9a22cc4590f4d121e34d848685a31a6c16844838d36120a2ddc69b0b7516de34d85b6890b1a6c24246658d6a1f0a32fc6b90f85197635b87c28ca31aec3e1447988f21f0a322c6cb0f8516ae2d587c28b5f16bc3e142c385861f0a162c2c50f850aee15d87c285730ae43e142c7858e1f0a164c2c90f8511ee23d87c28b6316c43e142b185621f0a2d4c5a90f8516862d087c28b4b16943e146438d621f0a31dc6b30f8518e635687c285830b043e146378d921f0a319c6c10f8518be31b87c28bd7199c3e145d38cca1f0a2dcc6390f85168e31d87c2812309ec048458987b229621d5c61d07550e8e312858886930d241d1456785a6225a2a9c2711ab5153e1ec8c2e85db18f4176451780261f92236c5f908d913763148ca681a710cc06943238a4a0c8a15bc40309b9092e15b824a89ff14d44f644f98c9a1a82278c61513ad) (ReplayFast.packedGroup 6 0x1f740be409b8002022400280610f49023e25285da80c301bc03880da805b0004002852f005a023c369849f01121e940308029075a0362047c08f051e0d2c297800106c2001404d84a506fa12741bb80a700c20bc417789ab02f6001c0d284b7052201720d2c28b00ce118a0bdcbd702e601140808955022712dc145807b08c5018605380890f4a0184065c00701570074595406180be018406d409b8a5e176a047c361010600b40028361054214bc000808f031205cc0b7809b05a61b4c69585db05e21b541bb82490aaa02f433d842516e21e3c05580ad843e3252055c9771386136c12f87b481370224045867b17a21cd43e7408f80020d8400281bb114612dc14c808b8b5a036a016c52f06c200142bf856f005a057467c86d304860bc417785db06fa26ac1488441069900b61b0852f0ade020c2bf8001000a06440c4816f005a1b4c044808b0c3a186c06d408b880a0034003834d087a1ed406d80cd00be1f3a016c52f031205bc0b98191097e020c00285db005a124c252837d093a0ddc17780450202022c28285f5080a00340b489791229022e1a6831508261dca041c2bf010213341a6402d81120d340028411087a1ed406d80cd0c3a1f3c20282b700de0c32000c083069e044c002802d000202ac04183610aaa1094313808b0afe15bc1a68415082e104c21e84410f6a036c0f1861d0402032c056808f0c9a2f443e783e705ba05ec42d851d10ae1c3c1fb809a815b15bc2bf85351316062410d8171048e16ec160408b8c4e044c002802d000202ac04183610aaa10942ae8515015a0d3420a843d0f6a022c2ca85c50b8e06240b8833b0b761d6c2d1899b0cbe2aac164870f063d022e3da808f02f62f4404540ad897214543138005015617942aa85450a82150c0bd87ab03c6023c32686710f1e25dc4a284d1015a0bcc3da86110c3e0cc4591408f857e023a0bdc17b01ca023a0bdc0e5057d05a62ed819106fa00aa089c361092a1044249834d0a82176c0028361005a0004208834d051e111405585110a72044c5ac87a48227189c20884670aaa1094089829b01cb193407241138c4e0d841a68555084a03ac12482670e76215c42d81eb0a9a162416040eb9a261922000c083005a0d8421280050da636cc12480eb00020a8c35482b505c2092c1be8169069e0c5c0bd8467082212442428641034a044c04c8395078506963128b590fbe05fe3ed8b7082f736cc016808300020b84354837d0da612cc1e4800502d2092c075824906c2109418b811318c60ea420441139392044a0b4c00f0ec5045628e81388227173c0c485110a6a04e43ef8007045207b4414864716ae0a82000c6d3144a083c177824f0256045c24b8171133a1c3c0c383170056000404f8623168503ae36981128107020c36980eb022709641778107849e125c2d4865081d7020c6d981bb06c2001407582a102ba138408381650501041e29a86d3000a03dc10782ef0a2e063409584a5067207ac5a1831881d700140168143010636cc12481bb0ade111407582290aaa10940838b710f1e25dc37281fd1045041e0418db3000a07f441440eb8fbe1d4c3ec4083828600b41b0800501d610f4225834d0ade1114147808311f6219442f82710ea5020e2d182bf005a15bc2a28541051e197433282c70592124c24b829b008a2b3c04182cd02d103ae0a1802d06c2155400287b501b6228c0ae82a10aba11142a285410a2a1b94313874d133629f43bd80ad057e168c3328467053613ec1dc8550815b0334324808b87ce1f3a016c0050026022c06d8a050059022e009807319f100b6045801306c2109400287b501b600b40aa8d39088a1d2c150402d81660f3c31483b1002615540028319023200b43d980b1057e05ec05640b1819a1ba4432877b0c9a320a056c5a3058e0b24022802303221714049c0810cc9023e2d18664811702cc1d88013000a023c512831902321ecc08380ad0942127424f83ff01b6024c02289eb02e2022c05889dc812702cc00987b5144a15540118c6900be03ac0c885c50ca2156c04940eb810622ba06dcced10c102b6083808f06c202b45ec804506fa008c35e80eb0966003c2e5803d037a0642056ca2501660ec418c81190f660f640168629015a10f459987b4815b05c40838361015a036c2e3811281b712cc2e48112815b05c404780db06c202b40c785c5022729dc0eb4107811e02cc1d884950822124c24884850b461c7c09b8045146216a4305865c81b7082c4f5408f816618a42128115011e0dfc3d983d90226112c3da80db020e05ee2338bb68227023c08a8361000a05ec24883ff0226041a0bdc08f134634541098115180625540c18ab7020e1254021849308f2176c2a085ba8273189432686a282472b644e74113882e118a07bc6a905660df42dd85da81e7168c12c865e81c30a2c6d940d986ee14b41a1409d8a7232ec1508b010ae5024611187d0810317ac2e9834c80ab0154367800b0b4a18bc561865d05760ae4022869d0cca0204208847b0d260c542fc852f0a090206367800b0b4a18bc561865d05760ae402280811a9a0d32040c58106ea176202ac52f001618bc3678ac30b4a1974146813f05760ae4022869d08aa176c0258b2b0991002e36780910a5a002c02a8a4f0ba9015600580910a5a1b3c02a869d0bb6011429681730a12)) (q (ReplayFast.packedGroup 6 0x10ec3dd84b90a262bfc327409b8f821ec43dd82db016618a416180fd0f56078c0e38bd9065e1efc15f87b301360b12197c0b30c520f3c1978b0e85b70b6c3df82bf068e2d9c3d982c38a460bd416186e8868f0ddc08c8bcb06321692194cb7f0ced0286050837e8623094c3dd87b106220ec4059833e85670ddc1598bac86231ed41158311057e1efc3d2832901660cce1e7862913622c3a194c7c105b72d9c186826908760c9c1e782da862308ac3d287b506220ca43e0432f97c602ca194c0b3079e18a418682690876068419387bf0652155407587a319d90ca65d687b2864f147c2af80ea86231f045b3830d04d210ec0d08ced06221efc18fc7310f650c4628f82d905b50c360358cec851309c41f384f70876178c07541c78b46071a122c1450489067e002830f158616e414d83f9051202c432f844d03aa30f4470819e860b147c16c42ff805214c40c842cd887609c42a985e905990b2e2dc829b0162197c0ea8c3d059604041bf41c782e2071a17cc3e305ea148c324896b0ef50bae28f855f08760f9c09182dd8bbe178c569867085b310ec16342cd8ad60bd41e98c98858f0f3c314855f02450b0633382c085130c3c561829b016212bc144865e858b100c39442c38ef6266c47c8bda858319fc1a64045858a011214ac66905860a52155c6370a5a1a7465481d082d3004c155821905ce05a469542b7837e027e12c86450026168c08b8d2b02e2269c10a827703de03cc14d809e85670004255428f8c8a205412c82ee84c714bc109c6450425098615189fb0739097e2a185410359009621f8129004903be07784b4848718dc1458458847f18ec06041e5818200042ec40dd83ca037207fc6690ca219742dc80fe847b14642cd8b790ed212f210dc39d1855084e2d285db19520df40e8420f84b20ba2106c2f1023e1afa105c11f008906be0d7845c838f0b1c10a41c3820e24da06ec6690586037201cc3710bc900460e381c3002200e20bcc17f04b20df440b84b507fe05e2103c64502520806011817f05dd07ee2e9865e83a318bc0bf808103a107d614d865e83bb169432e41db897e18bc3f483570b56174c0ebc50501620c520e8c5a50c6e19720dfc259037b191417740dd81ba08fa0d2c5a30c821d820c1c435122105a60f58171040e0af209ec13d19d9050617c84d0827b2f44115813380e61e92089c51f0f7d041e0a585f281df000425985d90822121431d40cd852200f44d5837d1a9d027669582b9013902d61f187b481630a6c2dc8664815b0a6c2dc8480813b1b4c083408f8ca61eba030c0050f8100b65a683e30fa100760fc8db280030d840028001005a17142e385410b92018408981890322074c00e82a10116218c33d8bd900d602d42bb8462803b06440c480050c3a0074431867b1a560364231841109662f84275800d0c3a13ac19a8be6803b06446b6805f003a01cc077408b9a561b52030c02d0a8217142ca800106c2109400284b701160a646dc8249054601842d28631017a13e44fb8b7080c307542dd8507004605fa016c361000a0184047808b014e000404784b7000a0d84030808b053209246dc82d3005a109405e867b069a110404e8b7111aa02b4313881d0f6a1474374409d85320014158817f05220df40df8d4e811f01840168361000a0274089808f0da60afc6b680b0811f00141b08061022602746b6808f0db20a8429a8918811f0274002836100c2044c6b6802d011e02c4175865081631554212862d0cf61ed406688570a3a02c2077ca8d17cd023e047800506c20184089809d005a00042aa84251ada04cc28885cd0a6a03bc15081d102fa189c09b867b069a069420884150cca12cc2fa83c90eaa09240754133805a0274002836100c2044c6b683170002176c0c4819109260df424e81d1003a01140be8101027a0d341df843d0f6a2f9c3d8822105be21bc41a411382ba0a8445140ef811e02740308361000a173429a82a11146061c1a68411016a12ca047c09d00c200b41b08555084a001424b8129011e2f6428885390a6a0a8445186270cf6069432881d11602061a04ec061005a00041b0800510c61b4c0778d2b094a176c29a809d054207443ab40ef814e1b4c00282ef0daa0a8429a815d197605a40e8800302f901860008361000a0d2c07784b710c61b4c06c84630752018206cc81505160bc2030c00101de218c36984b70ade036403085470a860a3c1b0844b00ce00f400381e7029605a40a081330b9a060c1278d2b009e298c25940ef86c20d2c016828f037a14442e585cd022603ba09bc2d910c903be00083610aaa109400287eb053236e40948249026e0f241ff83f908c618d407786bd02fe039405e417f85760ae40224137854604a4259813708ce041402282b90c5a05fc05e41bd851e0d2c1b08005037a1b4c14c8db90bb60df44d581d7052203b20ebc28b00e6118a0dec0010fd60d841a58113800a044a0d2c7b517a202c442b417b99da2c42089c07308c601aa06dc6e1162d0366053809b10c5029e29c83770da6176a04dc40300520eb46ce40618002001404d806110c5026e016809b0b960d2c0008361000a029c40a812908c601ec25b40a78006000417882ef014e05f4680800106960d840028112814f0d2c0008361000a074468081128137000c016800101361b4c2ed8bd7094a) (ReplayFast.packedGroup 6 0xf7c110818f0bc2178c3148bb305e602cc37a418f8a3e037c32482a30f061e043a4872d091a0c940c9409f8f76025e06286270972147c1ef8ba516f1011647d87bb0006008409d8ced008a01cc3da80970ad61f0204bc0290f7e14e40868433012e231c19f40458f7e23ec06286330c322b0c02285550d1e063c31785a505da027a0c7c3df09721454313894081430d9c17980f0808b0f7c022409787be145431386490ef61e0c5c2874905e6123c1b380f0808b00a43198ac30a72063c6b68143031a18bc2d28175008a025c25480a0831b14543138aba808b19a42d280970952202402240f1868603c419e4179945e141a09dc7b1027623ea04cc0070132038a09dc30d0f6103be02d80ee82431ed41ef851f0ac2099c161843109d2088409180ed016620d4313811385e6054441840ef8a3e15843928145011a0eda010c7b10042219c0778ced02231c9c43140ef814633b43cf866281cf0bd419140b18c32039a04ac2f7170900863d8822b0f821ec400187bb016200840998cec80431efc3da8ced114603bc18f88630fa2168c0f1870f0a720b240838191042e008404a40ef8442228c21882f90c4e34141a789c30f961e3c4b9806a81db19e462f878f0bce2b42058c7b100061eec3d282270f5601ac05880c580e61ed2058c2210a3e10dc2af82690cf21e3c4a287050e2a02cc1ef852112b62de416f8367062600a429883fb068102866888664813f169404b827d0cc9026e6568691035e1a4a04bc62f03b9000e04d800301d20a3404b80a1013e31aa050c09b000606fc04b80e9051a31aa04bc003000a2b0c04d86450f4a004c094809707fe201c22484b506b212bc23c829b01422c2c1c1409781361e94322812905de026c3dd8003012e068c0744097857619143d28d3f01d20a343d78129107a00143df8ac3012e009414d83f901623644062834c812f04a400980a1012e087c4198245106103a63228d7502fe191417440c5874e16aa04ec691195a150414f40938e8a2a82047c1130f75000e00187c0806716e40fa400381360adc001809b0c8a1eec01987bf04c6084c047824f1b720bbc2d482c5102a0274328829b0932126c3bb85d901260634076822310620b343da861f01d2180c06240ed8f761f543e587cd0fa2078432982cd0a7e1ed41c3861f01d31e5c5c940c58c121972049c6450bb2194418e82c0811f191413a8db9096d00ce001809b0c8a1eec01980c5012609c407481291a56063404786510b2a16c42d780ed0b72197c3258ac90ba21e22076c0ef079203b2077c8030f5d03b613884fb01da19ec3da408f9a5604a4138829b092e12645b380ed011e29ba076cb670abe147c27d87b50c3e0b2c25c80790f961f340f0865304b60abc3c7838712ee1daa074c003037a026a049c75701250316322827501270bbc09484b68067191440a82ee80071eec04d8645056205fc09580c501d200cc2b5827100061efc131821306fa079431384b90182165421287af0ca619dc4768788800703a401982710f7615ac062809b02fe04ac15c82590562191428f800301260f241fc83f707e21ed414482cd0fa1000e00187ba806703a4062809b02fe04ac15d82b904b20ac432280ed04c60df40f284b3018218e432185a100020e6436a867b00660fe425b40339aea03bc095802306661af4310803303720d340c38413027605f2076c0c5013605fc0958259056219143dd87bf0a3e157c0768d75049207e404983f102f21eaa049c5b91aee3644259842506ce19e43c8872d0b7e165404940ed8f7e04ac3dd8d75049207e418840e9818a026c0bf812b05760ae412c82b10c8a03a43df837d03ca030409085a1089d03a616d8d7501b212dc1fc80ed0221031604d817f02560ae412c82b10f76191414d863b01d20acc00187bf06fa1764062830581ea1e92062c6bd001e0d9401e40039aea0a441248b6700060c14537822301890c161118b9e800715ac5b3812b060a1ed419987cd00ce0d1c465831b07fa0de4013800312190d1e3bb86df0fa10cce0958346860b147c5b3830508761f5419781228567026c0bf86451aea092414d812b04b20ac43dd81f906220acc3df431186661eaa077c12b062210241be80ee868f0ffc585433396ce1ebc3298a6f16be0cbe1e48b0a86232d9c67881791042206440e87b507b206720bcc16b0f6903a604d864504b20364635809b02fe19146ba82bb01b218ec14d812b04b20ac416d87bf06fa029c2ec80ef000203a41ff8b3102f103a620480e90d790b6e6ba825501b22d9c09584b701422c2c1ff82db1032207412087b485b7087c5af81771066090441640978faa025c38a42cb8c5e11dc2d8817312510b162d480a6800712d402781870a62111c0be80030079084e288851504250b0633387d685670df418e863b05810a5e31785d30b56197211bc1f90c8a08da0e3c31d06990326064858d0391067e03987aa81371ec411587a50f6233b403987b10456026c561830f0f4a089c0e383b10166067a0e3c09b000a1efc3dd87b10f6a08ac3d2822106661c520cfc22114920b2c0cf40e7852e2fa204dc7b111f60c443da87c101360fe414d87b10f760b0c07387bf057e0acc3d940e78f761ec4161809b19da16e41fc829b01ce1ecc03588cb05fe189c0e342c384ce15ac29182f5058617845668a0e838f)))) (q (q (q (ReplayFast.packedGroup 6 0x25605b80550f6a01146d280730fbd015609d800300aa025413880a4812b1eec09d80030c4a015435881510446025400588751ac620fa04ac05500061eec09d8223037e042c219879b0c4a1ac4051815107be0e6c05b85150c921de43bd878311e6238c04a87491442109c1f0848d070e119c0e5883108160c5c1de886a83970d9c0018539039620fc0f181dd1686223a0eec0030f761bf41b6859d0675072e3678c170bba0ba42a081d50b7506fe3dd813b0006189402a86b102a202dc1468875021610cc3cd828d111e14e4111883f03c62d0c1258c23078e232a02ac7a50f7604ec02a827100060f7c27a80b703670dac39a405582a21f040248054835f14540d941ab80de1ab20d1c28d0f8104ee09d81b7016d04ee001813b0c9a1eec2b58625016e329428a806300ea05f61b5800682a329a4001413b8006011409d809c828b1eec28a80030c4a12e40be413b8f7614540018625097205f43d280b7008a1f0414586cf08b102de3d58229043e02da08fc6490f7614546b184da821b20042ea40dd8f76145426d80198ff20bfc00c8150812b10bc2b68094816f06ac67c409d80161f02026c62507121ba4685877880931eec001862516dd0116001813d0f6100862dc85eb08f6197a001c0490042013409d81f9013a1eec001877d016e1efc17587b48007000c010809d027601241f687bb01ba023c3df855f036e10c402240dd8c6e064a022c2dd0089023631b810c80930274001808d009a04ec3dd8021016e023c3df80dd0f4a10dc0a28049023e09743158326828b157c29080450c4e18ac451801305fe20c206ec021027601340fc800301ba368443f40dd809a04ec01081f900de037430f87ec81bb3384001404983f201cc024884701ba244208fc073015d02de31b8046811b000c04e804d027600843dd808d011e1efc2af80b7008a189c31581450f5902de0358204811b095431b811e80b7016c04683268093211c15882e6808f228c0fc875705e20ac40bf8767008e012405b85470395058612c86f8813b02743e08619009a008457887450cc616cc0b0893e813b1f040d1804d004204fc04e419b8822066a076c25508b1027e3408692813b031c25b409b994a1ed2026c7bb013601343df8561011e0274010809f0276051400180ed0f8209c45a8878f0f2625143a481af037e07443e583eb10610746315822309c61f420dfc705037e1f2c41a883307da1d6448741bf8a621c1431582231aa2025c3ea83c90af20a94189838d08f611d457a8460835f0a24022862b0f95013609d8021013e18bc31b836b0b4a14bc15585d51952176c15081d1010201340258a5d098a0bc40c8831502b607fc677800681db0274010809f027605143dd809b000606bc3df808f0ac21f04138843716a21e3c4a2870501da044c0dcc073106621a43158db0822701cc03787f910f103b61ef8521008a03b4315811316cd06be09d8021013e18dc2d2852f021a32a42ed81d10096362204ec021013e04ec0a287bb0136000c0c986370f7e023c2b0809d0f5a18ac3e08223035d06de3a887b4828b0964615409d80d604ea04dc13b013e18bc010800315e22b0c30c8a6d051a0154236809d0cba199415d854b19de051404d852903ce24d20c7c11b002621740db818f0c9106de1ef806d103d043e087820a831f1dec47c8d2d10320ac413c82e682771eac0c78d1681bf087c3e240af802620ca04fc6270f761454057809f0006037c3e08703012d037e00187bb0042027c06f80af02761efc2b087c10f76145400187bf0c4e06bc1f68af716f106be10280458862011209dc6370326189c28a81af07da04ea0dac907070106be31b81930c4e145425c87df0ad609c421b8aff0cf1064e145811f85d2047c17840af9586008406f828d15e218643dd8003013e02bc0a28da5013505f61f68940815f064c3d28af11586237c2b88515051a083c53688b505d205fc15c817d0dfa088c4728831015e1ed20c9caf11586237c2b8828d0c3232b43408a6c823f047c0bf4145916a1a1206fc11d013f189c3dd85150346064c00181af0f7e158404f83e909c61dec4cd8aab01be01aa04fc003035e1efc3dd81a30326027c035814500e621a20d7c0210c4e1eec28a81a30326027c00182430f660fa409d41a3832600841468af1021b043417441938f56063e0108121843e0b4c3de410d91ea05fa06fc097031d027e04f807300061eec01080df021a1efc04f8121028a1ed20c7c07311050516313851307be04ee04b87c0824300840018af11586186414688b500de254404d409f8f76000c086809f0f7d04363dd80210052004c25c86370a7235b428381430b5217542aa85150c4e271c37240df8052004c08d80d30f7e01ac04fc09f0f55034e31b853902f20bba057c4b9154a0bd4399872f0dce239c1da84d1036e06d4069409f8ac20514046818c812f15ac138843701d501161ef812280431ec409d802100061eec6768045013e08ac3d281d90a3e1584132810d012e088405788310b860312057c0b303c630841ea86290546037a04fc7bf11f61eec0018ced008a025c317852f0b4a319439a409788ae1eca022c22b0f4a0114676802100061eec04f80c5012e14c4014839b024204dc03780af1185027e67680450276008400187bb1586027c062862f0a3e1584132810d0866) (ReplayFast.packedGroup 6 0x154009883f10621b3c0058699005214e40bc405580061eec00a886510ae20bc38c8283010e00a4234841b118e165428a82350745013e6118b4280731b5c19680f9020a0b9a00fc16f0b0900462c886cf13c60d240768699107a04944ef8010802b007c001804f0c9a015431287bb007204ec00f8039002a0fbc0994039803e0054001804f0c9a01542de808f0c4a1eec2b080390c9229bc3bd82710ff606da01cc0b50029007e001804f0c9a015431287bb00b600541f787a5003e013c03682710072004c3dd8003009e193402a8ac90f2a248c2de808f1b8a205c37f85ef18b9007e00a80390006013c32680550c4a1eec00f805b941629ba00fc3ef07c6207c1ee87d2802b016c00f8003009e193431280550f7604ec1e48039002a016c00f808900f2025c5ac83db0446086c0818834812f00543d24079873607dc0278055021a0464138807905c9022602d801f002a000c02780550b7a023c31287bb0112026c04b875081370fb445f87d1054a24da00fc05b002a00e400f88690fa6022410d8099844620ca044c00300aa1eec02787870189007e00180550b7a1eec2b0808f009e007c3d9804f0112092413888150132086c18240998006013c3268055018a252454b89748113000c027864d0c4a1eec02a877114dd016e00a803900e2027402d40718842207202dc04f141614c4001804f0c9a01543dd8ac9096e1e240ba839d11e61c2c1ad4015802a01cc01c800300aa16f43dd8561011e013c00a801f02521ecc027806b0052100c13886e100de016c003814b1a19016e3dd8003009e21c402a401f8c9a189404d40158072016c00f801480b705dc40e401f803e0e6c027802900da09c4038810d0a62132200fc003009e01542de808f0c4a1eec00f809700d9007e001804f0c9a1eec02a856107aa1ecc036827116a210dc244805b003e208200ac03901121eec02a80030c4a16f4047804f0c9a00543248a6f0ef21dec1368a7d133620740898019113500563d9809d0132005417f40998072004c3d983cf013a14c401483c913221fe45a3882481130f7440f40398006013c32680550c4a1eec04480e300721e941f7822b14de09b41388751103500e60718073009e000c3dd87ab04da137401c40898132000c027864d00aa18943dd8cf901de1e9407181410456022409dc13b14dd02261e48b5907b6216c152807b000e273404441418736013c086813b84e21d42089c003009e193431287bb00aa29bc0d8823c81df33e403980e39092000a04ec04f00061eec6b387aa8133013c3dd80550cde03bc3d58561000618942de808f0c9a32943da80990f4a02743a840998f7601542b0804f000618942de808f0c9a32943da866f01de067a027c7c1013201140278055000616f404786250f4a0fbc324877b0226013c3dd80550ac222d43fd89370f69026609d87c0809f050402280990226038c43a883f03c6004c10d87a5028a220c08c807b06620ff41ed8751111e19045a18d8302560de40138475009e111c01e41458f76000c02a84df0f0e1de2071c113008a050404c828d1b6e1eb204cc7c10282044c02280550f76158445a8735028a05440f1866d0286026445f818d01c6014411640998cda056c0a188b50e6a1e941f6818d0131054645a89371065051602a80030b7a023c31287bb07be19243bc88f30f5a1ecc1b9821a82831f044b8813b8226186454780448233000c31287bb00aa16f404786490f021cb43bd899b0ac2166c25c84a6822737143d58003027a1ef468b410d8006193402a87bb15921e3c4bb85610b3612e42898141171103663268b150d42119c2ca84b0818b1eec02a85130006166c2b0874d0eca1e246198d3d148901860d6825f0e42074c2db40558f7e1eec030856b0cde015400180c502321b4c089862516b203641388a4509ea1e243c78949128a192411185110a4620c43fb84450219044e08c80b702761ed430f811282771eec030800301b209c408c80c500aa02dc1f384f50129036602a8119016e1b4c06c4119847203163d287bb00c2000c08c8055016e1b4c06c827113961e244a486251b720a8c27c8595014e031400186250f760184138843b03421eca08cc7a5016e04640628061000619343dd80b707362f4442b852307c6154c0354119816e04ec00180610c9a1eec2b5805500d601cc2018119005209c43da8bd10626367421d885b05e60f3c1c4832882771eec28a84b900c215ac05b813b018a1eec28a80030c4a0e6c5e88cbf10ad04ee05b87bb00c215ac02a800300d6100c01482711b3a272c1798acc80c301843df411380aa1b4c002800306ee029c1cc800107fa1d042a087390956338c08b8337090902560f986d306ee1a1c05383991ac60bbc00085a701820414168406180c201563df80b70276015404a81450f7609c400189c10f261d2421b86250c9a36b408983ed0fc2088c04b84f5121e0dac2338151037e21ac418853d00f6269400341bf9ac615e441a415190d2358c4194113828a1eec138800313821e3c4bb84370c4a19346d6856b022605441b5893682a31eec138800313821e2447986250d49044e00187bb0fa621a40578539184a09fc0a186e5022505163da8133013b1eec138800313821e4c3a484370c4a19346d6822b07da1f8442b84f5121e1d6442d40958006025402281450139)) (q (ReplayFast.packedGroup 6 0xa2c272401d8f5603d40994015800614ac28682010321002e2b282711489000e005813d0005002e00587b5002a03ec4a3819f002b345c00587b50f62007400a80230ebe323200ec7b10016005425b81f90efa004604c87d2801700741cd80110016000c1cd8849003e000c31287bb003a0f7c28f86490f061c6c3bc88f314fa261c1b9898501ce1eca00fc0f50f4a007c00880150f8202c43d5401f80060e6c5e880de8023000c326839b003a1eec0088625198d007600f801d0f6900c61c180c0803b0124018801d102a01e400e8815002a09540188037002636043d286d1045220a201bc087017900c60018045003a005440a80310daa1efa018c01d00d616f400180710c9a005400e8055102a093431287bb006e00fc39b816900c601d42fa8031000e360c212808e807f007440a801500aa000c038864d006e1eec2af851f0b7a07dc312801f17a20f9c26f80e514de1dec212842b0872266c0448273045e00c600a824d11460b9c03186a9056a00c40648076806f16f400a824d00061eb411188a305ce018c03a82a3000e079c4ca85f90bea17ec01b8c130f9a0b4401f8101020a022c2b98189005614c419584fb1271022e00187bb0d5e05ba044c7bb002a1c1c38486ef0dba051c25d4071802a00743e0805588a2025a00ec01f003a1ed201bc5fd002a07e401b401d8092005403881f900aa022421d801d0126022c00a80030c9a07e431287bb0a3e157c163867101ca1f543c483c91292026c15182e71a5604ac04e87cd05521f2c3cf8b42813b07c42d9409b8c9a25d429880d8812700740448049002a01c40fc87bb05d6022a00ec0890876000c02a86250f760074047c2f90fa10076044843b000601c40248625002a1eec11182eb0f7e007417c88308113012400a807100aa000c3dd87a50446027426f877911e6252404d808901260054001808f0f75026e02a87a500061eec00a804900e2088c04e84df0ef6238c1f382f501360e9204ec7bf06be007441f409b809200540388425012e1f02049c6d10c32024c04b408990ea1b44184858b0111022e3df8db501160754053409783f20c24389840c811f20fc0f1816910a609841ad4089914607e43ab876705e101c6044843b0006015402486250f76007c00a808f0f7e1b4c25b878d1b021ebc1248b7503421e3c4a28071012e0f9c114811e812f1b4c6c087c902d60e6408b81bb0e1d023e21d80030c9a18943dd851f0abe19c407284b70f1200b427d87871309022600a804900aa1e941148c6b105204fc6db40558006015402480150db21efc04781290c4a1eec044864d08760b642af81230ce20f8c3c48949012e00540fc800311460b9c57782fe812f005403781f90252000c435805f0026228c17380070546079c4ca89750bf20a743a78c1305a1022600a86e30f810156024812900aa01e63d5801502d5015604480498006011600f884880471d7c3e4401f80aa008c022801f009201cc676881a809303f400fc12907fa00a4370807300da16f400a80030f7602243268049175e007c1b988710eba09243ce82e7054632ba024c0030c9a1eec00a826f15921e2411888f306e60bfa022c04904a5008e022800300f2004c039863100da04a402a85bd002a1eec044864d0abe025c40b881d00462064406825d055207843c48a6f13f2247c475894907b202ec26c8599032d008e00a821905ce26ac0118baf0e9e14ec4f84097824201e2044c0150252021c00980bc810f1b4441e407991f601e43d880151a2e00bc414813f0da211241b18b130d2901e603c87b1002a00ba03cc0030c4a01543dd855f0c9a005425b87ab0bca08a40b487cd04ae077c6ae8a6f0f121ddc475878702ea269403c81ed000e055c004818680f305d44d2801500062d0c610870d0546001c2638a41029226b202ac07900e6015467c407980aa218c3df80790a721e9404381c30449021e02a87b080f3015443187bf00aa179403c801502aa1e94112881a80f3000c3d28b590c4a06bc3dd40558f7e01240098947002a1b643d540499a2e00543d5802f83f21df2008c00b0862000c31287bb0776002c07180110f7e00bc3d980491ac61eb201cc6eb000d00be0488d170f7e088c29c800304fe080c00a87c90faa07e4451858300120624017817d0c7a05cc1ca8051007100be001864d0c4a00543dd8515078a1ffc652401181c6002c1ef80030f7e18943dd8011005e015417a81c110090156008801508620f7c001864d0c4a1eec40e806f00be01ac0d980070a2a3294351855504ba053c422402f8026005400186250f761cc429c8029102e00bc4f8827f000e208420f80dd09722e945ef4011802a10c41ef80030c9a18943dd816b01aa36b409c81770a2214540c1400b8f6a000c5e880550f7e000c31287bb00f220143bd88e30022021c3e080030c4a1eec402877911e6148c4b7800a802300543dd805b00221bec4144079802a1efc03c808701121f7c43a88290a7207e445185830012308c111883f020e1aa41cf80068113005436786aa810f00544328111103501e602d801110ea1cc44144011827e0a0c008405b90ca02c440d40558f7e000c31287bb17a2005410f8055100a1dec4718aa50f7a016c12a87ad041a021c3e0405b802a1eec43287a5039a0a0c043847e80ab087c0018bd107be1efc68b80150006) (ReplayFast.packedGroup 6 0x29141b387890f1e25244a2869f0c92119c256406584521f4c0d78064813302c4082408b800a00fc1cc86d3019203dc177406d8116007c045806d01961f04009800508620f7c31380990f7e14642b280eb01ca09b40c74099823602641248005016200a4069819113e202ac61380d9043e03d4066871481b3208400380cd87f61b8204cc11b0131032e0ac808a80db0314101806d015d03160ef8c7c813300140588095805205e4173408b80ba0472042c0ef027e001c0f78c230e1e2d0c02188210dd61a9c2d14083896e095401f81c30312308c0b886a9021e0b9a040c6070bee037202ec03f00b900ee0d7803f038603bc0c480fd1846001c0b886010dd500c6441886910261f4a00dc26f05f500360fe808b07410016002801b001900761ef878b16750036002800d03c618fc0ba81b3028228da00ac28b0029006e6b281f0801b00340d98004801b33e40b2800582a6003400d8081000a065c02481470382052404c80c5003a18bc187814b007606a40418085000e059c1a6843f063a197c4708c3d006102160cb804917060362041c071028e079c093403b80761fd200ec00d003600740a9884901031b441468309009a00960cf834c80371fac0a9800d004a006a026c197009202646c6401b803204d4187862f032e012400e8147029a052c0a28d2b010205fc041804d023203141a6843f063a006c003839719ba0682041c157007a009c34d4081861e18bc0cb865f052e071a012c01d004a2122026c0bb01c500960a9800d00321b4400e885d000a065c0248147029a1efc0a284b7025234fc0408119018a37144198817021a20c41a6882d07c614943748025029e013441a4081803a051c0ab8403005201863708084807710fc06c40198da2065c024845105261a4a00ac0fb0d09003600a801d029a032c0a98015001a218c0a48055029a051c03880bd06ba0064322804703b6308c0c68356801b1f0400a8149029a15543128153003a19340408bd1012a20cc417843b03c203b40068671105a09240fc87bf0f1e09044e1883100c2020c051803a812b00740a6822301961e92041c05500e2051c0a680bd05e6052400e816700c2020c0ad805f1b2d020e3ea84fb071233fa006c05500e2051c0a680bd003a0254100800d0255020600a814d00ba01ac431405d851603b200cc5a50a5e0afc04083770246057c0414015819a1eac02e87c1003a21740a984b702f6087c094864504c620cc00a87bf0876193c3c789c3128a347c22d8835003220c2066c7c1003a1eac5e88b110f560174137814d003a054c0eb84b7043e04a40bb883307c610ec0b581390cb21b4c0ea82991b7202ac06641d78c9a1eac02e826f003a075c3df84b7043e056400c88330aca20d421d8389079e2b520ebc1530da62eb400087f3096d06360bf8296820b1b4c1bb80790bb9020608285f7028e169415f818d0101041631781470b4a0afc0eb405d896e0174082416f855a0b9a0a9c16f02a60834431408b85e6022a0b7ccf902a7054c10b816e8437212c0db416f82a605340b7814d028e01c4076828b0492052400e887f0aaa1f0421b867900221e3c4e181f281db035407d80ec813f2bc40cb8049052632b40cb80490526067c04f42198aca03aa0a5c62f0b62052a10bc14d0427037c45a80ed83d203b4003420d829a05be00e80cb82b6017c0b780ca82e7092407d873482930154038814882a7251c3d54105829a02ac6cb810480c3051c2988060803b00740a9414b82e6052a00ec01d03be07c200ec7a50452007209acaf10269082e0cb8384841303141a6420580ee1efa0a9c947003b00743d581b30a62054c49b4003951a000a100cbe70005076e0ed800283ff11c4001412d825a000a0fac3af000507ce10e800283e31d2c001415382a6000a0f6cd31000507963dc800283c3119400141df86a6000a0eec7a1000507563f38002839b0eac00141cb8412000a02bc0570005070e286800282cb0594001415982b2000a0e0c72b000504d609a8002837f0f04001416382c6000a0ddc65b000506de2c9800283670a04001416782ce000a0d8c4d3000506be1438002835b094400141a1850a000a0cfc2a70005065e17e8002831b0d540014187859e000a0c1c4ff000505f620c800282d336a4001415f8996000a0aec4c30005056e2a4800282af203c0014155899e000a0a7c9030005053629580028297250c00141499532000a0a3c4bf00050516278800282832a04001413f9316000a09dc8d7000504ce1e68002825731a4001401b8036000a092ccc90005048e59f8002823f23c40014119977e000a089cbf10005044648a8002821b1354001410799a6000a082ca8b0005040e65d800282030c0c00140fd9372000a07dc993000503e6628800281eb2a2400140ef9896000a076c9db0005039e5ae800281c72a4400140df9756000a06eca79000503664b6800281ab2b5c00140c98ade000a062c575000502f627580028177053400140b582be000a058c533000502762be80028133161c001409789c2000a049c30b0005023e2738002811713b4001408989de000a043c4c1000501e62bf800280ef14d400140758af6000a038c15d0005015630e80028093185400140458602000a01fc537000500de30d80028047000c52280230aaa244c23a4023884a2044225401f8006))) (q (q (ReplayFast.packedGroup 6 0x364445d8462807b04a40de4037800a0c5c3bb80ad00490006322817f06fa07b42ed8001047d00d647c800a805b001401b809303ca00ac0c585ba80531eac090811c804f2524542402596b200b43e940218bfe066200fc3e3087604e200ec0210689006e00887b28033362c44740118022009c368804d004a009c00f801b0252004400e8018804f006c01381ab0021009e00d80130036009c0028011005200d404f8af1007e34fc3d580c507be2de410f8785105a248c1088143184900e6002834b033500a6002803902b200d42cd85190c4e0044024803f018a0f7c5bc87790f0223cc4a4872d005209ac0a784f280530014014803f0b36146400881970092033c40b83fb1486206413d8d3f007a3584341845d02660d2c20b80c313c2000c0d3808e807b0014008827b005200fc0cb80490d2e2a9c5168367184a025c0784039800a046c0088293007e025201ac7bf000a02c400880751751009e0ef801a804b0a34184802480430d44245401f80221b44026819702fa0824403401b823a004401f821280231f0400881ad0022006c094801f03be0076201803f005202ac0304011803a009c0088005003619143da803500721dec5bc83c909f60a6c6c2817f004200cc30385d3037e0d3201cc01f087623e4327803c806b00143df80350632006c1cc800100710046013801d002100f60fc803f01d90046002864d0036007c01e87bf002210ec021804504e22dcc27d81e1009e1f340e287ca808b01540db860f03d2055c03f4043800a10ec28c864d0c5a0f9c32a8b7901ca1dec2ac856311c60112008c0050022078c0db804f0016010c469405382c61f32022c3e718360e2a01ec01b000a01540ae8103014e00ee0e985ba804f006c01382b7096d00e600d83770132191400f82c5073203e4695809d007a030411d866a806b006c32283f7053636140bf80210066174c1a680810f7d009e0028035004e193400e801f007600e4021c4fb154500ee00f80d7000a007c00d801d0c9a009c01a803b0c5a2dc43c487ab129208a410f809b0aae1f2c15184670c82245c37c80ef000d00ee00283c907ee00e65bc8b730ef609bc47187c91042306c40f4035804e193400d801f006a1efc04c8377016209c45b88789129200e4000839880730014369862d0956119c5bb85da806b006c3df80b1006a0cd425b808b0dda34aa01ac00500360fdc18c801f013212dc6d9808b1876029c14882e1022e34ac4f581cf03a607ac02c8277048d009e00e801f08761ed200ec035000a00e418c801b003e00ec00e801b088e19141fe817d008a00fc0898339004e124c0bf8651069a1504080403b800a006c0fa87bf00720c6400f864d003a10943d5826f0cea1e244a4897505460ff4022803f0672129425182ee803b00dc0dd860d0722007201cc01b07fa07d40be801f071a04b401d8035020e109401b87bf00721eaa01dc3fd071a04b40be8645053616e46c2834d02fe07ea01cc0050c9a09bc5b88789129225d4151834d096e021c1e3801d82ae01f200dc7c1003606b400d80130036077c3d68005003e006c0ac8271005200fc21b801d19e600ec3da83df00a21efc6088637007202341e281790a0e18142ff8291147603fc123403b843e033a00ec7c1003606b40028627003e10dc009803f00520564138801d0b7200e43df805107be031201cc0050026023431b8291052a141a00ec00502b209c4014803f002610dc1fd8b710f1e1e4c4e18749018a0f7c05589f1000e1b84084848f0142260a00dc7c1000a007400d8cf3006a078400f88bf00721f4c3ea87cd04ba194c5794039803e00d422f803f00e2308c0f0843700aa042c032870104e201443df815d020607fc0b8816d01de015c03f86eb00a60d342ff85a305ae108a00ec7c1000a007c21b801b063222fc01d8307080e12dc02187c90faa09bc613801d15e6168c0b085190ca61efc3e6897b057a03bc01c4043800a10dc085822910420f443cd83891386238c5cc87470ef620644878b790cd2119c3df863701e500ee002801f086e006c67988bf096e00ec13880510f7e1e94002803b04e20c64114882107ae010a028c0050a320862021c2590b4606bc0228637187603bc1778007025e010c375401b8f82006c028804f83c600fc038804e80a3017400d800503c201c401f801f08be015421b887f00ca1f2c3e987cd16ea097432987890f1e2dcc475894913861efc0ae81ff025603bc1a6839300fe07cc02886010c0e0cb4119847a80cb001443f8071007e117c02a843702160044111882d173e2dd412e8b8117321e5400e895d05e60e1c37388b908ce02f4068815d03fe181c05c80be80bb006c01ac07b00ce000c0388168803700d425b801f086e00fc183887f00ba04fc077800703de0f1c5a182591846050c00d405d800a189c01f87c900ba09c459d8519104e021405d80b5000e0f1c052825880bb00fc0e1818101de308c00381ef168500d625b801f07e6011401a80ef00f900d601b83c7122e0ad412c8d7d0905007e01a801f0f8201b401a80130f5a100c40a805d00d2081c01f80da80bb00140ac805d0f7e0714032821f10310196002881504f200fc014816f0a0d01763f983770da6110459a403580ba1f0403682d30f5612dc041826d00ca00d40028627102a0a3c326808b0f7e14642b2859b1712) (ReplayFast.packedGroup 6 0x26da008c02702aa00a4003400d801a0042005c06b00150006005800100b500ee054800a8073000409b4037833a004201ac0110bda002a019c1cb0015003e007879e806302cc005402f82620042016c1ad001500ae39a800a8053060c005402780be002a012c06f001500165bc8004804700141d9801080430e24008401f879e004200ec5970009006e313800480330f8c00840178a32001200ac0011085004e000885680231ed405b80730015003e051800b91f600263d88001801e004c000801700761e94004800b000a18b400080170052003c0f181b7002204940f080430f7e21d444188530b36146c1f286570c920e8c3bc877b0f0225142a788e30e5a0654235840f0039002e000802c801300143168001002e1e940148011041621d45ac851d001222a40058b9b111d002e00786410041002600b86d3001100060078013000a005c005800f04b2191401481e30b460854000801919e60ba414580150f6a10ec3df8249036e004401b80508033001414d80330ca2174c0e985b4802b002c00780290b46058449b4001802e16f4000400b800a00a400781e3036e0064138801b0c9a004418b851d003e1ed4011801500160f24013877680471efc01180088033005c007802901c20062011c005002e1b4c00c864d0052003c0f181b700220c5c011801500160f243bb8025004f1e240138cbc8047005c5a94019805200443a880250f7e00560028029001e078c0db8b790ef600d400a4017801e004c00b8019001e00a401181a3041d008e0028627002e00ac00785a30052078c0db801115e2011c3ef88750a320da416a888f0042008c018402b801e00a414580c700850066007801704b200443ba80190c6e00a4008802f0255006600286270052003c0f181b7003214746d8877b11f201245a887be80330014313866f0052003c0f181b70022143c43980510492035200bc00f002600443ba8017003200243df80050a320124316800f0052004409287df10ea1d840d2836900421ed4011c6e90bae0f82010c029001e078c5a1804103c201c40db8055071a01ec033800702da06140d4813a801300a402a801100e2079408180770256008c00485db009600aa00cc0050c5a00a400781e3036e0154008864d009209c421b89c1192e2dcc02687930a221f44439874908e601c40f284290b762fba00bc029001e078c01c801701be121a00bc005005216f40c38021003200a400781e3020604ac06a816d00120b8c00b403980221dd4014800f03c606dc3378487009209c421b804d0fa2040c09580d50fc205b400482e310d6005e60f8006801f00e40078017007700a40d180e8801f001400b86450052003c03987b500220c5c03580e9051a04a401f8249046e0114313803d087605fc19780508073003c0148071007210b43e04039800a003c022802900d60784313843700720fa402780e700a100e6002800f008a00a403585190c4e00440b9803b0ca62bf464b878f07be25140dc400f802e00a402a800f12e220fc0cb8af1051a061c536819f195a0d3401c860501bd011e57886371151010e01480550516018c4da400f8f5a005c00780050c4e00a400880430c8a00dc5bc877b11f2014c02b86df008d015e014805504461f340388a7080a700a401d8d2d008d010e008877503a2015c3bd878306d223e43a4804315fa0122021c029009210a45a88052801f005c3df800f000318dc0148011040a04ac000802f96020bba000c637005204ac01782e1000100be0088d44801f00143df862700221dd400780570a3a36c43bc88f3000a005c31b8627005200440f08193040a039c0da85e7192d005e02c802f002e00a4008805d106220fc02183e302a1017601481e1014601cc3da81ab000a00a402a801110ea159c4fe885280b300444b8877f008700140148017107e0a340088831005e1464316815103c21ba441687830cae1c6c49c832105461b44174403b805200440f08844805f1efc00b802d8052061c3e040218052004443a818710e5005e0028029002e01cc0f08045009218b40088021043620c44168241015d0086002802903c201143168011009e002c0e2878f108a211c4a2845a802f00140108049002e18b40148055002200b43bf88310f960784021882d10661b7c0fc87ee805b001401481e1005e0714016402f800a00a40f0864d002207e401682a9005d00b611187cc804700ec0024021800a005c3df86d3009219343168029002200843bf88310a3a01c40f082050c9220b43bd825d11f219cc5ba85551066047c2ea802d0111008600287bf0092003c13880570a3a016400280170da600a402a8011062e01c410281e503aa088c3e6834d00460f243bb802508de0e4c240867b0041008e002862d02721924212843b0ef21dec3e988eb129223e41c782330046181c0e6405983c200a202bc011012100be49c877d0049005e002801b002e012421b8045005e013e10d8028808b00a402f807100aa00443df82050306000c0398110802f001400d8049086e013c00b802f8c9e15940224017800a18b432680290092015445181b70c1e07a4017807f0f6a005c0ee402f805e00a2027c049086e006c3df83e9001e09c4026c1150009003e0148055114607e403c8755036e07240f4800f000d012600a8028808b1e443968bd4807f0a6c2dc83f9095e)) (q (ReplayFast.packedGroup 2 0x740178022800f02dc00580250f7e009c0d8800680170cfc0044001816e228c00082210016003c2c7400b800204f405b80290002088400887bf002e02dc0058163003600e44168037003200b416f400180221efc00b80b70016058c0fb801b0002005401b8019005a004a008c011016d00a62d1802b0076) (ReplayFast.packedGroup 1 0x5b80550002002c0128007002e002409e81d9004e01c44f980310b46000c010801f000a1de43bd878114fa238c396800d006a155401985c10f66))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s2483662 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4000,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1336 u92 92),Z2264,(R u121 Z2936 121)⟩,⟨⟨(R u74 Z489 74),Z4136,(R u74 Z489 74),(R u74 Z489 74)⟩,Z1533,(R Z2430 u103 103),Z3197⟩,⟨(R u71 Z748 71),Z1752,Z2637,Z3578⟩,⟨(R u84 Z1000 84),(R Z2059 u103 103),Z2793,Z3862⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4026,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u60 (R u28 Z1401 28) 60),(R u101 Z2322 101),(R Z2998 u124 124)⟩,⟨⟨(R Z545 u67 67),Z4157,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1551,Z2474,(R Z3233 u64 64)⟩,⟨Z799,(R (R Z1843 u4 4) u35 35),Z2659,Z3665⟩,⟨Z1062,(R (R Z2141 u10 10) u58 58),Z2834,Z3885⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4049,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1496,Z2359,(R u121 Z3041 121)⟩,⟨Z635,Z1592,(R u121 Z2519 121),Z3292⟩,⟨Z859,Z1869,(R u101 Z2729 101),Z3757⟩,⟨(R Z1123 u88 88),Z2219,(R Z2881 u64 64),(R u3 Z3935 3)⟩⟩,⟨⟨⟨(R u74 Z470 74),Z4074,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1512,Z2379,(R u121 Z3137 121)⟩,⟨(R u74 Z690 74),Z1635,Z2586,Z3333⟩,⟨Z907,(R u101 Z1939 101),Z2766,Z3791⟩,⟨(R u57 Z1248 57),Z2236,(R u57 Z2920 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4008,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1381,(R Z2273 u124 124),(R u121 Z2940 121)⟩,⟨⟨Z520,Z4141,Z520,Z520⟩,Z1537,Z2440,Z3202⟩,⟨Z758,Z1757,Z2643,Z3602⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),(R u57 Z2067 57),Z2797,Z3873⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4032,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u60 (R u28 Z1410 28) 60),Z2332,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u74 Z574 74),Z4163,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1566,Z2479,Z3246⟩,⟨Z803,Z1851,Z2676,Z3707⟩,⟨(R Z1073 u69 69),(R u74 Z2156 74),Z2841,(R u3 Z3901 3)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4057,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1500,Z2367,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨(R Z651 u69 69),Z1598,(R u121 Z2532 121),Z3299⟩,⟨(R u84 Z891 84),(R u101 Z1892 101),(R u101 Z2738 101),Z3762⟩,⟨(R Z1128 u88 88),Z2223,Z2888,Z3942⟩⟩,⟨⟨⟨(R u74 Z477 74),Z4105,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1516,Z2388,(R u121 Z3144 121)⟩,⟨(R u74 Z695 74),(R (R Z1654 u88 88) u92 92),Z2590,Z3341⟩,⟨Z915,Z2028,Z2770,Z3828⟩,⟨(R u121 Z1271 121),(R u60 Z2240 60),(R u57 Z2924 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4013,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1387,(R u101 Z2304 101),(R u121 Z2944 121)⟩,⟨⟨Z526,Z4146,Z526,Z526⟩,Z1541,Z2462,Z3206⟩,⟨Z788,(R Z1763 u97 97),Z2647,Z3620⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),(R u121 Z2100 121),Z2803,Z3877⟩⟩,⟨⟨⟨Z287,Z4038,Z287,Z287⟩,Z1469,Z2341,(R u57 Z3012 57)⟩,⟨Z581,Z1583,Z2485,Z3255⟩,⟨(R u65 Z840 65),Z1856,(R u84 Z2683 84),Z3713⟩,⟨Z1087,Z2170,Z2850,(R u3 Z3909 3)⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z4061,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1504,Z2371,(R u57 Z3111 57)⟩,⟨(R Z675 u10 10),Z1605,(R Z2562 u58 58),Z3306⟩,⟨Z897,(R u37 Z1907 37),(R u101 Z2746 101),Z3778⟩,⟨(R u71 Z1172 71),Z2227,Z2902,Z3948⟩⟩,⟨⟨⟨(R u74 Z481 74),Z4109,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1520,Z2411,(R (R Z3179 u58 58) u64 64)⟩,⟨Z702,(R (R Z1658 u88 88) u92 92),Z2594,Z3525⟩,⟨(R u84 Z948 84),Z2051,Z2781,Z3833⟩,⟨(R u121 Z1279 121),Z2250,(R u57 Z2928 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4018,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1391 u92 92),(R u101 Z2313 101),(R u121 Z2979 121)⟩,⟨⟨Z535,Z4152,Z535,Z535⟩,Z1545,Z2468,Z3210⟩,⟨Z795,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u60 Z2652 60),Z3656⟩,⟨Z1051,(R Z2112 u97 97),Z2808,Z3881⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4044,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1476,Z2346,(R u121 Z3037 121)⟩,⟨Z599,Z1588,(R u57 Z2490 57),Z3260⟩,⟨(R u65 Z849 65),Z1865,(R u84 Z2692 84),Z3719⟩,⟨Z1119,(R (R Z2195 u11 11) u35 35),(R Z2857 u103 103),(R u3 Z3925 3)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4070,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1508,Z2375,(R u57 Z3123 57)⟩,⟨(R u74 Z684 74),(R u28 Z1611 28),Z2568,(R Z3315 u124 124)⟩,⟨(R u84 Z903 84),(R u101 Z1934 101),Z2755,Z3784⟩,⟨Z1197,(R u60 Z2231 60),(R Z2909 u88 88),Z3954⟩⟩,⟨⟨⟨(R u74 Z485 74),Z4132,(R u74 Z485 74),(R u74 Z485 74)⟩,Z1529,Z2418,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u71 Z740 71),(R (R Z1734 u2 2) u33 33),(R (R Z2619 u19 19) u35 35),Z3568⟩,⟨Z958,Z2055,Z2788,Z3858⟩,⟨(R u28 Z1299 28),Z2256,(R u121 Z2932 121),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4001,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1341,Z2267,(R u121 Z2937 121)⟩,⟨⟨(R u74 Z490 74),Z4138,(R u74 Z490 74),(R u74 Z490 74)⟩,Z1534,(R Z2432 u103 103),Z3198⟩,⟨(R u71 Z749 71),Z1753,Z2639,Z3583⟩,⟨(R u84 Z1006 84),(R Z2060 u103 103),Z2794,Z3863⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4028,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u60 (R u28 Z1404 28) 60),Z2325,Z2999⟩,⟨⟨Z546,Z4158,Z546,Z546⟩,Z1553,Z2475,(R Z3234 u64 64)⟩,⟨Z800,(R Z1844 u4 4),(R u60 Z2661 60),Z3666⟩,⟨Z1064,(R (R Z2142 u10 10) u58 58),Z2836,Z3886⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4050,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1497,Z2361,(R u60 (R u28 Z3061 28) 60)⟩,⟨Z644,Z1594,(R u121 Z2523 121),Z3293⟩,⟨Z864,Z1870,(R u101 Z2732 101),Z3758⟩,⟨(R Z1124 u88 88),Z2220,(R Z2885 u64 64),(R u3 Z3937 3)⟩⟩,⟨⟨⟨(R u74 Z472 74),Z4075,(R u74 Z472 74),(R u74 Z472 74)⟩,Z1513,Z2380,(R u121 Z3138 121)⟩,⟨(R u74 Z691 74),Z1636,Z2587,Z3335⟩,⟨Z908,(R u101 Z1940 101),Z2767,Z3805⟩,⟨(R u121 Z1265 121),(R u60 Z2237 60),(R u57 Z2921 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4009,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1384,(R Z2275 u124 124),(R u121 Z2941 121)⟩,⟨⟨Z522,Z4142,Z522,Z522⟩,Z1538,(R Z2456 u64 64),Z3203⟩,⟨Z771,Z1758,Z2644,Z3613⟩,⟨(R (R u84 Z1019 84) u88 88),(R u57 Z2070 57),Z2799,Z3874⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4033,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u60 (R u28 Z1413 28) 60),Z2335,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u74 Z576 74),Z4164,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1580,Z2482,Z3247⟩,⟨Z804,Z1852,(R u84 Z2677 84),Z3708⟩,⟨(R Z1074 u69 69),(R u74 Z2158 74),Z2843,(R u3 Z3903 3)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4058,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1501,Z2368,Z3105⟩,⟨Z652,Z1600,(R Z2537 u97 97),Z3300⟩,⟨(R u84 Z892 84),(R u101 Z1901 101),(R u101 Z2740 101),Z3763⟩,⟨(R u71 Z1167 71),Z2224,Z2896,Z3943⟩⟩,⟨⟨⟨(R u74 Z478 74),Z4106,(R u74 Z478 74),(R u74 Z478 74)⟩,Z1517,(R (R Z2404 u15 15) u39 39),(R u121 Z3149 121)⟩,⟨(R u74 Z696 74),(R Z1655 u92 92),Z2591,Z3437⟩,⟨(R u84 Z944 84),(R (R Z2033 u8 8) u39 39),Z2771,Z3829⟩,⟨(R u121 Z1274 121),Z2241,(R u57 Z2925 57),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4015,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1388 u92 92),(R u101 Z2307 101),(R u121 Z2945 121)⟩,⟨⟨Z529,Z4147,Z529,Z529⟩,Z1542,Z2463,Z3207⟩,⟨Z790,Z1799,Z2648,Z3635⟩,⟨Z1023,(R u121 Z2102 121),Z2804,Z3878⟩⟩,⟨⟨⟨Z289,Z4041,Z289,Z289⟩,Z1470,Z2342,(R u57 Z3013 57)⟩,⟨(R u74 Z583 74),Z1584,Z2486,Z3257⟩,⟨(R u65 Z843 65),Z1857,Z2685,Z3715⟩,⟨Z1091,(R Z2191 u35 35),(R Z2853 u103 103),(R u3 Z3915 3)⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),Z4063,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1505,Z2372,(R u57 Z3112 57)⟩,⟨(R Z678 u10 10),Z1606,(R Z2563 u58 58),Z3310⟩,⟨Z899,(R u37 Z1910 37),Z2748,Z3780⟩,⟨(R u71 Z1174 71),Z2228,Z2906,Z3951⟩⟩,⟨⟨⟨(R u74 Z482 74),Z4110,(R u74 Z482 74),(R u74 Z482 74)⟩,Z1521,Z2412,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u71 Z733 71),Z1712,(R Z2615 u35 35),Z3563⟩,⟨(R u84 Z950 84),Z2052,Z2783,Z3837⟩,⟨(R u121 Z1280 121),Z2251,(R (R u57 Z2929 57) u58 58),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u84 Z179 84),Z4019,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1392 u92 92),(R u101 Z2316 101),(R u121 Z2980 121)⟩,⟨⟨Z538,Z4153,Z538,Z538⟩,Z1546,Z2470,Z3211⟩,⟨Z796,Z1818,Z2653,Z3658⟩,⟨Z1054,Z2117,Z2811,Z3882⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4045,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1487,Z2348,(R u121 Z3038 121)⟩,⟨Z609,Z1589,(R u57 Z2493 57),Z3261⟩,⟨(R u65 Z851 65),Z1866,(R Z2694 u124 124),Z3722⟩,⟨Z1120,Z2214,(R Z2858 u103 103),(R u3 Z3927 3)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z4071,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1509,Z2376,(R u57 Z3124 57)⟩,⟨(R u74 Z685 74),(R u28 Z1617 28),Z2570,Z3318⟩,⟨(R u84 Z904 84),(R u101 Z1936 101),Z2757,Z3786⟩,⟨Z1235,(R u60 Z2233 60),(R Z2910 u88 88),Z3955⟩⟩,⟨⟨⟨(R u74 Z486 74),Z4133,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1530,Z2420,Z3188⟩,⟨(R u71 Z742 71),Z1749,Z2627,Z3569⟩,⟨Z961,Z2056,Z2790,Z3859⟩,⟨(R (R Z1313 u10 10) u58 58),Z2258,(R u121 Z2933 121),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1367 u11 11) u19 19),(R Z2270 u124 124),(R u121 Z2938 121)⟩,⟨⟨(R u74 Z491 74),Z4139,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1535,(R Z2434 u103 103),Z3199⟩,⟨(R u71 Z751 71),Z1754,Z2641,Z3589⟩,⟨(R u84 Z1012 84),(R Z2061 u103 103),Z2795,Z3864⟩⟩,⟨⟨⟨Z185,Z4029,Z185,Z185⟩,(R u28 Z1406 28),Z2329,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R (R (R Z568 u4 4) u10 10) u11 11),Z4160,(R (R (R Z568 u4 4) u10 10) u11 11),(R (R (R Z568 u4 4) u10 10) u11 11)⟩,Z1557,Z2476,(R Z3235 u64 64)⟩,⟨Z801,Z1845,(R u60 Z2664 60),Z3689⟩,⟨(R Z1070 u69 69),(R (R Z2143 u10 10) u58 58),Z2837,(R u3 Z3895 3)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4053,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1498,Z2365,(R u60 (R u28 Z3062 28) 60)⟩,⟨(R Z646 u69 69),Z1595,(R u121 Z2525 121),Z3294⟩,⟨Z882,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2734 101),Z3759⟩,⟨(R Z1125 u88 88),Z2221,Z2886,Z3939⟩⟩,⟨⟨⟨(R u74 Z473 74),Z4077,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1514,Z2381,(R u121 Z3142 121)⟩,⟨Z693,Z1642,Z2588,Z3337⟩,⟨Z909,(R u101 Z1941 101),Z2768,Z3826⟩,⟨(R u121 Z1268 121),Z2238,(R u57 Z2922 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4011,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1385,(R u37 Z2278 37),(R u121 Z2942 121)⟩,⟨⟨Z523,Z4143,Z523,Z523⟩,Z1539,(R Z2458 u64 64),Z3204⟩,⟨Z774,(R Z1760 u97 97),Z2645,Z3618⟩,⟨(R (R u84 Z1020 84) u92 92),(R u121 Z2093 121),Z2800,Z3875⟩⟩,⟨⟨⟨Z284,Z4034,Z284,Z284⟩,(R u28 (R Z1415 u20 20) 28),Z2336,(R u57 Z3010 57)⟩,⟨⟨Z577,Z4167,Z577,Z577⟩,Z1581,Z2483,Z3252⟩,⟨Z805,Z1853,Z2679,Z3710⟩,⟨(R Z1075 u69 69),(R u74 Z2161 74),Z2845,(R u3 Z3905 3)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4059,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1502,Z2369,(R u57 Z3106 57)⟩,⟨Z656,Z1603,Z2541,Z3304⟩,⟨(R u84 Z894 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2742 101),Z3775⟩,⟨(R u71 Z1169 71),Z2225,Z2897,Z3944⟩⟩,⟨⟨⟨(R u74 Z479 74),Z4107,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1518,(R (R Z2406 u15 15) u39 39),(R u121 Z3150 121)⟩,⟨(R u74 Z697 74),(R Z1656 u88 88),Z2592,Z3458⟩,⟨(R u84 Z945 84),(R (R Z2034 u8 8) u39 39),Z2772,Z3830⟩,⟨(R u121 Z1276 121),(R u60 Z2242 60),(R u57 Z2926 57),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4016,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R Z1389 u92 92),(R u101 Z2310 101),(R u121 Z2977 121)⟩,⟨⟨Z531,Z4148,Z531,Z531⟩,Z1543,Z2464,Z3208⟩,⟨Z791,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u60 Z2649 60),Z3652⟩,⟨Z1032,(R u121 Z2106 121),Z2806,Z3879⟩⟩,⟨⟨⟨Z290,Z4042,Z290,Z290⟩,Z1471,Z2343,(R u57 Z3014 57)⟩,⟨(R u74 Z587 74),Z1585,Z2487,Z3258⟩,⟨(R u65 Z845 65),Z1859,(R u84 Z2686 84),Z3716⟩,⟨Z1094,(R Z2193 u11 11),(R Z2855 u103 103),(R u3 Z3921 3)⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),Z4064,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1506,Z2373,(R u57 Z3116 57)⟩,⟨Z680,(R u28 Z1607 28),(R Z2565 u58 58),(R Z3311 u124 124)⟩,⟨(R u84 Z901 84),(R u101 Z1932 101),Z2753,Z3782⟩,⟨(R u71 Z1175 71),(R u60 Z2229 60),(R Z2907 u88 88),Z3952⟩⟩,⟨⟨⟨(R u74 Z483 74),Z4112,(R u74 Z483 74),(R u74 Z483 74)⟩,Z1527,Z2414,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u71 Z736 71),Z1726,(R Z2616 u19 19),Z3564⟩,⟨(R u84 Z952 84),Z2053,Z2784,Z3840⟩,⟨Z1282,Z2253,(R u121 Z2930 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u84 Z181 84),Z4022,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1393,(R u101 Z2317 101),(R u121 Z2981 121)⟩,⟨⟨(R Z540 u67 67),Z4154,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1547,Z2472,Z3231⟩,⟨Z797,(R Z1839 u35 35),(R u60 Z2655 60),Z3661⟩,⟨Z1056,(R Z2138 u58 58),Z2817,Z3883⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4046,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1494,Z2356,(R u121 Z3039 121)⟩,⟨Z628,Z1590,(R u57 Z2499 57),Z3262⟩,⟨(R u65 Z853 65),Z1867,(R u37 Z2716 37),Z3733⟩,⟨Z1121,Z2217,Z2859,(R u3 Z3929 3)⟩⟩,⟨⟨⟨(R u74 Z467 74),Z4072,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1510,Z2377,(R u121 Z3132 121)⟩,⟨Z687,(R u28 Z1618 28),Z2577,Z3324⟩,⟨(R u84 Z905 84),(R u101 Z1937 101),Z2758,Z3787⟩,⟨(R u57 Z1239 57),Z2234,(R Z2911 u88 88),Z3956⟩⟩,⟨⟨⟨(R u74 Z487 74),Z4134,(R u74 Z487 74),(R u74 Z487 74)⟩,Z1531,Z2421,Z3193⟩,⟨(R u71 Z745 71),Z1750,Z2632,Z3570⟩,⟨(R Z969 u67 67),Z2057,Z2791,Z3860⟩,⟨(R u74 Z1331 74),Z2260,(R u121 Z2934 121),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4005,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1378,(R Z2272 u124 124),(R u121 Z2939 121)⟩,⟨⟨(R u74 Z492 74),Z4140,(R u74 Z492 74),(R u74 Z492 74)⟩,Z1536,Z2435,Z3200⟩,⟨Z754,Z1755,Z2642,Z3601⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z2064,Z2796,Z3868⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4030,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u60 (R u28 Z1407 28) 60),Z2330,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u74 Z573 74),Z4161,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1560,Z2477,(R Z3236 u64 64)⟩,⟨Z802,Z1849,Z2674,Z3691⟩,⟨(R Z1072 u69 69),(R u74 Z2150 74),Z2839,(R u3 Z3897 3)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4056,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1499,Z2366,(R u60 (R u28 Z3072 28) 60)⟩,⟨(R Z647 u69 69),Z1597,(R u121 Z2529 121),Z3298⟩,⟨(R (R (R Z885 u2 2) u17 17) u20 20),(R u101 Z1891 101),(R u101 Z2736 101),Z3760⟩,⟨(R Z1126 u88 88),Z2222,Z2887,Z3941⟩⟩,⟨⟨⟨(R u74 Z476 74),Z4078,(R u74 Z476 74),(R u74 Z476 74)⟩,Z1515,Z2382,(R u121 Z3143 121)⟩,⟨Z694,(R (R Z1653 u88 88) u92 92),Z2589,Z3339⟩,⟨Z910,Z2011,Z2769,Z3827⟩,⟨(R u121 Z1270 121),(R u60 Z2239 60),(R u57 Z2923 57),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4012,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1386,Z2299,(R u121 Z2943 121)⟩,⟨⟨Z525,Z4145,Z525,Z525⟩,Z1540,(R Z2461 u64 64),Z3205⟩,⟨Z787,(R Z1761 u97 97),Z2646,Z3619⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),(R u121 Z2096 121),Z2802,Z3876⟩⟩,⟨⟨⟨Z285,Z4035,Z285,Z285⟩,Z1447,Z2340,(R u57 Z3011 57)⟩,⟨Z579,Z1582,Z2484,Z3253⟩,⟨Z806,Z1855,(R u84 Z2680 84),Z3712⟩,⟨Z1076,Z2164,Z2847,(R u3 Z3907 3)⟩⟩,⟨⟨⟨(R Z386 u88 88),Z4060,(R Z386 u88 88),(R Z386 u88 88)⟩,Z1503,Z2370,(R u57 Z3110 57)⟩,⟨Z668,Z1604,Z2557,Z3305⟩,⟨Z895,(R u37 Z1906 37),(R u101 Z2745 101),Z3776⟩,⟨(R u71 Z1171 71),(R u60 Z2226 60),Z2899,Z3945⟩⟩,⟨⟨⟨(R u74 Z480 74),Z4108,(R u74 Z480 74),(R u74 Z480 74)⟩,Z1519,Z2409,Z3158⟩,⟨Z698,(R (R Z1657 u88 88) u92 92),Z2593,Z3491⟩,⟨(R u84 Z947 84),Z2049,Z2780,Z3831⟩,⟨(R u121 Z1277 121),(R u60 Z2243 60),(R u57 Z2927 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4017,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R Z1390 u92 92),(R u101 Z2311 101),(R u121 Z2978 121)⟩,⟨⟨Z532,Z4149,Z532,Z532⟩,Z1544,Z2465,Z3209⟩,⟨Z794,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2650,Z3653⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),(R u121 Z2109 121),Z2807,Z3880⟩⟩,⟨⟨⟨Z293,Z4043,Z293,Z293⟩,Z1475,Z2345,(R u121 Z3036 121)⟩,⟨(R Z597 u92 92),Z1586,Z2488,Z3259⟩,⟨(R u65 Z847 65),Z1861,(R u84 Z2689 84),Z3718⟩,⟨Z1095,(R (R Z2194 u11 11) u35 35),(R Z2856 u103 103),(R u3 Z3923 3)⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),Z4067,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1507,Z2374,(R u57 Z3118 57)⟩,⟨Z681,Z1609,(R Z2567 u58 58),(R Z3312 u124 124)⟩,⟨(R u84 Z902 84),(R u101 Z1933 101),Z2754,Z3783⟩,⟨(R Z1177 u88 88),Z2230,(R Z2908 u88 88),Z3953⟩⟩,⟨⟨⟨(R u74 Z484 74),Z4113,(R u74 Z484 74),(R u74 Z484 74)⟩,Z1528,Z2415,(R Z3183 u58 58)⟩,⟨(R u71 Z739 71),Z1729,(R (R Z2618 u19 19) u35 35),Z3566⟩,⟨Z954,Z2054,Z2786,Z3854⟩,⟨Z1288,Z2254,(R u121 Z2931 121),Z3975⟩⟩⟩,⟨⟨⟨⟨Z182,Z4025,Z182,Z182⟩,(R u60 (R u28 Z1398 28) 60),(R u101 Z2320 101),(R u121 Z2982 121)⟩,⟨⟨(R Z541 u67 67),Z4156,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1550,Z2473,(R Z3232 u64 64)⟩,⟨Z798,(R (R Z1842 u4 4) u35 35),(R u60 Z2658 60),Z3663⟩,⟨Z1058,(R (R Z2140 u10 10) u58 58),Z2833,Z3884⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4048,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1495,Z2358,(R u121 Z3040 121)⟩,⟨Z631,Z1591,(R u121 Z2516 121),Z3263⟩,⟨(R u65 Z856 65),Z1868,Z2722,Z3752⟩,⟨Z1122,Z2218,(R Z2880 u64 64),(R u3 Z3931 3)⟩⟩,⟨⟨⟨(R u74 Z469 74),Z4073,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1511,Z2378,(R u121 Z3136 121)⟩,⟨Z688,(R Z1630 u64 64),Z2580,Z3331⟩,⟨(R u84 Z906 84),(R u101 Z1938 101),Z2764,Z3789⟩,⟨(R u57 Z1242 57),(R u60 Z2235 60),(R u57 Z2919 57),Z3958⟩⟩,⟨⟨⟨(R u74 Z488 74),Z4135,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1532,Z2427,Z3195⟩,⟨(R u71 Z746 71),Z1751,Z2636,Z3575⟩,⟨(R u84 Z999 84),(R Z2058 u103 103),Z2792,Z3861⟩,⟨Z1332,Z2262,(R u121 Z2935 121),Z3999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483662 ok2483662)
