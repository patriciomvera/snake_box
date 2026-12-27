import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2305169 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 139100906021037) (lf 9003074085041038983332) (lf 3416479)) (node (lf 10738647176) (lf 125907840344261) (lf 16040911023) (lf 13893058618)) (node (lf 55528894275589) (lf 1728595) (lf 2072701) (lf 138553766936676)) (node (lf 12953460911) (lf 139103322218701) (lf 3227943) (lf 12953460911))) (node (node (lf 647185) (lf 1564735) (lf 15638257893) (lf 15033171975)) (node (lf 6936696433977169445004) (lf 1044949476249747652) (lf 1071986469257216176) (lf 139650862661696)) (node (lf 127555161325704) (lf 1098995421161226388) (lf 9445872513899808129212) (lf 127555161325704)) (node (lf 11363464596172608782356) (lf 105784551419033653416149022) (lf 3375425) (lf 11363464596172608782356))) (node (node (lf 10805715085) (lf 12819325087) (lf 15906726059) (lf 126454307012636)) (node (lf 14966841503) (lf 1679437) (lf 2056403) (lf 138551887888456)) (node (lf 1417261) (lf 794709) (lf 9408965512754617893054) (lf 1417261)) (node (lf 94905178124558541550665754) (lf 141302345474257) (lf 3244383) (lf 94905178124558541550665754))) (node (node (lf 10182981046450943836164) (lf 106115557105825) (lf 15906676909) (lf 102266661453876)) (node (lf 15100813469) (lf 778319) (lf 25233784888) (lf 117661971955796)) (node (lf 7449468971) (lf 68725718605853) (lf 3416479) (lf 7449468971)) (node (lf 33539064438813) (lf 59930430972003) (lf 3482023) (lf 33539064438813)))) (node (node (node (lf 73735) (lf 139101174472885) (lf 13208337187768711561254) (lf 3359103)) (node (lf 32437539397651) (lf 125358017413317) (lf 17248936173) (lf 126456320278586)) (node (lf 1876133) (lf 14430150867) (lf 1711436586065559612) (lf 139654889193596)) (node (lf 1450157) (lf 139103053717661) (lf 3244337) (lf 1450157))) (node (node (lf 9961593105864873607174) (lf 69823350956063) (lf 1908967) (lf 94568469331996)) (node (lf 8117414157133615890572) (lf 647245) (lf 1007715) (lf 14362001475)) (node (lf 1400875) (lf 6376054867) (lf 69827243663455) (lf 1400875)) (node (lf 134153036538020) (lf 140202833862871) (lf 3547567) (lf 134153036538020))) (node (node (lf 14027071633) (lf 17114325167) (lf 68726792478821) (lf 102266124582956)) (node (lf 35736342732817) (lf 14027432133) (lf 16980549845) (lf 14362001487)) (node (lf 130304812884139) (lf 6241869907) (lf 17249067201) (lf 130304812884139)) (node (lf 1126004373065261226) (lf 9445746397716005126304) (lf 3375461) (lf 1126004373065261226))) (node (node (lf 116560313417877) (lf 1153027620231053472) (lf 139104127590605) (lf 13893009460)) (node (lf 12953329809) (lf 1827023) (lf 8389615707) (lf 138552693194836)) (node (lf 11879702699) (lf 68725718556701) (lf 3383707) (lf 11879702699)) (node (lf 68723839311925) (lf 55531981545509) (lf 3252619) (lf 68723839311925)))) (node (node (node (lf 1187977) (lf 103915996946589) (lf 1108013067185963206) (lf 3539327)) (node (lf 102265185861787) (lf 98531217821735768159698950) (lf 15906709681) (lf 12885549120)) (node (lf 15369347237) (lf 5704818709) (lf 141304224653533) (lf 15369347237)) (node (lf 1581233) (lf 9298167940976811344028) (lf 3375413) (lf 1581233))) (node (node (lf 1433759) (lf 106115691405471) (lf 15638241481) (lf 10469531676)) (node (lf 6375596059) (lf 12175328519692063703106) (lf 2023669) (lf 17046683715)) (node (lf 11745468587) (lf 999917328870719638) (lf 1720444884026638398) (lf 11745468587)) (node (lf 16577454231) (lf 140202699579551) (lf 3162443) (lf 16577454231))) (node (node (lf 3422724115) (lf 35738356162593) (lf 13429720636300764741676) (lf 13892943916)) (node (lf 10805829789) (lf 15906480325) (lf 16443416757) (lf 15301640271)) (node (lf 130304812884109) (lf 14832853147) (lf 17248821441) (lf 130304812884109)) (node (lf 1548349) (lf 6913040483) (lf 3539301) (lf 1548349))) (node (node (lf 14429708439) (lf 680003) (lf 1957999) (lf 125356405981236)) (node (lf 8265006124671624773776) (lf 123709085556937) (lf 16980599019) (lf 126458199326806)) (node (lf 16040452267) (lf 139103322218715) (lf 3244303) (lf 16040452267)) (node (lf 33538661785629) (lf 13134550210374361710628) (lf 3449251) (lf 33538661785629)))) (node (node (node (lf 95118293082253) (lf 7084401006900703232156) (lf 7047274597) (lf 13422362631)) (node (lf 18143888236565) (lf 126458200178887) (lf 17248886993) (lf 123158187999296)) (node (lf 15637815461) (lf 121510330671253) (lf 139104127525053) (lf 15637815461)) (node (lf 3557187603) (lf 1826911) (lf 3522869) (lf 3557187603))) (node (node (lf 1187857) (lf 17114341567) (lf 7315742819) (lf 116558702215196)) (node (lf 14966595743) (lf 1794255) (lf 2056439) (lf 117661166649416)) (node (lf 12550791339) (lf 5839167561) (lf 9445881521099734106302) (lf 12550791339)) (node (lf 2015382) (lf 1843297) (lf 3342667) (lf 2015382))) (node (node (lf 46732801122323) (lf 11806208974138999439392) (lf 139104127639781) (lf 125355869110316)) (node (lf 15100813471) (lf 15906480269) (lf 16577781975) (lf 16912449615)) (node (lf 8707709976289488437388) (lf 9224371956933029675162) (lf 3252619) (lf 8707709976289488437388)) (node (lf 68723839311931) (lf 15772475619) (lf 3244397) (lf 68723839311931))) (node (node (lf 10805747849) (lf 55530236715013) (lf 16040943847) (lf 105565599039546)) (node (lf 15167996068) (lf 123709085524113) (lf 17114816731) (lf 126458870415456)) (node (lf 35737416622125) (lf 139103053766813) (lf 3178785) (lf 35737416622125)) (node (lf 106115557187757) (lf 9003074085041039229124) (lf 3187075) (lf 106115557187757))))) (node (node (node (node (lf 2483200005) (lf 139100906021021) (lf 1892455) (lf 3441021)) (node (lf 10738630792) (lf 125908377215173) (lf 17114718383) (lf 116560715481146)) (node (lf 1315106069726666756) (lf 5839167571) (lf 68727732019293) (lf 139653278580836)) (node (lf 1450159) (lf 139103322218653) (lf 3326247) (lf 1450159))) (node (node (lf 385055) (lf 35738356244511) (lf 128108608659657) (lf 15435874311)) (node (lf 8117288054694580748428) (lf 1044945627757707400) (lf 1153052362329948336) (lf 13422362691)) (node (lf 15570600072) (lf 9003002017000365523092) (lf 9335178535360133824700) (lf 15570600072)) (node (lf 11363464594523139899412) (lf 123710025195735) (lf 3408193) (lf 11363464594523139899412))) (node (node (lf 11879456905) (lf 17114325179) (lf 16040943787) (lf 138548935098396)) (node (lf 1318945) (lf 6241755205) (lf 1859795) (lf 139651399532616)) (node (lf 33538393350181) (lf 696393) (lf 17249067261) (lf 33538393350181)) (node (lf 105016045559979) (lf 1153045214564942032) (lf 3318163) (lf 105016045559979))) (node (node (lf 12147990677) (lf 869299194305052832) (lf 16980484301) (lf 105565196386356)) (node (lf 106113677893777) (lf 909391) (lf 2056315) (lf 123159530176596)) (node (lf 4228243495) (lf 68725987057749) (lf 3449251) (lf 4228243495)) (node (lf 68723570860061) (lf 57731139264549) (lf 3359091) (lf 68723570860061)))) (node (node (node (lf 319495) (lf 106115557073053) (lf 9076870068535266394310) (lf 3383707)) (node (lf 102815008792731) (lf 125358554316997) (lf 16040960209) (lf 138550948364346)) (node (lf 15369347237) (lf 14698586323) (lf 14020088513050138345532) (lf 15369347237)) (node (lf 12953460909) (lf 139103053652125) (lf 3260721) (lf 12953460909))) (node (node (lf 1302673) (lf 69823216705583) (lf 15638257865) (lf 98966515908636)) (node (lf 2214846491) (lf 745551) (lf 1007667) (lf 15033172035)) (node (lf 32438747504683) (lf 122609976533143) (lf 1720444884832075870) (lf 32438747504683)) (node (lf 134153036538004) (lf 123710025162911) (lf 3178821) (lf 134153036538004))) (node (node (lf 14027202705) (lf 17114325151) (lf 68726792478765) (lf 105564659515436)) (node (lf 53330676293661) (lf 14832771277) (lf 16980549813) (lf 14362992726)) (node (lf 130304812916909) (lf 14967087323) (lf 17249050849) (lf 130304812916909)) (node (lf 1126004373065261210) (lf 1153045214564843680) (lf 3391845) (lf 1126004373065261210))) (node (node (lf 1302679) (lf 1153027620096835744) (lf 139104127590573) (lf 116560312827956)) (node (lf 15100813457) (lf 1958095) (lf 8389615675) (lf 139652204838996)) (node (lf 12819243183) (lf 68725718491165) (lf 3211529) (lf 12819243183)) (node (lf 35738221912093) (lf 59930430971941) (lf 3375481) (lf 35738221912093)))) (node (node (node (lf 13490069641) (lf 139100905971885) (lf 1108016365787996358) (lf 10469212167)) (node (lf 119857371906203) (lf 127008023060679) (lf 17248919761) (lf 13893107776)) (node (lf 15369412773) (lf 12544200348022960848916) (lf 141304224653501) (lf 15369412773)) (node (lf 1450129) (lf 9298167940976811278492) (lf 3391797) (lf 1450129))) (node (node (lf 1695903) (lf 140200686117051) (lf 1908937) (lf 109961632350236)) (node (lf 10805829787) (lf 1695949) (lf 2056437) (lf 13422420040)) (node (lf 102816082665643) (lf 1108007568553951382) (lf 141304358985967) (lf 102816082665643)) (node (lf 1556630) (lf 8265145767599913156766) (lf 3195211) (lf 1556630))) (node (node (lf 5570207763) (lf 11806208975238779568176) (lf 15906726117) (lf 116559775957036)) (node (lf 106113677910173) (lf 13758931085) (lf 17114783975) (lf 15302516836)) (node (lf 6936768500368374268044) (lf 14967070931) (lf 3162371) (lf 6936768500368374268044)) (node (lf 35738222026805) (lf 15504023779) (lf 3359079) (lf 35738222026805))) (node (node (lf 10805764245) (lf 1613893) (lf 69826438291503) (lf 126455917625396)) (node (lf 1400997) (lf 15101206733) (lf 16980599003) (lf 138552827412566)) (node (lf 16040583343) (lf 123709890977949) (lf 3293455) (lf 16040583343)) (node (lf 68723570810925) (lf 13134568224772871192612) (lf 3473785) (lf 68723570810925)))) (node (node (node (lf 112711552966797) (lf 9298023808194401697948) (lf 57731273498697) (lf 1695751)) (node (lf 51129505521685) (lf 1646665) (lf 17248886961) (lf 125357211287616)) (node (lf 15637717129) (lf 1098999269653364932) (lf 9445872513900345131228) (lf 15637717129)) (node (lf 1482805) (lf 69825498701911) (lf 3359035) (lf 1482805))) (node (node (lf 3288473609) (lf 140200686117039) (lf 7449960491) (lf 117658213859356)) (node (lf 10671579287) (lf 1925327) (lf 2023651) (lf 123158724870216)) (node (lf 15772016811) (lf 712789) (lf 9445881521099733975230) (lf 15772016811)) (node (lf 16510337174) (lf 123710025212113) (lf 3244369) (lf 16510337174))) (node (node (lf 29139004465157) (lf 106115691421873) (lf 139104127639725) (lf 126455380754476)) (node (lf 123708011454623) (lf 1695823) (lf 2023655) (lf 16913129596)) (node (lf 3288719403) (lf 1810525) (lf 3285391) (lf 3288719403)) (node (lf 33539064504365) (lf 1892579) (lf 3211631) (lf 33539064504365))) (node (node (lf 87970997764232) (lf 55530505150469) (lf 17114718443) (lf 12482797626)) (node (lf 1351717) (lf 14027399313) (lf 17114816699) (lf 138553498501216)) (node (lf 35737416605713) (lf 123709890928845) (lf 3277089) (lf 35737416605713)) (node (lf 139101174472891) (lf 9003074085041039229092) (lf 3219847) (lf 139101174472891))))) (node (node (node (node (lf 4630683653) (lf 106115557138605) (lf 13208364209916567371846) (lf 3473789)) (node (lf 1269787) (lf 125908377247941) (lf 9372022478413690945710) (lf 117660227125306)) (node (lf 1417381) (lf 6107619411) (lf 1711436586065690716) (lf 138553901154406)) (node (lf 12953460909) (lf 139103053717709) (lf 3195179) (lf 12953460909))) (node (node (lf 647199) (lf 69823350956091) (lf 15638257893) (lf 16912449543)) (node (lf 8117414157133615939732) (lf 1044949476249747592) (lf 1153052362061512880) (lf 1695811)) (node (lf 15570698376) (lf 1098999269653250196) (lf 9445872510601273245884) (lf 15570698376)) (node (lf 11363464596172608667668) (lf 140202833862875) (lf 3440961) (lf 11363464596172608667668))) (node (node (lf 14026940553) (lf 140200551866543) (lf 9224444023324234498218) (lf 139648446742556)) (node (lf 35736342749213) (lf 7315497029) (lf 1126035163149254866) (lf 14227767375)) (node (lf 59927477755949) (lf 794697) (lf 141304359002337) (lf 59927477755949)) (node (lf 138001394393259) (lf 1013431976714698912) (lf 3342687) (lf 138001394393259))) (node (node (lf 14295474325) (lf 1153027620231151792) (lf 16980484269) (lf 109963242962996)) (node (lf 123705863938193) (lf 1712335) (lf 8523849851) (lf 125358553464916)) (node (lf 7449468967) (lf 68725987057741) (lf 3482023) (lf 7449468967)) (node (lf 35738221977645) (lf 59930162520133) (lf 3391859) (lf 35738221977645)))) (node (node (node (lf 581639) (lf 139101174472877) (lf 1108016365787996386) (lf 3408255)) (node (lf 120409073885339) (lf 1630279) (lf 16040960177) (lf 139650460008506)) (node (lf 15369412773) (lf 14698602707) (lf 1711436585126035516) (lf 15369412773)) (node (lf 11879686289) (lf 9298167940976811344076) (lf 3309873) (lf 11879686289))) (node (node (lf 1433745) (lf 12953575611) (lf 15638241481) (lf 102265050841116)) (node (lf 4228128799) (lf 876623) (lf 811059) (lf 15435874371)) (node (lf 58827831877675) (lf 135804116066455) (lf 1720444884832075838) (lf 58827831877675)) (node (lf 134152566636692) (lf 140202833862815) (lf 3211591) (lf 134152566636692))) (node (node (lf 7674638256168252833928) (lf 9371810785588751483038) (lf 68726792429645) (lf 109962706092076)) (node (lf 53330676293649) (lf 15906513101) (lf 16443547861) (lf 15033172047)) (node (lf 130304812884133) (lf 14832853203) (lf 17249050817) (lf 130304812884133)) (node (lf 1126003273486385306) (lf 1153045214430625952) (lf 3424613) (lf 1126003273486385306))) (node (node (lf 14429708439) (lf 565315) (lf 139104127393965) (lf 117659824472116)) (node (lf 15101075617) (lf 1712209) (lf 8523833403) (lf 123159664394326)) (node (lf 16040468655) (lf 105180088500219139439820828) (lf 3162383) (lf 16040468655)) (node (lf 68723839311917) (lf 13134568226422340206660) (lf 3408249) (lf 68723839311917)))) (node (node (node (lf 13490069641) (lf 139100905971869) (lf 1108016365720846534) (lf 11543085063)) (node (lf 119859250970779) (lf 117661570236615) (lf 17248919729) (lf 116561118134336)) (node (lf 161631296610310) (lf 121510330785989) (lf 141304224522429) (lf 161631296610310)) (node (lf 12953460881) (lf 9298154428528259072156) (lf 3424565) (lf 12953460881))) (node (node (lf 1695919) (lf 12953575599) (lf 1925227) (lf 10469629980)) (node (lf 10805829783) (lf 1794253) (lf 2007267) (lf 13893173320)) (node (lf 12550774955) (lf 1108003719927611542) (lf 141304358756543) (lf 12550774955)) (node (lf 2015422) (lf 9371954918371161129118) (lf 3244363) (lf 2015422))) (node (node (lf 1220629) (lf 11806208975238779568160) (lf 16980484331) (lf 117659287601196)) (node (lf 123705863954589) (lf 15906611405) (lf 17114783959) (lf 15435874383)) (node (lf 8707709976289488486564) (lf 16846151899) (lf 3195139) (lf 8707709976289488486564)) (node (lf 35738222026797) (lf 15772459235) (lf 3424615) (lf 35738222026797))) (node (node (lf 10134659209) (lf 55530505183301) (lf 13503516619794991923246) (lf 138550545711156)) (node (lf 1859749) (lf 123709085556881) (lf 16980598971) (lf 139652339056726)) (node (lf 1071961176731410602) (lf 139103053766869) (lf 3326223) (lf 1071961176731410602)) (node (lf 68723570810909) (lf 134706081079493) (lf 3506553) (lf 68723570810909)))) (node (node (node (lf 112160656195725) (lf 9298010295745849426076) (lf 7047274569) (lf 14227767303)) (node (lf 121506572181645) (lf 5436416069) (lf 1153052362330144976) (lf 126456722931776)) (node (lf 11812503688) (lf 990909030104334484) (lf 9445872513900345131196) (lf 11812503688)) (node (lf 29140480991253) (lf 69825364451415) (lf 3522875) (lf 29140480991253))) (node (node (lf 3288604689) (lf 140200686117023) (lf 16040960235) (lf 123155772080156)) (node (lf 14966579355) (lf 1925339) (lf 2023635) (lf 125357748158536)) (node (lf 15772115115) (lf 794711) (lf 9445881521099197104318) (lf 15772115115)) (node (lf 4362543157) (lf 123710025212065) (lf 3424597) (lf 4362543157))) (node (node (lf 46732801187861) (lf 106115691421857) (lf 16980484325) (lf 138550008840236)) (node (lf 10805813393) (lf 663631) (lf 2023639) (lf 17046683727)) (node (lf 3288719399) (lf 68725987057755) (lf 3293443) (lf 3288719399)) (node (lf 33539064504349) (lf 1925347) (lf 3285391) (lf 33539064504349))) (node (node (lf 10738647188) (lf 97926090784102505085681668) (lf 16040943791) (lf 109963645616186)) (node (lf 29140078338053) (lf 15101206673) (lf 16846250171) (lf 139653010145376)) (node (lf 1369121227842879504) (lf 139103322218709) (lf 3178789) (lf 1369121227842879504)) (node (lf 139100906021045) (lf 8707908163813707907236) (lf 3375485) (lf 139100906021045))))) (node (node (node (node (lf 4630814725) (lf 106115557138589) (lf 13208364209916567371814) (lf 3539325)) (node (lf 32437673631771) (lf 116561924391109) (lf 16040960233) (lf 123157785346106)) (node (lf 1482917) (lf 5839151123) (lf 1711436586065690684) (lf 139653412798566)) (node (lf 11879686289) (lf 121510330736797) (lf 3309867) (lf 11879686289))) (node (node (lf 647215) (lf 69823350956079) (lf 15638257865) (lf 17046683655)) (node (lf 8117414155484147122316) (lf 1044949476249731208) (lf 1153051262549885104) (lf 14227767363)) (node (lf 127555161325704) (lf 1761367) (lf 2089087) (lf 127555161325704)) (node (lf 103366241058964) (lf 123710025195679) (lf 3522881) (lf 103366241058964))) (node (node (lf 11879587985) (lf 140200551866527) (lf 1941613) (lf 98967589650476)) (node (lf 53330676293663) (lf 7315628109) (lf 16980549861) (lf 14228774996)) (node (lf 130304007577771) (lf 6376104027) (lf 17249067233) (lf 130304007577771)) (node (lf 855787295844155546) (lf 1153045214564941984) (lf 3514795) (lf 855787295844155546))) (node (node (lf 14295670933) (lf 1153027620231151776) (lf 15906480301) (lf 12080242740)) (node (lf 123708011454621) (lf 1695943) (lf 8389615723) (lf 126458065109076)) (node (lf 7449600047) (lf 68725987057693) (lf 3547567) (lf 7449600047)) (node (lf 35738221977629) (lf 59930162520101) (lf 3539315) (lf 35738221977629)))) (node (node (node (lf 1188959098322862084) (lf 139101174472861) (lf 1071984270166999238) (lf 3441023)) (node (lf 120409073901723) (lf 56630687899719) (lf 17248919785) (lf 109964048269376)) (node (lf 12148121765) (lf 1744981) (lf 139105067180221) (lf 12148121765)) (node (lf 12953460881) (lf 8265136760400524181660) (lf 3326257) (lf 12953460881))) (node (node (lf 1695889) (lf 106115691405487) (lf 1908965) (lf 105563585773596)) (node (lf 6375612447) (lf 876635) (lf 1666398938913718322) (lf 16912449603)) (node (lf 1342130966160048171) (lf 1108007568553951430) (lf 1720444884831944766) (lf 1342130966160048171)) (node (lf 1098981675319459988) (lf 140202699612375) (lf 3490121) (lf 1098981675319459988))) (node (node (lf 1812111379) (lf 1581121) (lf 68726792429613) (lf 11543371820)) (node (lf 10625756950164884652048) (lf 14832738501) (lf 16443547829) (lf 15034081376)) (node (lf 130303739076749) (lf 16846135515) (lf 141304224555201) (lf 130303739076749)) (node (lf 1126004372998013082) (lf 1859683) (lf 3457381) (lf 1126004372998013082))) (node (node (lf 1761431) (lf 581699) (lf 9298226494919463764140) (lf 123157382692916)) (node (lf 123708011454609) (lf 12396644407632502292552) (lf 17114833147) (lf 125358687682646)) (node (lf 12819226795) (lf 123709890978005) (lf 3211535) (lf 12819226795)) (node (lf 68723839311901) (lf 13134568226422340206628) (lf 3424633) (lf 68723839311901)))) (node (node (node (lf 1646729) (lf 139100905906333) (lf 1908841) (lf 12482723847)) (node (lf 1286173) (lf 126457663258823) (lf 15906513073) (lf 117660629778496)) (node (lf 11879620745) (lf 121510330785941) (lf 139104664527069) (lf 11879620745)) (node (lf 3959857203) (lf 9298167940976408625308) (lf 3473717) (lf 3959857203))) (node (node (lf 113261375897744) (lf 12953575583) (lf 7449976939) (lf 13892812828)) (node (lf 12819112095) (lf 1925325) (lf 2007251) (lf 116561655005256)) (node (lf 129205167038635) (lf 1108007568553853078) (lf 9445881521099734106334) (lf 129205167038635)) (node (lf 16510337174) (lf 9371950412022486253726) (lf 3260747) (lf 16510337174))) (node (node (lf 29139004465171) (lf 11806208975238511067168) (lf 15906726061) (lf 123156845821996)) (node (lf 12953329823) (lf 14832738445) (lf 2089207) (lf 15436734566)) (node (lf 8707655931444491223180) (lf 14967070875) (lf 3227907) (lf 8707655931444491223180)) (node (lf 35738222026781) (lf 1876195) (lf 3178861) (lf 35738222026781))) (node (node (lf 10805764233) (lf 55531042054213) (lf 13503584176538449985582) (lf 139650057355316)) (node (lf 1859755) (lf 15101206729) (lf 17114816747) (lf 125359358771296)) (node (lf 1450033) (lf 121510733455517) (lf 3178773) (lf 1450033)) (node (lf 68723570745373) (lf 130307497435301) (lf 3539321) (lf 68723570745373)))) (node (node (node (lf 112161730035853) (lf 9298023808193998979228) (lf 7047258185) (lf 14362001415)) (node (lf 121508719730829) (lf 99135754491495030974873608) (lf 1153052362330144944) (lf 138551351017536)) (node (lf 15570698404) (lf 1098999269653364884) (lf 9445872513900345000124) (lf 15570698404)) (node (lf 11363464596172608782372) (lf 69825364418591) (lf 3350935) (lf 11363464596172608782372))) (node (node (lf 9731940489) (lf 12819325103) (lf 16846266603) (lf 125354795368476)) (node (lf 12819095703) (lf 128657491869900) (lf 2056419) (lf 126457259802696)) (node (lf 1053944579064430763) (lf 712777) (lf 9445881518900173848766) (lf 1053944579064430763)) (node (lf 94905178124558541550665770) (lf 141302345490593) (lf 3277149) (lf 94905178124558541550665770))) (node (node (lf 46732801122309) (lf 141300197744817) (lf 15906676941) (lf 139649520484396)) (node (lf 12953329821) (lf 647239) (lf 860217) (lf 17047347326)) (node (lf 7449485359) (lf 68725718605909) (lf 3350935) (lf 7449485359)) (node (lf 68723570860085) (lf 1876069) (lf 3342703) (lf 68723570860085))) (node (node (lf 10067542152) (lf 117111747322053) (lf 17114718439) (lf 12482895930)) (node (lf 55528894341157) (lf 8265082710607389065360) (lf 16846119099) (lf 126459138850916)) (node (lf 11879702701) (lf 123709890928797) (lf 3211559) (lf 11879702701)) (node (lf 103916399599773) (lf 9003056068993060733092) (lf 3391869) (lf 103916399599773))))))
set_option maxRecDepth 524288 in
private def p2305169 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x472292c6df03a207740ed86450cbe1c4c23685248b6f13bc36f87ef09e2130425987a68ab716fc158855b0b6d1cae26384bf07aa1cac28d45638b2a165c2b185650c06173c28584a907dd21861e984251091217e084811e8ea303643a8485d80de06e2211c3d309b20a4c211841090b71b9c19d86f090b314bc3f2850881770fbc2548506812713140e7830b0176024a42bc7ed0a3a0b3c3f74855845a072a429c1f3033d2146074818f04d1213e05c8577808e00da030c00100c2154c2fc85768e8313043a0483d8412147a3b8c4230ee11d0618d84f109e60a1415f432b89c2105c1958633083e107431f864107a61d041a1833f0c7218ec26684d902120fec244840c8e8313841958633083a190420f863f07a620f431e84170c6e213c17982fd06860cfc31c863b09b2103423c8481057e1d0401b83a301b20f1a427c4e1065618cc20e8641083e18fc41e863d082e18dc1a1833f0c7218ec18484d9109e064c0c18037075601b4199484f894a129c23c845f0e820afc1d183c2909b131c22e851a909711ec1fa44c388aa11e424e432b89c220f419543f588aa12721dfc3a3061a0cba195c32b082e0f6c31b801709b6103409281b90902064c0358036865b154407683cc865718f420b86370c82106431f82f7065618ec14c833b05420a0c31c432b8c7a0bdc20c863f082e18dc00b82a705020cac25b84c3061a0afc22988488657105c31e82f7002e0a9c152863707ae0cb425883f5108e0eac19583bf0101211e0378332865b105c31e82f7002e0a9c1408637065a211a1dfc3bf01d61eb4253484782120fec22982bf07460f0c24a8120865b18f417b8017054e0a041528637108e212422e839506960d3c425832d0989212e26e8332909304241fd484786121334141831b0e822116229884387aa0fe241ec4e1068a18cc1a0833d0c7218ec41e841705261364420c3db082120fe23f840c907b190420c879d0c7d1e9e39787a69077005c09248398866129a41bc2f707851e9e13f831a832b06543d3483588c60afa419c2fd079520c60cb81d3033d20be1e883ee905b0a642158294905713942834829832e077c0d188278e8a141a412c5f10c051fb6290851f08aa118c3f6482389da06fa410c4ab0a5d207e2a586e2903b120c0c184a49037037c07086988f7b03b43de45218a4212cc292481989561422403c807006e022c12081ca902f1544134481585060fe2409c4d10e151df6265877c902304d40e4480f87ae0fea406c5b30561202e149880989b21042403c133047e0722402c241006d200e26582150e1520060c8826a848b091412380368fff0ea426a853a839b04d40e6423186120c7a117c22f04611ff61cd852e8ff705fc01b47f98406147a3fbc4d7048606da3fac23f03651fce261831e8fe30bc41e647ef89e21fb627982be8f3b10c43ce47eb870603843bf47e98be61eda3f3c1e503a619223f2c7610bf91f8e11681b68fc304d40aa47df83ca07a432e47dd8312044409347db81c2020238bc71709c11f6623583fa8faf09643c481a48fab11741fd47d383121f4623284a68f9f0b44167851a8f9b13bc28d47cb830604923e4c4330cc9084e26582130e1517ce2e784e10aca17ca3e3c4d10f8b019c39d47c38526136419a47398e7209623e0c4e5089e141a3dfc5a704b1181627585088bc3178430247bd8a9e09aa3ddc185021e049a3dcc4cd05060ffa3dbc3d108320fc23dac4d70a711ece34080368f631cd41f842d982a6055416c801c846308c401b47af846e06ca05bc16b016e00da3d6c183006d1eae11a81b28f3b13343ce47a985ca0b9c1524771899a0a0c3b847a7830200da3d2c4cb0e151e8e21981248b9718042e547a188621e7e08481228f3b0a0c1eb810907fd1e6e0c081248f33041c091479786160c7a3cac2a505460b2414547938a3a1494278872e8f230bdc2a884a68e970a4c15245a78b4e1d2c270478f830a043c08e478d83120644325478b886204823c4c0e50b451e1e1d383588f0b1064270478385ee0a923c0c4c306351dfe17b83cc8b9b17c42e6477d84121c2a3bdc54f07991de621786bc8eef064409247758862044c0914773832212923b8c3d707fd1dbe05e80928edb00a4158856f0bf616ca3b5c37f063d1da61c4851e8ecf0df418f476586120cd22eac5f10ba91d8e033820903551d8630586088bdf17c42f7475f87a61094206475d86120cca3adc3890a45159e2b385988eb30c24197475387fe1d4c1fd475786d214223aac0fb024d1d4e16882868ea303ac01b45e38bc612ba2bac19101ae09a22afc0290abe15d23a7c1f30e9b03fc0cf40db81b603bc01b474b8ace17da3a4c1930e8f004409247458e42180a3a1c19703411d061b7837b057d1cfe2d185ff8c0217fa39ec1070239174e30585d28e77041c0d647398bde17c42d24559800200a42aa85fb0add155e00085590aad1cde1f787358b2e1cce2f085ce8e63159c2d3472f86ea0e1415f472d8472090c10c472b86e20e0415f472980020ac42ab85e90b691c9e1be851a8e4b11bc391c2bd07291c862b185948e3f13ac283471d89ae14da38dc50709c21c662ff86010bd91c5e2f680e58c02164a06ac0e501aa00da38ac42902491c4e1bc838b057d1c46387833d068a1ae2387c6ed067e1aea386c6e1067a1b8a385c1070351) (ReplayFast.packedGroup 6 0xa5e1738298852b0b9c14a429185ce0a5a137c2df04de0a422c7c59f0b1d160e2cf85828053170c01440018b8600022c0c5e90b0116be2fd880c8aab17ec2aa45718c0215c22b9c5c70b5d12be2f384ae8ae3179425740298ae600a22aec571005100062ae80008e1b21f444642d785c60b5a00ac4330029177607685dc8c2b150c425460b883220ba304c1bd106111de21787dc88eb005c3ba4115801604521d0c2e308ed0bbe171847484fb0b841d0400f84da09f2004c009001d0a46006829085bb0b741774541848615022fcc2e9109d0bfe17282fe8803100438643b785d20eda1d9c2e90765121617584848bc708e42a4826888171364149840a8b2b0da42ca45dd8aa21dfa2a0c4d709f615022aac5550001175e094844702a916a630381c10b3b16a42ce459b8c16166a05bc047016d16ce1eb80f88b6312fc2064599895a0fba2c5c01102390ac615885b10bf2175c2284585847e06d22bdc60b0bc506360c687fa8adf07fc3f042d7856211d42d985fb0bb5039e17b83c48163162c2ee857a813f027c07380b10c95007e29f82d7003d0e4609e81c8816302c42a883410cad034e0c7818104ce034c01b40b186b602c41878501111609a4328818f030206de01b814f80d606ca058c6510c9e18541108239045a158c32f8649007213940cb81df0c0a17f4305859b0c12208c0e0852d10de10ec0b080b1005215bc2fd8585025d039e073814f03160e42038c4dd00e206da1e0c34f069614ea1cac4dd03690e46280830f0722222c40b830f0a020e542b18501061e222c1ca87230722004411a82390aa20bf438a826b0a7e12140a884a2829f0f040a781b4878313741c6c33b0d2d053e3c6814f0cf213ac0cb850101ce066c10d82210c5e01740fa835b071a18142fe86070c1616a42cd8599037e21cc09480fb05b10e360a7802d00562204126414f8442039c31781f50a020c3c1ca839106b6090c11f82410d4200dc27285090bfa182c304852d0ea211c400882fd10fe01341e0814f024d039e1c687db0316039a448c06f0661039e073820b0aa209aa3c6c09f0f191f6e3ed838c911f005c04147db86860cec3478697002e01bc3ed487f886620161a1868e8783127c1e084a0871b20140c5880504161404187838d068210042bc806f1036098c04080130ac520161a086988e6b136c0da45f1836a08fc40243fd88c20ff21cfc52b073e0e743b6456d8ada00a22bcc34306821aea2b6c56d0bf215e22cac1f500ba165219bc2e905ca0f2a198c331097a0cda2dec4e50a110e5615982b9072904ce09981c688030d0419d86ec871b0acc15c838c8627109c23f84a48607025c1ca430188f6115c251409f8802027c1ad86a106861a3c0f984e50a12180c2f885bd002e0d6c1a0833b0d321a5c17b806f09ba21fc03f830104e601541894301802e1a4c18083030d2e01bc19987350101027e4478141061e14040cd819106860d0435a86bb111615441358269032203b41168235046e087401b809f05fa14fa447c433002e1dda446c4a5094e0b5421e82be9117037c07683909113136442e4887869a0d2c197487b859e0b2c1504563846e08d401b450b8a16158c0cf440190f6151c44080ed080106ee0dd8036849709241258036910b0be41e5488189ae0cec440488380de0202440c85d0d2d1d2e00b874a8a7f0044026453d8a7e12e429e487f86861a3c21988628e470adc39141bb80d606ea43ec2eb05ca129243dc34110f510060c8823904d10ff620084b507f921ee4128698872f10b41fc4391872e0ad41c848258472135c0da459583421654412850882a7041409a815290f3041409a80f8802b064c00a812490e7065c0ef81a290df1394297486d8032037405445538bf2154c0004863802e0a9a3f7c4b909620ed6231851a866b0cd419b830d07691f161b385088b7316e415847a7887a12923c9c19703a606823a1c389063d1d061bf831c8e6b02e41a583bd076918160ef8604864b13440d6431d863a12dc192450b895612b428585e18ad20fba2e7c1df0e85172613b886c8b270fb42b4c5e10b9d159638b81a08ac304fc07c45258ade00a2191c4ef0dbe1fbc43186eb06461a842b286c309e21cbc29283450df914960768872864712cc27784f109ea1a3436f87ef0ad219dc292832310c61bac39781bd032e16dc02a81a10b2615842d1886f04a916de26084b3063d15a627788630dd612cc3e2432389de1b7c27888630dd61cbc3f784b3018621cc37e88790c8a032c35083230ec619da2b2c4ef10c616dc375432389de1b7c3f788630dd613c439780c310e61bf41918055096613d43468525032e21e432280cb0d42130418d82d10f26083432f85650e821c0a2b2c0ff0aca1cd40d1456584e60b4416487a6864713bc43186eb096613c427a868d0dbe1fbc29281970e5e030c43986fd10f2191406586a109c61304191827305a20b2414287930e06083432f80ff0f4e17242e785690aca166c2cb81a3013207040c8822104d11e9e3db870708521e9a43cc4ef0dbe218c37584f10e5e1304259887780ca0c7a43ac4c109660c6a439c4c109660f34164831a90e302f404a486f897221a22dac5b5056121b61e883ec90d70bcc1e64869844206d2433c43107f5218e277833b10c61bd2432c54b0df9218e25c885c8f4f064425345bf80ee)) (q (ReplayFast.packedGroup 6 0xcfc342806f061217ec3d58081075600443d941b78d02063c0c08563036d0a761b088c482ff07d40d2819f00ae016c25588190aae141c1b0836b117d00ee07f844f10a612ac283400f8aa616ac007400982fe1a0c01d86890832017400481e7037a185c33d867f09c217dc2b381a502020a74110833b072a1a1201dc03b002e10ac0bf8097033601a41f4417f80760bb407d817f0d1215ae215839f802e048a0bfc2ed01fe192407d803b073e05fc343429d837a13842fb873103ce0a74129417f802e1a0408e817f031a1d442d6439f85da03ec01d81bd0f0a17dc39880170196079c0de825902ee0472176c1bd05da1c5c176803b0012079c20c8689082e1c842d285970e6616443b081bd0d02185c33d867f002e15ac2dd87ad0ae61a1c17b88a7054a09cc14983f30d0a111c25384a10a96151c23884810d161a3401b84e5089a1124296822700720e7a2b9c33d0ae516ee00b85ad80d602022b9c8cf0d0915ae00b84190d1215ac0bb87148ad7030c12c40b5810602d403f44c3824a020c03f80b50f590fa63408735024a02dc04142ed80760a6c00481e7037a1a0430b867b033e06940cc805b0aa616ac176841708321a2400b84db0372049403587ac85db0c3c27085ed0b960fc41f782c5001d00ee00481e7037a19f420f803b06860d1434186870e2e067c0d2805509c217b42e585ff07e209cc17643e5863e0c6c02a82730f620692176c31d06b60df440c868a807719f401d840305220bb21f0c0570aad0bb61a18683067e227c34242c189921c9a14fc4d5065d0a760f381bd09c217ac2fb85d30e62159c12a80c5019209bc2ae85570bce2382137c15f02ba101a01dc0fb0cfa1a2401d81770852047a01dc41f037a00ec2fb84e08077079c0de873104a6088439a400983ce06f430b867b095a0f4414e82c10cfa107c27085f70bea1cc42b385730342067c02b805b07d215542d6856b04de0024064803b04b109be14f833f04dd0b061e8868908560f4434483cf05821a1c19e880a85bb005c09342c185ee0b0434583d10d121a042a582dd05da130c15f42ed85821a2c2a5824f012e066c23183810a421f4c10c42dd87a21a24160868b049e025c3e9837109e6152c0cd82190a3e1324341833b05b90a7617682c10d160f44344824f012e066c14e8417083e19f41f086870a961f4c10c874b0d0a0cec46943e1867a0b763a58684853b0b0434581e7037a185c33d84e10bee159c46f85bb05390b0625481e7037a0b0428383e107ca2302160c4ad0c0e180c2b385ef033e0f8c270429d87a21a2414e824f012e066c33e84270d021cbc341833b06821a1434382dd09b20a4c1ec82c1077e0afa397c67d084e0bb426487d1067a1a14184829307b21f0c152872f00ea0c7a3e8c4c905da1a04343854b06fa0f3445a80d9043206343e8429d895a079c0de841f067e0d0c1a2829d0d0a1a0c343830911821a2c264837d063e015445248c1895a13842fb85ed0ace172c2ff819f07ce23023e9c54b0fa5238e08085e70aaa238602b81a091bf12b40d0805700b6155a46ec19f11b712b41f848d981fe05f2205c46504310f6623c83d90815235e0c8811e91ab11e41ec840c8e271a04389480b90161a12469c683099222d2468c0df04d523064608506919f0a4c44f48cd8752151c29b4815899a2052465c433094923260c4849e8897139c2258506918f019418e435d86ba231627485089187142428382c706ba16d2460c4a907d916662cc819e917f11242da48bd80ce0c9219ac1ed04a501c61988335018201c245dc309063522de1ba831e82db129c24e816d09090a3e1478404825f04bc32448b58d0222d422a84630e5e22dc15f40e381c6063c13548b981720eda45bc4f30a3d22d628e852109e21cba459c30909891cbe340872e859f0c7c167828891631f3c14448af87a61042456c11303591f5621787d4915707a40ec86608f5b064c3d648a98732030c1e348a785ee0a9a452c1bd0ac921de1bf887690d70dec43548a386de0e941e3441388260b3c2db48a1860a0c1c394489f89ba01bc3b2489d87521d62111c39b0a55062e0c5820504d502ae11180ab04a91d5e27581e30ead02ae05581c085af057c16b489b88f613dc29b4899884e225e26d889587b610322adc1d903be198a1b6c55b06d920f6265883c91271b6c15f488d8d8e0afa41ac45d1069222e231846c906b1b4c41a488189e213cc414487f832e074c0e048658a862192439c54b0d9902b605680af0a5d213e17182e10a5520b60e9882c872f0894297428185020e5a425c2150a3d20b63c98225105920be3c48252905b1e2412a48298cd20afa40bc20d101b119429047ed8ca220d22c3c6690fd911b634982be825f1a0423640018002161c097446d8a3e148427884f308da0afa403c12b0ab11fee17e854707991fce17e8547094d1f7625a87f28a6b0f3429a83c4830f04d408280f9097606e40da806b047e00dc008818702391f6e0c282628c031804367478d8d6a0d14367478789fe0d623bac6fd0e470cf437a4601867a1b2a2fdc3310666136414845e9899a0f5426245e78332155a2f2c08b0482071a2e3c2430afb13ec0e4408f861613fc047836f0f0d104e25984c10641103e20784bb0825040e2a985570afa16d422681028b8707fc403459f89d620a214cc2e71059) (ReplayFast.packedGroup 6 0x108435a828f0dad126e17282e902ee126c12c80c3079117ce01782e505d20bac2a384a30a7a05dc11082528a930ee4261c4330f190f8621786d286c700bc17282eb0d2610cc0c884a30aa21e320d5c2e705d22244300407983d220aa017c1ab057211944758079005d069e1f085b4805f11843698447005e123c0d38189023e0494087866903d21a4c2a880170f19069e1b186d70312069c08f433185720aec17482b305d613ac27288e70a821b7a0d3c0fb021e051c30586690b9a06f430186931056152436f402f86c61b5c0c482e705ca0ba417584a5098610cc35a802f0a0e180c2e6860b0f1a03ec19f811d066e1b2c03b8330805f00bc0e885f30cd2043c0d3806305b117ce0e882b905760acc0ef81e911ce1f0c34944c389c613942f286de892313743ac43ff802e1ea21c9c17b0ed90a1e03388e8828f10640a341ab8ca20aec15981ab08de042436d865105760acc2378287085e0e4c33484cf024606e403a81ac8727194415d82b308de1b6c1ff869303da10bc1b186d7088e06f4248887d02ee0e4a248c42f092a047a1ffc42f0322130c2a882e705ca17cc08f4287885e0b9c17284bb09220a1c34983ff0aa217ce1fb82a10f190a1e0f68491092a10bc1b186d7088e0a1c2f985ed0bfe20ac26b86de8be70b9c172811f09c20fdc20e82a10d69124621783630dae111c261887d0d2605dc0f6828707271cfc17482eb0bee17b439885ff04a620ac110853d0dbd0a1e25881bd0cd2044c23a81ad00ce23820d5c3630dae01e415c82bb106a0a1c248868107261a4c1b186d7088e00d401981ab0a2609340da451389de150c3d141ab8962137436581ab01f603fc0d486688357182c2e885670c1219a419d81ab0a1f019c36344918726144c28785e50dbe124435a843310fa0e7c08b87a88bcb135c3d14491806a00cc293824d036a137424843ef8ace18221c9c68106c61b5c1e8844705ce0ae415d82e505660bac30b8191082e10cc35a839303a2083c10486370cd2065c07f83ef0ba2159c0d1805d0d8e227c248c33f0d950e4e3de878c850f111c14383930f4a19a21c9c1490d2613d411681c8850f111c0fd81fd0d2619a40a4c0ff083206f40a3c5f30c1501e615c8035057601e423287ed106a04fc0798393088e051c20b84910866052407f860b0b9617b4270878d037a1a4c0fd87bc828f0b9417586170d26111c20c814709c217b42e5860b01fe052633484cb03fa06a20a3c1bd0cd203de26588c080f3111c15d82e905660bac36d8079028e0524328846f01e603dc2f2869303da10bc2a086df1056180c2f7873f037a19a426781ad08ea019c143473f89c21cfc20e87a90d691cfe270841d002e1ad22f2c3ff098710bc0c8887c87ff123c2a886cf0f1a1ee41a086c6828f1b5c0a382bb056611bc0a4c13500f1051e21084c280f31b6c01a82bb0d0204fc07980f7028e05241ff869300f20e4e36b83638852130a03cc46106c619a446b81a70f1e123c03c818a86c71b6c0ef86d30db6111c15c82b3023a047c219848f0d6a0a2413588d101da01e43678393063a0d8c36343ff88c21b4c1ff86d70d02076427584470832141c30185ef09c206f408e811f0cd2005c24781a70f1a01e419b43ff85ce0bac26d8414850f0a1c1ff433583da0cd439f87c0803707fc09a801b0bca1ff205dc5970e421ccc30180ba91fb027c34a48fb89ea13243b447fd831a054a0e6c4e50ff9006e0e6801b00320afc27e85c291f3147416a851e91ef016c2f341cd83fe023427f81cc8afb08cc2be4859832e216247ac4550a4123ce22983fa91e313fc04681ca91df115428e4365889a0d9428648ed817e06d407c816f049921e622f8453112515b62b680ce8b770f6c43c4413882616ea475c46708ae224a3c3c08d0f0d228619184c906ea146a03dc01100f51d9e184876689870b9c175840e883710a4261427584da09d21b1c41b06c5003e136800e84e309c445048e9899a06b2071c4cd01c5172620d85c88ecf13243b3447389ae11ca466c4d511991f5626387d48503117c14047ed88ca1fb21ecc42707b1205e2a6881691cf1a0415f45bb89fa16ea00ec2d3003923961a583b691c312c425d875291bf1d14286427984f204041f848d38dbe0afa43bc4bd096221da467c3d108360fba457c4bb09620fea212c4db0849210e26e81b881c70a0c218884281a7034c0718562884b109445748c5852a1042069c0d304c923060fe870a917f041408f48b58312047a452c573118509d613a82790e5102fe0dc80bf036921660f980ff0345212e29c853701820eca1b1c3630b9215a428642cf859e0c82239c2490369089e11384730a59202e0f687c085170b4414547d1848606d23e2c22d03691f0e11682648f67120c29c42118422069a3d1c2eb05d214da2acc43d090903360668251037e056c2ac4773827203e23a5c1c502b11cbe1cc88588087047c02181228e4f07d40f3869e8cf713943e246378c6e0afa30bc54d0ee517d6265884a8aef02cc2bb45bb89ea13fc44945ab83c207022b9c4e70892141a2a9c4db03710fa603785fa837709cc18e4181831e06042b181ba85db06440dbc0170e2900260048679036e1a1c340833d0d0a0d14037867d002e0e5404080e90ac506de0048679036e0bb41d5c0170f450d862f087c085db03b433e83430d06))) (q (q (ReplayFast.packedGroup 6 0x19ee3a386f68a1f1a1c00d86568857143c34340478f5219ec444842b067a011a215c40109b601940dc806b067a1c4433680170856004c0de8123010600dc07d80c30b0a179c342467b8e7e19a414b87ad08020cf438886d30cda1bc433d8017086206f430186ef0bde1e123d6c66908021a4e3888065002e02d434940dd8fea037239fc73f0f5319a419e86968f4713243a1473f8e7e1e36444829989b602fc0da861b002200dc1ed82988c37136c05f8548808f136c369863b0cda032c0de861b09c21c4420b80170246049407d81770bce1f5c3428055005e011c041473f8e7e13243a8c66908011cfe19e873f0f1a1d4426e86d30cda1bc431d81bd0832032c27085f70e6209640bb83ab0e211e3e00b84308e7f1d4426e82970f1e1e8c00b873f08630a0c21882a28f47137438847a180d600dc08487728f1f1e243a8478d8ea212f43a1878989ba10023a1c0650e851d4636d87508c3717dc398861a8db7005c36d81b88ed310cc3ca475185221cac3884747802e1e8239fc33d0ddd1cde01b82e70e8d0a3e25584a9051d1cae03780708a4701942328522818f17dc2b38793018e20c233dc6f30cf618ea291c4c90712085c2db85228e4f0b1400746df89ea132426245e78bce017a36dc06b0d051b5e082818d02391b4e33681e70c751b3e173811c8d970954129803d02f215b2363c79f0ddd1ad61208036818f000c0e98197044a13b42f585f70b361cc40e0805f018e094a06ec037048206ca068c0d101b91a960358693802e1a0e219868185ce0492287c1b30fea09042874529895214a4203439789da0e5a334c06f1085080627a82008cc30e2c469465188c620a231bc45d10cd18a60f38628853305cc14c461b90d2095230bc0bf05cd180606280c90ab917ce23086f6806700cc0cf41d58fce19840ea86468be322ac26186748bcf1e2441845e587b6041c47645e181fe195a063c04f018d176627b84f9057d17263d5856e812b006404a45c3830204922e0c5e10a0d16c600882e48aef0044040456f81d2035c01b456389f20ebc29b404b80960bfa2b0c4c702221f622adc011006d037606e80368403080428e454985ce1c522a0c389118d144e24e804b093d033612581b48027004c28940c7818e0332289c0dd0105143e00a803685af10dc16b42b3871221b4159441589de151429b440d88fe10a42874299882a0a64206450f8b622332198c4290661130e0cd84c30ab607a433c44c389861a7a090c1050241130e0e9868a89371a540f486e889231a540e9868281a7083c0694469889e209a228c5430a3d069e1c282be81bf0c3c06f81a68873080c0e5442182121f5220dc8bb050b0a1415f43ff899a0e1423487cc87e30bdc1f840bb8176067a1f8c47f084e12721f0c45511150ec62a1884c870f092c29d853907620dde241803686c70c8c3b443518dc60e0c31c43378dfa0e0c322433188fe103a017c02f0be1006e017801a85d700bc2bb4181805e0602069c02f01a501c6017807085d300bc20d42e7805e1eb20c3c02f030d0afe01782be85cb00bc2b140b7805e02da125c02f049509160178244831b00bc0c64195805e065216dc02f10ad0aee017872a857300bc3a840db805e036a159c02f0b8508be017822e806f00bc01b40d5805e0352147c737033d095e38281e90d39025605080a906a20252126c7df0d3e07cc32541ff8e4e190c0f4862e83af080c47d41ab91620c6a0d4c2830639069e3748643070e0ddc44940df87120dd41c2863680bf08940e98254806b037c3ed403391ee0692017c02f00661b1c1a183ff0d6900ce1ff86b5067e0fc4365402f805e00d401982bb05ca0bac1b1824f00be1b6c0d5854b0946075c0de8669031204640d384cb035207f4126813f036a12ec07c41d785ca00bc175854b094605dc20b82b905760acc0d386df09c217dc39881d711ce13d40ff8637051e1474265866903ce095a147c1d104af0964061833683ff0e0c101852083af0ae415d82e505d20acc112825704a6030c0eb83c9070618da0d3c4d70a25017e1b184210cd2017c32881e9037a105c27085f70bda159c2ff803b07c1017e1b184210cd207a40de84170d4a0b9c16d833109860ee427085eb0bee17b42e987310ace17fc2f986df00f20b1c0d381ff0872069402f86c7113e016c1b6828f0d9510e608083e083ff0d6c0f482b905760b9417482b3053a07fa1f8c2e705d212420d3c5ff03d217cc36f8079058e1d841ad849b0ba60ee401786a50c360ae415d82b3034e1e4c0d081a511ce179c07d83f1053a15bc31b43f18b82139435282db0871069e1ad82b905760b9417482b3034e1b1c02e81ff8c6e03841e241a78bfe07a42f986df00f20b1c3b0835b0936172c1dc8141082e00bc15c82bb0566069c157829d068e18dc437822511ce07fc1f880fb0fc10fc602a86a50c36067c25685e70bb211440dd83f0887316d421b828f0a5a14ac114827c834f0c3c16385d30d4a186c17382db113e1b2c14781a706d90cc620b81bd03d213842f685ff06621422210c54906c61b3c217842908661b4c36b86b508421b7c21c8651021e15041a1850e8a8306b426883430d8d10e6227880b0c0617342e488cf0d8e03ec45e4421805e00d415d82e505d20bac2a385410946179408c8189097e1582147c417087210dc22486d3085a) (ReplayFast.packedGroup 6 0xd7e29c851f078223e428e843d057d06de36481b6866b063425142db8a8e14ec29c83ad06ed0aee1ab876e8427133c3a941b78d52187c3b6415d8e5213a41af4103909e139436c40b18a96117426387890f7a10bc15d821905b502b6004874706760d0c33486b880470cec364400d82122232004c24f0532002431c800d100619ac01181e50922006c32940238532002431c8775001a0e0c1dc80230ca6207c23a40238532002431c800d100619ac0de86e50c3a1b1443c8775077203fc3f586b7083e13842f585f70ec21cc42b380ac801b0a640048639049e1ba4006849b03da19ac1088652801b0a6437484e5001218e437288790eea0ee40068653042219ac0de8023036d026e1f5882a804717ac2fb87610e6202c2006c2990dd20024372861d0d8a21e43ba83b90f8217f430387610e6221bc46980af00461b2a004c29910f21dd404d800903a2079c3d2866a8013026c37288d3001a194c1098009082e107c3e982f70d6d0026362861d0cd613842f585f70ba61d84398856704a6095406480c5005205740af852d0a6212ac276852903420024373805510ad003637288d30d4e1874362800d0cd603fc08185f7036f138420c841f0dce1adc00b888b0a91040e398856704a6095401981790c01003604d84cb0e1607f4293824f0cd21b842f28297001a22da04dc0970dca1a9c30e86c50dd207bc19a865311a60624463866b0136138420c841f0dce06dc35b409b83de17dc2f687310ace17fc12a817f0b7a026c08148c78ca622c43348725916e1b8219ac6e909ca1b940a087c10bfa181c3b0873110de14b41cc847111a6231c19a825505ee10cc00b81770186229c25080e705a21c92469c1bd0f5b19ac0bec6690dc20cfc35b8107073d033e27882be815b1b2c12a819f095602b2058c52d04a609540af803d015a05f405880ce8e6f1cdc0da47a98f521eb2460c4290e6e1cd243cc299044223043ba47eb8a961faa421c87911a51eb642187ac91a7106420f87350d7d231e37486b709ca113c20f871a91830e543708879116f0cfc35b4815885a2052459c4ad07e522c608788ab886622d23b8c1090ee1224618d827f84fe0afa436c01b0cb510861ea84208bd3130427884f310d90d1e27881a685af20ac2de82c7068e0b5a225c82b0b7a112c163836c814700fc051436181fe0d821fcc45f07f1106e18483bf0bd2106a081c10101fe07a407285ff034201e42b9829d0332040a3f0c7e101f10d862278360911b0f5447945418a820a2416881568d070364341488b81b216b2444c54b1099186e30d82968e6f090411f8736910b01ac2ad487d802e1e7a43cc017072a1cd43c647d7802e1f5a436c285063521a60cf827311b5219e00b82ce9087093c293884290af136c1748011005d210e26d84290bca041c021802e8f5b0d0c3d6407f883a106435e400d886601fa005c00d00161022420c44d07d920d603786f2815f0954129803d015d0e4e0bc839280ff005c03f45c389b6170a3fec4dd0ff900ee0f9803a88d707b4235482989ae0332406c2cb059a14821c9c1ed072501fe3e3807e8ffb132445941ab899206aa235c1ef08d51b4e0f986d28bcb136c2f2438789ae0e1a038c4dd00e110c60eb84308837133420d440d89aa10323fcc0eb110918de263863688a313bc228443989ea10e21b1c4c906c50fc62a383f080f703a403d442b898e10aa2b1c4d50ac51fb626d88408be31194475456188ba21e22a0c2d30511016602c8199034111ae12781d90be218b41088540857711ac15d85608f0f0dcc3c3420188ca08022b6c2170a4102be057856c8fcf10cc173811e8fc304d4476478982261e223efc3810a351e262a58788873f10cc1cf47db8022020a3ecc2190a3d1f5e3eb81b909ba1e323ebc01700de1e323dec4c70a9610bc22e82bb07f10a663d483430cd20a643d6c7750cd21afc14b87828f530d0c33484030eea0a5c3c1833b0d711e0e00b87828f1b0a5c3c1c4330f05084608782108f13117415d87d486bf0d7c28445698ad2182a3bac5270eab093c009474f88c2129a3a2c7e50a091b3e05f86ce825f147c27a812e8e8705c4242473f89ea1fe21c9c44b072510c627a820308611cae22a82be8423018c10846d38e9e113c46f46a588aa234a349c74f0e8a1f022d2c4c9061622da2aec3d710911496292855d11c600ca2c6c3db0dbd012e025849e8a8319740ec864888eb085c40644318a3e23e428e837908aa2232014c0290b1a05f20d3c375034d10ae23582008027004c3348774824f03fc0d24047802e1522009c013008e00443e3812709b600bc2f241278f12011c00b82910e561002023c0130f8e011a03fc4750f29011e3c48013037201ac173873c80271e34023866f0d3206f431086ab0d9a1be400986fb09ca07a43a8807f0c7a19a414b8711002e10c437b841909c21c6c2fb85ed089e159c2ff865702fe10cc0c4875480ff19a43494013808e1be43378699037a004c31e81270cd20a5c388801708621bdc20c84e10bee159c03f412783ce06f437184010af2017403780170102030c1ca8221016e09542d185a501ca17bc0d284e101f6105c093407f8d4a005c03f80550f2610aa009c0470cde1a640de866908021c4426485410a46019400b828300261d0c32b80b501061bdc01b84bd018603fc2c285e70d0d)) (q (ReplayFast.packedGroup 6 0xa8437c82f907921afc3f5849b0432057c1be852089370a8437c83c90d7e076437383230abe1c1a1e4c2510ce61a242b6855907921bfc1f083bf81ca17b41df43c985421be426383c90646033c0af83810bd10f2634485590282094412782a10df2126c160815f0e0d0be612886730d1215b42ac82a10df2115422e8463057e1bfc1b883e101fe16443b082f90e0e13b411285e7115214ba17cc371074a0be4241848b05720f2224dc7cd093614722b6c251037a19ca2acc5590e0e196c15086f90a8a13bc23282c10abe1b9a2b4c4171191157e15086f907fa0cec15c86f1090623322acc65b04a219cc15086f902be06f4264837d0a96119428d80cf0b6e21ac02a80c3105912160b984848a8310bc08f453385ca06d227fc01700de1724441400189da000227ec3190105137e26e8846819b135c00880cc89671e1c2da4445832e077c0cf4439811610e20e2c4fb09620712221c20f11a110ee2f5809b09c10bee17d802d086612942ac86a6886b0b940088776883706441c9c42f10bd0bbe00b86be85af13243ad40bd848613ec26b8543040610e429d88f1072a02f2157c24307290a8619e86690de109f620f87830d7d02f605e83b2819f13cc06742518cd2094212cc44f0e3509463e3885a82bf0a64373410b905200440c9873c8197032c0f3825881cf162c41440c990861bfa062c527049e004c1dc8251018a032406184e50df2137c20b86d50c46042c2fe876110de14b41cc815f0abe17142ef82ef086a0abc13e8327067e0a5c35f82f701ce0a841b7827e821703140f784e5082e1b543568623053a142428382c7088e0e4c32d82d70c22042c2b386ff0ae6106a085c4cd0216203a20dc65b03de1b5435686230562107c01986bf116219ca16bc4e510de0b5c296441586fe0a4435f833f083e1bc437f806510ee16dc20d43fd861e0cec1a180ad0de21afc2f2870685a7152c41b83a304fe13c422a82c085a313d4382869d09f61c1c0f784c1096606f414c86e705a60b4418d43bf883e1382168c2b7056a0a1437f84e304e60b44164827f0d7e107c270871b0bee17b422785670b96196c46e818901f6129c25085410a661d0a169c2850dfe138c20b84e10e3617dc2f68447089e159c2e5865b086606241df827305a6237407d874b0a810efe27184e10bda17fc284835b10e90a161df868909fe13f41d7842f096612fc14243bf896612fc1df82b5056e10bc14243bf885e12cc25f884909c613042598447087e141c15f8607069e159c2e78055063d0ebe27f84fd057d0cbe383801309ca0df438243078e32143217fc2830e810576184876a80b301640ae42f18bda17fc2f584eb032e18142b98507058e0db41f383490af50b2e186832f077e0ebc009428f86ae21c213cc19709da15ea0e0c25d036201f2044c4ed0382208c0438089100d09c616582fe809f0b9413440038b9615c413c8307060a09c413a8840800305840018823038214b421d804f0001071e15d81c684570794093415786fa13243e787f105e20c6c45d815683b3152c1be822a817702ec14784ad0b8105be29c816f0889071612286cb0a7602f40e541c38f62068a0b8c22503b20562019c3eb0892113401985b482b313942f585f70bda1d8439885ff10de14b416b8252813716442fe809b033d055e1e180b90f1104f609e8444803b04440c484610e9e10bc1fe849f05fa22bc00e815702b2110c0b8821b038a070c16d848487c3065c07f81db033d0be61d2841483ff10643f441b9889e1f0430386030ace1734459819e822f135c0da8015049503d6277801281270e242b6404783fe06e40838109020a011c0498065043e086427a837d0a9610cc28d81ab06160f82049c10701ea03cc08281ff012606e2023c10701ea04140dc804700ca0ee410f821900260cf434b830909aa1b7a049c0650026086427d87f709ae090c0494047820e198c08480f5020a07fc0dc81d100aa03ec34c85690ba2159c0d181970cf2019410f84f50ffa1a5c0238297022e0cfc3474117802e0a9409282f91052045a2b4c69900ca087c2b48218808f154c3f6806b008e0a522b4c4f506fa1a6c2a5851b088e182c34e822b035612f418488c48457005c341877e83ff13240dc8107020a019410f41b98372132434f84cd0d36041c331805501f6019408280f30c9608ac0ff86a08457113c2e3859f0cf106e611586a109ae20a40dc801500de1a3c19f86968457042434d81070cc603ec293806500260414325880303ff015434f844f0b3e19e446081ff0f8215a434e4161845606fc0b0852c907313d428f481f856a0af423748038a960df4290851f09e60f8208bc013022e060c17382b90b591d3e217874e8e5f135c214883e8bc70bf41e683cb06b61cba06dc1910bc611cc06d47d181d615bc00943f989ae1f42142c28507f11f7e2a187cc876313bc1d847d381fe233a3c3c1010aad18a60f586290c8d07ae0f581e50c55029e1d28786814b029c02080a48f7b0b9c25147b386aa0eda3c4c353076d1dbe231872a8e171fec35246cb806e09143d946a785f620e2352c4d704960b6a30ec4630fbd0d7e26b820304860d7a06ac483091603541e445e58a8e0bdc1d483ca8a5323e428e83790d49143e23d83c1057d126e1c1821888eb150c23a449183ce07940e9850f0c790f06231838b0f99) (ReplayFast.packedGroup 6 0x8d42b7431383f61f0a17fc41705fe1aec20e830184b616c416442ff8322005c123879b05da15bc027425f880213fc2bc412783e2049a04ac6fb012a153434c40d184be053c0ca40958df61dd4432402b88e620a4068802b01290bee0e8820d0bc2070a17cc1dd03450bd60338230831f063c29f4153830a054a0f0c4c90ec502260f0808885df07f441c40cd826603cc06642ed88060bea001c77100050ba62b5800285b71cbc00142d38662000a168c80900050b3644a800285931cd400142bb884a000a150c58d00050a5e3af800285271524001429187e2000a142c40d000509f63f6800284b7170c00142578aa6000a128c5bb0005091e176800282db100c0b6424585d2000a121c3d90005087e46a8002839f226400141cb912e000a0e3c313000506e64308002831b108c00141738526000a0b8c4810005057e23c800282bb0f6c001415989a6000a09bc4d9000504ce214800281e7136c00140db884e000a06ac40f000503362088002818b11fc001409f87a6000a045c403052d01a6201829080671c54001c09f01160a8437c80030d3a00cc2a7825101a601a2053c19504b6053a04fc0030d3a0a8437c80ed0106022c373834305dd023e15f84550a35022e15086f900061a74019837d0bba000c34e803309920a8437c80ed06fa1dec2a7808b06361304185851b059a1caa045c2a10df2000c34e803306fa03b43bd854f0592033c426828880670a8437c80030d3a03b42a88033065a0bf40c8804e80670a8437c80330dce0dbc001869d05421be40768551032209a406d82370cd20b941db83c880671c1400182510ce6027c15086f90d3a00cc196855105fa0a8437c80030d3a03b402740338006064434e401d8322217a001c08b003a1a24128867305a61c1415086f90d5a06f40018017019a1c1c0af822502e200cc27084150c81000e00186ff011611dc32d400384a219cc0de808f0d7e0b4c382801d0d1213ac1288673032e093c12b86d50c46107c270871b0cd217dc2f684490de2159c41883e70005023e15087d70df1022e2b682d30e0a007434484eb04a219cc127825701161bfc23483e08117022c38382d30e0a007434484eb04a219cc0cb824f04ae0a8437c808f0c82165437382850a8e1a9407587fb10d6228c1ad80c5057d023e15086f901c2022c383808f07fa1b9a047c2d30e0a0a8437c80e1049e09443398257050a0dfc385408b84a219cc00e8689032e0b4c382824f04ae0a8437c86ad02be08940b88693011e138437f86410e8e105200ec2510ce60b4c382824f04ae0a8437c801d01161c1c0af81bd06fe019418e801b04e6196c05386ff019303fc0dc40a7803a0a8437c808b0e0e057c03282ff099a1afc0ae833f0de1022e15086f9003a13ec06486ff085e029c099802b048e022c16d88af01e6073a053c2a10df2151c27d845308be0afc0538373074a12f406a85368267151c17387f306ee127a064c2d30e0a0a8437c82510ce606f400e80e1019213842fb85ed0ace17fc01d886c81930a8437c841f04fa1afc2f28296803b093c1698251003a061c10f401d85421be400e86e7015a1c1c27d854705f100761288673037a190400e865b026e04cc15086f9049e0b4c12b870501920a1426681c903960f5c079813905760ae41e383c50932124c1fd40c985a61c141288673037a093c12b82a10df21bfc07f844f019202ea09bc13305421be41bd836f075e0e4415f41338442023c1218706818b094433982d30e0a0a8437c86d30dfe151c0c9847b085e114c24f408f84a219cc1698705049e095c35681bd02b2023c27085a3082e17fc405882b0dfe111c266855c803b1904128867305a61c14127825705421be4356801d056e04dc110813306f606f406281730e0e12140ac84e108ce15a20b9c24501d60bd429a4137826e1b9c056870709f62042099c6e7015a1c1c27d813305f104de12782a10df20944339837b05a2204200ec641075e0074099c811018b0a8437c80c50dce02b42a38706818b08840a082a10df2151c019c2d30e0a094433981bd049e095c36a86ad0c461c1c272815909c2023c2d085a30ec203942ff852d053a16f4415843706d600cc158408f84a219cc1698705037a1ab4127825702b2138412a80c504a500761d782a10df20be424d801d026604dc047836f01d60f32099c2a10df2093c128867305a6095c38282210182063409980eb079a0dbc15f83010e0e0cbc2f141338442094433981bd05a61c1412782570d5a091401b870702e60564252841709c1007624d83af05f20a8437c82510ce606f41698705049e095c35682f705fa0074270808f044209140ac8706811f0a8437c8137011e0d5c0998036826f0afc09b81c689370ebc17c881105421be41e482510ce606f41698705049e095c3568221048a1c1c0ac84e1082e007417b883707960dbc05b870c803b0b4c12782a10df20944148827d003a1bfa1e4c0eb10650be615086f90dce02b4383834306761afc37883a909361ffa169c2a10df2152c1e482f905421be427a82c106fa132430e888908aa0afc185831b0356005c169878c89371fe412243c98dce02b438382f909ea157a17cc24f05421be412886890ab205041e482f909361b9c05684d70e0d126e25c84b106fa21dc3ec43c98542152c37c42f98d1215640a08251049e)))) (q (q (q (ReplayFast.packedGroup 6 0x55416c86fd008200fc01a81f50cde1eec247826a806b00ac2238071041a10642f9401980e204a434c820b030a00ac40d8211006a19bc110822d0d0e13ac0ef8197003201542e781050b221c842cd8603037e175c0d3401980560884038820b010a00641724085832e077c27580a901420d6c04285a90c0904a6127801307f209642f685ff0251096612c84e1082e22d4038412980561404343846b04b201c436686ab031204a404b82110cde086c35d825f0a821bda12fc343083e13842fb82f107dd086e21982dc825300ac343825900e218f43ab86e304ba1bdc0948197043509760c4854082531a1c01585010c7a1d5c371846b053a13ac2848507058e111c12c86cd0d5615cc2da8129043722f433741298c7a01c40c4802b04b21404235824f0d5618840cd821b02aa04a412e81a1033e015c3c3425d80561a1c275850108d61644072859b0bda06fc270822108320b2212cc10500e1095e04f8814846b139420c8258842f10b43dc420d89ca1c6a0e2c15d05b501ee07487da80e301ec0098071021619ba03dc0710cde01ec0e2873a80f701c4337807b00de1344200407b838a01ec0eec2e503650716038866f00ce03d612f86e280e3195c01581f301ea1bf400981c500e21bdc3e081c90c0e03cc0d985670fc60b94343807b00aa2162038c65701ea1bf400981c50f5e195c07a8071085a077400940718dfa004c0e282570dfa004c0e2806900e21c420e2c02b00d601bc0e281c90dee1c4421681dd832a217a0e4c1f308320f441b041c580de091c38740f581ea072403581c505a60a4c00b8294839303d412b41c580de095a07ac0f50cae00ac4128699037a19ec0e0c1f3089e03fc20c80ba801b10bc006416782ce0e820d8c1f506d214320d3c1df0e3d06060608266827b0cb4025c0d7032900ae015866f020e012c34c87750dfa02f626b861701cd023e09980d480971bec015877d0cdd00ae37d802b00961a6405e808f09e60dd409e86f70cae03fc1ba84f30992153428f851b0392074422381750c1617442b381a300aa16920bac133060104f634c854d109904ee20f82470d75038e26481a71121023e02586fb0056038c047827f01eb19a4388408f8d3206040718699011e153418c8315027a13c4264851d01ea219c0ba84fd027615ba07ac315063219a404583d50f1e13140e0885104e203d20bac3150632219c27e856f04ba098423e8174827b132422c843d0882144428c8867100202d42b78195046a05d2047c4f1056e1a64264808e81eb21440c885750362128a071c69901c604f407a4181826606020d8c47d006d06062a6819108aa057c24f413d827a069c264832107ba13140c0823505ca06c42b78576830306cc0358073032a098c28a8268827b12f418b813d01060044299413d897a15bc11a81b481eb1a6407184c901ea023e2a6808e81eb1a6407184c901e901160da8181046a0b94092856f007e011429f40f58a9a0ed2071c4c9098213c40d3831a817b012c34c86fb00560834264854d08ca205c1a3851c812b065c0ee819e80ef080c16b404b837a093c01586fb00ee025432b81e5009618f400983890992150c3ef83b107821cac37b830b07a203fc20c83e48097025412784c90336025c02582190eaa11442a184ef11de069a025c097012a195c0f281bd049e1324009852700961bdc1e880ff083202f40d387df08c61cac18583e4817b093c00980950a8613d4264819b08aa11ec28e872d0f69012e43286fd08ba10bc1d883ff034e185423d80e3009502960de84190e2e08aa04ac18908ca13243aa85270a8613bc3ef88a1034e11ec24f843300d2227c26b884a811b05cc13e4077849e057416d801280571bec04a80770d3200ac05280bd0802111c3ba86fd037a02340d085970e66119432b845d08c61cac37b856301fe182c06240bd80ee124434c40a58dc61a6407a80a50a3a12c4263833b0dda124405e40a58d321dd437e80f503a2135c05284c7080202f637186990eea1bf40e286f707a210640de808d034216442e983430d76005c219827708e210141468794814b03d437186990eea1bf40de81d109ae07143e684010af2023421981a104ee164423885d3014a1bdc20c83d1080a0a34165887b0a1e0e3a052c10907ae18da046c197055e1a1a015c6e300ee1a643ba86fd0df6025407a805500ba18f404680a5042e147429084b506f20e2c15f813d00550296371805d0c7a1a643ba86fd01ea195c05284b1098e1bdc07f81c5017a165c39983110f6d02f607f8609017a1a1a0e2c0c5026609da052c6570dc6017431e86990eea1bf405286f70f9a0e2c1bc8421057d0296371805d0c7a03d428e82030d0e1a643ba86fd0f9a0e2c1bc82bf037a03fc1f085970e6610042bc83110f6e090a046c6e300ba18f402a80770d321dd437e86fb012a03d422e86f705d61a1c231835f0a2e080c47a82bf011a02940e242eb85d6119432b42eb888e1dd437e81bd01fe0f842cb87330c16118c0628455057e158c200413d88f604f213bc5390a26092a0e4c1970d0e13d40fd822d0392215440087c302d20baa03bc0950df61b8c0c8882505fe09dc428857504d206cc01b806f00ee1bb43cd843306721aea13bc191065a0c4c3438197088618f402e82e5002200cc17686bb086a10bc37b83d104ee0bea196c80104ca) (ReplayFast.packedGroup 6 0xc461407980061db2038c00306d9010600185ae807f000c2dc4027800616d2012c157042d008e08484bf0fa9008609e88008007000c3628669004500762fc82588007000c3e38667003a0572001c003055a0aac1548027004a00841a2833d0d6606dc21987c70cce007401f4003808204a4020800302961b72001c6910142000c081860d0bfe1d8436c87c70cce01c400e81bd03d201e4359844704ae1b44405809b0c9e065c128867e8143000c081860f0bde13840de80a08083000c36c810d0da201043e3866700e2007435981e301b606a40e384a70dba111c27281030c1a17fc0d3850700f219fc0e887c30d2106a600181910312093432780030db20b9c0df86dd0f821f94081410d808204342668283085a21140d482bf02aa1e0414041a986960d4c18d4041808206a4086c6b300e2199c086828683530104266809f03c60a0c2168259108a06060fd82be80831b440c083d100060ab415582a9004e009401084190082175430781030dba06a4359833f00d206dc184829e8353000c0c086d108320f4402085d50c1e040c36e809f03c6096400c81fb057e11ec29e80b71195060600186d9013e060406d81e304b200641ad81fb057e1c340af80b7093a14f422386dd09ca1d1408141818d6601c4050c7c70ccd027e0ab815504b1012612d804904b102160a98242800719a4364833d0d92027c001801d0cce021434880a101da098c08881a8810b06a4001801d0cce132c0888873035e021436e83230f9a044412c81e308ba122c0d584bd0a6d027e439809f0dba1b240c08691010a06bc0d4c33b0d890216001801d0cce132c17082e303fa021433f8111044a14c4306833f0b961acc071851b088e019c0d4831d0da209cc1e8841907d906be001801d0cce132c130833f0d65060604f8003003a199c2658209035e147c3d980b9030106be10281df03020eda04fc18d0d92027c35980d709de000c00e866709960cec362811100ce146c18e845504fd063e0f184a6813f0cfc3644003855a0aac1548027004a008400186b3013e1b7427781590a86031429b8345067e06140db409f80061acc0388667013e082434887c70109027e00186b3013e01c433384cb035e0d0c03386c4813f000c3598071020e199a001c09f0006199a04fc267013e1f1c362409f831e1a441878009013e043431b4267838a1b72121c205057d063e2a680030cce082426582ad05560aa401380250042063c13086c5067606dc076826302a6081412182be84c7082441e821704b60d54278880d057d098607181e18222147a0c7c34103c21b12064c1f301910586276816081d303a40c7402d805a1f4212fc11106a1004e2a6801281e30ee4078425d87720eca00cc3cb0031096e1e3801884b30f0c00c4217879a0062075c0eb003103be077801881b3036400c421187460062105c373003108161b8801883f70dbc00c40ed81da00620fcc2fd0031078e17b801883bf0ef400c41d9877600620dfc3ad003106e61d38018831b0e9400c4185875200620abc2f3003105561bd801882a70e0400c414b8a8e006209dc37f003103860708018826b0e0c00c41298aa20062088c37d003103d62a5801881af151400c40a18a9e006200ac15f07e9004e2a1854b0025000e03886b301ae006400e80150006028206bc015003a01c435981d90d8a0cec0c686c881ab07ec2a681910f85005600e80710d66091c06a801900e21acc00984ef067a1b242a18015070d035600e80710d66036c00b825b0d22035400e800901e601c435983b901c6149c00e819b10e6035a071c4c109e213cc07140d781b60b341be84c9002e055c160851f087a0afc18582a10f4608640a5812081ab01c435981d90dba007406d801705220a2c4534071868a006414d801d026601c436e80c5050a02c614a80d480e3007419f83430d921b140ba8071003a1a4405886d9020613940f4860d0c1e17fc2f7850709c2111c20f86d1099a06e2058c6910612007409b8071068a00643d187670c6a01540f382a10cfe02c40cb86d10153107c2b24071803a06f40ba8690803b01c400c801d068a1aca00ec07100320074050c3410d89007606b801d07a21b4425484ad079e205410b844708ba118407d86d90c9e214c0f9882680e300741e886d100e2028436e80690d660cfc36484d5113a0d0c36240a1803a0f4436880a9003a12a4427860f0bde0f4405086d081af00741e886d1015306f420d8690803b0b84171801d0da2106402085d30baa17ac30784e1037a1a440c888250dba040c295854d062613b433f401d885e02a40de801d0d2102a605085eb0ba6010420e87470d650286050801909c20d0420e86c50f3a1aca050c0710d6610742704071885e1e7400b82f7114e0a9404580710dba021434881910f220fdc16e4085815a1b12038c2f70a8e207415c85e480830b7c1718404807f05cc168403589660ac2015c56f0b7e1eaa00cc0190cde1f1c3a84019803206f434c86690e22005c01580d70b5900ae00b86d700e1006603880190dee044412e401982521a6407a81290d3201c4020866f006a1a1c00c863d02521a6401586cd0d56188401f8419027501061028812807f065c0f184eb0e361594270844d0892016c02b85ed0bfe0a743944035803218f403881290d32061401581f902a6094408281350afa)) (q (ReplayFast.packedGroup 6 0x1ec360400581fe06f4002400180561a3c0de86a30c3201140e084e10c9a17ac2fb8189030e166c3b0856701ce19f43618197044a0004304407b84ca004c03c86a30c32193423281b1012619f43198197044a0254000c0010f2501e60f381e503d218cc32685230d81003e0258665007610bc3bc811b01f600ac34781bd0c320114082864d03ca01e403d86c3000b0024052814703fe13841878005058a17dc00785670332067a03dc6690d7220a419e80eb010501e6326802b0d1e0154052404b820e00ec217804b00561a3c03c8067001209ec26b86ce80f306b425886ce809700ac3478011023620a4025403b80561a3c01d86650f32004401c8829020e012e36188bd001100ee01d804b024a0b9c03580d90101012e022802b0d1e1d2403c803900ea1af4025864d031222fa01dc04500561a3c3a4807900aa06f401d84e105ce00dc2fb8567024a1e4c03a87f50cf901e603c807b00d6036403e407b80f200ac34781bd05ce047c07d80390d7a0414414864d0d860794004823503fe1b04139821480f300ac34781bd008a13842fb8567007200ec1738037023e03ec304867d1052161436184b1097a0b3c004403b80561a3c0de804509c217dc39880390d7a17b42ff856700d600ec02588bf0c99012e0de84e10bda172c2fb85670c3203fc05281e507c209dc0cf860b0cfa001c02882c50fee003c14c86c2807705dc0c480cb0c9a18cc0f283e10076094c33e86c1044210e2022c417083a106435e8039821216cc42f816905ce062403580bf036612c4120888d027d00ae01c8017009601bc03a802b0212046c02284bd09620b3c392833b0686047201cc66900720d0403c819501da209403d820302520edc1a582e503f2085a01cc0390eed01e611b814e807310cc01c826b007201e40ba8069113e0cfc41286f480f305d4034889f007200ac19f81070cda041408486550dde0724379854d01a60d1403c407b81da080c09481c705c901e6076802b02320414101812905ca07e400fc01f042d00e635b802b0212041c332817500d2227c35c802b0d7a20943618039096212f425c82cf01f601540328633020a19340e486c101aa153433e80a70b2e1ccc3058447067a089a01cc175104a1b0c35e83d100d2227c35c86a30c3200ac20b80fb0f8a19f40cb84ed020a06d4326822105ca07240ed80390d821534069863300f601540e181a30b22166c13c88230b560224182812d0256021c03c40a7832e0be2027c1950405012e00881dc805703440158801014e013a015c04b0055047600b801105221ae2068c17501a2047c334811d002e004441482e5036a06cc25d84b100d601d40d6803705020a84152866d01f204c432a81c9085e1bba152c1750cd2034408f811d002e004441482e5036a12ec0d98075096206b4035803705020a8419f866501f204c432681c90ef10a8637a829b867e1b0a140c2810a9a20d2140c33f0a9a1b02027c11d00560044027410381d6036401b40a1837a13842fb85670142040408141e189920782125c24b0a75040e153810284cb13242638008848f078c10b421582220c72101c12901da09a2100c739065506c60098200826b004c21540ef832203bc094826481df04a407740bb889e03fc05d41218026048409a84c9050104d60d88323026a146a0d8c1b10cee048422e84650e06197c10a81d1041e080c350868d032e06f407f83bf033d08561b1828083630c8c26585f5042a14a2090c6c3024204d61c486eb068204d2090c12108aa0c8c28d84c90dd60d04123412183620484123c1e301c2085a0d8c3790cc1048633487228007140400182a50d41000e313800305360404081841f0832091a081c1f509c21c6c2f684ab0952139c27485cb0bfe15941f6850d0362015c1618103001d000e15081f50d62189c224844d00060a8432f86b10c4e0482152c7090d62189c0de82a10cbe0a9415381218552138420b841f02421b0a154c5f70bda159c2ff80a0854f113422481bd03ea000e1f584e10bda17fc14e80030332015c2b242a5837a1c24313829b054e0a9436142a7837a07d420f84e10e3617b425584a909ce13a42e5856507da015c08142a581f60e7a150c0ff089e0a6a090c189002e048214dc1f50176051c20f86c30536069402a829f802e091214dc1f50176107c36184170b2e1c8439986030a0e1434254836707e6078c1398862848f091c361429189ba14ca141c44f0a19062e094818a84f709ec14186c284f70a4407987c70536005c13d808b0ed10a6e26e82918f8e1bac19d885d0de90a2e21981e3054d0a16099821e85071f1c140c3430dd509ee089827b050e1baa13dc42f061e044c26783d710fa1d4a003c007000a069213bc0ff03ca2372113c4c90222146a09ec2270aae04f213ac3790be901e613d8078822f09ac08b86b684e303ec3f3426b867e19a437040ef85ca03bc4004267821e04cc45a426380121a5212bc13702e6221a128c2210591090e011884c8413113c0a341df83c60a920e3c1f90031063e219818e836f0b9c25240538f0e0f9c0cc857b00a606820d7c06d006d00d603e806b076d000e001803480b3000c02c4089800602220d4c0030e51069e001844a815f000c057417f80061492014c0030051031e00180c6827b000c300410d80062292081c00304e90286001817e8137) (ReplayFast.packedGroup 6 0xd242b8819d00e9026631580950c72190c264862f037a0cac3188613021e04e4009862d01ba191445083230fbe026426b80df0cd2028a017c62f037a0cac2fb8567012a18e402a87930c5a003c32184c90271003e31781bd065617b42ff85f70ace17ac2e980390c7e00d41e884190c62184c0f48565034a15cc255819902021e1c2aa8589013615fc02c802f04420a340078045067e18ca04cc0d7044d00d60ae810d0c5604cc0e2864501e6033414281cb08e200ec1938295006a041417440358c5e06f419585ed0bfe17dc2b385eb0ec2025431c8035013a12ac272874d0c86037c04c863e813b025431c8631044614ac04e839d034e190a086c0950f8e18e2056c15702790286084818e813f05c414b406186360a2415a8157013e22e410b4027821a0d940134059883213842fb873107a2094c026826f007a2362028c167015a101a003c41909c217b42ff81e90ae60f442f585d3001617dc2b381c1028e07fc0d2819f089a09b4003805100b20284030401f8282007a008c8ab002100d60a08034827b0cd400841398362004209ac267002104c60a0881e825b1f84008412b88ea0042092c5f10021006e00d80108247061c008411f82a2004208ec45b0021046e0a0846e8233050410e411588ae0042087c4650021042e0a68010820b041400841098312004207ec10f002103e6076818b002103660f180f50222019c12382590b4a03641db40eb88ba089a073c155112500a60ad802881c71e142f685cb0bee159c20c834501fe079405240dd800a074c04340d388c20042065c1e30195034607a82268163087c0af81370161033e16a82be8197040c00c40c78ce2107c33240bf88aa194205ec16b0a7102de0678226815f05140a1860a815b058c08a40a388f6028c44d40a980ce223a053c0170f15028e29c80c104b902660098242804f139c274802680f7078c00c40118056004201ac19b03aa066c12686290992004c218402f880a10240b28114802301ec32c842f00f6196401a801109761d243d080dc802300bc008879e80f700d4040864d00f603cc06d873680f701ec040864d002e00ec193864b013206f420c808b09c217dc2f685670b9610cc05140a5833e23742cc8199000e1c9a051c123054603ec434407b87be00d404c83f90336192c314824d0cbe01ec0044081867e00ea01ac035012a194a01ac03b006a197404086590f3a0cfc32640818c9213ac325803b064e02640cb819b03aa06f419f864d0102197c112843b0ec20734296804508e2022c0e740818c92192c04c8197033607540de8017010213842b285f700aa159c05a82710889020620c8829032600ca01ac03b067a02640cd8649032e192c0ea81bd022200d401180e30b6e19643268055015100d604c819b00760c9c051801303c20864032808101c2169401a40a38222035c0f0821900ca0204070828f0106028c414409d87320e6c08880f503c60962046c0db0119026604c86530f8e191a04cc6470c961ea4085865e812b0cec01d409386ea13cc18581aa811304440d5408181c204ec12d40458866011203bc11100eb0c7413981fe805b00b4078404d8b4e095200fc0eb00220134041801f013a085a025c03b00ee012c0358074809701dc01d8081036602dc025812480ef00ec00b833f0cc901d6340804b867e1f22022c01703bd00e6217803880870cf401d400f872a003a01dc669001f010c21986b9082e01142fb8567001e00ac34b80bd07f203ec083803b0d090116015869709c20d0c0de86e10f8e19b2021c00f0e9220a201dc6090cd9003e01586970d52187c37a800f00ea19b40de80770dde022401d879d052a0aec02284e1010e1a14025806b02120f5c3b98037085e010a044c69703ca07a40e986550de604d4342407780ea19b4007863b0dea00ac34b83df0012019403b81d103ca07a40e986550de61a1427a82b280ef003c31d802b0d2e1bd41ef800900ca01dc20f8419053e1ae203bc00f0c7600ac34b86f507be002403280750cda06f4354861f09c217dc2f680870ace172c342801b0caa03fc05d85990de6104c2238076810f065c11284ed037a17ac2fb859b0ec21cc4063852f02c202ba03dc01303ad01d6015869700ea1bd2007c02b0d2e1bd4007866d00eb01d43e3800880eb00ac34b84cf115a019c01d400f80561a5c37a803b00ea1bbc3ce829505760114007407580561a5c37a81e7007606f4043807b00aa01d43428197105a159406184190b5a0a4a043c02b0d2e01ec1228419001d01ee0158697002e0a5435c841f001e01e6099827c80eb012c035805500ce019403a866d030e18ec1fc8655052600ac34b800f014a105c363404b8fee1fd40d98241006e00440168080801f1bd40de84e10bee159c39881e7001e01ac0de84e1000a1a142fb85670e6217ac3b081e700761aa430f81870caa012c3df825502ee05ec0bc822902fe0e4c377404b83ce06f4061804b00aa06840d284ab033203f409e404b8106012c2ad40058bee159c39885eb0b3606f402f800501321e4a025c585027212ec25884bd01f20424433400f8366088412a80c3010201f400880550f26003c342403b815a1b82007c7f50d690016276822510fd000630c802b0d1e011401d8779085e012c33281bd001e02f4361800909c201e42f585f7000200142cd87610ace))) (q (q (ReplayFast.packedGroup 6 0x1a001c537000502de29d8002816b14e400140b38a7a000a058c1bf000502be11e8002814f08ec00140a38492000a04ec2330005026e11c80028133120c001409388f6000a048c0c5000502260ac8002810f13e4001408589ee000a041c4d5000501f626b8002800b0014043407783e602ea03ac113014d01ce09987ca80e303cc142405d80ba1a5200ec35b02760074286406580760aec193829480b71764001401b831a000a009c05b03ce001c0e981e503a2006c032871300e2000c1328013025d01c602d81d303ce001c00d81d103ca0194389812a80cb13c408e82d700ca003200dc1e7000e079400d405b83ce001c0f2824f0036130a02bc05b00ae06a2032c34100b901860de804a80bb014c08b800280a700e400440498086003201fc14b0005009e0c28002803b07bc003401583f6055415f400d8056012407a800d040a090c0298353002a1e8c0324015801a014c0dc801d002a012407a8205048613cc02e81e3004e040c03284c9007e1e5c11f8073036501760018243012600241c6869480a7012400180f5001a0814121825903c6024c029401d801a084418684de802b132c07a800d040a090c024801506160bd406c8060802b003427980f5040a132c13a82ef0092000c121800902fa0054108830d06b2096c0598090802b00541a1868f008a022c099883a802b005407a800d040a090c279801d0616091c044401d8092000c07a800d040a090c02e401581ea003410284f305ce02cc05c825906b2125c25b851a801b1dbc00680f5002a0afc0ab801d0266129a00ec015057e021407a818302ae00740124015801a04cc00680150161016609b8294801b03d402c8243098e003404240598092000c01580f500b20adc22a80b700b9019602e800280b301640f1804901ea0afc231843302d9017604a826280b30124001802b01ea01a402c82bf010a118c3f7805d04c6132411384c100c208c43b2807300490176015804900060146187805080b3012400180f5056e115405b805384c601460048804809b002434d401581ea078c06d8014809313bc07a804d0092054c0ab87ef004a040c24180bd094501362318049809a13bc07a82bf031a081402484d70495013627780f508f61c7422a847b01ea06fc3de81bf08aa13bc07a81d903f21f7c01b84b5096205ba020c66311fa1a7a01fc0f5099209842058226806b0174093402d81c2001a013c21711ca0062011c065000d000e021800310ca00ec0138003004603ac016402784f619dc013802b037a1a82013c703004e03942f680030076138419f833b082e106436186eb10ca005c08881e30066091c12c87cb0bf1009e13d86770e06000c013802b0d4200fc34687930c12015407d803500560444264831f0fba12f4096403f8246009e001827b0cee0f8434680d50d4208ac01384c9006b1bac02e8121000d009e02a827b0cee000c07f80350dd601744328026806b000c03b800f01e61612013c007066e1cfa001c27b0cee1c24015803b0d4206f401380350e06000c00380e1111e019401640358e8e009a017c13b000d00b619d86ea804f0a6c01d400f8206020c442807c800f00ac31780270c5e00e431f800f0c8a001c01785ed0bfe202c321802d01ea00d42fb85670bd61d8404a8639007e14bc41084e309da078431681d103fa1d34315403f801e1914016803f018618bc01c863f000e00bc2f685ff1016190c07a809504be0e6412d4035805a18bc01c863f001e1914003802f0bda17fc4058643006a025431c82250c5a13d4020862b0292111c06840418c5e00e431f800f0c8a001c01785ed0bfe202c321822501ee18b201fc62f007e080400786450c5e00e431f8007005e17b42ff880b0c8607443d281ea807f025431780390c7e003c3228007005e17b42ff880b0c8600b412f86390992172c2fb8567006a106430980af009a089407a862d01020bbc31580ff014900b601c863f006a18bc0038613012a0d14319802701c618ac31c800f00ce02a400b80b50059003e00380390c7e00d431780950c72184c028803f068a00bc31985ed0bfe014c3218041088e003c06f854308f6009c071862b00ce10cc05480170a2602d40784027837a009a01fc051000e00e431f80350c5e025401785ed0bfe014c321825f007d014e0f68282807f003c01f405186b6003c020c007007218fc01a862f007f0524013402f8c5e025431c832b037a1f1c3154027821a18aa007c007007218fc04a8639088e113c32184c90fbd001e00380950c72019c00380950c7203f41924007807218fc01a83d1083218bc318862b037a0cac2f585f70bda174c2b385ff005e02640f48573000e009c1ae83650b0200fc020858f0bb6003c2de881900a2067a007c62f037a07a43098631065617b401c863f0bfe009c2e585f70ace17ac01a8419012a0d6c0078503068a014c052400f807218fc31781bd065617b42e5803507a2106404a863903760fb2003c0390c7e18bc31581bd065617b42ff809903d215cc01785cb006a0f4420c80950c62003c00383ed0a1a0b0c03840078c5600bc04c800f007218fc31781bd065617b42ff81e90ae617ac2e9803507a2106404a8631089a01c401f80410b7a160c2c785db000e01460288058801f003c31781e9037a0cac2f685ff007218fc01a83d1012a18e4274850906b6) (ReplayFast.packedGroup 6 0x3bc0c8801e800f004c02480430002004428081c90016000402481c90032000402481c900e207c43e086070ace03fc0648035034a09cc02e8055002a0c72002c005000d004e00d801d00c2004a00ec043003a006c024844f0002003c10681d103da03bc331400f8092106400780c6803b006c00080050cc619d42a680bd001a02fc1a0866a80370044021802b000201240e4801b0033018401d833f0031006e02481f300021f04303856701fe03240d282730622008c02e4019801e1a3a008c001000a010c003c00d000d003e07986da801704a40798021008208b404b40038f8e0172000c0430066003400e800f009200c4030804b000600fc000803b00220cfc0174001807e03fc03b8209083e024401380290001000e007803100960074030800b00760044001400b801e0074024803f004a0064014803b052a033420c83d109c217ac2e9800b00360cfc35140318f8e0072017c0270d8100b60168063111d000614a80010199009e0f18026801f007403e8047001d009e01780c2803b025402e401b83de138400e85ed055217fc080829d0ae606a402b81990ac9004601f800d0126026419f81030d8200441234003807e003400186f3067e1b040f1802f003500761b5844d0139000e01880270106000c26080870666049415f806d0159006e09e801d024a006c12c4031810a024c001402f806200f2012c023005e00b401f8247004a0a22024c0430092005c334861b008900ce04d80328093020435e40198142005c00c80b905150106010804f012e01ac3f1403d8162032a014c06f0189003e014800e806701f40da4029814606d2009c02b0cc500460fd80e6800f00ac34f40058012010402487010cea004c3128005061e018401d84e1067e1b0405280fb01fe0042002c6750026018420c841f0d82005c12880050c221cc401440058cea106420f86c1011a1bcc00b8417000a1a2c0098061067a078c003802984a605dc01940078026168c072800709561d340848032800f14b42978471000e128417382410591001633a80130d5e1894030822509da065c00284e1082e106420f86c1002e0234379833d03c600a430883970a5a0ca40038471095e12841f18177105e067a014c19709da089400987310ace167402f825301561d34411803d0051001e003839904b2125401940418f8e014a003c041001a0b540038019112610f42b08701024a0194223804d00d1007e1018097045e07e400f404d801a1b0420f84e10bda172c02687d30f8e19d2026c133011e016410f401985aa001c032801d088e0d6c27285050c0617bc27080190083001c16a8041008a19a4045404180e20afa01bc017015201cc0814019857e114c03f8070800f0074032844706b600340fd8053000e04a424a805d0d3e0104272850506860cec301868f0d2e17bc12b84e1083201d40264007800e07ec1a6834b057a007403282d5088e00dc02d87ad00ba07d4076820d003207e40f18089067e107420f86e1026e1b942fd809f035d00de00e81fb00a60d2c00686e90d3e00dc076807a80b700dc1a581e3003203b4065803103f6007400680530082019c0614037869a0d2c1a1833b07d21ae200ec03f003a00dc04c805b0696032a02dc037091a121c00e81e3007e1c3201bc037019e10fc02d409d860e138202dc01d03c600fc06180b101a100de1a5834f01a1007600e803700b502260c086b680b7114c16a82bf007e0d2c1a781fb016e017201bc30f0686016a00ec01d006e016e16a805b0d6e00fc19d86b9000610f424580c0806f007401f833f06861b8402e80ed004e006424581f9006e02ca034c0af0d81000e0138083000500760fd82d5003a045415f401d801a00fc16a811b087e10f400e86bd011201a405d833f0ddd007600682d5023610f421f802f00ca111c1ad801d01a607dc04e80b500d201fc05d869701aa029c33640d581fe142a04ec02f003a00fc19f868f014e03b40c8809d04d1034e01f800d01a5007600682d5023610f421f803f003a034e360808900d202ec19f86f28177009c0418758803b10f421f8065088e007430185ef016a01fc27040b5807e0222057c3430dd1029e07c82d50322029c00682bd026202bc21780b480cf0b5421e800d00ce046c246843d090e003405780b480cf03e405d806709a2204c08581ac817702ec069848b087a122416a800901830264081801906960afa05dc43d05aa11b41a5834d03f603540be40b584360a1c05a409d81de003404e8037012e07e408f80e8816b0f5c10940af8226046c07e40a7801a02d40774037815e029c01b40b581761f1c18140898266022400180b503b203040db40d1807e0372032c00d0056034406d810700c9034606c802b05aa00340fd87c700c21a7c023866308da003c2298071022a0344051406580560b54006805d01b6037c09a82e900e2019408d40df80760c9c04580450686000206ec07d0005036e030804081b30b2401d83270116011406bc33f0001035619d84df0d2d02de03e809b016d02fe2648587070a0dd444080bf0a39011e0238081073e1a3a068c1c90d350336048808e818b020c013875c814b17dc2f685670b960292011c023005e0c72061c2e7119502e60f182470866096405c801b05ce1e9c13f4097812e0462003c20b000d02f610780068177081c003406380c6)) (q (ReplayFast.packedGroup 2 0x601580070006001c0028001001600dc022805d001205cc1c64005809210641e88007000a000e0018051000100160038049000a113c0058001005a005c0fb828b0f8209cc2c9400580020014005c007068200ac00140078026010c00380490002003433a81f70f82180c2f7800f09c201843318129001a) (ReplayFast.packedGroup 0 0x39000204241d5803b064e0a5403c80d70075)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305169 : (runProg 6 (evenMask 217) (s2305169,get4 s2305169 0) p2305169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h58 h59 h60 h64 h76 h81 h84 h91 h120
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u17 := (R u81 Z811 81)
  have u83 := (R u91 (R u84 (R u81 Z945 81) 84) 91)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u84 (R u76 Z1428 76) 84) 91)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have good : Claims4 f s2305169 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z1535,Z2593,Z3875⟩,⟨(R (R (R u76 Z597 76) u92 92) u108 108),Z1750,(R u120 Z2839 120),Z4055⟩,⟨Z884,Z2064,Z3158,Z4156⟩,⟨(R u84 Z1213 84),Z2369,Z3501,(R u84 Z1213 84)⟩⟩,⟨⟨(R u7 Z306 7),Z1553,(R u120 Z2674 120),Z3925⟩,⟨Z699,(R Z1865 u108 108),(R u120 Z2908 120),Z4078⟩,⟨(R u84 (R Z1019 u83 83) 84),(R Z2167 u108 108),Z3208,(R u84 (R Z1019 u83 83) 84)⟩,⟨(R Z1311 u58 58),Z2404,Z3614,(R Z1311 u58 58)⟩⟩,⟨⟨(R u71 Z362 71),(R u91 Z1591 91),(R u101 Z2736 101),Z3975⟩,⟨(R u71 Z751 71),Z1905,(R u121 Z2940 121),Z4112⟩,⟨Z1076,(R u60 (R u44 Z2235 44) 60),Z3263,Z1076⟩,⟨Z1470,Z2475,Z3753,Z1470⟩⟩,⟨⟨(R Z462 u12 12),Z1646,(R u120 Z2792 120),Z4018⟩,⟨(R u76 Z797 76),(R u37 (R u7 Z1973 7) 37),(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64),Z4132⟩,⟨(R u7 Z1145 7),Z2339,Z3331,(R u7 Z1145 7)⟩,⟨Z1508,Z2542,Z3830,Z1508⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1539,(R Z2618 u59 59),Z3880⟩,⟨Z605,(R (R Z1761 u66 66) u97 97),(R u120 Z2887 120),Z4060⟩,⟨(R u84 (R u81 Z894 81) 84),(R u121 Z2093 121),(R (R Z3181 u58 58) u64 64),Z4167⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2374,Z3547,(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1563,(R u120 (R u84 Z2680 84) 120),Z3961⟩,⟨Z704,(R u37 Z1873 37),(R u57 Z2923 57),Z4087⟩,⟨Z1023,(R u44 Z2171 44),Z3225,Z1023⟩,⟨(R (R Z1336 u89 89) u92 92),Z2414,Z3620,(R (R Z1336 u89 89) u92 92)⟩⟩,⟨⟨(R u71 Z369 71),(R u91 Z1597 91),Z2758,Z4001⟩,⟨Z772,(R u101 Z1932 101),(R u121 Z2978 121),Z4116⟩,⟨Z1111,(R u37 Z2281 37),(R u120 Z3299 120),Z1111⟩,⟨(R Z1495 u89 89),Z2485,Z3775,(R Z1495 u89 89)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z1657 u92 92),Z2796,Z4024⟩,⟨(R u76 Z801 76),(R u101 (R u71 Z1999 71) 101),(R u57 Z3111 57),Z4138⟩,⟨(R u71 Z1158 71),Z2348,Z3341,(R u71 Z1158 71)⟩,⟨Z1513,Z2551,Z3854,Z1513⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z1543,(R Z2644 u83 83),Z3886⟩,⟨(R (R Z646 u69 69) u73 73),Z1791,(R u120 Z2898 120),Z4068⟩,⟨(R u84 Z903 84),(R u44 Z2132 44),Z3198,(R u84 Z903 84)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2378,Z3563,(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z1582,(R u84 Z2689 84),Z3966⟩,⟨(R u7 Z720 7),(R u37 (R Z1888 u5 5) 37),(R u121 Z2930 121),Z4101⟩,⟨(R u81 Z1050 81),(R Z2218 u108 108),(R (R Z3236 u59 59) u64 64),(R u81 Z1050 81)⟩,⟨(R u91 Z1386 91),Z2427,Z3661,(R u91 Z1386 91)⟩⟩,⟨⟨(R u1 Z395 1),Z1614,(R Z2776 u56 56),Z4007⟩,⟨(R u76 Z785 76),(R u101 Z1937 101),(R u121 Z2982 121),Z4120⟩,⟨Z1122,(R u101 Z2311 101),(R u120 Z3310 120),Z1122⟩,⟨Z1500,(R u57 Z2490 57),Z3783,Z1500⟩⟩,⟨⟨(R u91 Z538 91),(R u37 (R u1 Z1677 1) 37),Z2806,Z4028⟩,⟨Z808,Z2048,(R u121 Z3136 121),Z4142⟩,⟨(R u71 Z1171 71),Z2358,Z3385,(R u71 Z1171 71)⟩,⟨Z1517,(R Z2565 u58 58),Z3861,Z1517⟩⟩⟩,⟨⟨⟨Z287,Z1547,(R u60 Z2649 60),Z3915⟩,⟨Z653,(R (R Z1817 u67 67) u97 97),(R u120 Z2902 120),Z4072⟩,⟨(R u84 Z1009 84),Z2161,Z3204,(R u84 Z1009 84)⟩,⟨(R u57 Z1245 57),Z2382,Z3570,(R u57 Z1245 57)⟩⟩,⟨⟨Z334,(R u91 Z1586 91),(R u37 Z2706 37),Z3971⟩,⟨(R u71 Z740 71),(R u101 Z1895 101),(R u121 Z2935 121),Z4106⟩,⟨(R u81 Z1060 81),(R u44 Z2225 44),Z3259,(R u81 Z1060 81)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92),Z2435,Z3670,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92)⟩⟩,⟨⟨Z450,(R Z1632 u64 64),Z2784,Z4011⟩,⟨(R u76 Z791 76),(R u101 Z1941 101),(R u121 Z3039 121),Z4128⟩,⟨Z1128,Z2325,Z3322,Z1128⟩,⟨Z1504,(R u121 Z2525 121),Z3813,Z1504⟩⟩,⟨⟨(R u76 Z583 76),Z1728,(R u120 Z2833 120),Z4050⟩,⟨(R (R (R u81 Z859 81) u83 83) u89 89),Z2055,(R u121 Z3143 121),Z4148⟩,⟨Z1184,Z2365,Z3469,Z1184⟩,⟨Z1528,Z2588,Z3866,Z1528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z1536,Z2594,Z3876⟩,⟨(R (R (R u76 Z598 76) u92 92) u108 108),Z1752,(R u120 Z2841 120),Z4056⟩,⟨(R (R Z887 u17 17) u20 20),(R u57 Z2067 57),Z3166,Z4157⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2371,Z3506,(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z1556,Z2676,Z3929⟩,⟨Z700,(R Z1868 u108 108),(R u120 Z2909 120),Z4079⟩,⟨(R (R u84 (R Z1020 u83 83) 84) u92 92),Z2168,Z3209,(R (R u84 (R Z1020 u83 83) 84) u92 92)⟩,⟨(R Z1313 u58 58),Z2409,Z3615,(R Z1313 u58 58)⟩⟩,⟨⟨(R u71 Z366 71),(R u91 Z1592 91),(R u101 Z2742 101),Z3978⟩,⟨Z758,(R u37 Z1910 37),(R u121 Z2942 121),Z4113⟩,⟨Z1087,(R u60 (R u44 Z2237 44) 60),(R u120 Z3292 120),Z1087⟩,⟨Z1475,(R Z2482 u108 108),Z3756,Z1475⟩⟩,⟨⟨(R u76 Z478 76),(R Z1653 u92 92),(R u120 Z2793 120),Z4019⟩,⟨Z798,(R u37 (R u7 Z1974 7) 37),Z3105,Z4133⟩,⟨(R u7 Z1146 7),Z2341,Z3333,(R u7 Z1146 7)⟩,⟨Z1510,Z2545,Z3833,Z1510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1540,Z2641,Z3881⟩,⟨Z628,(R (R Z1763 u66 66) u97 97),(R u120 Z2888 120),Z4063⟩,⟨(R u81 Z897 81),(R u121 Z2096 121),(R Z3183 u58 58),(R u81 Z897 81)⟩,⟨(R u120 Z1223 120),Z2375,Z3548,(R u120 Z1223 120)⟩⟩,⟨⟨(R u71 Z320 71),Z1568,(R u84 Z2683 84),Z3962⟩,⟨(R u7 Z707 7),(R u37 Z1879 37),(R u57 Z2925 57),Z4089⟩,⟨Z1025,Z2214,(R (R Z3232 u59 59) u64 64),Z1025⟩,⟨(R (R Z1337 u89 89) u92 92),Z2415,Z3632,(R (R Z1337 u89 89) u92 92)⟩⟩,⟨⟨(R u71 Z370 71),(R u91 Z1598 91),Z2762,Z4002⟩,⟨Z774,(R u101 Z1933 101),(R u121 Z2979 121),Z4117⟩,⟨Z1117,(R u101 Z2304 101),(R u120 Z3304 120),Z1117⟩,⟨(R Z1496 u89 89),(R Z2486 u108 108),Z3776,(R Z1496 u89 89)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z1658 u92 92),Z2797,Z4025⟩,⟨(R u76 Z802 76),(R u101 (R u71 Z2000 71) 101),(R u57 Z3112 57),Z4139⟩,⟨(R u71 Z1163 71),Z2349,Z3352,(R u71 Z1163 71)⟩,⟨Z1514,Z2554,Z3858,Z1514⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z1544,(R Z2645 u83 83),Z3897⟩,⟨(R (R Z647 u69 69) u73 73),Z1799,(R u120 Z2899 120),Z4069⟩,⟨(R u84 Z905 84),(R Z2142 u58 58),Z3199,(R u84 Z905 84)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2379,Z3564,(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z1583,(R u120 (R u84 Z2692 84) 120),Z3968⟩,⟨(R u71 Z733 71),(R u101 Z1889 101),(R u121 Z2931 121),Z4103⟩,⟨Z1051,(R Z2219 u108 108),Z3239,Z1051⟩,⟨(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),Z2430,Z3663,(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92)⟩⟩,⟨⟨(R u1 Z396 1),(R Z1628 u64 64),(R u120 Z2780 120),Z4008⟩,⟨Z787,(R u101 Z1938 101),(R u121 Z3036 121),Z4121⟩,⟨Z1123,(R u101 Z2313 101),Z3317,Z1123⟩,⟨Z1501,(R u121 Z2516 121),Z3784,Z1501⟩⟩,⟨⟨(R u76 Z573 76),Z1712,Z2824,Z4029⟩,⟨(R u81 (R u65 Z843 65) 81),(R u120 Z2051 120),(R u121 Z3137 121),Z4145⟩,⟨(R u71 Z1175 71),Z2359,Z3388,(R u71 Z1175 71)⟩,⟨Z1518,(R Z2566 u58 58),Z3862,Z1518⟩⟩⟩,⟨⟨⟨Z293,Z1549,Z2650,Z3918⟩,⟨Z665,Z1818,(R u120 Z2903 120),Z4073⟩,⟨(R u84 Z1012 84),(R Z2164 u108 108),Z3205,(R u84 Z1012 84)⟩,⟨Z1288,Z2388,Z3589,Z1288⟩⟩,⟨⟨(R u7 Z340 7),Z1588,(R u37 Z2716 37),Z3972⟩,⟨(R u71 Z742 71),(R u101 Z1896 101),(R u121 Z2936 121),Z4107⟩,⟨(R u81 Z1062 81),(R u60 (R u44 Z2226 44) 60),Z3260,(R u81 Z1062 81)⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u92 92),Z2463,Z3691,(R (R u91 (R Z1392 u83 83) 91) u92 92)⟩⟩,⟨⟨Z457,Z1634,Z2788,Z4012⟩,⟨Z794,Z1958,(R u121 (R u91 Z3040 91) 121),Z4129⟩,⟨(R u7 Z1132 7),Z2329,Z3324,(R u7 Z1132 7)⟩,⟨Z1505,(R u121 (R u81 Z2529 81) 121),Z3820,Z1505⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z1731,(R u120 Z2834 120),Z4051⟩,⟨Z864,(R u120 Z2056 120),(R u121 Z3144 121),Z4151⟩,⟨Z1196,Z2366,Z3472,Z1196⟩,⟨Z1530,Z2589,Z3868,Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z1537,(R Z2615 u59 59),Z3877⟩,⟨Z599,Z1755,Z2858,Z4057⟩,⟨(R u84 (R u81 Z891 81) 84),(R u57 Z2076 57),(R (R Z3179 u58 58) u64 64),Z4160⟩,⟨(R u84 Z1219 84),Z2372,Z3519,(R u84 Z1219 84)⟩⟩,⟨⟨(R u7 Z315 7),Z1557,(R u84 Z2677 84),Z3935⟩,⟨Z701,(R Z1869 u108 108),(R u120 Z2910 120),Z4082⟩,⟨(R (R u84 (R Z1021 u83 83) 84) u92 92),(R Z2169 u108 108),Z3210,(R (R u84 (R Z1021 u83 83) 84) u92 92)⟩,⟨(R Z1314 u58 58),Z2411,Z3616,(R Z1314 u58 58)⟩⟩,⟨⟨(R u71 Z367 71),Z1594,Z2748,Z3979⟩,⟨Z761,(R u37 Z1911 37),(R u121 (R Z2945 u89 89) 121),Z4114⟩,⟨Z1091,(R u60 (R u44 Z2240 44) 60),Z3293,Z1091⟩,⟨Z1482,(R Z2483 u108 108),Z3757,Z1482⟩⟩,⟨⟨(R u76 Z479 76),(R Z1654 u92 92),(R u120 Z2794 120),Z4022⟩,⟨Z799,(R u101 (R u71 Z1988 71) 101),(R u57 Z3106 57),Z4134⟩,⟨(R u7 Z1148 7),Z2343,Z3335,(R u7 Z1148 7)⟩,⟨Z1511,Z2547,Z3835,Z1511⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1541,(R Z2642 u83 83),Z3882⟩,⟨Z635,Z1765,(R u120 Z2889 120),Z4064⟩,⟨(R u81 Z899 81),(R u121 Z2102 121),(R (R Z3184 u58 58) u64 64),(R u81 Z899 81)⟩,⟨(R u120 Z1224 120),Z2376,Z3550,(R u120 Z1224 120)⟩⟩,⟨⟨(R u71 Z321 71),(R u91 Z1580 91),(R u120 Z2685 120),Z3964⟩,⟨(R u7 Z713 7),(R u37 Z1880 37),(R u57 Z2927 57),Z4093⟩,⟨Z1032,Z2216,(R (R Z3233 u59 59) u64 64),Z1032⟩,⟨(R (R Z1338 u89 89) u92 92),Z2418,Z3644,(R (R Z1338 u89 89) u92 92)⟩⟩,⟨⟨Z386,Z1603,Z2770,Z4005⟩,⟨Z778,(R u101 Z1934 101),(R u121 Z2980 121),Z4118⟩,⟨Z1120,(R u101 Z2307 101),(R u120 Z3305 120),Z1120⟩,⟨(R Z1498 u89 89),(R Z2487 u108 108),Z3778,(R Z1498 u89 89)⟩⟩,⟨⟨(R u76 Z526 76),(R u37 (R u1 Z1666 1) 37),Z2799,Z4026⟩,⟨(R u76 Z803 76),Z2011,(R u57 Z3118 57),Z4140⟩,⟨(R u71 Z1165 71),Z2351,Z3382,(R u71 Z1165 71)⟩,⟨Z1515,(R Z2562 u58 58),Z3859,Z1515⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z1545,(R Z2646 u83 83),Z3901⟩,⟨(R (R Z651 u69 69) u73 73),(R (R Z1813 u67 67) u97 97),(R u120 Z2900 120),Z4070⟩,⟨(R (R (R Z938 u17 17) u20 20) u27 27),Z2148,Z3200,(R (R (R Z938 u17 17) u20 20) u27 27)⟩,⟨(R u120 Z1228 120),Z2380,Z3566,(R u120 Z1228 120)⟩⟩,⟨⟨(R u71 Z332 71),(R u91 Z1584 91),Z2700,Z3969⟩,⟨(R u71 Z736 71),(R u101 Z1891 101),(R u121 Z2932 121),Z4104⟩,⟨(R u81 Z1054 81),(R Z2220 u108 108),Z3247,(R u81 Z1054 81)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92),Z2432,Z3665,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92)⟩⟩,⟨⟨Z440,(R Z1629 u64 64),(R u120 Z2781 120),Z4009⟩,⟨Z788,(R u101 Z1939 101),(R u121 Z3037 121),Z4122⟩,⟨Z1124,(R u101 Z2316 101),Z3319,Z1124⟩,⟨Z1502,(R u121 Z2519 121),Z3787,Z1502⟩⟩,⟨⟨(R u76 Z574 76),Z1724,(R Z2829 u56 56),Z4032⟩,⟨(R u81 (R u65 Z847 65) 81),Z2052,(R u121 Z3138 121),Z4146⟩,⟨(R Z1177 u83 83),Z2361,Z3390,(R Z1177 u83 83)⟩,⟨Z1519,Z2584,Z3863,Z1519⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z1551,(R u60 Z2655 60),Z3921⟩,⟨Z696,(R u44 Z1829 44),(R u120 Z2906 120),Z4074⟩,⟨(R (R u84 (R Z1017 u83 83) 84) u92 92),(R Z2165 u108 108),Z3206,(R (R u84 (R Z1017 u83 83) 84) u92 92)⟩,⟨Z1296,Z2394,Z3596,Z1296⟩⟩,⟨⟨(R u7 Z342 7),Z1589,(R u101 Z2729 101),Z3973⟩,⟨(R u71 Z746 71),(R u101 Z1901 101),(R u121 Z2937 121),Z4108⟩,⟨(R u81 Z1067 81),(R u60 (R u44 Z2229 44) 60),Z3261,(R u81 Z1067 81)⟩,⟨(R u60 Z1407 60),Z2465,Z3710,(R u60 Z1407 60)⟩⟩,⟨⟨Z459,Z1635,(R u120 Z2790 120),Z4015⟩,⟨(R u76 Z795 76),(R u37 (R u7 Z1962 7) 37),(R u121 (R u91 Z3041 91) 121),Z4130⟩,⟨(R u7 Z1135 7),Z2332,Z3325,(R u7 Z1135 7)⟩,⟨Z1506,(R u121 (R u81 Z2532 81) 121),Z3823,Z1506⟩⟩,⟨⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z1734,(R u120 Z2836 120),Z4053⟩,⟨Z881,(R u120 Z2057 120),(R u121 Z3149 121),Z4152⟩,⟨(R (R Z1205 u20 20) u56 56),Z2367,Z3488,(R (R Z1205 u20 20) u56 56)⟩,⟨Z1533,Z2590,Z3873,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z1538,(R Z2616 u59 59),Z3879⟩,⟨Z602,(R (R Z1760 u66 66) u97 97),(R u120 Z2886 120),Z4058⟩,⟨(R u84 (R u81 Z892 81) 84),(R u57 Z2080 57),(R (R Z3180 u58 58) u64 64),Z4161⟩,⟨(R u84 Z1220 84),Z2373,Z3524,(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z316 7),Z1562,(R u120 Z2679 120),Z3937⟩,⟨Z703,(R Z1870 u108 108),(R u120 Z2911 120),Z4085⟩,⟨(R (R u84 Z1022 84) u92 92),Z2170,Z3211,(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R Z1335 u89 89) u92 92),Z2412,Z3619,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨(R u71 Z368 71),Z1595,Z2753,Z3999⟩,⟨Z768,(R u37 Z1913 37),(R u121 Z2977 121),Z4115⟩,⟨Z1106,(R u37 Z2278 37),(R u120 Z3298 120),Z1106⟩,⟨(R Z1494 u89 89),(R Z2484 u108 108),Z3763,(R Z1494 u89 89)⟩⟩,⟨⟨(R u76 Z482 76),(R Z1655 u92 92),(R u120 Z2795 120),Z4023⟩,⟨Z800,(R u101 (R u71 Z1997 71) 101),(R u57 Z3110 57),Z4135⟩,⟨(R u7 Z1149 7),Z2345,Z3339,(R u7 Z1149 7)⟩,⟨Z1512,Z2548,Z3841,Z1512⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z1542,(R Z2643 u83 83),Z3883⟩,⟨Z641,Z1773,(R u120 Z2896 120),Z4067⟩,⟨(R u84 Z901 84),Z2117,Z3193,(R u84 Z901 84)⟩,⟨(R u84 Z1225 84),Z2377,Z3551,(R u84 Z1225 84)⟩⟩,⟨⟨(R u71 Z322 71),Z1581,(R u120 (R u84 Z2686 84) 120),Z3965⟩,⟨(R u7 Z714 7),(R u37 Z1885 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4099⟩,⟨(R (R Z1046 u5 5) u17 17),(R Z2217 u108 108),(R (R Z3234 u59 59) u64 64),(R (R Z1046 u5 5) u17 17)⟩,⟨(R Z1339 u89 89),Z2420,Z3658,(R Z1339 u89 89)⟩⟩,⟨⟨(R u1 Z392 1),Z1606,Z2771,Z4006⟩,⟨(R Z780 u12 12),(R u101 Z1936 101),(R u121 Z2981 121),Z4119⟩,⟨Z1121,(R u101 Z2310 101),Z3306,Z1121⟩,⟨(R Z1499 u89 89),Z2488,Z3780,(R Z1499 u89 89)⟩⟩,⟨⟨(R u91 (R u76 Z529 76) 91),(R u37 (R u1 Z1672 1) 37),Z2804,Z4027⟩,⟨Z804,(R Z2032 u56 56),(R u121 Z3132 121),Z4141⟩,⟨(R u71 Z1169 71),Z2356,Z3384,(R u71 Z1169 71)⟩,⟨Z1516,(R Z2563 u58 58),Z3860,Z1516⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z1546,Z2647,Z3907⟩,⟨Z652,(R (R Z1814 u67 67) u97 97),(R u120 Z2901 120),Z4071⟩,⟨(R u84 Z1008 84),Z2150,Z3201,(R u84 Z1008 84)⟩,⟨(R u57 Z1242 57),Z2381,Z3568,(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u91 Z1585 91),(R u37 Z2703 37),Z3970⟩,⟨(R u71 Z739 71),(R u101 Z1892 101),(R u121 Z2933 121),Z4105⟩,⟨Z1058,(R Z2221 u108 108),Z3258,Z1058⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),Z2434,Z3666,(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩⟩,⟨⟨Z446,(R Z1631 u64 64),(R u120 Z2783 120),Z4010⟩,⟨(R u76 Z790 76),(R u101 Z1940 101),(R u121 (R u91 Z3038 91) 121),Z4123⟩,⟨Z1125,(R u101 Z2317 101),Z3321,Z1125⟩,⟨Z1503,(R u121 (R u81 Z2523 81) 121),Z3810,Z1503⟩⟩,⟨⟨(R u76 Z577 76),Z1726,(R Z2830 u56 56),Z4033⟩,⟨(R u81 (R u65 Z856 65) 81),(R u120 Z2054 120),(R u121 Z3142 121),Z4147⟩,⟨Z1182,Z2362,Z3412,Z1182⟩,⟨Z1520,Z2586,Z3864,Z1520⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z1552,(R u60 Z2661 60),Z3923⟩,⟨Z698,Z1841,(R u120 Z2907 120),Z4077⟩,⟨(R (R u84 (R Z1018 u83 83) 84) u92 92),(R Z2166 u108 108),Z3207,(R (R u84 (R Z1018 u83 83) 84) u92 92)⟩,⟨(R Z1310 u58 58),Z2401,Z3613,(R Z1310 u58 58)⟩⟩,⟨⟨(R u71 Z361 71),(R u91 Z1590 91),(R u101 Z2734 101),Z3974⟩,⟨(R u71 Z748 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 Z2939 121),Z4109⟩,⟨(R Z1073 u69 69),(R u60 (R u44 Z2231 44) 60),Z3262,(R Z1073 u69 69)⟩,⟨Z1469,Z2471,Z3746,Z1469⟩⟩,⟨⟨Z460,Z1641,(R u120 Z2791 120),Z4016⟩,⟨(R u76 Z796 76),(R u37 (R u7 Z1971 7) 37),(R u60 (R u44 Z3072 44) 60),Z4131⟩,⟨(R u7 Z1139 7),Z2335,Z3328,(R u7 Z1139 7)⟩,⟨Z1507,Z2541,Z3825,Z1507⟩⟩,⟨⟨(R (R (R u76 Z596 76) u92 92) u108 108),Z1749,(R u120 Z2837 120),Z4054⟩,⟨Z882,Z2059,(R u121 Z3150 121),Z4153⟩,⟨(R u84 Z1209 84),Z2368,Z3500,(R u84 Z1209 84)⟩,⟨Z1534,Z2591,Z3874,Z1534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305169 ok2305169)
