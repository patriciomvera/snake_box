import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s1723844 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 101716705222821) (lf 6107603027) (lf 3375401)) (node (lf 10134659219) (lf 3557187619) (lf 139103053717661) (lf 3440993)) (node (lf 10404368998033204142098) (lf 35738221977645) (lf 7449960491) (lf 1409068)) (node (lf 7084274890716363292816) (lf 96718788228420168508112928) (lf 1007707) (lf 7084274890716363292816))) (node (node (lf 11074183301) (lf 26941055131685) (lf 118761551593620) (lf 3408183)) (node (lf 46732801122309) (lf 101167217803412) (lf 106390194929471084095537184) (lf 3359091)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 139104127639725) (lf 125357748158536)) (node (lf 55528357404707) (lf 125908377182341) (lf 8255299679) (lf 55528357404707))) (node (node (lf 756688309946753156) (lf 7449468971) (lf 6241869907) (lf 3211591)) (node (lf 7822230220957885309074) (lf 31339638497305) (lf 107598678076771388835266596) (lf 3441023)) (node (lf 12819112095) (lf 9298023808194401697948) (lf 16040960209) (lf 12819112095)) (node (lf 125906229436579) (lf 1044953874766045380) (lf 3350935) (lf 125906229436579))) (node (node (lf 11678236816) (lf 35737416572945) (lf 68725718556749) (lf 3342673)) (node (lf 84628054252200188107210760) (lf 104466222637226) (lf 7047258153) (lf 116558702215196)) (node (lf 53328528744465) (lf 516143) (lf 679987) (lf 53328528744465)) (node (lf 3154452519) (lf 14832771277) (lf 3277079) (lf 3154452519)))) (node (node (node (lf 10872832132) (lf 8560118009301034123400) (lf 51132995625029) (lf 3522857)) (node (lf 29138736029715) (lf 417811) (lf 9298154428528259072156) (lf 3375461)) (node (lf 120409073885339) (lf 68723839311917) (lf 1941613) (lf 102266661453876)) (node (lf 2617548835) (lf 869299194036617376) (lf 2072701) (lf 2617548835))) (node (node (lf 1122313) (lf 103915728511141) (lf 53332287332377) (lf 3359035)) (node (lf 99516339626131) (lf 1396149973103820822) (lf 1013431976446263456) (lf 3187075)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 16980484301) (lf 125358553464916)) (node (lf 55528357437477) (lf 1026937276964839556) (lf 8658067521) (lf 55528357437477))) (node (node (lf 24740957921293) (lf 12819226795) (lf 14967087323) (lf 3457353)) (node (lf 1677910035) (lf 12953526453) (lf 129757943210148) (lf 92369177608216)) (node (lf 14966579351) (lf 4362592315) (lf 130857723101360) (lf 14966579351)) (node (lf 125906229469349) (lf 1794253) (lf 3522821) (lf 125906229469349))) (node (node (lf 5435957257) (lf 11879702701) (lf 123709890977949) (lf 3391829)) (node (lf 101715631349897) (lf 104466155389082) (lf 15638241481) (lf 138548935098396)) (node (lf 88521357631641) (lf 105565935485086) (lf 8389566517) (lf 88521357631641)) (node (lf 385063) (lf 15906611405) (lf 3490073) (lf 385063)))) (node (node (node (lf 1409392645) (lf 58827831877675) (lf 102762974726248130400632852) (lf 3309873)) (node (lf 29139004497941) (lf 93091568025198314593337380) (lf 6510338079) (lf 3506533)) (node (lf 51129237069845) (lf 68723570810909) (lf 68726792429645) (lf 123157382692916)) (node (lf 11208532131) (lf 55530505183301) (lf 114852675792889672121417788) (lf 11208532131))) (node (node (lf 40133852274697) (lf 8707709976289488486540) (lf 14564368585) (lf 3350935)) (node (lf 99516339658901) (lf 4362543157) (lf 811043) (lf 3416479)) (node (lf 6375612447) (lf 106115557073053) (lf 139104127393965) (lf 2064508)) (node (lf 29140078338053) (lf 40136939708425) (lf 3187075) (lf 29140078338053))) (node (node (lf 112711552966797) (lf 16040583343) (lf 68725987057755) (lf 3195211)) (node (lf 1253401) (lf 12953526425) (lf 7449894951) (lf 116558433779736)) (node (lf 35736342749209) (lf 532543) (lf 958563) (lf 35736342749209)) (node (lf 125905692565637) (lf 5436448837) (lf 3211535) (lf 125905692565637))) (node (node (lf 11879456905) (lf 12953460909) (lf 123709890928845) (lf 3539285)) (node (lf 7969822190145161576596) (lf 35738222026781) (lf 1908937) (lf 116559507521576)) (node (lf 88521223381137) (lf 35738356228129) (lf 1908953) (lf 88521223381137)) (node (lf 57727112241189) (lf 53331750395977) (lf 3277083) (lf 57727112241189)))) (node (node (node (lf 78582687194285503361908741) (lf 129205167038635) (lf 121510599237781) (lf 3473717)) (node (lf 46732801155093) (lf 93091568025198314593222676) (lf 1843297) (lf 3359083)) (node (lf 88521223397517) (lf 106115557187757) (lf 13429720636300764741676) (lf 116561118134336)) (node (lf 24741763391523) (lf 55531042021381) (lf 16980476092) (lf 24741763391523))) (node (node (lf 110512261111941) (lf 3288719403) (lf 14564270233) (lf 3506497)) (node (lf 99516339626117) (lf 4362543129) (lf 107598678076773038304280644) (lf 3539325)) (node (lf 6375596055) (lf 139100905971885) (lf 7449960495) (lf 6375596055)) (node (lf 88255274378863047984037892) (lf 99135754527527676485877768) (lf 3260675) (lf 88255274378863047984037892))) (node (node (lf 148437157003280) (lf 35737416622121) (lf 68725987057749) (lf 3342667)) (node (lf 48930482233367) (lf 94905178124558541550665770) (lf 1612345847780524070) (lf 92369446043676)) (node (lf 53328528777241) (lf 4228341791) (lf 1007699) (lf 53328528777241)) (node (lf 8412526037914533249156) (lf 6241755205) (lf 3326223) (lf 8412526037914533249156))) (node (node (lf 1812111379) (lf 12953460881) (lf 123709890863261) (lf 3318163)) (node (lf 1269787) (lf 68723570860085) (lf 1925227) (lf 138549740404776)) (node (lf 123708011454621) (lf 96718788228421268288241712) (lf 8389615723) (lf 123708011454621)) (node (lf 89464347826474012186542088) (lf 15101206729) (lf 3522847) (lf 89464347826474012186542088))))) (node (node (node (node (lf 1204357) (lf 101716168319113) (lf 5704933395) (lf 3408169)) (node (lf 10403094675) (lf 3557187603) (lf 139103053652125) (lf 3490145)) (node (lf 10404369013426501148690) (lf 35738221977629) (lf 109412288176133265261609002) (lf 123156845821996)) (node (lf 8264866511433774596240) (lf 869299194305118384) (lf 1007675) (lf 8264866511433774596240))) (node (node (lf 13221666949) (lf 59926403964965) (lf 120960574849172) (lf 3424567)) (node (lf 83417800140907063963435012) (lf 103366241058964) (lf 106390194929469984315408416) (lf 3391859)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 16980484325) (lf 138551887888456)) (node (lf 55528894275619) (lf 1026937276964864197) (lf 1720445434587889726) (lf 55528894275619))) (node (node (lf 900803498022609028) (lf 7449468967) (lf 6376087635) (lf 3227975)) (node (lf 7822230218758660702340) (lf 35737953443865) (lf 107598678076773038304034852) (lf 3473791)) (node (lf 14966595743) (lf 9298010295745849426076) (lf 15638077617) (lf 14966595743)) (node (lf 99517413531813) (lf 1044953874296242312) (lf 3449251) (lf 99517413531813))) (node (node (lf 5435957261) (lf 11215841098488869093392) (lf 68725718556701) (lf 3195219)) (node (lf 84628054252200188107194376) (lf 104466222637210) (lf 7047028777) (lf 1277980)) (node (lf 53330676293657) (lf 516127) (lf 13651140117477859147826) (lf 53330676293657)) (node (lf 335911) (lf 15906513101) (lf 3375385) (lf 335911)))) (node (node (node (lf 1089541) (lf 8560118009301034107016) (lf 46734814781461) (lf 3260715)) (node (lf 46730922074131) (lf 3959840787) (lf 9298167940976408625308) (lf 3391845)) (node (lf 120409073868947) (lf 68723839311901) (lf 68726792478821) (lf 109963242962996)) (node (lf 2885984291) (lf 869298094524989600) (lf 114852675792889672658419804) (lf 2885984291))) (node (node (lf 22541666164741) (lf 130303739076749) (lf 48933972287513) (lf 3391803)) (node (lf 117108525670547) (lf 1396146674166186006) (lf 1013430876934635680) (lf 3219847)) (node (lf 2214846491) (lf 106115557138605) (lf 16980484269) (lf 138552693194836)) (node (lf 29139809902597) (lf 21878079559) (lf 8657838145) (lf 29139809902597))) (node (node (lf 24740957888517) (lf 16040452267) (lf 122060556427418) (lf 3490121)) (node (lf 2080579607) (lf 12416622761) (lf 127558718357668) (lf 94568200896536)) (node (lf 1318945) (lf 4362592315) (lf 130857454665904) (lf 1318945)) (node (lf 125905424130181) (lf 1925325) (lf 3547567) (lf 125905424130181))) (node (node (lf 5436219409) (lf 12953460911) (lf 139103053766869) (lf 3424597)) (node (lf 119307817394313) (lf 1548349) (lf 15638241449) (lf 94569274638376)) (node (lf 106113677910173) (lf 105015844126878) (lf 7852564565) (lf 106113677910173)) (node (lf 11678310562) (lf 14832738445) (lf 3522841) (lf 11678310562)))) (node (node (node (lf 2483200005) (lf 10994736874783114616866) (lf 102762974708232082422267924) (lf 3375413)) (node (lf 46731190542357) (lf 93091568025198314593337364) (lf 1576312652513886238) (lf 3539301)) (node (lf 85837127663781805736280084) (lf 68723570745373) (lf 68726792429613) (lf 125356405981236)) (node (lf 11476967587) (lf 55531042054213) (lf 114852565098911132447113276) (lf 11476967587))) (node (node (lf 40134926082057) (lf 8707709974640019669132) (lf 14564368537) (lf 3375425)) (node (lf 117108525703317) (lf 3825639465) (lf 1876069) (lf 3441021)) (node (lf 2080595991) (lf 139101174472877) (lf 9298226494919463764140) (lf 125359358771296)) (node (lf 55528894341157) (lf 44535120437257) (lf 3195139) (lf 55528894341157))) (node (node (lf 918820095555379332) (lf 1450033) (lf 68725718605909) (lf 3244363)) (node (lf 18143619768341) (lf 12416524441) (lf 7449665575) (lf 1245208)) (node (lf 53328528793625) (lf 4362592303) (lf 958547) (lf 53328528793625)) (node (lf 125906229436549) (lf 6241787981) (lf 3244303) (lf 125906229436549))) (node (node (lf 14026940553) (lf 11879686289) (lf 139103322218709) (lf 3359067)) (node (lf 7969822186296669536392) (lf 68723839311931) (lf 1908905) (lf 1376296)) (node (lf 106113677893785) (lf 35738356162593) (lf 1777849) (lf 106113677893785)) (node (lf 26940786647049) (lf 53331750363153) (lf 3326235) (lf 26940786647049)))) (node (node (node (lf 10000343173) (lf 1053937981860438178) (lf 119311307415701) (lf 3506485)) (node (lf 29139004465157) (lf 103916265447589) (lf 53332690051153) (lf 3309933)) (node (lf 121506840682651) (lf 106115557187741) (lf 15906726117) (lf 1572928)) (node (lf 29139809902627) (lf 11953940561512800755716) (lf 16980345020) (lf 29139809902627))) (node (node (lf 92919001391241) (lf 3288719399) (lf 1008925627771322520) (lf 3522881)) (node (lf 117110136348821) (lf 3825541145) (lf 107598678076773038304280612) (lf 3359103)) (node (lf 86441664369572614550798358) (lf 139100905971869) (lf 909359) (lf 86441664369572614550798358)) (node (lf 99517145063587) (lf 99135754527527676485861384) (lf 3285391) (lf 99517145063587))) (node (node (lf 1302673) (lf 35737416605737) (lf 53332555767837) (lf 3457357)) (node (lf 31337759301641) (lf 94905178124558541550665754) (lf 1612349146315407398) (lf 94568469331996)) (node (lf 35736342732817) (lf 516155) (lf 1007667) (lf 35736342732817)) (node (lf 8412526040113757855876) (lf 7315628109) (lf 3358995) (lf 8412526040113757855876))) (node (node (lf 3422724115) (lf 7084346957107568115856) (lf 139103322218653) (lf 3342687)) (node (lf 32437673631771) (lf 33539064438813) (lf 7449976939) (lf 98967589650476)) (node (lf 106113677861009) (lf 96718788228421268288241696) (lf 8389615707) (lf 106113677861009)) (node (lf 89464347826477860678582280) (lf 14027399313) (lf 3178785) (lf 89464347826477860678582280))))) (node (node (node (node (lf 1335429) (lf 101716705222793) (lf 1522266157712302098) (lf 3424553)) (node (lf 84672462880915) (lf 483379) (lf 8265136760400524181660) (lf 3514795)) (node (lf 102815008792731) (lf 68723839311925) (lf 16040960235) (lf 125355869110316)) (node (lf 8265006124671624741008) (lf 869299194305118368) (lf 8255266875) (lf 8265006124671624741008))) (node (node (lf 13221798021) (lf 33538393350181) (lf 1777753) (lf 3473719)) (node (lf 86321931657363) (lf 846777897163456660) (lf 123709622460577) (lf 3252619)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 15906676941) (lf 1736788)) (node (lf 29140078370853) (lf 954875284611965060) (lf 1720445434587758654) (lf 29140078370853))) (node (node (lf 900812294115631236) (lf 12819243183) (lf 6376087579) (lf 3342663)) (node (lf 7822230220957885309060) (lf 106115288703145) (lf 130307497435301) (lf 3539327)) (node (lf 12819095707) (lf 9298023808193998979228) (lf 130857723298000) (lf 12819095707)) (node (lf 95119098552453) (lf 1044953874766045320) (lf 3482023) (lf 95119098552453))) (node (node (lf 2214731785) (lf 97318524526761) (lf 105180088500219139439820828) (lf 3277139)) (node (lf 119307817394327) (lf 855787295844155546) (lf 57731139051561) (lf 123155772080156)) (node (lf 53330676293649) (lf 106115691405487) (lf 8389566565) (lf 53330676293649)) (node (lf 3154436131) (lf 14832738501) (lf 3408153) (lf 3154436131)))) (node (node (node (lf 2483101701) (lf 32438747504683) (lf 102762974726248130400632900) (lf 3309867)) (node (lf 29139004465171) (lf 1482805) (lf 1826911) (lf 3424613)) (node (lf 1286173) (lf 33538661785629) (lf 59930565189677) (lf 116560312827956)) (node (lf 2886000675) (lf 1613893) (lf 114852675792889672658419772) (lf 2886000675))) (node (node (lf 40133852209157) (lf 6936768500368374268044) (lf 53332287234073) (lf 3440955)) (node (lf 117110136283283) (lf 1396149973103722518) (lf 827491) (lf 3375485)) (node (lf 2214846487) (lf 106115557138589) (lf 15906480301) (lf 1835104)) (node (lf 55528894308389) (lf 1646665) (lf 70926889394241) (lf 55528894308389))) (node (node (lf 95118293082253) (lf 12819226791) (lf 1810525) (lf 3539273)) (node (lf 1252017190694215698) (lf 12416622745) (lf 1062977070777794724) (lf 98966247473176)) (node (lf 18144022470681) (lf 4362592303) (lf 129757943038128) (lf 18144022470681)) (node (lf 99517413499013) (lf 1925339) (lf 3178761) (lf 99517413499013))) (node (node (lf 10805715085) (lf 11879686313) (lf 121510733455517) (lf 3473749)) (node (lf 119309428072601) (lf 35738222026805) (lf 15638241481) (lf 98967321215016)) (node (lf 106113677910169) (lf 1581121) (lf 7852564533) (lf 106113677910169)) (node (lf 1384489) (lf 15906480269) (lf 3195163) (lf 1384489)))) (node (node (node (lf 4630683653) (lf 102816082665643) (lf 102762974726248130400518164) (lf 3391797)) (node (lf 29138736029701) (lf 93091568007182266614972436) (lf 15034212510) (lf 3359079)) (node (lf 85837127663781805736230924) (lf 95509714816837451367415836) (lf 59930162339885) (lf 138550545711156)) (node (lf 93469629776035) (lf 55530236715013) (lf 114852675792886373586534460) (lf 93469629776035))) (node (node (lf 9740205152083120300036) (lf 8707709976289488437388) (lf 15101272265) (lf 3408193)) (node (lf 99516071190661) (lf 3825639449) (lf 59930162520101) (lf 3473789)) (node (lf 6375596059) (lf 139101174472861) (lf 1957999) (lf 138553498501216)) (node (lf 55528357404677) (lf 99135754527527676485877828) (lf 3227907) (lf 55528357404677))) (node (node (lf 253969) (lf 26941189365801) (lf 68725718605853) (lf 3260747)) (node (lf 13745439023113) (lf 864792845361676440) (lf 1612349146718289990) (lf 125354526933016)) (node (lf 53330676293663) (lf 4362592287) (lf 958515) (lf 53330676293663)) (node (lf 8412526040113757855906) (lf 7315529805) (lf 3260687) (lf 8412526040113757855906))) (node (node (lf 11879587985) (lf 12953460905) (lf 123709890928797) (lf 3277149)) (node (lf 7969822190145161576584) (lf 33539064504365) (lf 15638012073) (lf 123156577386536)) (node (lf 123705863938201) (lf 35738222010401) (lf 15571026104) (lf 123705863938201)) (node (lf 89462576903014139050622984) (lf 1513254010118275088) (lf 3490077) (lf 89462576903014139050622984)))) (node (node (node (lf 11074084997) (lf 1053944579064422562) (lf 120960776315076) (lf 3522869)) (node (lf 46731190509573) (lf 103366442524836) (lf 53332690051105) (lf 3285391)) (node (lf 86322065875085) (lf 139101174472891) (lf 16980484331) (lf 1638472)) (node (lf 55528088969251) (lf 117111747322053) (lf 139104060407996) (lf 55528088969251))) (node (node (lf 110511187435657) (lf 7449485359) (lf 1794139) (lf 3547567)) (node (lf 117110136283269) (lf 35737953542185) (lf 107598382910851810972958756) (lf 3383707)) (node (lf 10805829787) (lf 139100905906333) (lf 16040943791) (lf 10805829787)) (node (lf 99517413499043) (lf 119311039013061) (lf 3293443) (lf 99517413499043))) (node (node (lf 1433745) (lf 26941055115281) (lf 68725987057741) (lf 3178833)) (node (lf 84628054252200188107210772) (lf 105016045559963) (lf 1908841) (lf 98966515908636)) (node (lf 53330676293661) (lf 4228341807) (lf 811091) (lf 53330676293661)) (node (lf 1368103) (lf 100344827939109294114897932) (lf 3195157) (lf 1368103))) (node (node (lf 1812127763) (lf 434227) (lf 139103053717709) (lf 3375457)) (node (lf 32437539397651) (lf 68723570860077) (lf 7315742819) (lf 109962706092076)) (node (lf 123708011454617) (lf 96718788228421268288176160) (lf 8389615675) (lf 123708011454617)) (node (lf 89464347826477860678565896) (lf 15101206673) (lf 3359011) (lf 89464347826477860678565896))))) (node (node (node (node (lf 1335443) (lf 8560118009301034123428) (lf 1744981) (lf 3457321)) (node (lf 1220629) (lf 417827) (lf 9298167940976811344028) (lf 3539297)) (node (lf 102814874558611) (lf 35738221912093) (lf 130857723322538) (lf 138550008840236)) (node (lf 1335331) (lf 869299194305052832) (lf 8255135803) (lf 1335331))) (node (node (lf 7231862348606289805445) (lf 90673421238059478307602444) (lf 53332287332425) (lf 3522871)) (node (lf 99516071190675) (lf 1396149973103820838) (lf 1013431976714764496) (lf 3449251)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 15906676909) (lf 123159530176596)) (node (lf 24741763391493) (lf 1026932878649892996) (lf 8658067553) (lf 24741763391493))) (node (node (lf 1155085) (lf 16040468655) (lf 104576584825608357357961242) (lf 3424585)) (node (lf 1237015) (lf 106115288703129) (lf 129757943210180) (lf 85772107743256)) (node (lf 12819095703) (lf 1564735) (lf 130857723297968) (lf 12819095703)) (node (lf 99517145063557) (lf 181426532859980) (lf 3514795) (lf 99517145063557))) (node (node (lf 3288473609) (lf 106114751783085) (lf 139103322218715) (lf 3375445)) (node (lf 119307280507017) (lf 103366643761306) (lf 1908965) (lf 125354795368476)) (node (lf 87046200935750735069642768) (lf 106115691405471) (lf 8389566549) (lf 87046200935750735069642768)) (node (lf 319523) (lf 15906480325) (lf 3424537) (lf 319523)))) (node (node (node (lf 4630585349) (lf 32438613270563) (lf 102762089264516544363790356) (lf 3522861)) (node (lf 46732801122323) (lf 93089501971846011145191444) (lf 6510338139) (lf 3457381)) (node (lf 18143888236565) (lf 68723570810925) (lf 68726792478765) (lf 1474612)) (node (lf 87650737709102135901454371) (lf 46734412161093) (lf 114852675792889672658288700) (lf 87650737709102135901454371))) (node (node (lf 22541666230281) (lf 8707709976289488486564) (lf 15101272277) (lf 3277117)) (node (lf 86321931657349) (lf 1515577) (lf 6778806307) (lf 3391869)) (node (lf 4228128799) (lf 139101174472885) (lf 139104127590573) (lf 1867876)) (node (lf 55528088969221) (lf 44535120453701) (lf 3162371) (lf 55528088969221))) (node (node (lf 95118293049477) (lf 16040452263) (lf 53332555817045) (lf 3162443)) (node (lf 10604437650) (lf 12953526441) (lf 7449944103) (lf 109961363914776)) (node (lf 35736342749213) (lf 4362592287) (lf 1007733) (lf 35736342749213)) (node (lf 125906229502117) (lf 15705260236) (lf 3162383) (lf 125906229502117))) (node (node (lf 10805715081) (lf 106114751766673) (lf 139103053766813) (lf 3490133)) (node (lf 6789122479188201341064) (lf 35738222026797) (lf 15638241449) (lf 109962437656616)) (node (lf 123708011454623) (lf 35738356260921) (lf 7852433461) (lf 123708011454623)) (node (lf 26940786663461) (lf 1712209) (lf 3244315) (lf 26940786663461)))) (node (node (node (lf 4630814725) (lf 102815948431523) (lf 121510599237829) (lf 3424565)) (node (lf 46730922074117) (lf 93091568025196665124454420) (lf 14967062686) (lf 3457383)) (node (lf 88521223397525) (lf 106115557187765) (lf 68726792233005) (lf 1523770)) (node (lf 1351717) (lf 46734412128261) (lf 16980476124) (lf 1351717))) (node (node (lf 92919001325701) (lf 1433647) (lf 15101272217) (lf 3440961)) (node (lf 117110136316053) (lf 4362543145) (lf 59930162274341) (lf 3506557)) (node (lf 4228112407) (lf 103915996946589) (lf 909419) (lf 138553766936676)) (node (lf 55528894275589) (lf 99135754527523827993837576) (lf 3252619) (lf 55528894275589))) (node (node (lf 385055) (lf 35737416622125) (lf 53332555767885) (lf 3293515)) (node (lf 18143619768329) (lf 1531963) (lf 1612349146718289958) (lf 138548666662936)) (node (lf 35736342732825) (lf 4228341807) (lf 1007715) (lf 35736342732825)) (node (lf 8412490009117514285188) (lf 5436448781) (lf 3293455) (lf 8412490009117514285188))) (node (node (lf 1543675923) (lf 11879653521) (lf 139103322218701) (lf 3211615)) (node (lf 7969822190145161560200) (lf 33539064504349) (lf 15638012073) (lf 125355600674856)) (node (lf 106113677893777) (lf 96716463925156082222497824) (lf 1024123) (lf 106113677893777)) (node (lf 89464347826477860678582308) (lf 15101206733) (lf 3522845) (lf 89464347826477860678582308)))) (node (node (node (lf 13221568645) (lf 1417261) (lf 120960776315028) (lf 3359031)) (node (lf 46732801187861) (lf 103366442524820) (lf 53332690018337) (lf 3482023)) (node (lf 103914654638229) (lf 103916399665325) (lf 15906726061) (lf 123158724870216)) (node (lf 29140078338083) (lf 125908377215173) (lf 139104060407996) (lf 29140078338083))) (node (node (lf 110512261177481) (lf 4228243499) (lf 6376104027) (lf 3178821)) (node (lf 7822122132367603810436) (lf 35737953542169) (lf 107598678058756990325784612) (lf 3408255)) (node (lf 10805829783) (lf 7084401006900703232156) (lf 16040935598) (lf 10805829783)) (node (lf 125905692565667) (lf 119311039013001) (lf 3326211) (lf 125905692565667))) (node (node (lf 1433759) (lf 35737416605713) (lf 68725987057693) (lf 3211601)) (node (lf 84628054252196339615170568) (lf 105015911211163) (lf 7047258185) (lf 109961632350236)) (node (lf 35736342700049) (lf 4228341791) (lf 811059) (lf 35736342700049)) (node (lf 2751782947) (lf 14027432133) (lf 3211543) (lf 2751782947))) (node (node (lf 82814444134824463330082835) (lf 3959857203) (lf 121510330736797) (lf 3408225)) (node (lf 10404224882845128286226) (lf 68723570860061) (lf 7315742763) (lf 116559775957036)) (node (lf 123708011454609) (lf 96718788228421268019740704) (lf 1007723) (lf 123708011454609)) (node (lf 101716168335497) (lf 1008921229187940496) (lf 3178789) (lf 101716168335497))))))
set_option maxRecDepth 524288 in
private def p1723844 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x196c1ee43c78cae0f1a0c7c5fd031d04ee2fc813a80ff176c03f40598bae01622e4c5cf00b116f62e980588033172400c40018b7a00022dcc5b9000116fe2df80008fd715bc3f54553884e20721a4c2b70691102e2a9840a8eeb15943ba427789ea09da424c569109108762b4821c8467148411947cd850a1f32446c4ad09ad222e41e858e8fdf17842eac5d500b11e3623187ee8c530a0c14081ab0b6d173624983c70f1a19da2d9c5b30001091635e862880eb01d412242738d7a1732134c27304d20182444c1010b6b00042da85ee910f0b7c11647b78f6e0a4a442c3e907d608c23f1c7e30b1d220e36481ad0da922061f083e90a9117ee02c85cf0d5217ea43fc05d00b60daa39fc6bd0e7d1fbe2b48311013e1fba43ec5770b1d175634e85d490f706b4382487984fa200a43bc5770b4921d614a88738c0e07da205c55d081612fa30bc5770c2d21c62a5854d07d214141e7486f868e14d42d1486d87ca0f841e0486b8366069437b474787961d1a245c5590819121e24583c9090d1fbe14986178c2e1fbc2c7427784ee00fc10448698d66162a433c5770b4e16922d7c6a90b5e0002432c5290b2d21662b7885890c70a4c430c77b0821217e279857490bb117c2c746598cb20f1a328c5550ca1216e3af837a90b310a404c861490af0c7c15144cd8a4e133242ac4ad09c21ff440d84ba8f6b13c43da4853889a166a30ac0e30c2a0a4a428c27f05da0a4a407c56f101d213e1678574909b09f4155484b8902107a424c2f90f81211e34084a2908b1a3c25d48438ace1164208484189e220fe21a8574907b1564208483b84fa1fea41cc0cb01921d6241bc1ad106b09f414a421d85f20872419c2bf053120061c9880090630cdc14e482f852a1ede2b084108c0f1edc303482d8ace164c3f1c7e3082120ae137826700c120a60ac84a28f7f162c347c7bf0d1d2046195829c8bd710b440845e78d4e179a2e5c5cb0bd517462e88058904f1854071482581760a7a411c6370c46200a2e2c5c50c0d2026298880890430b2414e481f8eb607f2302c6a70c092076049881086930a141a481e310061e5c0fd475b8eb618123bec2f10ef9194e32983c68efb055c1bd46698efa19a240dc68b0c052066214816301b9205e04f881588b6204e2138393081d167e19a859e9023056401980e2901f0264209480d8a62167a405c1a703f919d617783788cab19d42ddc3c70b761952404c051046917a634285e8900f1d6c2f3480585ea2012119c327043208ca402c27f0eed200e0f182a6900312b425c47ff8976155c2c647c38aca1f0a3fec4e103c607da3c2c1e309c607e20edc5ad02c61e142c641d583aa00140ed47fb8ad20c3c14847f9865e166a1d0c1cb0742132a3fbc35106f11fd63ae86ac899f133c2d1464f84f209ac03045b18b62193c1e347f384fe0bb414847f18aee16323f7c6a70d651fb6033806506fd1fae04c842b0526158420947e98b060b623f3c55b0b491f96127824704111f8e359866b8d4e19aa3e6c35b055119462ad858e8beb19441e345c78b8e17d23d4c7cd070215543d447e1842e0b9a3ddc3650f7504f609e87df85c60b9c3e9c1410fa51f7616984f70f691f6e0b980ee8fb3120419a859a832308240c8820a8faf1dec20947d58ade15a439547d3849201823e8c339037a0a8a3e7c1bd0f8d1f361c087a705311f2e29184c88303129c255814303011f261f383e50b2d1f1e19c829c8f8b10dc2ba47c38aee144c2c647c18afa163a3dfc69f0d691ef61cf84ca87db1d5c25f4053845a08bc1f680528f770d9c03047b98d1e1a7c3364245848a050403047b78b8a18623dac4390ae917de2e585f68d171ac434547b383760a723d8c32f05391ebe29585988f5b0c4423185928f57177c2f6c6ab0bd91ea614787a7882a18d23d2c2cb086213dc2ba47a387f20f12346c6a70d19182e2f8869d0c151e8627385748f3f0b2c27785748f3b148c2cc479b8d7619f23ccc2ab0f2f1d7430047938f26166a3cac4190b351e4e2cc851d0ea11e461ad85a48c3f187c35e85e28f1f01641e385d10f1b1aac328478b88ea107a3c3c42f0f0d1e26240859a8f0f11cc20f47858ece0e02341c6850d051abe25086af0d6219fa056c0ad053d189e2e586268d771af435d478385860dfa3c0c1c103a600223bfc6c10c471a9c311461d8b96187230ac6150efb1ac42f2477b8cde186a350c4630b1d17363508562806b016401a85cf0d5217323bcc0bb0545176602682348b8301642e085d88eef06941484775861e06cc148477189ce1dc23b9c527039e13223b8c52709911dbe0d682908edb170c359466f8b8e19ba10ec27f0525064e11a8231032608723b4c1630ed11dae3b3837a8ed30dec2c787678c6a1d9635886ae8d2b1af434a4763856e096c0f183770ec30a9c3afc6330ebb1af430f41d78006001c0eb475b8d4e18da3acc00100b216cc35585d08b6f00042dac5b70b691d5e30c87558d3e1a3a3a9c27d052518ee2e5863a8ea311ac23e83ce8e9f1ac4334474d810e0a8a3a5c001078e16d435286528e9311cc2cb4747879a12223a2c209041606440f545c38b86185a3a1c57d0b191d061fe82770a951cfe30f82a8882b1ac430a41c78376071c004440f881e154c20a473d873e107239dc29d053e029c05a81bb00111ce615882b90d99) (q (ReplayFast.packedGroup 6 0x213e279884e927b07840ef875892430a4c490858e927709c429384c7099215340e883df074924e61c6841c926f10d41fc83c1078a007c020806f00e2231c254844910e11e6e2d2879b094124d6285819d0e950d3e05d878a869b0d3c1a682bb0c4e18240fc81fb035e067413088390ba2236c155493383de1ae42c7493183c60d442d48577056e09f418285ff03de188435c86c5082a16342c785a310ee1dbc3bb83db0a6e10fc1e341ef84fa0adc31d861d0c4e07bc1bc492f85a6217a496c43710bd24ae2bd858e9253163c2c683db08a2194a0f7c2a703de0a4224ec57704fa24a415381ef0522184c2e186bb0d661272494c5770c42188c3b286c1093b163c24e8876924f078c3c283b109b1249613081650701248e15f809102ae209c4194921810e113420f491f90660a4448ec0950b7519e633c80e290c3026443086b90d66187433587b690c30264328858f0c161564430429587260a52314c2990c520a4a357c6af0b1d246e35d8866900f0dec40380e08f071e0c33f49198fe20d443b5491786120de2481c90311691f1e0e187c6920b2414263491586760a7a489c0b1053d2446235841e921f1574260490d89ce131c1ef890b8a9a1514123853e921302442f5490789ce148c26384c90f92241601283a492071e9c149476f84fa1dba3c1c74f082103160b187828183030400180c4920311bc1e748ff8132192224bc7b908190a5604c82948287050c24b48fd85360b5247dc51d0ea31d442cd41c183820a7247cc2d1086615d247bc523098d23d60ac80dc8ebf200c3af837e91e70b3421b87a091e30b2c0e482a086ef18dc1bb48ef8596217a476c0330f09207e40f83808f9713ac3e548eb869e05541bd4709860a0bcc38448e98ef60a4a473c2cb114922d62d588b491cb09f41a882a8914b070c18f829c8fd710543a787ea8faf008405f42958ad60b040d688a50abe15743eb829491c70eac3158652914b15ac0d688a491c311d4059841e91bf175c31248dd80460e9a46dc287051216ca42ac1a90ffa215430085550cc923662f3868089ab14d426a48d78eee069430c85c50f09235613888d386620e1a468c2c91195233e33485130eaa1ad42c648cd884e103c453838f0f1d22fe17c88bf0eda2122465c27106560e2a334c5131131037e33480de919312e42ae840c918f0fe421a84aa918b0b6c03e88c385b20b6c27f81010be619620e9c4ed107d073e0e781d303821aae35586da91830cdc05482a29177159c21484591176162a0a6c0fb029a044a45fc2c1115d1da62b384590ed122f63b2858e91771acc335840e83b7096c0ed45d984de176245cc40308252046096813909410a2e14584030ac50d6614280cb06b1202e12c835306f11a6e0e788108a330d6c2d143c78a320f1c34d45398a72168a32ac26102be0e02232c65508c907de09982da833306642db802b101506660cc81df03ed22de1538685055120660af85bc8b0f15642c28587103219621acc359055122d60b1837a83fb09740fe48b38a461c12458c5230dcd22be13f860a915b0d8c1b085d0801b07dc00681fa915702a405c80088ceb0d2c33a444f889e1282454c4b109b10f4e1e983d1081d206620883d9082518fe297859c888f1004227848f088d0e6e2e485d10c7e16cc201841108260f641cd435f8b0612441af4047822a103c023838d004d187e3e6861f1031228e17688a2914f1004227841086bf0d7c2d2448d81f2123422548a5897e1a4c348861d0cde0a542b0880e914721441a5889e90f7069443d48a18a46165a303c60703f9227e3d3837a9137175c30c47a9834a1ea21aac35306aa16f22d8c3f50b6219722a9c09308b6226c2a9489d8d2612fa44dc5e50e9e204a44cc1a90975225e0b181570dc922561c684be9127113c22b865891230fcc1f88846911f078c27084ad09b1191e3238294908f123c248878e82c300bc0b080e2904700ac0fc407f8806032403f422784ba0124113481d8a520f3a3d5c40308211d36199859a8d7b18d420a87768c1715bc04c82928427040430582128d6306f414e46ab80121aa6054829e8c1b1404000c0010c1a084a352c2850d491a9e19d859a8d4b208c33a46a382021eac066469f832e1d3233ac25b0ce91a661ad828505761a643e6469d8672166a34cc2a70d0b0784342465b8c121b121abc3570cb517be2f781008d2f08343ac468583be20e233cc5e7108d19ce0ef819903f10f9e1f383a48ccb1d744014663835207f232dc28503c20a9a32bc32f05920a7a325c10705c5192613e86430526191e20a86208b770a0414185b68b5f16bc17142678632099c1378646880b123c32c85bb080a16fc25782728c8f1eec030810505c9190e13e82a88bff09f415345af821600220dcc5af0b6e17fc3298511037118f6118851f079d18c627885748b7f18c42df45f38c6217ca1e3c679078d016633c8058800319e400045b98d3a16e2315c6a50c85173e35585ce8beb1aac2fa45b38d5616ca2eec6ab0bb9172635485c8827718f409d40198c7a0062304c63d0c11183e31e860e8bfb1a9c32345638d62158a2fcc6b10c55176e342864a87bb1a7c1ee45d78d3e1a5a2e9c69f0c91140e35e8502888f1af4223418f8d7a063a03fc6bd00fd158e35185628a071a6428144478ce6111a202c6650809173e331840487bb) (ReplayFast.packedGroup 6 0x1dee3bd810a83ef07dc46249a182f605b4030499f81ee108400f83e4933b0c9c2cc47578e4a109c38e418b82aa062a38cc73105f21c5a0c2c719060a1caa09fc7570981049e0918127027e01b40c2499b87de1522115c22b0521266628e881c8f7320043dc880e826f1c8c3d786fc81c304dc0704997867a1eba407c42b101d265623988dc9327138426f86ee932321ac43d86ea931f166c4b4859912de119c1e785210db5107e194878880471074011841e91bb107420f87c911b926362cc852b0dd5262e3b6860a8c2f185c14849898e3a1c9414a872e930f206c25f49859166166237fc7af0dfd260e1a58982901f0e4c407498385da0dea4c0c31d0b3125fe22c886092fb094c11a409b8136042a489c33b122525ee18488ce92f3007c0204977834a042a3f0c323053d1d9e0f182ac8ec30a143f0455584b60c2415b83510b521d9c3fb85550ec125d60d682b303f11efe3df880085c30c141704973856621e24b8c2b104fa0d4415347678fee1d9c3f8496f88f6166a4b6c27d05620a424a4c2cb0f6520be3d387528fff1e5c3fe42e18b521fc2115c6190b861d5435987fe842f026422c84290b161ae4359861d0cd620ba0a2c08f0b65042610b832505c20b9c0a2822b0212141e134863c8457085c084832500a201341e787bb05ce05141b4894904a208ac283463d846214b431e496b837a1de24b4c59907d2166a3f0c35b054d026e04d85ba82130c9408487e086cb022c3d542e586ca0b921f1c54b07c6151a39ec4310e79258e167896292cf144c1c988c892571d3c3b2892a92cb1d3c417496384ea0e2a4b0c46f0b35246e45a891b0c65247e1828569123d257e2bb85790fe2163c28884510f1d24761828565082a1d944198291123a0e522fdc1ab033616da292c5250a360f3a0b3c5fb02cd0dde302837692b7073400449278fce200a331c4e50cc50d360f18033069a1a7a155c2b3035a15b4256827d03c60aac31086250d1617142eb8927097d226e27084ad03c620dc44d84d88d3f078c01986270c12200c156878503f60a1c0d7826104b220e2209c56b0ce21a4c209869f097d2486084844a858f02c4163829e893b15a424e490d8a4a243246bc2b311ad23fe15a88fe8edf0acc3b748378ada20da03fc08b00fd240e2b48920893b0acc24e45958ad616520ccc2bb033122de15d88b69193159c46440db857e240a06bc0db01ad249e271892691af09f446b482f8ade20ba495c5671255164626f8590926315a449849198b522462430c56710c123fe2b788fe8ed316b43b4475f856e1d7a467c565119d161e2a785868c3f0ae430f4647856a191a491c303124525662b489588edf15b43b7493789e224da334c5650cd120de15988368cab0b0c32a407f851201fa2bcc5650af1200626f88008b03034400244478b02111a2ecc3310bb104f602d813c916714ac459464784fa15bc04c86470555254e19c87ae925b0b4c4964947928e033a49fc4ed0f79216e10c82e68d1f14842cc45ff90b617fa2d7c68f0b250f363de820307850a66214856f0b5a11641828860851f18dc1bf421b895a137c25d410b851e155414c40078216001c00183cd0b5e086c17348e3891e238a478c2b505761bb23cfc6f705661c4a1f3c4ef0f3e0724478893f0996132420d83e6927f008c2654815812620521f9c3f302ca128a3a0c325020e049a1cac5650af224a21c8c391072a1d2a127c3930ad612fa002c00512b61b4a002c4f3017e0abc13a8575000a093c2a3854b07c60ffc2a0c05d127d093e2a0854d12a60174127874092a714fc1e583ff127f01cc3a245418a0a150429f895300ba1d063f28207927e081a002c275000a081c104801d008601743a083fd0a7e14142a6400584ea254c25283fd071209340f58005008606424a8c54d12a2152a4aec6e7017206ea4adc2b90e3508e61e582389193164c359866b0d1a23224acc30f03660a5a400c56b100116462b2845910021a3c2c843e58842107c1f283a68b2b137c25683930cd61a3440984bf010e065c15045918b2a153c2c840bf8da602fc4aa478392b21c321a9c3530a76168a162c15d08b61e0a13bc2eb053908e61e6848484170c8414f41bb801202a437340bf86e60abc38d84f70aea10d413a80bf037608e41048277077e152c2a685050a7e017c128820a8473254c0f583fb00be0934105c38907060cb40c140bf84ea13dc2ba843508620b1411c820b007202fa1b8c3710d5d1f8e18487c28493159c3f1421b8492086a4acc2bf0e311aa619686a892af22b42e884910b491e0e3c184a092ab0ad438749538a9a152c12789518a0a14fa05fc29d05420cb405f800703d6017c126818307110dce15c86d2847313dc01f820a831705941b982d9031608e43ac45858baa17c43c781010b0a0b6a4a5c1630586252a04ac095005a038a078c04501e9006e078801b01e90ea600f83a8852b10ac2728294929f027c04886d090bb15dc42e494d857e0dea4a5c033085a038a4a4c249049a0652431c56f10c524ae41e858a8ef30cdc3bc45798af2142c2c64845908a1f0a22ac4551255251e07b813f01e5251620f841d010e0e341f68298928708f411d84d6811b0234149494182ee2502162c275058a081a4a0c16b00c1227e40181e30abe135a06bc0d501ae227c14947f78b521fda49fc01d0085))) (q (ReplayFast.packedGroup 6 0x1aec47282db06be169403e84450d45079630986330ea623ac047849c82ab12440aa40cd86f223ac12f82570fde0332077c08f138d015602a80cd03ca1fba076c16506fe01ac25140a38422224201bc037082215641b885a30bc2090c2ea403780ee03342ef85e10bba17540518243002a122a013c1c5006e013c01380ed1189015e2b7808f117101562df85b90b661784066805700aa20444ab857f112503b607680ef07460994404449d86020ac42b786130c661d4c4b683790142067c12f82570eb10c1e0ae830706f501ee03d872c89070c043bb441f8c120032205c5690c2d0a963b687528417268c150407b80f61c6a052c4bd0aa2130a03dc6f3056e01ec2d580a506a2082c31986350eba1d9439886e308be0c2c241420b86a216ac398853b0dc5029615280a504161c5c205870f059a0cdc412440b86a2107a1bac56512bd0a961a8807b08161cc42d5830506f212741bd407b8de60adc052807b06ea1c5c1a8841f0e1e02dc16683390fa20a94056895a883f0a142d588030eba18cc33443758e1e02dc4de407b814a01ec1ba884b0e2e0bb41a885ab0dc605740f185fe86eb0d4414685ab083e0dd4319863e86eb0d441ba463f935a0c9c4dd453b82ba0c2c1bd450182ba16ac22f876a89af0c8c38b40a5814a1c6a162c45b02ba16ac3cd854f0ab20b12052c0a50de50dc620180cc86d315bc04787aa814b16ac03d80a502ba0d4415b836906e21cac185845f06f618cc31a875d0eca120e328880286e316ac0ae8351056e27021b4c2b706a20dc424183690e19120e2d582b706a21bfc205c63306eb1d7443c43718b5605741a882b704261c3c1b4c10d059a15d427887ce842715bc4e2414f85d6245a052c0a50dc504e614f829d014e02d40a740a5814a1c92058c0b1059a26ba052c0a5056e0d44109870f01620b3409c42138e6215bc1a885ab0d79082e105870e83df160c3b0877f0b49029639280a5122a1c3a052c1ef0922123c15b83510b5609f41b487170b06029436285a310060bb42c182b70ade0d4413e853b0c421d7420a85f90c6621444b682db05b2202c047819b0a02084a1b4c329056e15bc2d5835104fa14ec44682e7035a15bc13e81e310f2138425686210c4a105434585d7106e135c205856285cf1ebc38241ef856e0d442d589b70e2e0a142c185a50d8a189c40140a58ade07ba028c329014a041c32582e7043208541b48121024601444804233820e216c1e741d1865218fc2378483009e074411983ce86df15dc2d5837506de0dc21bac5770b5621dc3cd86bf06ea22f24e4c0b1059a0a7a48ac0b1059a2452105c0b1059a082a4e3c40310c52236194879c8c23078c446426383c61d8202cc0590c22098a4e2c303013e20be417837a873306bc1cc49c380d2128a03dc4330e5a01ec38d49bd859a1f8203dc07b0de50b162c182c50e2e021c3f0407b80f626f43718351056e1c940ae85ab1383116c39889bf8ace1dae185876a937b0adc21c86e306a21f3a37fc15d06fe0dec12d82eb0dfd1f3e06887cf0c6618dc302871d0b56138c00647cf82ba16ac1bd82eb13760b3414f80a7016a1f3a4ddc7af13591dae3b5887c8917122c2d1407b886601ec39649138c660a14332407b8e3601ec2b9c2b70de501ee37985730e3610e42128351122601ec0588138935f0cdc14f493385d60a7a09cc5ab0e4a1cc42bb84590ace0a7c17583370b1e1c0435c863b027101ee387807b0e49244e48987250b5624cc194833d0e2e1c3c380856f050107be17681ee92670d442d5870f0ade09f429d89178f5e1c0235ec577060a1164499453b86021af44d7436982820da2143c9970e0504e612d8916801b1a543ae835103c6200c4938767113e0a1c14481390a7603342ef85e1001a16ca297c52f1339231602788c487330e6425f49278eba1aec493400d8baa098400649a387ca009421048cf8366042a425c0b31095056e27a815a908f1cc42bb87310de61cbc38084ad119d19d619386fa870315b43f9415b87f60f120a7c1bd0011023618182bd0b5615a442e86b90c761874046409b8f4e042a046c303029e026c141808c829f202c0a7837b02b60e02334c6750e01168625684e10cd113a61cf84e907811676191829c893f0cf42ce444f893e0dea0b8c48f089d05a64d1898281df03bc0b4806081df00ec0b880ee8aaf16ac2d183530a6e211a26bc5570b42135a24bc4ad0726125c25f47cf8dc6002418387cf0e01219e231886693730c9c3d749b7865226d62cc81458b3625a428e890080f715bc2d5871d0e620c142bb845910fa1ab435c86b30d6e1aec31d866b0d060d4c47583f300f617442de819b035617ec0a2840310851ede2b784150e9e1eda4d9c7af0db5059e1bc837b04c2059a032c06502cd26c629184e9099126b64d689b10df60c1c36e49b1935e0c0c36d49af8602096c1bc49ad86f20dec12d815d0db526ae3988009061226a60e68700934f168c1aac5770e61056e1308354829f053c0ad85bc813717ec04d8290934b16f41aa825906fd05560aa84a093471e9c3f940af814a02bc004422b8ad208aa3d4c25b0f51219e04f85770f1a15841244281834a268a03dc577060a16ac22c858f0d72187435686bb0522042c03d8281014216cc2db85d106aa124443349a3857a1fcc3d38674918b04a401384830745) (q (ReplayFast.packedGroup 6 0x32c429840c81db1f84165818b10a603b211dc8b7071e156c4ab40ed82c616ac12d837f0c6e181407681e1805e0f620c5c9b50db103b621483f302c6025c2d5825b06fe18cc31b875d0c0a0e8a007c351001d01ae0b1816104c2179c14740678db21bac08488aa801f06140b2826510a6058c21485ab001e019c03487ed05ce03b2034c6370c72179c34189c301c5019e2d58163010e06c44c6802f04c20dfc31b860507b1003e03387170b56058c035837f0852160c3cd849100d2062c33e86870cfe1d7435d85cb0e9e168c071840f047a003c34c80588317019c38b85ab02c601ac1bf84290b061e6c248818b03da07820c5c42902c616ac251806700d21c5c035837f0b061e6c248818b03c3016411e823b0b461dfc3b0418b8b56058c03584290b061e6c0b18429050a187c064818b0056038c33285e280d31c5c2d581630852160c3cd8491010e025c0d881e10cfa1d7435d80690b45078621481630b56128c04580970e2e01ac2c1879b031726342d5816306fe124412c89a50ba218ac248858303c224f42db86250c46175c360855709620fc41d584d909c22612035c4290b061e6c24886330c721d7435d86830b4610340438097036201a63b082430559019e0b184290b5601a41ee8155031601ac033867885cf236407141558b5612440aa879b0cfe1d3c1b8418b80d20f7416b818b11ce1c020c5c163085216ac0c5867d0d0e19fc3ae86bb0b961d3c071840f06e2003c2d1823d0559062e0b184290b56128c20688b5131a10a42c482590b8217542e886610c5e0c543ce82e70aa60fd41e983d107ae199c338818b0765103621484a302e218cc31a86370d761d3c2f3836e87bb10a4043829f05960fcc1ee826113190fce0b185ab09220554065879b0cfa156c39f43dd810e0a7c16582d702c616ac3798087053e0b2c04b80930b1209642ea85d10c5e0c541bd863307671d740f0406982c610a42d5837f0c6618d431b86390eba1aec3a785e70c0a1a0c0aa84a3076601a40718087053e0b2c4c683d983c607d21d9c429094605c41b78087012e0a7c16586f307470e3c06a85d086df10a4071840f07a60dba156c5d103c30e3c4c640d583c207d406a82ac871f236c45b437d8b82198402c803307e90dbe1d9836e86e3153c41e40a187a20f54050436f87ea197c32e85f50b9215fc29c42c584b6198a14cc24b0a7d09960c2870e84bf0014364421385d60ce41bc825b0d9506c6165829e831700ac00c41858e360a34008818b0faa084c36887270f0606143958351033f15dc2d588b5123618cc31a848f0d7610543b285a305c221f427d83db0cb2194c48f825f033e06c413285be84bf097c32983c7034606dc143c1b904cb16ec04480da84bf06b40d283c68427062c3ea816504261cd41a8830501320afc3a983050aee16a415f86130b861aec31b86b30b4625341bc82e110fa08f40af815107b613ec229878e84af118c4df42138316059415f82990e61079601580e283171c940c5872c83a30c0c18081c5850e1b920c5c35102ca0714175818a838b02642b7827d01b5062e1818301136a26ca0b2c0110da503be20a896481cb0a0c07740a587b20f6c052408f873e108202bc56f011e23a402b40cd87da25b2051c7ff100501ee289891880f3184c356890280ab09f41a8875d0d7609cc4b884d10b4500de1a8875d0d76133c4b840278866217a008c0110e5900563ba876d0f850046008807b086624ba008c7250e3601ec3ee85ab006e0bac01380d106a201543ab87310aee11642b3801510fa1c74387836f0d5a1acc35a86b70922091435d866b0d06168c1f980a30dc60cdc19087010e2e0a1416d83530a6e155c3f489571122233428b838f07ba083c03c80110b65028e2d585770ace0bac22c887d0d5a1aec2d186b70d061ae431d815d06fa128c11e8537112100562b383510a02005202ac02701a21d5c02a8730806f00dc38d405181421aca01bc027006e028c028807a81470d442d5856f05621cc422c830510fa1ab435c86bb0c76113c43b403780f6028c02840158b5611642b3887d0d6e1a0c0aa86b30cd60d442bb86ad0d76168c35c863b0eba1fdc076823d006e17442b088db1086005420640a381a20154013873081431a34335890f081901562b3845906a216ac13e82b1060a03bc43e86ad0d721adc3ae86bb0c76187434188e512e203b4475875301420152028c2d30e761c3a013c7250e3601ec16980e5004e01ec169805110be16ac1a8815d019a116c17582d308721c3c162832306721c5c380871d0b060a141f3872f0b2a18b434086c10fd2128c1a980a280a3009c06880510e1e039e19d86e280a3014438b83290dc5009e03d82d3004e0396212885e804f01ec169873b06a216ac013815d0e1e03361588212804f01ec169885f004e26d436e402781a2009c38b805185da160c2d58351056209f42b782570c2618cc33e88510fe6260c47583790142023c0b2818b0c5a17e431186bf11ca01544b840278b560d44158856f08721b8c06686430eba009c380830103c9009e0848051004e02bc00480e501ce07140e888c4819b10e438e82b10ade0d442d580d1018e009c38083010f3a1cbc0d9839312da186c2e1866f0c6e015c066402782120144057800903a2009a01bc2a7006e0aa212bc2ed0b0609f41a8875d048a) (ReplayFast.packedGroup 6 0x3649886f3001a03440078937010902be1bd80af029611a446340af87f213c41bc837b04a6052c43888c6810b0034057870f09ce021418480b18ee61c02057c00d0e1e0d4439780a11326021438e82eb072600cc2158567095a1a7c326869308260eec4008399097e100420183d5126902162d480d2801b0034387800f11e61b4a006c3510aee16a400780b10d9a1c4c25684e112f61bec00682eb06161c2436e810902ea02bc091846908f205541e780090432013c31e8121020a09a2006c0a10b5213840068577001e12641bd880b03160214098812d02cd02c600780b110820b3449b40b1801e02c4175830905e60c2c38b815d132606d44e48138836b16a42b380a10d9e1b2c36384ad0726042445582a3032e12fc344841f0d2502c6058818d859a1b4a096c877025a1b1431387668163003c05086d3086e15d426e85a9108e02c42bb85a90dc602140c5c6ad083e1ae20b8c1511031057637387050212257442b81cd02ba0022091c1090252048c0278107001104e636e86db059a04e20b2c03303f503663b6810a81a7078c1a885770ace0284007849902ca202c1bd865502a21704322867b01a6036435687f10b1e11843c784fb09fa168c36286c30c4e175c44f84db09c60eaa06cc493124d034e2b384530802163c356875d0ece0364069824882cb15dc2b386330c6a1d7435d89270eca1d9c2d1858f019614dc23084530b99057608381550e82048c02687de82ab11a423c82328263202c1bd813102cd003631986370c0a0032093c15704ad00b62a5854d0a3a14fa00cc04b036a00b400c889c81ff0e4c25685f90d160b644008223097d02861b980a10ae503b6158871281cf1f8c28986b30d1a2002062c4eb11ed0286496800e811713d43d140858ace0c2c350406b80c209442a540698c661d7412281f70f99003e007872c80cf041c0938084801f0db42038185001e1c3a00bc0c91111003e1a8806701ce0abc16580a1001e1be400b806b06761c5c03486d8802f039c15780a106a20b2c00780670df2062c045898c801f0284214816301ce0abc1a88067001e16ac00b82eb116a18dc31c85e70d0603fc0b8806b0e2e01a40dd406b86460c7c190870701161ba200bc06b0142039c1578351001e065c151808710a6005a035c0670e61005e2d5842900d6058c0e7815501c603142f185e50eba1aec3a7818d002e103a050c0e705960abc1a880670b560db400886d70d920284191821312261c5a050c36d0022039c16586c900ce1b5c00787af0f3a0282073c00f032e0a7403380ed0e2e05741b680110da61cc403480e682bb0ae40ae836d0022097a0aec0ed0e2e0d44033800f0b560adc0ae8163085201a40b282eb116a18dc31c85e70d0603fc0b881bb81ce16ac17588b50c661aec1af86370c0a09143ae85830dd2063419b82850f9a1d8438382db019207c40cc85ee82cb003c0cb829c82bb03b438b835100ce003c0cb85ab06da004436b8285053a0ce419d86cb0d8e096c0ae875e81db0d44033800f032e0db4008859d053a1b5c18f83210e0e1ba40dd808a81431b540d486ca80cf019c1b6840704c9019e0078165014210a40b182af08b215dc2b381970b560b2c1a885010ed203b43cd82eb05e6123c38b82a3010e019c0e780e30bc617942f386bb0e9e24ac34085a3081e128c27d84b707a20f1a0e7c4290b5601ac0f98155018905962bb800f032e0594050835104ee1da20b2c2b901430db40b2400f86da101c00780a10e6106ee36b82c3000a1be20c9c1c3106102861b680110da60ae405040d5800a1bca050c35106da05942b3850108b215dc1b68407030a1c3c2d5816308521da4076879b05d60bcc248871701aa24cc14e80870042073c0c981bb00ce01ac0aa80c504b202820ddc8a50f661aaa0c9c6e70e0a04240dd40d586da101c0c2870f05961bcc0c985ab085211640b184a30aee1e6c24880ed01aa098412c81e10b920df432e83f50f0a196c2ab41e18ace11642bb85ab07aa0f442c588bb0d5a025c3ae86bb0319064e0b184290b5619f4343875d0d7618ec2e580c501fe06362d5826104b208ea07fc09703c9035621483f302c616ac251817106fe18cc31b875d0d76181407f809701aa078411d40ff8c6e179c31a874f0c661aec0b184290b5601ac1b740a18ace11642bb84290ba217b4050867d0cfe1d3c3b283650b1603fc288850b088e1e3a050c5c10cc2159c22c857702e2128c050878f07ea142c028c39300a2162a050c5670a22028443440ed8aee0c243b4400f801e1cb2054c88507d622041258192801f09940b2800f06461c5c07382b900d3116c049834b02c610a42d580690ef9022e22d809302c610a42d580a8801f059415c816504ca003c1a88163085216ac045809308b602a6183806980d20552045c0a90e2e058c2d5842905de0dec31c868302e2160c31986bb0b460d7c122875d050a1f343b087e905b6090c108808b019204042f885f30baa224c034408b82c616ac177837b0c66091414287e90eba1d840c685830d760b6c21486390d0605c41af809701162222054c4290b5603b404380a9031601ac14740a992920b2c14e80210dc602a4004428f82c616ac12d837f10a6055631c868302c610a42d58155081903b60b184290b561f8416580ed0316096c035837f0c6e18e42f3868301ba)))) (q (q (ReplayFast.packedGroup 6 0x18d4247876501ae0e542bc828682a315dc18282bf0e5a06d431a88b4825b068c0db81b30ad20c142d482bf02ae02441bd8635082a1d9414980d70af2115414181b8825724c4027409b857e055c048809b06f5013e02787308177096c40f404f8e5e013c179871704020034387830b06120344095806785d60db438086e302121de405d8067135504ae185810f885e0d3c37140ab88ea1e2c01180ab0011013e0278201021e1bcc3878065801a04ac03281630e5901962c086e300ca02ec3808337036104ae2c085650e5a048e1a88500821f10bc379885f05961c3a027c2010e3a003401985a90aee13840f6856502461c3c42386e3021e064c05d833712d6065c35c88c110ae163400487170a12013c4be8348821f00cc16185650aee16a41a887850326043c30086930d721b140a8815f124e086c2bc858f06a6084a091c123033a06bc0ab82c30aca16a41a8819303c624641bd86b90a22142c31984550eba194c15382890b6d048e0ab8033058616a4087c3510f0a1d6c1bd40ed885a1cb203dc5610456102c285844108c901962b2830900f500f616185650612144c0ed40258aca144c4224011804a0022006c36d0da607c4369803d001a0db4008820b03e61cc2006c03d06da1b4c10b80110452003439b80650dee0b4c09c406582461b4c01e870f001a0db400882290e6e09f40768351025a126410b89730c4210542fc81550e2e160c16d82d900ca14ac3a4406592e618942e28621082a078c13e870510f6096c3b1820d021607d4095810f00c905560aa8749064e147443d881d0216021c488400d8da6090c006413988e604e2121c36d03e108ce3d3896c801b08a409186d3007a1c3c1b68011042e12b411986f9025a11cc00687490b3614a4295851d079e0cfc0598910801b11cc2b6800d13221d244b685090c321d5449c84c084670db4008821706a208ec181812d11c21ba2114c6d306da004449681f38246053e38789310de504e609c88dc807b0db43698229002200040f982330e5600f4277814e807b0db401e41f380020db4008872904661cac09681f3047b0d4411dc76f0c261d744b9423380020db4008893103e508a6091822380021c3210bc4370021082e23988a080f309f42bb83050b5201e20c6c4ad0315048e0c6820a80cf019c23f846d0245072e2d486c50d7e18ec3b2892511d6202c0e542138a2210fc3c7420b8da608041b68011086602dc479884104150806000872483e724b437841f1925a00420f7c3db1185079616182bf0dd907861cb840e839f1aec3ae813502661f9c15441cd86520c9c36d41cb8b4e0dd20dac5ad0369064e15d819282e3137c0b841bb856217fa09bc2bd026d06d615f891c832713941a6418b8ada25120bac56f042d05c62b5849682cf0afc48f415d86b607ba0adc31110cd04de18087a88263169c42e412789c60aaa01fc03f02b5048e192823281af15a417040c58b521f8a050c32d058d00661918674801f08042a6400180320004007840701421f2c06281cb026d02863988131001e000449686d301ae0d4404c856f014216a418281270ea6048c38e40d78e6210ac13e8351013215bc05085a90aee0c14430875311fe184c30d80d70eba1aec02a80370bb625c42d1840909a60eda0a7c2d30f8904de09083a5086a2104101808a8263003c000801901ff1c3c02cc2cb02720f9a00cc0190e5d015e0d987008033003c02c8001125a0064096840700ae1c74066c4f301fd015e256856b0142137c1c986d3085602643f5862106a209f447f80cd054e015c0db81a303d216dc41c81710062185200cc00f00b2000409b8019029d03fe21a83f901160f043e483a880331c3c0078001010a0b2c3e3839309be10ac256856b01421c041a881310e2e160c14282ef01fe18842f282a9054e079c0f486e302ae024c00c80e3006220e20a7c70f0e3a0b2c09cc4f7107d039e13f871680b31cbc39880e7001e0284000813701320c142d4856b03da016438e83510ea6049c091c5c30dc618dc05740598aee16a42b5809902460c1405083930fd618d431086bf06a21fdc472837b0b4608f4065805882470c142d487c30366048c35c40e78e1e04dc2d48001001e0284165884106a2049c38e85a901ce1c040c986e2826f003c000892d0da5048e30e8832814709f4305403d89ce148c264879d086e241c1fc803c810b0cec4b7400180021bca006c327133a028c29081230b350006006800f000210d41b6808509da0fe449b879d0a4626c401ec3c50a8a153401e8229048e09ea042c00f0002101c042893682630c8c0aa40a388ee2032000c00f001a02842038001120e04b42b7835104fa21e431084150ede25b43a984831322027c45981310dcd00060068407120e00342c480a106a200043858721014604dc19c86fc8147096c0d488550146142414284d70b31000605084e30e5e15ac1c980010272053a0aac5990b3625a428e81228003138c0f18351014215ac1c984ad02721c04295899d0e2e160c14287610c4218942fc868b0516175c16c8801097e0e64308824109fe06740004139895a096c0d489870ff904c623d849e825b0bac1818301131d048e23383ce801b003439841218796243202cc15f00b1003600686f281d318ec05740d381a224da042c3f9086a13c442083c1078a03a41d4886d118d) (q (ReplayFast.packedGroup 6 0xa6c49f403d801e0bac0068055007a1cd439b86f90ada06b4052407b80521a2c44a83c2807b0154006800f057200f2034c5690262024406c403d8de61cb4397800d02c615a42bb85a9007a06b40b487170e02023419286e280ab1cc4387800d001e0ae4175800d0de61cb40b1872f0aca015438b835112361404247806880ab0c8418f85770aca00f409186da809f003406882c301a900de1cf83cd0ae9003e00b800d01a200dc02784ed03a60fe449b8523001e1f2a027c017086a00dc04280cd08e61e1c027811f118d013e00b800d01a20db41fc803f030100de00b8435040200dc398804f051a0bac1b6807b0e2e0d041a885a9001a0afc02a801680f70d4402785a9002e003415f828d05d60db4397807b043e03141a280e90d7101ee2b485a90e020c9403d86e2810b0034069801680b315a443e844d0e79015605880ae809f0064387403787f213a2018c1c9127d006600680d1002e21041658936802f00641008351009e003400b805501da016404287170f3a0bac387871d0e5a16ac2c1872d02c622d40dd86330c6e079c0f4875d0d7600dc2f385fd0f9a168c2d280950a6e134c448883900620ee2042c79d114226dc175844d08fa11ac3878085112e03b438e894d0c721a0c39683cf0942128c0dd84f903d2224202ac0170402082c027401780320d44027800d00aa02ec38b80850b060164076871d0e1e0bb413f809b021a1cb40b188b50c6618dc3ae82450d76179c16d835f0b4a025422281bb0f9a079c00b40bb936e026e042807d8e5e1c3c371856d00f50166068873880ab080405d804e803300641f3800d009e0064100805501da0b2c1a880d111de00143e380590e2e1c7403e80858b561cb203ec72d0b061cbc380828509be0bbc45a86330c6e1d7412286bb0bfa1d843e687e906a616942d181e70192084424784d311220e441da405986461e543f0405585960164217813880330d44027800d0032015438b86f301360214076872d0b561c743ce82eb00660b0c2c1870f0e5a09fc0b188b5100e18cc31b82450d76179c16d85a506be252c04a844500fa024444481df0375026e161808501da139c291879d05d60cec39685ab116a026c319802f00561d7434c409b912e160c1bd86330c6e18e412286bb0bce1a0c2d180e30a6a0a142a282db0e5a1b8c1f7811109450216105890680ab1bcc02a89070416026c385871f0b561e744db852f05d61b7c04286fc8137082c07682c300661e744db852f05d6225c09585ab0e221b9404d87028257225c1bd86370bce038c38780910dc5026e04881a501b502160d2809a80ab0c8c3ce401986a2013c00680190e2e1c74379805503ca00cc04280ed026a16ac3888733035a15b4095892304b6071209ac13502c6225c3888733132e15b41408702826b079438780ff930618d420a80ff0e5d021602a800103ca0214392412b835a139430380fe810b10bc239808481ff06b41c040858e5e1c3c0d684e505da063202ac71d04020214379805506761e2202ac0330586225c37182f112a60152042c201093211cc15c80850d3a03fc01986e302ae0bc402ac72f0e02096c1bb86628033080409580bb136e0064377870b0e421c7c36f81ad0b56015200cc201025602ec4db889701da079400c85ab0dea1c4439986e503a200cc0d6812d8122036a00cc201025602ec4db889703ca006437989b70f2600cc175832706f621ec31b809b0c0a1b9c16281cc803300643c940558606026a00cc2eb03ca015400c412b84020c8c3c9410f8a4622842ba8417098d042e048813681ff02ec37a40db904e042a05dc42f13290156376871309ca00cc02a408988a61004124407986a20ae40b185650aee16a4182827d129a029448c891b01b618cc0db85110a1602242024069850a0bcc1a585650aee16a448c837b0a2201a2012c1b3004901560d480ba809f1cc4027800d00aa01e439680ff07ce1c3a07fc58106a2035e2b48305033d01e602a8201009e003403c80fe816316a42b4810f01ad01e61a886f300f203441a886f30e5a0ae405840ed81da1c7207fc71705721bcc179834b0e5a244c45a40b18e1e139c05883090616019a058c71d09c622d448d86330eba1a5444f812d016101e62b48305057e15dc2d4872d116a18cc31a86bb082a1d942d180790a6e24a203cc569060a0afc0954055840203fc006842f0ad20afc24c84070aee16a41a880790eba1aec32188770196032402a84430926173c33b410f857e055c04888a281af09fc1a58305057e15dc2d486330c6a091435d84150eca0b6c43b821d01ae212409a8445011207ba07fc04f01fe0804217804f001a03441b681510616043c0aa4151885e03441b6815102ab0b543d0415189ce1dcc3798701057215dc2d4825b06a21fdc31986bb10ee168c096c3510b52096c3fb86330eba18dc30286350eca078c40185370aaa0a2432883db087e1c7432984e3033104ae0b385fb011218a2052c351057e08cc45a407b857e055c0488303105d013e398872f0256013c100800d00f60d440aa815080f71c7403d81b306a21bcc380812d0dc611d421784f304da107401183a707be14b42a6407b860a16a415f8351013612642b48577060a16a4203827d12da102c309861900aa1d5426f80a500f505560d181b7036615a42bb83050b520afc39688b51236) (ReplayFast.packedGroup 6 0x5a41a1414f8856053a0cec18d033a0f3a094c27f0251082e25684df049d08162d3808280e7118c0394203902e1ba2100c6cd05f21b5a0ffc31d0da223ec4c041fb82fa0e220fcc2bb0352168440d88ec8223032c2de88390c56044208dc11b00c907d6160830f00b106be0d7882283e706142cb41f188de1a9a0b5c16b06ce0e1a036c235045e01b43e9406182de05fc03041ef83c600cc47680850ce6069c12a825d1071064e1de890a80e3064c1e083c500e225e20f5c31b02d20e1a0f4c27d0f3225d20f0c5a703c1079e0d681db8582076c4b941e583c60a1415d88ed0f2e0a9a09ec31701c20e0c09e864e83c30c4422f840a81db0c64076838302fe1eea0efc4c709920e340cb877b081d076e3cb88ec83a71d8438b41d18dc2182c36340218042235402687ba8363059c31840b7816e10cc166801e831f06440c781b0834311343fc411f89c2047a062c2c1018902ce0d080b2804b0c3c01241cd85822422071c56901c5028e15a80a2839711b449041838932060a0e4c4990909071e24c843a838b12641ff41bb893212520dcc499090d06d6254872c8363129c396419f89561cb20bfc17f0e5905be0b7872c833b119c396417d82fa1cb20ccc4a50e5906561fe872c83270fe4396419187ee1cb20c7c4710e59063623b872c831311d4396418588e61cb20c0c4370e5905e6217872c82d305e43964167886a1cb20b2c0010e35047618c811c82c70c64133822c802709fc17c857d1092010420586ad0eba091435d801281fb1d943a7831308c603f20afc32d1049055e18b80a482a315a40a841558ad21eb20a8c2f90e85053e23189668273106c15041378a12166209ac16d0c9d04be29e8060825b1eec171412b861a233a094c2f7052d04962b48123862204c208fc1e3095a0acc13e856f0132191c41a889b10ea032c309861907561a542e28645128625d401785c0823b03b4052816d1055045e0fc822503f5026e17d809a82230eac454410b861a25da082c09111e903fe2318567013e0c4407d82970c36170c33786b301fb0dc42c940fb8ab6158441640f384a214fa010c129004202ba061c3330d1d020e22c87c0804303040788083020a0474061882b0042221c1c340f1822e0192076c38b070a09bc3dd40898af60222074c31d0b35038e13f82f9052102ee18d80e102ee25043dd80ba81c30e1406c838a802b0c3c00a40d984f21eea035c2d10f6901a61888068807b13d413a8383071601ac0c8803d041101ae0a0806f077e01aa06bc94100ca085408c823081a71204291859e819b0ccc3ce40c5885a00cc09640bd8b061e4203fc75d06ae16f42db80fd00fd02ee1358382816712bc058c1df041e063a057c32500ca0492055c1590259023e2b2808f0b4102961c5838302f61eea04dc58305b61fa407d80fd0d2d02564b987f51091009e01380770e49006e00d80f080ef0b44219857509ce13c400f80b700ed023e28985ae80ef0b44219857509ce13c403b801f010e1cbc387808f00ae1bcc03c823b0dbe0c3437e408f811e1c8c37c80790e29023e387808f0db21b7c03cc2b300f1023e188823b0de5007e1f284210006007a03bc0b302e6267a013c0270e49015e19987ae804f0b44013401380ae004c1ad87cd0ec21fa42d1807703121832046c5830a31022e25683930ad613944c38784802b169c00a408589c6059203ec431086a08e2038c07100ba0fec4a84079906e18643aa85c509ca06b42b684ad11361e141d884be80ab15b41f68296803f007c02a40738ace1d3c3b2888a80cf069413e82b303c621cc3fd40518ace144c0284065864a250410a82e480b310a44bf405786ba0b6412085a280ab251c0794053825e0382027c5690ada1cda020c8490eda087201fc22105b100f612681ea8073200c46f888e806f09fc431403188b6044a00ec9890de5005e04b81e0801f2414264400d8abe1302000c00104021e4c00b8201001a034400780bf003a00c439683510e62035c3874031801e000416580ad038e0a7200ec017040210c400784f7006e080400b8431001e13dc00083f91082022c01f83c1007207fc1028203073a15342a585050a7e14cc12581950156014a007c201001e00043c9400f801e1cc200cc43109da0e7c1e183c100e6010400e87bc801f053c00b82010862006400682b901a21cc401e800f006100f600680d105e60c2418580670e2d00c639886f30e5e0d442b285a9002e0eb4006872d0396058c48d88b5134e246431985370a221a54471888e801f13b41cf83c3078201cc04780bd00810006018800f002e00340278001007a1c3c02a872d0b560bac397856d06a201f4052833d00ad015621884f7006d00060008017009e1e94392404f802e0034068836d040210c402784ed0aea23f449f404f809e00c402c870f00ca1bcc2d5800d02c6015407f871680ab16ac0b1832706520152032c00f05d61bd411e873280b3013c018800f06460ce438b83510e5a16ac37986a50e010156380810b0dc500f61b68185044500c63988017007a08042d4800d001e0bac02a80310e1e016439686b902c618ec1a8894c80ab0804203800d001e0154387872d00f21cba02ac03d0402003c032872e807b1cc410085a9009e00f400782eb002e003402a80590d7218ec39683511169015600b8201007a1c3c21884ed0aea))) (q (ReplayFast.packedGroup 6 0x7c0e2805d00b605ec05681bb06d6038405d82dd0372112c292401f8006139c03582d10aea060409088f9001e146c12189070e4a029c2a5814b02e614d4079829907060bac371801f0e1e04f438b87310b4e159c09886ad0d76023200fc2eb051a15bc04f81fd05d203e401885c70d6e048c398401b84ea08cc053854b134203ac3f24003800613cc16980010e3601ac42782750302006c05689a104ea1d14053803b038a0f2c07983e28037000c427818104ea01ac27982d300360e2407587e50469006e001884f030209d403584f305a6094411a4003800601ac0b240038006059400d801f0e2e013c397873105a2159403b80270e1e0114118838b02e60142013c077004e018203bc2f905fa0184387404f8e5e0bac00f871700360594001804f0e1e018439880278a260d6c2d380270b221c72027c2eb003e1c5c00d81650006013c398804503d601461ad85a7004e020c35c86b30c3a19ac3b786ef102e1b62022c1b3050a15f41ad85a7002a009c15984590dde109c028401f8036059416880030176047400f8725008a04d406c80a4808b0bac18b870f04fa21ac02287370f3e169c22c840a808b011437786f90db2109c28980fe808b09f4159876f0c3619bc00a82030e45007e0b282d1023a006c21988f900ee13741a380b7003e04d4387808705d609f4027886b052e18643aa872f095a12ec289873080370594168801b00ee0d1c1ad8717063a04d200dc72f02ca1c94001801b0e1e1bcc38e81ad05660b4409380790116031c04380d080371bcc39287570e3a018416881a904161a4433786930c1e1a24122832f0ff216644b4844d0a1214740b88813079e158404381f10fc21b8c38b809d01660bec1ad82270135000e0b2818105a205f42ba814903f60e2c1a380770006065443f81b5033e02ec18e84490e8e1224079888080070b440c08575029207ec0be81470036033c00180450101051e02d8147003505260be864f0a8605240da4135870a04d405240758e2e0c5c0ab813d00ea03820dbc1bf048d004627380f1048e004426341998b3a1f840eb87d682c708ec397412f8faa201208fc4e709e61bda068c09f00521f6c37140b5835a047a056c2d102c5029e107838880c306f403080a702ca0b240db824d016a0022030c6d302ca0b2405680d1036e09340308231048213c4097838303de050407981990a9626a41fd81830d520022097c0ad02ca06dc1648231048213c41c1854d0a8e05041fd812f01e502b60568725047215ac030842902ca0b240db81bd010e245c11882410e620e0c0a58459068e08ac409871c837b059416481b7053d02b60e189a9037a059416481b7015a00220e1c0010e3606660db882080c301841278631049e05940db88210386065c11e823101da05440f2871680c305940db823902ce20840e1899304aa0664030872284ab05940db88210386065c0bc8725030208e4369822f8de6067615d822e83330594061819d0ff101862bb81790e4a059c2128165036e08e41278231048205bc076822300c2066438b82510a92142438e86e30726118c17f88c88473000438d82390e5d08f60be823c847308e4127c00105921c6a066c0cd0e0103d607a8700815302a4380411b82361c02032c0650e0107a60f4870082a30544380421f8a0e1c02106c21f041903b6076870080db01b4380402180421c0208ec11d0e01093635887008187030c38040d781ae1c02057c0af0e01075e10f81d680af015c380424b93721c02123c7710e0104260848700800f087c003424392761c02120c8cb0e0108f6468870084731a6c38042258bb21c0210cc74d0e0101360268700842b086438041d5843e07520fec21f068507be28f8700837b06f438041c383861c020f5c3310e0106de1958700834f1d3c34584110aba2262042c02f03f9014e0f1803311da07bc0428673034e1d9c12e82550b6e014c2de41a3868e07aa094c56f0afa118c20786710cd618743598129034612d40aa41a38cd61acc33381a3036e15bc2be827f02aa09cc2858511044907de01988d681ef1cc42d0872e81eb20ac469408181ea020407b41f38a4607ca0b1c9a1071102a6298833304e202a43a6411b8666030c3a84119866a26d202fc05d00be060a078c5270e01025e04b8893114e005c3c740658212046c4a0806501e20854083811902c6004421141e984e20c641c34151868e0d6c1c183190e2d038e071801308a205420f0c27d03c105462e186b30c2609143ae827d0b4e15dc1ad82f9109205443e6845d03ed06fe0df870080f707a403d862081bf02641b480c901bd08d62a583e3046715040e241e58da61bcc0f2871c822f0a141ad87e8807f078c27180330b060a141ad826303ca188431281970bf2171426680850e02045c01f40bf817e23c2118c2710e0108be019808a845b11f4432416d86321c020a4c05b02da052400d422b8b4e15dc333866b0d761acc34085a30b16128c29a8509133508a628685150be9089620184010e95054e39287d90e3504ee0a98363027502f6142835b0b060b6c24680bc839f117c414413b8196073c248813a844705a41c54221915a22da0b7c385070605bc327421d868e04f210dc1e3109904de19788150cda1d5409b8800842f10c43184213830a2372012c4df0049083e2a5854d0a0a03ca106c3890706) (q (ReplayFast.packedGroup 6 0x361c984590aca169c2bb8099001a204c45d82310cda19ac28487550d66082c43e819705d60e2c0368382804f00141d680270096009c08f801f00461c3c4aa85690e5e00b4371812306220244152402d8aea008c00283ad0006071c37980010e36048400283ad000609d41d082350466029c4a0817700861f92013c0050066007c01183ad00021c6c001872f09ce15d40e38027005a117c37180bb02be1c5c38780770ad2235a016c027004600141d6800300021c6c2738575038e007c016870f02be1b8c189803d0576065c018403d8272132a018c03103c623b4300875d100608740e940318b4e194435c860911d900b62d3801b056a0c3c0d286e3081602ec0734027800a007c0118061048e1c3c4aa819700d2009c3714023805a1c940bc857509ce1cbc000871b005a1c9400283ad02f215d4273802303121134427803d003e00c4030870f0de600d6371809100f100c62bb808f0de5008e20e8023074e0f240c8818f0286067a016c01f0aee0014000871b006200b4006870f09be00d40fc86f30dc609d41968222801b144c1c98567013206cc006880f0ac2157409f8958801b06cc28986710cda18743aa800d12b100b600280310726000438d842b003e0184118802d0e1e03b404c871702521b8a018c041080e00141d680010e3600c4121872e80631cbc0188005075a138c02280490e1d0116002803109c6011402886f2806300f400f800500620114027805180021c6c13a828d12aa010401e8005075a007c2c480030146184c3ae86e30176074c10681dd10fe081c104404f8ace07dc3794045808200f4397801f08c6026414680050856101c2bb83ad0242003c284815501f625544c540318e1e00c404980448063000438d80410e1e101c00283ad00621cbc37182bb0242003c05d832d0e2e2084262803e806300141d680010e36013c37386f702d200c2027c3e70db20cb43548781104101160208005007a0eb4022804b8e5e01261f386f2808b007c23180050856159c2038577075a1cbc090800f0a1220b407e84030c42179430182bb00a50106273872f09e61374002842b007a007c000871b0726010414a8099008a08c401680ed0db204a438b4045813212b41c981b30a2601542b087b880830014279801f0e1e01840fc86f2807b007c000871b05d601dc0b787170f7605fc07040358626053a002c01f00021c6c38e863108621c940d884250006169c01a8039007a1c5c020815b000a0b04379404181761b8a01ec0990b4e116400188bf0077035402040358e3a18c42188725084a06c400f80030e1e018401d86d3006a1b8a01dc0010e3601840d8801f0aee18c4218872508b202ec19686a90e2e00f414f80770de602e4047872f0382002201ac5a70aee159c22c81590626024c09886af049201cc04486ad0d721acc248855d0cfe1afc2fb866b039e045420783d100c60fd42d8865d0a6e143c28185c9047e168a016c0010e3608c40f58222803f007c0d8871d0e62000438d8035109e00b4259801f0362000c369821300ae1c94022822e806b00b400f8003084a05e4392803500761cc436980930de60e4c000871b0006001402b804504161a4c348861d0cde04ac20781a10e1d01160cb81b30f621c3a01dc02d003e05e401d8724806b007c0bc8725006a00b401dc0030da60a5438780610352067201ac7310de6007c000871b04ea1b8c19a822280630cb44b1402d803e06c439784e70aea05e44838730803f007c01687310e5e000438d84e7120e22843ce85230aea0cd4263807d032500b6398801f005a15d4273872e805b007c016803100021c6c3ec8003086200d410c85970a4622c436a87210ff200ea01ac01f08d6105c4cc803480771c3c00dc1a5003500d62b884c70e5d00c637b811f021d007e00f80310e621c94379802d80021c6c00184f3109e09d421887d9045a08cc053805f005900c639884070072007c000871b000600c4387832f006a213c01e81c6806b007c379403180021c6c02b80010e3600c42038003038e213c3794031851a000438d8003075a13c405f803100021c6c31886f30dc60cd401e403183660264214815908b604ac18680db0f6e186c01485e50b8e041401881150266012c02486f3006a09d411b8744803f000c00f86d28073000c369401f80721c3c00f803b0c6210c405a87248077007c38e4039803e000438d8039007613c438e403b8aea10c4391865708321fe201cc039021a000438d84e100c207b425980030e4a10a4049856b08b60aec398832f03321c5c13185990c4214240d3403980021c6c030801f00761c942b584e1095a0aec37180bb0e2e160c131835b050a188401c85630d160eac20088990452190201dc001080e1cc40a982170dbd007e000871b003e1c3c01d8731065e01143c486e2808b1c3c03081a9033a1c9201dc0010e36007c3878731065e04dc3c98724803f00040d6801f004e1b8c0ac80c505ee1c5c1258730804f000438d80bb0e2e0d6c0ed401f852a06b439881530dc6006e0ac830d0189000e0b2800309ce01ac47c89070e62007c129800309ce01ac16885750302048400d88f9001e146c2848243120e1c942d3857708b2159c2c586ad048a1aec38e86f3079e138c033870f014206e43718313017a01d200fc00305a2139c47c806b0242003c2ba8181120e) (ReplayFast.packedGroup 6 0xb28009000e002c00084810431000639880010b4e002400581eb0462001415782c90e1e001c001810d001a1cbc0d680e30e2e01940b581e903761eec0e5804d043e085416f83cf08fe02ba005c005055e0004164870f000609f400580150e5d002e0048007080e0db40a987308007000c3698007000a0b3c00180190012034c273800d05921c3c00082af0e3a1cc41aa85a7001e004447686010c061aec20a883b001500460d280f1002d003e00282cf000e000c00c871d001a0abc164870f09ce002406980010e62169c27181e3006610b438b81d3007e0d6c0ae8625071a025424d85d30775002e078801080131b8c0038009000a0b3c0018019001a0b24387800100721c740e6801b0bca03343b281250e6100260038407001a0014164870f059e000415780030dc6002436a88830016046c0ff830d0e2e0d6c11d4009801a003c0f1800505921c3c13e83ad00020abc048872f0ada06b425684e1106e01a400488750c26186439886950b8a015c4a181af010a0442007c72f000a0b24387800d00020abc00186d3012220dc30d85e90bd61c72005c1e10dad002600282c90e1e15b4003800d055e13c421884ad03c6086c270807a800f001c371800900020014164870f001a1c9401c80131302002c007801d0e61002e00282c90e1e1c94000803908520264157800d0ade00240098017106a186c2f481610c261d7413e82cf00160074004801313021cc200ec5a703e9002e18d8231021205ac06b80f5068e1eec45b82250016076200bc31b032e069411282310f76035c1c340138a12004c398800906360512009c725000200e4214800505921c3c04c800d04fa0abc22c80130aee169c01981751256037c0cd81ab0c4217942d981610441004e000872508b200e4214800505921c3c04c800d04fa15bc15785770b4e05d42c5892b035a066c0d586ad0d721acc31085e5027619ac0b088b706c20e6a008c2310636035c2a3886f03d1003e118800906360014164800309ce03c406b854d03d200843dd83e107f6003a004c00300020014164870f001a1c9413e82af0e2e004400481190dae11642d38013034a080420540098e2e000400282c90e1e0034392800704fa15bc15780990852002405186130c361d7412285e90cde0d5c1ac8161114e17442e085ed0b0e0d6c3e682db01920402004c00505921c3c38b82f500060abc000800d0e4a001c13e800900221c64061896101520f3a008c0070dc500262b782eb00121b1c0e8809908520d6c309861b0c921d7412285e90cde032406583570ec2058445385850d0a115c00b400985d615bc19a81eb025e170c3598009040a1b5a004c12f0c2609143ae83570c3619bc2f4856f013210a41ac81610b821a6408b8211012d001e0008003000a0abc164870f0e4a001c0048011000e1cc2008c5a706220162004c6d704fa15dc2d3878c800f000c369800505921c3c001894f0e4a004400e801100020564392842900060014164810d01821c3c4a7845b001a0b3c15782d704960c742cd898103aa21ac186810b07d203bc05580e50c3607242f280290056171c337843d000e03740238113001204cc08181870b69007600081590852116c006800505921c3c16782af0e2e039c17b88af006e2164309861b0aba00ac01785c7029a01fc02b886b01610046000872508520014164870f0006253c22d82af09ce0334291830d03bd003600282cf0de5000600f800d0002009c11880610e1e0074273802301e206dc398854d032a009417580770622004438b86e3020e04b2012c025000201843878005003a139c01187310ad203c401c82af0992065c13e8291082a180c476871c803b00e400080610e1e00b400f801c805b007c01689930e5d00b600f86f30e3a009c00080570e6208c4030870f00721cbc0d68031005a062401a403180ee0c4438b86e30346076a016c00100c21c3c0d684ad02f20014157818a804f0004030801f000a000c16a400182ca007c000800d89e20032000c71d004a007c000800505921c3c4358039055e078c47686010c061d7434580f7003a074c0c280e8804b1bcc00fc005059e0592000c00500021c6c01182c90e621c3c187801e8047139c000871b000a0b3c0068523114207cc0c6800e803f0014000871b059e1bcc27381ed001a007c38e400d8006003200fc56903ee00e2006c16700e1001600186d3000a007c000871b0006008c2d38027095a00343878025005a00c40b68717007a010422f80910075010601686e2807b0b040d680690dc500c6000871b000a007c01384ad0046169c006870f004a08c41c1834703ce1bcc000871b000a007c01384ad0046169c006870f004a08c41c58003005a0e0c0a0818300de01742798744805b000438d8005003e009c25680230b4e00343878025046212cc1d680bb03d61c5c1c5838300ee05444a0825102c600c4379400d80021c6c006872502be007c011802d08be1b8a018c4f3046900b600f802700c2144c000871b095a001426f85650046169c2bb858b0d5a1acc35b86950d1a1a0c2d084b9005a052c0ac803104ea1bca018c38b065a1b8a016c0010e36009c256800509be007c01185a7085a0eb425186f3075e13cc13a84d50469003600f80270aca008c2d38577000a000438d8459001a1c3c03085130f7d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723844 : (runProg 6 (evenMask 217) (s1723844,get4 s1723844 0) p1723844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h27 h43 h120 h122 h123 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u51 := (R (R (R Z4142 u43 43) u107 107) u115 115)
  have u63 := (R (R (R Z4146 u43 43) u107 107) u127 127)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s1723844 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1007,(R u57 Z2070 57),Z3508⟩,⟨(R u65 Z415 65),(R u57 Z1244 57),Z2374,Z3760⟩,⟨(R Z621 u5 5),Z1511,(R u37 Z2716 37),(R (R Z4009 u43 43) u107 107)⟩,⟨Z805,Z1632,(R u63 (R u57 Z3117 57) 63),Z805⟩⟩,⟨⟨(R u65 Z69 65),Z1077,(R (R Z2167 u105 105) u122 122),Z3574⟩,⟨Z460,(R (R Z1338 u89 89) u122 122),Z2458,Z3833⟩,⟨Z699,Z1532,Z2788,Z4108⟩,⟨Z871,Z1758,(R u63 Z3225 63),Z871⟩⟩,⟨⟨(R Z188 u67 67),(R u7 Z1145 7),(R u37 Z2281 37),Z3644⟩,⟨Z489,Z1408,Z2566,Z3883⟩,⟨(R u71 Z739 71),Z1549,(R u120 Z2888 120),(R u71 Z739 71)⟩,⟨Z899,(R Z1865 u99 99),Z3328,Z899⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1199,Z2346,Z3696⟩,⟨Z571,(R (R Z1495 u89 89) u125 125),(R u51 Z2651 51),Z3971⟩,⟨Z776,(R u63 (R u27 Z1571 27) 63),(R u57 Z2928 57),Z776⟩,⟨(R u27 Z922 27),(R u101 Z1933 101),Z3427,(R u27 Z922 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1021,Z2122,Z3515⟩,⟨Z443,(R u57 (R u27 Z1251 27) 57),Z2380,Z3775⟩,⟨Z635,Z1515,Z2753,Z4018⟩,⟨(R u1 Z814 1),(R Z1657 u128 128),Z3158,(R u1 Z814 1)⟩⟩,⟨⟨Z141,Z1113,Z2236,Z3589⟩,⟨Z472,(R (R u27 Z1364 27) u59 59),(R Z2486 u128 128),Z3866⟩,⟨Z704,Z1536,(R u120 Z2793 120),Z4134⟩,⟨Z877,(R Z1763 u97 97),(R u63 Z3268 63),Z877⟩⟩,⟨⟨Z261,(R u71 Z1169 71),(R u101 Z2304 101),Z3656⟩,⟨(R u27 Z496 27),(R u124 Z1433 124),(R (R Z2589 u113 113) u122 122),Z3940⟩,⟨(R u71 Z749 71),(R u27 Z1554 27),(R (R u120 Z2909 120) u128 128),(R u71 Z749 71)⟩,⟨Z905,(R u101 Z1891 101),Z3338,Z905⟩⟩,⟨⟨(R u7 Z341 7),(R u120 Z1212 120),Z2359,Z3708⟩,⟨Z589,(R (R Z1499 u89 89) u125 125),(R u120 Z2685 120),Z3978⟩,⟨Z785,(R (R Z1604 u91 91) u127 127),(R u57 Z2953 57),Z785⟩,⟨(R u51 (R u27 Z935 27) 51),(R u101 Z1939 101),Z3437,(R u51 (R u27 Z935 27) 51)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1032,Z2140,Z3550⟩,⟨Z452,Z1310,(R u63 Z2392 63),Z3782⟩,⟨Z659,Z1519,Z2770,Z4027⟩,⟨(R u65 Z840 65),Z1724,Z3182,(R u65 Z840 65)⟩⟩,⟨⟨Z159,Z1126,(R u124 Z2263 124),Z3613⟩,⟨Z478,(R u27 Z1395 27),(R u57 (R u51 Z2503 51) 57),Z3875⟩,⟨(R u7 Z714 7),Z1540,Z2799,(R (R Z4145 u43 43) u107 107)⟩,⟨Z881,Z1822,Z3318,Z881⟩⟩,⟨⟨Z293,(R u71 Z1175 71),Z2332,Z3663⟩,⟨Z546,(R u124 Z1439 124),(R u51 Z2607 51),Z3951⟩,⟨Z764,(R u63 (R u27 Z1560 27) 63),(R u57 Z2916 57),Z764⟩,⟨Z909,(R u37 Z1906 37),Z3384,Z909⟩⟩,⟨⟨(R u71 Z366 71),(R u120 Z1223 120),Z2366,Z3715⟩,⟨Z595,Z1503,(R u124 (R u120 Z2690 120) 124),Z3990⟩,⟨Z795,Z1612,(R u124 (R u123 Z3086 123) 124),Z795⟩,⟨Z974,Z2022,Z3446,Z974⟩⟩⟩,⟨⟨⟨Z61,Z1058,Z2156,Z3568⟩,⟨Z456,Z1314,Z2435,Z3801⟩,⟨Z680,Z1528,(R Z2776 u56 56),Z4070⟩,⟨Z865,Z1732,(R (R (R Z3206 u122 122) u125 125) u128 128),Z865⟩⟩,⟨⟨Z183,(R u7 Z1132 7),(R u124 Z2269 124),Z3618⟩,⟨Z483,(R u27 Z1400 27),Z2562,Z3879⟩,⟨(R u7 Z723 7),Z1544,(R u63 Z2821 63),(R u7 Z723 7)⟩,⟨Z887,Z1843,Z3323,Z887⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1187,Z2341,Z3670⟩,⟨Z553,Z1469,(R (R u51 Z2618 51) u59 59),Z3960⟩,⟨Z771,(R u27 Z1565 27),(R u57 Z2924 57),Z771⟩,⟨Z914,(R u37 Z1910 37),Z3390,Z914⟩⟩,⟨⟨(R u1 Z392 1),(R u120 Z1228 120),Z2370,Z3756⟩,⟨Z599,Z1507,Z2700,Z3997⟩,⟨Z800,Z1628,(R u57 Z3110 57),Z800⟩,⟨Z994,(R u120 Z2054 120),Z3467,Z994⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1010,(R u57 Z2074 57),Z3509⟩,⟨(R u65 Z418 65),(R u57 Z1245 57),Z2375,Z3762⟩,⟨(R Z625 u5 5),Z1512,Z2722,Z4010⟩,⟨Z806,(R Z1654 u128 128),(R u63 (R u57 Z3118 57) 63),Z806⟩⟩,⟨⟨(R u65 Z70 65),Z1083,(R (R Z2168 u105 105) u122 122),Z3575⟩,⟨Z461,(R (R Z1339 u89 89) u122 122),Z2461,Z3835⟩,⟨Z701,Z1533,(R u120 Z2790 120),Z4112⟩,⟨Z873,(R Z1759 u97 97),(R u63 (R Z3233 u59 59) 63),Z873⟩⟩,⟨⟨(R Z189 u67 67),(R u7 Z1148 7),(R u37 Z2287 37),Z3645⟩,⟨Z490,Z1411,Z2567,Z3884⟩,⟨(R u71 Z740 71),Z1551,(R u120 Z2904 120),(R u71 Z740 71)⟩,⟨Z901,(R Z1868 u99 99),Z3333,Z901⟩⟩,⟨⟨(R u7 Z338 7),(R Z1205 u56 56),Z2348,Z3699⟩,⟨Z572,(R (R Z1496 u89 89) u125 125),(R u51 Z2657 51),(R (R Z3972 u43 43) u107 107)⟩,⟨Z777,(R u63 (R u27 Z1572 27) 63),(R (R u57 Z2929 57) u59 59),Z777⟩,⟨(R u51 (R u27 Z926 27) 51),(R u101 Z1934 101),Z3432,(R u51 (R u27 Z926 27) 51)⟩⟩⟩,⟨⟨⟨Z35,Z1022,Z2126,Z3522⟩,⟨Z444,(R u57 Z1254 57),Z2381,Z3776⟩,⟨Z644,Z1516,Z2758,Z4022⟩,⟨(R u1 Z817 1),(R Z1658 u128 128),Z3179,(R u1 Z817 1)⟩⟩,⟨⟨Z155,Z1121,Z2238,Z3591⟩,⟨Z473,(R (R u27 Z1365 27) u59 59),(R Z2487 u128 128),Z3868⟩,⟨(R u7 Z707 7),Z1537,(R u120 Z2794 120),Z4138⟩,⟨Z878,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R u63 Z3274 63),Z878⟩⟩,⟨⟨Z264,(R u71 Z1171 71),(R (R Z2325 u105 105) u125 125),Z3658⟩,⟨(R u27 Z499 27),(R u124 Z1435 124),(R (R Z2591 u113 113) u122 122),Z3941⟩,⟨Z758,(R u63 Z1557 63),(R (R u120 Z2910 120) u128 128),Z758⟩,⟨Z906,(R u101 Z1892 101),Z3339,Z906⟩⟩,⟨⟨(R u7 Z344 7),(R u120 Z1217 120),Z2361,Z3710⟩,⟨Z590,Z1500,(R u120 Z2686 120),Z3980⟩,⟨Z787,(R (R Z1605 u91 91) u127 127),(R u57 Z2954 57),Z787⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),(R u101 Z1940 101),Z3439,(R (R (R Z969 u67 67) u91 91) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1046 u5 5),Z2141,Z3563⟩,⟨Z453,Z1311,(R (R Z2404 u39 39) u43 43),Z3783⟩,⟨Z675,Z1520,Z2771,Z4028⟩,⟨(R u65 Z843 65),Z1726,Z3183,(R u65 Z843 65)⟩⟩,⟨⟨Z161,Z1127,(R u124 Z2265 124),Z3614⟩,⟨Z479,(R u27 Z1396 27),Z2541,Z3876⟩,⟨(R u7 Z716 7),Z1541,Z2804,Z4147⟩,⟨Z882,Z1831,Z3319,Z882⟩⟩,⟨⟨(R Z295 u69 69),Z1182,Z2335,Z3665⟩,⟨Z547,(R u124 Z1440 124),(R u51 Z2613 51),(R (R Z3952 u43 43) u107 107)⟩,⟨Z765,(R u63 Z1562 63),(R u57 Z2917 57),Z765⟩,⟨Z910,(R u37 Z1907 37),Z3385,Z910⟩⟩,⟨⟨(R u71 Z367 71),(R u120 Z1224 120),Z2367,Z3733⟩,⟨Z596,Z1504,(R u124 (R u120 Z2691 120) 124),(R (R Z3991 u43 43) u107 107)⟩,⟨Z796,Z1614,(R u124 (R u123 Z3088 123) 124),Z796⟩,⟨Z982,Z2029,Z3449,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1072 u69 69),Z2158,Z3569⟩,⟨Z457,Z1325,Z2437,Z3816⟩,⟨Z682,Z1529,(R u120 Z2780 120),(R (R Z4071 u43 43) u107 107)⟩,⟨Z866,(R Z1735 u33 33),(R (R (R Z3207 u122 122) u125 125) u128 128),Z866⟩⟩,⟨⟨Z184,(R u7 Z1135 7),(R Z2271 u107 107),Z3619⟩,⟨Z485,(R u27 Z1402 27),Z2563,Z3880⟩,⟨Z728,Z1545,(R u63 (R u51 Z2824 51) 63),Z728⟩,⟨Z892,Z1844,Z3324,Z892⟩⟩,⟨⟨(R u71 Z320 71),Z1193,Z2342,Z3675⟩,⟨Z554,Z1470,(R (R u51 Z2620 51) u59 59),Z3961⟩,⟨Z772,(R u63 (R u27 Z1566 27) 63),(R u57 Z2925 57),Z772⟩,⟨Z916,(R u37 Z1913 37),Z3401,Z916⟩⟩,⟨⟨(R u1 Z395 1),Z1229,Z2371,Z3757⟩,⟨Z602,Z1508,(R u37 Z2703 37),Z3999⟩,⟨Z801,Z1629,(R u57 Z3111 57),Z801⟩,⟨Z995,(R u120 Z2056 120),Z3469,Z995⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1013,(R (R Z2086 u33 33) u43 43),Z3510⟩,⟨(R (R Z436 u89 89) u105 105),(R u57 (R u27 Z1248 27) 57),Z2377,Z3763⟩,⟨Z628,Z1513,(R u101 Z2729 101),Z4011⟩,⟨Z809,(R Z1655 u128 128),(R u57 Z3123 57),Z809⟩⟩,⟨⟨(R u65 Z71 65),Z1087,Z2223,Z3577⟩,⟨Z467,(R Z1340 u122 122),Z2479,Z3854⟩,⟨Z702,Z1534,(R u120 Z2791 120),(R (R Z4132 u43 43) u107 107)⟩,⟨Z875,(R Z1760 u97 97),(R u63 (R Z3234 u59 59) 63),Z875⟩⟩,⟨⟨(R Z190 u67 67),(R u71 Z1163 71),(R u37 Z2291 37),Z3651⟩,⟨Z492,Z1431,Z2586,Z3886⟩,⟨(R u71 Z745 71),Z1552,(R (R u120 Z2906 120) u128 128),(R u71 Z745 71)⟩,⟨Z902,(R Z1869 u99 99),Z3335,Z902⟩⟩,⟨⟨(R u7 Z339 7),Z1209,Z2351,Z3703⟩,⟨Z579,(R Z1497 u125 125),Z2663,Z3973⟩,⟨Z778,Z1581,(R u57 Z2951 57),Z778⟩,⟨(R u27 Z928 27),(R u101 Z1936 101),Z3433,(R u27 Z928 27)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1025,Z2138,Z3524⟩,⟨Z446,Z1288,Z2382,Z3778⟩,⟨Z652,Z1517,Z2760,Z4025⟩,⟨(R u1 Z823 1),Z1712,Z3180,(R u1 Z823 1)⟩⟩,⟨⟨Z156,Z1123,Z2241,Z3593⟩,⟨Z476,(R (R u27 Z1366 27) u59 59),(R u57 (R u51 Z2490 51) 57),Z3873⟩,⟨(R u7 Z710 7),Z1538,(R u120 Z2795 120),(R (R Z4140 u43 43) u107 107)⟩,⟨Z879,Z1818,Z3280,Z879⟩⟩,⟨⟨Z287,(R u71 Z1172 71),Z2329,Z3660⟩,⟨(R (R Z515 u3 3) u43 43),(R u124 Z1436 124),(R Z2593 u122 122),Z3942⟩,⟨Z759,(R u27 Z1558 27),(R (R u120 Z2911 120) u128 128),Z759⟩,⟨Z907,(R u101 Z1901 101),Z3351,Z907⟩⟩,⟨⟨(R u71 Z362 71),(R u120 Z1221 120),Z2362,Z3712⟩,⟨Z591,Z1501,(R u124 Z2687 124),Z3981⟩,⟨Z790,Z1606,(R u57 Z2955 57),Z790⟩,⟨Z970,(R u101 Z1941 101),Z3443,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1051,Z2143,Z3564⟩,⟨Z454,Z1312,(R (R (R Z2433 u103 103) u107 107) u127 127),Z3784⟩,⟨Z678,Z1525,Z2772,Z4032⟩,⟨(R (R Z859 u89 89) u113 113),Z1728,Z3184,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R Z164 u3 3),Z1128,(R u124 Z2266 124),Z3615⟩,⟨Z480,(R u27 Z1397 27),Z2548,Z3877⟩,⟨(R u7 Z720 7),Z1542,Z2806,Z4151⟩,⟨Z883,Z1839,Z3321,Z883⟩⟩,⟨⟨(R u7 Z304 7),Z1183,Z2339,Z3666⟩,⟨Z548,(R Z1441 u91 91),(R (R u51 Z2615 51) u59 59),Z3954⟩,⟨Z768,(R u63 Z1563 63),(R u57 Z2918 57),Z768⟩,⟨Z912,(R u37 Z1908 37),Z3386,Z912⟩⟩,⟨⟨(R u71 Z368 71),(R u120 Z1226 120),Z2368,Z3746⟩,⟨Z597,Z1505,(R u120 Z2692 120),Z3992⟩,⟨Z797,Z1618,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z797⟩,⟨Z991,(R (R Z2034 u39 39) u56 56),Z3456,Z991⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1075 u69 69),(R (R Z2164 u105 105) u122 122),Z3570⟩,⟨Z458,(R (R Z1336 u89 89) u122 122),Z2439,Z3823⟩,⟨Z683,Z1530,(R u120 Z2781 120),(R (R Z4106 u43 43) u107 107)⟩,⟨Z868,Z1749,(R (R Z3209 u122 122) u125 125),Z868⟩⟩,⟨⟨Z185,(R u7 Z1139 7),Z2276,Z3620⟩,⟨Z486,Z1405,Z2564,Z3881⟩,⟨(R u71 Z733 71),Z1546,(R u120 Z2836 120),(R u71 Z733 71)⟩,⟨Z895,Z1855,Z3325,Z895⟩⟩,⟨⟨(R u71 Z321 71),Z1194,Z2343,Z3689⟩,⟨Z569,Z1476,Z2647,Z3962⟩,⟨Z774,(R u63 Z1568 63),(R u57 Z2926 57),Z774⟩,⟨Z917,Z1931,Z3413,Z917⟩⟩,⟨⟨(R u1 Z398 1),(R u57 (R u27 Z1239 27) 57),Z2372,Z3758⟩,⟨Z605,Z1509,(R u37 Z2706 37),Z4005⟩,⟨Z803,Z1630,(R u57 Z3112 57),Z803⟩,⟨Z996,(R u120 Z2057 120),Z3477,Z996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1018,Z2117,Z3512⟩,⟨Z440,(R u57 (R u27 Z1250 27) 57),Z2378,Z3764⟩,⟨Z631,Z1514,(R (R Z2748 u113 113) u125 125),Z4015⟩,⟨Z811,(R Z1656 u128 128),(R u57 Z3124 57),Z811⟩⟩,⟨⟨Z87,Z1102,Z2234,Z3579⟩,⟨Z469,(R (R u27 Z1363 27) u59 59),(R Z2482 u128 128),Z3861⟩,⟨Z703,Z1535,(R u120 Z2792 120),Z4133⟩,⟨Z876,(R Z1761 u97 97),(R u63 Z3267 63),Z876⟩⟩,⟨⟨Z247,(R u71 Z1165 71),Z2299,Z3654⟩,⟨Z493,Z1432,(R (R Z2588 u113 113) u122 122),Z3939⟩,⟨(R u71 Z748 71),Z1553,(R (R u120 Z2907 120) u128 128),(R u71 Z748 71)⟩,⟨Z904,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3337,Z904⟩⟩,⟨⟨(R u7 Z340 7),Z1210,Z2358,Z3707⟩,⟨Z581,(R (R Z1498 u89 89) u125 125),(R u124 (R u120 Z2684 120) 124),Z3974⟩,⟨Z780,Z1582,(R u57 Z2952 57),Z780⟩,⟨(R u51 (R u27 Z932 27) 51),(R u101 Z1937 101),Z3434,(R u51 (R u27 Z932 27) 51)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1028,Z2139,Z3534⟩,⟨Z450,Z1309,(R u63 Z2385 63),Z3780⟩,⟨Z653,Z1518,Z2762,(R (R Z4026 u43 43) u107 107)⟩,⟨Z833,Z1723,Z3181,Z833⟩⟩,⟨⟨Z158,Z1124,(R u124 Z2261 124),Z3602⟩,⟨Z477,Z1394,(R u57 Z2497 57),Z3874⟩,⟨(R u7 Z713 7),Z1539,Z2797,(R (R Z4141 u43 43) u107 107)⟩,⟨Z880,Z1819,Z3317,Z880⟩⟩,⟨⟨Z290,(R u71 Z1174 71),Z2330,Z3661⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R u124 Z1438 124),(R u51 Z2601 51),Z3948⟩,⟨Z761,(R u27 Z1559 27),(R u57 Z2915 57),Z761⟩,⟨Z908,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3382,Z908⟩⟩,⟨⟨(R u71 Z365 71),Z1222,Z2365,Z3713⟩,⟨Z593,Z1502,(R u124 Z2688 124),Z3987⟩,⟨Z794,Z1607,(R u57 Z2956 57),Z794⟩,⟨Z971,Z2011,Z3445,Z971⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1054,Z2154,Z3566⟩,⟨Z455,Z1313,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3789⟩,⟨Z679,Z1527,Z2773,(R (R Z4057 u43 43) u107 107)⟩,⟨Z864,Z1730,(R (R (R Z3205 u122 122) u125 125) u128 128),Z864⟩⟩,⟨⟨Z181,Z1129,(R u124 Z2268 124),Z3616⟩,⟨Z482,(R u27 Z1399 27),Z2560,Z3878⟩,⟨(R u7 Z722 7),Z1543,(R u63 (R u51 Z2817 51) 63),Z4156⟩,⟨Z884,Z1842,Z3322,Z884⟩⟩,⟨⟨(R u7 Z314 7),Z1184,Z2340,Z3668⟩,⟨Z551,Z1447,(R (R u51 Z2616 51) u59 59),Z3958⟩,⟨Z770,(R u27 Z1564 27),(R u57 Z2923 57),Z770⟩,⟨Z913,(R u37 Z1909 37),Z3388,Z913⟩⟩,⟨⟨(R u1 Z389 1),(R u120 Z1227 120),Z2369,Z3752⟩,⟨Z598,Z1506,(R u124 Z2693 124),Z3993⟩,⟨Z798,Z1627,(R u63 (R u57 Z3106 57) 63),Z798⟩,⟨Z992,(R u120 Z2051 120),Z3458,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1076,(R (R Z2166 u105 105) u122 122),Z3572⟩,⟨Z459,(R (R Z1337 u89 89) u122 122),Z2442,Z3830⟩,⟨Z690,Z1531,(R u120 Z2783 120),Z4107⟩,⟨Z869,Z1752,(R (R Z3210 u122 122) u128 128),Z869⟩⟩,⟨⟨Z186,(R u7 Z1143 7),(R u37 Z2278 37),Z3632⟩,⟨Z488,Z1406,Z2565,Z3882⟩,⟨(R u71 Z736 71),Z1547,(R (R (R Z2858 u103 103) u115 115) u127 127),(R u71 Z736 71)⟩,⟨Z897,Z1862,Z3327,Z897⟩⟩,⟨⟨(R u71 Z330 71),Z1196,Z2345,Z3690⟩,⟨Z570,Z1487,(R u51 Z2650 51),Z3968⟩,⟨Z775,(R u63 Z1569 63),(R u57 Z2927 57),Z775⟩,⟨(R u27 Z919 27),(R u101 Z1932 101),Z3424,(R u27 Z919 27)⟩⟩,⟨⟨Z410,(R u57 Z1242 57),Z2373,Z3759⟩,⟨(R Z620 u5 5),Z1510,(R u37 Z2710 37),Z4008⟩,⟨Z804,Z1631,(R u63 (R u57 Z3116 57) 63),Z804⟩,⟨Z1004,(R Z2059 u103 103),Z3488,Z1004⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723844 ok1723844)
