import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819226795) (lf 136903762026649) (lf 3424553)) (node (lf 3288604689) (lf 9224227824150619963546) (lf 1062977070778040484) (lf 3457381)) (node (lf 120409073885339) (lf 55530236715013) (lf 139104127590605) (lf 116558433779736)) (node (lf 24741763391493) (lf 14027399313) (lf 1007723) (lf 13893058618))) (node (node (lf 11074117765) (lf 12953460909) (lf 53332555767885) (lf 3522871)) (node (lf 15944596496403) (lf 103916399599773) (lf 57731273498665) (lf 3391859)) (node (lf 6936696433977169445004) (lf 1630279) (lf 130857723101360) (lf 125354795368476)) (node (lf 88859811084653856798556166) (lf 102762974726248130400632900) (lf 16980590780) (lf 125357211287616))) (node (node (lf 40133852209157) (lf 12550824083) (lf 1004422578034032798) (lf 3408201)) (node (lf 1237015) (lf 35738356211743) (lf 16712016073) (lf 3441023)) (node (lf 14966579351) (lf 8560262138234951729288) (lf 111830139851395718072385586) (lf 125355600674856)) (node (lf 11342749833) (lf 103367511432038939215151126) (lf 3391749) (lf 123158724870216))) (node (node (lf 95118293049477) (lf 16711688375) (lf 15504023779) (lf 3359063)) (node (lf 18143619768329) (lf 12953575585) (lf 68726792478765) (lf 15301927012)) (node (lf 123708011454623) (lf 13758931085) (lf 974935) (lf 138550008840236)) (node (lf 26941055131685) (lf 53332287332425) (lf 3408153) (lf 126458065109076)))) (node (node (node (lf 1204359) (lf 16040583343) (lf 136903761928345) (lf 3309867)) (node (lf 14026940557) (lf 35738222026781) (lf 1892455) (lf 3408231)) (node (lf 120409073868947) (lf 97926681079912863791333380) (lf 7449960495) (lf 126454038577176)) (node (lf 11611185315) (lf 6107603027) (lf 16980599019) (lf 125356808634426))) (node (node (lf 13221798021) (lf 7084346957107568115856) (lf 51132995575837) (lf 3506491)) (node (lf 46731190542357) (lf 12953559197) (lf 15638257893) (lf 3449251)) (node (lf 846764701413179532) (lf 127008023060679) (lf 1007733) (lf 94569274638376)) (node (lf 8486322024707362447494) (lf 102762974726246480931749908) (lf 14093861976347205419070) (lf 13423370312))) (node (node (lf 40134926082057) (lf 1351829) (lf 123709958062288) (lf 3162443)) (node (lf 47830836387863) (lf 4228341815) (lf 9150634525732254580904) (lf 11275395112)) (node (lf 35736342749213) (lf 1794253) (lf 2023603) (lf 100067101294636)) (node (lf 32438613270563) (lf 9076798002144061571270) (lf 3522821) (lf 14228774996))) (node (node (lf 918828892453707908) (lf 2040001) (lf 15504007331) (lf 3539287)) (node (lf 10330573015638421454856) (lf 565315) (lf 68726792233005) (lf 16912539772)) (node (lf 123708011454609) (lf 778319) (lf 7986667575) (lf 109963377180726)) (node (lf 130303739076749) (lf 12691792317210438467608) (lf 3522841) (lf 125358687682646)))) (node (node (node (lf 1597603) (lf 35737416622121) (lf 6376104027) (lf 3457325)) (node (lf 11879587985) (lf 35738221912093) (lf 135805726941351) (lf 3228009)) (node (lf 18143888236557) (lf 125908377215173) (lf 16040911023) (lf 94568469331996)) (node (lf 15369347237) (lf 14698586323) (lf 16846119099) (lf 12885450816))) (node (node (lf 581639) (lf 3691405331) (lf 1826911) (lf 3408193)) (node (lf 10537312403) (lf 12684992669) (lf 15638257865) (lf 3391869)) (node (lf 6375596059) (lf 1646665) (lf 974947) (lf 11274838056)) (node (lf 57727649128487) (lf 118761551708356) (lf 8389402689) (lf 15302418532))) (node (node (lf 6198790635083801870468) (lf 11437512784544503578662) (lf 1013431976446263456) (lf 3293515)) (node (lf 84023517546408279781031942) (lf 106115691405471) (lf 16040960235) (lf 12885426183)) (node (lf 53328528777241) (lf 1794243) (lf 1859795) (lf 109962706092076)) (node (lf 102816082665643) (lf 9076798002144061472918) (lf 3244303) (lf 15436734566))) (node (node (lf 1695889) (lf 16711688361) (lf 107598678076773038304280612) (lf 3277149)) (node (lf 1269787) (lf 1614019) (lf 15906726061) (lf 100065759117336)) (node (lf 11208532131) (lf 1827023) (lf 16577781975) (lf 123157516910646)) (node (lf 8707709976289488437388) (lf 123709622509769) (lf 3490077) (lf 126458870415456)))) (node (node (node (lf 10000343173) (lf 35737416572945) (lf 53332555817045) (lf 3408183)) (node (lf 10134659219) (lf 106115557187741) (lf 9076843046387410583718) (lf 3285391)) (node (lf 85835946946058649289785356) (lf 125908377182341) (lf 15906709713) (lf 109961632350236)) (node (lf 30239321546787) (lf 14698569875) (lf 114852565098911132447113276) (lf 13893107776))) (node (node (lf 1630343) (lf 1466531) (lf 105784551419033653416149022) (lf 3162439)) (node (lf 14295441557) (lf 1564735) (lf 15638241481) (lf 3539325)) (node (lf 14966595743) (lf 99135754527527676485877768) (lf 1007699) (lf 13892911144)) (node (lf 10920940888539839889416) (lf 118761551593620) (lf 3252619) (lf 16913031292))) (node (node (lf 24740957888517) (lf 1581239) (lf 7181475939) (lf 3391829)) (node (lf 6715326495144419672198) (lf 860289795624386718) (lf 9224444023324234498218) (lf 1695879)) (node (lf 53328528744465) (lf 6241755205) (lf 8389566565) (lf 123156845821996)) (node (lf 129205167022243) (lf 48934106603593) (lf 3457297) (lf 16913129596))) (node (node (lf 927837191354318982) (lf 138001528610971) (lf 107598678076773038304034852) (lf 3514795)) (node (lf 10404368998033204142098) (lf 1613893) (lf 15906676909) (lf 13087473688)) (node (lf 8338730055520019054755) (lf 12396644407632502292496) (lf 16712130777) (lf 138550679928886)) (node (lf 11879702695) (lf 123709622493385) (lf 3227943) (lf 138553766936676))))) (node (node (node (node (lf 1204357) (lf 16040452267) (lf 136904298930377) (lf 3457321)) (node (lf 5436088337) (lf 9224218816401005428890) (lf 1044961022799544484) (lf 3506533)) (node (lf 102815008776339) (lf 55531042086981) (lf 139104127393965) (lf 117657945423896)) (node (lf 55528357437477) (lf 15101206673) (lf 1007707) (lf 116560715481146))) (node (node (lf 13221601413) (lf 11879686289) (lf 68725987057749) (lf 3359035)) (node (lf 46730922074131) (lf 139100906021037) (lf 57731273269289) (lf 3424627)) (node (lf 846764701413228692) (lf 56630687899719) (lf 130857454665904) (lf 126454307012636)) (node (lf 127005338427555) (lf 102762089264516544363790356) (lf 139105000063164) (lf 126456722931776))) (node (node (lf 40134925950981) (lf 1466517) (lf 1843297) (lf 3457353)) (node (lf 30238247673875) (lf 4362592311) (lf 16712016041) (lf 3539327)) (node (lf 14966841503) (lf 8560262142083443769480) (lf 2056439) (lf 126455112319016)) (node (lf 11879653513) (lf 103367511405016791359471638) (lf 3424517) (lf 126457259802696))) (node (node (lf 112711552966797) (lf 16711606441) (lf 15772459235) (lf 3408215)) (node (lf 18143619751945) (lf 12953559201) (lf 68726792429645) (lf 2031623)) (node (lf 106113677893777) (lf 15906480269) (lf 974903) (lf 102266795671606)) (node (lf 59926403964965) (lf 53332287332377) (lf 3424537) (lf 16644735060)))) (node (node (node (lf 1335431) (lf 1450033) (lf 8265118743802991411352) (lf 3375405)) (node (lf 10805715081) (lf 33539064438813) (lf 108203214782563847118798886) (lf 3424615)) (node (lf 981871590655615122) (lf 117111747322053) (lf 13503516619794991923246) (lf 16644243480)) (node (lf 15369281699) (lf 5704933395) (lf 16980599003) (lf 126456320278586))) (node (node (lf 73735) (lf 1466419) (lf 68725718556701) (lf 3522875)) (node (lf 46730922074117) (lf 16980123837) (lf 136904835916005) (lf 3187075)) (node (lf 2214846487) (lf 7896134315035445444742) (lf 958563) (lf 100066832859176)) (node (lf 1384489) (lf 102762974726248130400518164) (lf 1024097) (lf 14228676692))) (node (node (lf 110512261111941) (lf 103366039732372) (lf 1013431976446263456) (lf 3195211)) (node (lf 47832447000599) (lf 4228309039) (lf 1925227) (lf 11543830572)) (node (lf 35736342749209) (lf 1925325) (lf 2056419) (lf 102266124582956)) (node (lf 58827831877675) (lf 8191327264458147414166) (lf 3547567) (lf 14362992726))) (node (node (lf 9961593105864873607174) (lf 1384601) (lf 15772442787) (lf 3227993)) (node (lf 10330573015638421438472) (lf 581699) (lf 13429788191944845393964) (lf 85772107743256)) (node (lf 7084274890716363292816) (lf 909391) (lf 16712130791) (lf 13893025846)) (node (lf 6936768500368374268044) (lf 123709622509781) (lf 3326235) (lf 16644751446)))) (node (node (node (lf 873787397950718084) (lf 35737416605737) (lf 104576584825608357357961242) (lf 3522861)) (node (lf 7674638256168252833928) (lf 68723570745373) (lf 9076870068535266394310) (lf 3391851)) (node (lf 51129505521691) (lf 117111478853765) (lf 1076488969238724782) (lf 100066027552796)) (node (lf 15369281669) (lf 14295916691) (lf 1135045110511911098) (lf 13087801408))) (node (node (lf 1122439) (lf 3959840803) (lf 6510338135) (lf 3440961)) (node (lf 117108525670547) (lf 16980091053) (lf 15638257833) (lf 3416479)) (node (lf 4228112407) (lf 44535120453641) (lf 974931) (lf 13087604776)) (node (lf 57727112241161) (lf 118761551708308) (lf 3187075) (lf 2031683))) (node (node (lf 7379454317793297612932) (lf 11437512784544503578646) (lf 123709555343520) (lf 3342667)) (node (lf 100615985488019) (lf 105015911309487) (lf 16846266603) (lf 12886007872)) (node (lf 35736342732817) (lf 1925339) (lf 1859763) (lf 13892943916)) (node (lf 102815948431523) (lf 9076798001593970114710) (lf 3260687) (lf 2031695))) (node (node (lf 1433759) (lf 94905178124558541550665770) (lf 107598382910851810972958756) (lf 3277151)) (node (lf 32437673631771) (lf 1630403) (lf 139104127639781) (lf 102264782405656)) (node (lf 11476967587) (lf 1958095) (lf 16577781943) (lf 125356540198966)) (node (lf 3288719399) (lf 136904298930391) (lf 3522845) (lf 16644833376)))) (node (node (node (lf 11074084997) (lf 11215908654132681342992) (lf 68725718605909) (lf 3424567)) (node (lf 10403111059) (lf 12685107373) (lf 9076870068535266164902) (lf 3309935)) (node (lf 85837127663781805736280084) (lf 7822338331541218279556) (lf 15906513073) (lf 116558702215196)) (node (lf 30239724216359) (lf 1744981) (lf 139105067180221) (lf 116561118134336))) (node (node (lf 13745036271621) (lf 1466515) (lf 123710025195735) (lf 3211591)) (node (lf 10537312389) (lf 35738356244535) (lf 15638241449) (lf 3359103)) (node (lf 10671579287) (lf 99135754527527676485861384) (lf 811091) (lf 116559507521576)) (node (lf 10920940892388331929608) (lf 1761367) (lf 3285391) (lf 13893173320))) (node (node (lf 42334217805837) (lf 1499305) (lf 6778806307) (lf 3424597)) (node (lf 1253401) (lf 1581121) (lf 1941613) (lf 14228185172)) (node (lf 53330676293657) (lf 14027432133) (lf 8389566549) (lf 125355869110316)) (node (lf 1053937981860438178) (lf 48934106603545) (lf 3211543) (lf 117661971955796))) (node (node (lf 1187857) (lf 7010609527555859234970) (lf 130307766132933) (lf 3375461)) (node (lf 102815008792731) (lf 55530505183301) (lf 16980484301) (lf 109961363914776)) (node (lf 1351717) (lf 14027432137) (lf 16712016089) (lf 105565599039546)) (node (lf 12819243183) (lf 136904298930389) (lf 3309863) (lf 16644882534))))) (node (node (node (node (lf 1335429) (lf 12819226791) (lf 123709622395033) (lf 3506473)) (node (lf 82209907429036952849055752) (lf 1548349) (lf 1062975421309026468) (lf 3539301)) (node (lf 120407194820755) (lf 46734412128261) (lf 9298226494919463764140) (lf 123155503644696)) (node (lf 55528088969221) (lf 1728595) (lf 1007675) (lf 117660227125306))) (node (node (lf 11074183301) (lf 12953460905) (lf 53332555767837) (lf 3391803)) (node (lf 46731190509587) (lf 139100906021021) (lf 57731139051561) (lf 3539315)) (node (lf 846764701413228684) (lf 98530627489893313900199942) (lf 129757943038128) (lf 16644276252)) (node (lf 127005875298467) (lf 102762974726248130400632852) (lf 16980476092) (lf 16644571200))) (node (node (lf 22541666230281) (lf 1548453) (lf 123710025179345) (lf 3490121)) (node (lf 47830433718291) (lf 34638576148527) (lf 15638012073) (lf 10201653272)) (node (lf 1318945) (lf 12175328519692063703106) (lf 2023651) (lf 16644374568)) (node (lf 1400875) (lf 122610110881991) (lf 3482023) (lf 16644636744))) (node (node (lf 918820095555379332) (lf 1581225) (lf 15369789603) (lf 3473751)) (node (lf 10330573015638421454868) (lf 12953460897) (lf 68726792429613) (lf 2031751)) (node (lf 123708011454621) (lf 663631) (lf 7986798679) (lf 105565330604086)) (node (lf 26941055082509) (lf 48933972287513) (lf 3473689) (lf 138552693194836)))) (node (node (node (lf 1335443) (lf 26941189365801) (lf 9150562459341049888920) (lf 3391789)) (node (lf 11879456905) (lf 68723570860077) (lf 108203214755541699262988326) (lf 3457383)) (node (lf 1286173) (lf 125907840344261) (lf 16040943847) (lf 138548666662936)) (node (lf 15369314469) (lf 5839151123) (lf 16980598971) (lf 16644522042))) (node (node (lf 188423) (lf 3959873587) (lf 68725718491165) (lf 3350935)) (node (lf 46731190509573) (lf 106115557073053) (lf 128108608659657) (lf 3219847)) (node (lf 4228128799) (lf 8486430125394151096454) (lf 958547) (lf 102265856147496)) (node (lf 26940786663461) (lf 119311307530437) (lf 1024065) (lf 15033172035))) (node (node (lf 110511187435657) (lf 1499191) (lf 123709958062240) (lf 3244363)) (node (lf 47832446984211) (lf 4228309023) (lf 7449976939) (lf 12214919222)) (node (lf 18143888220177) (lf 1794255) (lf 2056403) (lf 105564659515436)) (node (lf 10994736874783114616866) (lf 9076798002144061571222) (lf 3162383) (lf 15033172047))) (node (node (lf 1302673) (lf 2039977) (lf 1876069) (lf 3359067)) (node (lf 88520954912905) (lf 680003) (lf 15906726117) (lf 92369177608216)) (node (lf 8265006124671624741008) (lf 1712335) (lf 16712130775) (lf 116560447045686)) (node (lf 8707709976289488486564) (lf 119311441764553) (lf 3375389) (lf 138552827412566)))) (node (node (node (lf 1089541) (lf 26941055115281) (lf 16846119067) (lf 3309873)) (node (lf 1204243) (lf 12953559227) (lf 9076870068535266394278) (lf 3244397)) (node (lf 33537319477269) (lf 125907571875973) (lf 16040960209) (lf 102265050841116)) (node (lf 8412490009117514285188) (lf 14698602707) (lf 2072701) (lf 109964048269376))) (node (node (lf 1237127) (lf 1499315) (lf 6376087639) (lf 3547567)) (node (lf 14295408787) (lf 16980091037) (lf 136904835915977) (lf 3441021)) (node (lf 10805829783) (lf 99135754527527676485877828) (lf 974899) (lf 109962437656616)) (node (lf 10920688686960707141640) (lf 972894631594852500) (lf 3195139) (lf 2031811))) (node (node (lf 1155085) (lf 11437512780695877238806) (lf 1859683) (lf 3178833)) (node (lf 118208171532435) (lf 105015911309471) (lf 15906726059) (lf 1597575)) (node (lf 53330676293661) (lf 1053962173398220994) (lf 1728691) (lf 116559775957036)) (node (lf 129205167038635) (lf 1777753) (lf 3293455) (lf 2031823))) (node (node (lf 1695903) (lf 94905178124558541550665754) (lf 107598678058756990325784612) (lf 3318163)) (node (lf 32437539397651) (lf 1728707) (lf 16980484325) (lf 105563317338136)) (node (lf 11476983971) (lf 1712209) (lf 16577650871) (lf 126456051843126)) (node (lf 4228259887) (lf 123709622509721) (lf 3178785) (lf 138553498501216)))) (node (node (node (lf 13221568645) (lf 11879702701) (lf 51133398294557) (lf 3473719)) (node (lf 7748434236364146507923) (lf 12685107357) (lf 1908841) (lf 3482023)) (node (lf 85837127663780156267462668) (lf 8412634141899923931268) (lf 130857723298000) (lf 117658213859356)) (node (lf 56628540153895) (lf 46734814781461) (lf 16980590828) (lf 117660629778496))) (node (node (lf 22541129293829) (lf 12550856883) (lf 123710025195679) (lf 3342663)) (node (lf 14295474325) (lf 4362592315) (lf 136904835899593) (lf 3383707)) (node (lf 12819095707) (lf 119310502125765) (lf 811059) (lf 117659019165736)) (node (lf 10920940892388331913224) (lf 52232775720983) (lf 3326211) (lf 116561655005256))) (node (node (lf 95118293082253) (lf 1499289) (lf 7181492323) (lf 3473749)) (node (lf 18143619768341) (lf 11806208975238779502624) (lf 68726792478821) (lf 15033171975)) (node (lf 87046201075363972919820304) (lf 15906513101) (lf 7852564565) (lf 126455380754476)) (node (lf 1053944579064422562) (lf 53332287348761) (lf 3227927) (lf 123159530176596))) (node (node (lf 3288473613) (lf 9224227824150620029098) (lf 130307497435301) (lf 3391845)) (node (lf 120407194837147) (lf 55531042054213) (lf 16980484269) (lf 10201194520)) (node (lf 24741763391523) (lf 15101206733) (lf 136905708339416) (lf 13087752250)) (node (lf 16040468655) (lf 123709622493337) (lf 3375401) (lf 138553901154406))))) (node (node (node (node (lf 1597573) (lf 16040452263) (lf 136904298930329) (lf 3522857)) (node (lf 10805715085) (lf 35738222026797) (lf 1062977070777794724) (lf 3359079)) (node (lf 120409073901723) (lf 55531042021381) (lf 1957999) (lf 125354526933016)) (node (lf 55528357404677) (lf 5839167571) (lf 8255135803) (lf 123157785346106))) (node (node (lf 13221666949) (lf 12953460881) (lf 68725718556749) (lf 3440955)) (node (lf 15944596496389) (lf 12953559213) (lf 1621353597059760200) (lf 3252619)) (node (lf 846763051944411276) (lf 98531217821735768159698950) (lf 974965) (lf 138548935098396)) (node (lf 6715398561535624495238) (lf 102762974708232082422267924) (lf 909375) (lf 138551351017536))) (node (node (lf 40134926016521) (lf 1548437) (lf 123709622460577) (lf 3539273)) (node (lf 30238650343447) (lf 34638576148511) (lf 136904835670185) (lf 11274616839)) (node (lf 18144022470681) (lf 1679555) (lf 2023635) (lf 138549740404776)) (node (lf 32438747504683) (lf 135804653084887) (lf 3514795) (lf 138551887888456))) (node (node (lf 918828891648401540) (lf 1581209) (lf 15772475619) (lf 3490135)) (node (lf 10330573011789929414664) (lf 869299194305052832) (lf 59930162339885) (lf 16912449543)) (node (lf 123708011454617) (lf 647239) (lf 7986798647) (lf 13087719478)) (node (lf 90673421238059478307602444) (lf 53332287234073) (lf 3490073) (lf 123159664394326)))) (node (node (node (lf 1597587) (lf 35737416622125) (lf 1794139) (lf 3440941)) (node (lf 14026940553) (lf 68723570860061) (lf 135805324288167) (lf 3539303)) (node (lf 18143888236565) (lf 112713432342661) (lf 16040943791) (lf 92369446043676)) (node (lf 11611185285) (lf 14430150867) (lf 16846250171) (lf 138550948364346))) (node (node (lf 319495) (lf 3691405347) (lf 105181121531399715726917660) (lf 3375425)) (node (lf 10268876947) (lf 139101174472877) (lf 16712016103) (lf 3375485)) (node (lf 6375612447) (lf 8486466157489704943750) (lf 958515) (lf 105564391079976)) (node (lf 57727112241189) (lf 119311307415701) (lf 794689) (lf 15033983072))) (node (node (lf 110512261177481) (lf 11437260579116744491030) (lf 123709957996704) (lf 3260747)) (node (lf 84023517438318590189256710) (lf 106115691405487) (lf 109412288176133265261609002) (lf 12483354682)) (node (lf 35736342732825) (lf 1925327) (lf 2056371) (lf 13087637548)) (node (lf 96218878664867) (lf 9076770979996205891734) (lf 3211535) (lf 15302516836))) (node (node (lf 1433745) (lf 2039961) (lf 107598678076773038304280644) (lf 3490139)) (node (lf 10805780617) (lf 811075) (lf 16980484331) (lf 94568200896536)) (node (lf 2886000675) (lf 1695943) (lf 16712130743) (lf 117659958689846)) (node (lf 8707709976289488486540) (lf 136903762043093) (lf 3391773) (lf 125359358771296)))) (node (node (node (lf 78582687194285503361908741) (lf 35737416605713) (lf 1126021967331868826) (lf 3359031)) (node (lf 1812111379) (lf 106115557187757) (lf 8781695141208057757862) (lf 3211631)) (node (lf 51129505521685) (lf 125908377247941) (lf 16040960177) (lf 105563585773596)) (node (lf 1368103) (lf 14430134419) (lf 8389500989) (lf 12885549120))) (node (node (lf 1368199) (lf 1532083) (lf 6376054815) (lf 3178821)) (node (lf 10268876933) (lf 139100905906333) (lf 16712016101) (lf 3473789)) (node (lf 12819112095) (lf 99135754527523827993837576) (lf 1007715) (lf 11274936360)) (node (lf 10920940892388331929636) (lf 117112082825364) (lf 3227907) (lf 16912449603))) (node (node (lf 24740957921293) (lf 11437512784544503480342) (lf 6913040483) (lf 3375445)) (node (lf 118209782145171) (lf 864796144030826654) (lf 16846282987) (lf 13422878792)) (node (lf 35736342700049) (lf 7315529805) (lf 1126035161941164210) (lf 117659287601196)) (node (lf 129205167055019) (lf 53332287348821) (lf 3326223) (lf 16912449615))) (node (node (lf 1695919) (lf 105015911211163) (lf 107598678076771388835266596) (lf 3342687)) (node (lf 50031738724379) (lf 1859779) (lf 15906676941) (lf 10201096216)) (node (lf 12013854883) (lf 53331750363153) (lf 16712130793) (lf 16644489270)) (node (lf 7449485359) (lf 136903762043081) (lf 3211559) (lf 16644866148)))) (node (node (node (lf 10000375941) (lf 12953460911) (lf 68725718605853) (lf 3506487)) (node (lf 1220629) (lf 16980091067) (lf 57731273498697) (lf 3359091)) (node (lf 85837127663781805736230924) (lf 8412670172895966150788) (lf 130857723297968) (lf 123155772080156)) (node (lf 56628540137507) (lf 51132995510293) (lf 139105000063164) (lf 123158187999296))) (node (node (lf 22541666164741) (lf 12550824099) (lf 123710025162911) (lf 3375433)) (node (lf 14295408773) (lf 35738356211759) (lf 128108474212521) (lf 3408255)) (node (lf 14966579355) (lf 8560262142083443769540) (lf 679987) (lf 123156577386536)) (node (lf 11342766217) (lf 103367511432038939215151174) (lf 3350935) (lf 117661166649416))) (node (node (lf 112710479126669) (lf 2039991) (lf 6913024035) (lf 3539285)) (node (lf 13745439023113) (lf 12953575601) (lf 59930565189677) (lf 15033491552)) (node (lf 106113677910173) (lf 15906480325) (lf 974951) (lf 16644407340)) (node (lf 1417261) (lf 48934106505241) (lf 3375385) (lf 125358553464916))) (node (node (lf 2214731785) (lf 9224227824150620029082) (lf 1062977070778040516) (lf 3424613)) (node (lf 102814874558611) (lf 46734143692805) (lf 15906480301) (lf 13892780056)) (node (lf 55528088969251) (lf 15101206729) (lf 1024123) (lf 109963645616186)) (node (lf 11745452199) (lf 136903762026697) (lf 3408169) (lf 16913465468))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc96175832486ab1b541aa401180220d52003c00706a9003e007835480271ebc00946938f72004a348c6f900251a363da80128cf31d9c00946758f26004a337c7b1002519b639980128cd71d3c009462d8f52004a1a8c35100250bce179801285eb0bd40094347868e004a178c2f100250bde17b8012800318b400045eb8c5a17aa1a2c675068901ae33a806a8ccf1a9c34846398d4e19aa2fcc6a70bf1177635385dc8be31ab42f845b58d5a16d22e4c6ab0b9118d63558638802f18d400b46078c6a181a309c6350c25175635485d48b831aa42e045d18d661742267c6b3099d16f635985bc8c4b1acc31245cd8cf21732328c6790ccd191633c8644810b1a7404246438d3a1a322ecc69d0c85104e35e84128a831a942a045d58d4615022e8c6a10a81133e34984ce882719b420945cd8cde104a1a2c651068902162ec808480d7175403545c98b9a01aa2e1c5d100d5005e2e480168b83170c00b45bd8b82005a000c5bd0001193e01688408ba7157434f42d38aba226211ec23d05a50dae1b585d288bb0bbc22e43e187c2193a22fc55d08bd21a6178886890670a1c41948138942204a428c3db10f1142e1fb887685ab08b416a41a1805e0682184c2e9061110e61b5850a86f30da421c432780620c9a192c03106490d961b2837881a300b406840cf805a033a18dc2f310a106a6178831a80a300cc02840d9806a036201bc0370351069e01b81a6863b0bc418e444186e21102197c2f3065d0cae179832a8a270dcc289432d85e60cb2029c03300a503b601980ec813700d404d48b988ae122a43cc3871033032c1e04281850201aa34cc00110f2176a2dac5b500011a5e17e83368c9706740dc462b8c6a18aa311c6bd0c4507ee04881fa84471af440c421d8446087403c45f58b1e09f22e9c3450a16192c356869682ef05dc2ab4437886e10d4416439d873a0e821e8c06b0b9a1aac2fa43cb8796151c1e842818d32174a13dc2810a9e09ea45bc78708661e1218fc2f1063d22d61058520873b14ec1ce847491670e1c1d248b186e60db429148af870e0f0a456c4b908fd22ae2ba85569153074c0bc48a78196039a452c0c301cd03b6045801901da0142329c653068921c611b829b0495212622b84a1036e226c238480f876a1554125445f870e0f6417e83a7109211ba22ec45d08be0eaa211c55b08460e9215dc2bb045a0b7440786028a7314e41d24841818e030c2dc46b785fa2102340c55b0b3221c41d24603819615a412945e98d6e1a022f1c6a90bc5172e2e585e88b9f173c03544b5896a15f22e2c5c50c05180635486009147064412548a189521202327c0a90c9d227e11682bb033a223c41881ba8c9b19341a2481b8c061a742f246599036196244ec479113719f42ff484188ae11ba34fc457070e15941d388410cae1af434f489988ea14ec1d3489787c20bf41d1464f82a2193a44ac3e50c9f012407545bb868a16ec32742c583360b1412845e78cf2179a449c54b0b39202616e88090bc514de2cc853708e122462308571065212b424c48778ad612d443b488f8ace067412841b7894206740db488d833a128c0dc488b87f60ee2330c6bd0cc1222618b83b0910f0aac2d0488588c20c442568482910710ec22448818a1a119c249487f88760e541e4487d89da118c23f487b86160ec2324c227043e01e22d9c5b30c920d1243cc6ad0b6921a62d285a109de13ec43448778652214c2a8849890eb0e1c1e048738b0a09ca438c6b50cb71aa432d42d58ac60b2412942d385a601e407d82d504fd0b4e0e882d288a30dfc228486f862211fa430c465090117c6325834485a70b4c13e45c78b8e17c2425c4f50f4109ae0e98282826f0b3c425403d84fe0a0c09b8860807700f401d826b10721bb2436c4c10af921ae2d7873e907b0c441dc426b807609ac41e460f83ce183c32d48698b160d52433c5ad0ffd21960e981ec90c716bc3f94861840201e242fc46108fd21760c4824a8bdf1acc2f7485b89ea120242cc44908a604e40b5485786be167242ac5af0e09214e1948571079d21462b5856d065d1ade34e86b6909f0c44241484d83d607b41b1806490970b4403c48498d021a7432e41fb83f604dc03c45f38b9617ca308c69d0c2119f6359867c908f13f42cf484587220eca421c387074d1836359860c8c1f1aa430747ab8f56004a420c3870aba150241fc37f068520f6136870a8813102420287f29077079c23b860f0cff1aa433f477d8efa1b3c009483984de09ac3a24837844a148a41ac56b095615f2419c2bb102120c640685fc905f084c3a846178c2e1af42ef482d80d60d142e786ad0c950eb62a883ad090520ae25b857c90530d7c2d2482787f60eca412c58d0b41208e2d787c090430e3c1e746bb89a2124a345c6a90d1518862e5862082771af435d409b8276026c06c481f8d82186e354861a903b0674245481b8d66178240cc69f0a81205e05e824a8c7b0a7412545d78c7a16fe03585bf0bad205627c819109011ac635986b09027159c22b8183033a11c4245867b0d0f1af434348118ace084c0ce82dd04a2203e317880d8d7a185a405c003001a0652404c6a90c6516e6000806b0b6a1ab42e745b7800216e42db48078d3a1a02402c6b30cb1200e04f824a875700041a285b70d4e19321d1c3a30a5a0eaa400c3110761) (q (ReplayFast.packedGroup 6 0xaac3bd814f015214bc12f87b50ec61e141ed80cb01ca177c40682c30c0520d616188b68b4718cc16e45798b42162c2d185a482ab15e43c485590f1e20d42a681550b41222e260877e82ab15e43c4878d04da1cb42ac878f106a09a43bd82b30e96084c0c182b50e2a0e3c3c283910a9a1e040aa859d10ae13bc3a7481b894a01240de881b01d1055644583b90f0e0f5420083ff02aa1bcc3bf84a5009206f430285e701d2032c45b48fd84da1cb245bc25f0ec520d63c688270f0e09a42d7877a8d77162c46d45a38f0213cc280874e8af31e342bc83fb07721e3436785a30af209bc379826d0e5a097c3b1878106220c5c3bf88270aa2151c1c783910f0a0cac3a780cb07be16c43c584ab0d7622ea2d8c52f0a5a149c0ce832311f915e63c686cf0f0e15e413786f304da1cb42d883110efe01241f382690ef6056c12f8763116e233c06080cb0f0a15b41e78835064d233e297852701d2177c406891c916f0e3c3c280cb01d2177c33088188b630ee42bcc78d0dbe1e3412f876308021bcc1f7878501960ffc367832b0efe056c1ea852f0a4e09b42bc857b0e5a012407485df101a09540cb819d0f16118424c45a38f1a064c0c5877d0726168c3c782690ef6209c2d887868b4709140c9818b0efa0e4c3c085a290b715541d945a3919e168c1db858b062e1d3a40cc52d0a4e1e1445b88188b470edc23e85a2897712ec42d48fb8c0623ec34e49218afa12bc2608326923f01042dc491d8586094a48dc0cb01c9230e12f8778916b246c24e84af0986130425b87fd0e8e1f1c3fc83e500920bf412f87790ace067445a88ff04d21e9a45ac4570aba177c2f085e50d0e19f42e285d9091611bc0dd88c30a0e136c45a491b8fea130c3a384c1096e1f1c46387f89233190c30e4917876224561d98913804e0c72488c1d902f1032606480c50b71243e11782310b6924360c181b7109217f429787aa92170c4424185510769242602484a30ace067444685d704aa06ec0c082150c9d231627288c4920f15ac24c8493120b081c0d347b58ada1ed2481c3a70cb31964073490186fe100c22948ff8152053c44a48fd8db6095247dc6510c3d23e606b839710a5210e1ed884291ef0ac4058824a91eb176432e48f3847608e434648b387b622ca478c0f3028e046a35ac6b50cb60e8a477c461102923b6119845b0ba104ae09580e691d7116423742c5845a0b123ecc22d018e1f62474c64d08b616da30ac67d100a0c1c0c282d28437185410d48e787120e8234cc45b0d3123962d284fb09de162c33548e384a21ba412948e182ae170a46fc4650909230e1ba837f0f8e012446148dd807e06140de47d9858e094a349c7d90022001c00786928f93162c337c7c90cdd19c62c585890dfe001c33848db89ea167246cc5890b16200a336c4f50cd9235e10a81bc91ab13ec4014711808a0534075466d8f9e13ec00880070cd91a9616682cb0b9d1a660bf84708d2301140ab80ea8ce31bfc2c4858b0d2110be1e883a506b210ba31bc2ab056a1c5a2d9c2b3056a1c42184c6530b66000431b82330d4a0c221acc3a506b20e9a217c5bb0ce210ba209c38901ee10741e8841288230bb417483a687a30e2420883a481a30e1c1c5869901a105761e8815c8cd71ce433548d387aa0e9c1d183870e7a0fcc212873e8cd7001c008800f0cd522b618688ac832b04a4010819491a315843f548cf8b1213cc2d1466f800e19ba466c2b50b41200e3cc880291970f9443c402b805a00ac07348c78152109446383e091931a1423a48c78bc2201444b46798b4a168427784fb0b1619e2462c18308e1230e17e833a9183056c0a7871e8cf31dac0088007001e19e245fc6610bbd22f61f180a9084a0e9245dc4610956120244cc567033a128422b848c90f3129417e82d28e9f001c3a748778faa169427784fb0e6221462c585a090830abc3d7c4fd0b491cc600387308f271f543d787929067085402b81e68c5b1d4c27d80070c5919b6007866c9007004400780070ce91ee605d80b10d191ed61f9857c8f630fcc364437787ee15f2042c37701091a5e25286968f5f16842d285890b16140c003462d801e004431647ab901a223a3d4c17b10051e4e2d085a50b12162c28187308ecf0b242b1822d05aa1ba412846918022003c348474f8022003c3be466f802219ba2dec0ad00b20bfc02181810b791ba60cd86e88e6f032c36c473380921b62398c011001e1a3237cc1c70b711ba60cc864e8dc30bfc1d146df84d21dea36dc61f0ca20f0a36cc0e70bbe203416a46d78c9e066c10681ba8baf06640be81b886cf0d9c2eb82ea8dab12ac23086cd890612041af81a88d97072443946c98ad61b16257857c8d7b060c0de46b38ac60942356c7370e6216e2355c54d076517d60e985f500211aa61e583cd0ae20c9a1a8c241047e0d42353c35f076d1a862c886a104fd1a9622d82228d4708fc141449b8aaa0eda24bc4970a8a126a350c10906a119be007866e847b0a8411e469f845a20ca34ec56910a1004e36f80128d271ba434946918d8a1a42346c6e50d1919e636686788ceb1b4c33a466f8db61eaa336c6e10cdd19ae364866c8c5b1b2c33543558dae18b2197c6d906a90bce01c82f286370dbc18d432d86de0cba195c36f06550c9e1b7832c85d70d9c175432586ce0c92175c2eb064d) (ReplayFast.packedGroup 6 0x1adc2458357030606140bf84cd09d61a542db823101460cd210cc19d0ace012415f82188d8b0e3c39645878ada15f2208c56d10da15b43e3841110420f3c3f28555070a15f425b84af09861fe43fe87470b0e09bc386458785fa157422b849d0fae1edc45a83e50e4e09a412f87a70ef20b0c10c86850a4e11d415881830ec108660ce856700921884303888f04ae22340dd822f030a0864108864e8a4f157432f8685074e1ea423a44118ada1b14193436989fe13c434942ed83aa13c428684d881a310441b4403985da0342004c31b0071000e0048002885f0e3c3c5430988d623ba174c2e906110da61b4842e891b00bc246440785da101a064c5690a4d00b601680c8886f0da421b44138b0e104a04cc5510131034601680d08d5b1b1c35645f5847e17d2045c4c1011500e601c8920918b156446240038b22000a35bc49f0d6d228623088a091df08fc48848ad847623da1b3c4f7115900c601883668c5b13f4316477d89ea1df2398c7d50e610c6e01c831a865b00e4196432780720c9a474c54311b5233e30185418c42150225ac193096a11fa427c545097a213a350c1d505050c8e047805082b7032c1ee815a840317a42cc41db853e16820b9c19d09460c8a084c2cf050605cc0ed400382120904006800306a61a841008282865700e4195409987620ecc013809905ed16062c083a0916f11540cb849891170a8407f812690d3050c1e9478f8a4a1e3c2914681870e10ac05486808d6f157435b485186be149241ac3b3076202d417842018402076a40cc5ab0f3d1f6e219869c8f1f134428943d787ae1e3c3ee83dd0fb51e3e1f183db0fcd0f5e380870507ae1c0a3c6c29f05561e3415e87a48f170fac1d9431f803a0c7a3c4c42b11651e161c783eb122d13ce3ea84f30a021cc23c1c7d509f613bc3984781840208140bc477f8626203a0fbc45911d107ce0fb81f309151df6254885e8e9f12a447741dd83e207ac27881dc8c87058c32146df8a1a119c24a466581be1e3231ac6350ca9190e0af80788b73051407544b583520d2c25a448d833606642dc43c38282036206fc0df0dbd0c8e2b380cb07be0c8c32183c30a7e14ec12a89190919190e2b386690cca188432182550a7a1232045c40306fe0cfc1a1801d00a2022c480474b871e0fbc2b6872d8af20eca38ac4dd02fe0eaa367c0bd076516c60dd883104ad0b0605180ab0b690afe16082bf0c42181c0dc81bb030a05fc10c864f0b9e243c12a40df81be16b43c7458387fe21b22c0c8f506750f9e26083e68af30f3c1e48141013203621ecc3d908fd14ce2c085328acb0e3c1d845338b0620b2293c0cb07ba180c29f83c0896b12dc23f835b08bf149428e81fd0a251146260837681bf09a43bd80df1069101e29f853311c50f6601481a8877f15ac1ff84b486ef15b41bb433584aa185c0734263900a198a0aac4ab0f6903b627d85a481bf037c16d86de81bf055429380df0f060fec2be84510a8e1684123882681bf22dc29380df0f1615ac2be84030efe101c37987b50f0a1dec12680cb066a1e2413182fd0f6a1b3c2b5857d08060cac3bf84070de60f543c2838701da09b439680491206027c2d0854b0a9e1264483817104950cd627a815481bf0efc201877f02aa136c29387b50f0a0cd424f80de877f149c2be877b0ade1d8c161854302aa136c2d0833504da0acc396874b0426243219ac4f50f11037e1ec83230aca0e1c076845705fa117c237867b0d06198432283c3077e0cd419b843106ea037c22484070de5149e0aa84f502aa13f43c4815509b61dec076874b04da097c39687630306084c424852688a31e042a6858b0b120ec41af874e82ab16940aa878307f6167412386aa82ab16940aa87890ef615e413682b3056a09bc12f872d0e961c5437987630306084c05484af0f1611440db85ff098219f4465877e8af31e242d285790efe100c2be85430b3915e63da87851246098e1ec82fd01da0ad438a80a9029e210c32f85cb11fe039439680cb04c61d8a293c4af0f15114632e8807093a03b422b847505fa222a0aac893096e1204122857881db1e340aa878101da1e0c2ad855d0f1e1e2425b8247102103b60768155016a02fc3be40ed8f1a03b4228878f0ab22492228c155048e1e042d284fb09de214400840ed81da1bcc137878c81db03b43c643e7880615f2076c3e708a21e3c0aa878101da1e0c2ae824710221e22076c3e701da21a439683ef07f60ffc3c2877f0092055412f8269017a1d8c3bd88c10196233a228c1550ab615643c18789075e11940c5848287cf03b447e87630afa21a43968155013e14bc29685270ad615b43c58785033a032c12a85b10c3e1dfc2f3865101ca0f0440c814508621142076c86902aa1b3c1ea83e70efe1e3448e856d06361e141ee878706fe0d0c0768452923b15f43c648fd8ade15f21f3c3e707be1e343c387b50f0921a6136878c906b16bc3c3415b82a203920aac78d11fa1e34137892702aa1e0c2ad878f0aba1e243c0815b102313d42cf88690a9611fa0adc1550f06156c3c7878d0aba1e2448e82690ef620d412f876309ea1e1c379815b0a5e0a1415982450e9622ec408878a924f05543c1878d0aba249625b8788923b1e3448e892384de1bca48ec1550f061e342ae8789096e156c3c7855d0f121e342bc82b50e2a))) (q (ReplayFast.packedGroup 6 0x101427a837f0972224c22f88150686149428e804d0a1e08a236ec5850cca0a7c43b450b898a20fa25dc4f5112612ea068c5af01a21cfc13687f281a316bc3f985af05b6119c38286dd01a21e043ac8213050a16b43fa829f056a037c38f88c105ba18bc319880d0bc623fc3e0825f0ee20b5403b85350d3e03040cb850b0fcd1e06159878081a316bc3f985af01a21e1c0c187ef0b5a17d43fa47878b5e1d642d687af0fe9034616d839b0b5e03443c046a1831621820b6c0ff02da222c04e80630a9a0e6435046dd8b5e0b0c3b8825f0fe50f5e01181a8856f1ee4392421d8ebe087439240b78aba02da01fc0ab007d035e1cb80d7079908760f487b881a3119c45a85af10c60344070826d0e7e02a40a7825f0ee2038c3ac829104260b7431985e3112a1f0422883d712361f9a071c2b30f5d034643185af01c209b406840e18586037612f877081a316bc39f871f056a218c3d687cd116a165415b821304be1dc410e85f50f0e1fbc143822d0aba0b5c3f884af0d920f5407181570296037436e80e100920b543e0861906ee189440287e710e60e1c47d81cb01a11b761ea86dd0f5a1f3436c80cb0fce0fdc3e084a5046217f429c880d058a173a071c3d505ba0aec31987e70bc618041fb80e300921f02285c50b0fe114e62fe85ff101a185429c41b5915e22fc07340e381d206f40da80c10196065c0ce87e70fe2142c3e084a50bea1fba06ec0ab0146038c06e848d049e20c40da4539921e238a294c5290a7102de25280b691ab0ad42d080ed0ce122e615e81db0de522de2d78780807f00fc07548b588ce2152458c5af0fb90ade15b871e82eb0c4444281750769011e023848c85af0b5c447489b901a1742295c9150ac9119e13787f304de119a239c4730a5611e2085c27d02160a0a18ac315090d04f61c3838b019d042e09e810a912f0cac25546a1848203fc350800e90db067445c4865833a01da42bc18910c920863e7824a8beb12dc2fa48118b160c5c1db46d580460c72255c56b09561b5215bc2b70eb11746116858500ee22dc2e841718932124c0b889048dab11844838499000a05c436a47d5831e092a3e8c25104a60334246476385860af43b1478b8f161f8a3e7c19303161a323e5c641066d12fe18884bf06811eee26287ba87731aac1dc47bb87020d0a3d4c457094223123ccc31109720cfa3c9c5ab0ffd1e2e2ae87f6856f0adc3d7439d8292054c2e1417f82fe16da05bc2fd0cfa20141ce8896815f02bc05b868c8f0316b43fa47758b561e9a3b7c4f51141069623481a48ed715843df4027804e120a1aec35d0e611d862b087e689e31d7c27f84f10e611d4e27b84ed0e6106960d284988e73157c2b187748e5b158c2b0876e8dff158c378433d87660cf41db46c7862e120a0b6c123024e04d4043816c8027003c003801100250c5e18c8317065f0cbc362c00f00220bc235ec4650aad0d5600883548d6713bc46a46498f8e211c3a84133826603a223dc171034d0f261e48735093e1d0a1e4c4a509421f0a1e1c3910cd50ee61dc847b0b3901c61e183c8801701c400541e980e207a2321c0710c8517d60388810800f01c4003400f80e2003a008c0710021168e0388648807b01c401e413780e204da03cc07100f114c63b285670f45130e3b285690f39122e1d880270765119e2d787a487970ec41d9885712250dce2c4866a85db119c2c782ec86e316242c58730855f1d7c157879286df12dc3da43698fda0da40c2436d913611d21b4c7ff0fea0fcc3f6434f87ca1f1204cc7fb0fd61f1444887f6806b00d404c434d80520c72152c48d04a90426084827e82eb062c0c9839305e901d60ba81a680e31f54038826f0dfd01c63ea807106da0dcc28e84c3095e130439c87d10f7601d43e5817304be1daa03ac7d50af615dc06d836f00ea0dc41e483cb072e097c06c42a1832221c2135c19d049d01de11686b280e31f541a6834f00e21f3c336826b091501c615084db06d201c412f84af0fa21d4c03b826904261e6203bc76b0ea609a4152879880e306ac03b80710a610da61a684fd06d209ae134826a85430a8439c4535829e0aea298c8b104d208a20edc58d03b50a96161890c854309b43ea426b8b5a1e6212bc6250c310876152882483f7100c1f9832a8017002c03c80fb024507a60e982a1001607a40fd821d04f507a612b82a103a607a427f81ee843b03ec10e42578542002c002826b03a607a400885a301f6095c35e42d7906206da12bc00b000a09ac2788010849f095c29a824e847b16bc3fa42098a7a14c412841e98016001413582a100c607a42fa41fb801607a40fd8209027a0872104c2a1024907a60e9800b000a09ac150823f00c60174008813708d6168c2c7813d047a0b5c3c0820903d2136235ec21d03dd1ace16486b284d70a84080859106a209aa30ac0ab0c291a8e18c849a86bb148c1ae851e8d2b062c125469389de16920acc159008a03a230bc58f03af0b3c0eb827c8b47163c351458789ca15fc2cc44eb89da1202266c2690eed122e27b84ed0d25104630b8252857f18042d14231894a1af210cc0e90c2e095a0c2c56d0fae1b9c3db84110182161c24e84c1096e12bc26187c7064e1fe43fe874708ae09a4137825f0f4e1c343bc80490ace067436287e505fa0f9410c855d0c8e1a14347833b08ea) (q (ReplayFast.packedGroup 6 0x91c15988270d561bbc2a3857d02220ee4383411185860844257870881df16842d2854d0ce2033e1af83b0819b16b402d87fe815b0acc423407b87fa119a02dc8450d561e0c2ce404d8ade03ba023c0470ac60c04023856304de097c378404785de030c38585ad0ffe1b7443b8285056a0a7c15987250cca01343fd883904ba09143bb876f008d00ee116887304ea071c0e481cb01ea03cc07b803b05ba054c1ce8111105a17e42db84e702de061c0f386110c3900ee11688730392071c3178633101a05bc2fb85fb0b6a01ac0568059030e0c1c01d85c0808f08b4061875f04261fec3e987b30dc60344221839b0f161fdc02386270c52188c312861b0cb6171c31786bf05aa01dc16282dd0292054c1ce828100d61774339869b027a175422c84390b5201ec07a80a5019a016c114841d06f101ee09e848d019e02b418383bd074d011e061875f0fee060c1cd878b045a084c3e987b30dc603444398275038e07240e580f501e603dc0db853b008e054c1ce810f0226044441685b7060a139c30783a8808f1d7c0c1821303561f4c3d986e305b60b7431786310c6620342f7860d0c0201dc02387c509620dfc111807b1066136c29281570a39088e24682a31059011e11885bd008d06de116827501e603d443981c901861fdc0c1839b0f16084c3e987b30dc603440db82dd02a60d520dbc22d0f661b8c385862f0c62203411182d5070a0e1c09e80c10fd6176c1fa88530b6a16f43e2404d818616b43ff870b01a220e412e877710ee0a7c332822d09120acc3af82b50e4a0a1436e87d30f661b8c385844305b606ac109888f0d3e186430e814902a6189440285c510e609d40e381c9039603d407b810f02260e7441686390b6e0c140c085bd074606dc3e283e90fee01341dd832c86ab21cc13a81c70392072c07a80f70222173c2da882d060a139c41d430389c611ba177c2c305de030c180c70b04ba1dda177c2c305de1bfc137877685df097412f870a85a7104406f40278496009c366416f845a16140b780768547016421480ad023d0a4600187ce845305241ce8639045214cc41683890b9908a614885bf0cee08a44164291871210d41e883a905fa0fa2114c37906060e1c1d441e38aba078a00bc0a7002d07f62b381fc83c7127c0f141ff8ad2233a00bc301002d07de17781f683fb128443641fb851214d20c2c5ad0309013e02787ba834b0a6c42b40d78aea035a0cfc573034900260fd800882970d8436a407583fe01d208ec53b075103be2b987fa80b710a402d811c81bf053c05480e4818709b4068839b0296030c137808b0341030e0fe80db01de1d04068814b0116076c39a80df07ca0bf42c282910e1e02a4114825f0d9200243958743079208b42e9873d0ada21fc0cf828901861ca20cfc2b3108e0b5c1b940c388ae08b4054814f057a161417e855d002e078c318861905ba1f6403b82d5042e083c0cf80c30d5908a607780d102960a4438781fd01b6022c39a874107e608a439e4291856a23942d0422985fa0f942ae814f0152234c32f85cb01ca032c12f872a83fb03bc13786ec835b163415185a082ff036c045415783fa08a2077c0d102ae100c077808a82af03440a58157073606820abc17f01a2052c0ab81db01be0af40d68285050e0b4a0d6c1db01be06b42d085a50d26162c27d829085a7165432487510b12162c16b8291801e001c1aa41ad856a0acc38c8751029e084c16e862f101a097c3b4822d0a6a223c3df87b10f85055e068814b03b6037c0ab8287050a16842d286930b1618b20abc1db01be0af4169815706d216842c4858b0cda16920abc22d057a01242ae84a505fa06b40ab85a10b4a1a4c1484157894a012415a85b30426055c11887230bfa1b2440683f30c061c72169c2d304be1dca1b4c2b505661c843ad814f11fe084c40442d385a6097c33c42d3856a0acc169825f0e250b4e17e84a507ca02a447f85e1100a19f4169818304be1d2216bc5030b490a462c584db0c5a084c0c1889d046106b6161814f015223fc2ef85e10bc62034402867d0c6601dc46581ad05b90866412876282ff09bc0bf42118426060c48682d709b608b42cf829f01bd05fe068814b073605fc0d0c4b709ea0dbc12f8893112e12d4240417f81a2052c0ed86f311aa1bac07186ef0522084c45c86fb0dfa1bdc16d87070aba129417e825f0de2060c0ab87090ad61b2425781fb07e61c0c1c3822d02fe0b740a281530292068426d84790cf61a1440686130fa201640f341a18b3a152c338849306fa1444361852500da08a20bfc62f113618c20abc4570426060c1b681b682ab055444b414b81a216b41b48387077609bc38687d70f6e1b9c3a3839b01161f1c1f280490656097c3bc82c302e6032c3fe856b095e225c3fc855d094a0bf448180a9014602ac393814b043203a40cb85df0bc2172c24c880d08aa154c2e88527053a037a0a5c14b02ae12342d882110a7205fc0d04539891a173c29c81b886d3110c1b440ef80120dfc20184c1068603bc4804437886e0f02045c4030012022a3c0c18f10e106860a588e082df09cc0b781a08e0b01240dd401780b2061c0208017119112ee0c684ba83c70bf422b86250cfa078c13946c38b3a113c2c584408c570bf422b86c30d7e18ac33e887303c71adc0f18474880b063c0c4868c809b) (ReplayFast.packedGroup 6 0xfc02788fb0fd6012c03d82dd0c5e04ec2d485070a3a131425887450d3e1fea025c8830f0500fe1ea83f105a6032c3f5402d803200ec01680338e4a0ad443b402d8032218c00c87e3008e043401d803f0026036c16d837f005a0f6c019402d808e004c00c803b0fc61e2c01f804b06fe01cc08687f701b60b6c01680338fd600cc224845310b210ec03780910f0614842ce85890a25013e1bf804e80f7082c1098525098a1d12039c55f11a200cc3fd404f8862112201fc0190fc61e2c3fb801307aa16bc3f983f10fd62344025802d803200ec36e8877050a0a7c15982b50cca1d7c392802d04b61d12016c0470152053c1c380190fa61b8c3d980130662084c16e862f0c6218cc40288ed0bc60e9c1ac841301be1a4401f80c5005a0ba40fb81c709be1424267404b857a19940ed803a80831a843e783150d1900ee00c886680670ca447c84b1033e0cfc1a1868d061e0c7a00cc0130032131c1bb801300660efc04b40338076025c019804100260ffc0258018806722dc009809707fe0cb400c8033097e01cc1ff804b898e15f2019c09700260ffc1968019098e00ec1bf83e70a16013c19f85450a92151c019804b037e070c0e0830b0a4a148c26885130a0a080c0bc80b3109901062a185a08033004c228801301860ffc020886b0d92011c06d801301860cb400c803b04be010403d85af01c21fbc3f887710b06150c42382110eb100661ff84bd0031030e009845100820bba047c48b07620c2c197407d80fa047a03dc041116d00661888341067e023c028801b0032242a01dc01308a209b4061807b0076011c14f82b3056a19942d781a10e7d030e009809707fe15bc2be84c10025025e01d82ee80f700ec45b40738382213a020c04702fe004a01dc013008e036c01cc26d0115004e0098863002600e443b807a807301ec04b80130f8a011c142878d05660ad43af8725029e00e427a84bb0e8a084c16e86330bc623fc3f183eb01de167201cc07b012e00e41f580cc8073004c02387c500f61e3414f866505661d7c15a8725029e1fdc0618745050a025c3e986e30f66036c16d87e30f160f94054803900e6158c076403981520bf41f2814f0186161416e862f0c6218cc31188050bc60e9c06f80eb0a7e010413a81e304e603cc01d81c9007101ce3fb87e305fa1e2c14f86650b0a0ad439282b30ebe1e34142820b00e6167426d8783072a10ec20b80f104b61ddc11682750c4e18a432d867f0b8e0e9c08c853b03ca11da039c29f0cca1614159875f056a1e3414285890b16166c398837d0a4a148424e84b30a0e1fec289806f00e605ac22784310b52096c315822d0eed030e0248112812f004c03d88770186199415e807b012e004c3e280470fd60f7c14282b3056a1d7c392814f09ea12ec3a2804904260b7431985e311fe03ac3f1809f0b3a15342c48810818701ec2c688db012f01ec06e80130f8a011c3f583df0fa61b8c3d980c30cca0af42c2887701c60a1415a875f0e4a053c12d8777045a032c15d8603041e085c30d861f0c4e179c439827501d203940e480f3012e247a076c25b0eed037603d80130f8a011c3a287f70186199415e8877050a012407182b50ebe1c940a782a28187076c03d401384da0374009856d01860fbc41540c381ba004c03d836f09ea17d412f824511761ce406188b081bb037403d801310d60fcc066825f0e761cac2b180c281bb004c02380db01ba0fbc364825f04b9037607685af0fba030c2b180dc82270a1c15140ed80f6004c3da849d07e61b240238153019a097c06182bf0f7a076c3f0876d0eaa01243328213113d03361c7842f0f0a0ec41238828802701ec023801302261994076873d0ac2030c39d80cd10d507ee25b856b0efa220435d831681df15342c4858b01dd03b607685f504be0acc15a85af03431f9c38f87590ee2084c0fd40ed834203361fd80cc8027086403d804703b6199414080130e6a1efc41180ed01c620ba076c25f05ae1da40fd8718802703b44358049002623042d787ef0e3e0a2415180e30eb1004e15a85a10d2616942c584fb0b5e004a076c2810886097c1fd82d702ae038c178823d0b12162c355866b048e03b2178c04905e2053c1448301060a05cc15d82130eb90c163b982a30e910c063f482a30ead0bc638e871302e61c8a16bc3fb119a1534367428185ae0a04177c5af0ec2030c3ee42d78ed6030c3de428182a6030c39d87df00920afc3aa82870546053c38d88cd056a0a0215fc2b305ae211c2c487c88547084c15f8230850316242c585a509f619ba12ec3270e95086603d82bd0432199211ec73f07f616741e584fb09de0f0a10cc25f053e086203dc07b10cd08a627b848683b308dc0ec4223817e02d4346420789d2138432941d9853a205a0dbc5c90caa0d920c3c4f708fd06162c8831680f701ec0c383ef0309061e2d6818704da1d1a0c3c5ad008e01ec12f8779047a1f1c3f6817302ae1ff20b7c48b106902ce1d983b1091602cc178415787f61b2203dc07b0ac616b4461415384be1ce43d8872c80f7030c03d414988c613aa09ec02905e1044e2c688da81df0c5c1d840cd91d220aa03dc5ad0fc9011e16d804701de1f8c38580b900f6033201bc1d90612136410380368223115c2a0888e81df09bc380885504de16b4386826d0dda097c37883fb01de)))) (q (q (ReplayFast.packedGroup 6 0x3241e081b9059a14b429d838d002e123200dc0cb05aa16ac30f87a70bce03bc0a880e8801300e43d0826f0dea09b4397825f00b61e54024876500121e7c00d808501c612bc05587a2801300e43d0855d04be09b4397826f0dea016c3ca83e500921d94045800901021e8c2988051033a05cc2bb857b0f3a02ac0bd812d01c602dc3bd8717045a0b2405483350b0a04440608385079d02ae22b82fd0aba12941b6888c8103002412f826d0e5e09bc37a805b0f2a00e43d082fd0aba0f9425280490eca022c36887970f2215ac25787b502a61e741c380cb02fe02a405580a30e2e03bc3d380cd0ef604b411b829d049605c422a84750a4e19ec2e586070cc203a40dc81bd10ea04bc040848c819b15fc06583870aba08b416482d503fe23ec30c845908b610d440283ab084e0e8201cc25f04da1cbc13786f500b61e5425b803900a21e8c066879b02aa02143cf40cd87f60fbc3cf832b03f61dd2056c3c50655016e3b284c100720fdc1ff84030f3a1e6c3cf811f0cd2172c090816a8037097c05680850736110c0568765003615b419880db01161b443cb84b7095e1e843d18327118e1c5c02d817b0af602da02dc04907c6223402d85fe816f0ac40a788ad049619d42aa8061019a0f3a00dc33101b61e742058173003612bc3d140ad8f2a130402887a304be02b43a787a0815b1e54260815b100a00e41fb879d070e157445e871707c6036c221808b0f2e1e443b284c30196047c33481850562172c31080ab0146053c0ac80ad00f619d405b816d0ef502de11687d9054902b606587970f2208ac11b860304aa1dec163848c810b09bc37a815b035600e41ea808b0da21e5c04287a1118e1c5c02d817b01c60ac4125854f011b02b43ba405b894a18542ae867d100a016a042c26f0dea097c04288db0ee9016e05b88790146016a042c7650072056c40280510f460f54042858d0ee9021602487970f221dec0b5842507c20544463808d0bbe17943d0880d0e9e1d9c3a6821500ae02120adc0390cc6178412f811f0f3a0fdc3ca83e102d5047e3ed876480a300e4045826f04be1bd43b2819d00a21e542518049023e05cc3cd879d07e61e7c0ad852f045614fc116877b030e17842ff83e103721c5c0bd863c830f201445e816b81de1dd20adc25f00a2056c3b2826f0dea1e5402484a3033a022c3cb87910c3217fc4478119037207d40bd89090e9a21c4164877a82b700e412f876504de1bd4028879502e61e741f9879f023e1e6c1ea880502d603bc21280a9118e0e8c3d082f90bea09140ad416b8eea1e7a046c0ab0dc10146028825f0eca0674244853104de1bd401c83ff08060fdc3cd879f0f3a02340b58717119a1dd20b5c387019604842ef85e1101a201412a852f1179023624485ab0f4e23642c586b306f6117a028c25f0eca067413786f5007202342c4858f09a6135c3d3877b0a3e01dc105861d0b8a014408cc4a30e09023604684ef0b3902363d3825f0eca09bc37a8039011a0fcc40c408d8f3a05cc028c7950806206201cc26f00371bd400d87950d9205aa00dc0390dea1b443cb87910f3e006c12f826d0d9211442be876509861cbc3d1879d065a151c219819d01960f741a082f900a21e6c34e86690cc6172c310880502b2095413586a50a5e08bc160884280a3022c1d9401b8f3e1bd4045825f04da1b24228857d0eca130c3ce85490a8e10cc06583dd011a014400e801b076a092c3cd88750b5619a43d385cb024218da045c08b0f2a09bc01c8118811b023403783810f1d06161c388bd08461e9c077c63701dd05ae2be87a30ada15bc3ce876502e605aa045c08b02331e7c123811882671d2c1f786c9064d022e137824700121bd4045879b07ca04cc3d082fd0aba110c04f86d10f2e06143ce856d07e6097c3da826d0d921d942988579093a090c39787a3070a06740248457074e240c29386570cba031c2e586070d0e1764403889503760cec237808103e60d5c0db418581161e6c09987a1013e0612045c25f07f600243b2874b01161e72099c36f0f3a04cc3cd83fb105615bc3b2826f011709b4045413384da0e6c1b7879d00120cc4397826f04be1bd43b284ab0265061612f817f84de1bd43b283e505fa15741c380cb120601240b5c26d0e5d056e3d0884b096e121a0a7c23910b904d62c7818481171cbc37a808b0d921e54099c1730f4504b60bd887101c5049e15480bd02510486054815a823f10041f786f502e61e7208dc3ef065504662d580ef0f4d044e1a483530a0903be2d285a10b161aca076c4a51189038e3d0874d03061cba070c19303160bd206fc8850316064c17940dd8bd211ca06cc12d0265034627b8524819b026c06c81350241031618b818680b7108420c839f00b5021e09380870245030e054855b0f1102ce1b18730812f10c447d409187120e9203dc0bb0fa901ce218869c80b707dc23a404f84661b2a025c03303ee11d438a846e808f0d841eb403f87b2120201dc30d045100ce20d88e6802700640098862805b03c408d4013807e006401d802d002600cc2d0403f8032218c00c803b005a004c1fc824700b500ce1fc854d10f60dc2016c013003200b401d84f511260d9c1b888da805b00643f1803b005a00cc00c8777008e053c00c80130ac603441bf803b05861b7443b8285053e0acc332875f045a) (q (ReplayFast.packedGroup 6 0x4c3d28563036206bc0cc819b005e00040f38055047a0a02000c3d50afe047c23687b3093a136c10384e9048217ac159836b0f9e199c2d48095094e04c407c800106620aec01f80a7042e1c2a02ac2c900261e943d98055009e1c94154812482830d2408f80c102821fac0b581a3072a095409983cd030a091c17b803f0a2a09ba0a0c0cb027f099c385400f823e1d4c437800e80230044057c5ab015b06dc3ff4011833a065c008811f00261e9424e875305e61cc41b382190a4a076c140811f048209bc12d822b028204fc056840d025e15242a386a10f9e02bc04e42f3823e0d2c066822f007d004624e819d032e023c3a9800f83820c5c0df817f02d60cac0a840078022001c00782f2836b0f6c0da434d902a015a1a3c17d03e902de04180b6868b08b41648872858f081c16382cb05750d0e2c282c910ca207c2d44341894a0f9417e88050cfa18541a04303809212941f282fd0b020cec32088050cfa1854181434186060e8219fc22100ad0ce614b8056828f08bc0a342ed85da0c5219ac38f048e0eca0aec21302b90a661db86a7069a092a0f1c11f01e6120a0afc29902bd026e04d81e281c3038412543038a760e2c181804a865f076c173432d846609ba0bac16506290166123856480af1d7c1348174809f016402b822d009d0ca61328744864f0f6c2728680864710c40f440818466024a027c04f010107ce1c981f2863f09bc136822f08190c561098313845e096a187c1430881057e0b2815f03b603ec187415f82ca057c1738137046609bc2208101061f02f4091430d845e0b4e140826e820f041c13d42b58246007c0924241823e120200cc0e50032039a0a3c219035102860cc8155056a0284074814705a5029e053871082070904085810300f10c2e0fb810a8613024c03c427d826e09f2183c2330a45057e0af82d105cd0c160b0822b03d10bd63f1826905e90c06122825c85ef05840b4807885eb004c3cd41b7836e236a178c19d0092031c08c85d70302083410a829c85df08cc2904251833a08b4063883104a10a1e2628286807b1644080803c85db08bc14042e9845e054c1228138850305a40b0828085bb0524363415d87222002066c17f019901fe0b4822705cd006603f815c8013006400441b7836e074e00987a482ab05540e9408d82aa0232040c155010102160aa808480970554025420782aa081a16bc15507550b4e0aa848c858f0554203415d82aa0572161c15506890afe0aa85ba857b05542f842bb82aa16fa035c15500d50ad60aa86e88567055432642a582aa170a151c1550ecd0a7e0aa845c853b0554327428b8432096a144c2590eed06de15585a50b12162c0db425f8b16083c155826909e616920ddc25904be1e920dbc5010026200c13484f2831b0aac2d24025804a0eda0bac0130e9905560dd87d281730e3c295408f82aa084c0478311036e05d41a0833f031a064c05c8322837709a40dd4287845e149209cc25d04b604e40b4828180f2076c0c2852282cf10240b3825a80971564025405b8ab2016a063c4a3018d022e2ac808a818b0d2406241e9889607a2137c44f03d109b622681e884bb11240f4425b88a607a20b4c16903d105860b081e884ab10ec0f4416782ce07a2123c3eb03d109161f881e8848711140f4423d888e07a2119c38303d108be1bf81e8845710fc0f44229887a07a210cc37d03d1085e1fe81e882cb05940f4421387f207a2108c16b030e04ba0ddc0130f2d046e0dd811b0af9083e0098016810f02fc3c0403d810e00f409142038d622014149842b01bd07e60fc847a840311940fa408f811e02d40ba41e983d2004c3cf41e984d21fca0d0c3ed0341074e07580e7029a193a085c13704fd003600681d303d2042a071c38f02d6155a070c0e301c100e60718038827b038c09e416f81c605ba0bac0e302e907fe071883483f7038c32141f781c60d420fac0e305ed07ce07182f483cb038c1a341e381c61aa20edc0e30b4500f6071803c826f038c09b407981c601e2040c28b0101023630385cb0e22012404680e680e301c41e741c9886216a206fc5290b31023e06f808e806f122401b417582ea023a0b8c171011d071e176808e83871d3c04741c190be023a0dfc6df011d06f6450808e83770efc04741b9920e023a0dbc885011d068e448808e8343214c047419f8346023a0c3c329011d0616288808e82ff1434047417d88d2023a0b6c48f011d05ae2b8808e82b715ac0474157891213220aac4ad011d054e258808e82a3125c0474133892a023a097c499011d04b6249808e82431244047411f88c2023a088c4890a2503d6244832681e712a404740ef895e023a071c0130da609a437240cd89da1472048c41b0121032608b80e8818f012432540b780fe0ce2047c08f04d21fea055c0c7028e0392047c0130f4502362eb86d6811719f43588536810b05f40c083aa80a3156402887a88103161413a887301e603d437c405b81da0146272820080730c4c18586c480371544235808e802f1e94004c08b04da1cbc137825f0dea1d9402d8795009200e4004879b02661e74261832b07be05cc3d181570f3e006c3bd8051025a005a028c1570f3e12bc2b5887102e2152c04640178e5e1d943d087970f221d340b5843301960f7c252804902a2206c07482150bbe179440686610b8a) (ReplayFast.packedGroup 6 0x1fac09681510a8601340cb811f09060c6400487770ea600543e281ab0b56099c029870b07be012406580110cca01dc39b805f0c3e027c2f3824b01d20aa408781ac8023047c2418319002a13dc0ec8025052a01a403a801104fa076c0b48080833f0b4c123851502de09b4099819f05ed072600487c5094a1fda04dc2550136105a0d7c27304ea073407b81ae838f061428f41c3801214942908157030906fe12a8300836f083c0c6c18d0b16221a0c6c009031a074a0dac16b065506ce1128286831b00243c1818c817b02f40d641b180121d120d7c2c30c11036606c81ac809f084c027831282cb05940d6c0090e49069617b800a81af091c06b40f984721af2057c39101f1028e02480a3015d058e009800902c61e920d1c18309ca0a4c045404b8cfa201430a80a30095068612d826f03b608ac206419584b609bc12a840c8107020c1b24191847602d40b340d1843203420c7c0a102750626131869c814b0e2c05283a4830f126c02b83b6829f02fc071877e81f3153407c8087001a07ca02bc14f00ae092a0c0c55908e9015e07181f280670bf402483e50ab617fc30288050cfa0d0430a85e700661a64475842701460b5a005c00b00ad00f601e8056804b077c0124087810e015a006c00d00ad05e60e180568227077c089414f829e015a0bac2a100ad059e45180568213077c084400383be000a0b1c84100ad057e438805682b3073c02b406983be01a20aac1d500ad0186030805680cf077c033414183de015a031c06300ad04ee0f68056826307c402b410789fe015a07cc29b00ad03ae0c4805681c7063c02b40d9855a015a06ac2b100ad02ce1538056801309a40044045808a235a057c19d0092031c17881190bae06041358215041a16dc06c82a48147028c45240ad834a015a053c6b50b3102860e88056812b07ac02b407b845e12e4292406b80d6086a02ec2390d29013e1178153050100d60c88056802b13e402b401185a2041a005c221052e0b9a000c00104d20024000c0010fee004c3d2800b00ae088425287c5036612740ce8197049a0a9c0088665002a099c385804f0fd605ac1088187072e00d40a887e305d2141c0c283e300ba0b9c16c80d510d101762c282c900261e942b1814503f61c9405486d901d603042ef83d302760722027c6650b0a0b2411680130f4a158c301861b0d82013c0a885070b5210c4219830c809f158c190807b0fc602d41c9833c802b067424e81b300021fdc25287c50016004433282c9045a015c00987a5054e08842b187b30332066c0cb8405009e154c2a4823911e608440978133002a099c3f58321030a1c2c0ee80cb0c0601ec030801f0046187c3f18725101e179c1ea821302b20282027c4050cca0b2400987a5009e1a341a381790422073c02e87ea80f70e1c065860307b61b6a02ec66500261e941538221049a092c133809f0e16032c36c83d507ba08bc17b81e905ce050c16c404f8cca08b41538221000a099c385804f0fd6061c0a8824b030a007c0ee404f8c06187c2f38015000a1ecc03d824b0e4a027c111815507b61f8a008c05700261e94133870b002216ac0d687fe807b1a341a388a88023071c110822f0502149427e84ff0ffe1cc40088725007a0c543f1403d8fee1564174842b0152013c3f5400b80021fdc25287c5036612740ce81970356004c3d2800b0e4a0174155803d0ffd017600987a500ba00f601e870b0b5600ba01ec7f700261e9401e87eb0b560ba201ec2930afe004c3d283270fc616ac176400b80261e94154805d00261e9415482670b2a04340ef800b007a08440c3855302fa054415b8185049607ec0ca403d8fd616540ef80130f4a1c2c065803d012a199416a85ab0c3e05940ba831f0ca201cc3f14095855208dc0858283044e0e040b18525024a044c26a80b2807b004c3d282a901e2017c332823701f6076c080803d03f606140eb835c807b03ec0ed823705520434173803d04ee0adc124817d02f100f607d81db046e0aa4094803d02fe075c291808900f1017e2bf822d05920a3416a825704e900f61548237007a03ec39881db06f60d8c292400b80261e9415485630a96153c2a18267042204bc09981bf0e161fac1908185019607ec04a8123049604a420a880b0042164c39881e500be002a04ac09f017a06d43f1405d90ee1ffa02ac5590b0d013e06583db0cb222ca01ac17d0aa20fb401a81a0805f08bc0b34011852e16440b28101024a0ad402e830a800302b4008819d023e06cc24e8197035602bc000834d0cca004c3d2849d03be00bc01287e30ab6047c236804f09060be414a823704ce009c125870b0662027c04c838701960f6c481404f83be0a541484025823e05741c8804f06320094241404f8b220d240fb80e30656057c0a88069030a145c28a82f704b609bc10b822900a60c22017c1df052a0a441204001815e00440ce849d032e000440682d5002605043d24001859208b405780ad0afe00442078349033a047c23680130f4a1ecc0d881af093a065c01785df0c16205402b828d02820b5430c861b0c4a1b044398275039603c4000804f03ce136c27486a104820acc3e786670732129c198816f007d013e16480130f4a1ecc027805502ca1c92000c0ad0afe08b4164819d023e127440a8057051a09d40788873039602bc008840f0692))) (q (q (ReplayFast.packedGroup 6 0x6ba022c0e30176092a01ec22f0a42149428381fd02a500e610782670071002e09b800a807300e400c80448073015c2bf81e9035600240f2804f0f8a09643bb803d0cca0a3c02680390fd50136164822d00920f7c06587370c06186430f86250bce09d408780e8807b00640438237015e002405982590eee0cfc3e281e503d206ac0288039016a088c12487eb015a05cc069803d0b2201340bb405991e201ac0a6807c80af006400482af0ffd014600c80b3030e052c02b833f03d206ac11b80870532014c18e814106b6028417b81a5012604da006c58f0019013e00c80b302ca0352022c0b30426053c0a1833f062a035c17b816901d6056404a813b020e0192019c1d103a5006e00487ff02c6006600c809d041e002413281b1035a07240f2802300aa00cc00d87eb03d60774272857f0526060c02c83df0ac201240d180cb00a208c4022804f0a761164106843680b3156421682fb01ba1662028c049052603b402d86850b960322027c6690cc6172c064808a803700640f6820f0012006c3f182650073091c06780b9051608640b082f703b6070a019c00900361f8c00c81ed041e07940d6825902ca040405e81e7066a04a409187eb029603c4065849b076e017c2a683910cca03ec09b82d10365006e00c809d03ca06b42bf81dd09ca006c14980a6803707740f681ad03ca083c00c809d01b60e6c0e7801b05fa0154011800909ca09640b2826503ce06c40c181c9009211cc01982310bae19ec3428683008a083433085cb0c8a0cec34b837500720eec34e840d064500e617580310c760b04086401b80aa008c272849f0d6e19ec342825904ca20342e5860703ce00ac0d8401983da083c00480190fc6013c0d681ed041e002400c87e302860a4c0b681b1042608bc2bf81dd09ca15642ca80510f52107c216867b062a0974343816105ee076c00d844102261484283881303d5006e117821304ba008c19883bb071e016412a816f0072006c265850f057a148431d84d3064a075444c81e68287059418a401983da083c0f280db001206b42bf81dd09ca165400c82930856067c174805103a100660f6822f041e079406d8009035a077412c81650202079c2b182650362050c0a982e90fd601bc06582d308621a7433486630b96188433e82d50cca00640c082528033059416d82b905960b340e681df0031050e0ee818303da08bc10781ad09ca15642ca88131092141c105852105ce09bc089814303b2096a0d9c441065905b60f681b7045e05b40d982130226134418a825d0072058402c844083db16ac0d6401d831a00720f5c25903cd07a600981d1002d01ce03987ea81f70b9c13f80fb03b5079e0048776812f025c3f540a78ab202a421583e505fa029a0d1c0490bfe18140d185e70193032c09583df0191079600480bf0e150606127853d0002231208ec1dd0aba072404e82fd023a06020efc09f0245077600487f683b3091422041cd81f6059419740d5817a03540c3821303b100860a0813b0042019206ac0bd01aa07320ecc14b0251075e051812283ab08d445541d180120ca20e7c009069e00a20e3c0090ffe1ecc37180290e8a1fdc3e2815f05fa01243e541c1801200a43a286650f8a02a4399417f801205fa0d6c1b70039037e40286b101bd05b6262822f106d0486088852280ff00243ff8665051e067a037c0090fd60f6c014406d80de01b416c807e809b01342a1854902da048403a827d044e0c1a0cfc7ff0fd600a42bf8116830b00243c9417f8f661b8c3fb87c50e8a05e40144025804a1ffa0bec21f038d05de0be817682570f7c45340cf871e033c05c410d87ca0124095889480d304340344065821a0192092c1250359048e09181ac81ab03540d6406180c206b205dc0bb0359040615481ac816302c40d6406380c606b207fc101035903f607e81ac81f703ec0d640a381fe06b2015c3e501450066015801882f31574181415f8ab20d0206fc55b01bd00de235803682bb157c1a141278ace094208dc55b0405045e1ed8680822b159c40e40e18aaa0382006c23f0019033607980cc820b0c6c08d40918ab60242073c0090439035e0f981fe81a70024278403b897200ea057c237015d03160048752817f00240e0409d80121f1202ac0090dc500a6004870a804700243d9401d80121ffa008c74505f203140088005017e0074014802306321fdc0e480550502148c1378093030a05fc03c82290e6101561ba82590eee1f143a281b70ffe05bc19a83d5042e08f43f5870b024e032c02481ad067618fc3238641101a172c35882d501d2039c3328117022a01540af4011818a1d140db87ff11e60c7408f809d04460ebc350818b0ea604e428a801102d609540cf409d818a0c744798745036e1ffc069809d0f9d034e0bc811f04ce120416e824b00a60b8c154833500d200440c2851504de024c1148078813b047c23e851f0a4a035c0c28233108a01e419a8243020a0cac04e80d3082d031610c8850800f05741098311045e12e43cc887d000e03142a8888880af155402b41cd8766216c02b4129825206b20e5c0010c4201da0e0c01304ce1e920cbc0030cc904b6122825503d1034e2a180d302e1035e0e08241023e002418b800f02fe147c0cb812d03b607e4195822b01ad065e2a1804d00ea1362012c28d0cc9004608f80090656) (ReplayFast.packedGroup 6 0x49c31285c5068a078408c4015808e006a003c18d00121ffc0038185005d004e17b82e5031d001e00387e30e16061400980150526005c3f5819f0186136c32b80630cc2087c17b80310511005e010822f048a0c140ed8525037e0192003c185000d004e0048793005e1e4c385800504b2133400986650652005c3f1816510ca187c3288031845e096c137824500e5004e08081650026007e03c8042802f084c05e8050802b00840334013800a08dc0108101009200ec398859101fe09fc08582cf05be0e04090400f80d6154c00b804503e900361c98060800b00240e98259036e074c13381d3003e00c41a4800f0fc61c2c00f87c507ca004c33280590e8a1ddc3ff857f0ab61ecc02d8057009e005401f802509b6001421580a900fe046c0e0859902d609541ca86190bc2190406086b907a622540e583210019001602d801f00ae0d24007804f007e00540e9801300b20594080819500da146c28a82e7000a05440da8132800b0d2410281a7000a00f200fc1530eee004c33282c9045a1c2c0e9800f0fc6016c174822f0fd623ec21882d28027074c009801f0063016c0078057009e019401f817d043201dc17b81a0803f00c4009c1d3052a004c11b800f00ae013c00a80270006010a009c15303a601643858013052a1ffc00787e300b6015c00a82e90526000c0cf84db0081004e2c8835306920a5411b800f0fc61ffc2ad877700b6059401980ff024a048c08582830212007c04f808900ea017c0d482f9066209bc00984310312210a02cc26503a500361f2800d016e0a8a018c05b00ae08bc02c80310e6101ae11d80b100d501e605881d6801b0bfc0064067845e0cfc008852480b7020c3c9403381ce00ca01ec06700f203f4092400f841e003c02d808702b603bc02b827104c215f40828171037204bc01e8176810f003c041c18d03a502061c882470135003e004800f041d01f61138080801f096400740018402000201dc03b000101ee4448000800f001c000405d80ba000203bc0d1000101be07c800080d7059c0004065818a000201ac0350001018e03d800080c30384000405f83c6000202dc25f00010166066800080af047c0004051907a0002027c0f30001013609a80008097237c000403f807e0002020c041000101260a48000804f009c00040438f9e000201ec3ad000100e618b80008027004c04c403382ea0002018c367000100b60c98000804312e4000401b890a000200bc465000100561a6800080230054000400f841e04fc3ff820f0652000400d8777035615fc00b8285052a19942d5808f0f8a01343f58011048e2114000811f001e03cc0c582dc802f006c0d585ab002e004600082230316023c08f80f305ba06f42418391075e004428d8138802f000404787c50afe1ddc0d5805d002e0a4c007800107220cd41db87eb063201340cb868c801f0004079800f018a05f40d34017802e000200dc0010202006405e87770b56059419a81230fd603c4065805f0cca08dc05188208033000405e801780ba06440b386a30d19004e2368000801b010c19b4001803616ac000803905e9000605f80090042004c00b800102ca006406c802d01ce04a4091806300c2028c07f8731001a1a32016c70b0026005c000816500321994164822d005a034c018822f04de04b404b4031803200b40698033003600e40098017000205940e7819506ea00c2016c6650066004c00b801903ba0cfc016822f007a149434781530c422192016c013002e00040b2801901b20cfc17380330356093400d81cf00620dd401c819504de00b418740318e161f1402481dd05fa07240d586e30f6605fc19d84270c8e19042e5804a805b004c00b8019067e09bc0e1822b05b10006004800100431ddc00981ba8003002438580a90036006400080d3004208bc0df806f0fd6030c06586570cbe19842e5869d01ca10c40a2826e8043000400c801b03d21c2c069803901521b8c3d981ab085616540ee817f039e07243e281c706ea0ccc0af81950bc216e2000c001003607a438580210026005c00c833903ba157419f802d045e00f429085250d1212740a9867d08ae11c40bd813b01420554088402d8026005c00c833f0e1602a437187b303d206ac00d842b0b2a00040ee855d02fe073c0e487c5038e0dd419982fd02be14940e183a30c3217840ab81a50cba1c44055812b0572201c018846f03360822010c0a90856004c00b801903ba136c19f80210f8a08bc01e868f0d1217cc40280c30fd60914009801700320ce412d814505ee0b84050827b0b2e00b2010c013002e006419f81dd09c6136c37187b303560cc41f2804902f2057c1ba85e10c82149444a812b0d2e055c041863505d5000633281ad051e10ac0f4858503ba157400980170012079400081170b32029c3f586af0f8a0a244068013002e219417440018032079405480090dc61ecc0098017016619940d6828f085607a40ee84db09ba138c19f825900da1ddc2b1804f0bbe17b42fe80210c4e186c34582c505aa01dc01e8059000206640e788dd0e220a72010c0190012079414787b30026005c05982590eee013c32b80c30fd610ac05485ed11e219ec11682c9067e16141a28275038a03dc09d8021057e05ec10c8673023a14841bc82e90a0e0572027c22d0592158c2c28019101a188c16280770332)) (q (ReplayFast.packedGroup 4 0x6ac2d58595000e0274011805503ce00a40b9800b00121fac00b8001001a05ec01682490086031c02985fd0bfe181440688050bce000c17a83e50ab610ac2de80a90122046c1d28711021a0b1a001c29500060e5c11b824700f60ed40348731009a185c17b807d0205003600285ab03a2079c014800b0b2a001c04e8009002e00041498295046e05cc3f584a300aa008c125809f001a0bd41f2855b0856006c2de80df100a023427484e1014a02441d2868f010a0a7c29f8115018e169c3d585fc801b001414a8237049607440d585ab000e03d4123838f044602d40388543001a026c032400d800a001c07a838f052a08dc12580b5048e01c42a1804b006e020401c4001800a059408080290016001c04e817300aa008c00682f500120f942ad801b0fd6201400f8101046e001c0b2800d049602c405d8001004e002415b809f001e012c28c819500c9003e0808165001a001c17c8047028e0e9c092826f04b60e140e683c704f201ba005c005006a02cc008833f027604c40e2800f00161994432828f0c3218941a2400b800a02cc0088035067e04ec00980a102aa002c08882ee801f02cc01a8009000e003c00c8014801b08dc05e807900ba0034125813d076d006e00284a30c3217842ff802a802f00140ce8665004a219416486190c3a) (ReplayFast.packedGroup 0 0x20f04b20074133800503a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h60 h63 h64 h90 h92 h110 h120 h122
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1169 71),Z2265,Z3510⟩,⟨(R u7 Z342 7),Z1497,(R Z2589 u122 122),Z3780⟩,⟨Z635,Z1728,Z2796,Z3951⟩,⟨Z876,(R u120 Z2056 120),(R u63 (R u57 Z3116 57) 63),Z4055⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1223 120),Z2340,Z3579⟩,⟨Z441,Z1534,Z2651,Z3835⟩,⟨Z699,Z1765,(R (R u120 Z2909 120) u128 128),Z3974⟩,⟨Z940,Z2138,(R (R (R Z3207 u110 110) u122 122) u128 128),Z4073⟩⟩,⟨⟨Z156,(R u121 Z1280 121),(R Z2434 u127 127),Z3653⟩,⟨Z493,Z1559,(R u120 Z2690 120),Z3883⟩,⟨(R u71 Z749 71),Z1868,(R u57 Z2929 57),Z3993⟩,⟨(R u92 Z1010 92),Z2193,Z3330,Z4107⟩⟩,⟨⟨Z290,(R u92 Z1427 92),(R u121 Z2516 121),Z3716⟩,⟨Z551,(R u92 Z1638 92),Z2762,Z3928⟩,⟨Z794,(R u101 Z1938 101),(R u63 (R u57 Z3011 57) 63),Z4015⟩,⟨Z1077,Z2234,Z3433,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1175 71),Z2269,Z3524⟩,⟨(R u71 Z364 71),Z1503,Z2594,Z3786⟩,⟨Z644,Z1735,(R u63 Z2821 63),Z3955⟩,⟨(R u90 Z895 90),(R u57 Z2070 57),(R u121 Z3136 121),Z4059⟩⟩,⟨⟨(R u65 Z71 65),Z1229,Z2347,Z3595⟩,⟨Z453,(R u90 Z1538 90),(R u120 Z2674 120),Z3861⟩,⟨(R Z704 u110 110),Z1799,(R u57 Z2915 57),Z3980⟩,⟨Z968,Z2142,(R u63 Z3237 63),Z4080⟩⟩,⟨⟨Z161,(R u92 (R u90 Z1328 90) 92),(R (R Z2482 u110 110) u128 128),Z3661⟩,⟨Z500,(R u63 Z1566 63),Z2697,Z3900⟩,⟨Z761,(R u101 Z1891 101),(R u121 Z2938 121),Z4000⟩,⟨Z1028,Z2217,Z3338,Z4115⟩⟩,⟨⟨(R Z298 u69 69),(R u92 (R u90 Z1433 90) 92),(R u121 Z2529 121),Z3724⟩,⟨(R Z571 u28 28),(R u37 (R u1 Z1666 1) 37),Z2773,Z3936⟩,⟨Z804,(R u37 (R u7 Z1973 7) 37),(R u57 Z3015 57),Z4038⟩,⟨Z1121,(R Z2248 u60 60),Z3439,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1187,(R u37 Z2278 37),Z3531⟩,⟨(R u71 Z368 71),Z1514,Z2638,Z3795⟩,⟨Z654,Z1752,(R u120 Z2839 120),Z3961⟩,⟨(R u90 Z908 90),(R u121 Z2096 121),(R u121 Z3150 121),Z4065⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1251 57),Z2382,Z3615⟩,⟨(R u90 Z472 90),(R u90 Z1543 90),(R u120 Z2679 120),Z3874⟩,⟨(R u7 Z720 7),Z1818,(R u57 Z2920 57),Z3985⟩,⟨Z977,(R (R Z2164 u110 110) u122 122),(R u64 Z3280 64),Z4092⟩⟩,⟨⟨Z188,(R Z1363 u28 28),(R Z2486 u128 128),Z3668⟩,⟨Z519,Z1582,(R u101 Z2729 101),Z3909⟩,⟨Z771,(R u101 Z1898 101),(R u121 Z2942 121),Z4005⟩,⟨Z1051,Z2221,Z3385,Z4123⟩⟩,⟨⟨(R u71 Z322 71),(R u92 Z1438 92),Z2563,Z3746⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),(R u120 Z2783 120),Z3943⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),(R u121 Z3039 121),Z4043⟩,⟨Z1128,Z2254,Z3456,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1199,Z2330,Z3574⟩,⟨(R u65 Z415 65),Z1529,Z2644,Z3823⟩,⟨Z673,Z1758,(R u120 Z2897 120),Z3968⟩,⟨Z919,(R u121 Z2109 121),Z3183,Z4069⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 (R u90 Z1270 90) 121),Z2404,Z3642⟩,⟨(R u90 Z482 90),Z1553,(R u120 Z2685 120),Z3879⟩,⟨(R u71 Z740 71),Z1843,(R u57 Z2924 57),Z3989⟩,⟨(R Z994 u28 28),(R (R Z2169 u110 110) u122 122),Z3322,Z4100⟩⟩,⟨⟨Z264,(R u92 (R u90 Z1421 90) 92),(R u57 Z2493 57),Z3708⟩,⟨Z540,(R Z1605 u127 127),Z2748,Z3920⟩,⟨Z776,(R u37 Z1910 37),(R u57 Z2951 57),Z4010⟩,⟨Z1067,Z2225,Z3395,Z4129⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1489,Z2567,Z3763⟩,⟨(R Z621 u5 5),Z1712,(R u120 Z2792 120),Z3947⟩,⟨Z859,(R Z2035 u56 56),(R u92 Z3088 92),Z4048⟩,⟨(R u71 Z1161 71),Z2260,Z3501,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1171 71),Z2266,Z3512⟩,⟨(R u7 Z343 7),Z1498,(R Z2591 u122 122),Z3782⟩,⟨Z637,Z1729,Z2799,Z3952⟩,⟨Z877,(R u120 Z2057 120),(R u63 (R u57 Z3117 57) 63),Z4056⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1224 120),Z2341,Z3589⟩,⟨Z444,Z1535,Z2657,Z3837⟩,⟨(R Z701 u110 110),Z1773,(R (R u120 Z2910 120) u128 128),Z3975⟩,⟨Z956,Z2139,(R (R Z3209 u110 110) u122 122),Z4074⟩⟩,⟨⟨Z157,(R u92 (R u90 Z1317 90) 92),Z2435,Z3656⟩,⟨Z496,(R u63 Z1560 63),(R u120 Z2691 120),Z3886⟩,⟨(R u71 Z751 71),Z1869,(R u121 Z2935 121),Z3994⟩,⟨(R u92 Z1013 92),Z2194,Z3332,Z4109⟩⟩,⟨⟨Z293,(R u92 Z1429 92),(R u121 Z2519 121),Z3718⟩,⟨Z557,(R u92 Z1644 92),Z2770,(R Z3933 u60 60)⟩,⟨Z798,(R u101 Z1941 101),(R u63 (R u57 Z3012 57) 63),Z4034⟩,⟨Z1083,Z2236,Z3434,(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1182,Z2271,Z3527⟩,⟨(R u71 Z365 71),Z1508,Z2616,Z3787⟩,⟨(R Z647 u69 69),Z1749,(R Z2829 u56 56),(R Z3957 u60 60)⟩,⟨(R u90 Z899 90),(R u57 Z2074 57),(R u121 Z3137 121),Z4060⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1235,Z2348,Z3596⟩,⟨Z455,(R u90 Z1539 90),Z2675,Z3866⟩,⟨(R u7 Z710 7),Z1813,(R u57 Z2916 57),Z3982⟩,⟨Z970,Z2143,(R u64 (R u63 Z3267 63) 64),Z4086⟩⟩,⟨⟨Z183,(R (R u90 Z1339 90) u122 122),(R Z2483 u110 110),Z3663⟩,⟨Z503,(R u63 Z1571 63),Z2700,Z3902⟩,⟨Z764,(R u101 Z1892 101),(R u121 Z2939 121),Z4001⟩,⟨Z1032,Z2218,Z3339,Z4117⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u92 (R u90 Z1434 90) 92),(R u121 Z2532 121),Z3727⟩,⟨(R Z572 u28 28),(R u37 (R u1 Z1672 1) 37),(R Z2777 u56 56),Z3939⟩,⟨Z805,(R u37 (R u7 Z1974 7) 37),(R u121 Z3027 121),Z4040⟩,⟨Z1123,Z2250,Z3449,(R Z4144 u60 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1193,Z2299,Z3534⟩,⟨Z386,Z1520,Z2641,Z3803⟩,⟨Z656,Z1753,(R Z2858 u127 127),Z3963⟩,⟨(R u90 Z910 90),(R u121 Z2100 121),(R Z3155 u127 127),Z4066⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1253 57),(R u63 Z2388 63),Z3616⟩,⟨Z473,(R u90 Z1544 90),(R u120 Z2680 120),Z3875⟩,⟨(R u7 Z722 7),Z1825,(R u57 Z2921 57),Z3986⟩,⟨Z980,(R (R Z2166 u110 110) u122 122),Z3318,(R Z4097 u60 60)⟩⟩,⟨⟨Z191,(R Z1364 u28 28),(R (R Z2487 u110 110) u128 128),Z3670⟩,⟨Z531,Z1590,(R u101 Z2734 101),Z3910⟩,⟨Z772,(R u101 Z1901 101),(R u121 Z2943 121),Z4007⟩,⟨Z1054,Z2222,Z3386,(R Z4126 u60 60)⟩⟩,⟨⟨(R u71 Z330 71),Z1469,Z2564,Z3754⟩,⟨Z602,(R u101 (R u65 Z1698 65) 101),Z2784,Z3944⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z2000 71) 101),(R u121 Z3040 121),Z4044⟩,⟨(R u7 Z1135 7),Z2255,Z3458,(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1206 u56 56),Z2335,Z3575⟩,⟨(R u65 Z424 65),(R u90 Z1531 90),Z2645,Z3824⟩,⟨Z675,Z1760,(R u120 Z2901 120),Z3971⟩,⟨Z922,Z2117,Z3193,Z4070⟩⟩,⟨⟨Z152,(R u121 (R u90 Z1271 90) 121),Z2409,Z3644⟩,⟨(R u90 Z483 90),Z1554,(R u120 Z2686 120),Z3880⟩,⟨(R u71 Z742 71),Z1844,(R u57 Z2926 57),Z3990⟩,⟨(R Z995 u28 28),Z2170,Z3324,Z4104⟩⟩,⟨⟨Z267,(R u92 (R u90 Z1422 90) 92),(R u57 Z2497 57),Z3710⟩,⟨Z546,Z1606,Z2753,Z3922⟩,⟨Z777,(R u101 Z1932 101),(R u57 Z2952 57),Z4011⟩,⟨(R Z1072 u69 69),Z2227,Z3424,Z4132⟩⟩,⟨⟨Z334,Z1494,Z2579,Z3775⟩,⟨Z628,Z1724,(R u120 Z2793 120),Z3948⟩,⟨Z864,(R u120 Z2049 120),(R u92 Z3098 92),Z4050⟩,⟨(R u71 Z1163 71),Z2261,Z3505,(R Z4159 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1172 71),Z2267,Z3514⟩,⟨Z360,Z1500,(R Z2592 u122 122),Z3783⟩,⟨Z638,Z1730,Z2804,Z3953⟩,⟨Z880,Z2064,(R u63 (R u57 Z3118 57) 63),Z4057⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1226 120),Z2342,Z3591⟩,⟨Z447,Z1536,Z2663,Z3841⟩,⟨(R Z702 u110 110),Z1787,(R (R u120 Z2911 120) u128 128),(R Z3977 u60 60)⟩,⟨Z958,Z2140,(R (R (R Z3210 u110 110) u122 122) u128 128),(R Z4076 u60 60)⟩⟩,⟨⟨Z158,(R u92 (R u90 Z1325 90) 92),Z2466,Z3658⟩,⟨Z497,Z1564,(R u120 Z2692 120),Z3896⟩,⟨Z758,(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121),(R Z3996 u60 60)⟩,⟨Z1023,Z2201,Z3335,(R Z4111 u60 60)⟩⟩,⟨⟨(R Z295 u69 69),(R u92 (R u90 Z1431 90) 92),(R u121 Z2523 121),Z3721⟩,⟨(R Z569 u28 28),(R u92 Z1649 92),Z2771,(R Z3934 u60 60)⟩,⟨Z800,(R u37 (R u7 Z1962 7) 37),(R u57 Z3013 57),Z4035⟩,⟨Z1088,Z2238,Z3436,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1183,Z2273,Z3528⟩,⟨(R u71 Z366 71),Z1509,Z2618,Z3789⟩,⟨Z652,Z1750,(R u120 Z2833 120),Z3958⟩,⟨(R u90 Z905 90),(R u57 Z2080 57),(R u121 Z3138 121),(R Z4062 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1248 57),Z2349,Z3613⟩,⟨Z458,Z1540,Z2676,Z3868⟩,⟨(R u7 Z713 7),Z1814,(R u57 Z2917 57),Z3983⟩,⟨Z971,Z2145,(R u64 (R u63 Z3268 63) 64),Z4089⟩⟩,⟨⟨Z185,Z1341,(R (R Z2484 u110 110) u128 128),Z3665⟩,⟨Z509,(R u63 Z1572 63),(R u37 Z2703 37),Z3906⟩,⟨Z769,(R u101 Z1895 101),(R u121 Z2940 121),Z4002⟩,⟨(R Z1046 u5 5),Z2219,Z3382,Z4118⟩⟩,⟨⟨(R u71 Z320 71),(R u92 (R u90 Z1435 90) 92),Z2541,Z3733⟩,⟨Z583,(R u37 (R u1 Z1677 1) 37),(R u120 Z2780 120),Z3940⟩,⟨Z809,(R u101 (R u71 Z1988 71) 101),(R u121 Z3028 121),Z4041⟩,⟨Z1124,Z2251,Z3451,Z4145⟩⟩⟩,⟨⟨⟨Z35,Z1194,(R u101 Z2322 101),Z3550⟩,⟨Z387,(R u90 Z1527 90),Z2642,Z3813⟩,⟨Z664,Z1754,(R u120 Z2888 120),Z3964⟩,⟨Z913,(R u121 Z2102 121),Z3158,Z4067⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 (R u90 Z1265 90) 121),(R u63 Z2394 63),Z3620⟩,⟨(R u90 Z476 90),(R u90 Z1545 90),Z2681,Z3876⟩,⟨(R u71 Z736 71),Z1839,(R u57 Z2922 57),Z3987⟩,⟨(R Z991 u28 28),(R Z2167 u122 122),Z3319,(R Z4098 u60 60)⟩⟩,⟨⟨Z247,(R Z1365 u28 28),Z2488,Z3689⟩,⟨Z532,Z1591,(R u101 Z2736 101),Z3914⟩,⟨Z774,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),Z4008⟩,⟨Z1058,Z2223,Z3388,(R Z4127 u60 60)⟩⟩,⟨⟨(R u71 Z331 71),Z1470,Z2565,Z3756⟩,⟨Z605,(R u101 (R u65 Z1703 65) 101),(R u120 Z2790 120),Z3945⟩,⟨(R u65 Z849 65),Z2011,(R u121 Z3041 121),Z4045⟩,⟨(R u7 Z1137 7),Z2256,Z3469,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z1212 120),Z2336,Z3577⟩,⟨Z436,(R u90 Z1532 90),Z2647,Z3830⟩,⟨Z677,Z1761,(R (R u120 Z2906 120) u128 128),Z3972⟩,⟨Z926,Z2126,(R (R (R Z3205 u110 110) u122 122) u128 128),Z4071⟩⟩,⟨⟨Z153,(R u121 Z1274 121),Z2412,Z3651⟩,⟨(R u90 Z485 90),(R u63 Z1557 63),Z2687,Z3881⟩,⟨(R u71 Z745 71),Z1846,(R u57 Z2927 57),Z3991⟩,⟨(R Z996 u28 28),Z2177,Z3327,Z4105⟩⟩,⟨⟨Z287,(R u92 (R u90 Z1423 90) 92),(R u57 Z2499 57),Z3712⟩,⟨Z547,(R Z1627 u28 28),Z2758,Z3925⟩,⟨Z782,(R u101 Z1934 101),(R u57 Z2954 57),Z4012⟩,⟨(R Z1075 u69 69),Z2230,Z3425,Z4133⟩⟩,⟨⟨(R u7 Z337 7),Z1495,Z2586,Z3776⟩,⟨Z629,Z1726,(R u120 Z2794 120),Z3949⟩,⟨Z865,(R u120 Z2051 120),(R (R Z3099 u122 122) u128 128),Z4052⟩,⟨(R u71 Z1165 71),Z2262,Z3508,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u71 Z1174 71),Z2268,Z3515⟩,⟨(R u71 Z362 71),Z1502,(R Z2593 u122 122),Z3784⟩,⟨Z641,Z1732,Z2806,Z3954⟩,⟨Z883,(R u57 Z2067 57),(R u57 Z3124 57),Z4058⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1228 120),Z2346,Z3593⟩,⟨Z451,(R u90 Z1537 90),(R (R Z2668 u56 56) u60 60),Z3854⟩,⟨(R Z703 u110 110),Z1791,(R u57 Z2914 57),Z3978⟩,⟨Z964,Z2141,(R u64 (R u63 Z3220 63) 64),Z4077⟩⟩,⟨⟨Z160,(R u92 (R u90 Z1326 90) 92),Z2479,Z3660⟩,⟨Z499,Z1565,Z2693,Z3899⟩,⟨Z759,(R u101 Z1890 101),(R u121 Z2937 121),Z3997⟩,⟨Z1025,Z2202,Z3337,Z4112⟩⟩,⟨⟨(R Z296 u69 69),(R u92 (R u90 Z1432 90) 92),(R u121 Z2525 121),Z3722⟩,⟨(R Z570 u28 28),(R Z1656 u128 128),Z2772,Z3935⟩,⟨Z803,(R u37 (R u7 Z1971 7) 37),(R u57 Z3014 57),Z4037⟩,⟨Z1102,Z2241,Z3437,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1184,Z2276,Z3530⟩,⟨(R u71 Z367 71),Z1510,Z2629,Z3792⟩,⟨Z653,Z1751,(R u120 Z2836 120),Z3960⟩,⟨(R u90 Z907 90),(R u121 Z2093 121),(R u121 Z3149 121),Z4063⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1250 57),Z2353,Z3614⟩,⟨(R u90 Z469 90),Z1541,(R u120 Z2678 120),Z3873⟩,⟨(R u7 Z714 7),Z1817,(R u57 Z2918 57),Z3984⟩,⟨Z974,Z2158,(R u64 (R u63 Z3274 63) 64),Z4090⟩⟩,⟨⟨Z186,(R Z1362 u28 28),(R (R Z2485 u110 110) u128 128),Z3666⟩,⟨Z515,Z1581,Z2722,Z3908⟩,⟨Z770,(R u101 Z1896 101),(R u121 Z2941 121),Z4004⟩,⟨Z1050,Z2220,Z3384,Z4121⟩⟩,⟨⟨(R u71 Z321 71),(R u92 (R u90 Z1436 90) 92),Z2562,Z3739⟩,⟨(R u92 Z589 92),(R u37 (R u1 Z1678 1) 37),(R u120 Z2781 120),Z3941⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1997 71) 101),(R u121 Z3029 121),Z4042⟩,⟨Z1126,Z2252,Z3452,Z4147⟩⟩⟩,⟨⟨⟨Z61,Z1196,(R Z2325 u110 110),Z3572⟩,⟨(R u1 Z392 1),Z1528,Z2643,Z3820⟩,⟨Z665,Z1755,(R u120 Z2889 120),Z3965⟩,⟨Z917,(R u121 Z2106 121),(R u64 Z3173 64),Z4068⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 (R u90 Z1268 90) 121),(R u63 Z2401 63),Z3632⟩,⟨(R u90 Z480 90),Z1546,(R u120 Z2684 120),Z3877⟩,⟨(R u71 Z739 71),Z1842,(R u57 Z2923 57),Z3988⟩,⟨(R Z992 u28 28),(R (R Z2168 u110 110) u122 122),Z3321,Z4099⟩⟩,⟨⟨Z261,(R Z1366 u28 28),(R u57 Z2490 57),Z3707⟩,⟨Z535,(R Z1604 u127 127),(R u101 Z2740 101),Z3916⟩,⟨Z775,(R u37 Z1908 37),(R (R u121 Z2945 121) u122 122),Z4009⟩,⟨Z1064,Z2224,Z3390,Z4128⟩⟩,⟨⟨(R u71 Z332 71),Z1487,Z2566,Z3757⟩,⟨Z609,(R u101 (R u65 Z1704 65) 101),(R u120 Z2791 120),Z3946⟩,⟨(R u65 Z851 65),Z2029,(R u92 Z3087 92),(R Z4047 u60 60)⟩,⟨(R u7 Z1139 7),Z2257,Z3500,(R Z4155 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u120 Z1217 120),Z2339,Z3578⟩,⟨Z440,(R u90 Z1533 90),Z2650,Z3833⟩,⟨Z678,Z1763,(R (R u120 Z2907 120) u128 128),Z3973⟩,⟨Z932,Z2135,(R (R Z3206 u122 122) u128 128),Z4072⟩⟩,⟨⟨Z155,(R u121 Z1279 121),Z2415,Z3652⟩,⟨(R u90 Z486 90),Z1558,Z2689,Z3882⟩,⟨(R u71 Z746 71),Z1865,(R u57 Z2928 57),Z3992⟩,⟨(R u92 Z1004 92),Z2191,Z3328,Z4106⟩⟩,⟨⟨Z288,(R u92 (R u90 Z1424 90) 92),(R u57 Z2503 57),Z3715⟩,⟨Z548,(R u92 Z1637 92),Z2760,Z3926⟩,⟨Z787,(R u101 Z1937 101),(R u63 (R u57 Z3010 57) 63),(R Z4014 u60 60)⟩,⟨Z1076,Z2232,Z3432,Z4134⟩⟩,⟨⟨(R u7 Z339 7),Z1496,(R Z2588 u122 122),Z3778⟩,⟨Z631,Z1727,(R u120 Z2795 120),Z3950⟩,⟨Z868,(R u120 Z2054 120),(R u63 (R u57 Z3106 57) 63),Z4053⟩,⟨(R u71 Z1167 71),Z2263,Z3509,(R Z4165 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
